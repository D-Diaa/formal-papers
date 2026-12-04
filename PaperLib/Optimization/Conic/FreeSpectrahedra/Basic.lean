/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Free Spectrahedra, Matrix Convexity, and Matrix Cube/Diamond Families

Foundational definitions and basic properties of free spectrahedra, matrix convex sets, and the
free matrix cube and matrix diamond:
1. `PaperLib.Optimization.FreeSpectrahedra.nonmonicFreeSpectrahedron`,
   `PaperLib.Optimization.FreeSpectrahedra.freeSpectrahedron`,
   `PaperLib.Optimization.FreeSpectrahedra.entrywiseSmul`,
   `PaperLib.Optimization.FreeSpectrahedra.levelOneVec`,
   `PaperLib.Optimization.FreeSpectrahedra.levelOneSet`, and
   `PaperLib.Optimization.FreeSpectrahedra.quarterCircle`.
2. `PaperLib.Optimization.FreeSpectrahedra.matrixCube`
   (`PaperLib.Optimization.FreeSpectrahedra.matrixCubePencil`) and
   `PaperLib.Optimization.FreeSpectrahedra.matrixDiamond`
   (`PaperLib.Optimization.FreeSpectrahedra.matrixDiamondPencil`), their free-spectrahedron
   realizations, and level-one `ℓ_∞` / `ℓ_1` unit-ball characterizations.
3. Maximal matrix convex sets `PaperLib.Optimization.FreeSpectrahedra.maxMatrixConvex`, level-one
   recovery via Hahn–Banach
   (`PaperLib.Optimization.FreeSpectrahedra.levelOneSet_maxMatrixConvex_eq`), maximality
   (`PaperLib.Optimization.FreeSpectrahedra.freeSpectrahedron_subset_maxMatrixConvex`), and
   `Fin 2` separation witnesses.

## Main declarations

- `PaperLib.Optimization.FreeSpectrahedra.nonmonicFreeSpectrahedron`,
  `PaperLib.Optimization.FreeSpectrahedra.nonmonicFreeSpectrahedron_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_nonmonicFreeSpectrahedron_iff`,
  `PaperLib.Optimization.FreeSpectrahedra.freeSpectrahedron`,
  `PaperLib.Optimization.FreeSpectrahedra.freeSpectrahedron_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_freeSpectrahedron_iff`,
  `PaperLib.Optimization.FreeSpectrahedra.zero_mem_freeSpectrahedron`.
- `PaperLib.Optimization.FreeSpectrahedra.entrywiseSmul`,
  `PaperLib.Optimization.FreeSpectrahedra.entrywiseSmul_def`,
  `PaperLib.Optimization.FreeSpectrahedra.entrywiseSmul_apply`,
  `PaperLib.Optimization.FreeSpectrahedra.entrywiseSmul_zero`,
  `PaperLib.Optimization.FreeSpectrahedra.zero_entrywiseSmul`,
  `PaperLib.Optimization.FreeSpectrahedra.one_entrywiseSmul`,
  `PaperLib.Optimization.FreeSpectrahedra.entrywiseSmul_add`,
  `PaperLib.Optimization.FreeSpectrahedra.entrywiseSmul_smul`,
  `PaperLib.Optimization.FreeSpectrahedra.isHermitian_entrywiseSmul`.
- `PaperLib.Optimization.FreeSpectrahedra.levelOneVec`,
  `PaperLib.Optimization.FreeSpectrahedra.levelOneVec_def`,
  `PaperLib.Optimization.FreeSpectrahedra.levelOneVec_apply`,
  `PaperLib.Optimization.FreeSpectrahedra.levelOneVec_zero`,
  `PaperLib.Optimization.FreeSpectrahedra.levelOneVec_add`,
  `PaperLib.Optimization.FreeSpectrahedra.levelOneVec_smul`,
  `PaperLib.Optimization.FreeSpectrahedra.levelOneVec_inj`,
  `PaperLib.Optimization.FreeSpectrahedra.isHermitian_levelOneVec`,
  `PaperLib.Optimization.FreeSpectrahedra.levelOneSet`,
  `PaperLib.Optimization.FreeSpectrahedra.levelOneSet_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_levelOneSet_iff`,
  `PaperLib.Optimization.FreeSpectrahedra.quarterCircle`,
  `PaperLib.Optimization.FreeSpectrahedra.quarterCircle_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_quarterCircle_iff`,
  `PaperLib.Optimization.FreeSpectrahedra.zero_mem_quarterCircle`.
- `PaperLib.Optimization.FreeSpectrahedra.matrixCube`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixCube_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_matrixCube_iff`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixCubePencil`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixCubePencil_def`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixCubePencil_apply`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixCube_eq_freeSpectrahedron`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_matrixCube_fin_one_iff`.
- `PaperLib.Optimization.FreeSpectrahedra.matrixDiamond`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixDiamond_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_matrixDiamond_iff`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixDiamondPencil`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixDiamondPencil_def`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixDiamondPencil_apply`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixDiamond_eq_freeSpectrahedron`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_matrixDiamond_fin_one_iff`.
- `PaperLib.Optimization.FreeSpectrahedra.maxMatrixConvex`,
  `PaperLib.Optimization.FreeSpectrahedra.maxMatrixConvex_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_maxMatrixConvex_iff`,
  `PaperLib.Optimization.FreeSpectrahedra.subset_levelOneSet_maxMatrixConvex`,
  `PaperLib.Optimization.FreeSpectrahedra.levelOneSet_maxMatrixConvex_eq`,
  `PaperLib.Optimization.FreeSpectrahedra.freeSpectrahedron_subset_maxMatrixConvex`.
- `PaperLib.Optimization.FreeSpectrahedra.zero_mem_matrixCube_fin_two`,
  `PaperLib.Optimization.FreeSpectrahedra.zero_mem_matrixDiamond_fin_two`,
  `PaperLib.Optimization.FreeSpectrahedra.one_mem_levelOneSet_matrixCube_fin_two`,
  `PaperLib.Optimization.FreeSpectrahedra.one_notMem_levelOneSet_matrixDiamond_fin_two`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixCube_fin_two_ne_matrixDiamond_fin_two`.
-/

public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace PaperLib.Optimization.FreeSpectrahedra

/-! ### Core definitions and level-one embeddings -/

section Core

/-- Nonmonic free spectrahedron at level `n` for `(A₀, A)`: tuples of `n × n` Hermitian matrices
`X` satisfying `A₀ ⊗ₖ 1 - ∑ i, A i ⊗ₖ X i ≽ 0`. -/
@[expose] def nonmonicFreeSpectrahedron {g : ℕ} {ι : Type*}
    (A₀ : Matrix ι ι ℂ) (A : Fin g → Matrix ι ι ℂ) (n : ℕ) :
    Set (Fin g → Matrix (Fin n) (Fin n) ℂ) :=
  {X | (∀ i, (X i).IsHermitian) ∧
    (A₀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, A i ⊗ₖ X i).PosSemidef}

/-- Definitional equality for `nonmonicFreeSpectrahedron`. -/
lemma nonmonicFreeSpectrahedron_def {g : ℕ} {ι : Type*}
    (A₀ : Matrix ι ι ℂ) (A : Fin g → Matrix ι ι ℂ) (n : ℕ) :
    nonmonicFreeSpectrahedron A₀ A n = {X | (∀ i, (X i).IsHermitian) ∧
      (A₀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, A i ⊗ₖ X i).PosSemidef} := rfl

/-- Membership characterization for `nonmonicFreeSpectrahedron`. -/
@[grind =]
lemma mem_nonmonicFreeSpectrahedron_iff {g : ℕ} {ι : Type*}
    {A₀ : Matrix ι ι ℂ} {A : Fin g → Matrix ι ι ℂ} {n : ℕ}
    {X : Fin g → Matrix (Fin n) (Fin n) ℂ} :
    X ∈ nonmonicFreeSpectrahedron A₀ A n ↔ (∀ i, (X i).IsHermitian) ∧
      (A₀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, A i ⊗ₖ X i).PosSemidef := .rfl

/-- Monic free spectrahedron at level `n` for `A : Fin g → Matrix ι ι ℂ`. -/
@[expose] def freeSpectrahedron {g : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Fin g → Matrix ι ι ℂ) (n : ℕ) : Set (Fin g → Matrix (Fin n) (Fin n) ℂ) :=
  nonmonicFreeSpectrahedron 1 A n

/-- Definitional equality for `freeSpectrahedron`. -/
lemma freeSpectrahedron_def {g : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Fin g → Matrix ι ι ℂ) (n : ℕ) :
    freeSpectrahedron A n = nonmonicFreeSpectrahedron 1 A n := rfl

/-- Membership characterization for `freeSpectrahedron`. -/
@[grind =]
lemma mem_freeSpectrahedron_iff {g : ℕ} {ι : Type*} [DecidableEq ι]
    {A : Fin g → Matrix ι ι ℂ} {n : ℕ} {X : Fin g → Matrix (Fin n) (Fin n) ℂ} :
    X ∈ freeSpectrahedron A n ↔
      (∀ i, (X i).IsHermitian) ∧ (1 - ∑ i, A i ⊗ₖ X i).PosSemidef := by
  simp [freeSpectrahedron_def, nonmonicFreeSpectrahedron_def]

/-- The zero tuple belongs to `freeSpectrahedron A n`. -/
lemma zero_mem_freeSpectrahedron {g : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Fin g → Matrix ι ι ℂ) (n : ℕ) :
    (0 : Fin g → Matrix (Fin n) (Fin n) ℂ) ∈ freeSpectrahedron A n := by
  simp [mem_freeSpectrahedron_iff, Matrix.PosSemidef.one]

/-- Entrywise real scaling `(s i : ℂ) • X i` of a matrix tuple `X`. -/
@[expose] def entrywiseSmul {g n : ℕ} (s : Fin g → ℝ)
    (X : Fin g → Matrix (Fin n) (Fin n) ℂ) : Fin g → Matrix (Fin n) (Fin n) ℂ :=
  fun i ↦ (s i : ℂ) • X i

/-- Definitional equality for `entrywiseSmul`. -/
lemma entrywiseSmul_def {g n : ℕ} (s : Fin g → ℝ) (X : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    entrywiseSmul s X = fun i ↦ (s i : ℂ) • X i := rfl

/-- Coordinate evaluation of `entrywiseSmul`. -/
@[simp, grind =]
lemma entrywiseSmul_apply {g n : ℕ} (s : Fin g → ℝ)
    (X : Fin g → Matrix (Fin n) (Fin n) ℂ) (i : Fin g) :
    entrywiseSmul s X i = (s i : ℂ) • X i := rfl

/-- Entrywise scaling of the zero tuple is zero. -/
@[simp] lemma entrywiseSmul_zero {g n : ℕ} (s : Fin g → ℝ) :
    entrywiseSmul s (0 : Fin g → Matrix (Fin n) (Fin n) ℂ) = 0 := by ext i j k; simp

/-- Entrywise scaling by `0 : Fin g → ℝ` is zero. -/
@[simp] lemma zero_entrywiseSmul {g n : ℕ} (X : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    entrywiseSmul 0 X = 0 := by ext i j k; simp

/-- Entrywise scaling by `1 : Fin g → ℝ` is the identity. -/
@[simp] lemma one_entrywiseSmul {g n : ℕ} (X : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    entrywiseSmul 1 X = X := by ext i j k; simp

/-- Additivity of `entrywiseSmul`. -/
lemma entrywiseSmul_add {g n : ℕ} (s : Fin g → ℝ)
    (X Y : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    entrywiseSmul s (X + Y) = entrywiseSmul s X + entrywiseSmul s Y := by
  ext i j k; simp [mul_add]

/-- Composition law for `entrywiseSmul`. -/
lemma entrywiseSmul_smul {g n : ℕ} (s t : Fin g → ℝ) (X : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    entrywiseSmul s (entrywiseSmul t X) = entrywiseSmul (s * t) X := by ext i j k; simp [mul_assoc]

/-- Real entrywise scaling preserves Hermitian tuples. -/
lemma isHermitian_entrywiseSmul {g n : ℕ} (s : Fin g → ℝ)
    {X : Fin g → Matrix (Fin n) (Fin n) ℂ} (hX : ∀ i, (X i).IsHermitian) (i : Fin g) :
    (entrywiseSmul s X i).IsHermitian := by
  rw [entrywiseSmul_apply, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, (hX i).eq]

/-- Level-one scalar matrix embedding `i ↦ (x i : ℂ) • 1` of `x : EuclideanSpace ℝ (Fin g)`. -/
@[expose] def levelOneVec {g : ℕ} (x : EuclideanSpace ℝ (Fin g)) :
    Fin g → Matrix (Fin 1) (Fin 1) ℂ :=
  fun i ↦ (x i : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)

/-- Definitional equality for `levelOneVec`. -/
lemma levelOneVec_def {g : ℕ} (x : EuclideanSpace ℝ (Fin g)) :
    levelOneVec x = fun i ↦ (x i : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := rfl

/-- Coordinate evaluation of `levelOneVec`. -/
@[simp, grind =]
lemma levelOneVec_apply {g : ℕ} (x : EuclideanSpace ℝ (Fin g)) (i : Fin g) :
    levelOneVec x i = (x i : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := rfl

/-- The level-one embedding of `0` is `0`. -/
@[simp] lemma levelOneVec_zero (g : ℕ) :
    levelOneVec (0 : EuclideanSpace ℝ (Fin g)) = 0 := by ext i j k; simp

/-- Additivity of `levelOneVec`. -/
lemma levelOneVec_add {g : ℕ} (x y : EuclideanSpace ℝ (Fin g)) :
    levelOneVec (x + y) = levelOneVec x + levelOneVec y := by ext i j k; simp [add_mul]

/-- Real homogeneity of `levelOneVec`. -/
lemma levelOneVec_smul {g : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin g)) :
    levelOneVec (r • x) = r • levelOneVec x := by ext i j k; simp [mul_assoc]

/-- Injectivity of `levelOneVec`. -/
@[simp] lemma levelOneVec_inj {g : ℕ} {x y : EuclideanSpace ℝ (Fin g)} :
    levelOneVec x = levelOneVec y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext i
  simpa using congr_fun₂ (congr_fun h i) 0 0

/-- Every coordinate of `levelOneVec x` is Hermitian. -/
lemma isHermitian_levelOneVec {g : ℕ} (x : EuclideanSpace ℝ (Fin g)) (i : Fin g) :
    (levelOneVec x i).IsHermitian := by
  rw [levelOneVec_apply, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]

/-- Level-one Euclidean slice `{x | levelOneVec x ∈ S}` of a `1 × 1` matrix-tuple set `S`. -/
@[expose] def levelOneSet {g : ℕ} (S : Set (Fin g → Matrix (Fin 1) (Fin 1) ℂ)) :
    Set (EuclideanSpace ℝ (Fin g)) :=
  {x | levelOneVec x ∈ S}

/-- Definitional equality for `levelOneSet`. -/
lemma levelOneSet_def {g : ℕ} (S : Set (Fin g → Matrix (Fin 1) (Fin 1) ℂ)) :
    levelOneSet S = {x | levelOneVec x ∈ S} := rfl

/-- Membership characterization for `levelOneSet`. -/
@[simp, grind =]
lemma mem_levelOneSet_iff {g : ℕ}
    {S : Set (Fin g → Matrix (Fin 1) (Fin 1) ℂ)} {x : EuclideanSpace ℝ (Fin g)} :
    x ∈ levelOneSet S ↔ levelOneVec x ∈ S := .rfl

/-- Nonnegative Euclidean quarter-circle `{s | (∀ i, s i ∈ [0, 1]) ∧ ∑ i, s i ^ 2 ≤ 1}`. -/
@[expose] def quarterCircle (g : ℕ) : Set (Fin g → ℝ) :=
  {s | (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, s i ^ 2 ≤ 1}

/-- Definitional equality for `quarterCircle`. -/
lemma quarterCircle_def (g : ℕ) :
    quarterCircle g = {s | (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, s i ^ 2 ≤ 1} := rfl

/-- Membership characterization for `quarterCircle`. -/
@[grind =]
lemma mem_quarterCircle_iff {g : ℕ} {s : Fin g → ℝ} :
    s ∈ quarterCircle g ↔ (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, s i ^ 2 ≤ 1 := .rfl

/-- The zero vector belongs to `quarterCircle g`. -/
lemma zero_mem_quarterCircle (g : ℕ) : (0 : Fin g → ℝ) ∈ quarterCircle g := by
  simp [mem_quarterCircle_iff]

end Core

/-! ### Private helper lemmas -/

private lemma isHermitian_one_sub_sum {g : ℕ} {ι : Type*} [DecidableEq ι]
    (r : Fin g → ℝ) (X : Fin g → Matrix ι ι ℂ) (hX : ∀ i, (X i).IsHermitian) :
    ((1 : Matrix ι ι ℂ) - ∑ i, ((r i : ℝ) : ℂ) • X i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hX i).eq]

private lemma posSemidef_real_smul_one_fin_one_iff (r : ℝ) :
    ((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef ↔ 0 ≤ r := by
  have hdiag : (r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (r : ℂ)) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hdiag, Matrix.posSemidef_diagonal_iff]; simp [Complex.zero_le_real]

private lemma posSemidef_one_sub_sum_diagonal_kronecker_iff
    {g n : ℕ} {ι : Type*} [Finite ι] [DecidableEq ι]
    (d : Fin g → ι → ℝ) (X : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i, (X i).IsHermitian) :
    (1 - ∑ i, Matrix.diagonal (fun s ↦ (d i s : ℂ)) ⊗ₖ X i).PosSemidef ↔
      ∀ s : ι, (1 - ∑ i, (d i s : ℂ) • X i).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  let M : Matrix (ι × Fin n) (ι × Fin n) ℂ :=
    1 - ∑ i, Matrix.diagonal (fun s ↦ (d i s : ℂ)) ⊗ₖ X i
  let B : ι → Matrix (Fin n) (Fin n) ℂ := fun s ↦ 1 - ∑ i, (d i s : ℂ) • X i
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_kronecker, Matrix.diagonal_conjTranspose, (hX i).eq]
    rw [show (star fun s : ι ↦ (d i s : ℂ)) = fun s ↦ (d i s : ℂ) from
      funext fun s ↦ Complex.conj_ofReal (d i s)]
  have hM_eq : ∀ s t : ι, ∀ p q : Fin n, M (s, p) (t, q) = if s = t then B s p q else 0 :=
    fun s t p q ↦ by
      by_cases hst : s = t
      · subst hst; simp [M, B, Matrix.sub_apply, Matrix.one_apply, Matrix.sum_apply,
          Matrix.kroneckerMap_apply, Matrix.smul_apply]
      · simp [M, Matrix.sub_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, hst]
  have hquad : ∀ z : ι × Fin n → ℂ, star z ⬝ᵥ M.mulVec z =
      ∑ s : ι, star (fun p ↦ z (s, p)) ⬝ᵥ (B s).mulVec (fun p ↦ z (s, p)) := fun z ↦ by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hinner : ∀ p : Fin n, (∑ t : ι, ∑ q : Fin n, M (s, p) (t, q) * z (t, q)) =
        ∑ q : Fin n, B s p q * z (s, q) := fun p ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ by simp [hM_eq s _ p q]
    simp_rw [hinner]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hMz⟩ s ↦ (Matrix.posSemidef_iff_dotProduct_mulVec).2
      ⟨isHermitian_one_sub_sum (fun i ↦ d i s) X hX, fun w ↦ ?_⟩,
    fun hBs ↦ ⟨hM_herm, fun z ↦ ?_⟩⟩
  · have hz := hMz (fun tq : ι × Fin n ↦ if tq.1 = s then w tq.2 else 0)
    rw [hquad] at hz
    have hzero : ∀ t : ι, (star fun p ↦ if t = s then w p else 0) ⬝ᵥ
        (B t).mulVec (fun p ↦ if t = s then w p else 0) =
        if t = s then star w ⬝ᵥ (B s).mulVec w else 0 := fun t ↦ by
      by_cases hts : t = s
      · subst hts; simp
      · simp [hts, dotProduct]
    simp_rw [hzero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hz
    change 0 ≤ star w ⬝ᵥ (B s).mulVec w; exact hz
  · rw [hquad]; exact Finset.sum_nonneg fun s _ ↦ (hBs s).dotProduct_mulVec_nonneg _

/-! ### Matrix cube and matrix diamond -/

section CubeAndDiamond

/-- Free matrix cube at level `n`: Hermitian tuples `X` with `1 - X i ≽ 0` and `1 + X i ≽ 0`. -/
@[expose] def matrixCube (g n : ℕ) : Set (Fin g → Matrix (Fin n) (Fin n) ℂ) :=
  {X | (∀ i, (X i).IsHermitian) ∧ ∀ i, (1 - X i).PosSemidef ∧ (1 + X i).PosSemidef}

/-- Definitional equality for `matrixCube`. -/
lemma matrixCube_def (g n : ℕ) : matrixCube g n =
    {X | (∀ i, (X i).IsHermitian) ∧ ∀ i, (1 - X i).PosSemidef ∧ (1 + X i).PosSemidef} := rfl

/-- Membership characterization for `matrixCube`. -/
@[grind =]
lemma mem_matrixCube_iff {g n : ℕ} {X : Fin g → Matrix (Fin n) (Fin n) ℂ} :
    X ∈ matrixCube g n ↔
      (∀ i, (X i).IsHermitian) ∧ ∀ i, (1 - X i).PosSemidef ∧ (1 + X i).PosSemidef := .rfl

/-- Diagonal pencil over `Fin g ⊕ Fin g` sending `Sum.inl i ↦ 1` and `Sum.inr i ↦ -1`. -/
@[expose] def matrixCubePencil (g : ℕ) : Fin g → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
  fun i ↦ Matrix.diagonal
    (Sum.elim (fun j ↦ if j = i then 1 else 0) (fun j ↦ if j = i then -1 else 0))

/-- Definitional equality for `matrixCubePencil`. -/
lemma matrixCubePencil_def (g : ℕ) : matrixCubePencil g = fun i ↦ Matrix.diagonal
    (Sum.elim (fun j ↦ if j = i then 1 else 0) (fun j ↦ if j = i then -1 else 0)) := rfl

/-- Coordinate evaluation for `matrixCubePencil`. -/
@[simp, grind =]
lemma matrixCubePencil_apply (g : ℕ) (i : Fin g) : matrixCubePencil g i = Matrix.diagonal
    (Sum.elim (fun j ↦ if j = i then 1 else 0) (fun j ↦ if j = i then -1 else 0)) := rfl

/-- The free matrix cube `matrixCube g n` equals
`freeSpectrahedron (matrixCubePencil g) n`. -/
theorem matrixCube_eq_freeSpectrahedron (g n : ℕ) :
    matrixCube g n = freeSpectrahedron (matrixCubePencil g) n := by
  ext X; rw [mem_matrixCube_iff, mem_freeSpectrahedron_iff]
  refine and_congr_right fun hX ↦ ?_
  let d : Fin g → Fin g ⊕ Fin g → ℝ := fun i ↦
    Sum.elim (fun j ↦ if j = i then 1 else 0) (fun j ↦ if j = i then -1 else 0)
  have hp : ∀ i, matrixCubePencil g i = Matrix.diagonal (fun s ↦ (d i s : ℂ)) := fun i ↦ by
    ext s t; rcases s with j | j <;> rcases t with k | k <;>
      simp only [d, matrixCubePencil_apply, Matrix.diagonal_apply, Sum.elim_inl, Sum.elim_inr] <;>
      split_ifs <;> simp
  simp_rw [hp, posSemidef_one_sub_sum_diagonal_kronecker_iff d X hX, Sum.forall, ← forall_and]
  refine forall_congr' fun j ↦ ?_
  have h1 : (∑ i : Fin g, (d i (Sum.inl j) : ℂ) • X i) = X j := by simp [d]
  have h2 : (∑ i : Fin g, (d i (Sum.inr j) : ℂ) • X i) = -X j := by simp [d]
  rw [h1, h2, sub_neg_eq_add]

/-- The level-one slice of `matrixCube g 1` is the closed `ℓ_∞` unit ball. -/
theorem mem_matrixCube_fin_one_iff {g : ℕ} {x : EuclideanSpace ℝ (Fin g)} :
    x ∈ levelOneSet (matrixCube g 1) ↔ ∀ i, |x i| ≤ 1 := by
  rw [mem_levelOneSet_iff, mem_matrixCube_iff]
  have h1 : ∀ i, 1 - levelOneVec x i = ((1 - x i : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    fun i ↦ by ext a b; fin_cases a; fin_cases b; simp
  have h2 : ∀ i, 1 + levelOneVec x i = ((1 + x i : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    fun i ↦ by ext a b; fin_cases a; fin_cases b; simp
  refine ⟨fun ⟨_, h⟩ i ↦ ?_, fun h ↦ ⟨isHermitian_levelOneVec x, fun i ↦ ?_⟩⟩
  · have hle1 := (posSemidef_real_smul_one_fin_one_iff _).1 (h1 i ▸ (h i).1)
    have hle2 := (posSemidef_real_smul_one_fin_one_iff _).1 (h2 i ▸ (h i).2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨hl, hr⟩ := abs_le.1 (h i)
    exact ⟨h1 i ▸ (posSemidef_real_smul_one_fin_one_iff _).2 (by linarith),
      h2 i ▸ (posSemidef_real_smul_one_fin_one_iff _).2 (by linarith)⟩

/-- Free matrix diamond at level `n`: Hermitian tuples `X` with
`1 - ∑ i, (if ε i then 1 else -1) • X i ≽ 0` for all `ε : Fin g → Bool`. -/
@[expose] def matrixDiamond (g n : ℕ) : Set (Fin g → Matrix (Fin n) (Fin n) ℂ) :=
  {X | (∀ i, (X i).IsHermitian) ∧
    ∀ ε : Fin g → Bool, (1 - ∑ i, (if ε i then (1 : ℂ) else -1) • X i).PosSemidef}

/-- Definitional equality for `matrixDiamond`. -/
lemma matrixDiamond_def (g n : ℕ) : matrixDiamond g n =
    {X | (∀ i, (X i).IsHermitian) ∧
      ∀ ε : Fin g → Bool, (1 - ∑ i, (if ε i then (1 : ℂ) else -1) • X i).PosSemidef} := rfl

/-- Membership characterization for `matrixDiamond`. -/
@[grind =]
lemma mem_matrixDiamond_iff {g n : ℕ} {X : Fin g → Matrix (Fin n) (Fin n) ℂ} :
    X ∈ matrixDiamond g n ↔ (∀ i, (X i).IsHermitian) ∧
      ∀ ε : Fin g → Bool, (1 - ∑ i, (if ε i then (1 : ℂ) else -1) • X i).PosSemidef := .rfl

/-- Diagonal pencil over `Fin g → Bool` realizing `matrixDiamond g n`. -/
@[expose] def matrixDiamondPencil (g : ℕ) : Fin g → Matrix (Fin g → Bool) (Fin g → Bool) ℂ :=
  fun i ↦ Matrix.diagonal (fun ε ↦ if ε i then 1 else -1)

/-- Definitional equality for `matrixDiamondPencil`. -/
lemma matrixDiamondPencil_def (g : ℕ) :
    matrixDiamondPencil g = fun i ↦ Matrix.diagonal (fun ε ↦ if ε i then 1 else -1) := rfl

/-- Coordinate evaluation for `matrixDiamondPencil`. -/
@[simp, grind =]
lemma matrixDiamondPencil_apply (g : ℕ) (i : Fin g) :
    matrixDiamondPencil g i = Matrix.diagonal (fun ε ↦ if ε i then 1 else -1) := rfl

/-- The free matrix diamond `matrixDiamond g n` equals
`freeSpectrahedron (matrixDiamondPencil g) n`. -/
theorem matrixDiamond_eq_freeSpectrahedron (g n : ℕ) :
    matrixDiamond g n = freeSpectrahedron (matrixDiamondPencil g) n := by
  ext X; rw [mem_matrixDiamond_iff, mem_freeSpectrahedron_iff]
  refine and_congr_right fun hX ↦ ?_
  let d : Fin g → (Fin g → Bool) → ℝ := fun i ε ↦ if ε i then 1 else -1
  have hp : ∀ i, matrixDiamondPencil g i = Matrix.diagonal (fun ε ↦ (d i ε : ℂ)) := fun i ↦ by
    ext ε τ; simp only [d, matrixDiamondPencil_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  simp_rw [hp, posSemidef_one_sub_sum_diagonal_kronecker_iff d X hX]
  refine forall_congr' fun ε ↦ ?_
  have hs : (∑ i : Fin g, (d i ε : ℂ) • X i) =
      ∑ i : Fin g, (if ε i then (1 : ℂ) else -1) • X i :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp only [d]; split_ifs <;> simp
  rw [hs]

/-- The level-one slice of `matrixDiamond g 1` is the closed `ℓ_1` unit ball. -/
theorem mem_matrixDiamond_fin_one_iff {g : ℕ} {x : EuclideanSpace ℝ (Fin g)} :
    x ∈ levelOneSet (matrixDiamond g 1) ↔ ∑ i, |x i| ≤ 1 := by
  rw [mem_levelOneSet_iff, mem_matrixDiamond_iff]
  have hmat : ∀ ε : Fin g → Bool,
      (1 - ∑ i, (if ε i then (1 : ℂ) else -1) • levelOneVec x i) =
        ((1 - ∑ i, (if ε i then (1 : ℝ) else -1) * x i : ℝ) : ℂ) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun ε ↦ by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.sum_apply, Matrix.smul_apply,
      levelOneVec_apply, smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; cases ε i <;> simp
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hsum ↦ ⟨isHermitian_levelOneVec x, fun ε ↦ ?_⟩⟩
  · have hle : ∀ ε : Fin g → Bool, ∑ i, (if ε i then (1 : ℝ) else -1) * x i ≤ 1 := fun ε ↦ by
      linarith [(posSemidef_real_smul_one_fin_one_iff _).1 (hmat ε ▸ h ε)]
    have hsign : (∑ i : Fin g, |x i|) =
        ∑ i : Fin g, (if decide (0 ≤ x i) then (1 : ℝ) else -1) * x i :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : 0 ≤ x i <;> simp [hi, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
    exact hsign ▸ hle (fun i ↦ decide (0 ≤ x i))
  · rw [hmat ε, posSemidef_real_smul_one_fin_one_iff]
    have hle : ∑ i : Fin g, (if ε i then (1 : ℝ) else -1) * x i ≤ ∑ i : Fin g, |x i| :=
      Finset.sum_le_sum fun i _ ↦ by cases ε i <;> simp [neg_le_abs, le_abs_self]
    linarith

end CubeAndDiamond

/-! ### Maximal matrix convex sets -/

section MaxMatrixConvex

/-- Maximal matrix convex set `W_max(C)(n)` over `C : Set (EuclideanSpace ℝ (Fin g))`. -/
@[expose] def maxMatrixConvex {g : ℕ} (C : Set (EuclideanSpace ℝ (Fin g))) (n : ℕ) :
    Set (Fin g → Matrix (Fin n) (Fin n) ℂ) :=
  {X | (∀ i, (X i).IsHermitian) ∧
    ∀ (h : EuclideanSpace ℝ (Fin g)) (c : ℝ),
      (∀ x ∈ C, inner ℝ h x ≤ c) →
        (c • (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, ((h i : ℝ) : ℂ) • X i).PosSemidef}

/-- Definitional equality for `maxMatrixConvex`. -/
lemma maxMatrixConvex_def {g : ℕ} (C : Set (EuclideanSpace ℝ (Fin g))) (n : ℕ) :
    maxMatrixConvex C n = {X | (∀ i, (X i).IsHermitian) ∧
      ∀ (h : EuclideanSpace ℝ (Fin g)) (c : ℝ), (∀ x ∈ C, inner ℝ h x ≤ c) →
        (c • (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, ((h i : ℝ) : ℂ) • X i).PosSemidef} := rfl

/-- Membership characterization for `maxMatrixConvex`. -/
@[grind =]
lemma mem_maxMatrixConvex_iff {g : ℕ} {C : Set (EuclideanSpace ℝ (Fin g))} {n : ℕ}
    {X : Fin g → Matrix (Fin n) (Fin n) ℂ} :
    X ∈ maxMatrixConvex C n ↔ (∀ i, (X i).IsHermitian) ∧
      ∀ (h : EuclideanSpace ℝ (Fin g)) (c : ℝ), (∀ x ∈ C, inner ℝ h x ≤ c) →
        (c • (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, ((h i : ℝ) : ℂ) • X i).PosSemidef := .rfl

private lemma mem_levelOneSet_maxMatrixConvex_iff {g : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin g))} {x : EuclideanSpace ℝ (Fin g)} :
    x ∈ levelOneSet (maxMatrixConvex C 1) ↔
      ∀ (h : EuclideanSpace ℝ (Fin g)) (c : ℝ),
        (∀ y ∈ C, inner ℝ h y ≤ c) → inner ℝ h x ≤ c := by
  rw [mem_levelOneSet_iff, mem_maxMatrixConvex_iff]
  have hmat : ∀ (h : EuclideanSpace ℝ (Fin g)) (c : ℝ),
      (c • (1 : Matrix (Fin 1) (Fin 1) ℂ) - ∑ i, ((h i : ℝ) : ℂ) • levelOneVec x i) =
        ((c - inner ℝ h x : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun h c ↦ by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.sum_apply,
      levelOneVec_apply, smul_eq_mul, mul_one, Complex.real_smul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Complex.ofReal_sub, Complex.ofReal_sum,
      Complex.ofReal_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨fun ⟨_, h⟩ hvec c hc ↦ ?_, fun h ↦ ⟨isHermitian_levelOneVec x, fun hvec c hc ↦ ?_⟩⟩
  · linarith [(posSemidef_real_smul_one_fin_one_iff _).1 (hmat hvec c ▸ h hvec c hc)]
  · rw [hmat hvec c, posSemidef_real_smul_one_fin_one_iff]; linarith [h hvec c hc]

private lemma exists_euclidean_inner_eq_strongDual {g : ℕ}
    (f : StrongDual ℝ (EuclideanSpace ℝ (Fin g))) :
    ∃ u : EuclideanSpace ℝ (Fin g), ∀ y : EuclideanSpace ℝ (Fin g), inner ℝ u y = f y := by
  refine ⟨WithLp.toLp 2 fun i ↦ f (EuclideanSpace.single i 1), fun y ↦ ?_⟩
  have hy : y = ∑ i : Fin g, y i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [PiLp.ofLp_single, Pi.single_apply]
  conv_rhs => rw [hy]
  simp only [map_sum, map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- Every set `C : Set (EuclideanSpace ℝ (Fin g))` is contained in
`levelOneSet (maxMatrixConvex C 1)`. -/
theorem subset_levelOneSet_maxMatrixConvex {g : ℕ} (C : Set (EuclideanSpace ℝ (Fin g))) :
    C ⊆ levelOneSet (maxMatrixConvex C 1) := by
  intro x hx; rw [mem_levelOneSet_maxMatrixConvex_iff]; exact fun h c hc ↦ hc x hx

/-- For a closed convex set `C : Set (EuclideanSpace ℝ (Fin g))`,
`levelOneSet (maxMatrixConvex C 1) = C`. -/
theorem levelOneSet_maxMatrixConvex_eq {g : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin g))} (hC₁ : Convex ℝ C) (hC₂ : IsClosed C) :
    levelOneSet (maxMatrixConvex C 1) = C := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (subset_levelOneSet_maxMatrixConvex C)
  by_contra hxC
  obtain ⟨f, u, hfx, hfC⟩ := geometric_hahn_banach_point_closed hC₁ hC₂ hxC
  obtain ⟨h, hinner⟩ := exists_euclidean_inner_eq_strongDual (-f)
  have hinner' : ∀ y : EuclideanSpace ℝ (Fin g), inner ℝ h y = -f y := fun y ↦ by
    simpa using hinner y
  rw [mem_levelOneSet_maxMatrixConvex_iff] at hx
  have hle : inner ℝ h x ≤ -u := hx h (-u) fun y hy ↦ by
    rw [hinner' y]; exact neg_le_neg (le_of_lt (hfC y hy))
  rw [hinner' x] at hle; linarith

private lemma star_dotProduct_mulVec_hermitian {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (v : ι → ℂ) :
    ((Complex.re (star v ⬝ᵥ H.mulVec v) : ℝ) : ℂ) = star v ⬝ᵥ H.mulVec v :=
  Complex.conj_eq_iff_re.mp (hH.star_dotProduct_mulVec_comm v v)

private lemma star_dotProduct_kronecker_mulVec {ι : Type*} [Fintype ι] {n : ℕ}
    (P : Matrix ι ι ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) (v : ι → ℂ) (w : Fin n → ℂ) :
    star (fun pq : ι × Fin n ↦ v pq.1 * w pq.2) ⬝ᵥ
        (P ⊗ₖ Q).mulVec (fun pq : ι × Fin n ↦ v pq.1 * w pq.2) =
      (star v ⬝ᵥ P.mulVec v) * (star w ⬝ᵥ Q.mulVec w) := by
  calc star (fun pq : ι × Fin n ↦ v pq.1 * w pq.2) ⬝ᵥ
        (P ⊗ₖ Q).mulVec (fun pq : ι × Fin n ↦ v pq.1 * w pq.2)
      = ∑ p : ι, ∑ q : Fin n, (star (v p) * star (w q)) *
          ∑ r : ι, ∑ s : Fin n, (P p r * Q q s) * (v r * w s) := by
          simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply,
            star_mul', Matrix.kroneckerMap_apply]
    _ = ∑ p : ι, ∑ r : ι, ∑ q : Fin n, ∑ s : Fin n,
          (star (v p) * P p r * v r) * (star (w q) * Q q s * w s) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = (star v ⬝ᵥ P.mulVec v) * (star w ⬝ᵥ Q.mulVec w) := by
          rw [dotProduct, dotProduct, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc,
            Pi.star_apply]
          conv_rhs => rw [Finset.sum_comm]

private lemma star_dotProduct_self_eq_sum_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ p : ι, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private noncomputable def rayleighVec {g : ℕ} {ι : Type*} [Fintype ι]
    (A : Fin g → Matrix ι ι ℂ) (v : ι → ℂ) : EuclideanSpace ℝ (Fin g) :=
  WithLp.toLp 2 fun i ↦ Complex.re (star v ⬝ᵥ (A i).mulVec v)

private lemma mem_levelOneSet_freeSpectrahedron_of_forall_inner_le
    {g : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Fin g → Matrix ι ι ℂ} (hA : ∀ i, (A i).IsHermitian)
    {x : EuclideanSpace ℝ (Fin g)}
    (hx : ∀ v : ι → ℂ, (∑ p : ι, ‖v p‖ ^ 2 = 1) → inner ℝ x (rayleighVec A v) ≤ 1) :
    x ∈ levelOneSet (freeSpectrahedron A 1) := by
  rw [mem_levelOneSet_iff, mem_freeSpectrahedron_iff]
  refine ⟨isHermitian_levelOneVec x, ?_⟩
  let B : Matrix ι ι ℂ := 1 - ∑ i, (x i : ℂ) • A i
  have hkron : (1 - ∑ i, A i ⊗ₖ levelOneVec x i) =
      B ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext ⟨p, a⟩ ⟨r, b⟩; fin_cases a; fin_cases b
    simp only [B, Matrix.sub_apply, Matrix.one_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, levelOneVec_apply, smul_eq_mul,
      ite_true, mul_one, Prod.mk.injEq, and_true]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (A i p r) (x i : ℂ)
  rw [hkron]
  refine PosSemidef.kronecker ?_ PosSemidef.one
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_one_sub_sum x A hA, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ι, u p₀ ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    have hsum_pos : 0 < ∑ p : ι, ‖u p‖ ^ 2 := Finset.sum_pos' (fun p _ ↦ sq_nonneg _)
      ⟨p₀, Finset.mem_univ p₀, sq_pos_of_ne_zero (norm_ne_zero_iff.2 hp₀)⟩
    let nu : ℝ := √(∑ p : ι, ‖u p‖ ^ 2)
    have hnu_pos : 0 < nu := Real.sqrt_pos.2 hsum_pos
    let v : ι → ℂ := fun p ↦ (nu⁻¹ : ℂ) • u p
    have hv_unit : ∑ p : ι, ‖v p‖ ^ 2 = 1 := by
      have h1 : ∀ p : ι, ‖v p‖ ^ 2 = (nu ^ 2)⁻¹ * ‖u p‖ ^ 2 := fun p ↦ by
        simp [v, norm_inv, Real.norm_of_nonneg (le_of_lt hnu_pos), mul_pow, inv_pow]
      simp_rw [h1, ← Finset.mul_sum]
      rw [Real.sq_sqrt (le_of_lt hsum_pos), inv_mul_cancel₀ (ne_of_gt hsum_pos)]
    have huv : u = (nu : ℂ) • v := by
      ext p; simp only [v, Pi.smul_apply, smul_eq_mul]
      exact (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (ne_of_gt hnu_pos)) (u p)).symm
    have hBv : star v ⬝ᵥ B.mulVec v = ((1 - inner ℝ x (rayleighVec A v) : ℝ) : ℂ) := by
      have hsum : star v ⬝ᵥ (∑ i, (x i : ℂ) • A i).mulVec v =
          ((inner ℝ x (rayleighVec A v) : ℝ) : ℂ) := by
        simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
          Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← star_dotProduct_mulVec_hermitian (hA i) v, rayleighVec, WithLp.ofLp_toLp, mul_comm]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        star_dotProduct_self_eq_sum_norm_sq v, hv_unit, Complex.ofReal_one, hsum,
        Complex.ofReal_sub, Complex.ofReal_one]
    have hB_quad : star u ⬝ᵥ B.mulVec u =
        ((nu ^ 2 * (1 - inner ℝ x (rayleighVec A v)) : ℝ) : ℂ) := by
      calc star u ⬝ᵥ B.mulVec u
          = star ((nu : ℂ) • v) ⬝ᵥ B.mulVec ((nu : ℂ) • v) := by rw [← huv]
        _ = ((nu ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ B.mulVec v) := by
            rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
              smul_eq_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
        _ = ((nu ^ 2 * (1 - inner ℝ x (rayleighVec A v)) : ℝ) : ℂ) := by
            rw [hBv, Complex.ofReal_mul]
    rw [hB_quad, Complex.zero_le_real]
    exact mul_nonneg (sq_nonneg nu) (sub_nonneg.2 (hx v hv_unit))

/-- **Maximality of `maxMatrixConvex`**: for Hermitian `A`, every level `n` of
`freeSpectrahedron A n` is contained in `maxMatrixConvex C n` whenever
`levelOneSet (freeSpectrahedron A 1) ⊆ C`. -/
theorem freeSpectrahedron_subset_maxMatrixConvex {g : ℕ} {ι : Type*}
    [Finite ι] [DecidableEq ι] {A : Fin g → Matrix ι ι ℂ}
    (hA : ∀ i, (A i).IsHermitian) {C : Set (EuclideanSpace ℝ (Fin g))}
    (hsub : levelOneSet (freeSpectrahedron A 1) ⊆ C) (n : ℕ) :
    freeSpectrahedron A n ⊆ maxMatrixConvex C n := by
  classical
  have := Fintype.ofFinite ι
  intro X hX; rw [mem_freeSpectrahedron_iff] at hX; rcases hX with ⟨hXherm, hXpsd⟩
  rw [mem_maxMatrixConvex_iff]; refine ⟨hXherm, fun h c hc ↦ ?_⟩
  have hc0_le : 0 ≤ c := by
    have h0 : (0 : EuclideanSpace ℝ (Fin g)) ∈ levelOneSet (freeSpectrahedron A 1) := by
      rw [mem_levelOneSet_iff, levelOneVec_zero]; exact zero_mem_freeSpectrahedron A 1
    simpa using hc 0 (hsub h0)
  let P : Set (EuclideanSpace ℝ (Fin g)) := {y | (1 - ∑ i, ((y i : ℝ) : ℂ) • X i).PosSemidef}
  have hP_conv : Convex ℝ P := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = a • 1 + b • 1 := by rw [← add_smul, hab, one_smul]
    have hterm : ∀ (r : ℝ) (y : EuclideanSpace ℝ (Fin g)) (i : Fin g),
        ((r * y i : ℝ) : ℂ) • X i = r • (((y i : ℝ) : ℂ) • X i) := fun r y i ↦ by
      ext p q; simp [Complex.real_smul, mul_assoc]
    have hsum : (∑ i, (((a • y₁ + b • y₂) i : ℝ) : ℂ) • X i) =
        a • (∑ i, ((y₁ i : ℝ) : ℂ) • X i) + b • (∑ i, ((y₂ i : ℝ) : ℂ) • X i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add, add_smul,
        Finset.sum_add_distrib, hterm, ← Finset.smul_sum]
    have hmat : (1 - ∑ i, (((a • y₁ + b • y₂) i : ℝ) : ℂ) • X i) =
        a • (1 - ∑ i, ((y₁ i : ℝ) : ℂ) • X i) + b • (1 - ∑ i, ((y₂ i : ℝ) : ℂ) • X i) := by
      conv_lhs => rw [h1, hsum]
      rw [smul_sub, smul_sub]; abel
    change (1 - ∑ i, (((a • y₁ + b • y₂) i : ℝ) : ℂ) • X i).PosSemidef
    rw [hmat]; exact (hy₁.smul ha).add (hy₂.smul hb)
  have hP_closed : IsClosed P := isClosed_setOfPred_posSemidef.preimage (by fun_prop)
  let K : Set (EuclideanSpace ℝ (Fin g)) :=
    {y | ∃ v : ι → ℂ, (∑ p : ι, ‖v p‖ ^ 2 = 1) ∧ y = rayleighVec A v}
  have hK_sub : insert 0 K ⊆ P := by
    rintro y (rfl | ⟨v, hv, rfl⟩)
    · simp [P, Matrix.PosSemidef.one]
    · rw [Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_one_sub_sum (rayleighVec A v) X hXherm, fun w ↦ ?_⟩
      let z : ι × Fin n → ℂ := fun pq ↦ v pq.1 * w pq.2
      have hz_psd := hXpsd.dotProduct_mulVec_nonneg z
      have h1 : star z ⬝ᵥ (1 : Matrix (ι × Fin n) (ι × Fin n) ℂ).mulVec z = star w ⬝ᵥ w := by
        rw [← one_kronecker_one, star_dotProduct_kronecker_mulVec, Matrix.one_mulVec,
          Matrix.one_mulVec, star_dotProduct_self_eq_sum_norm_sq v, hv, Complex.ofReal_one, one_mul]
      have h2 : star z ⬝ᵥ (∑ i, A i ⊗ₖ X i).mulVec z =
          star w ⬝ᵥ (∑ i, ((rayleighVec A v i : ℝ) : ℂ) • X i).mulVec w := by
        simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_dotProduct_kronecker_mulVec, ← star_dotProduct_mulVec_hermitian (hA i) v]; rfl
      have hz_eq : star z ⬝ᵥ (1 - ∑ i, A i ⊗ₖ X i).mulVec z =
          star w ⬝ᵥ (1 - ∑ i, ((rayleighVec A v i : ℝ) : ℂ) • X i).mulVec w := by
        rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, Matrix.sub_mulVec, Matrix.one_mulVec,
          dotProduct_sub]
      rwa [hz_eq] at hz_psd
  let M : Set (EuclideanSpace ℝ (Fin g)) := closure (convexHull ℝ (insert 0 K))
  have hM_sub : M ⊆ P := closure_minimal (convexHull_min hK_sub hP_conv) hP_closed
  have hpos_case : ∀ c' : ℝ, 0 < c' → (∀ x ∈ C, inner ℝ h x ≤ c') →
      (c' • (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, ((h i : ℝ) : ℂ) • X i).PosSemidef := by
    intro c' hc_pos hc'
    have hch_mem : c'⁻¹ • h ∈ M := by
      by_contra hmem
      obtain ⟨f, α, hfM, hfch⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ _).closure isClosed_closure hmem
      obtain ⟨u, hu⟩ := exists_euclidean_inner_eq_strongDual f
      simp_rw [← hu] at hfM hfch
      have h0M : (0 : EuclideanSpace ℝ (Fin g)) ∈ M :=
        subset_closure (subset_convexHull ℝ _ (Set.mem_insert 0 K))
      have hα_pos : 0 < α := by simpa using hfM 0 h0M
      let x : EuclideanSpace ℝ (Fin g) := α⁻¹ • u
      have hx_mem : x ∈ levelOneSet (freeSpectrahedron A 1) := by
        refine mem_levelOneSet_freeSpectrahedron_of_forall_inner_le hA fun v hv ↦ ?_
        have hray_M : rayleighVec A v ∈ M :=
          subset_closure (subset_convexHull ℝ _ (Set.mem_insert_of_mem 0 ⟨v, hv, rfl⟩))
        rw [inner_smul_left, RCLike.conj_to_real]
        exact (inv_mul_le_one₀ hα_pos).2 (le_of_lt (hfM (rayleighVec A v) hray_M))
      have hxc : inner ℝ h x ≤ c' := hc' x (hsub hx_mem)
      have hgt : c' < inner ℝ h x := by
        have h1 : inner ℝ h x = c' * (α⁻¹ * inner ℝ u (c'⁻¹ • h)) := by
          rw [inner_smul_right, inner_smul_right, real_inner_comm h u]; field_simp
        rw [h1]; exact lt_mul_of_one_lt_right hc_pos ((one_lt_inv_mul₀ hα_pos).2 hfch)
      linarith
    have hc_psd := (hM_sub hch_mem).smul (le_of_lt hc_pos)
    have hfinal : c' • (1 - ∑ i, (((c'⁻¹ • h) i : ℝ) : ℂ) • X i) =
        c' • (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, ((h i : ℝ) : ℂ) • X i := by
      rw [smul_sub, Finset.smul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext p q
      simp only [Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_inv]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (ne_of_gt hc_pos)),
        one_mul]
    rwa [hfinal] at hc_psd
  have htend : Filter.Tendsto (fun k : ℕ ↦ (c + 1 / ((k : ℝ) + 1)) •
      (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, ((h i : ℝ) : ℂ) • X i) Filter.atTop
      (nhds (c • (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, ((h i : ℝ) : ℂ) • X i)) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ((tendsto_const_nhds.add h0).smul tendsto_const_nhds).sub tendsto_const_nhds
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ ?_)
  have hk_pos : 0 < c + 1 / ((k : ℝ) + 1) := by positivity
  exact hpos_case _ hk_pos fun x hx ↦
    (hc x hx).trans (by linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity])

end MaxMatrixConvex

/-! ### Concrete `Fin 2` witnesses -/

section Witnesses

/-- The zero `2 × 2` matrix pair belongs to `matrixCube 2 2`. -/
theorem zero_mem_matrixCube_fin_two :
    (0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) ∈ matrixCube 2 2 := by
  rw [matrixCube_eq_freeSpectrahedron]; exact zero_mem_freeSpectrahedron _ _

/-- The zero `2 × 2` matrix pair belongs to `matrixDiamond 2 2`. -/
theorem zero_mem_matrixDiamond_fin_two :
    (0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) ∈ matrixDiamond 2 2 := by
  rw [matrixDiamond_eq_freeSpectrahedron]; exact zero_mem_freeSpectrahedron _ _

/-- `!₂[1, 1]` belongs to `levelOneSet (matrixCube 2 1)`. -/
theorem one_mem_levelOneSet_matrixCube_fin_two :
    (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ levelOneSet (matrixCube 2 1) := by
  rw [mem_matrixCube_fin_one_iff]; intro i; fin_cases i <;> simp

/-- `!₂[1, 1]` does not belong to `levelOneSet (matrixDiamond 2 1)`. -/
theorem one_notMem_levelOneSet_matrixDiamond_fin_two :
    (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∉ levelOneSet (matrixDiamond 2 1) := by
  rw [mem_matrixDiamond_fin_one_iff, Fin.sum_univ_two]; norm_num

/-- Separation witness: `matrixCube 2 2 ≠ matrixDiamond 2 2` via `(I₂, I₂)`. -/
theorem matrixCube_fin_two_ne_matrixDiamond_fin_two :
    matrixCube 2 2 ≠ matrixDiamond 2 2 := by
  intro heq
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  have hcube : X ∈ matrixCube 2 2 := by
    rw [mem_matrixCube_iff]
    refine ⟨fun _ ↦ Matrix.isHermitian_one, fun _ ↦ ?_⟩
    rw [sub_self]
    exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.one.add Matrix.PosSemidef.one⟩
  have hdiam : X ∈ matrixDiamond 2 2 := heq ▸ hcube
  rw [mem_matrixDiamond_iff] at hdiam
  have hpsd := hdiam.2 (fun _ : Fin 2 ↦ true)
  have hdiag : ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ∑ i : Fin 2, (if (fun _ : Fin 2 ↦ true) i then (1 : ℂ) else -1) • X i)
      (0 : Fin 2) (0 : Fin 2) = -1 := by
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Fin.sum_univ_two, ite_true, X]
    norm_num
  have hnn := hpsd.diag_nonneg (i := (0 : Fin 2))
  rw [hdiag] at hnn
  norm_num at hnn

end Witnesses

end PaperLib.Optimization.FreeSpectrahedra
