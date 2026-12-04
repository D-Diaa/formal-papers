/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Matrix Polyhedra, Implicit Equalities, and the Norm-Parameterized Hoffman Constant

This module develops foundational polyhedral geometry and norm-parameterized Hoffman error-bound
theory for finite-dimensional real linear inequality systems `A *ᵥ x ≤ b` (`A : Matrix (Fin m)
(Fin n) ℝ`, `b : Fin m → ℝ`):

1. **Matrix polyhedra, intersections, implicit equalities, and affine hulls**:
   `PaperLib.Optimization.isConvexPolyhedron_matrixPolyhedron`,
   `PaperLib.Optimization.matrixPolyhedron_inter_eq`,
   `PaperLib.Optimization.matrixPolyhedron_inter_eq_fin`, implicit equality constraints
   `PaperLib.Optimization.IsImplicitEquality`, active/inactive row submatrices
   `PaperLib.Optimization.implicitEqSubmatrix` and `PaperLib.Optimization.strictIneqSubmatrix`,
   strict interior point existence `PaperLib.Optimization.exists_strict_interior_point`,
   affine-span characterization `PaperLib.Optimization.affineSpan_matrixPolyhedron_eq`, direction
   kernel identity `PaperLib.Optimization.direction_affineSpan_matrixPolyhedron_eq`, dimension
   formula `PaperLib.Optimization.finrank_direction_affineSpan_matrixPolyhedron`, and
   full-dimensionality equivalence
   `PaperLib.Optimization.finrank_affineSpan_eq_iff_interior_nonempty`.
2. **Norm-parameterized Hoffman constant**: coordinatewise positive part
   `PaperLib.Optimization.posPartVec`, norm-induced point-to-set distance
   `PaperLib.Optimization.pointPolyhedronDist`, nearest-point attainment for closed nonempty sets
   `PaperLib.Optimization.exists_nearest_mem_of_isClosed`, admissible Hoffman constants
   `PaperLib.Optimization.hoffmanValidSet`, nonemptiness via Euclidean active-cone Carathéodory
   reduction and finite-dimensional norm equivalence
   `PaperLib.Optimization.hoffmanValidSet_nonempty`, the infimal Hoffman constant
   `PaperLib.Optimization.hoffmanConstant`, global error bound
   `PaperLib.Optimization.hoffman_bound`, zero/empty matrix vanishing
   (`PaperLib.Optimization.hoffmanConstant_zero`,
   `PaperLib.Optimization.hoffmanConstant_eq_zero_of_isEmpty`), and exact `1 × 1` evaluation
   `PaperLib.Optimization.hoffmanConstant_fin_one`.
3. **Supporting-hyperplane error bound for convex polyhedra**:
   `PaperLib.Optimization.exists_hoffman_supporting_hyperplane`: Hoffman's error bound for a
   nonnegative affine functional attaining zero on a convex polyhedron in a finite-dimensional
   real inner product space.

## Main definitions

- `PaperLib.Optimization.IsImplicitEquality`, `PaperLib.Optimization.implicitEqSubmatrix`,
  `PaperLib.Optimization.implicitEqRhs`, `PaperLib.Optimization.strictIneqSubmatrix`,
  `PaperLib.Optimization.strictIneqRhs`: implicit equality predicates and submatrix decompositions.
- `PaperLib.Optimization.posPartVec`, `PaperLib.Optimization.pointPolyhedronDist`:
  positive-part residual and point-to-polyhedron distance.
- `PaperLib.Optimization.hoffmanValidSet`, `PaperLib.Optimization.hoffmanConstant`:
  admissible error-bound constants and the norm-parameterized Hoffman constant.

## Main results

- `PaperLib.Optimization.isConvexPolyhedron_matrixPolyhedron`,
  `PaperLib.Optimization.matrixPolyhedron_inter_eq`,
  `PaperLib.Optimization.matrixPolyhedron_inter_eq_fin`: polyhedrality and finite row-concatenation
  closure for `Matrix.matrixPolyhedron`.
- `PaperLib.Optimization.exists_strict_interior_point`,
  `PaperLib.Optimization.affineSpan_matrixPolyhedron_eq`,
  `PaperLib.Optimization.direction_affineSpan_matrixPolyhedron_eq`,
  `PaperLib.Optimization.finrank_direction_affineSpan_matrixPolyhedron`,
  `PaperLib.Optimization.finrank_affineSpan_eq_iff_interior_nonempty`: strict interior points,
  affine span, direction kernel, rank-nullity dimension formula, and nonempty-interior criterion.
- `PaperLib.Optimization.exists_nearest_mem_of_isClosed`,
  `PaperLib.Optimization.pointPolyhedronDist_eq_zero_iff`: nearest-point attainment and distance
  zero characterization.
- `PaperLib.Optimization.hoffmanValidSet_nonempty`, `PaperLib.Optimization.hoffmanConstant_nonneg`,
  `PaperLib.Optimization.hoffmanConstant_mem_hoffmanValidSet`,
  `PaperLib.Optimization.hoffman_bound`, `PaperLib.Optimization.exists_nearest_mem_hoffman_bound`,
  `PaperLib.Optimization.hoffmanConstant_le_of_forall`,
  `PaperLib.Optimization.hoffmanConstant_le_iff`, `PaperLib.Optimization.hoffmanConstant_zero`,
  `PaperLib.Optimization.hoffmanConstant_eq_zero_of_isEmpty`,
  `PaperLib.Optimization.hoffmanConstant_fin_one`: existence, attainment, sharpness, and concrete
  evaluation of the norm-parameterized Hoffman constant.
- `PaperLib.Optimization.exists_hoffman_supporting_hyperplane`: Hoffman's supporting-hyperplane
  error bound for a nonnegative affine functional attaining zero on a convex polyhedron.

## References

- A. J. Hoffman, *On approximate solutions of systems of linear inequalities*, Journal of Research
  of the National Bureau of Standards **49** (1952), 263–265, `doi:10.6028/jres.049.027`.
- O. Güler, A. J. Hoffman, and U. G. Rothblum, *Approximations to solutions to systems of linear
  inequalities*, SIAM Journal on Matrix Analysis and Applications **16** (1995), no. 2, 688–696,
  `doi:10.1137/s0895479892237744`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, Berlin, 1998,
  `doi:10.1007/978-3-642-02431-3`.
- J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer,
  New York, 2000, `doi:10.1007/978-1-4612-1394-9`.
-/

public section

noncomputable section

open Metric Set
open scoped Matrix RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Matrix polyhedra, intersections, implicit equalities, and affine hulls -/

section MatrixPolyhedronGeometry

private def matrixRowAffine {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
  (LinearMap.proj i ∘ₗ A.mulVecLin).toContinuousLinearMap.toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (Fin n → ℝ) (b i)

private lemma matrixRowAffine_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : Fin n → ℝ) :
    matrixRowAffine A b i x = (A *ᵥ x) i - b i :=
  rfl

private lemma matrixPolyhedron_eq_setOf_rowAffine_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Matrix.matrixPolyhedron A b = {x : Fin n → ℝ | ∀ i, matrixRowAffine A b i x ≤ 0} := by
  ext x
  simp [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, matrixRowAffine_apply]

/-- Every matrix half-space polyhedron `Matrix.matrixPolyhedron A b` in `Fin n → ℝ` is a convex
polyhedron in the sense of `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_matrixPolyhedron {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron (Matrix.matrixPolyhedron A b) := by
  rw [matrixPolyhedron_eq_setOf_rowAffine_le]
  exact TauCeti.isConvexPolyhedron_setOf_forall (matrixRowAffine A b)

/-- The intersection of two matrix polyhedra in `Fin n → ℝ` equals the matrix polyhedron of
their row-stacked system `Matrix.fromRows A₁ A₂` with right-hand side `Sum.elim b₁ b₂`. -/
theorem matrixPolyhedron_inter_eq {m₁ m₂ n : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ) (b₂ : Fin m₂ → ℝ) :
    Matrix.matrixPolyhedron A₁ b₁ ∩ Matrix.matrixPolyhedron A₂ b₂ =
      Matrix.matrixPolyhedron (Matrix.fromRows A₁ A₂) (Sum.elim b₁ b₂) := by
  ext x
  simp only [Set.mem_inter_iff, Matrix.mem_matrixPolyhedron_iff, Pi.le_def,
    Matrix.fromRows_mulVec, Sum.forall, Sum.elim_inl, Sum.elim_inr]

/-- The intersection of two matrix polyhedra in `Fin n → ℝ` equals a single `Fin (m₁ + m₂)`
matrix polyhedron reindexed via `finSumFinEquiv`. -/
theorem matrixPolyhedron_inter_eq_fin {m₁ m₂ n : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ) (b₂ : Fin m₂ → ℝ) :
    Matrix.matrixPolyhedron A₁ b₁ ∩ Matrix.matrixPolyhedron A₂ b₂ =
      Matrix.matrixPolyhedron ((Matrix.fromRows A₁ A₂).submatrix finSumFinEquiv.symm id)
        ((Sum.elim b₁ b₂) ∘ finSumFinEquiv.symm) := by
  rw [matrixPolyhedron_inter_eq]
  ext x
  simp only [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, id_eq, Function.comp_apply]
  exact ⟨fun h k ↦ h (finSumFinEquiv.symm k), fun h i ↦ by simpa using h (finSumFinEquiv i)⟩

/-- Row `i` of `A *ᵥ x ≤ b` is an *implicit equality* if `(A *ᵥ x) i = b i` holds for every
`x ∈ Matrix.matrixPolyhedron A b`. -/
def IsImplicitEquality {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) : Prop :=
  ∀ x ∈ Matrix.matrixPolyhedron A b, (A *ᵥ x) i = b i

/-- Definitional equality for `PaperLib.Optimization.IsImplicitEquality`. -/
lemma isImplicitEquality_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) :
    IsImplicitEquality A b i = ∀ x ∈ Matrix.matrixPolyhedron A b, (A *ᵥ x) i = b i := by
  rfl

/-- Characterization of `PaperLib.Optimization.IsImplicitEquality`. -/
@[grind =]
lemma isImplicitEquality_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {i : Fin m} :
    IsImplicitEquality A b i ↔ ∀ x ∈ Matrix.matrixPolyhedron A b, (A *ᵥ x) i = b i :=
  Iff.rfl

/-- Submatrix of `A` consisting of rows that are implicit equalities on
`Matrix.matrixPolyhedron A b`. -/
def implicitEqSubmatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Matrix {i : Fin m // IsImplicitEquality A b i} (Fin n) ℝ :=
  A.submatrix Subtype.val id

/-- Definitional equality for `PaperLib.Optimization.implicitEqSubmatrix`. -/
lemma implicitEqSubmatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    implicitEqSubmatrix A b = A.submatrix Subtype.val id := by
  rfl

/-- Entry evaluation of `PaperLib.Optimization.implicitEqSubmatrix`. -/
@[simp, grind =]
lemma implicitEqSubmatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : {i : Fin m // IsImplicitEquality A b i}) (j : Fin n) :
    implicitEqSubmatrix A b i j = A i.val j := by
  rfl

/-- Right-hand side vector restricted to implicit-equality rows of `Matrix.matrixPolyhedron A b`. -/
def implicitEqRhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    {i : Fin m // IsImplicitEquality A b i} → ℝ :=
  b ∘ Subtype.val

/-- Definitional equality for `PaperLib.Optimization.implicitEqRhs`. -/
lemma implicitEqRhs_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    implicitEqRhs A b = b ∘ Subtype.val := by
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.implicitEqRhs`. -/
@[simp, grind =]
lemma implicitEqRhs_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : {i : Fin m // IsImplicitEquality A b i}) :
    implicitEqRhs A b i = b i.val := by
  rfl

/-- Submatrix of `A` consisting of rows that are not implicit equalities on
`Matrix.matrixPolyhedron A b`. -/
def strictIneqSubmatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Matrix {i : Fin m // ¬ IsImplicitEquality A b i} (Fin n) ℝ :=
  A.submatrix Subtype.val id

/-- Definitional equality for `PaperLib.Optimization.strictIneqSubmatrix`. -/
lemma strictIneqSubmatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    strictIneqSubmatrix A b = A.submatrix Subtype.val id := by
  rfl

/-- Entry evaluation of `PaperLib.Optimization.strictIneqSubmatrix`. -/
@[simp, grind =]
lemma strictIneqSubmatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : {i : Fin m // ¬ IsImplicitEquality A b i}) (j : Fin n) :
    strictIneqSubmatrix A b i j = A i.val j := by
  rfl

/-- Right-hand side vector restricted to non-implicit-equality rows of
`Matrix.matrixPolyhedron A b`. -/
def strictIneqRhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    {i : Fin m // ¬ IsImplicitEquality A b i} → ℝ :=
  b ∘ Subtype.val

/-- Definitional equality for `PaperLib.Optimization.strictIneqRhs`. -/
lemma strictIneqRhs_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    strictIneqRhs A b = b ∘ Subtype.val := by
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.strictIneqRhs`. -/
@[simp, grind =]
lemma strictIneqRhs_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : {i : Fin m // ¬ IsImplicitEquality A b i}) :
    strictIneqRhs A b i = b i.val := by
  rfl

/-- Every nonempty matrix polyhedron `Matrix.matrixPolyhedron A b` contains a point at which
all non-implicit-equality constraints hold strictly. -/
theorem exists_strict_interior_point {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hne : (Matrix.matrixPolyhedron A b).Nonempty) :
    ∃ x ∈ Matrix.matrixPolyhedron A b,
      ∀ i : Fin m, ¬ IsImplicitEquality A b i → (A *ᵥ x) i < b i := by
  obtain ⟨x, hx⟩ := hne.intrinsicInterior (Matrix.convex_matrixPolyhedron A b)
  obtain ⟨hxP, hx_lt⟩ := (TauCeti.mem_intrinsicInterior_iff_forall_lt (matrixRowAffine A b)
    (matrixPolyhedron_eq_setOf_rowAffine_le A b)).mp hx
  refine ⟨x, hxP, fun i hi ↦ ?_⟩
  rw [isImplicitEquality_iff] at hi
  push Not at hi
  obtain ⟨p, hp, hne_i⟩ := hi
  have hlt_p : matrixRowAffine A b i p < 0 := sub_lt_zero.mpr (lt_of_le_of_ne (hp i) hne_i)
  exact sub_lt_zero.mp (hx_lt i ⟨p, hp, hlt_p⟩)

/-- For a nonempty matrix polyhedron `Matrix.matrixPolyhedron A b`, its affine span in
`Fin n → ℝ` is cut out by the implicit equalities. -/
theorem affineSpan_matrixPolyhedron_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hne : (Matrix.matrixPolyhedron A b).Nonempty) :
    (affineSpan ℝ (Matrix.matrixPolyhedron A b) : Set (Fin n → ℝ)) =
      {x : Fin n → ℝ | ∀ i : Fin m, IsImplicitEquality A b i → (A *ᵥ x) i = b i} := by
  classical
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hx i hi
    let f : (Fin n → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj i ∘ₗ A.mulVecLin).toAffineMap
    have hagree : Set.EqOn f (AffineMap.const ℝ (Fin n → ℝ) (b i))
        (Matrix.matrixPolyhedron A b) := fun y hy ↦ hi y hy
    exact AffineMap.eqOn_affineSpan hagree hx
  · intro hx
    obtain ⟨x₀, hx₀, hx₀_lt⟩ := exists_strict_interior_point hne
    let M : ℝ := 1 + ∑ i : Fin m, |(A *ᵥ x) i - (A *ᵥ x₀) i|
    have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hM_le (i : Fin m) : (A *ᵥ x) i - (A *ᵥ x₀) i ≤ M := by
      have h1 : (A *ᵥ x) i - (A *ᵥ x₀) i ≤ |(A *ᵥ x) i - (A *ᵥ x₀) i| := le_abs_self _
      have h2 := Finset.single_le_sum (fun j _ ↦ abs_nonneg ((A *ᵥ x) j - (A *ᵥ x₀) j))
        (Finset.mem_univ i)
      linarith
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ ¬ IsImplicitEquality A b i
    have ht_exists : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S, t * M ≤ b i - (A *ᵥ x₀) i := by
      by_cases hS : S.Nonempty
      · let δ : ℝ := S.inf' hS fun i ↦ b i - (A *ᵥ x₀) i
        have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS).mpr fun i hi ↦
          sub_pos.mpr (hx₀_lt i (Finset.mem_filter.mp hi).2)
        refine ⟨δ / M, div_pos hδ_pos hM_pos, fun i hi ↦ ?_⟩
        rw [div_mul_cancel₀ _ hM_pos.ne']
        exact Finset.inf'_le (fun j ↦ b j - (A *ᵥ x₀) j) hi
      · exact ⟨1, zero_lt_one, fun i hi ↦ absurd ⟨i, hi⟩ hS⟩
    obtain ⟨t, ht_pos, htS⟩ := ht_exists
    let y : Fin n → ℝ := (1 - t) • x₀ + t • x
    have hy : y ∈ Matrix.matrixPolyhedron A b := by
      intro i
      have hlin : (A *ᵥ y) i = (1 - t) * (A *ᵥ x₀) i + t * (A *ᵥ x) i := by
        dsimp only [y]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        rfl
      rw [hlin]
      by_cases hi : IsImplicitEquality A b i
      · rw [hi x₀ hx₀, hx i hi]
        linarith
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hmul : t * ((A *ᵥ x) i - (A *ᵥ x₀) i) ≤ t * M :=
          mul_le_mul_of_nonneg_left (hM_le i) ht_pos.le
        linarith [htS i hiS]
    have hx_line : AffineMap.lineMap x₀ y t⁻¹ = x := by
      ext j
      simp only [AffineMap.lineMap_apply, y, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ht_pos.ne']
      ring
    rw [← hx_line]
    exact AffineMap.lineMap_mem t⁻¹ (subset_affineSpan ℝ _ hx₀) (subset_affineSpan ℝ _ hy)

/-- For a nonempty matrix polyhedron `Matrix.matrixPolyhedron A b`, the direction submodule of
its affine span equals the kernel of `implicitEqSubmatrix A b`. -/
theorem direction_affineSpan_matrixPolyhedron_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hne : (Matrix.matrixPolyhedron A b).Nonempty) :
    (affineSpan ℝ (Matrix.matrixPolyhedron A b)).direction =
      LinearMap.ker (implicitEqSubmatrix A b).mulVecLin := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_span : x₀ ∈ affineSpan ℝ (Matrix.matrixPolyhedron A b) :=
    subset_affineSpan ℝ _ hx₀
  ext v
  rw [direction_affineSpan, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    have hvx : v + x₀ ∈ affineSpan ℝ (Matrix.matrixPolyhedron A b) :=
      vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan hx₀_span hv
    have hvx' : ∀ i : Fin m, IsImplicitEquality A b i → (A *ᵥ (v + x₀)) i = b i := by
      have hmem : v + x₀ ∈ (affineSpan ℝ (Matrix.matrixPolyhedron A b) : Set (Fin n → ℝ)) := hvx
      rwa [affineSpan_matrixPolyhedron_eq ⟨x₀, hx₀⟩] at hmem
    ext ⟨i, hi⟩
    have h1 : (A *ᵥ (v + x₀)) i = b i := hvx' i hi
    have h2 : (A *ᵥ x₀) i = b i := hi x₀ hx₀
    rw [Matrix.mulVec_add, Pi.add_apply, h2] at h1
    simp only [implicitEqSubmatrix, Matrix.submatrix_apply, Matrix.mulVec, dotProduct,
      id_eq, Pi.zero_apply]
    linarith [show (A *ᵥ v) i = ∑ j, A i j * v j from rfl]
  · intro hv
    have hvx' : v + x₀ ∈ (affineSpan ℝ (Matrix.matrixPolyhedron A b) : Set (Fin n → ℝ)) := by
      rw [affineSpan_matrixPolyhedron_eq ⟨x₀, hx₀⟩]
      intro i hi
      have h1 : ((implicitEqSubmatrix A b) *ᵥ v) ⟨i, hi⟩ = 0 := congrFun hv ⟨i, hi⟩
      have h2 : (A *ᵥ x₀) i = b i := hi x₀ hx₀
      have h3 : (A *ᵥ v) i = 0 := by
        simpa [implicitEqSubmatrix, Matrix.mulVec, dotProduct] using h1
      rw [Matrix.mulVec_add, Pi.add_apply, h2, h3, zero_add]
    have hsub := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hvx' hx₀_span
    simpa using hsub

/-- For a nonempty matrix polyhedron `Matrix.matrixPolyhedron A b` in `Fin n → ℝ`, the dimension
of its affine span plus the rank of its implicit-equality submatrix equals `n`. -/
theorem finrank_direction_affineSpan_matrixPolyhedron {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hne : (Matrix.matrixPolyhedron A b).Nonempty) :
    Module.finrank ℝ (affineSpan ℝ (Matrix.matrixPolyhedron A b)).direction +
      (implicitEqSubmatrix A b).rank = n := by
  rw [direction_affineSpan_matrixPolyhedron_eq hne]
  have h := LinearMap.finrank_range_add_finrank_ker (implicitEqSubmatrix A b).mulVecLin
  rw [Module.finrank_fin_fun ℝ] at h
  change Module.finrank ℝ (LinearMap.ker (implicitEqSubmatrix A b).mulVecLin) +
    Module.finrank ℝ (LinearMap.range (implicitEqSubmatrix A b).mulVecLin) = n
  linarith

/-- A nonempty matrix polyhedron in `Fin n → ℝ` has full affine-span dimension `n` if and only
if its topological interior is nonempty. -/
theorem finrank_affineSpan_eq_iff_interior_nonempty {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hne : (Matrix.matrixPolyhedron A b).Nonempty) :
    Module.finrank ℝ (affineSpan ℝ (Matrix.matrixPolyhedron A b)).direction = n ↔
      (interior (Matrix.matrixPolyhedron A b)).Nonempty := by
  rw [(Matrix.convex_matrixPolyhedron A b).interior_nonempty_iff_affineSpan_eq_top,
    ← AffineSubspace.direction_eq_top_iff_of_nonempty (hne.affineSpan ℝ)]
  constructor
  · intro hdim
    apply Submodule.eq_top_of_finrank_eq
    rwa [Module.finrank_fin_fun ℝ]
  · intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun ℝ]

end MatrixPolyhedronGeometry

/-! ### 2. Positive-part residual, point-to-polyhedron distance, and Hoffman constant -/

section HoffmanConstant

/-- Coordinatewise nonnegative part `i ↦ max (v i) 0` of a vector `v : Fin m → ℝ`. -/
def posPartVec {m : ℕ} (v : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ max (v i) 0

/-- Definitional equality for `PaperLib.Optimization.posPartVec`. -/
lemma posPartVec_def {m : ℕ} (v : Fin m → ℝ) :
    posPartVec v = fun i ↦ max (v i) 0 := by
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.posPartVec`. -/
@[simp, grind =]
lemma posPartVec_apply {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    posPartVec v i = max (v i) 0 := by
  rfl

/-- Every coordinate of `PaperLib.Optimization.posPartVec v` is nonnegative. -/
lemma posPartVec_nonneg {m : ℕ} (v : Fin m → ℝ) :
    0 ≤ posPartVec v :=
  fun i ↦ le_max_right (v i) 0

/-- The positive-part vector `posPartVec v` vanishes if and only if `v ≤ 0`. -/
lemma posPartVec_eq_zero_iff {m : ℕ} {v : Fin m → ℝ} :
    posPartVec v = 0 ↔ v ≤ 0 := by
  simp only [funext_iff, posPartVec_apply, Pi.zero_apply, max_eq_right_iff, Pi.le_def]

/-- The residual positive part `posPartVec (A *ᵥ u - b)` vanishes if and only if `u` belongs
to `Matrix.matrixPolyhedron A b`. -/
lemma posPartVec_sub_eq_zero_iff_mem_matrixPolyhedron {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {u : Fin n → ℝ} :
    posPartVec (A *ᵥ u - b) = 0 ↔ u ∈ Matrix.matrixPolyhedron A b := by
  rw [posPartVec_eq_zero_iff, sub_nonpos, Matrix.mem_matrixPolyhedron_iff]

/-- Distance from `u : Fin n → ℝ` to a subset `P : Set (Fin n → ℝ)` measured through the normed
space `(X, eX)`. -/
def pointPolyhedronDist {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (P : Set (Fin n → ℝ)) (u : Fin n → ℝ) : ℝ :=
  sInf ((fun x ↦ ‖eX (u - x)‖) '' P)

/-- Definitional equality for `PaperLib.Optimization.pointPolyhedronDist`. -/
lemma pointPolyhedronDist_def {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (P : Set (Fin n → ℝ)) (u : Fin n → ℝ) :
    pointPolyhedronDist eX P u = sInf ((fun x ↦ ‖eX (u - x)‖) '' P) := by
  rfl

private lemma bddBelow_image_norm_sub {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (P : Set (Fin n → ℝ)) (u : Fin n → ℝ) :
    BddBelow ((fun x ↦ ‖eX (u - x)‖) '' P) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _⟩

/-- The point-to-set distance `pointPolyhedronDist eX P u` is always nonnegative. -/
theorem pointPolyhedronDist_nonneg {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (P : Set (Fin n → ℝ)) (u : Fin n → ℝ) :
    0 ≤ pointPolyhedronDist eX P u :=
  Real.sInf_nonneg <| by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _

/-- Any point `x ∈ P` upper-bounds `pointPolyhedronDist eX P u` by `‖eX (u - x)‖`. -/
theorem pointPolyhedronDist_le {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) {P : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ P)
    (u : Fin n → ℝ) :
    pointPolyhedronDist eX P u ≤ ‖eX (u - x)‖ :=
  csInf_le (bddBelow_image_norm_sub eX P u) ⟨x, hx, rfl⟩

/-- If every `x ∈ P` satisfies `c ≤ ‖eX (u - x)‖` and `P` is nonempty, then
`c ≤ pointPolyhedronDist eX P u`. -/
theorem le_pointPolyhedronDist {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) {P : Set (Fin n → ℝ)} (hne : P.Nonempty)
    {u : Fin n → ℝ} {c : ℝ} (hc : ∀ x ∈ P, c ≤ ‖eX (u - x)‖) :
    c ≤ pointPolyhedronDist eX P u :=
  le_csInf (hne.image _) <| by rintro _ ⟨x, hx, rfl⟩; exact hc x hx

/-- If `u ∈ P`, then `pointPolyhedronDist eX P u = 0`. -/
theorem pointPolyhedronDist_eq_zero_of_mem {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) {P : Set (Fin n → ℝ)} {u : Fin n → ℝ}
    (hu : u ∈ P) :
    pointPolyhedronDist eX P u = 0 :=
  le_antisymm ((pointPolyhedronDist_le eX hu u).trans (by simp))
    (pointPolyhedronDist_nonneg eX P u)

/-- Every closed nonempty subset `P : Set (Fin n → ℝ)` attains its infimal `eX`-distance to any
point `u : Fin n → ℝ`. -/
theorem exists_nearest_mem_of_isClosed {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) {P : Set (Fin n → ℝ)} (hP : IsClosed P)
    (hne : P.Nonempty) (u : Fin n → ℝ) :
    ∃ x ∈ P, ‖eX (u - x)‖ = pointPolyhedronDist eX P u := by
  have hfinX : FiniteDimensional ℝ X := eX.finiteDimensional
  have hpropX : ProperSpace X := FiniteDimensional.proper_real X
  let eC : (Fin n → ℝ) ≃L[ℝ] X := eX.toContinuousLinearEquiv
  let f : (Fin n → ℝ) → ℝ := fun x ↦ ‖eX (u - x)‖
  have hf_cont : Continuous f := by
    have heq : f = fun x ↦ ‖eC (u - x)‖ := rfl
    rw [heq]
    fun_prop
  have hdist (y : Fin n → ℝ) : dist (eC y) (eX u) = f y := by
    rw [dist_eq_norm, show eC y - eX u = -eX (u - y) by simp [eC, map_sub], norm_neg]
  obtain ⟨x₀, hx₀⟩ := hne
  let r : ℝ := f x₀
  let K : Set (Fin n → ℝ) := P ∩ eC ⁻¹' Metric.closedBall (eX u) r
  have hK_compact : IsCompact K := by
    have hball : IsCompact (eC ⁻¹' Metric.closedBall (eX u) r) :=
      eC.toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (eX u) r)
    exact hball.inter_left hP
  have hx₀_K : x₀ ∈ K := ⟨hx₀, by rw [Set.mem_preimage, Metric.mem_closedBall, hdist]⟩
  obtain ⟨x, hxK, hx_min⟩ := hK_compact.exists_isMinOn ⟨x₀, hx₀_K⟩ hf_cont.continuousOn
  refine ⟨x, hxK.1, ?_⟩
  have hle_all : ∀ y ∈ P, f x ≤ f y := fun y hy ↦ by
    by_cases hyr : f y ≤ r
    · exact hx_min ⟨hy, by rwa [Set.mem_preimage, Metric.mem_closedBall, hdist]⟩
    · exact (hx_min hx₀_K).trans (not_le.mp hyr).le
  exact (le_antisymm (le_pointPolyhedronDist eX ⟨x₀, hx₀⟩ hle_all)
    (pointPolyhedronDist_le eX hxK.1 u) : f x = pointPolyhedronDist eX P u)

/-- For a closed nonempty subset `P : Set (Fin n → ℝ)`, `pointPolyhedronDist eX P u = 0` holds
if and only if `u ∈ P`. -/
theorem pointPolyhedronDist_eq_zero_iff {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) {P : Set (Fin n → ℝ)} (hP : IsClosed P)
    (hne : P.Nonempty) (u : Fin n → ℝ) :
    pointPolyhedronDist eX P u = 0 ↔ u ∈ P := by
  refine ⟨fun h0 ↦ ?_, pointPolyhedronDist_eq_zero_of_mem eX⟩
  obtain ⟨x, hxP, hx_eq⟩ := exists_nearest_mem_of_isClosed eX hP hne u
  rw [h0, norm_eq_zero, eX.map_eq_zero_iff, sub_eq_zero] at hx_eq
  rwa [hx_eq]

/-- The set of valid global Hoffman constants `H ≥ 0` for `A : Matrix (Fin m) (Fin n) ℝ`
with respect to `(X, eX)` and `(Y, eY)`. -/
def hoffmanValidSet {m n : ℕ} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) : Set ℝ :=
  {H : ℝ | 0 ≤ H ∧ ∀ (b : Fin m → ℝ), (Matrix.matrixPolyhedron A b).Nonempty →
    ∀ (u : Fin n → ℝ),
      pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) u ≤
        H * ‖eY (posPartVec (A *ᵥ u - b))‖}

/-- Definitional equality for `PaperLib.Optimization.hoffmanValidSet`. -/
lemma hoffmanValidSet_def {m n : ℕ} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    hoffmanValidSet eX eY A =
      {H : ℝ | 0 ≤ H ∧ ∀ (b : Fin m → ℝ), (Matrix.matrixPolyhedron A b).Nonempty →
        ∀ (u : Fin n → ℝ),
          pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) u ≤
            H * ‖eY (posPartVec (A *ᵥ u - b))‖} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.hoffmanValidSet`. -/
@[grind =]
lemma mem_hoffmanValidSet_iff {m n : ℕ} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {eX : (Fin n → ℝ) ≃ₗ[ℝ] X} {eY : (Fin m → ℝ) ≃ₗ[ℝ] Y}
    {A : Matrix (Fin m) (Fin n) ℝ} {H : ℝ} :
    H ∈ hoffmanValidSet eX eY A ↔
      0 ≤ H ∧ ∀ (b : Fin m → ℝ), (Matrix.matrixPolyhedron A b).Nonempty →
        ∀ (u : Fin n → ℝ),
          pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) u ≤
            H * ‖eY (posPartVec (A *ᵥ u - b))‖ :=
  Iff.rfl

private lemma bddBelow_hoffmanValidSet {m n : ℕ} {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    BddBelow (hoffmanValidSet eX eY A) :=
  ⟨0, fun _ hH ↦ (mem_hoffmanValidSet_iff.mp hH).1⟩

private theorem exists_norm_sum_smul_ge_of_linearIndependent {n m : ℕ}
    (J : Finset (Fin m)) (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hJ : LinearIndependent ℝ (fun j : J ↦ a j.1)) :
    ∃ c > 0, ∀ μ : Fin m → ℝ,
      Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ c * ‖∑ j ∈ J, μ j • a j‖ := by
  classical
  by_cases hne : J.Nonempty
  · have : Nonempty J := hne.to_subtype
    let T : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ ∑ j : J, w j • a j.1
          map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
    have hT_inj : ∀ w : EuclideanSpace ℝ J, T w = 0 → w = 0 := fun w hw ↦ by
      ext j
      exact (Fintype.linearIndependent_iff.mp hJ) (fun k ↦ w k)
        (by simpa [T, Fintype.linearCombination_apply] using hw) j
    obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ J) 1).exists_isMinOn
        ⟨EuclideanSpace.single ⟨j₀, hj₀⟩ (1 : ℝ), by simp [PiLp.norm_single]⟩
        (continuous_norm.comp T.continuous).continuousOn
    have hδ_pos : 0 < ‖T w₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hw0 : w₀ = 0 := hT_inj w₀ h0
      rw [Metric.mem_sphere, hw0, dist_zero_right, norm_zero] at hw₀_mem
      norm_num at hw₀_mem
    refine ⟨‖T w₀‖⁻¹, inv_pos.mpr hδ_pos, fun μ ↦ ?_⟩
    let w : EuclideanSpace ℝ J := (WithLp.equiv 2 (J → ℝ)).symm fun j : J ↦ μ j.1
    have hw_norm : ‖w‖ = Real.sqrt (∑ j ∈ J, (μ j) ^ 2) := by
      rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort J fun j ↦ (μ j) ^ 2]
      exact congrArg Real.sqrt <|
        Finset.sum_congr rfl fun _ _ ↦ by simp [w, Real.norm_eq_abs, sq_abs]
    have hTw : T w = ∑ j ∈ J, μ j • a j := Finset.sum_coe_sort J fun j ↦ μ j • a j
    rw [← hw_norm, ← hTw]
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hunit : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ J) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hwn_pos.ne']
      have hle : ‖T w₀‖ ≤ ‖w‖⁻¹ * ‖T w‖ := by
        simpa [map_smul, norm_smul, norm_inv, norm_norm] using hw₀_min hunit
      have hmul : ‖T w₀‖ * ‖w‖ ≤ ‖T w‖ := by
        have h := mul_le_mul_of_nonneg_right hle hwn_pos.le
        rwa [mul_comm (‖w‖⁻¹), mul_assoc, inv_mul_cancel₀ hwn_pos.ne', mul_one] at h
      calc ‖w‖ = ‖T w₀‖⁻¹ * (‖T w₀‖ * ‖w‖) := (inv_mul_cancel_left₀ hδ_pos.ne' _).symm
        _ ≤ ‖T w₀‖⁻¹ * ‖T w‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ_pos.le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun _ ↦ by simp [hne]⟩

private theorem exists_euclidean_hoffman_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ C > 0, ∀ (b : Fin m → ℝ), (Matrix.matrixPolyhedron A b).Nonempty →
      ∀ (u : Fin n → ℝ), ∃ p ∈ Matrix.matrixPolyhedron A b,
        ‖(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm (u - p)‖ ≤
          C * ‖(WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm (posPartVec (A *ᵥ u - b))‖ := by
  classical
  let φX : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let φY : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  let a : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ φX (A i)
  have hinner_eq (i : Fin m) (x : Fin n → ℝ) : ⟪a i, φX x⟫ = (A *ᵥ x) i := by
    rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  have hbound : ∀ J : Finset (Fin m), ∃ cJ > 0,
      LinearIndependent ℝ (fun j : J ↦ a j.1) →
        ∀ μ : Fin m → ℝ, Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ cJ * ‖∑ j ∈ J, μ j • a j‖ :=
    fun J ↦ by
      by_cases hJ : LinearIndependent ℝ (fun j : J ↦ a j.1)
      · obtain ⟨cJ, hcJ_pos, hcJ⟩ := exists_norm_sum_smul_ge_of_linearIndependent J a hJ
        exact ⟨cJ, hcJ_pos, fun _ ↦ hcJ⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hJ⟩
  choose cJ hcJ_pos hcJ using hbound
  let C : ℝ := 1 + ∑ J : Finset (Fin m), cJ J
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun J _ ↦ (hcJ_pos J).le)
  have hcJ_le (J : Finset (Fin m)) : cJ J ≤ C := by
    have := Finset.single_le_sum (fun K _ ↦ (hcJ_pos K).le) (Finset.mem_univ J)
    linarith
  refine ⟨C, hC_pos, fun b hne u ↦ ?_⟩
  let P_E : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ i : Fin m, ⟪a i, y⟫ ≤ b i}
  have hP_E : TauCeti.IsConvexPolyhedron P_E := TauCeti.isConvexPolyhedron_halfspaceInter a b
  have hne_E : P_E.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨φX x₀, fun i ↦ ?_⟩
    rw [hinner_eq]
    exact hx₀ i
  let p_E : EuclideanSpace ℝ (Fin n) :=
    GameTheory.hilbertProjection P_E hne_E hP_E.isClosed.isComplete hP_E.convex (φX u)
  have hp_E : p_E ∈ P_E :=
    GameTheory.hilbertProjection_mem P_E hne_E hP_E.isClosed.isComplete hP_E.convex (φX u)
  let p : Fin n → ℝ := φX.symm p_E
  have hp : p ∈ Matrix.matrixPolyhedron A b := fun i ↦ by
    have h1 := hp_E i
    rw [← φX.apply_symm_apply p_E, hinner_eq] at h1
    exact h1
  refine ⟨p, hp, ?_⟩
  obtain ⟨c₀, hc₀_nonneg, hc₀_inact, hv_sum⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero a b hp_E
      fun y hy ↦ GameTheory.inner_hilbertProjection_le_zero hne_E hP_E.isClosed.isComplete
        hP_E.convex (φX u) hy
  obtain ⟨J, μ, hJli, hμ_nonneg, -, hμ_supp, hvμ⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq hc₀_nonneg hv_sum
  have hμ_active (j : Fin m) : μ j * (⟪a j, p_E⟫ - b j) = 0 := by
    rcases (hp_E j).eq_or_lt with heq | hlt
    · simp [heq]
    · simp [hμ_supp j (hc₀_inact j hlt)]
  have hres_norm :
      Real.sqrt (∑ i : Fin m, (max 0 (⟪a i, φX u⟫ - b i)) ^ 2) =
        ‖φY (posPartVec (A *ᵥ u - b))‖ := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hinner_eq, max_comm, Real.norm_eq_abs, sq_abs]
    rfl
  have hsq : ‖φX u - p_E‖ ^ 2 ≤
      C * ‖φX u - p_E‖ * ‖φY (posPartVec (A *ᵥ u - b))‖ := by
    have hinner : ‖φX u - p_E‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, φX u⟫ - b j) := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪φX u - p_E, φX u - p_E⟫ = ⟪∑ j ∈ J, μ j • a j, φX u - p_E⟫ by rw [hvμ], sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_left, inner_sub_right]; linarith [hμ_active j]
    have hmu_bound : Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ C * ‖φX u - p_E‖ :=
      (hcJ J hJli μ).trans <| by
        rw [← hvμ]; exact mul_le_mul_of_nonneg_right (hcJ_le J) (norm_nonneg _)
    calc ‖φX u - p_E‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, φX u⟫ - b j) := hinner
      _ ≤ ∑ j ∈ J, μ j * max 0 (⟪a j, φX u⟫ - b j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) (hμ_nonneg j)
      _ ≤ Real.sqrt (∑ j ∈ J, (μ j) ^ 2) *
            Real.sqrt (∑ j ∈ J, (max 0 (⟪a j, φX u⟫ - b j)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt J μ (fun j ↦ max 0 (⟪a j, φX u⟫ - b j))
      _ ≤ (C * ‖φX u - p_E‖) * Real.sqrt (∑ i : Fin m, (max 0 (⟪a i, φX u⟫ - b i)) ^ 2) :=
          mul_le_mul hmu_bound (Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            sq_nonneg _)) (Real.sqrt_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))
      _ = C * ‖φX u - p_E‖ * ‖φY (posPartVec (A *ᵥ u - b))‖ := by rw [hres_norm]
  have hdiff_eq : φX (u - p) = φX u - p_E := by
    simp [p, map_sub]
  change ‖φX (u - p)‖ ≤ C * ‖φY (posPartVec (A *ᵥ u - b))‖
  rw [hdiff_eq]
  by_cases h0 : ‖φX u - p_E‖ = 0
  · rw [h0]; exact mul_nonneg hC_pos.le (norm_nonneg _)
  · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- For any matrix `A : Matrix (Fin m) (Fin n) ℝ` and any norms on `Fin n → ℝ` and `Fin m → ℝ`
presented via `eX` and `eY`, the set `hoffmanValidSet eX eY A` of global Hoffman constants is
nonempty. -/
theorem hoffmanValidSet_nonempty {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (hoffmanValidSet eX eY A).Nonempty := by
  let φX : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let φY : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  have hfinY : FiniteDimensional ℝ Y := eY.finiteDimensional
  let LX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X := (φX.symm.trans eX).toContinuousLinearEquiv
  let LY : Y ≃L[ℝ] EuclideanSpace ℝ (Fin m) := (eY.symm.trans φY).toContinuousLinearEquiv
  let cX : ℝ := ‖(LX : EuclideanSpace ℝ (Fin n) →L[ℝ] X)‖
  let cY : ℝ := ‖(LY : Y →L[ℝ] EuclideanSpace ℝ (Fin m))‖
  have hcX : 0 ≤ cX := norm_nonneg _
  have hcY : 0 ≤ cY := norm_nonneg _
  obtain ⟨C, hC_pos, hC⟩ := exists_euclidean_hoffman_bound A
  refine ⟨cX * C * cY, mem_hoffmanValidSet_iff.mpr
    ⟨mul_nonneg (mul_nonneg hcX hC_pos.le) hcY, fun b hne u ↦ ?_⟩⟩
  obtain ⟨p, hp, hp_bound⟩ := hC b hne u
  have hx_norm : ‖eX (u - p)‖ ≤ cX * ‖φX (u - p)‖ := by
    have heq : eX (u - p) = (LX : EuclideanSpace ℝ (Fin n) →L[ℝ] X) (φX (u - p)) := by
      simp [LX]
    rw [heq]
    exact ContinuousLinearMap.le_opNorm _ _
  have hy_norm : ‖φY (posPartVec (A *ᵥ u - b))‖ ≤ cY * ‖eY (posPartVec (A *ᵥ u - b))‖ := by
    have heq : φY (posPartVec (A *ᵥ u - b)) =
        (LY : Y →L[ℝ] EuclideanSpace ℝ (Fin m)) (eY (posPartVec (A *ᵥ u - b))) := by
      simp [LY]
    rw [heq]
    exact ContinuousLinearMap.le_opNorm _ _
  calc pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) u
      ≤ ‖eX (u - p)‖ := pointPolyhedronDist_le eX hp u
    _ ≤ cX * ‖φX (u - p)‖ := hx_norm
    _ ≤ cX * (C * ‖φY (posPartVec (A *ᵥ u - b))‖) := mul_le_mul_of_nonneg_left hp_bound hcX
    _ ≤ cX * (C * (cY * ‖eY (posPartVec (A *ᵥ u - b))‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_norm hC_pos.le) hcX
    _ = (cX * C * cY) * ‖eY (posPartVec (A *ᵥ u - b))‖ := by ring

/-- The sharp global Hoffman constant `hoffmanConstant eX eY A` of `A : Matrix (Fin m) (Fin n) ℝ`
with respect to the normed spaces `(X, eX)` and `(Y, eY)`, defined as the infimum of all valid
nonnegative Hoffman constants. -/
def hoffmanConstant {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf (hoffmanValidSet eX eY A)

/-- Definitional equality for `PaperLib.Optimization.hoffmanConstant`. -/
lemma hoffmanConstant_def {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    hoffmanConstant eX eY A = sInf (hoffmanValidSet eX eY A) := by
  rfl

/-- The Hoffman constant `hoffmanConstant eX eY A` is always nonnegative. -/
theorem hoffmanConstant_nonneg {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ hoffmanConstant eX eY A :=
  Real.sInf_nonneg fun _ hH ↦ (mem_hoffmanValidSet_iff.mp hH).1

/-- The infimal Hoffman constant `hoffmanConstant eX eY A` is itself a valid Hoffman constant. -/
theorem hoffmanConstant_mem_hoffmanValidSet {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    hoffmanConstant eX eY A ∈ hoffmanValidSet eX eY A := by
  rw [mem_hoffmanValidSet_iff]
  refine ⟨hoffmanConstant_nonneg eX eY A, fun b hne u ↦ ?_⟩
  let d : ℝ := pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) u
  let r : ℝ := ‖eY (posPartVec (A *ᵥ u - b))‖
  change d ≤ hoffmanConstant eX eY A * r
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
  · obtain ⟨H₀, hH₀⟩ := hoffmanValidSet_nonempty eX eY A
    have hd_le : d ≤ 0 := by
      simpa [d, r, ← hr0] using (mem_hoffmanValidSet_iff.mp hH₀).2 b hne u
    have hd_eq : d = 0 := le_antisymm hd_le (pointPolyhedronDist_nonneg eX _ u)
    rw [hd_eq, ← hr0, mul_zero]
  · have hdiv_le : d / r ≤ hoffmanConstant eX eY A := by
      refine le_csInf (hoffmanValidSet_nonempty eX eY A) fun H hH ↦ ?_
      exact (div_le_iff₀ hr_pos).mpr ((mem_hoffmanValidSet_iff.mp hH).2 b hne u)
    exact (div_le_iff₀ hr_pos).mp hdiv_le

/-- **Hoffman's global linear error bound.** For any matrix `A : Matrix (Fin m) (Fin n) ℝ`,
any `b : Fin m → ℝ` such that `P = Matrix.matrixPolyhedron A b` is nonempty, and any
`u : Fin n → ℝ`, the `eX`-distance from `u` to `P` is bounded by
`hoffmanConstant eX eY A * ‖eY (posPartVec (A *ᵥ u - b))‖`. -/
theorem hoffman_bound {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ}
    (hne : (Matrix.matrixPolyhedron A b).Nonempty) (u : Fin n → ℝ) :
    pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) u ≤
      hoffmanConstant eX eY A * ‖eY (posPartVec (A *ᵥ u - b))‖ :=
  (mem_hoffmanValidSet_iff.mp (hoffmanConstant_mem_hoffmanValidSet eX eY A)).2 b hne u

/-- **Attained Hoffman error bound.** For any matrix `A : Matrix (Fin m) (Fin n) ℝ`, any `b` with
`P = Matrix.matrixPolyhedron A b` nonempty, and any `u : Fin n → ℝ`, there exists `x ∈ P` such
that `‖eX (u - x)‖ ≤ hoffmanConstant eX eY A * ‖eY (posPartVec (A *ᵥ u - b))‖`. -/
theorem exists_nearest_mem_hoffman_bound {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ}
    (hne : (Matrix.matrixPolyhedron A b).Nonempty) (u : Fin n → ℝ) :
    ∃ x ∈ Matrix.matrixPolyhedron A b,
      ‖eX (u - x)‖ ≤ hoffmanConstant eX eY A * ‖eY (posPartVec (A *ᵥ u - b))‖ := by
  obtain ⟨x, hxP, hx_eq⟩ :=
    exists_nearest_mem_of_isClosed eX (Matrix.isClosed_matrixPolyhedron A b) hne u
  exact ⟨x, hxP, hx_eq.trans_le (hoffman_bound eX eY A hne u)⟩

/-- Any nonnegative constant `H` satisfying the Hoffman inequality for all feasible `b` and
all `u` bounds `hoffmanConstant eX eY A` from above. -/
theorem hoffmanConstant_le_of_forall {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ (b : Fin m → ℝ), (Matrix.matrixPolyhedron A b).Nonempty →
      ∀ (u : Fin n → ℝ),
        pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) u ≤
          H * ‖eY (posPartVec (A *ᵥ u - b))‖) :
    hoffmanConstant eX eY A ≤ H :=
  csInf_le (bddBelow_hoffmanValidSet eX eY A) (mem_hoffmanValidSet_iff.mpr ⟨hH0, hH⟩)

/-- A real number `H` satisfies `hoffmanConstant eX eY A ≤ H` if and only if
`H ∈ hoffmanValidSet eX eY A`. -/
theorem hoffmanConstant_le_iff {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) {H : ℝ} :
    hoffmanConstant eX eY A ≤ H ↔ H ∈ hoffmanValidSet eX eY A := by
  refine ⟨fun hle ↦ mem_hoffmanValidSet_iff.mpr ?_, csInf_le (bddBelow_hoffmanValidSet eX eY A)⟩
  refine ⟨(hoffmanConstant_nonneg eX eY A).trans hle, fun b hne u ↦ ?_⟩
  exact (hoffman_bound eX eY A hne u).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- The Hoffman constant of the zero matrix vanishes for all norm choices. -/
theorem hoffmanConstant_zero {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y) :
    hoffmanConstant eX eY (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  refine le_antisymm ?_ (hoffmanConstant_nonneg eX eY 0)
  refine hoffmanConstant_le_of_forall eX eY 0 le_rfl fun b hne u ↦ ?_
  obtain ⟨x, hx⟩ := hne
  have hb : 0 ≤ b := by simpa [Matrix.mem_matrixPolyhedron_iff] using hx
  have hu : u ∈ Matrix.matrixPolyhedron (0 : Matrix (Fin m) (Fin n) ℝ) b := by
    simpa [Matrix.mem_matrixPolyhedron_iff] using hb
  rw [pointPolyhedronDist_eq_zero_of_mem eX hu, zero_mul]

/-- When `m = 0` or `n = 0`, every `m × n` matrix is zero and its Hoffman constant vanishes. -/
theorem hoffmanConstant_eq_zero_of_isEmpty {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) (h : m = 0 ∨ n = 0) :
    hoffmanConstant eX eY A = 0 := by
  rcases h with rfl | rfl
  · have hA : A = 0 := by ext i j; exact Fin.elim0 i
    rw [hA, hoffmanConstant_zero]
  · have hA : A = 0 := by ext i j; exact Fin.elim0 j
    rw [hA, hoffmanConstant_zero]

private lemma norm_fin_one (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by
  have hv : v = fun _ : Fin 1 ↦ v 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [hv, pi_norm_const, Real.norm_eq_abs]

/-- **Concrete `1 × 1` Hoffman constant witness.** For a `1 × 1` matrix `A` with nonzero entry
`A 0 0 ≠ 0`, the Hoffman constant with respect to the standard supremum norms on `Fin 1 → ℝ`
equals `|A 0 0|⁻¹`. -/
theorem hoffmanConstant_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : A 0 0 ≠ 0) :
    hoffmanConstant (LinearEquiv.refl ℝ (Fin 1 → ℝ)) (LinearEquiv.refl ℝ (Fin 1 → ℝ)) A =
      |A 0 0|⁻¹ := by
  let e₁ : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) := LinearEquiv.refl ℝ (Fin 1 → ℝ)
  let a : ℝ := A 0 0
  have ha : a ≠ 0 := hA
  have ha_abs_pos : 0 < |a| := abs_pos.mpr ha
  have hmulVec (x : Fin 1 → ℝ) : (A *ᵥ x) 0 = a * x 0 := by
    simp [Matrix.mulVec, dotProduct, a]
  change hoffmanConstant e₁ e₁ A = |a|⁻¹
  refine le_antisymm ?_ ?_
  · refine hoffmanConstant_le_of_forall e₁ e₁ A (inv_nonneg.mpr ha_abs_pos.le) fun b _ u ↦ ?_
    by_cases hu : a * u 0 ≤ b 0
    · have hu_mem : u ∈ Matrix.matrixPolyhedron A b := fun i ↦ by
        rw [Fin.eq_zero i, hmulVec]
        exact hu
      rw [pointPolyhedronDist_eq_zero_of_mem e₁ hu_mem]
      exact mul_nonneg (inv_nonneg.mpr ha_abs_pos.le) (norm_nonneg _)
    · push Not at hu
      let x : Fin 1 → ℝ := fun _ ↦ b 0 / a
      have hx_mem : x ∈ Matrix.matrixPolyhedron A b := fun i ↦ by
        rw [Fin.eq_zero i, hmulVec]
        exact (mul_div_cancel₀ (b 0) ha).le
      have hdist_le :
          pointPolyhedronDist e₁ (Matrix.matrixPolyhedron A b) u ≤ |u 0 - b 0 / a| := by
        simpa [e₁, norm_fin_one, x] using pointPolyhedronDist_le e₁ hx_mem u
      have hsub_eq : u 0 - b 0 / a = (a * u 0 - b 0) / a := by
        field_simp [ha]
      have hres_norm : ‖e₁ (posPartVec (A *ᵥ u - b))‖ = a * u 0 - b 0 := by
        simp only [e₁, LinearEquiv.refl_apply, norm_fin_one, posPartVec_apply, Pi.sub_apply,
          hmulVec]
        rw [abs_of_nonneg (le_max_right _ _), max_eq_left (sub_nonneg.mpr hu.le)]
      calc pointPolyhedronDist e₁ (Matrix.matrixPolyhedron A b) u
          ≤ |u 0 - b 0 / a| := hdist_le
        _ = |(a * u 0 - b 0) / a| := by rw [hsub_eq]
        _ = |a|⁻¹ * |a * u 0 - b 0| := by rw [abs_div, div_eq_inv_mul]
        _ = |a|⁻¹ * (a * u 0 - b 0) := by rw [abs_of_pos (sub_pos.mpr hu)]
        _ = |a|⁻¹ * ‖e₁ (posPartVec (A *ᵥ u - b))‖ := by rw [hres_norm]
  · have hne0 : (Matrix.matrixPolyhedron A 0).Nonempty :=
      ⟨0, by simp [Matrix.mem_matrixPolyhedron_iff]⟩
    let u : Fin 1 → ℝ := fun _ ↦ a⁻¹
    have hbound := hoffman_bound e₁ e₁ A hne0 u
    have hres_one : ‖e₁ (posPartVec (A *ᵥ u - 0))‖ = 1 := by
      simp only [e₁, LinearEquiv.refl_apply, norm_fin_one, posPartVec_apply, sub_zero, hmulVec, u]
      rw [mul_inv_cancel₀ ha, max_eq_left zero_le_one, abs_one]
    have hdist_ge : |a|⁻¹ ≤ pointPolyhedronDist e₁ (Matrix.matrixPolyhedron A 0) u := by
      refine le_pointPolyhedronDist e₁ hne0 fun x hx ↦ ?_
      have hx0 : a * x 0 ≤ 0 := by
        have := hx 0
        rwa [hmulVec, Pi.zero_apply] at this
      have hprod : 1 ≤ |a| * |u 0 - x 0| := by
        rw [← abs_mul, mul_sub]
        have heq : a * u 0 - a * x 0 = 1 - a * x 0 := by
          dsimp only [u]
          rw [mul_inv_cancel₀ ha]
        rw [heq, abs_of_nonneg (by linarith)]
        linarith
      have hinv : |a|⁻¹ ≤ |u 0 - x 0| := by
        calc |a|⁻¹ = |a|⁻¹ * 1 := (mul_one _).symm
          _ ≤ |a|⁻¹ * (|a| * |u 0 - x 0|) :=
              mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr ha_abs_pos.le)
          _ = |u 0 - x 0| := inv_mul_cancel_left₀ ha_abs_pos.ne' _
      simpa [e₁, norm_fin_one] using hinv
    rw [hres_one, mul_one] at hbound
    exact hdist_ge.trans hbound

end HoffmanConstant

/-! ### 3. Supporting-hyperplane error bound for convex polyhedra -/

section SupportingHyperplaneErrorBound

/-- **Hoffman's supporting-hyperplane error bound for convex polyhedra:** if `P` is a convex
polyhedron in a finite-dimensional real inner product space `V` and `c₂ : V →ᵃ[ℝ] ℝ` is an affine
functional that is nonnegative on `P` and attains `0` at some point of `P`, then there exists
`C ≥ 0` such that every `y ∈ P` lies within distance `C * c₂ y` of some `z ∈ P` on the
supporting hyperplane `{z | c₂ z = 0}`. -/
theorem exists_hoffman_supporting_hyperplane
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (hP : TauCeti.IsConvexPolyhedron P)
    (c₂ : V →ᵃ[ℝ] ℝ) (hc₂_nn : ∀ y ∈ P, 0 ≤ c₂ y) (hc₂_zero : ∃ y₀ ∈ P, c₂ y₀ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ P, ∃ z ∈ P, c₂ z = 0 ∧ ‖y - z‖ ≤ C * c₂ y := by
  let L : V →L[ℝ] ℝ := c₂.linear.toContinuousLinearMap
  have hmap (x : V) : c₂ x = L x + c₂ 0 := by
    simpa [L, vadd_eq_add] using c₂.map_vadd 0 x
  have hne : ({x ∈ P | L x = -c₂ 0}).Nonempty := by
    obtain ⟨y₀, hy₀P, hy₀_zero⟩ := hc₂_zero
    exact ⟨y₀, hy₀P, by linarith [hmap y₀]⟩
  obtain ⟨C, hC_pos, hC⟩ := TauCeti.exists_hoffman_bound_inter_affine hP L (-c₂ 0) hne
  refine ⟨C, hC_pos.le, fun y hyP ↦ ?_⟩
  let S : Set V := {x ∈ P | L x = -c₂ 0}
  have hS := TauCeti.isConvexPolyhedron_inter_affine hP L (-c₂ 0)
  let z : V := GameTheory.hilbertProjection S hne hS.isClosed.isComplete hS.convex y
  obtain ⟨hzP, hzL⟩ : z ∈ P ∧ L z = -c₂ 0 :=
    GameTheory.hilbertProjection_mem S hne hS.isClosed.isComplete hS.convex y
  refine ⟨z, hzP, by linarith [hmap z, hzL], ?_⟩
  have hLy : L y - (-c₂ 0) = c₂ y := by linarith [hmap y]
  calc ‖y - z‖ ≤ C * ‖L y - (-c₂ 0)‖ := hC y hyP
    _ = C * c₂ y := by rw [hLy, Real.norm_of_nonneg (hc₂_nn y hyP)]

end SupportingHyperplaneErrorBound

end PaperLib.Optimization
