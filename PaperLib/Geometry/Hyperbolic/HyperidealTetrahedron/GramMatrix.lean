module

public import PaperLib.Geometry.Hyperbolic.Simplex.Basic
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon

/-!
# Hyperideal Tetrahedra: Vertex-Normal Gram Matrix and Dihedral Trigonometry

This module develops the Lorentzian vertex-normal Gram matrix, cofactor identities, truncated
vertex-triangle side lengths and triangle radical, and dihedral-angle trigonometry of compactly
truncated hyperideal tetrahedra in three-dimensional hyperbolic space under standard Lean axioms.

Given a six-tuple of edge parameters `ℓ : Fin 6 → ℝ` indexed in lexicographic order on `Fin 4`,
the `4 × 4` vertex-normal Gram matrix `gramMatrix ℓ` has unit diagonal and off-diagonal entries
`-cosh (edgeLen ℓ i j)`. Its negated determinant `gramNegDet ℓ` defines the admissible edge-length
space `lengthSpace`, governs the hyperbolic triangle radical of every truncated vertex triangle,
and yields the cofactor cosine, cofactor-determinant sine, and vertex-triangle hyperbolic cosine
laws for the six dihedral angles.

## Main declarations

* **Lexicographic edge indexing and `S₄` equivariance**: `edgePair`, `complEdge`, `edgeOfPair`,
  `edgeIndexOfNe`, `edgeLen`, `permLengths`, `edgePair_lt`, `edgePair_ne`, `complEdge_complEdge`,
  `edgePair_complEdge_eq_finFourCompl`, `edgePair_complEdge_disjoint`, `edgeLen_comm`,
  `edgeLen_edgePair`, `edgeLen_permLengths`, `permLengths_refl`, `permLengths_trans`,
  `permLengths_pos`.
* **Vertex-normal Gram matrix, cofactors, and length space**: `gramMatrix`, `gramNegDet`,
  `lengthSpace`, `gramMatrix_apply_same`, `gramMatrix_apply_of_ne`, `isSymm_gramMatrix`,
  `gramMatrix_permLengths`, `gramNegDet_eq`, `gramNegDet_permLengths`,
  `permLengths_mem_lengthSpace`, `cofactor_gramMatrix_diag_eq`,
  `cofactor_gramMatrix_diag_le_neg_four`, `cofactor_gramMatrix_diag_neg`,
  `cofactor_gramMatrix_offDiag_eq`, `jacobi_gramMatrix_compl`.
* **Truncated vertex triangles and dihedral angles**: `vertexEdgeCosh`, `vertexEdgeLength`,
  `triangleRadical`, `dihedralAngle`, `dihedralMap`, `one_lt_vertexEdgeCosh`,
  `vertexEdgeLength_pos`, `cosh_vertexEdgeLength`, `sinh_vertexEdgeLength`,
  `triangleRadical_eq_four_mul_sinh`, `triangleRadical_pos_iff`,
  `triangleRadical_vertexEdgeLength`, `dihedralAngle_of_compl`, `dihedralAngle_permLengths`,
  `dihedralAngle_mem_Ioo`, `cos_dihedralAngle`, `sin_dihedralAngle`,
  `cos_dihedralAngle_eq_vertex_cosine_law`.

## References

* X. Bao and F. Bonahon, *Hyperideal polyhedra in hyperbolic 3-space*, Bull. Soc. Math. France
  130 (2002), 457–491.
* R. Frigerio and C. Petronio, *Construction and recognition of hyperbolic 3-manifolds with
  geodesic boundary*, Trans. Amer. Math. Soc. 356 (2004), 3243–3282.
* F. Luo and T. Yang, *Volume and rigidity of hyperbolic polyhedral 3-manifolds*, J. Topol. 11
  (2018), 1–29.
* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 2nd ed., Springer, 2006.
-/

public section

open Matrix Set

namespace HyperidealTetrahedron

/-! ### 1. Lexicographic edge indexing and `S₄` permutations -/

/-- Ordered vertex pairs `(i, j)` with `i < j` in `Fin 4` indexed lexicographically by `Fin 6`:
`0 ↦ (0, 1)`, `1 ↦ (0, 2)`, `2 ↦ (0, 3)`, `3 ↦ (1, 2)`, `4 ↦ (1, 3)`, `5 ↦ (2, 3)`. -/
def edgePair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
  | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

theorem edgePair_def (e : Fin 6) :
    edgePair e =
      match e with
      | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
      | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3) := by rfl

@[simp, grind =] theorem edgePair_zero : edgePair 0 = (0, 1) := by rfl

@[simp, grind =] theorem edgePair_one : edgePair 1 = (0, 2) := by rfl

@[simp, grind =] theorem edgePair_two : edgePair 2 = (0, 3) := by rfl

@[simp, grind =] theorem edgePair_three : edgePair 3 = (1, 2) := by rfl

@[simp, grind =] theorem edgePair_four : edgePair 4 = (1, 3) := by rfl

@[simp, grind =] theorem edgePair_five : edgePair 5 = (2, 3) := by rfl

/-- For every edge index `e : Fin 6`, `(edgePair e).1 < (edgePair e).2`. -/
theorem edgePair_lt (e : Fin 6) : (edgePair e).1 < (edgePair e).2 := by fin_cases e <;> decide

/-- For every edge index `e : Fin 6`, `(edgePair e).1 ≠ (edgePair e).2`. -/
theorem edgePair_ne (e : Fin 6) : (edgePair e).1 ≠ (edgePair e).2 := (edgePair_lt e).ne

/-- Opposite (complementary) edge involution on `Fin 6`: `e ↦ 5 - e`. -/
def complEdge : Fin 6 → Fin 6
  | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 0

theorem complEdge_def (e : Fin 6) :
    complEdge e =
      match e with
      | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 0 := by rfl

@[simp, grind =] theorem complEdge_zero : complEdge 0 = 5 := by rfl

@[simp, grind =] theorem complEdge_one : complEdge 1 = 4 := by rfl

@[simp, grind =] theorem complEdge_two : complEdge 2 = 3 := by rfl

@[simp, grind =] theorem complEdge_three : complEdge 3 = 2 := by rfl

@[simp, grind =] theorem complEdge_four : complEdge 4 = 1 := by rfl

@[simp, grind =] theorem complEdge_five : complEdge 5 = 0 := by rfl

/-- `complEdge` is an involution on `Fin 6`. -/
@[simp]
theorem complEdge_complEdge (e : Fin 6) : complEdge (complEdge e) = e := by fin_cases e <;> rfl

/-- Compatibility of `complEdge` with `TauCeti.Hyperboloid.finFourCompl`. -/
theorem edgePair_complEdge_eq_finFourCompl (e : Fin 6) :
    edgePair (complEdge e) =
      TauCeti.Hyperboloid.finFourCompl (edgePair e).1 (edgePair e).2 := by
  fin_cases e <;>
    simp [TauCeti.Hyperboloid.finFourCompl_zero_one, TauCeti.Hyperboloid.finFourCompl_zero_two,
      TauCeti.Hyperboloid.finFourCompl_zero_three, TauCeti.Hyperboloid.finFourCompl_one_two,
      TauCeti.Hyperboloid.finFourCompl_one_three, TauCeti.Hyperboloid.finFourCompl_two_three]

/-- An edge and its opposite edge have disjoint endpoints in `Fin 4`. -/
theorem edgePair_complEdge_disjoint (e : Fin 6) :
    (edgePair e).1 ≠ (edgePair (complEdge e)).1 ∧
      (edgePair e).1 ≠ (edgePair (complEdge e)).2 ∧
      (edgePair e).2 ≠ (edgePair (complEdge e)).1 ∧
      (edgePair e).2 ≠ (edgePair (complEdge e)).2 := by
  fin_cases e <;> decide

/-- Partial lookup sending `(i, j)` in `Fin 4` to `some e` when `i ≠ j` and `none` on `i = j`. -/
def edgeOfPair : Fin 4 → Fin 4 → Option (Fin 6)
  | 0, 1 | 1, 0 => some 0 | 0, 2 | 2, 0 => some 1 | 0, 3 | 3, 0 => some 2
  | 1, 2 | 2, 1 => some 3 | 1, 3 | 3, 1 => some 4 | 2, 3 | 3, 2 => some 5
  | _, _ => none

theorem edgeOfPair_def (i j : Fin 4) :
    edgeOfPair i j =
      match i, j with
      | 0, 1 | 1, 0 => some 0 | 0, 2 | 2, 0 => some 1 | 0, 3 | 3, 0 => some 2
      | 1, 2 | 2, 1 => some 3 | 1, 3 | 3, 1 => some 4 | 2, 3 | 3, 2 => some 5
      | _, _ => none := by rfl

@[simp, grind =]
theorem edgeOfPair_self (i : Fin 4) : edgeOfPair i i = none := by fin_cases i <;> rfl

theorem edgeOfPair_comm (i j : Fin 4) : edgeOfPair i j = edgeOfPair j i := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem edgeOfPair_edgePair (e : Fin 6) : edgeOfPair (edgePair e).1 (edgePair e).2 = some e := by
  fin_cases e <;> rfl

/-- Edge index in `Fin 6` associated to two distinct vertices `i ≠ j` in `Fin 4`. -/
def edgeIndexOfNe (i j : Fin 4) (hij : i ≠ j) : Fin 6 :=
  match i, j, hij with
  | 0, 1, _ | 1, 0, _ => 0 | 0, 2, _ | 2, 0, _ => 1 | 0, 3, _ | 3, 0, _ => 2
  | 1, 2, _ | 2, 1, _ => 3 | 1, 3, _ | 3, 1, _ => 4 | 2, 3, _ | 3, 2, _ => 5
  | 0, 0, h | 1, 1, h | 2, 2, h | 3, 3, h => absurd rfl h

theorem edgeIndexOfNe_comm {i j : Fin 4} (hij : i ≠ j) :
    edgeIndexOfNe j i hij.symm = edgeIndexOfNe i j hij := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hij
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0
  | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => rfl

theorem edgeOfPair_eq_some_edgeIndexOfNe {i j : Fin 4} (hij : i ≠ j) :
    edgeOfPair i j = some (edgeIndexOfNe i j hij) := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hij
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0
  | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => rfl

@[simp]
theorem edgeIndexOfNe_edgePair (e : Fin 6) :
    edgeIndexOfNe (edgePair e).1 (edgePair e).2 (edgePair_ne e) = e := by fin_cases e <;> rfl

theorem edgePair_edgeIndexOfNe {i j : Fin 4} (hij : i < j) :
    edgePair (edgeIndexOfNe i j hij.ne) = (i, j) := by
  match i, j with
  | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 => rfl
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    exact absurd hij (by decide)

/-- Symmetric two-index edge length lookup `edgeLen ℓ i j` (`0` on `i = j`). -/
def edgeLen (ℓ : Fin 6 → ℝ) (i j : Fin 4) : ℝ :=
  match edgeOfPair i j with
  | some e => ℓ e
  | none => 0

theorem edgeLen_def (ℓ : Fin 6 → ℝ) (i j : Fin 4) :
    edgeLen ℓ i j = match edgeOfPair i j with | some e => ℓ e | none => 0 := by rfl

@[simp, grind =]
theorem edgeLen_self (ℓ : Fin 6 → ℝ) (i : Fin 4) : edgeLen ℓ i i = 0 := by
  rw [edgeLen_def, edgeOfPair_self]

/-- Symmetry of `edgeLen ℓ i j` in `(i, j)`. -/
theorem edgeLen_comm (ℓ : Fin 6 → ℝ) (i j : Fin 4) : edgeLen ℓ i j = edgeLen ℓ j i := by
  rw [edgeLen_def, edgeLen_def, edgeOfPair_comm]

@[simp]
theorem edgeLen_edgePair (ℓ : Fin 6 → ℝ) (e : Fin 6) :
    edgeLen ℓ (edgePair e).1 (edgePair e).2 = ℓ e := by rw [edgeLen_def, edgeOfPair_edgePair]

theorem edgeLen_of_ne (ℓ : Fin 6 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    edgeLen ℓ i j = ℓ (edgeIndexOfNe i j hij) := by
  rw [edgeLen_def, edgeOfPair_eq_some_edgeIndexOfNe hij]

/-- If all six coordinates of `ℓ` are positive, then `0 < edgeLen ℓ i j` whenever `i ≠ j`. -/
theorem edgeLen_pos {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) {i j : Fin 4} (hij : i ≠ j) :
    0 < edgeLen ℓ i j := by rw [edgeLen_of_ne ℓ hij]; exact hpos _

/-- Action of a vertex permutation `σ : Equiv.Perm (Fin 4)` on six-tuples of edge parameters. -/
def permLengths (σ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun e ↦ edgeLen ℓ (σ (edgePair e).1) (σ (edgePair e).2)

theorem permLengths_def (σ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ) :
    permLengths σ ℓ = fun e ↦ edgeLen ℓ (σ (edgePair e).1) (σ (edgePair e).2) := by rfl

@[simp, grind =]
theorem permLengths_apply (σ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ) (e : Fin 6) :
    permLengths σ ℓ e = edgeLen ℓ (σ (edgePair e).1) (σ (edgePair e).2) := by rfl

/-- `edgeLen` transforms equivariantly under `permLengths σ`. -/
@[simp]
theorem edgeLen_permLengths (σ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ) (i j : Fin 4) :
    edgeLen (permLengths σ ℓ) i j = edgeLen ℓ (σ i) (σ j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [edgeLen_of_ne _ hij.ne, permLengths_apply, edgePair_edgeIndexOfNe hij]
  · simp
  · rw [edgeLen_comm, edgeLen_of_ne _ hji.ne, permLengths_apply,
      edgePair_edgeIndexOfNe hji, edgeLen_comm ℓ (σ i)]

@[simp]
theorem permLengths_refl (ℓ : Fin 6 → ℝ) : permLengths (Equiv.refl (Fin 4)) ℓ = ℓ := by
  ext e; simp

@[simp]
theorem permLengths_trans (σ τ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ) :
    permLengths (σ.trans τ) ℓ = permLengths σ (permLengths τ ℓ) := by ext e; simp

theorem permLengths_pos (σ : Equiv.Perm (Fin 4)) {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e)
    (e : Fin 6) : 0 < permLengths σ ℓ e :=
  edgeLen_pos hpos (σ.injective.ne (edgePair_ne e))

private lemma exists_perm_quadruple {i j k h : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hih : i ≠ h)
    (hjk : j ≠ k) (hjh : j ≠ h) (hkh : k ≠ h) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = h := by
  let f : Fin 4 → Fin 4 := ![i, j, k, h]
  have hinj : Function.Injective f := fun a b hab ↦ by
    match a, b with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 => exact absurd hab hij
    | 1, 0 => exact absurd hab.symm hij
    | 0, 2 => exact absurd hab hik
    | 2, 0 => exact absurd hab.symm hik
    | 0, 3 => exact absurd hab hih
    | 3, 0 => exact absurd hab.symm hih
    | 1, 2 => exact absurd hab hjk
    | 2, 1 => exact absurd hab.symm hjk
    | 1, 3 => exact absurd hab hjh
    | 3, 1 => exact absurd hab.symm hjh
    | 2, 3 => exact absurd hab hkh
    | 3, 2 => exact absurd hab.symm hkh
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

/-! ### 2. Vertex-normal Gram matrix, cofactors, and length space -/

/-- The `4 × 4` vertex-normal Gram matrix of a hyperideal tetrahedron with edge lengths `ℓ`. -/
noncomputable def gramMatrix (ℓ : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.unitDiagSymm4 (-Real.cosh (ℓ 0)) (-Real.cosh (ℓ 1)) (-Real.cosh (ℓ 2))
    (-Real.cosh (ℓ 3)) (-Real.cosh (ℓ 4)) (-Real.cosh (ℓ 5))

theorem gramMatrix_def (ℓ : Fin 6 → ℝ) :
    gramMatrix ℓ =
      Matrix.unitDiagSymm4 (-Real.cosh (ℓ 0)) (-Real.cosh (ℓ 1)) (-Real.cosh (ℓ 2))
        (-Real.cosh (ℓ 3)) (-Real.cosh (ℓ 4)) (-Real.cosh (ℓ 5)) := by rfl

@[simp, grind =]
theorem gramMatrix_apply_same (ℓ : Fin 6 → ℝ) (i : Fin 4) : gramMatrix ℓ i i = 1 := by
  rw [gramMatrix_def]
  match i with | 0 | 1 | 2 | 3 => simp

/-- Off-diagonal entries of `gramMatrix ℓ` equal `-cosh (edgeLen ℓ i j)`. -/
theorem gramMatrix_apply_of_ne (ℓ : Fin 6 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    gramMatrix ℓ i j = -Real.cosh (edgeLen ℓ i j) := by
  rw [gramMatrix_def]
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hij
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0
  | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => rfl

/-- `gramMatrix ℓ` is symmetric. -/
theorem isSymm_gramMatrix (ℓ : Fin 6 → ℝ) : (gramMatrix ℓ).IsSymm :=
  Matrix.isSymm_unitDiagSymm4 _ _ _ _ _ _

/-- Permuting vertices reindexes rows and columns of `gramMatrix ℓ`. -/
@[simp]
theorem gramMatrix_permLengths (σ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ) :
    gramMatrix (permLengths σ ℓ) = (gramMatrix ℓ).submatrix σ σ := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [gramMatrix_apply_of_ne _ hij, submatrix_apply,
      gramMatrix_apply_of_ne _ (σ.injective.ne hij), edgeLen_permLengths]

/-- Negated determinant `-(gramMatrix ℓ).det` governing signature `(1, 3)` realizability. -/
noncomputable def gramNegDet (ℓ : Fin 6 → ℝ) : ℝ := -(gramMatrix ℓ).det

theorem gramNegDet_def (ℓ : Fin 6 → ℝ) : gramNegDet ℓ = -(gramMatrix ℓ).det := by rfl

/-- Explicit polynomial expansion of `gramNegDet ℓ` in `cosh (ℓ e)`. -/
theorem gramNegDet_eq (ℓ : Fin 6 → ℝ) :
    gramNegDet ℓ =
      -1 + (Real.cosh (ℓ 0) ^ 2 + Real.cosh (ℓ 1) ^ 2 + Real.cosh (ℓ 2) ^ 2 +
          Real.cosh (ℓ 3) ^ 2 + Real.cosh (ℓ 4) ^ 2 + Real.cosh (ℓ 5) ^ 2)
        - (Real.cosh (ℓ 0) ^ 2 * Real.cosh (ℓ 5) ^ 2 +
          Real.cosh (ℓ 1) ^ 2 * Real.cosh (ℓ 4) ^ 2 +
          Real.cosh (ℓ 2) ^ 2 * Real.cosh (ℓ 3) ^ 2)
        + 2 * (Real.cosh (ℓ 0) * Real.cosh (ℓ 1) * Real.cosh (ℓ 3) +
          Real.cosh (ℓ 0) * Real.cosh (ℓ 2) * Real.cosh (ℓ 4) +
          Real.cosh (ℓ 1) * Real.cosh (ℓ 2) * Real.cosh (ℓ 5) +
          Real.cosh (ℓ 3) * Real.cosh (ℓ 4) * Real.cosh (ℓ 5))
        + 2 * (Real.cosh (ℓ 0) * Real.cosh (ℓ 1) * Real.cosh (ℓ 4) * Real.cosh (ℓ 5) +
          Real.cosh (ℓ 0) * Real.cosh (ℓ 2) * Real.cosh (ℓ 3) * Real.cosh (ℓ 5) +
          Real.cosh (ℓ 1) * Real.cosh (ℓ 2) * Real.cosh (ℓ 3) * Real.cosh (ℓ 4)) := by
  rw [gramNegDet_def, gramMatrix_def, Matrix.det_unitDiagSymm4]; ring

/-- `gramNegDet` is invariant under all `S₄` vertex permutations. -/
@[simp]
theorem gramNegDet_permLengths (σ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ) :
    gramNegDet (permLengths σ ℓ) = gramNegDet ℓ := by
  rw [gramNegDet_def, gramNegDet_def, gramMatrix_permLengths, Matrix.det_submatrix_equiv_self]

/-- Admissible edge-length space `{ℓ : Fin 6 → ℝ | (∀ e, 0 < ℓ e) ∧ 0 < gramNegDet ℓ}`. -/
def lengthSpace : Set (Fin 6 → ℝ) := {ℓ | (∀ e, 0 < ℓ e) ∧ 0 < gramNegDet ℓ}

theorem lengthSpace_def :
    lengthSpace = {ℓ : Fin 6 → ℝ | (∀ e, 0 < ℓ e) ∧ 0 < gramNegDet ℓ} := by rfl

@[simp, grind =]
theorem mem_lengthSpace {ℓ : Fin 6 → ℝ} :
    ℓ ∈ lengthSpace ↔ (∀ e, 0 < ℓ e) ∧ 0 < gramNegDet ℓ := Iff.rfl

theorem permLengths_mem_lengthSpace (σ : Equiv.Perm (Fin 4)) {ℓ : Fin 6 → ℝ}
    (hℓ : ℓ ∈ lengthSpace) : permLengths σ ℓ ∈ lengthSpace :=
  ⟨permLengths_pos σ hℓ.1, by simpa using hℓ.2⟩

/-- Explicit `(0, 0)` diagonal cofactor of `gramMatrix ℓ`. -/
theorem cofactor_gramMatrix_zero_zero (ℓ : Fin 6 → ℝ) :
    (gramMatrix ℓ).cofactor 0 0 =
      1 - Real.cosh (ℓ 3) ^ 2 - Real.cosh (ℓ 4) ^ 2 - Real.cosh (ℓ 5) ^ 2 -
        2 * Real.cosh (ℓ 3) * Real.cosh (ℓ 4) * Real.cosh (ℓ 5) := by
  rw [gramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_zero]; ring

/-- Explicit `(1, 1)` diagonal cofactor of `gramMatrix ℓ`. -/
theorem cofactor_gramMatrix_one_one (ℓ : Fin 6 → ℝ) :
    (gramMatrix ℓ).cofactor 1 1 =
      1 - Real.cosh (ℓ 1) ^ 2 - Real.cosh (ℓ 2) ^ 2 - Real.cosh (ℓ 5) ^ 2 -
        2 * Real.cosh (ℓ 1) * Real.cosh (ℓ 2) * Real.cosh (ℓ 5) := by
  rw [gramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_one]; ring

/-- Explicit `(2, 2)` diagonal cofactor of `gramMatrix ℓ`. -/
theorem cofactor_gramMatrix_two_two (ℓ : Fin 6 → ℝ) :
    (gramMatrix ℓ).cofactor 2 2 =
      1 - Real.cosh (ℓ 0) ^ 2 - Real.cosh (ℓ 2) ^ 2 - Real.cosh (ℓ 4) ^ 2 -
        2 * Real.cosh (ℓ 0) * Real.cosh (ℓ 2) * Real.cosh (ℓ 4) := by
  rw [gramMatrix_def, Matrix.cofactor_unitDiagSymm4_two_two]; ring

/-- Explicit `(3, 3)` diagonal cofactor of `gramMatrix ℓ`. -/
theorem cofactor_gramMatrix_three_three (ℓ : Fin 6 → ℝ) :
    (gramMatrix ℓ).cofactor 3 3 =
      1 - Real.cosh (ℓ 0) ^ 2 - Real.cosh (ℓ 1) ^ 2 - Real.cosh (ℓ 3) ^ 2 -
        2 * Real.cosh (ℓ 0) * Real.cosh (ℓ 1) * Real.cosh (ℓ 3) := by
  rw [gramMatrix_def, Matrix.cofactor_unitDiagSymm4_three_three]; ring

/-- Index-free diagonal cofactor formula at `h : Fin 4` in terms of `(i, j, k)`. -/
theorem cofactor_gramMatrix_diag_eq (ℓ : Fin 6 → ℝ) {i j k h : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hih : i ≠ h) (hjk : j ≠ k) (hjh : j ≠ h) (hkh : k ≠ h) :
    (gramMatrix ℓ).cofactor h h =
      1 - Real.cosh (edgeLen ℓ i j) ^ 2 - Real.cosh (edgeLen ℓ i k) ^ 2 -
        Real.cosh (edgeLen ℓ j k) ^ 2 -
        2 * Real.cosh (edgeLen ℓ i j) * Real.cosh (edgeLen ℓ i k) *
          Real.cosh (edgeLen ℓ j k) := by
  obtain ⟨σ, h0, h1, h2, h3⟩ := exists_perm_quadruple hij hik hih hjk hjh hkh
  have hsub :
      (gramMatrix (permLengths σ ℓ)).cofactor 3 3 = (gramMatrix ℓ).cofactor (σ 3) (σ 3) := by
    rw [gramMatrix_permLengths, Matrix.cofactor_submatrix_equiv_self, submatrix_apply]
  rw [← h3, ← hsub, cofactor_gramMatrix_three_three]
  simp [h0, h1, h2]

/-- Every diagonal cofactor of `gramMatrix ℓ` is bounded above by `-4`. -/
theorem cofactor_gramMatrix_diag_le_neg_four (ℓ : Fin 6 → ℝ) (h : Fin 4) :
    (gramMatrix ℓ).cofactor h h ≤ -4 := by
  have bound (a b c : ℝ) :
      1 - Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2 -
        2 * Real.cosh a * Real.cosh b * Real.cosh c ≤ -4 := by
    have ha := Real.one_le_cosh a; have hb := Real.one_le_cosh b; have hc := Real.one_le_cosh c
    have hab : 1 ≤ Real.cosh a * Real.cosh b := by nlinarith
    nlinarith
  match h with
  | 0 => rw [cofactor_gramMatrix_zero_zero]; exact bound _ _ _
  | 1 => rw [cofactor_gramMatrix_one_one]; exact bound _ _ _
  | 2 => rw [cofactor_gramMatrix_two_two]; exact bound _ _ _
  | 3 => rw [cofactor_gramMatrix_three_three]; exact bound _ _ _

/-- Every diagonal cofactor of `gramMatrix ℓ` is strictly negative. -/
theorem cofactor_gramMatrix_diag_neg (ℓ : Fin 6 → ℝ) (h : Fin 4) :
    (gramMatrix ℓ).cofactor h h < 0 :=
  lt_of_le_of_lt (cofactor_gramMatrix_diag_le_neg_four ℓ h) (by norm_num)

/-- Explicit `(0, 1)` off-diagonal cofactor of `gramMatrix ℓ`. -/
theorem cofactor_gramMatrix_zero_one (ℓ : Fin 6 → ℝ) :
    (gramMatrix ℓ).cofactor 0 1 =
      Real.cosh (ℓ 0) + Real.cosh (ℓ 1) * Real.cosh (ℓ 3) +
        Real.cosh (ℓ 2) * Real.cosh (ℓ 4) +
        Real.cosh (ℓ 1) * Real.cosh (ℓ 4) * Real.cosh (ℓ 5) +
        Real.cosh (ℓ 2) * Real.cosh (ℓ 3) * Real.cosh (ℓ 5) -
        Real.cosh (ℓ 0) * Real.cosh (ℓ 5) ^ 2 := by
  rw [gramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_one]; ring

/-- Explicit `(2, 3)` off-diagonal cofactor of `gramMatrix ℓ`. -/
theorem cofactor_gramMatrix_two_three (ℓ : Fin 6 → ℝ) :
    (gramMatrix ℓ).cofactor 2 3 =
      Real.cosh (ℓ 5) + Real.cosh (ℓ 1) * Real.cosh (ℓ 2) +
        Real.cosh (ℓ 3) * Real.cosh (ℓ 4) +
        Real.cosh (ℓ 0) * Real.cosh (ℓ 1) * Real.cosh (ℓ 4) +
        Real.cosh (ℓ 0) * Real.cosh (ℓ 2) * Real.cosh (ℓ 3) -
        Real.cosh (ℓ 5) * Real.cosh (ℓ 0) ^ 2 := by
  rw [gramMatrix_def, Matrix.cofactor_unitDiagSymm4_two_three]; ring

/-- General off-diagonal cofactor formula `(gramMatrix ℓ).cofactor a b` for pairwise distinct
`(a, b, c, d)` in `Fin 4`. -/
theorem cofactor_gramMatrix_offDiag_eq (ℓ : Fin 6 → ℝ) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (gramMatrix ℓ).cofactor a b =
      Real.cosh (edgeLen ℓ a b) +
        Real.cosh (edgeLen ℓ a c) * Real.cosh (edgeLen ℓ b c) +
        Real.cosh (edgeLen ℓ a d) * Real.cosh (edgeLen ℓ b d) +
        Real.cosh (edgeLen ℓ a c) * Real.cosh (edgeLen ℓ b d) * Real.cosh (edgeLen ℓ c d) +
        Real.cosh (edgeLen ℓ a d) * Real.cosh (edgeLen ℓ b c) * Real.cosh (edgeLen ℓ c d) -
        Real.cosh (edgeLen ℓ a b) * Real.cosh (edgeLen ℓ c d) ^ 2 := by
  obtain ⟨σ, h0, h1, h2, h3⟩ := exists_perm_quadruple hab hac had hbc hbd hcd
  have hsub :
      (gramMatrix (permLengths σ ℓ)).cofactor 0 1 = (gramMatrix ℓ).cofactor (σ 0) (σ 1) := by
    rw [gramMatrix_permLengths, Matrix.cofactor_submatrix_equiv_self, submatrix_apply]
  rw [← h0, ← h1, ← hsub, cofactor_gramMatrix_zero_one]
  simp [h0, h1, h2, h3]

/-- Jacobi `2 × 2` cofactor identity on `gramMatrix ℓ`:
`C_{aa} C_{bb} - C_{ab}² = gramNegDet ℓ · sinh²(edgeLen ℓ c d)`. -/
theorem jacobi_gramMatrix_compl (ℓ : Fin 6 → ℝ) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b -
      (gramMatrix ℓ).cofactor a b ^ 2 =
      gramNegDet ℓ * Real.sinh (edgeLen ℓ c d) ^ 2 := by
  obtain ⟨σ, h0, h1, h2, h3⟩ := exists_perm_quadruple hab hac had hbc hbd hcd
  have hc (p q : Fin 4) :
      (gramMatrix (permLengths σ ℓ)).cofactor p q = (gramMatrix ℓ).cofactor (σ p) (σ q) := by
    rw [gramMatrix_permLengths, Matrix.cofactor_submatrix_equiv_self, submatrix_apply]
  have h01 := Matrix.jacobi_unitDiagSymm4_zero_one
    (-Real.cosh (permLengths σ ℓ 0)) (-Real.cosh (permLengths σ ℓ 1))
    (-Real.cosh (permLengths σ ℓ 2)) (-Real.cosh (permLengths σ ℓ 3))
    (-Real.cosh (permLengths σ ℓ 4)) (-Real.cosh (permLengths σ ℓ 5))
  dsimp only at h01
  rw [← gramMatrix_def (permLengths σ ℓ), hc 0 0, hc 1 1, hc 0 1] at h01
  have hdet : (gramMatrix (permLengths σ ℓ)).det = -gramNegDet ℓ := by
    rw [← neg_neg (gramMatrix (permLengths σ ℓ)).det, ← gramNegDet_def, gramNegDet_permLengths]
  have hs5 : 1 - (-Real.cosh (permLengths σ ℓ 5)) ^ 2 = -Real.sinh (edgeLen ℓ c d) ^ 2 := by
    have hcs := Real.cosh_sq_sub_sinh_sq (permLengths σ ℓ 5)
    have h5 : permLengths σ ℓ 5 = edgeLen ℓ c d := by simp [h2, h3]
    rw [h5] at hcs ⊢; linarith
  rw [h0, h1, hdet, hs5] at h01
  linarith

/-! ### 3. Truncated vertex triangles, triangle radical, and dihedral angles -/

/-- Right-angled hexagon cosine ratio for the side of the `i`-th vertex triangle between `j, k`. -/
noncomputable def vertexEdgeCosh (ℓ : Fin 6 → ℝ) (i j k : Fin 4) : ℝ :=
  (Real.cosh (edgeLen ℓ i j) * Real.cosh (edgeLen ℓ i k) + Real.cosh (edgeLen ℓ j k)) /
    (Real.sinh (edgeLen ℓ i j) * Real.sinh (edgeLen ℓ i k))

theorem vertexEdgeCosh_def (ℓ : Fin 6 → ℝ) (i j k : Fin 4) :
    vertexEdgeCosh ℓ i j k =
      (Real.cosh (edgeLen ℓ i j) * Real.cosh (edgeLen ℓ i k) + Real.cosh (edgeLen ℓ j k)) /
        (Real.sinh (edgeLen ℓ i j) * Real.sinh (edgeLen ℓ i k)) := by rfl

theorem vertexEdgeCosh_comm (ℓ : Fin 6 → ℝ) (i j k : Fin 4) :
    vertexEdgeCosh ℓ i j k = vertexEdgeCosh ℓ i k j := by
  rw [vertexEdgeCosh_def, vertexEdgeCosh_def, edgeLen_comm ℓ j k]; ring

@[simp]
theorem vertexEdgeCosh_permLengths (σ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ) (i j k : Fin 4) :
    vertexEdgeCosh (permLengths σ ℓ) i j k = vertexEdgeCosh ℓ (σ i) (σ j) (σ k) := by
  simp [vertexEdgeCosh_def]

/-- Side length `arcosh (vertexEdgeCosh ℓ i j k)` of the `i`-th truncated vertex triangle. -/
noncomputable def vertexEdgeLength (ℓ : Fin 6 → ℝ) (i j k : Fin 4) : ℝ :=
  Real.arcosh (vertexEdgeCosh ℓ i j k)

theorem vertexEdgeLength_def (ℓ : Fin 6 → ℝ) (i j k : Fin 4) :
    vertexEdgeLength ℓ i j k = Real.arcosh (vertexEdgeCosh ℓ i j k) := by rfl

theorem vertexEdgeLength_comm (ℓ : Fin 6 → ℝ) (i j k : Fin 4) :
    vertexEdgeLength ℓ i j k = vertexEdgeLength ℓ i k j := by
  rw [vertexEdgeLength_def, vertexEdgeLength_def, vertexEdgeCosh_comm]

@[simp]
theorem vertexEdgeLength_permLengths (σ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ) (i j k : Fin 4) :
    vertexEdgeLength (permLengths σ ℓ) i j k = vertexEdgeLength ℓ (σ i) (σ j) (σ k) := by
  rw [vertexEdgeLength_def, vertexEdgeLength_def, vertexEdgeCosh_permLengths]

/-- For positive `ℓ` and `i ≠ j`, `i ≠ k`, `1 < vertexEdgeCosh ℓ i j k`. -/
theorem one_lt_vertexEdgeCosh {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) : 1 < vertexEdgeCosh ℓ i j k := by
  rw [vertexEdgeCosh_def]
  exact TauCeti.Hyperboloid.one_lt_cosh_mul_cosh_add_cosh_div_sinh_mul_sinh
    (edgeLen_pos hpos hij) (edgeLen_pos hpos hik) (edgeLen ℓ j k)

/-- For positive `ℓ` and `i ≠ j`, `i ≠ k`, `0 < vertexEdgeLength ℓ i j k`. -/
theorem vertexEdgeLength_pos {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) : 0 < vertexEdgeLength ℓ i j k :=
  Real.arcosh_pos (one_lt_vertexEdgeCosh hpos hij hik)

theorem cosh_vertexEdgeLength {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) :
    Real.cosh (vertexEdgeLength ℓ i j k) = vertexEdgeCosh ℓ i j k :=
  Real.cosh_arcosh (one_lt_vertexEdgeCosh hpos hij hik).le

/-- Hyperbolic sine of `vertexEdgeLength ℓ i j k` via `-(gramMatrix ℓ).cofactor h h`. -/
theorem sinh_vertexEdgeLength {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) {i j k h : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hih : i ≠ h) (hjk : j ≠ k) (hjh : j ≠ h) (hkh : k ≠ h) :
    Real.sinh (vertexEdgeLength ℓ i j k) =
      Real.sqrt (-(gramMatrix ℓ).cofactor h h) /
        (Real.sinh (edgeLen ℓ i j) * Real.sinh (edgeLen ℓ i k)) := by
  have hsij : 0 < Real.sinh (edgeLen ℓ i j) := Real.sinh_pos_iff.mpr (edgeLen_pos hpos hij)
  have hsik : 0 < Real.sinh (edgeLen ℓ i k) := Real.sinh_pos_iff.mpr (edgeLen_pos hpos hik)
  have hprod : 0 < Real.sinh (edgeLen ℓ i j) * Real.sinh (edgeLen ℓ i k) := mul_pos hsij hsik
  have hvpos : 0 < Real.sinh (vertexEdgeLength ℓ i j k) :=
    Real.sinh_pos_iff.mpr (vertexEdgeLength_pos hpos hij hik)
  have hcof_pos : 0 < -(gramMatrix ℓ).cofactor h h := neg_pos.mpr (cofactor_gramMatrix_diag_neg ℓ h)
  refine (sq_eq_sq₀ hvpos.le (div_nonneg (Real.sqrt_nonneg _) hprod.le)).mp ?_
  have hcs := Real.cosh_sq_sub_sinh_sq (vertexEdgeLength ℓ i j k)
  rw [cosh_vertexEdgeLength hpos hij hik, vertexEdgeCosh_def] at hcs
  rw [div_pow, Real.sq_sqrt hcof_pos.le,
    cofactor_gramMatrix_diag_eq ℓ hij hik hih hjk hjh hkh]
  have h1 := Real.cosh_sq_sub_sinh_sq (edgeLen ℓ i j)
  have h2 := Real.cosh_sq_sub_sinh_sq (edgeLen ℓ i k)
  field_simp [hsij.ne', hsik.ne'] at hcs ⊢
  linear_combination -hcs + (Real.cosh (edgeLen ℓ i k) ^ 2 - 1) * h1 +
    Real.sinh (edgeLen ℓ i j) ^ 2 * h2

/-- Hyperbolic triangle radical `1 + 2 cosh x cosh y cosh z - cosh² x - cosh² y - cosh² z`. -/
noncomputable def triangleRadical (x y z : ℝ) : ℝ :=
  1 + 2 * Real.cosh x * Real.cosh y * Real.cosh z -
    Real.cosh x ^ 2 - Real.cosh y ^ 2 - Real.cosh z ^ 2

theorem triangleRadical_def (x y z : ℝ) :
    triangleRadical x y z =
      1 + 2 * Real.cosh x * Real.cosh y * Real.cosh z -
        Real.cosh x ^ 2 - Real.cosh y ^ 2 - Real.cosh z ^ 2 := by rfl

private lemma two_mul_sinh_mul_sinh (a b : ℝ) :
    2 * Real.sinh a * Real.sinh b = Real.cosh (a + b) - Real.cosh (a - b) := by
  rw [Real.cosh_add, Real.cosh_sub]; ring

/-- Four-`sinh` semiperimeter factorization of `triangleRadical x y z`. -/
theorem triangleRadical_eq_four_mul_sinh (x y z : ℝ) :
    triangleRadical x y z =
      4 * Real.sinh ((x + y + z) / 2) * Real.sinh ((x + y - z) / 2) *
        Real.sinh ((x + z - y) / 2) * Real.sinh ((y + z - x) / 2) := by
  have h1 := two_mul_sinh_mul_sinh ((x + y + z) / 2) ((x + y - z) / 2)
  have h2 := two_mul_sinh_mul_sinh ((x + z - y) / 2) ((y + z - x) / 2)
  rw [show (x + y + z) / 2 + (x + y - z) / 2 = x + y by ring,
    show (x + y + z) / 2 - (x + y - z) / 2 = z by ring] at h1
  rw [show (x + z - y) / 2 + (y + z - x) / 2 = z by ring,
    show (x + z - y) / 2 - (y + z - x) / 2 = x - y by ring] at h2
  have hprod :
      4 * Real.sinh ((x + y + z) / 2) * Real.sinh ((x + y - z) / 2) *
        Real.sinh ((x + z - y) / 2) * Real.sinh ((y + z - x) / 2) =
        (Real.cosh (x + y) - Real.cosh z) * (Real.cosh z - Real.cosh (x - y)) := by
    calc _ = (2 * Real.sinh ((x + y + z) / 2) * Real.sinh ((x + y - z) / 2)) *
              (2 * Real.sinh ((x + z - y) / 2) * Real.sinh ((y + z - x) / 2)) := by ring
      _ = _ := by rw [h1, h2]
  rw [hprod, Real.cosh_add, Real.cosh_sub, triangleRadical_def]
  linear_combination (Real.cosh y ^ 2 - 1) * Real.cosh_sq_sub_sinh_sq x +
    Real.sinh x ^ 2 * Real.cosh_sq_sub_sinh_sq y

/-- For `0 < x, y, z`, `0 < triangleRadical x y z` iff strict triangle inequalities hold. -/
theorem triangleRadical_pos_iff {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < triangleRadical x y z ↔ x < y + z ∧ y < x + z ∧ z < x + y := by
  rw [triangleRadical_eq_four_mul_sinh]
  have hs0 : 0 < Real.sinh ((x + y + z) / 2) := Real.sinh_pos_iff.mpr (by linarith)
  constructor
  · intro hrad
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hle
    · have hs3 : Real.sinh ((y + z - x) / 2) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
      have hs1 : 0 < Real.sinh ((x + y - z) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have hs2 : 0 < Real.sinh ((x + z - y) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have hp := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hs0) hs1) hs2
      linarith [mul_nonpos_of_nonneg_of_nonpos hp.le hs3]
    · have hs2 : Real.sinh ((x + z - y) / 2) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
      have hs1 : 0 < Real.sinh ((x + y - z) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have hs3 : 0 < Real.sinh ((y + z - x) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have hp := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hs0) hs1) hs3
      have hle0 := mul_nonpos_of_nonneg_of_nonpos hp.le hs2
      linarith
    · have hs1 : Real.sinh ((x + y - z) / 2) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
      have hs2 : 0 < Real.sinh ((x + z - y) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have hs3 : 0 < Real.sinh ((y + z - x) / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have hp := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hs0) hs2) hs3
      have hle0 := mul_nonpos_of_nonneg_of_nonpos hp.le hs1
      linarith
  · rintro ⟨hx_lt, hy_lt, hz_lt⟩
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hs0)
      (Real.sinh_pos_iff.mpr (by linarith))) (Real.sinh_pos_iff.mpr (by linarith)))
      (Real.sinh_pos_iff.mpr (by linarith))

/-- **Vertex-triangle radical identity**: at vertex `i` with complementary triple `(j, k, h)`,
`triangleRadical` of the three vertex-triangle side lengths equals
`gramNegDet ℓ / (sinh² ℓ_{ij} · sinh² ℓ_{ik} · sinh² ℓ_{ih})`. -/
theorem triangleRadical_vertexEdgeLength {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) {i j k h : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hih : i ≠ h) (hjk : j ≠ k) (hjh : j ≠ h) (hkh : k ≠ h) :
    triangleRadical (vertexEdgeLength ℓ i j k) (vertexEdgeLength ℓ i j h)
        (vertexEdgeLength ℓ i k h) =
      gramNegDet ℓ /
        (Real.sinh (edgeLen ℓ i j) ^ 2 * Real.sinh (edgeLen ℓ i k) ^ 2 *
          Real.sinh (edgeLen ℓ i h) ^ 2) := by
  obtain ⟨σ, h0, h1, h2, h3⟩ := exists_perm_quadruple hij hik hih hjk hjh hkh
  let ℓ' := permLengths σ ℓ
  have hpos' : ∀ e, 0 < ℓ' e := permLengths_pos σ hpos
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have hrad0 :
      triangleRadical (vertexEdgeLength ℓ' 0 1 2) (vertexEdgeLength ℓ' 0 1 3)
          (vertexEdgeLength ℓ' 0 2 3) =
        gramNegDet ℓ' /
          (Real.sinh (ℓ' 0) ^ 2 * Real.sinh (ℓ' 1) ^ 2 * Real.sinh (ℓ' 2) ^ 2) := by
    rw [triangleRadical_def, cosh_vertexEdgeLength hpos' h01 h02,
      cosh_vertexEdgeLength hpos' h01 h03, cosh_vertexEdgeLength hpos' h02 h03]
    have he01 : edgeLen ℓ' 0 1 = ℓ' 0 := by rfl
    have he02 : edgeLen ℓ' 0 2 = ℓ' 1 := by rfl
    have he03 : edgeLen ℓ' 0 3 = ℓ' 2 := by rfl
    have he12 : edgeLen ℓ' 1 2 = ℓ' 3 := by rfl
    have he13 : edgeLen ℓ' 1 3 = ℓ' 4 := by rfl
    have he23 : edgeLen ℓ' 2 3 = ℓ' 5 := by rfl
    simp only [vertexEdgeCosh_def, he01, he02, he03, he12, he13, he23]
    have hs0 := (Real.sinh_pos_iff.mpr (hpos' 0)).ne'
    have hs1 := (Real.sinh_pos_iff.mpr (hpos' 1)).ne'
    have hs2 := (Real.sinh_pos_iff.mpr (hpos' 2)).ne'
    have hcs0 := Real.cosh_sq_sub_sinh_sq (ℓ' 0)
    have hcs1 := Real.cosh_sq_sub_sinh_sq (ℓ' 1)
    have hcs2 := Real.cosh_sq_sub_sinh_sq (ℓ' 2)
    rw [gramNegDet_eq]
    field_simp [hs0, hs1, hs2]
    linear_combination
      ((Real.cosh (ℓ' 1) * Real.cosh (ℓ' 2) + Real.cosh (ℓ' 5)) ^ 2 -
          Real.sinh (ℓ' 1) ^ 2 * Real.sinh (ℓ' 2) ^ 2) * hcs0 +
        ((Real.cosh (ℓ' 0) * Real.cosh (ℓ' 2) + Real.cosh (ℓ' 4)) ^ 2 -
          Real.cosh (ℓ' 0) ^ 2 * Real.sinh (ℓ' 2) ^ 2 + Real.cosh (ℓ' 2) ^ 2 - 1) * hcs1 +
        ((Real.cosh (ℓ' 0) * Real.cosh (ℓ' 1) + Real.cosh (ℓ' 3)) ^ 2 -
          Real.cosh (ℓ' 0) ^ 2 * Real.cosh (ℓ' 1) ^ 2 + Real.cosh (ℓ' 0) ^ 2 +
          Real.sinh (ℓ' 1) ^ 2) * hcs2
  simpa [ℓ', h0, h1, h2, h3] using hrad0

/-- Internal dihedral angle along edge `{c, d}` of a hyperideal tetrahedron (`0` when `c = d`). -/
noncomputable def dihedralAngle (ℓ : Fin 6 → ℝ) (c d : Fin 4) : ℝ :=
  if c = d then 0
  else
    let ab := TauCeti.Hyperboloid.finFourCompl c d
    Real.arccos ((gramMatrix ℓ).cofactor ab.1 ab.2 /
      Real.sqrt ((gramMatrix ℓ).cofactor ab.1 ab.1 * (gramMatrix ℓ).cofactor ab.2 ab.2))

theorem dihedralAngle_def (ℓ : Fin 6 → ℝ) (c d : Fin 4) :
    dihedralAngle ℓ c d =
      if c = d then 0
      else
        let ab := TauCeti.Hyperboloid.finFourCompl c d
        Real.arccos ((gramMatrix ℓ).cofactor ab.1 ab.2 /
          Real.sqrt ((gramMatrix ℓ).cofactor ab.1 ab.1 * (gramMatrix ℓ).cofactor ab.2 ab.2)) :=
  by rfl

@[simp, grind =]
theorem dihedralAngle_self (ℓ : Fin 6 → ℝ) (c : Fin 4) : dihedralAngle ℓ c c = 0 := by
  simp [dihedralAngle_def]

theorem dihedralAngle_comm (ℓ : Fin 6 → ℝ) (c d : Fin 4) :
    dihedralAngle ℓ c d = dihedralAngle ℓ d c := by
  by_cases hcd : c = d
  · subst hcd; rfl
  · rw [dihedralAngle_def, dihedralAngle_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcd,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hcd),
      TauCeti.Hyperboloid.finFourCompl_comm]

/-- Formula for `dihedralAngle ℓ c d` using any ordering `(a, b)` of the complementary pair. -/
theorem dihedralAngle_of_compl (ℓ : Fin 6 → ℝ) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    dihedralAngle ℓ c d =
      Real.arccos ((gramMatrix ℓ).cofactor a b /
        Real.sqrt ((gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b)) := by
  rw [dihedralAngle_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcd]
  have ha_mem := (TauCeti.Hyperboloid.mem_finFourCompl_iff hcd).mpr ⟨hac, had⟩
  have hb_mem := (TauCeti.Hyperboloid.mem_finFourCompl_iff hcd).mpr ⟨hbc, hbd⟩
  rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
  · exact absurd rfl hab
  · rfl
  · rw [(isSymm_gramMatrix ℓ).cofactor_apply,
      mul_comm ((gramMatrix ℓ).cofactor _ _) ((gramMatrix ℓ).cofactor _ _)]
  · exact absurd rfl hab

@[simp]
theorem dihedralAngle_permLengths (σ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ) (c d : Fin 4) :
    dihedralAngle (permLengths σ ℓ) c d = dihedralAngle ℓ (σ c) (σ d) := by
  by_cases hcd : c = d
  · subst hcd; simp
  · let ab := TauCeti.Hyperboloid.finFourCompl c d
    have hab : ab.1 ≠ ab.2 := TauCeti.Hyperboloid.finFourCompl_fst_ne_snd hcd
    have hac := (TauCeti.Hyperboloid.finFourCompl_ne_left hcd).1
    have had := (TauCeti.Hyperboloid.finFourCompl_ne_left hcd).2
    have hbc := (TauCeti.Hyperboloid.finFourCompl_ne_right hcd).1
    have hbd := (TauCeti.Hyperboloid.finFourCompl_ne_right hcd).2
    rw [dihedralAngle_of_compl (permLengths σ ℓ) hab hac had hbc hbd hcd,
      dihedralAngle_of_compl ℓ (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne had)
        (σ.injective.ne hbc) (σ.injective.ne hbd) (σ.injective.ne hcd),
      gramMatrix_permLengths, Matrix.cofactor_submatrix_equiv_self]
    rfl

/-- Six-tuple of dihedral angles `dihedralMap ℓ : Fin 6 → ℝ` along the six lexicographic edges. -/
noncomputable def dihedralMap (ℓ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun e ↦ dihedralAngle ℓ (edgePair e).1 (edgePair e).2

theorem dihedralMap_def (ℓ : Fin 6 → ℝ) :
    dihedralMap ℓ = fun e ↦ dihedralAngle ℓ (edgePair e).1 (edgePair e).2 := by rfl

@[simp, grind =]
theorem dihedralMap_apply (ℓ : Fin 6 → ℝ) (e : Fin 6) :
    dihedralMap ℓ e = dihedralAngle ℓ (edgePair e).1 (edgePair e).2 := by rfl

private lemma abs_cofactor_div_sqrt_lt_one {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace)
    {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) :
    |(gramMatrix ℓ).cofactor a b /
      Real.sqrt ((gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b)| < 1 := by
  have hprod_pos : 0 < (gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b :=
    mul_pos_of_neg_of_neg (cofactor_gramMatrix_diag_neg ℓ a) (cofactor_gramMatrix_diag_neg ℓ b)
  have hjac := jacobi_gramMatrix_compl ℓ hab hac had hbc hbd hcd
  have hsinh_pos : 0 < Real.sinh (edgeLen ℓ c d) := Real.sinh_pos_iff.mpr (edgeLen_pos hℓ.1 hcd)
  have hrhs_pos : 0 < gramNegDet ℓ * Real.sinh (edgeLen ℓ c d) ^ 2 :=
    mul_pos hℓ.2 (sq_pos_of_pos hsinh_pos)
  have hsq_lt :
      (gramMatrix ℓ).cofactor a b ^ 2 <
        (gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b) :=
    Real.sqrt_pos.mpr hprod_pos
  rw [abs_div, abs_of_pos hsqrt_pos, div_lt_one hsqrt_pos]
  exact (sq_lt_sq₀ (abs_nonneg _) hsqrt_pos.le).mp
    (by rw [sq_abs, Real.sq_sqrt hprod_pos.le]; exact hsq_lt)

/-- For `ℓ ∈ lengthSpace` and `c ≠ d`, `dihedralAngle ℓ c d ∈ (0, π)`. -/
theorem dihedralAngle_mem_Ioo {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) {c d : Fin 4}
    (hcd : c ≠ d) : dihedralAngle ℓ c d ∈ Ioo 0 Real.pi := by
  let ab := TauCeti.Hyperboloid.finFourCompl c d
  have hab : ab.1 ≠ ab.2 := TauCeti.Hyperboloid.finFourCompl_fst_ne_snd hcd
  have hac := (TauCeti.Hyperboloid.finFourCompl_ne_left hcd).1
  have had := (TauCeti.Hyperboloid.finFourCompl_ne_left hcd).2
  have hbc := (TauCeti.Hyperboloid.finFourCompl_ne_right hcd).1
  have hbd := (TauCeti.Hyperboloid.finFourCompl_ne_right hcd).2
  have habs := abs_lt.mp (abs_cofactor_div_sqrt_lt_one hℓ hab hac had hbc hbd hcd)
  rw [dihedralAngle_of_compl ℓ hab hac had hbc hbd hcd]
  exact ⟨Real.arccos_pos.mpr habs.2, Real.arccos_lt_pi.mpr habs.1⟩

/-- Cofactor formula for `cos (dihedralAngle ℓ c d)` when `ℓ ∈ lengthSpace`. -/
theorem cos_dihedralAngle {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Real.cos (dihedralAngle ℓ c d) =
      (gramMatrix ℓ).cofactor a b /
        Real.sqrt ((gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b) := by
  have habs := abs_lt.mp (abs_cofactor_div_sqrt_lt_one hℓ hab hac had hbc hbd hcd)
  rw [dihedralAngle_of_compl ℓ hab hac had hbc hbd hcd]
  exact Real.cos_arccos habs.1.le habs.2.le

/-- Cofactor-determinant formula for `sin (dihedralAngle ℓ c d)` when `ℓ ∈ lengthSpace`. -/
theorem sin_dihedralAngle {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Real.sin (dihedralAngle ℓ c d) =
      Real.sqrt (gramNegDet ℓ) * Real.sinh (edgeLen ℓ c d) /
        Real.sqrt ((gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b) := by
  have hmem := dihedralAngle_mem_Ioo hℓ hcd
  have hsin_pos : 0 < Real.sin (dihedralAngle ℓ c d) :=
    Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
  have hprod_pos : 0 < (gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b :=
    mul_pos_of_neg_of_neg (cofactor_gramMatrix_diag_neg ℓ a) (cofactor_gramMatrix_diag_neg ℓ b)
  have hsinh_pos : 0 < Real.sinh (edgeLen ℓ c d) := Real.sinh_pos_iff.mpr (edgeLen_pos hℓ.1 hcd)
  have hrhs_nonneg : 0 ≤ Real.sqrt (gramNegDet ℓ) * Real.sinh (edgeLen ℓ c d) /
      Real.sqrt ((gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsinh_pos.le) (Real.sqrt_nonneg _)
  refine (sq_eq_sq₀ hsin_pos.le hrhs_nonneg).mp ?_
  rw [Real.sin_sq, cos_dihedralAngle hℓ hab hac had hbc hbd hcd, div_pow, div_pow, mul_pow,
    Real.sq_sqrt hprod_pos.le, Real.sq_sqrt hℓ.2.le,
    ← jacobi_gramMatrix_compl ℓ hab hac had hbc hbd hcd, sub_div, div_self hprod_pos.ne']

/-- **Vertex-triangle hyperbolic cosine law**: for `ℓ ∈ lengthSpace` and pairwise distinct
`i, j, k, h`, `cos (dihedralAngle ℓ i h)` equals the hyperbolic cosine-law ratio of the vertex
triangle at `i` opposite `vertexEdgeLength ℓ i j k`. -/
theorem cos_dihedralAngle_eq_vertex_cosine_law {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace)
    {i j k h : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hih : i ≠ h) (hjk : j ≠ k) (hjh : j ≠ h)
    (hkh : k ≠ h) :
    Real.cos (dihedralAngle ℓ i h) =
      (Real.cosh (vertexEdgeLength ℓ i j h) * Real.cosh (vertexEdgeLength ℓ i k h) -
          Real.cosh (vertexEdgeLength ℓ i j k)) /
        (Real.sinh (vertexEdgeLength ℓ i j h) * Real.sinh (vertexEdgeLength ℓ i k h)) := by
  rw [cos_dihedralAngle hℓ hjk hij.symm hjh hik.symm hkh hih,
    cosh_vertexEdgeLength hℓ.1 hij hih, cosh_vertexEdgeLength hℓ.1 hik hih,
    cosh_vertexEdgeLength hℓ.1 hij hik,
    sinh_vertexEdgeLength hℓ.1 hij hih hik hjh hjk hkh.symm,
    sinh_vertexEdgeLength hℓ.1 hik hih hij hkh hjk.symm hjh.symm]
  simp only [vertexEdgeCosh_def]
  have hcof_j : 0 < -(gramMatrix ℓ).cofactor j j := neg_pos.mpr (cofactor_gramMatrix_diag_neg ℓ j)
  have hcof_k : 0 < -(gramMatrix ℓ).cofactor k k := neg_pos.mpr (cofactor_gramMatrix_diag_neg ℓ k)
  have hsqrt_mul :
      Real.sqrt (-(gramMatrix ℓ).cofactor k k) * Real.sqrt (-(gramMatrix ℓ).cofactor j j) =
        Real.sqrt ((gramMatrix ℓ).cofactor j j * (gramMatrix ℓ).cofactor k k) := by
    rw [mul_comm, ← Real.sqrt_mul hcof_j.le]; congr 1; ring
  have hsij := (Real.sinh_pos_iff.mpr (edgeLen_pos hℓ.1 hij)).ne'
  have hsik := (Real.sinh_pos_iff.mpr (edgeLen_pos hℓ.1 hik)).ne'
  have hsih := (Real.sinh_pos_iff.mpr (edgeLen_pos hℓ.1 hih)).ne'
  have hsk := (Real.sqrt_pos.mpr hcof_k).ne'
  have hsj := (Real.sqrt_pos.mpr hcof_j).ne'
  have hskj : Real.sqrt ((gramMatrix ℓ).cofactor j j * (gramMatrix ℓ).cofactor k k) ≠ 0 := by
    rw [← hsqrt_mul]; exact mul_ne_zero hsk hsj
  rw [cofactor_gramMatrix_offDiag_eq ℓ hjk hij.symm hjh hik.symm hkh hih]
  simp only [edgeLen_comm ℓ j i, edgeLen_comm ℓ k i]
  have hcs_ih := Real.cosh_sq_sub_sinh_sq (edgeLen ℓ i h)
  field_simp [hsij, hsik, hsih, hsk, hsj, hskj]
  rw [mul_assoc, hsqrt_mul]
  linear_combination
    -Real.sqrt ((gramMatrix ℓ).cofactor j j * (gramMatrix ℓ).cofactor k k) *
      (Real.cosh (edgeLen ℓ i j) * Real.cosh (edgeLen ℓ i k) + Real.cosh (edgeLen ℓ j k)) *
      hcs_ih

end HyperidealTetrahedron
