/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.Directed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real

/-!
# Oriented Incidence Matrix, Vertex Laplacian, and Edge Laplacian

Develops the oriented incidence matrix `DirectedMultigraph.orientedIncidenceMatrix`, the
combinatorial and weighted vertex Laplacians `DirectedMultigraph.vertexLaplacian` and
`DirectedMultigraph.weightedVertexLaplacian`, and the unweighted and weighted edge Laplacians
`DirectedMultigraph.edgeLaplacian` and `DirectedMultigraph.weightedEdgeLaplacian` for an
arbitrary directed multigraph `DirectedMultigraph V E`.

We establish quadratic-form identities, positive semidefiniteness, kernel characterizations
(co-boundary and cycle-space descriptions), positive definiteness of the edge Laplacian via
injectivity of the transpose incidence map, trace identities on loopless multigraphs, symmetric
square-root similarity of the positively weighted edge Laplacian, and concrete non-degenerate
path and cycle witnesses (`path3`, `cycle3`).

All results are proved under standard Lean axioms.

## Main declarations

- `DirectedMultigraph.orientedIncidenceMatrix`, `DirectedMultigraph.orientedIncidenceMatrix_def`,
  `DirectedMultigraph.orientedIncidenceMatrix_apply`,
  `DirectedMultigraph.orientedIncidenceMatrix_apply_of_loop`,
  `DirectedMultigraph.orientedIncidenceMatrix_apply_tgt`,
  `DirectedMultigraph.orientedIncidenceMatrix_apply_src`,
  `DirectedMultigraph.orientedIncidenceMatrix_apply_of_ne`,
  `DirectedMultigraph.orientedIncidenceMatrix_mulVec_apply`,
  `DirectedMultigraph.orientedIncidenceMatrix_mulVec_const`,
  `DirectedMultigraph.orientedIncidenceMatrix_transpose_mulVec_apply`
- `DirectedMultigraph.vertexLaplacian`, `DirectedMultigraph.vertexLaplacian_def`,
  `DirectedMultigraph.isSymm_vertexLaplacian`, `DirectedMultigraph.isHermitian_vertexLaplacian`,
  `DirectedMultigraph.dotProduct_vertexLaplacian_mulVec`,
  `DirectedMultigraph.posSemidef_vertexLaplacian`,
  `DirectedMultigraph.vertexLaplacian_mulVec_const`,
  `DirectedMultigraph.vertexLaplacian_mulVec_eq_zero_iff`,
  `DirectedMultigraph.vertexLaplacian_mulVec_eq_zero_iff_forall_edge`
- `DirectedMultigraph.weightedVertexLaplacian`,
  `DirectedMultigraph.weightedVertexLaplacian_def`,
  `DirectedMultigraph.weightedVertexLaplacian_one`,
  `DirectedMultigraph.isSymm_weightedVertexLaplacian`,
  `DirectedMultigraph.isHermitian_weightedVertexLaplacian`,
  `DirectedMultigraph.dotProduct_weightedVertexLaplacian_mulVec`,
  `DirectedMultigraph.posSemidef_weightedVertexLaplacian`,
  `DirectedMultigraph.weightedVertexLaplacian_mulVec_const`,
  `DirectedMultigraph.weightedVertexLaplacian_mulVec_eq_zero_iff`
- `DirectedMultigraph.edgeLaplacian`, `DirectedMultigraph.edgeLaplacian_def`,
  `DirectedMultigraph.isSymm_edgeLaplacian`, `DirectedMultigraph.isHermitian_edgeLaplacian`,
  `DirectedMultigraph.dotProduct_edgeLaplacian_mulVec`,
  `DirectedMultigraph.posSemidef_edgeLaplacian`,
  `DirectedMultigraph.edgeLaplacian_mulVec_eq_zero_iff`,
  `DirectedMultigraph.posDef_edgeLaplacian_iff`,
  `DirectedMultigraph.edgeLaplacian_diag_of_isLoop`,
  `DirectedMultigraph.edgeLaplacian_diag_of_not_isLoop`,
  `DirectedMultigraph.trace_vertexLaplacian_eq_trace_edgeLaplacian`,
  `DirectedMultigraph.trace_edgeLaplacian_of_isLoopless`,
  `DirectedMultigraph.trace_vertexLaplacian_of_isLoopless`
- `DirectedMultigraph.weightedEdgeLaplacian`, `DirectedMultigraph.weightedEdgeLaplacian_def`,
  `DirectedMultigraph.weightedEdgeLaplacian_one`,
  `DirectedMultigraph.weightedEdgeLaplacian_mulVec_apply`,
  `DirectedMultigraph.weightedEdgeLaplacian_similar_symm`,
  `DirectedMultigraph.posSemidef_diag_mul_edgeLaplacian_mul_diag`,
  `DirectedMultigraph.posDef_sqrt_weightedEdgeLaplacian_iff`
- `DirectedMultigraph.path3`, `DirectedMultigraph.cycle3`,
  `DirectedMultigraph.posDef_edgeLaplacian_path3`,
  `DirectedMultigraph.edgeLaplacian_cycle3_mulVec_one`,
  `DirectedMultigraph.not_posDef_edgeLaplacian_cycle3`
-/

public section

open scoped BigOperators Matrix

namespace DirectedMultigraph

variable {V E : Type*}

/-! ### Oriented Incidence Matrix -/

section Incidence

/-- The oriented edge-by-vertex incidence matrix `H ∈ Matrix E V R` of a directed multigraph `G`,
with entry `(H)ₑᵥ = [tgt e = v] - [src e = v]`. -/
@[expose] def orientedIncidenceMatrix [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] : Matrix E V R :=
  Matrix.of fun e v ↦ (if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0)

/-- Definitional formula for `DirectedMultigraph.orientedIncidenceMatrix`. -/
theorem orientedIncidenceMatrix_def [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] :
    G.orientedIncidenceMatrix R =
      Matrix.of fun e v ↦ (if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0) :=
  rfl

/-- Entry evaluation of `DirectedMultigraph.orientedIncidenceMatrix`. -/
@[simp] theorem orientedIncidenceMatrix_apply [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] (e : E) (v : V) :
    G.orientedIncidenceMatrix R e v =
      (if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0) :=
  rfl

/-- Every row corresponding to a loop is identically zero in the oriented incidence matrix. -/
theorem orientedIncidenceMatrix_apply_of_loop [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] {e : E} (he : G.IsLoop e) (v : V) :
    G.orientedIncidenceMatrix R e v = 0 := by
  rw [isLoop_def] at he
  simp [he]

/-- On a non-loop edge `e`, the oriented incidence entry at `G.tgt e` is `1`. -/
theorem orientedIncidenceMatrix_apply_tgt [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] {e : E} (he : ¬ G.IsLoop e) :
    G.orientedIncidenceMatrix R e (G.tgt e) = 1 := by
  rw [isLoop_def] at he
  simp [he]

/-- On a non-loop edge `e`, the oriented incidence entry at `G.src e` is `-1`. -/
theorem orientedIncidenceMatrix_apply_src [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] {e : E} (he : ¬ G.IsLoop e) :
    G.orientedIncidenceMatrix R e (G.src e) = -1 := by
  rw [isLoop_def] at he
  simp [Ne.symm he]

/-- The oriented incidence entry vanishes at any vertex neither the source nor target of `e`. -/
theorem orientedIncidenceMatrix_apply_of_ne [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] {e : E} {v : V} (hs : G.src e ≠ v) (ht : G.tgt e ≠ v) :
    G.orientedIncidenceMatrix R e v = 0 := by
  simp [hs, ht]

/-- Applying the oriented incidence matrix to a vertex potential `x` computes edge differences
`(H *ᵥ x) e = x (G.tgt e) - x (G.src e)`. -/
theorem orientedIncidenceMatrix_mulVec_apply [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V E) (R : Type*) [Ring R] (x : V → R) (e : E) :
    (G.orientedIncidenceMatrix R *ᵥ x) e = x (G.tgt e) - x (G.src e) := by
  simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- Constant vertex potentials lie in the kernel of the oriented incidence matrix. -/
theorem orientedIncidenceMatrix_mulVec_const [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V E) (R : Type*) [Ring R] (c : R) :
    G.orientedIncidenceMatrix R *ᵥ (fun _ ↦ c) = 0 := by
  ext e
  simp [orientedIncidenceMatrix_mulVec_apply]

/-- Applying the transpose oriented incidence matrix to an edge flow `y` computes net inflow
minus outflow at each vertex `v`. -/
theorem orientedIncidenceMatrix_transpose_mulVec_apply [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (R : Type*) [Ring R] (y : E → R) (v : V) :
    ((G.orientedIncidenceMatrix R)ᵀ *ᵥ y) v =
      ∑ e ∈ G.inEdges v, y e - ∑ e ∈ G.outEdges v, y e := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, orientedIncidenceMatrix_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, inEdges_def, outEdges_def,
    Finset.sum_filter]

end Incidence

/-! ### Vertex Laplacian and Weighted Vertex Laplacian -/

section VertexLaplacian

/-- The combinatorial vertex Laplacian `L_V = Hᵀ * H` of a directed multigraph `G`. -/
@[expose] def vertexLaplacian [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] : Matrix V V R :=
  (G.orientedIncidenceMatrix R)ᵀ * G.orientedIncidenceMatrix R

/-- Definitional formula for `DirectedMultigraph.vertexLaplacian`. -/
theorem vertexLaplacian_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] :
    G.vertexLaplacian R = (G.orientedIncidenceMatrix R)ᵀ * G.orientedIncidenceMatrix R :=
  rfl

/-- The vertex Laplacian is symmetric over any commutative ring. -/
theorem isSymm_vertexLaplacian [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [CommRing R] :
    (G.vertexLaplacian R).IsSymm := by
  rw [Matrix.IsSymm, vertexLaplacian_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The vertex Laplacian is Hermitian over any ring with trivial star involution. -/
theorem isHermitian_vertexLaplacian [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] [StarRing R] [TrivialStar R] :
    (G.vertexLaplacian R).IsHermitian := by
  rw [Matrix.IsHermitian, vertexLaplacian_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose]

/-- Dirichlet energy identity: `x ⬝ᵥ (L_V *ᵥ x) = ∑ e, (x (tgt e) - x (src e)) ^ 2`. -/
theorem dotProduct_vertexLaplacian_mulVec [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (R : Type*) [CommRing R] (x : V → R) :
    x ⬝ᵥ (G.vertexLaplacian R *ᵥ x) = ∑ e : E, (x (G.tgt e) - x (G.src e)) ^ 2 := by
  rw [vertexLaplacian_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp [dotProduct, orientedIncidenceMatrix_mulVec_apply, sq]

/-- The real vertex Laplacian is positive semidefinite. -/
theorem posSemidef_vertexLaplacian [Finite V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    (G.vertexLaplacian ℝ).PosSemidef := by
  rw [vertexLaplacian_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (G.orientedIncidenceMatrix ℝ)

/-- Constant vertex potentials lie in the kernel of the vertex Laplacian. -/
theorem vertexLaplacian_mulVec_const [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (R : Type*) [Ring R] (c : R) :
    G.vertexLaplacian R *ᵥ (fun _ ↦ c) = 0 := by
  rw [vertexLaplacian_def, ← Matrix.mulVec_mulVec, orientedIncidenceMatrix_mulVec_const,
    Matrix.mulVec_zero]

/-- Over `ℝ`, the kernel of `L_V` coincides with the kernel of the oriented incidence matrix. -/
theorem vertexLaplacian_mulVec_eq_zero_iff [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (x : V → ℝ) :
    G.vertexLaplacian ℝ *ᵥ x = 0 ↔ G.orientedIncidenceMatrix ℝ *ᵥ x = 0 := by
  constructor
  · intro hx
    have h0 : x ⬝ᵥ (G.vertexLaplacian ℝ *ᵥ x) = 0 := by simp [hx]
    rw [dotProduct_vertexLaplacian_mulVec] at h0
    have hsq : ∀ e ∈ (Finset.univ : Finset E), (x (G.tgt e) - x (G.src e)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ sq_nonneg _).mp h0
    ext e
    rw [orientedIncidenceMatrix_mulVec_apply]
    exact sq_eq_zero_iff.mp (hsq e (Finset.mem_univ e))
  · intro hx
    rw [vertexLaplacian_def, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- Over `ℝ`, `L_V *ᵥ x = 0` if and only if `x` is constant across every directed edge. -/
theorem vertexLaplacian_mulVec_eq_zero_iff_forall_edge [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (x : V → ℝ) :
    G.vertexLaplacian ℝ *ᵥ x = 0 ↔ ∀ e : E, x (G.src e) = x (G.tgt e) := by
  rw [vertexLaplacian_mulVec_eq_zero_iff]
  constructor
  · intro hx e
    have h := congr_fun hx e
    rw [orientedIncidenceMatrix_mulVec_apply, Pi.zero_apply, sub_eq_zero] at h
    exact h.symm
  · intro h
    ext e
    rw [orientedIncidenceMatrix_mulVec_apply, Pi.zero_apply, h e, sub_self]

/-- The edge-weighted vertex Laplacian `Hᵀ * diag(w) * H` of a directed multigraph `G`. -/
@[expose] def weightedVertexLaplacian [Fintype E] [DecidableEq E] [DecidableEq V]
    {R : Type*} [CommRing R] (G : DirectedMultigraph V E) (w : E → R) : Matrix V V R :=
  (G.orientedIncidenceMatrix R)ᵀ * Matrix.diagonal w * G.orientedIncidenceMatrix R

/-- Definitional formula for `DirectedMultigraph.weightedVertexLaplacian`. -/
theorem weightedVertexLaplacian_def [Fintype E] [DecidableEq E] [DecidableEq V]
    {R : Type*} [CommRing R] (G : DirectedMultigraph V E) (w : E → R) :
    G.weightedVertexLaplacian w =
      (G.orientedIncidenceMatrix R)ᵀ * Matrix.diagonal w * G.orientedIncidenceMatrix R :=
  rfl

/-- Unit edge weights recover the unweighted vertex Laplacian. -/
@[simp] theorem weightedVertexLaplacian_one [Fintype E] [DecidableEq E] [DecidableEq V]
    {R : Type*} [CommRing R] (G : DirectedMultigraph V E) :
    G.weightedVertexLaplacian (1 : E → R) = G.vertexLaplacian R := by
  simp [weightedVertexLaplacian_def, vertexLaplacian_def]

/-- The weighted vertex Laplacian is symmetric over any commutative ring. -/
theorem isSymm_weightedVertexLaplacian [Fintype E] [DecidableEq E] [DecidableEq V]
    {R : Type*} [CommRing R] (G : DirectedMultigraph V E) (w : E → R) :
    (G.weightedVertexLaplacian w).IsSymm := by
  rw [Matrix.IsSymm, weightedVertexLaplacian_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The weighted vertex Laplacian is Hermitian over any commutative ring with trivial star. -/
theorem isHermitian_weightedVertexLaplacian [Fintype E] [DecidableEq E] [DecidableEq V]
    {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    (G : DirectedMultigraph V E) (w : E → R) :
    (G.weightedVertexLaplacian w).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_weightedVertexLaplacian w

/-- Weighted Dirichlet energy identity:
`x ⬝ᵥ (L_{V,w} *ᵥ x) = ∑ e, w e * (x (tgt e) - x (src e)) ^ 2`. -/
theorem dotProduct_weightedVertexLaplacian_mulVec [Fintype V] [Fintype E]
    [DecidableEq E] [DecidableEq V] {R : Type*} [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (x : V → R) :
    x ⬝ᵥ (G.weightedVertexLaplacian w *ᵥ x) =
      ∑ e : E, w e * (x (G.tgt e) - x (G.src e)) ^ 2 := by
  rw [weightedVertexLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, orientedIncidenceMatrix_mulVec_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- The real weighted vertex Laplacian is positive semidefinite for nonnegative edge weights. -/
theorem posSemidef_weightedVertexLaplacian [Finite V] [Fintype E]
    [DecidableEq E] [DecidableEq V] (G : DirectedMultigraph V E) {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) :
    (G.weightedVertexLaplacian w).PosSemidef := by
  rw [weightedVertexLaplacian_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_diagonal_iff.mpr hw).conjTranspose_mul_mul_same
    (G.orientedIncidenceMatrix ℝ)

/-- Constant vertex potentials lie in the kernel of the weighted vertex Laplacian. -/
theorem weightedVertexLaplacian_mulVec_const [Fintype V] [Fintype E]
    [DecidableEq E] [DecidableEq V] {R : Type*} [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (c : R) :
    G.weightedVertexLaplacian w *ᵥ (fun _ ↦ c) = 0 := by
  rw [weightedVertexLaplacian_def, ← Matrix.mulVec_mulVec, orientedIncidenceMatrix_mulVec_const,
    Matrix.mulVec_zero]

/-- For strictly positive real edge weights, `L_{V,w} *ᵥ x = 0` if and only if `x` is constant
across every directed edge. -/
theorem weightedVertexLaplacian_mulVec_eq_zero_iff [Fintype V] [Fintype E]
    [DecidableEq E] [DecidableEq V] (G : DirectedMultigraph V E) {w : E → ℝ}
    (hw : ∀ e, 0 < w e) (x : V → ℝ) :
    G.weightedVertexLaplacian w *ᵥ x = 0 ↔ ∀ e : E, x (G.src e) = x (G.tgt e) := by
  constructor
  · intro hx e
    have h0 : x ⬝ᵥ (G.weightedVertexLaplacian w *ᵥ x) = 0 := by simp [hx]
    rw [dotProduct_weightedVertexLaplacian_mulVec] at h0
    have hterm : w e * (x (G.tgt e) - x (G.src e)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        mul_nonneg (hw a).le (sq_nonneg _)).mp h0 e (Finset.mem_univ e)
    have hsq : (x (G.tgt e) - x (G.src e)) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (hw e).ne'
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
  · intro h
    have hHx : G.orientedIncidenceMatrix ℝ *ᵥ x = 0 := by
      ext e
      rw [orientedIncidenceMatrix_mulVec_apply, Pi.zero_apply, h e, sub_self]
    rw [weightedVertexLaplacian_def, ← Matrix.mulVec_mulVec, hHx, Matrix.mulVec_zero]

end VertexLaplacian

/-! ### Edge Laplacian and Trace Identities -/

section EdgeLaplacian

/-- The edge Laplacian `L_E = H * Hᵀ` of a directed multigraph `G`. -/
@[expose] def edgeLaplacian [Fintype V] [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] : Matrix E E R :=
  G.orientedIncidenceMatrix R * (G.orientedIncidenceMatrix R)ᵀ

/-- Definitional formula for `DirectedMultigraph.edgeLaplacian`. -/
theorem edgeLaplacian_def [Fintype V] [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] :
    G.edgeLaplacian R = G.orientedIncidenceMatrix R * (G.orientedIncidenceMatrix R)ᵀ :=
  rfl

/-- The edge Laplacian is symmetric over any commutative ring. -/
theorem isSymm_edgeLaplacian [Fintype V] [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [CommRing R] :
    (G.edgeLaplacian R).IsSymm := by
  rw [Matrix.IsSymm, edgeLaplacian_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The edge Laplacian is Hermitian over any ring with trivial star involution. -/
theorem isHermitian_edgeLaplacian [Fintype V] [DecidableEq V] (G : DirectedMultigraph V E)
    (R : Type*) [Ring R] [StarRing R] [TrivialStar R] :
    (G.edgeLaplacian R).IsHermitian := by
  rw [Matrix.IsHermitian, edgeLaplacian_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose]

/-- Quadratic-form identity for the edge Laplacian:
`y ⬝ᵥ (L_E *ᵥ y) = (Hᵀ *ᵥ y) ⬝ᵥ (Hᵀ *ᵥ y)`. -/
theorem dotProduct_edgeLaplacian_mulVec [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (R : Type*) [CommRing R] (y : E → R) :
    y ⬝ᵥ (G.edgeLaplacian R *ᵥ y) =
      ((G.orientedIncidenceMatrix R)ᵀ *ᵥ y) ⬝ᵥ ((G.orientedIncidenceMatrix R)ᵀ *ᵥ y) := by
  rw [edgeLaplacian_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- The real edge Laplacian is positive semidefinite. -/
theorem posSemidef_edgeLaplacian [Fintype V] [Finite E] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    (G.edgeLaplacian ℝ).PosSemidef := by
  rw [edgeLaplacian_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose (G.orientedIncidenceMatrix ℝ)

/-- Over `ℝ`, the kernel of the edge Laplacian equals the cycle space `ker(Hᵀ)`. -/
theorem edgeLaplacian_mulVec_eq_zero_iff [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (y : E → ℝ) :
    G.edgeLaplacian ℝ *ᵥ y = 0 ↔ (G.orientedIncidenceMatrix ℝ)ᵀ *ᵥ y = 0 := by
  constructor
  · intro hy
    have h0 : y ⬝ᵥ (G.edgeLaplacian ℝ *ᵥ y) = 0 := by simp [hy]
    rw [dotProduct_edgeLaplacian_mulVec] at h0
    have hsq : ∀ v ∈ (Finset.univ : Finset V),
        ((G.orientedIncidenceMatrix ℝ)ᵀ *ᵥ y) v * ((G.orientedIncidenceMatrix ℝ)ᵀ *ᵥ y) v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_self_nonneg _).mp h0
    ext v
    exact mul_self_eq_zero.mp (hsq v (Finset.mem_univ v))
  · intro hy
    rw [edgeLaplacian_def, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]

/-- Over `ℝ`, the edge Laplacian is positive definite if and only if `Hᵀ` is injective
(equivalently, the cycle space `ker(Hᵀ)` is trivial). -/
theorem posDef_edgeLaplacian_iff [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    (G.edgeLaplacian ℝ).PosDef ↔
      Function.Injective ((G.orientedIncidenceMatrix ℝ)ᵀ.mulVecLin) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    by_contra hne
    have hlt := hpos hne
    simp only [star_trivial, dotProduct_edgeLaplacian_mulVec] at hlt
    have hy0 : (G.orientedIncidenceMatrix ℝ)ᵀ *ᵥ y = 0 := hy
    simp [hy0] at hlt
  · intro hinj
    refine ⟨G.isHermitian_edgeLaplacian ℝ, fun y hy ↦ ?_⟩
    simp only [star_trivial, dotProduct_edgeLaplacian_mulVec]
    have hne : (G.orientedIncidenceMatrix ℝ)ᵀ *ᵥ y ≠ 0 := by
      intro h0
      apply hy
      apply hinj
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_zero]
      exact h0
    have hnonneg : 0 ≤ ((G.orientedIncidenceMatrix ℝ)ᵀ *ᵥ y) ⬝ᵥ
        ((G.orientedIncidenceMatrix ℝ)ᵀ *ᵥ y) :=
      Finset.sum_nonneg fun v _ ↦ mul_self_nonneg _
    refine lt_of_le_of_ne hnonneg ?_
    intro heq
    apply hne
    ext v
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ mul_self_nonneg _).mp heq.symm
      v (Finset.mem_univ v)
    exact mul_self_eq_zero.mp hsq

/-- A loop edge contributes `0` to the diagonal of the edge Laplacian. -/
theorem edgeLaplacian_diag_of_isLoop [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V E) (R : Type*) [Ring R] {e : E} (he : G.IsLoop e) :
    G.edgeLaplacian R e e = 0 := by
  rw [edgeLaplacian_def, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [orientedIncidenceMatrix_apply_of_loop G R he v, zero_mul]

/-- A non-loop edge contributes `2` to the diagonal of the edge Laplacian. -/
theorem edgeLaplacian_diag_of_not_isLoop [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V E) (R : Type*) [Ring R] {e : E} (he : ¬ G.IsLoop e) :
    G.edgeLaplacian R e e = 2 := by
  rw [isLoop_def] at he
  rw [edgeLaplacian_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, orientedIncidenceMatrix_apply]
  have hterm : ∀ v : V,
      ((if G.tgt e = v then (1 : R) else 0) - (if G.src e = v then 1 else 0)) *
      ((if G.tgt e = v then (1 : R) else 0) - (if G.src e = v then 1 else 0)) =
      (if G.tgt e = v then (1 : R) else 0) + (if G.src e = v then 1 else 0) := by
    intro v
    by_cases ht : G.tgt e = v
    · have hs : G.src e ≠ v := fun h ↦ he (h.trans ht.symm)
      simp [ht, hs]
    · by_cases hs : G.src e = v
      · simp [ht, hs]
      · simp [ht, hs]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp [one_add_one_eq_two]

/-- The vertex Laplacian and edge Laplacian have equal trace. -/
theorem trace_vertexLaplacian_eq_trace_edgeLaplacian [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (R : Type*) [CommRing R] :
    Matrix.trace (G.vertexLaplacian R) = Matrix.trace (G.edgeLaplacian R) := by
  rw [vertexLaplacian_def, edgeLaplacian_def, Matrix.trace_mul_comm]

/-- For a loopless directed multigraph, `trace (L_E) = 2 * |E|`. -/
theorem trace_edgeLaplacian_of_isLoopless [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (R : Type*) [Ring R] (hG : G.IsLoopless) :
    Matrix.trace (G.edgeLaplacian R) = 2 * Fintype.card E := by
  rw [isLoopless_iff] at hG
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [edgeLaplacian_diag_of_not_isLoop G R (hG _)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_two, two_mul]

/-- For a loopless directed multigraph over a commutative ring, `trace (L_V) = 2 * |E|`. -/
theorem trace_vertexLaplacian_of_isLoopless [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (R : Type*) [CommRing R] (hG : G.IsLoopless) :
    Matrix.trace (G.vertexLaplacian R) = 2 * Fintype.card E := by
  rw [trace_vertexLaplacian_eq_trace_edgeLaplacian, trace_edgeLaplacian_of_isLoopless G R hG]

end EdgeLaplacian

/-! ### Weighted Edge Laplacian -/

section WeightedEdgeLaplacian

/-- The edge-weighted edge Laplacian `diag(w) * L_E` of a directed multigraph `G`. -/
@[expose] def weightedEdgeLaplacian [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {R : Type*} [Ring R] (G : DirectedMultigraph V E) (w : E → R) : Matrix E E R :=
  Matrix.diagonal w * G.edgeLaplacian R

/-- Definitional formula for `DirectedMultigraph.weightedEdgeLaplacian`. -/
theorem weightedEdgeLaplacian_def [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {R : Type*} [Ring R] (G : DirectedMultigraph V E) (w : E → R) :
    G.weightedEdgeLaplacian w = Matrix.diagonal w * G.edgeLaplacian R :=
  rfl

/-- Unit edge weights recover the unweighted edge Laplacian. -/
@[simp] theorem weightedEdgeLaplacian_one [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {R : Type*} [Ring R] (G : DirectedMultigraph V E) :
    G.weightedEdgeLaplacian (1 : E → R) = G.edgeLaplacian R := by
  simp [weightedEdgeLaplacian_def]

/-- Action of the weighted edge Laplacian on an edge vector scales each coordinate of `L_E *ᵥ y`
by the corresponding edge weight. -/
theorem weightedEdgeLaplacian_mulVec_apply [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {R : Type*} [Ring R] (G : DirectedMultigraph V E) (w : E → R) (y : E → R) (e : E) :
    (G.weightedEdgeLaplacian w *ᵥ y) e = w e * (G.edgeLaplacian R *ᵥ y) e := by
  rw [weightedEdgeLaplacian_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

/-- For strictly positive real edge weights, the weighted edge Laplacian `diag(w) * L_E` is
similar via `diag(√w)` to the symmetric matrix `diag(√w) * L_E * diag(√w)`. -/
theorem weightedEdgeLaplacian_similar_symm [Fintype V] [Fintype E]
    [DecidableEq E] [DecidableEq V] (G : DirectedMultigraph V E) {w : E → ℝ}
    (hw : ∀ e, 0 < w e) :
    Matrix.diagonal (fun e ↦ (Real.sqrt (w e))⁻¹) * G.weightedEdgeLaplacian w *
      Matrix.diagonal (fun e ↦ Real.sqrt (w e)) =
      Matrix.diagonal (fun e ↦ Real.sqrt (w e)) * G.edgeLaplacian ℝ *
      Matrix.diagonal (fun e ↦ Real.sqrt (w e)) := by
  rw [weightedEdgeLaplacian_def, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun e ↦ (Real.sqrt (w e))⁻¹ * w e) = fun e ↦ Real.sqrt (w e) := by
    funext e
    have hpos : 0 < Real.sqrt (w e) := Real.sqrt_pos.mpr (hw e)
    calc (Real.sqrt (w e))⁻¹ * w e
        = (Real.sqrt (w e))⁻¹ * (Real.sqrt (w e) * Real.sqrt (w e)) := by
            rw [Real.mul_self_sqrt (hw e).le]
      _ = Real.sqrt (w e) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  rw [hdiag]

/-- Any symmetric real diagonal congruence `diag(d) * L_E * diag(d)` of the real edge Laplacian
is positive semidefinite. -/
theorem posSemidef_diag_mul_edgeLaplacian_mul_diag [Fintype V] [Fintype E]
    [DecidableEq E] [DecidableEq V] (G : DirectedMultigraph V E) (d : E → ℝ) :
    (Matrix.diagonal d * G.edgeLaplacian ℝ * Matrix.diagonal d).PosSemidef := by
  have hD : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hPSD := G.posSemidef_edgeLaplacian.conjTranspose_mul_mul_same (Matrix.diagonal d)
  rwa [hD] at hPSD

/-- For strictly positive real edge weights, `diag(√w) * L_E * diag(√w)` is positive definite
if and only if `L_E` is positive definite. -/
theorem posDef_sqrt_weightedEdgeLaplacian_iff [Fintype V] [Fintype E]
    [DecidableEq E] [DecidableEq V] (G : DirectedMultigraph V E) {w : E → ℝ}
    (hw : ∀ e, 0 < w e) :
    (Matrix.diagonal (fun e ↦ Real.sqrt (w e)) * G.edgeLaplacian ℝ *
      Matrix.diagonal (fun e ↦ Real.sqrt (w e))).PosDef ↔
      (G.edgeLaplacian ℝ).PosDef := by
  have hD_inj : Function.Injective (Matrix.diagonal (fun e ↦ Real.sqrt (w e))).mulVec := by
    intro x y hxy
    ext e
    have h := congr_fun hxy e
    simp only [Matrix.mulVec_diagonal] at h
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hw e)).ne' h
  have hDinv_inj :
      Function.Injective (Matrix.diagonal (fun e ↦ (Real.sqrt (w e))⁻¹)).mulVec := by
    intro x y hxy
    ext e
    have h := congr_fun hxy e
    simp only [Matrix.mulVec_diagonal] at h
    exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (hw e)).ne') h
  constructor
  · intro hPD
    have hconj := hPD.conjTranspose_mul_mul_same hDinv_inj
    have hinv_l : Matrix.diagonal (fun e ↦ (Real.sqrt (w e))⁻¹) *
        Matrix.diagonal (fun e ↦ Real.sqrt (w e)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with e
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw e)).ne'
    have hinv_r : Matrix.diagonal (fun e ↦ Real.sqrt (w e)) *
        Matrix.diagonal (fun e ↦ (Real.sqrt (w e))⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with e
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw e)).ne'
    have heq : (Matrix.diagonal (fun e ↦ (Real.sqrt (w e))⁻¹))ᴴ *
        (Matrix.diagonal (fun e ↦ Real.sqrt (w e)) * G.edgeLaplacian ℝ *
          Matrix.diagonal (fun e ↦ Real.sqrt (w e))) *
        Matrix.diagonal (fun e ↦ (Real.sqrt (w e))⁻¹) = G.edgeLaplacian ℝ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
      calc Matrix.diagonal (fun e ↦ (Real.sqrt (w e))⁻¹) *
              (Matrix.diagonal (fun e ↦ Real.sqrt (w e)) * G.edgeLaplacian ℝ *
                Matrix.diagonal (fun e ↦ Real.sqrt (w e))) *
              Matrix.diagonal (fun e ↦ (Real.sqrt (w e))⁻¹)
          = (Matrix.diagonal (fun e ↦ (Real.sqrt (w e))⁻¹) *
                Matrix.diagonal (fun e ↦ Real.sqrt (w e))) * G.edgeLaplacian ℝ *
              (Matrix.diagonal (fun e ↦ Real.sqrt (w e)) *
                Matrix.diagonal (fun e ↦ (Real.sqrt (w e))⁻¹)) := by
            simp only [Matrix.mul_assoc]
        _ = G.edgeLaplacian ℝ := by rw [hinv_l, hinv_r, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at hconj
  · intro hPD
    have hD : (Matrix.diagonal (fun e ↦ Real.sqrt (w e)))ᴴ =
        Matrix.diagonal (fun e ↦ Real.sqrt (w e)) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
    have hPD' := hPD.conjTranspose_mul_mul_same hD_inj
    rwa [hD] at hPD'

end WeightedEdgeLaplacian

/-! ### Non-Degenerate Witnesses -/

section Witnesses

/-- The directed 3-vertex path `P₃` with vertices `Fin 3` and two directed edges `0 → 1` and
`1 → 2`. -/
@[expose] def path3 : DirectedMultigraph (Fin 3) (Fin 2) where
  src e := ⟨e.1, by omega⟩
  tgt e := ⟨e.1 + 1, by omega⟩

/-- The directed 3-vertex cycle `C₃` with vertices `Fin 3` and three directed edges `0 → 1`,
`1 → 2`, and `2 → 0`. -/
@[expose] def cycle3 : DirectedMultigraph (Fin 3) (Fin 3) where
  src e := e
  tgt e := e + 1

/-- The edge Laplacian of the directed 3-vertex path `P₃` is positive definite, witnessing
acyclic directed multigraphs with trivial cycle space. -/
theorem posDef_edgeLaplacian_path3 : (path3.edgeLaplacian ℝ).PosDef := by
  rw [posDef_edgeLaplacian_iff]
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  have hy' : (path3.orientedIncidenceMatrix ℝ)ᵀ *ᵥ y = 0 := hy
  have h0 : y 0 = 0 := by
    have h : ((path3.orientedIncidenceMatrix ℝ)ᵀ *ᵥ y) 0 = 0 := congr_fun hy' 0
    have hval : ((path3.orientedIncidenceMatrix ℝ)ᵀ *ᵥ y) 0 = -y 0 := by
      simp [Matrix.mulVec, dotProduct, path3]
    linarith
  have h1 : y 1 = 0 := by
    have h : ((path3.orientedIncidenceMatrix ℝ)ᵀ *ᵥ y) 2 = 0 := congr_fun hy' 2
    have hval : ((path3.orientedIncidenceMatrix ℝ)ᵀ *ᵥ y) 2 = y 1 := by
      simp [Matrix.mulVec, dotProduct, path3]
    linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The all-ones circulation lies in the kernel of the edge Laplacian of the directed 3-cycle
`C₃`. -/
theorem edgeLaplacian_cycle3_mulVec_one :
    cycle3.edgeLaplacian ℝ *ᵥ (fun _ ↦ 1) = 0 := by
  rw [edgeLaplacian_mulVec_eq_zero_iff]
  ext v
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases v <;>
    simp [Matrix.transpose_apply, orientedIncidenceMatrix_apply, cycle3]

/-- The edge Laplacian of the directed 3-cycle `C₃` is not positive definite, witnessing the
sharpness of the trivial-cycle-space condition in `posDef_edgeLaplacian_iff`. -/
theorem not_posDef_edgeLaplacian_cycle3 : ¬ (cycle3.edgeLaplacian ℝ).PosDef := by
  intro hPD
  have hne : (fun _ : Fin 3 ↦ (1 : ℝ)) ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    norm_num at this
  have hpos := hPD.dotProduct_mulVec_pos hne
  simp [edgeLaplacian_cycle3_mulVec_one] at hpos

end Witnesses

end DirectedMultigraph
