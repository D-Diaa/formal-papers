/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.CellularSheaf
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Coordinate Coboundary Matrices and Sheaf Laplacians on Simple Graphs

This module develops coordinate coboundary matrices and Hodge `0`-Laplacians for cellular sheaves
over finite simple graphs `G : SimpleGraph V`, proved under standard Lean axioms:

1. **Basis-represented coboundary and sheaf Laplacian matrices (`CellularSheaf.coboundaryMatrix`,
   `CellularSheaf.sheafLaplacianMatrix`, `CellularSheaf.canonicalSheafLaplacianMatrix`)**: given
   stalk bases `bV v : Module.Basis (κV v) R (F.vertexStalk v)` and
   `bE e : Module.Basis (κE e) R (F.edgeStalk e)`, represents the oriented coboundary operator as a
   block matrix `D ∈ Matrix (Σ e, κE e) (Σ v, κV v) R` and defines `L_F = Dᵀ * D`.
2. **Orientation invariance and spectral properties**: proves that `L_F = Dᵀ * D` is invariant
   under arbitrary changes of edge orientation (`sheafLaplacianMatrix_congr_orient`), symmetric
   over any commutative ring, and Hermitian and positive semidefinite over `ℝ` with nonnegative
   real eigenvalues and harmonic kernel `ker(L_F) = ker(D)`.
3. **Induced subsheaf quadratic-trace monotonicity (`trace_sheafLaplacianMatrix_induce_sq_le`)**:
   restricting a real cellular sheaf to any induced subgraph `G.induce S` does not increase the
   Frobenius trace `(L_F ^ 2).trace`.
4. **Scalar cellular sheaves and constant-sheaf graph Laplacian recovery
   (`scalarCoboundaryMatrix`, `scalarSheafLaplacian`, `canonicalScalarSheafLaplacian`)**: gives
   direct `Matrix V V R` formulas for one-dimensional cellular sheaves, reindexing equivalence
   with `sheafLaplacianMatrix`, and exact recovery of `G.lapMatrix R` for unit restriction weights.

## Main declarations

* `SimpleGraph.CellularSheaf.coboundaryMatrix`, `SimpleGraph.CellularSheaf.sheafLaplacianMatrix`,
  `SimpleGraph.CellularSheaf.canonicalSheafLaplacianMatrix`: coordinate coboundary and
  orientation-invariant sheaf Laplacian matrices.
* `SimpleGraph.CellularSheaf.sheafLaplacianMatrix_congr_orient`,
  `SimpleGraph.CellularSheaf.isSymm_sheafLaplacianMatrix`,
  `SimpleGraph.CellularSheaf.isHermitian_sheafLaplacianMatrix`,
  `SimpleGraph.CellularSheaf.posSemidef_sheafLaplacianMatrix`,
  `SimpleGraph.CellularSheaf.eigenvalues_sheafLaplacianMatrix_nonneg`,
  `SimpleGraph.CellularSheaf.sheafLaplacianMatrix_mulVec_eq_zero_iff`: orientation invariance,
  symmetry, positive semidefiniteness, nonnegative eigenvalues, and harmonic kernel identity.
* `SimpleGraph.CellularSheaf.trace_sheafLaplacianMatrix_induce_sq_le`: monotonicity of
  `(L_F ^ 2).trace` under restriction to induced subgraphs.
* `SimpleGraph.scalarCoboundaryMatrix`, `SimpleGraph.scalarSheafLaplacian`,
  `SimpleGraph.canonicalScalarSheafLaplacian`,
  `SimpleGraph.scalarSheafLaplacian_eq_reindex_sheafLaplacianMatrix`,
  `SimpleGraph.scalarSheafLaplacian_one_eq_lapMatrix`: scalar cellular sheaf matrices and recovery
  of `G.lapMatrix R`.
-/

public section

open scoped Matrix

namespace SimpleGraph

universe u v w

namespace CellularSheaf

/-! ### 1. Coordinate Coboundary and Sheaf Laplacian Matrices -/

section GeneralRing

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {R : Type v} [CommRing R]

/-- The block coboundary matrix of `F` with respect to vertex stalk bases `bV` and edge stalk
bases `bE` under orientation `orient`, indexed by `(Σ e : G.edgeSet, κE e) × (Σ v : V, κV v)`. -/
noncomputable def coboundaryMatrix (F : G.CellularSheaf R) (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*}
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e)) :
    Matrix (Σ e : G.edgeSet, κE e) (Σ v : V, κV v) R :=
  Matrix.of fun p q ↦
    (bE p.1).repr (F.coboundary orient (Pi.single q.1 (bV q.1 q.2)) p.1) p.2

/-- Definitional entry formula for `CellularSheaf.coboundaryMatrix`. -/
theorem coboundaryMatrix_def (F : G.CellularSheaf R) (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*}
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e)) :
    F.coboundaryMatrix orient bV bE = Matrix.of fun p q ↦
      (bE p.1).repr (F.coboundary orient (Pi.single q.1 (bV q.1 q.2)) p.1) p.2 := by
  rfl

@[simp, grind =]
theorem coboundaryMatrix_apply (F : G.CellularSheaf R) (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*}
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e))
    (p : Σ e : G.edgeSet, κE e) (q : Σ v : V, κV v) :
    F.coboundaryMatrix orient bV bE p q =
      (bE p.1).repr (F.coboundary orient (Pi.single q.1 (bV q.1 q.2)) p.1) p.2 := by
  rfl

/-- At a vertex `q.1 ∉ p.1.1` non-incident to edge `p.1`, the coboundary matrix entry vanishes. -/
theorem coboundaryMatrix_apply_of_notMem (F : G.CellularSheaf R) (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*}
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e))
    {p : Σ e : G.edgeSet, κE e} {q : Σ v : V, κV v} (hq : q.1 ∉ p.1.1) :
    F.coboundaryMatrix orient bV bE p q = 0 := by
  have hdst : orient.dst p.1 ≠ q.1 := fun h ↦ hq (h ▸ orient.dst_mem p.1)
  have hsrc : orient.src p.1 ≠ q.1 := fun h ↦ hq (h ▸ orient.src_mem p.1)
  simp [coboundaryMatrix_apply, Pi.single_eq_of_ne hdst, Pi.single_eq_of_ne hsrc]

/-- Entries of `coboundaryMatrix` agree on edges where two orientations have the same source. -/
theorem coboundaryMatrix_apply_eq_of_src_eq (F : G.CellularSheaf R)
    {orient₁ orient₂ : G.EdgeOrientation}
    {κV : V → Type*} {κE : G.edgeSet → Type*}
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e))
    {p : Σ e : G.edgeSet, κE e} (hsrc : orient₁.src p.1 = orient₂.src p.1)
    (q : Σ v : V, κV v) :
    F.coboundaryMatrix orient₁ bV bE p q = F.coboundaryMatrix orient₂ bV bE p q := by
  simp only [coboundaryMatrix_apply]
  rw [F.coboundary_apply_eq_of_src_eq hsrc]

/-- Entries of `coboundaryMatrix` negate on edges where two orientations swap endpoints. -/
theorem coboundaryMatrix_apply_eq_neg_of_src_ne (F : G.CellularSheaf R)
    {orient₁ orient₂ : G.EdgeOrientation}
    {κV : V → Type*} {κE : G.edgeSet → Type*}
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e))
    {p : Σ e : G.edgeSet, κE e} (hsrc : orient₁.src p.1 ≠ orient₂.src p.1)
    (q : Σ v : V, κV v) :
    F.coboundaryMatrix orient₁ bV bE p q = - F.coboundaryMatrix orient₂ bV bE p q := by
  simp only [coboundaryMatrix_apply]
  rw [F.coboundary_apply_eq_neg_of_src_ne hsrc, map_neg, Finsupp.coe_neg, Pi.neg_apply]

/-- The coordinate sheaf `0`-Laplacian matrix `L_F = Dᵀ * D` of a cellular sheaf `F` with finite
edge-stalk index sets. -/
noncomputable def sheafLaplacianMatrix [Fintype G.edgeSet] (F : G.CellularSheaf R)
    (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*} [∀ e, Fintype (κE e)]
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e)) :
    Matrix (Σ v : V, κV v) (Σ v : V, κV v) R :=
  (F.coboundaryMatrix orient bV bE)ᵀ * F.coboundaryMatrix orient bV bE

/-- Definitional unfolding of `CellularSheaf.sheafLaplacianMatrix` as `Dᵀ * D`. -/
theorem sheafLaplacianMatrix_def [Fintype G.edgeSet] (F : G.CellularSheaf R)
    (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*} [∀ e, Fintype (κE e)]
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e)) :
    F.sheafLaplacianMatrix orient bV bE =
      (F.coboundaryMatrix orient bV bE)ᵀ * F.coboundaryMatrix orient bV bE := by
  rfl

/-- Entrywise expansion of `CellularSheaf.sheafLaplacianMatrix`. -/
theorem sheafLaplacianMatrix_apply [Fintype G.edgeSet] (F : G.CellularSheaf R)
    (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*} [∀ e, Fintype (κE e)]
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e))
    (q₁ q₂ : Σ v : V, κV v) :
    F.sheafLaplacianMatrix orient bV bE q₁ q₂ =
      ∑ p : Σ e : G.edgeSet, κE e,
        F.coboundaryMatrix orient bV bE p q₁ * F.coboundaryMatrix orient bV bE p q₂ := by
  simp [sheafLaplacianMatrix_def, Matrix.mul_apply]

/-- Orientation invariance of the sheaf Laplacian: `sheafLaplacianMatrix` is independent of the
choice of edge orientation `orient : G.EdgeOrientation`. -/
theorem sheafLaplacianMatrix_congr_orient [Fintype G.edgeSet] (F : G.CellularSheaf R)
    (orient₁ orient₂ : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*} [∀ e, Fintype (κE e)]
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e)) :
    F.sheafLaplacianMatrix orient₁ bV bE = F.sheafLaplacianMatrix orient₂ bV bE := by
  ext q₁ q₂
  rw [sheafLaplacianMatrix_apply, sheafLaplacianMatrix_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hsrc : orient₁.src p.1 = orient₂.src p.1
  · rw [F.coboundaryMatrix_apply_eq_of_src_eq bV bE hsrc q₁,
      F.coboundaryMatrix_apply_eq_of_src_eq bV bE hsrc q₂]
  · rw [F.coboundaryMatrix_apply_eq_neg_of_src_ne bV bE hsrc q₁,
      F.coboundaryMatrix_apply_eq_neg_of_src_ne bV bE hsrc q₂, neg_mul_neg]

/-- Orientation-free canonical coordinate sheaf Laplacian matrix evaluated via
`G.defaultOrientation`. -/
noncomputable def canonicalSheafLaplacianMatrix [Fintype G.edgeSet] (F : G.CellularSheaf R)
    {κV : V → Type*} {κE : G.edgeSet → Type*} [∀ e, Fintype (κE e)]
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e)) :
    Matrix (Σ v : V, κV v) (Σ v : V, κV v) R :=
  F.sheafLaplacianMatrix G.defaultOrientation bV bE

/-- Every oriented sheaf Laplacian matrix coincides with `canonicalSheafLaplacianMatrix`. -/
@[simp]
theorem sheafLaplacianMatrix_eq_canonical [Fintype G.edgeSet] (F : G.CellularSheaf R)
    (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*} [∀ e, Fintype (κE e)]
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e)) :
    F.sheafLaplacianMatrix orient bV bE = F.canonicalSheafLaplacianMatrix bV bE :=
  F.sheafLaplacianMatrix_congr_orient orient G.defaultOrientation bV bE

/-- The coordinate sheaf Laplacian matrix `L_F = Dᵀ * D` is symmetric over any commutative ring. -/
theorem isSymm_sheafLaplacianMatrix [Fintype G.edgeSet] (F : G.CellularSheaf R)
    (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*} [∀ e, Fintype (κE e)]
    (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e)) :
    (F.sheafLaplacianMatrix orient bV bE).IsSymm := by
  rw [Matrix.IsSymm, sheafLaplacianMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

end GeneralRing

/-! ### 2. Real Spectral Properties and Induced Subsheaf Trace Monotonicity -/

section RealSpectrum

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- Over `ℝ`, the coordinate sheaf Laplacian matrix is Hermitian. -/
theorem isHermitian_sheafLaplacianMatrix [Fintype G.edgeSet] (F : G.CellularSheaf ℝ)
    (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*} [∀ e, Fintype (κE e)]
    (bV : ∀ v : V, Module.Basis (κV v) ℝ (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) ℝ (F.edgeStalk e)) :
    (F.sheafLaplacianMatrix orient bV bE).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact F.isSymm_sheafLaplacianMatrix orient bV bE

/-- Over `ℝ`, the coordinate sheaf Laplacian matrix `L_F = Dᵀ * D` is positive semidefinite. -/
theorem posSemidef_sheafLaplacianMatrix [Finite V] [Fintype G.edgeSet] (F : G.CellularSheaf ℝ)
    (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*} [∀ v, Finite (κV v)] [∀ e, Fintype (κE e)]
    (bV : ∀ v : V, Module.Basis (κV v) ℝ (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) ℝ (F.edgeStalk e)) :
    (F.sheafLaplacianMatrix orient bV bE).PosSemidef := by
  rw [sheafLaplacianMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (F.coboundaryMatrix orient bV bE)

/-- Every real eigenvalue of `sheafLaplacianMatrix` is nonnegative. -/
theorem eigenvalues_sheafLaplacianMatrix_nonneg [Fintype V] [Fintype G.edgeSet]
    (F : G.CellularSheaf ℝ) (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*}
    [∀ v, Fintype (κV v)] [∀ v, DecidableEq (κV v)] [∀ e, Fintype (κE e)]
    (bV : ∀ v : V, Module.Basis (κV v) ℝ (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) ℝ (F.edgeStalk e))
    (i : Σ v : V, κV v) :
    0 ≤ (F.isHermitian_sheafLaplacianMatrix orient bV bE).eigenvalues i :=
  (F.posSemidef_sheafLaplacianMatrix orient bV bE).eigenvalues_nonneg i

/-- Harmonic kernel characterization: `L_F *ᵥ c = 0 ↔ D *ᵥ c = 0`. -/
theorem sheafLaplacianMatrix_mulVec_eq_zero_iff [Fintype V] [Fintype G.edgeSet]
    (F : G.CellularSheaf ℝ) (orient : G.EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*} [∀ v, Fintype (κV v)] [∀ e, Fintype (κE e)]
    (bV : ∀ v : V, Module.Basis (κV v) ℝ (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) ℝ (F.edgeStalk e))
    (c : (Σ v : V, κV v) → ℝ) :
    F.sheafLaplacianMatrix orient bV bE *ᵥ c = 0 ↔
      F.coboundaryMatrix orient bV bE *ᵥ c = 0 := by
  let D := F.coboundaryMatrix orient bV bE
  constructor
  · intro hzero
    have hquad : ∑ p : Σ e : G.edgeSet, κE e, (D *ᵥ c) p ^ 2 =
        c ⬝ᵥ ((Dᵀ * D) *ᵥ c) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    have hsum : ∑ p : Σ e : G.edgeSet, κE e, (D *ᵥ c) p ^ 2 = 0 := by
      rw [hquad]
      change c ⬝ᵥ (F.sheafLaplacianMatrix orient bV bE *ᵥ c) = 0
      rw [hzero, dotProduct_zero]
    ext p
    have hp : (D *ᵥ c) p ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum p (Finset.mem_univ p)
    exact sq_eq_zero_iff.mp hp
  · intro hD
    rw [sheafLaplacianMatrix_def, ← Matrix.mulVec_mulVec, hD, Matrix.mulVec_zero]

end RealSpectrum

section InducedTrace

variable {V : Type u} {G : SimpleGraph V}

/-- Vertex stalk basis on `F.induce S` induced by a vertex stalk basis `bV` on `F`. -/
def induceVertexBasis {R : Type v} [CommRing R] (F : G.CellularSheaf R) (S : Set V)
    {κV : V → Type*} (bV : ∀ v : V, Module.Basis (κV v) R (F.vertexStalk v)) (u : S) :
    Module.Basis (κV u.1) R ((F.induce S).vertexStalk u) :=
  bV u.1

/-- Edge stalk basis on `F.induce S` induced by an edge stalk basis `bE` on `F`. -/
def induceEdgeBasis {R : Type v} [CommRing R] (F : G.CellularSheaf R) (S : Set V)
    {κE : G.edgeSet → Type*} (bE : ∀ e : G.edgeSet, Module.Basis (κE e) R (F.edgeStalk e))
    (ed : (G.induce S).edgeSet) :
    Module.Basis (κE (induceEdgeLift S ed)) R ((F.induce S).edgeStalk ed) :=
  bE (induceEdgeLift S ed)

private lemma induceEdgeLift_injective (S : Set V) :
    Function.Injective (induceEdgeLift (G := G) S) := by
  rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ heq
  ext1
  have hmap : Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₂ := congr_arg Subtype.val heq
  exact (Sym2.map.injective Subtype.val_injective) hmap

private lemma trace_mul_self_symm_eq_sum_sq {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) :
    (M * M).trace = ∑ i : n, ∑ j : n, M i j ^ 2 := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hM.apply j i, sq]

private lemma trace_gram_mul_gram_nonneg {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (M₁ : Matrix m₁ n ℝ) (M₂ : Matrix m₂ n ℝ) :
    0 ≤ ((M₁ᵀ * M₁) * (M₂ᵀ * M₂)).trace := by
  have hcyc : ((M₁ᵀ * M₁) * (M₂ᵀ * M₂)).trace = ((M₁ * M₂ᵀ) * (M₁ * M₂ᵀ)ᵀ).trace := by
    calc
      ((M₁ᵀ * M₁) * (M₂ᵀ * M₂)).trace = (M₁ᵀ * (M₁ * (M₂ᵀ * M₂))).trace := by rw [Matrix.mul_assoc]
      _ = ((M₁ * (M₂ᵀ * M₂)) * M₁ᵀ).trace := Matrix.trace_mul_comm _ _
      _ = ((M₁ * M₂ᵀ) * (M₂ * M₁ᵀ)).trace := by
        rw [← Matrix.mul_assoc M₁ M₂ᵀ M₂, Matrix.mul_assoc (M₁ * M₂ᵀ) M₂ M₁ᵀ]
      _ = ((M₁ * M₂ᵀ) * (M₁ * M₂ᵀ)ᵀ).trace := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hcyc, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma induce_coboundaryMatrix_sq_eq [DecidableEq V] (F : G.CellularSheaf ℝ) (S : Set V)
    [DecidableEq S]
    (orient : G.EdgeOrientation) (orientS : (G.induce S).EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*}
    (bV : ∀ v : V, Module.Basis (κV v) ℝ (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) ℝ (F.edgeStalk e))
    (e : (G.induce S).edgeSet) (j : κE (induceEdgeLift S e))
    (u₁ u₂ : S) (i₁ : κV u₁.1) (i₂ : κV u₂.1) :
    (F.induce S).coboundaryMatrix orientS
        (F.induceVertexBasis S bV) (F.induceEdgeBasis S bE) ⟨e, j⟩ ⟨u₁, i₁⟩ *
      (F.induce S).coboundaryMatrix orientS
        (F.induceVertexBasis S bV) (F.induceEdgeBasis S bE) ⟨e, j⟩ ⟨u₂, i₂⟩ =
    F.coboundaryMatrix orient bV bE ⟨induceEdgeLift S e, j⟩ ⟨u₁.1, i₁⟩ *
      F.coboundaryMatrix orient bV bE ⟨induceEdgeLift S e, j⟩ ⟨u₂.1, i₂⟩ := by
  have hmkG : s((orientS.src e).1, (orientS.dst e).1) = (induceEdgeLift S e).1 := by
    change Sym2.map Subtype.val s(orientS.src e, orientS.dst e) = Sym2.map Subtype.val e.1
    rw [orientS.mk_eq e]
  have hmem_src : (orientS.src e).1 ∈ (induceEdgeLift S e).1 := by
    rw [← hmkG]; exact Sym2.mem_mk_left _ _
  have hmem_dst : (orientS.dst e).1 ∈ (induceEdgeLift S e).1 := by
    rw [← hmkG]; exact Sym2.mem_mk_right _ _
  let cochainSub (u : S) (i : κV u.1) : (F.induce S).Cochain0 :=
    Pi.single (M := (F.induce S).vertexStalk) u (F.induceVertexBasis S bV u i)
  let cochainFull (u : S) (i : κV u.1) : F.Cochain0 :=
    Pi.single (M := F.vertexStalk) u.1 (bV u.1 i)
  have hsingle_eval : ∀ (u : S) (i : κV u.1) (w : S),
      (cochainSub u i w : F.vertexStalk w.1) = cochainFull u i w.1 := by
    intro u i w
    by_cases hwu : w = u
    · subst hwu
      have hsub : cochainSub w i w = F.induceVertexBasis S bV w i :=
        Pi.single_eq_same (M := (F.induce S).vertexStalk) w (F.induceVertexBasis S bV w i)
      have hfull : cochainFull w i w.1 = bV w.1 i :=
        Pi.single_eq_same (M := F.vertexStalk) w.1 (bV w.1 i)
      exact hsub.trans hfull.symm
    · have hval : w.1 ≠ u.1 := fun hv ↦ hwu (Subtype.ext hv)
      have hsub : cochainSub u i w = 0 :=
        Pi.single_eq_of_ne (M := (F.induce S).vertexStalk) hwu (F.induceVertexBasis S bV u i)
      have hfull : cochainFull u i w.1 = 0 :=
        Pi.single_eq_of_ne (M := F.vertexStalk) hval (bV u.1 i)
      exact hsub.trans hfull.symm
  have hrest_congr : ∀ {a b : V} (hab : a = b) (ha : a ∈ (induceEdgeLift S e).1)
      (hb : b ∈ (induceEdgeLift S e).1) (z : F.Cochain0),
      F.restrictMap a (induceEdgeLift S e) ha (z a) =
        F.restrictMap b (induceEdgeLift S e) hb (z b) := by
    intro a b hab ha hb z
    subst hab
    rfl
  have hcob : ∀ (u : S) (i : κV u.1),
      @Eq (F.edgeStalk (induceEdgeLift S e))
        ((F.induce S).coboundary orientS (cochainSub u i) e)
        (if (orientS.src e).1 = orient.src (induceEdgeLift S e) then
          F.coboundary orient (cochainFull u i) (induceEdgeLift S e)
        else
          - F.coboundary orient (cochainFull u i) (induceEdgeLift S e)) := by
    intro u i
    have hsub_eq : @Eq (F.edgeStalk (induceEdgeLift S e))
        ((F.induce S).coboundary orientS (cochainSub u i) e)
        (F.restrictMap (orientS.dst e).1 (induceEdgeLift S e) hmem_dst
          (cochainFull u i (orientS.dst e).1) -
        F.restrictMap (orientS.src e).1 (induceEdgeLift S e) hmem_src
          (cochainFull u i (orientS.src e).1)) := by
      have hd := hsingle_eval u i (orientS.dst e)
      have hs := hsingle_eval u i (orientS.src e)
      rw [(F.induce S).coboundary_apply, induce_restrictMap, induce_restrictMap]
      exact congrArg₂ (· - ·)
        (hrest_congr rfl _ hmem_dst _ ▸ congrArg (F.restrictMap _ _ _) hd)
        (hrest_congr rfl _ hmem_src _ ▸ congrArg (F.restrictMap _ _ _) hs)
    rw [hsub_eq]
    rcases orient.mem_iff.mp hmem_src with hss | hsd
    · have hdd : (orientS.dst e).1 = orient.dst (induceEdgeLift S e) := by
        rcases orient.mem_iff.mp hmem_dst with hds | hdd
        · exact False.elim ((G.ne_of_adj (orientS.adj_src_dst e)) (hss.trans hds.symm))
        · exact hdd
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hss), CellularSheaf.coboundary_apply]
      exact congrArg₂ (· - ·)
        (hrest_congr hdd hmem_dst (orient.dst_mem _) (cochainFull u i))
        (hrest_congr hss hmem_src (orient.src_mem _) (cochainFull u i))
    · have hne : (orientS.src e).1 ≠ orient.src (induceEdgeLift S e) := by
        rw [hsd]
        exact (orient.src_ne_dst (induceEdgeLift S e)).symm
      have hds : (orientS.dst e).1 = orient.src (induceEdgeLift S e) := by
        rcases orient.mem_iff.mp hmem_dst with hds | hdd
        · exact hds
        · exact False.elim ((G.ne_of_adj (orientS.adj_src_dst e)) (hsd.trans hdd.symm))
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), CellularSheaf.coboundary_apply, neg_sub]
      exact congrArg₂ (· - ·)
        (hrest_congr hds hmem_dst (orient.src_mem _) (cochainFull u i))
        (hrest_congr hsd hmem_src (orient.dst_mem _) (cochainFull u i))
  rw [coboundaryMatrix_apply, coboundaryMatrix_apply, coboundaryMatrix_apply,
    coboundaryMatrix_apply]
  change (bE (induceEdgeLift S e)).repr ((F.induce S).coboundary orientS (cochainSub u₁ i₁) e) j *
      (bE (induceEdgeLift S e)).repr ((F.induce S).coboundary orientS (cochainSub u₂ i₂) e) j =
    (bE (induceEdgeLift S e)).repr
        (F.coboundary orient (cochainFull u₁ i₁) (induceEdgeLift S e)) j *
      (bE (induceEdgeLift S e)).repr
        (F.coboundary orient (cochainFull u₂ i₂) (induceEdgeLift S e)) j
  rw [hcob u₁ i₁, hcob u₂ i₂]
  split_ifs
  · rfl
  · simp only [map_neg, Finsupp.coe_neg, Pi.neg_apply, neg_mul_neg]

/-- Restricting a real cellular sheaf `F` to any induced subgraph `G.induce S` satisfies
`0 ≤ ((L_{F|_S}) ^ 2).trace ≤ ((L_F) ^ 2).trace`. In particular, deleting a vertex and its
incident edges never increases the squared-eigenvalue (Frobenius) energy of the sheaf Laplacian. -/
theorem trace_sheafLaplacianMatrix_induce_sq_le [DecidableEq V] [Fintype V] [Fintype G.edgeSet]
    (F : G.CellularSheaf ℝ) (S : Set V) [DecidableEq S] [Fintype S] [Fintype (G.induce S).edgeSet]
    (orient : G.EdgeOrientation) (orientS : (G.induce S).EdgeOrientation)
    {κV : V → Type*} {κE : G.edgeSet → Type*}
    [∀ v, Fintype (κV v)] [∀ v, DecidableEq (κV v)] [∀ e, Fintype (κE e)]
    (bV : ∀ v : V, Module.Basis (κV v) ℝ (F.vertexStalk v))
    (bE : ∀ e : G.edgeSet, Module.Basis (κE e) ℝ (F.edgeStalk e)) :
    0 ≤ (((F.induce S).sheafLaplacianMatrix orientS
          (F.induceVertexBasis S bV) (F.induceEdgeBasis S bE)) ^ 2).trace ∧
      (((F.induce S).sheafLaplacianMatrix orientS
          (F.induceVertexBasis S bV) (F.induceEdgeBasis S bE)) ^ 2).trace ≤
        ((F.sheafLaplacianMatrix orient bV bE) ^ 2).trace := by
  classical
  let bVS := F.induceVertexBasis S bV
  let bES := F.induceEdgeBasis S bE
  let L := F.sheafLaplacianMatrix orient bV bE
  let LS := (F.induce S).sheafLaplacianMatrix orientS bVS bES
  change 0 ≤ (LS ^ 2).trace ∧ (LS ^ 2).trace ≤ (L ^ 2).trace
  rw [sq LS, sq L]
  have hLS_nonneg : 0 ≤ (LS * LS).trace := by
    rw [trace_mul_self_symm_eq_sum_sq ((F.induce S).isSymm_sheafLaplacianMatrix orientS bVS bES)]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨hLS_nonneg, ?_⟩
  let embE : (Σ ed : (G.induce S).edgeSet, κE (induceEdgeLift S ed)) ↪
      (Σ e : G.edgeSet, κE e) :=
    ⟨fun p ↦ ⟨induceEdgeLift S p.1, p.2⟩, by
      rintro ⟨e₁, j₁⟩ ⟨e₂, j₂⟩ h
      have he : induceEdgeLift S e₁ = induceEdgeLift S e₂ := congr_arg Sigma.fst h
      have he' : e₁ = e₂ := induceEdgeLift_injective S he
      subst he'
      have hj : j₁ = j₂ := eq_of_heq (Sigma.mk.inj h).2
      subst hj
      rfl⟩
  let embV : (Σ u : S, κV u.1) ↪ (Σ v : V, κV v) :=
    ⟨fun q ↦ ⟨q.1.1, q.2⟩, by
      rintro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ h
      have hu : u₁.1 = u₂.1 := congr_arg Sigma.fst h
      have hu' : u₁ = u₂ := Subtype.ext hu
      subst hu'
      have hi : i₁ = i₂ := eq_of_heq (Sigma.mk.inj h).2
      subst hi
      rfl⟩
  let D := F.coboundaryMatrix orient bV bE
  let P : Set (Σ e : G.edgeSet, κE e) := Set.range embE
  let D₁ : Matrix (Σ e : G.edgeSet, κE e) (Σ v : V, κV v) ℝ :=
    Matrix.of fun p q ↦ if p ∈ P then D p q else 0
  let D₂ : Matrix (Σ e : G.edgeSet, κE e) (Σ v : V, κV v) ℝ :=
    Matrix.of fun p q ↦ if p ∈ P then 0 else D p q
  let B := D₁ᵀ * D₁
  let A := D₂ᵀ * D₂
  have hL_decomp : L = B + A := by
    ext q₁ q₂
    simp only [L, B, A, D₁, D₂, sheafLaplacianMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp [D]
  have hB_symm : B.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hA_symm : A.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hBA_trace : (B * A).trace = (A * B).trace := Matrix.trace_mul_comm B A
  have hL_sq_trace : (L * L).trace = (B * B).trace + 2 * (B * A).trace + (A * A).trace := by
    have hexp : L * L = B * B + B * A + A * B + A * A := by
      rw [hL_decomp, add_mul, mul_add, mul_add]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hBA_trace]
    ring
  have hA_sq_nonneg : 0 ≤ (A * A).trace := by
    rw [trace_mul_self_symm_eq_sum_sq hA_symm]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBA_nonneg : 0 ≤ (B * A).trace := trace_gram_mul_gram_nonneg D₁ D₂
  have hB_eq_LS : (B * B).trace = (LS * LS).trace := by
    rw [trace_mul_self_symm_eq_sum_sq hB_symm,
      trace_mul_self_symm_eq_sum_sq ((F.induce S).isSymm_sheafLaplacianMatrix orientS bVS bES)]
    have hB_outside : ∀ q₁ q₂ : Σ v : V, κV v,
        (q₁ ∉ Set.range embV ∨ q₂ ∉ Set.range embV) → B q₁ q₂ = 0 := by
      intro q₁ q₂ hq
      simp only [B, D₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs with hp
      · rcases hp with ⟨⟨ed, j⟩, rfl⟩
        have hmemS : ∀ v : V, v ∈ (induceEdgeLift S ed).1 → v ∈ S := by
          intro v hv
          rcases Sym2.mem_map.mp hv with ⟨u, _, rfl⟩
          exact u.2
        rcases hq with hq₁ | hq₂
        · have hnot : q₁.1 ∉ (induceEdgeLift S ed).1 := fun hm ↦
            hq₁ ⟨⟨⟨q₁.1, hmemS q₁.1 hm⟩, q₁.2⟩, rfl⟩
          rw [show D (embE ⟨ed, j⟩) q₁ = 0 from
            F.coboundaryMatrix_apply_of_notMem orient bV bE hnot, zero_mul]
        · have hnot : q₂.1 ∉ (induceEdgeLift S ed).1 := fun hm ↦
            hq₂ ⟨⟨⟨q₂.1, hmemS q₂.1 hm⟩, q₂.2⟩, rfl⟩
          rw [show D (embE ⟨ed, j⟩) q₂ = 0 from
            F.coboundaryMatrix_apply_of_notMem orient bV bE hnot, mul_zero]
      · simp
    have hB_inside : ∀ a₁ a₂ : Σ u : S, κV u.1, B (embV a₁) (embV a₂) = LS a₁ a₂ := by
      rintro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩
      simp only [B, LS, D₁, sheafLaplacianMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply]
      have hmap : ∑ p : Σ e : G.edgeSet, κE e,
          (if p ∈ P then D p (embV ⟨u₁, i₁⟩) else 0) *
            (if p ∈ P then D p (embV ⟨u₂, i₂⟩) else 0) =
          ∑ r ∈ Finset.univ.map embE, D r (embV ⟨u₁, i₁⟩) * D r (embV ⟨u₂, i₂⟩) := by
        calc
          ∑ p : Σ e : G.edgeSet, κE e,
              (if p ∈ P then D p (embV ⟨u₁, i₁⟩) else 0) *
                (if p ∈ P then D p (embV ⟨u₂, i₂⟩) else 0)
              = ∑ r ∈ Finset.univ.map embE,
                  (if r ∈ P then D r (embV ⟨u₁, i₁⟩) else 0) *
                    (if r ∈ P then D r (embV ⟨u₂, i₂⟩) else 0) := by
                refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.map embE))
                  fun p _ hp ↦ ?_).symm
                have hpP : p ∉ P := by simpa [P, Finset.mem_map] using hp
                split_ifs
                exact zero_mul 0
          _ = ∑ r ∈ Finset.univ.map embE, D r (embV ⟨u₁, i₁⟩) * D r (embV ⟨u₂, i₂⟩) := by
                refine Finset.sum_congr rfl fun p hp ↦ ?_
                have hpP : p ∈ P := by simpa [P, Finset.mem_map] using hp
                split_ifs
                rfl
      rw [hmap, Finset.sum_map]
      refine Finset.sum_congr rfl fun ⟨ed, j⟩ _ ↦ ?_
      exact (induce_coboundaryMatrix_sq_eq F S orient orientS bV bE ed j u₁ u₂ i₁ i₂).symm
    have hsum1 : ∑ q₁ : Σ v : V, κV v, ∑ q₂ : Σ v : V, κV v, B q₁ q₂ ^ 2 =
        ∑ a₁ : Σ u : S, κV u.1, ∑ q₂ : Σ v : V, κV v, B (embV a₁) q₂ ^ 2 := by
      calc
        ∑ q₁ : Σ v : V, κV v, ∑ q₂ : Σ v : V, κV v, B q₁ q₂ ^ 2
            = ∑ q₁ ∈ Finset.univ.map embV, ∑ q₂ : Σ v : V, κV v, B q₁ q₂ ^ 2 := by
              refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.map embV))
                fun q₁ _ hq₁ ↦ ?_).symm
              have hq₁' : q₁ ∉ Set.range embV := by simpa [Finset.mem_map] using hq₁
              refine Finset.sum_eq_zero fun q₂ _ ↦ ?_
              rw [hB_outside q₁ q₂ (Or.inl hq₁'), sq, zero_mul]
        _ = ∑ a₁ : Σ u : S, κV u.1, ∑ q₂ : Σ v : V, κV v, B (embV a₁) q₂ ^ 2 :=
              Finset.sum_map Finset.univ embV fun q₁ ↦ ∑ q₂ : Σ v : V, κV v, B q₁ q₂ ^ 2
    rw [hsum1]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    calc
      ∑ q₂ : Σ v : V, κV v, B (embV a₁) q₂ ^ 2
          = ∑ q₂ ∈ Finset.univ.map embV, B (embV a₁) q₂ ^ 2 := by
            refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.map embV))
              fun q₂ _ hq₂ ↦ ?_).symm
            have hq₂' : q₂ ∉ Set.range embV := by simpa [Finset.mem_map] using hq₂
            rw [hB_outside (embV a₁) q₂ (Or.inr hq₂'), sq, zero_mul]
      _ = ∑ a₂ : Σ u : S, κV u.1, B (embV a₁) (embV a₂) ^ 2 :=
            Finset.sum_map Finset.univ embV fun q₂ ↦ B (embV a₁) q₂ ^ 2
      _ = ∑ a₂ : Σ u : S, κV u.1, LS a₁ a₂ ^ 2 := by
            refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
            rw [hB_inside a₁ a₂]
  linarith

end InducedTrace

end CellularSheaf

/-! ### 3. Scalar Cellular Sheaves on `Matrix V V R` and Graph Laplacian Recovery -/

section ScalarSheaf

private lemma weight_congr_edge {V : Type u} {G : SimpleGraph V} {R : Type v}
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R)
    (v : V) {e₁ e₂ : G.edgeSet} (he : e₁ = e₂) (hv₁ : v ∈ e₁.1) (hv₂ : v ∈ e₂.1) :
    w v e₁ hv₁ = w v e₂ hv₂ := by
  subst he
  rfl

private lemma weight_congr_vert {V : Type u} {G : SimpleGraph V} {R : Type v}
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R)
    {v₁ v₂ : V} (hv : v₁ = v₂) (e : G.edgeSet) (hv₁ : v₁ ∈ e.1) (hv₂ : v₂ ∈ e.1) :
    w v₁ e hv₁ = w v₂ e hv₂ := by
  subst hv
  rfl

variable {V : Type u} [DecidableEq V] (G : SimpleGraph V) {R : Type v} [CommRing R]

/-- The `G.edgeSet × V` coboundary matrix of a scalar cellular sheaf with incidence weights `w`
under orientation `orient`. -/
def scalarCoboundaryMatrix (orient : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) :
    Matrix G.edgeSet V R :=
  Matrix.of fun e v ↦
    if hdst : v = orient.dst e then
      w v e (hdst ▸ orient.dst_mem e)
    else if hsrc : v = orient.src e then
      - w v e (hsrc ▸ orient.src_mem e)
    else
      0

/-- Entry formula for `SimpleGraph.scalarCoboundaryMatrix`. -/
theorem scalarCoboundaryMatrix_apply (orient : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) (e : G.edgeSet) (v : V) :
    scalarCoboundaryMatrix G orient w e v =
      if hdst : v = orient.dst e then
        w v e (hdst ▸ orient.dst_mem e)
      else if hsrc : v = orient.src e then
        - w v e (hsrc ▸ orient.src_mem e)
      else
        0 := by
  rfl

/-- At `orient.dst e`, `scalarCoboundaryMatrix` equals `+w(dst(e), e)`. -/
@[simp]
theorem scalarCoboundaryMatrix_dst (orient : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) (e : G.edgeSet) :
    scalarCoboundaryMatrix G orient w e (orient.dst e) =
      w (orient.dst e) e (orient.dst_mem e) := by
  simp [scalarCoboundaryMatrix_apply]

/-- At `orient.src e`, `scalarCoboundaryMatrix` equals `-w(src(e), e)`. -/
@[simp]
theorem scalarCoboundaryMatrix_src (orient : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) (e : G.edgeSet) :
    scalarCoboundaryMatrix G orient w e (orient.src e) =
      - w (orient.src e) e (orient.src_mem e) := by
  have hne : orient.src e ≠ orient.dst e := orient.src_ne_dst e
  simp [scalarCoboundaryMatrix_apply, hne]

/-- At `v ∉ e.1`, `scalarCoboundaryMatrix` vanishes. -/
theorem scalarCoboundaryMatrix_of_notMem (orient : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) {e : G.edgeSet} {v : V} (hv : v ∉ e.1) :
    scalarCoboundaryMatrix G orient w e v = 0 := by
  have hdst : v ≠ orient.dst e := fun h ↦ hv (h ▸ orient.dst_mem e)
  have hsrc : v ≠ orient.src e := fun h ↦ hv (h ▸ orient.src_mem e)
  simp [scalarCoboundaryMatrix_apply, hdst, hsrc]

private lemma scalarCoboundaryMatrix_of_eq_dst (orient : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) {e : G.edgeSet} {v : V}
    (hv : v = orient.dst e) (hmem : v ∈ e.1) :
    scalarCoboundaryMatrix G orient w e v = w v e hmem := by
  subst hv
  exact scalarCoboundaryMatrix_dst G orient w e

private lemma scalarCoboundaryMatrix_of_eq_src (orient : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) {e : G.edgeSet} {v : V}
    (hv : v = orient.src e) (hmem : v ∈ e.1) :
    scalarCoboundaryMatrix G orient w e v = - w v e hmem := by
  subst hv
  exact scalarCoboundaryMatrix_src G orient w e

private lemma scalarCoboundaryMatrix_eq_or_neg (orient₁ orient₂ : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) (e : G.edgeSet) :
    (∀ v : V, scalarCoboundaryMatrix G orient₁ w e v = scalarCoboundaryMatrix G orient₂ w e v) ∨
      (∀ v : V, scalarCoboundaryMatrix G orient₁ w e v =
        - scalarCoboundaryMatrix G orient₂ w e v) := by
  by_cases hsrc : orient₁.src e = orient₂.src e
  · left
    intro v
    have hdst : orient₁.dst e = orient₂.dst e := EdgeOrientation.dst_eq_of_src_eq hsrc
    by_cases hv1 : v = orient₁.dst e
    · have hm : v ∈ e.1 := hv1 ▸ orient₁.dst_mem e
      rw [scalarCoboundaryMatrix_of_eq_dst G orient₁ w hv1 hm,
        scalarCoboundaryMatrix_of_eq_dst G orient₂ w (hv1.trans hdst) hm]
    · by_cases hv2 : v = orient₁.src e
      · have hm : v ∈ e.1 := hv2 ▸ orient₁.src_mem e
        rw [scalarCoboundaryMatrix_of_eq_src G orient₁ w hv2 hm,
          scalarCoboundaryMatrix_of_eq_src G orient₂ w (hv2.trans hsrc) hm]
      · have hnot : v ∉ e.1 := by
          rw [orient₁.mem_iff]; push Not; exact ⟨hv2, hv1⟩
        rw [scalarCoboundaryMatrix_of_notMem G orient₁ w hnot,
          scalarCoboundaryMatrix_of_notMem G orient₂ w hnot]
  · right
    intro v
    have hsd : orient₁.src e = orient₂.dst e := EdgeOrientation.src_eq_dst_of_src_ne hsrc
    have hds : orient₁.dst e = orient₂.src e := EdgeOrientation.dst_eq_src_of_src_ne hsrc
    by_cases hv1 : v = orient₁.dst e
    · have hm : v ∈ e.1 := hv1 ▸ orient₁.dst_mem e
      rw [scalarCoboundaryMatrix_of_eq_dst G orient₁ w hv1 hm,
        scalarCoboundaryMatrix_of_eq_src G orient₂ w (hv1.trans hds) hm, neg_neg]
    · by_cases hv2 : v = orient₁.src e
      · have hm : v ∈ e.1 := hv2 ▸ orient₁.src_mem e
        rw [scalarCoboundaryMatrix_of_eq_src G orient₁ w hv2 hm,
          scalarCoboundaryMatrix_of_eq_dst G orient₂ w (hv2.trans hsd) hm]
      · have hnot : v ∉ e.1 := by
          rw [orient₁.mem_iff]; push Not; exact ⟨hv2, hv1⟩
        rw [scalarCoboundaryMatrix_of_notMem G orient₁ w hnot,
          scalarCoboundaryMatrix_of_notMem G orient₂ w hnot, neg_zero]

/-- Canonical `Unit`-indexed vertex stalk basis on `scalarCellularSheaf G R w`. -/
noncomputable def scalarVertexBasis (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) (v : V) :
    Module.Basis Unit R ((scalarCellularSheaf G R w).vertexStalk v) :=
  Module.Basis.singleton Unit R

/-- Canonical `Unit`-indexed edge stalk basis on `scalarCellularSheaf G R w`. -/
noncomputable def scalarEdgeBasis (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) (e : G.edgeSet) :
    Module.Basis Unit R ((scalarCellularSheaf G R w).edgeStalk e) :=
  Module.Basis.singleton Unit R

/-- Reindexing `(scalarCellularSheaf G R w).coboundaryMatrix` along `Unit` stalk bases yields
`scalarCoboundaryMatrix G orient w`. -/
theorem scalarCoboundaryMatrix_eq_reindex_coboundaryMatrix (orient : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) :
    scalarCoboundaryMatrix G orient w =
      Matrix.reindex (Equiv.sigmaUnique G.edgeSet fun _ ↦ Unit)
        (Equiv.sigmaUnique V fun _ ↦ Unit)
        ((scalarCellularSheaf G R w).coboundaryMatrix orient
          (G.scalarVertexBasis w) (G.scalarEdgeBasis w)) := by
  ext e v
  let c : (scalarCellularSheaf G R w).Cochain0 :=
    Pi.single (M := (scalarCellularSheaf G R w).vertexStalk) v (G.scalarVertexBasis w v ())
  let cR : V → R := fun u ↦ c u
  have hRHS : Matrix.reindex (Equiv.sigmaUnique G.edgeSet fun _ ↦ Unit)
      (Equiv.sigmaUnique V fun _ ↦ Unit)
      ((scalarCellularSheaf G R w).coboundaryMatrix orient
        (G.scalarVertexBasis w) (G.scalarEdgeBasis w)) e v =
      w (orient.dst e) e (orient.dst_mem e) * cR (orient.dst e) -
        w (orient.src e) e (orient.src_mem e) * cR (orient.src e) := by
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sigmaUnique_symm_apply,
      Equiv.sigmaUnique_symm_apply, CellularSheaf.coboundaryMatrix_apply,
      CellularSheaf.coboundary_apply]
    exact Module.Basis.singleton_repr Unit R
      (w (orient.dst e) e (orient.dst_mem e) * cR (orient.dst e) -
        w (orient.src e) e (orient.src_mem e) * cR (orient.src e)) ()
  rw [hRHS]
  have hc_same : cR v = (1 : R) := by
    change c v = (1 : R)
    have hs := Pi.single_eq_same (M := (scalarCellularSheaf G R w).vertexStalk) v
      (G.scalarVertexBasis w v ())
    exact hs.trans (Module.Basis.singleton_apply Unit R ())
  have hc_ne : ∀ {u : V}, u ≠ v → cR u = (0 : R) := fun {u} hne ↦
    Pi.single_eq_of_ne (M := (scalarCellularSheaf G R w).vertexStalk) hne
      (G.scalarVertexBasis w v ())
  by_cases hdst : v = orient.dst e
  · subst hdst
    rw [scalarCoboundaryMatrix_dst, hc_same, hc_ne (orient.src_ne_dst e), mul_one, mul_zero,
      sub_zero]
  · by_cases hsrc : v = orient.src e
    · subst hsrc
      rw [scalarCoboundaryMatrix_src, hc_ne (orient.src_ne_dst e).symm, hc_same, mul_zero,
        mul_one, zero_sub]
    · have hnot : v ∉ e.1 := by
        rw [orient.mem_iff]; push Not; exact ⟨hsrc, hdst⟩
      rw [scalarCoboundaryMatrix_of_notMem G orient w hnot,
        hc_ne (Ne.symm hdst), hc_ne (Ne.symm hsrc), mul_zero, mul_zero, sub_zero]

/-- The `V × V` sheaf Laplacian matrix `Bᵀ * B` of a scalar cellular sheaf on `G`. -/
def scalarSheafLaplacian [Fintype G.edgeSet] (orient : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) :
    Matrix V V R :=
  (scalarCoboundaryMatrix G orient w)ᵀ * scalarCoboundaryMatrix G orient w

/-- Definitional unfolding of `SimpleGraph.scalarSheafLaplacian`. -/
theorem scalarSheafLaplacian_def [Fintype G.edgeSet] (orient : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) :
    scalarSheafLaplacian G orient w =
      (scalarCoboundaryMatrix G orient w)ᵀ * scalarCoboundaryMatrix G orient w := by
  rfl

/-- Reindexing `(scalarCellularSheaf G R w).sheafLaplacianMatrix` along `Unit` stalk bases yields
`scalarSheafLaplacian G orient w`. -/
theorem scalarSheafLaplacian_eq_reindex_sheafLaplacianMatrix [Fintype G.edgeSet]
    (orient : G.EdgeOrientation) (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) :
    scalarSheafLaplacian G orient w =
      Matrix.reindex (Equiv.sigmaUnique V fun _ ↦ Unit)
        (Equiv.sigmaUnique V fun _ ↦ Unit)
        ((scalarCellularSheaf G R w).sheafLaplacianMatrix orient
          (G.scalarVertexBasis w) (G.scalarEdgeBasis w)) := by
  ext u v
  rw [scalarSheafLaplacian_def, scalarCoboundaryMatrix_eq_reindex_coboundaryMatrix,
    CellularSheaf.sheafLaplacianMatrix_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.sigmaUnique_symm_apply]
  exact ((Equiv.sigmaUnique G.edgeSet fun _ ↦ Unit).symm.sum_comp fun p ↦
    (scalarCellularSheaf G R w).coboundaryMatrix orient
      (G.scalarVertexBasis w) (G.scalarEdgeBasis w) p ⟨u, ()⟩ *
    (scalarCellularSheaf G R w).coboundaryMatrix orient
      (G.scalarVertexBasis w) (G.scalarEdgeBasis w) p ⟨v, ()⟩)

/-- Orientation invariance of `scalarSheafLaplacian`. -/
theorem scalarSheafLaplacian_congr_orient [Fintype G.edgeSet]
    (orient₁ orient₂ : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) :
    scalarSheafLaplacian G orient₁ w = scalarSheafLaplacian G orient₂ w := by
  ext u v
  simp only [scalarSheafLaplacian_def, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases scalarCoboundaryMatrix_eq_or_neg G orient₁ orient₂ w e with hpos | hneg
  · rw [hpos u, hpos v]
  · rw [hneg u, hneg v, neg_mul_neg]

/-- Orientation-free canonical `V × V` scalar sheaf Laplacian matrix. -/
noncomputable def canonicalScalarSheafLaplacian [Fintype G.edgeSet]
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) :
    Matrix V V R :=
  scalarSheafLaplacian G G.defaultOrientation w

/-- Every oriented `scalarSheafLaplacian` equals `canonicalScalarSheafLaplacian`. -/
@[simp]
theorem scalarSheafLaplacian_eq_canonical [Fintype G.edgeSet] (orient : G.EdgeOrientation)
    (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) :
    scalarSheafLaplacian G orient w = canonicalScalarSheafLaplacian G w :=
  scalarSheafLaplacian_congr_orient G orient G.defaultOrientation w

/-- Diagonal entry formula for `scalarSheafLaplacian`: the `(u, u)` entry sums the squared
restriction weights across all neighbors of `u`. -/
theorem scalarSheafLaplacian_diag [Fintype V] [DecidableRel G.Adj] [Fintype G.edgeSet]
    (orient : G.EdgeOrientation) (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) (u : V) :
    scalarSheafLaplacian G orient w u u =
      ∑ v ∈ (G.neighborFinset u).attach,
        (w u ⟨s(u, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset u v.1).mp v.2)⟩
          (Sym2.mem_mk_left u v.1)) ^ 2 := by
  rw [scalarSheafLaplacian_congr_orient G orient (G.orientAt u) w]
  simp only [scalarSheafLaplacian_def, Matrix.mul_apply, Matrix.transpose_apply]
  have hterm : ∀ e : G.edgeSet,
      scalarCoboundaryMatrix G (G.orientAt u) w e u *
        scalarCoboundaryMatrix G (G.orientAt u) w e u =
      if hu : u ∈ e.1 then (w u e hu) ^ 2 else 0 := by
    intro e
    by_cases hu : u ∈ e.1
    · have hsrc : u = (G.orientAt u).src e := (G.orientAt_src_of_mem hu).symm
      rw [scalarCoboundaryMatrix_of_eq_src G (G.orientAt u) w hsrc hu, neg_mul_neg, ← sq]
      split_ifs
      rfl
    · rw [scalarCoboundaryMatrix_of_notMem G (G.orientAt u) w hu, zero_mul]
      split_ifs
      rfl
  simp_rw [hterm]
  let incFinset : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ u ∈ e.1
  have hfilt : ∑ e : G.edgeSet, (if hu : u ∈ e.1 then (w u e hu) ^ 2 else 0) =
      ∑ e ∈ incFinset.attach, (w u e.1 (Finset.mem_filter.mp e.2).2) ^ 2 := by
    calc
      ∑ e : G.edgeSet, (if hu : u ∈ e.1 then (w u e hu) ^ 2 else 0)
          = ∑ e ∈ incFinset, (if hu : u ∈ e.1 then (w u e hu) ^ 2 else 0) := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
            have hnu : u ∉ e.1 := by simpa [incFinset] using he
            split_ifs
            rfl
      _ = ∑ e ∈ incFinset.attach, (w u e.1 (Finset.mem_filter.mp e.2).2) ^ 2 := by
            rw [← Finset.sum_attach]
            refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
            have hue : u ∈ e.1 := (Finset.mem_filter.mp he).2
            split_ifs with hmem
            · rfl
            · exact False.elim (hmem hue)
  rw [hfilt]
  let eqv : {e : G.edgeSet // e ∈ incFinset} ≃ {v : V // v ∈ G.neighborFinset u} :=
    { toFun := fun ⟨e, he⟩ ↦
        let hue : u ∈ e.1 := (Finset.mem_filter.mp he).2
        let v := Sym2.Mem.other hue
        ⟨v, (G.mem_neighborFinset u v).mpr (by
          have hmk : s(u, v) = e.1 := Sym2.other_spec hue
          exact G.mem_edgeSet.mp (hmk.symm ▸ e.2))⟩
      invFun := fun ⟨v, hv⟩ ↦
        let hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
        ⟨⟨s(u, v), G.mem_edgeSet.mpr hadj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left u v⟩⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        ext1
        exact Subtype.ext (Sym2.other_spec (Finset.mem_filter.mp he).2)
      right_inv := fun ⟨v, hv⟩ ↦ by
        ext1
        have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
        have hue : u ∈ (s(u, v) : Sym2 V) := Sym2.mem_mk_left u v
        have hspec : s(u, Sym2.Mem.other hue) = s(u, v) := Sym2.other_spec hue
        rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact False.elim ((G.ne_of_adj hadj) h1) }
  rw [Finset.attach_eq_univ, Finset.attach_eq_univ]
  refine Fintype.sum_equiv eqv _ _ fun ⟨e, he⟩ ↦ ?_
  let hue : u ∈ e.1 := (Finset.mem_filter.mp he).2
  let v := Sym2.Mem.other hue
  have hadj : G.Adj u v := by
    have hmk : s(u, v) = e.1 := Sym2.other_spec hue
    exact G.mem_edgeSet.mp (hmk.symm ▸ e.2)
  have hmk_sub : (⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) = e :=
    Subtype.ext (Sym2.other_spec hue)
  exact congrArg (· ^ 2) (weight_congr_edge w u hmk_sub.symm hue (Sym2.mem_mk_left u v))

/-- Off-diagonal entry formula for `scalarSheafLaplacian`: for `u ≠ v`, the `(u, v)` entry is
`- w(u, {u, v}) * w(v, {u, v})` when `G.Adj u v`, and `0` otherwise. -/
theorem scalarSheafLaplacian_offDiag [DecidableRel G.Adj] [Fintype G.edgeSet]
    (orient : G.EdgeOrientation) (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R)
    {u v : V} (hne : u ≠ v) :
    scalarSheafLaplacian G orient w u v =
      if hadj : G.Adj u v then
        - (w u ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ (Sym2.mem_mk_left u v) *
            w v ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ (Sym2.mem_mk_right u v))
      else
        0 := by
  rw [scalarSheafLaplacian_congr_orient G orient (G.orientAt u) w]
  simp only [scalarSheafLaplacian_def, Matrix.mul_apply, Matrix.transpose_apply]
  split_ifs with hadj
  · let e₀ : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
    rw [Finset.sum_eq_single e₀]
    · have hu : u ∈ e₀.1 := Sym2.mem_mk_left u v
      have hv : v ∈ e₀.1 := Sym2.mem_mk_right u v
      have hsrc : u = (G.orientAt u).src e₀ := (G.orientAt_src_of_mem hu).symm
      have hdst : v = (G.orientAt u).dst e₀ := by
        rcases ((G.orientAt u).mem_iff (e := e₀) (v := v)).mp hv with hvs | hvd
        · exact False.elim (hne (hsrc.trans hvs.symm))
        · exact hvd
      rw [scalarCoboundaryMatrix_of_eq_src G (G.orientAt u) w hsrc hu,
        scalarCoboundaryMatrix_of_eq_dst G (G.orientAt u) w hdst hv, neg_mul]
    · intro e _ he_ne
      by_cases hue : u ∈ e.1
      · by_cases hve : v ∈ e.1
        · exfalso
          apply he_ne
          rcases e with ⟨ed, hed⟩
          ext1
          induction ed using Sym2.ind with
          | _ a b =>
            rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact False.elim (hne rfl)
            · rfl
            · exact Sym2.eq_swap
            · exact False.elim (hne rfl)
        · rw [scalarCoboundaryMatrix_of_notMem G (G.orientAt u) w hve, mul_zero]
      · rw [scalarCoboundaryMatrix_of_notMem G (G.orientAt u) w hue, zero_mul]
    · intro habs
      exact False.elim (habs (Finset.mem_univ e₀))
  · refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hue : u ∈ e.1
    · have hve : v ∉ e.1 := by
        intro hve
        rcases e with ⟨ed, hed⟩
        induction ed using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := G.mem_edgeSet.mp hed
          rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact hne rfl
          · exact hadj hab
          · exact hadj hab.symm
          · exact hne rfl
      rw [scalarCoboundaryMatrix_of_notMem G (G.orientAt u) w hve, mul_zero]
    · rw [scalarCoboundaryMatrix_of_notMem G (G.orientAt u) w hue, zero_mul]

/-- For unit incidence weights `w ≡ 1` (the constant scalar sheaf), `scalarSheafLaplacian`
recovers the combinatorial graph Laplacian `G.lapMatrix R` identically. -/
theorem scalarSheafLaplacian_one_eq_lapMatrix [Fintype V] [DecidableRel G.Adj]
    [Fintype G.edgeSet] (orient : G.EdgeOrientation) :
    scalarSheafLaplacian G orient (fun _ _ _ ↦ (1 : R)) = G.lapMatrix R := by
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [scalarSheafLaplacian_diag]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  · rw [scalarSheafLaplacian_offDiag G orient _ huv]
    split_ifs with hadj <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, huv, hadj]

end ScalarSheaf

end SimpleGraph
