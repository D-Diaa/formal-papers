/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BlockIncidence
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Algebra.Order.Star.Real

/-!
# Oriented Incidence Matrices, Directed Multigraph Laplacians, and Spectral Norm Bounds

This module develops the matrix-analytic and combinatorial theory of finite directed multigraphs
`(src tgt : E → V)` (allowing parallel arcs, antiparallel arcs, and self-loops unless excluded):
1. **Oriented incidence & scatter–gather**: `DirectedGraph.directedIncMatrix`, column/flow
conservation,
   scatter–gather laws, and `SimpleGraph.blockIncidence` bridges.
2. **Degrees & Laplacians**: `DirectedGraph.directedInDegree`, `DirectedGraph.directedOutDegree`,
   `DirectedGraph.directedDegree`, `DirectedGraph.directedMaxDegree`,
   `DirectedGraph.directedPairEdgeCount`, and
   `DirectedGraph.directedLapMatrix` ($L = A A^\top$), with loopless entries and $2 d_{\max}$
   bounds.
3. **Spectral & $\ell_2$ operator norms**: `DirectedGraph.directedMaxLapEigenvalue`,
   $\|A\|^2 = \|A A^\top\| = \lambda_{\max}(A A^\top) \le 2 d_{\max}$,
   $\|A\| \le \sqrt{2 d_{\max}}$, and Frobenius contraction for $F A^\top$.
4. **Quiver paths & unit flows**: `DirectedGraph.DirectedEdgeQuiver`, `DirectedGraph.unitPathFlow`,
   nonnegativity, length mass bounds, and telescoping divergence.
5. **Nontrivial & sharpness witnesses**: bidirected $2$-node multigraph ($\lambda_{\max} = 4$,
   $\|A\| = 2$), self-loop diagonal witness, and strongly connected directed $3$-cycle.

## Main declarations

`DirectedGraph.directedIncMatrix`, `DirectedGraph.directedInDegree`,
`DirectedGraph.directedOutDegree`,
`DirectedGraph.directedDegree`, `DirectedGraph.directedMaxDegree`,
`DirectedGraph.directedPairEdgeCount`,
`DirectedGraph.directedLapMatrix`, `DirectedGraph.directedMaxLapEigenvalue`,
`DirectedGraph.l2_opNorm_directedIncMatrix_sq_eq_maxEigenvalue`,
`DirectedGraph.l2_opNorm_directedIncMatrix_le`,
`DirectedGraph.sum_sq_mul_directedIncMatrix_transpose_le_opNorm_sq`,
`DirectedGraph.DirectedEdgeQuiver`,
`DirectedGraph.unitPathFlow`, `DirectedGraph.directedIncMatrix_mulVec_unitPathFlow`,
`DirectedGraph.directedMaxLapEigenvalue_bidirectedTwo`,
`DirectedGraph.cycleThree_stronglyConnected`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace DirectedGraph

/-! ### 1. Oriented Incidence Matrix and Scatter–Gather Identities -/

section Incidence
variable {V E : Type*} [DecidableEq V]

/-- Oriented vertex–edge incidence matrix $A \in R^{V \times E}$ of a directed multigraph
`src tgt : E → V` with entries
$\mathbf{1}_{i = \mathrm{tgt}(e)} - \mathbf{1}_{i = \mathrm{src}(e)}$. -/
def directedIncMatrix (R : Type*) [Ring R] (src tgt : E → V) : Matrix V E R :=
  Matrix.of fun i e ↦ (if i = tgt e then (1 : R) else 0) - (if i = src e then 1 else 0)

theorem directedIncMatrix_def (R : Type*) [Ring R] (src tgt : E → V) :
    directedIncMatrix R src tgt =
      Matrix.of fun i e ↦ (if i = tgt e then (1 : R) else 0) - (if i = src e then 1 else 0) := rfl

@[simp, grind =] theorem directedIncMatrix_apply (R : Type*) [Ring R] (src tgt : E → V) (i : V)
    (e : E) : directedIncMatrix R src tgt i e =
      (if i = tgt e then (1 : R) else 0) - (if i = src e then 1 else 0) := rfl

/-- On a self-loop (`src e = tgt e`), the column of `directedIncMatrix` vanishes identically. -/
theorem directedIncMatrix_apply_of_loop (R : Type*) [Ring R] {src tgt : E → V} (i : V) {e : E}
    (hloop : src e = tgt e) : directedIncMatrix R src tgt i e = 0 := by simp [hloop]

/-- On a non-loop edge (`src e ≠ tgt e`), `directedIncMatrix` equals `1` at `tgt e`, `-1` at
`src e`, and `0` elsewhere. -/
theorem directedIncMatrix_apply_of_ne (R : Type*) [Ring R] {src tgt : E → V} (i : V) {e : E}
    (hne : src e ≠ tgt e) : directedIncMatrix R src tgt i e =
      if i = tgt e then 1 else if i = src e then -1 else 0 := by
  rw [directedIncMatrix_apply]; by_cases ht : i = tgt e
  · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_right (ht ▸ hne.symm), sub_zero]
  · by_cases hs : i = src e
    · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_left hs, ite_eq_left hs, zero_sub]
    · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right hs, ite_eq_right hs, sub_zero]

/-- Every column of `directedIncMatrix` over a finite vertex type sums to `0`. -/
theorem sum_directedIncMatrix_col (R : Type*) [Ring R] [Fintype V] (src tgt : E → V) (e : E) :
    ∑ i : V, directedIncMatrix R src tgt i e = 0 := by simp [Finset.sum_sub_distrib]

/-- Global flow conservation: the vertex sum of `directedIncMatrix R src tgt *ᵥ y` vanishes. -/
theorem sum_directedIncMatrix_mulVec {R : Type*} [Ring R] [Fintype V] [Fintype E]
    (src tgt : E → V) (y : E → R) : ∑ i : V, (directedIncMatrix R src tgt *ᵥ y) i = 0 := by
  simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun e _ ↦ by rw [← Finset.sum_mul, sum_directedIncMatrix_col, zero_mul]

/-- The all-ones vector lies in the kernel of `(directedIncMatrix R src tgt)ᵀ`. -/
@[simp] theorem directedIncMatrix_transpose_mulVec_one (R : Type*) [Ring R] [Fintype V]
    (src tgt : E → V) : (directedIncMatrix R src tgt)ᵀ *ᵥ (1 : V → R) = 0 := by
  ext e; simp [Matrix.mulVec, dotProduct]

/-- Left multiplication by `Matrix.centeringProj V` leaves `directedIncMatrix ℝ src tgt`
invariant. -/
theorem centeringProj_mul_directedIncMatrix [Fintype V] (src tgt : E → V) :
    Matrix.centeringProj V * directedIncMatrix ℝ src tgt = directedIncMatrix ℝ src tgt := by
  ext i e; change (Matrix.centeringProj V *ᵥ fun w ↦ directedIncMatrix ℝ src tgt w e) i = _
  rw [Matrix.centeringProj_mulVec_apply, sum_directedIncMatrix_col, mul_zero, sub_zero]

/-- Vector gather (divergence) identity: `(A *ᵥ y) i` subtracts outgoing from incoming edge sums. -/
theorem directedIncMatrix_mulVec_apply {R : Type*} [Ring R] [Fintype E] (src tgt : E → V)
    (y : E → R) (i : V) : (directedIncMatrix R src tgt *ᵥ y) i =
      (∑ e : E with tgt e = i, y e) - (∑ e : E with src e = i, y e) := by
  simp only [Matrix.mulVec, dotProduct, directedIncMatrix_apply, sub_mul, one_mul, zero_mul,
    ite_mul, Finset.sum_sub_distrib, Finset.sum_filter]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_ <;> simp [eq_comm]

/-- Vector scatter (coboundary) identity: `(Aᵀ *ᵥ x) e = x (tgt e) - x (src e)`. -/
theorem directedIncMatrix_transpose_mulVec_apply {R : Type*} [Ring R] [Fintype V]
    (src tgt : E → V) (x : V → R) (e : E) :
    ((directedIncMatrix R src tgt)ᵀ *ᵥ x) e = x (tgt e) - x (src e) := by
  simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- Matrix right-multiplication scatter identity: `(Y * A) i e = Y i (tgt e) - Y i (src e)`. -/
theorem mul_directedIncMatrix_apply {R W : Type*} [Ring R] [Fintype V] (Y : Matrix W V R)
    (src tgt : E → V) (i : W) (e : E) :
    (Y * directedIncMatrix R src tgt) i e = Y i (tgt e) - Y i (src e) := by
  simp [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]

/-- Matrix right-multiplication gather identity: `(F * Aᵀ) i j` subtracts row `i`'s outgoing edge
sum at `j` from its incoming edge sum at `j`. -/
theorem mul_directedIncMatrix_transpose_apply {R W : Type*} [Ring R] [Fintype E]
    (F : Matrix W E R) (src tgt : E → V) (i : W) (j : V) :
    (F * (directedIncMatrix R src tgt)ᵀ) i j =
      (∑ e : E with tgt e = j, F i e) - (∑ e : E with src e = j, F i e) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, directedIncMatrix_apply, mul_sub, mul_ite,
    mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_filter]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_ <;> simp [eq_comm]

/-- Discrete divergence–coboundary duality: `x ⬝ᵥ (A *ᵥ y) = ∑ e, (x (tgt e) - x (src e)) * y e`.
-/
theorem dotProduct_directedIncMatrix_mulVec {R : Type*} [CommRing R] [Fintype V] [Fintype E]
    (src tgt : E → V) (x : V → R) (y : E → R) :
    x ⬝ᵥ (directedIncMatrix R src tgt *ᵥ y) = ∑ e : E, (x (tgt e) - x (src e)) * y e := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, directedIncMatrix_transpose_mulVec_apply]

/-- Bridge to `SimpleGraph.blockIncidence`: `A *ᵥ y = -SimpleGraph.blockIncidence src tgt y`. -/
theorem directedIncMatrix_mulVec_eq_neg_blockIncidence {R : Type*} [Ring R] [Fintype E]
    (src tgt : E → V) (y : E → R) :
    directedIncMatrix R src tgt *ᵥ y = -SimpleGraph.blockIncidence src tgt y := by
  ext i; simp only [Matrix.mulVec, dotProduct, directedIncMatrix_apply, Pi.neg_apply,
    SimpleGraph.blockIncidence_apply, sub_mul, ite_mul, one_mul, zero_mul,
    ← Finset.sum_neg_distrib, neg_sub]

/-- Bridge to `SimpleGraph.blockIncidenceTranspose`:
`Aᵀ *ᵥ x = -SimpleGraph.blockIncidenceTranspose src tgt x`. -/
theorem directedIncMatrix_transpose_mulVec_eq_neg_blockIncidenceTranspose {R : Type*} [Ring R]
    [Fintype V] (src tgt : E → V) (x : V → R) :
    (directedIncMatrix R src tgt)ᵀ *ᵥ x = -SimpleGraph.blockIncidenceTranspose src tgt x := by
  ext e; rw [directedIncMatrix_transpose_mulVec_apply, Pi.neg_apply,
    SimpleGraph.blockIncidenceTranspose_apply, neg_sub]

end Incidence

/-! ### 2. Degrees and Directed Multigraph Laplacian $L = A A^\top$ -/

section Degrees
variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- In-degree $d^-(i) = |\{e \in E : \mathrm{tgt}(e) = i\}|$ of vertex `i` in `(src, tgt)`. -/
@[nolint unusedArguments]
def directedInDegree (_src tgt : E → V) (i : V) : ℕ := (Finset.univ.filter fun e ↦ tgt e = i).card

@[nolint unusedArguments] theorem directedInDegree_def (src tgt : E → V) :
    directedInDegree src tgt = fun i ↦ (Finset.univ.filter fun e ↦ tgt e = i).card := rfl

@[simp, grind =, nolint unusedArguments] theorem directedInDegree_apply (src tgt : E → V) (i : V) :
    directedInDegree src tgt i = (Finset.univ.filter fun e ↦ tgt e = i).card := rfl

/-- Out-degree $d^+(i) = |\{e \in E : \mathrm{src}(e) = i\}|$ of vertex `i` in `(src, tgt)`. -/
@[nolint unusedArguments]
def directedOutDegree (src _tgt : E → V) (i : V) : ℕ := (Finset.univ.filter fun e ↦ src e = i).card

@[nolint unusedArguments] theorem directedOutDegree_def (src tgt : E → V) :
    directedOutDegree src tgt = fun i ↦ (Finset.univ.filter fun e ↦ src e = i).card := rfl

@[simp, grind =, nolint unusedArguments] theorem directedOutDegree_apply (src tgt : E → V)
    (i : V) : directedOutDegree src tgt i = (Finset.univ.filter fun e ↦ src e = i).card := rfl

/-- Total directed degree $d(i) = d^-(i) + d^+(i)$ of vertex `i` in `(src, tgt)`. -/
def directedDegree (src tgt : E → V) (i : V) : ℕ :=
  directedInDegree src tgt i + directedOutDegree src tgt i

theorem directedDegree_def (src tgt : E → V) :
    directedDegree src tgt = fun i ↦ directedInDegree src tgt i + directedOutDegree src tgt i := rfl

theorem directedDegree_eq_add (src tgt : E → V) (i : V) :
    directedDegree src tgt i = directedInDegree src tgt i + directedOutDegree src tgt i := rfl

@[simp, grind =] theorem directedDegree_apply (src tgt : E → V) (i : V) :
    directedDegree src tgt i =
      (Finset.univ.filter fun e ↦ tgt e = i).card +
        (Finset.univ.filter fun e ↦ src e = i).card := rfl

/-- Undirected pair edge multiplicity $m(i, j)$ counting all arcs `i → j` or `j → i`. -/
def directedPairEdgeCount (src tgt : E → V) (i j : V) : ℕ :=
  (Finset.univ.filter fun e ↦ (src e = i ∧ tgt e = j) ∨ (src e = j ∧ tgt e = i)).card

theorem directedPairEdgeCount_def (src tgt : E → V) :
    directedPairEdgeCount src tgt = fun i j ↦
      (Finset.univ.filter fun e ↦ (src e = i ∧ tgt e = j) ∨ (src e = j ∧ tgt e = i)).card := rfl

@[simp, grind =] theorem directedPairEdgeCount_apply (src tgt : E → V) (i j : V) :
    directedPairEdgeCount src tgt i j =
      (Finset.univ.filter fun e ↦ (src e = i ∧ tgt e = j) ∨ (src e = j ∧ tgt e = i)).card := rfl

/-- Symmetry of `directedPairEdgeCount` in `(i, j)`. -/
theorem directedPairEdgeCount_comm (src tgt : E → V) (i j : V) :
    directedPairEdgeCount src tgt i j = directedPairEdgeCount src tgt j i := by
  simp only [directedPairEdgeCount_apply]; congr 1; ext e; simp [or_comm]

end Degrees

section MaxDegreeAndHandshaking
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Maximum total degree $d_{\max} = \sup_{i \in V} d(i)$ (`0` when `V` is empty). -/
def directedMaxDegree (src tgt : E → V) : ℕ := Finset.univ.sup (directedDegree src tgt)

theorem directedMaxDegree_def (src tgt : E → V) :
    directedMaxDegree src tgt = Finset.univ.sup (directedDegree src tgt) := rfl

@[simp] theorem directedMaxDegree_isEmpty [IsEmpty V] (src tgt : E → V) :
    directedMaxDegree src tgt = 0 := by simp [directedMaxDegree_def]

/-- Every vertex has total degree at most `directedMaxDegree`. -/
theorem directedDegree_le_directedMaxDegree (src tgt : E → V) (i : V) :
    directedDegree src tgt i ≤ directedMaxDegree src tgt :=
  Finset.le_sup (f := directedDegree src tgt) (Finset.mem_univ i)

@[simp, grind =] theorem directedMaxDegree_le_iff (src tgt : E → V) {d : ℕ} :
    directedMaxDegree src tgt ≤ d ↔ ∀ i : V, directedDegree src tgt i ≤ d := by
  simp [directedMaxDegree_def]

/-- Summing in-degrees over all vertices yields `Fintype.card E`. -/
theorem sum_directedInDegree (src tgt : E → V) :
    ∑ i : V, directedInDegree src tgt i = Fintype.card E :=
  (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := tgt) fun _ _ ↦ Finset.mem_univ _).symm

/-- Summing out-degrees over all vertices yields `Fintype.card E`. -/
theorem sum_directedOutDegree (src tgt : E → V) :
    ∑ i : V, directedOutDegree src tgt i = Fintype.card E :=
  (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := src) fun _ _ ↦ Finset.mem_univ _).symm

/-- Handshaking identity: summing total directed degrees over all vertices yields `2 * |E|`. -/
theorem sum_directedDegree (src tgt : E → V) :
    ∑ i : V, directedDegree src tgt i = 2 * Fintype.card E := by
  simp_rw [directedDegree_eq_add]
  rw [Finset.sum_add_distrib, sum_directedInDegree, sum_directedOutDegree, two_mul]

end MaxDegreeAndHandshaking

section Laplacian
variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- Symmetric directed multigraph Laplacian $L = A A^\top \in R^{V \times V}$. -/
def directedLapMatrix (R : Type*) [CommRing R] (src tgt : E → V) : Matrix V V R :=
  directedIncMatrix R src tgt * (directedIncMatrix R src tgt)ᵀ

theorem directedLapMatrix_def (R : Type*) [CommRing R] (src tgt : E → V) :
    directedLapMatrix R src tgt =
      directedIncMatrix R src tgt * (directedIncMatrix R src tgt)ᵀ := rfl

theorem directedLapMatrix_apply (R : Type*) [CommRing R] (src tgt : E → V) (i j : V) :
    directedLapMatrix R src tgt i j =
      ∑ e : E, directedIncMatrix R src tgt i e * directedIncMatrix R src tgt j e := by
  simp [directedLapMatrix_def, Matrix.mul_apply]

/-- `directedLapMatrix R src tgt` is symmetric over every commutative ring `R`. -/
theorem isSymm_directedLapMatrix (R : Type*) [CommRing R] (src tgt : E → V) :
    (directedLapMatrix R src tgt).IsSymm := by
  rw [directedLapMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `directedLapMatrix R src tgt` is Hermitian over any commutative ring with trivial star. -/
theorem isHermitian_directedLapMatrix (R : Type*) [CommRing R] [StarRing R] [TrivialStar R]
    (src tgt : E → V) : (directedLapMatrix R src tgt).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_directedLapMatrix R src tgt)

/-- `directedLapMatrix R src tgt` is positive semidefinite over any commutative star-ordered ring
with trivial star (in particular over `ℝ`). -/
theorem posSemidef_directedLapMatrix (R : Type*) [CommRing R] [PartialOrder R] [StarRing R]
    [TrivialStar R] [StarOrderedRing R] (src tgt : E → V) :
    (directedLapMatrix R src tgt).PosSemidef := by
  rw [directedLapMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- On a loopless directed multigraph (`∀ e, src e ≠ tgt e`), `L i i = directedDegree src tgt i`. -/
theorem directedLapMatrix_apply_self (R : Type*) [CommRing R] {src tgt : E → V}
    (hloop : ∀ e, src e ≠ tgt e) (i : V) :
    directedLapMatrix R src tgt i i = (directedDegree src tgt i : R) := by
  rw [directedLapMatrix_apply, directedDegree_apply, Nat.cast_add]
  have hterm : ∀ e : E, directedIncMatrix R src tgt i e * directedIncMatrix R src tgt i e =
      (if tgt e = i then (1 : R) else 0) + (if src e = i then (1 : R) else 0) := fun e ↦ by
    have hne := hloop e; rw [directedIncMatrix_apply]
    by_cases ht : i = tgt e
    · have hns : i ≠ src e := ht ▸ hne.symm
      rw [ite_eq_left ht, ite_eq_right hns, ite_eq_left ht.symm, ite_eq_right hns.symm]; ring
    · by_cases hs : i = src e
      · rw [ite_eq_right ht, ite_eq_left hs, ite_eq_right (Ne.symm ht), ite_eq_left hs.symm]; ring
      · rw [ite_eq_right ht, ite_eq_right hs, ite_eq_right (Ne.symm ht),
          ite_eq_right (Ne.symm hs)]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole]

/-- For distinct vertices `i ≠ j`, `-(directedLapMatrix R src tgt i j)` equals
`directedPairEdgeCount src tgt i j`. -/
theorem directedLapMatrix_apply_ne (R : Type*) [CommRing R] (src tgt : E → V) {i j : V}
    (hij : i ≠ j) :
    -(directedLapMatrix R src tgt i j) = (directedPairEdgeCount src tgt i j : R) := by
  rw [directedLapMatrix_apply, ← Finset.sum_neg_distrib, directedPairEdgeCount_apply]
  have hterm : ∀ e : E, -(directedIncMatrix R src tgt i e * directedIncMatrix R src tgt j e) =
      if (src e = i ∧ tgt e = j) ∨ (src e = j ∧ tgt e = i) then (1 : R) else 0 := fun e ↦ by
    rw [directedIncMatrix_apply, directedIncMatrix_apply]; by_cases hsi : src e = i
    · by_cases htj : tgt e = j
      · have hti : i ≠ tgt e := htj ▸ hij; have hsj : j ≠ src e := hsi ▸ hij.symm
        rw [ite_eq_right hti, ite_eq_left hsi.symm, ite_eq_left htj.symm,
          ite_eq_right hsj, ite_eq_left (.inl ⟨hsi, htj⟩)]; ring
      · have hsj : j ≠ src e := hsi ▸ hij.symm
        have hor : ¬ ((src e = i ∧ tgt e = j) ∨ (src e = j ∧ tgt e = i)) := by
          rintro (⟨_, h2⟩ | ⟨h1, _⟩); exacts [htj h2, hsj h1.symm]
        rw [ite_eq_right (Ne.symm htj), ite_eq_right hsj, ite_eq_right hor]; ring
    · by_cases hti : tgt e = i
      · by_cases hsj : src e = j
        · have htj : j ≠ tgt e := hti ▸ hij.symm
          rw [ite_eq_left hti.symm, ite_eq_right (Ne.symm hsi), ite_eq_right htj,
            ite_eq_left hsj.symm, ite_eq_left (.inr ⟨hsj, hti⟩)]; ring
        · have htj : j ≠ tgt e := hti ▸ hij.symm
          have hor : ¬ ((src e = i ∧ tgt e = j) ∨ (src e = j ∧ tgt e = i)) := by
            rintro (⟨h1, _⟩ | ⟨h1, _⟩); exacts [hsi h1, hsj h1]
          rw [ite_eq_right htj, ite_eq_right (Ne.symm hsj), ite_eq_right hor]; ring
      · have hor : ¬ ((src e = i ∧ tgt e = j) ∨ (src e = j ∧ tgt e = i)) := by
          rintro (⟨h1, _⟩ | ⟨_, h2⟩); exacts [hsi h1, hti h2]
        rw [ite_eq_right (Ne.symm hti), ite_eq_right (Ne.symm hsi), ite_eq_right hor]; ring
  simp_rw [hterm, Finset.sum_boole]

/-- Off-diagonal entries of the real directed multigraph Laplacian are nonpositive. -/
theorem directedLapMatrix_apply_ne_nonpos (src tgt : E → V) {i j : V} (hij : i ≠ j) :
    directedLapMatrix ℝ src tgt i j ≤ 0 := by
  have h := directedLapMatrix_apply_ne ℝ src tgt hij
  linarith [Nat.cast_nonneg (α := ℝ) (directedPairEdgeCount src tgt i j)]

end Laplacian

section FiniteVertices
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The all-ones vector lies in the kernel of `directedLapMatrix`. -/
@[simp] theorem directedLapMatrix_mulVec_one (R : Type*) [CommRing R] (src tgt : E → V) :
    directedLapMatrix R src tgt *ᵥ (1 : V → R) = 0 := by
  rw [directedLapMatrix_def, ← Matrix.mulVec_mulVec, directedIncMatrix_transpose_mulVec_one,
    Matrix.mulVec_zero]

/-- Left multiplication by `Matrix.centeringProj V` leaves `directedLapMatrix ℝ src tgt`
invariant. -/
theorem centeringProj_mul_directedLapMatrix (src tgt : E → V) :
    Matrix.centeringProj V * directedLapMatrix ℝ src tgt = directedLapMatrix ℝ src tgt := by
  rw [directedLapMatrix_def, ← Matrix.mul_assoc, centeringProj_mul_directedIncMatrix]

/-- On a loopless finite directed multigraph, the off-diagonal absolute row sum of
`directedLapMatrix ℝ src tgt` at row `i` equals `directedDegree src tgt i`. -/
theorem sum_abs_directedLapMatrix_offDiag {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) (i : V) :
    ∑ j ∈ Finset.univ.erase i, |directedLapMatrix ℝ src tgt i j| =
      (directedDegree src tgt i : ℝ) := by
  have hrow : ∑ j : V, directedLapMatrix ℝ src tgt i j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (directedLapMatrix_mulVec_one ℝ src tgt) i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    directedLapMatrix_apply_self ℝ hloop i] at hrow
  have habs : ∑ j ∈ Finset.univ.erase i, |directedLapMatrix ℝ src tgt i j| =
      -(∑ j ∈ Finset.univ.erase i, directedLapMatrix ℝ src tgt i j) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦ abs_of_nonpos
      (directedLapMatrix_apply_ne_nonpos src tgt (Finset.ne_of_mem_erase hj).symm)
  linarith

/-- Quadratic form identity: $x^\top (A A^\top x) = \sum_{e \in E} (x_{\mathrm{tgt}(e)} -
x_{\mathrm{src}(e)})^2$. -/
theorem dotProduct_directedLapMatrix_mulVec_eq_sum_sq {R : Type*} [CommRing R] (src tgt : E → V)
    (x : V → R) :
    x ⬝ᵥ (directedLapMatrix R src tgt *ᵥ x) = ∑ e : E, (x (tgt e) - x (src e)) ^ 2 := by
  calc x ⬝ᵥ (directedLapMatrix R src tgt *ᵥ x)
      = ((directedIncMatrix R src tgt)ᵀ *ᵥ x) ⬝ᵥ ((directedIncMatrix R src tgt)ᵀ *ᵥ x) := by
        rw [directedLapMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.mulVec_transpose]
    _ = ∑ e : E, (x (tgt e) - x (src e)) ^ 2 := by
        simp [dotProduct, directedIncMatrix_transpose_mulVec_apply, sq]

private lemma sum_comp_eq_sum_card_filter (g : E → V) (f : V → ℝ) :
    ∑ e : E, f (g e) = ∑ i : V, ((Finset.univ.filter fun e ↦ g e = i).card : ℝ) * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := g)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  trans ∑ _e ∈ Finset.univ.filter (fun e ↦ g e = i), f i
  · exact Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
  · simp

/-- Vertex-weighted degree bound: $x^\top (A A^\top x) \le 2 \sum_{i \in V} d(i) x_i^2$. -/
theorem dotProduct_directedLapMatrix_mulVec_le_sum_two_mul_degree (src tgt : E → V) (x : V → ℝ) :
    x ⬝ᵥ (directedLapMatrix ℝ src tgt *ᵥ x) ≤
      2 * ∑ i : V, (directedDegree src tgt i : ℝ) * x i ^ 2 := by
  rw [dotProduct_directedLapMatrix_mulVec_eq_sum_sq]
  calc ∑ e : E, (x (tgt e) - x (src e)) ^ 2
      ≤ ∑ e : E, 2 * (x (tgt e) ^ 2 + x (src e) ^ 2) :=
        Finset.sum_le_sum fun e _ ↦ by nlinarith [sq_nonneg (x (tgt e) + x (src e))]
    _ = 2 * ((∑ e : E, x (tgt e) ^ 2) + ∑ e : E, x (src e) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 2 * ∑ i : V, (directedDegree src tgt i : ℝ) * x i ^ 2 := by
        rw [sum_comp_eq_sum_card_filter tgt (fun i ↦ x i ^ 2),
          sum_comp_eq_sum_card_filter src (fun i ↦ x i ^ 2), ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [directedDegree_apply, Nat.cast_add, add_mul]

/-- Maximum-degree quadratic form bound: for every `x : V → ℝ`,
`x ⬝ᵥ (directedLapMatrix ℝ src tgt *ᵥ x) ≤ 2 * directedMaxDegree src tgt * (x ⬝ᵥ x)`. -/
theorem dotProduct_directedLapMatrix_mulVec_le_two_mul_degree (src tgt : E → V) (x : V → ℝ) :
    x ⬝ᵥ (directedLapMatrix ℝ src tgt *ᵥ x) ≤
      2 * (directedMaxDegree src tgt : ℝ) * (x ⬝ᵥ x) := by
  calc x ⬝ᵥ (directedLapMatrix ℝ src tgt *ᵥ x)
      ≤ 2 * ∑ i : V, (directedDegree src tgt i : ℝ) * x i ^ 2 :=
        dotProduct_directedLapMatrix_mulVec_le_sum_two_mul_degree src tgt x
    _ ≤ 2 * ∑ i : V, (directedMaxDegree src tgt : ℝ) * x i ^ 2 := by
        gcongr with i; exact Nat.cast_le.mpr (directedDegree_le_directedMaxDegree src tgt i)
    _ = 2 * (directedMaxDegree src tgt : ℝ) * (x ⬝ᵥ x) := by
        rw [← Finset.mul_sum, mul_assoc]; simp [dotProduct, sq]

end FiniteVertices

/-! ### 3. Maximum Eigenvalue and $\ell_2$ Operator Norm Bounds -/

section OpNormBounds

open scoped Matrix.Norms.L2Operator

section Eigenvalue
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Maximum eigenvalue $\lambda_{\max}(A A^\top)$ of `directedLapMatrix ℝ src tgt` (`0` when `V` is
empty). -/
noncomputable def directedMaxLapEigenvalue (src tgt : E → V) : ℝ :=
  if h : 0 < Fintype.card V then (isHermitian_directedLapMatrix ℝ src tgt).eigenvalues₀ ⟨0, h⟩
  else 0

theorem directedMaxLapEigenvalue_def (src tgt : E → V) :
    directedMaxLapEigenvalue src tgt =
      if h : 0 < Fintype.card V then (isHermitian_directedLapMatrix ℝ src tgt).eigenvalues₀ ⟨0, h⟩
      else 0 := rfl

@[simp] theorem directedMaxLapEigenvalue_isEmpty [IsEmpty V] (src tgt : E → V) :
    directedMaxLapEigenvalue src tgt = 0 := by
  simp [directedMaxLapEigenvalue_def, Fintype.card_eq_zero]

private lemma eigenvalues_directedLapMatrix_mem_Icc (src tgt : E → V) (i : V) :
    0 ≤ (isHermitian_directedLapMatrix ℝ src tgt).eigenvalues i ∧
      (isHermitian_directedLapMatrix ℝ src tgt).eigenvalues i ≤
        directedMaxLapEigenvalue src tgt := by
  let hH := isHermitian_directedLapMatrix ℝ src tgt
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  refine ⟨?_, ?_⟩
  · rw [hH.eigenvalues_eq]; simpa only [RCLike.re_to_real, star_trivial] using
      (posSemidef_directedLapMatrix ℝ src tgt).dotProduct_mulVec_nonneg ⇑(hH.eigenvectorBasis i)
  · rw [directedMaxLapEigenvalue_def]; simp only [hpos, ↓reduceDIte]
    exact hH.eigenvalues₀_antitone (Nat.zero_le _)

/-- `directedMaxLapEigenvalue src tgt` is always nonnegative. -/
theorem directedMaxLapEigenvalue_nonneg (src tgt : E → V) :
    0 ≤ directedMaxLapEigenvalue src tgt := by
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    exact (eigenvalues_directedLapMatrix_mem_Icc src tgt v₀).1.trans
      (eigenvalues_directedLapMatrix_mem_Icc src tgt v₀).2
  · have : IsEmpty V := not_nonempty_iff.mp hne; simp

/-- The $\ell_2$ operator norm of `directedLapMatrix ℝ src tgt` equals
`directedMaxLapEigenvalue src tgt`. -/
theorem l2_opNorm_directedLapMatrix_eq_maxEigenvalue (src tgt : E → V) :
    ‖directedLapMatrix ℝ src tgt‖ = directedMaxLapEigenvalue src tgt := by
  let hH := isHermitian_directedLapMatrix ℝ src tgt
  have hnorm_eq : ‖directedLapMatrix ℝ src tgt‖ = ‖hH.eigenvalues‖ := by
    conv_lhs => rw [hH.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  rw [hnorm_eq]; by_cases hne : Nonempty V
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (directedMaxLapEigenvalue_nonneg src tgt)]; intro i
      have ⟨h0, hmax⟩ := eigenvalues_directedLapMatrix_mem_Icc src tgt i
      rwa [Real.norm_of_nonneg h0]
    · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      let i₀ : V := e ⟨0, hpos⟩
      have hi₀ : directedMaxLapEigenvalue src tgt = hH.eigenvalues i₀ := by
        rw [directedMaxLapEigenvalue_def]; simp [hpos, Matrix.IsHermitian.eigenvalues, i₀, e]
      rw [hi₀]; exact (le_abs_self _).trans (norm_le_pi_norm hH.eigenvalues i₀)
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have h0 : hH.eigenvalues = 0 := Subsingleton.elim _ _; simp [h0]

/-- Rayleigh upper bound: for every `x : V → ℝ`,
`x ⬝ᵥ (directedLapMatrix ℝ src tgt *ᵥ x) ≤ directedMaxLapEigenvalue src tgt * (x ⬝ᵥ x)`. -/
theorem dotProduct_directedLapMatrix_mulVec_le_maxEigenvalue (src tgt : E → V) (x : V → ℝ) :
    x ⬝ᵥ (directedLapMatrix ℝ src tgt *ᵥ x) ≤
      directedMaxLapEigenvalue src tgt * (x ⬝ᵥ x) := by
  let xL : EuclideanSpace ℝ V := WithLp.toLp 2 x
  calc x ⬝ᵥ (directedLapMatrix ℝ src tgt *ᵥ x)
      = ⟪xL, (EuclideanSpace.equiv V ℝ).symm (directedLapMatrix ℝ src tgt *ᵥ ⇑xL)⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    _ ≤ ‖xL‖ * ‖(EuclideanSpace.equiv V ℝ).symm (directedLapMatrix ℝ src tgt *ᵥ ⇑xL)‖ :=
        real_inner_le_norm _ _
    _ ≤ ‖xL‖ * (‖directedLapMatrix ℝ src tgt‖ * ‖xL‖) :=
        mul_le_mul_of_nonneg_left ((directedLapMatrix ℝ src tgt).l2_opNorm_mulVec xL)
          (norm_nonneg _)
    _ = directedMaxLapEigenvalue src tgt * (x ⬝ᵥ x) := by
        rw [l2_opNorm_directedLapMatrix_eq_maxEigenvalue, mul_left_comm, ← sq,
          EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, xL, Real.norm_eq_abs]

/-- Maximum-degree bound on the largest Laplacian eigenvalue:
$\lambda_{\max}(A A^\top) \le 2 d_{\max}$. -/
theorem directedMaxLapEigenvalue_le_two_mul_directedMaxDegree (src tgt : E → V) :
    directedMaxLapEigenvalue src tgt ≤ 2 * (directedMaxDegree src tgt : ℝ) := by
  by_cases hne : Nonempty V
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    let hH := isHermitian_directedLapMatrix ℝ src tgt
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i₀ : V := e ⟨0, hpos⟩
    let y : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
    have hy1 : y ⬝ᵥ y = 1 := by
      have hnorm : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, y, Real.norm_eq_abs, sq_abs] using hnorm
    have hymax : y ⬝ᵥ (directedLapMatrix ℝ src tgt *ᵥ y) = directedMaxLapEigenvalue src tgt := by
      rw [hH.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hy1, mul_one,
        directedMaxLapEigenvalue_def]; simp [hpos, Matrix.IsHermitian.eigenvalues, i₀, e]
    have hle := dotProduct_directedLapMatrix_mulVec_le_two_mul_degree src tgt y
    rw [hymax, hy1, mul_one] at hle; exact hle
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [directedMaxLapEigenvalue_isEmpty]; positivity

end Eigenvalue

section IncidenceNorm
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The squared $\ell_2$ operator norm of `directedIncMatrix ℝ src tgt` equals
`directedMaxLapEigenvalue src tgt`. -/
theorem l2_opNorm_directedIncMatrix_sq_eq_maxEigenvalue (src tgt : E → V) :
    ‖directedIncMatrix ℝ src tgt‖ ^ 2 = directedMaxLapEigenvalue src tgt := by
  have hsq : ‖directedLapMatrix ℝ src tgt‖ = ‖directedIncMatrix ℝ src tgt‖ ^ 2 := by
    have hcstar := Matrix.l2_opNorm_conjTranspose_mul_self (directedIncMatrix ℝ src tgt)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, ← sq] at hcstar
    simpa [directedLapMatrix_def] using hcstar
  rw [← hsq, l2_opNorm_directedLapMatrix_eq_maxEigenvalue]

/-- Exact spectral identity for the $\ell_2$ operator norm of `directedIncMatrix ℝ src tgt`:
$\|A\|_{2 \to 2} = \sqrt{\lambda_{\max}(A A^\top)}$. -/
theorem l2_opNorm_directedIncMatrix_eq_sqrt (src tgt : E → V) :
    ‖directedIncMatrix ℝ src tgt‖ = Real.sqrt (directedMaxLapEigenvalue src tgt) := by
  rw [← l2_opNorm_directedIncMatrix_sq_eq_maxEigenvalue,
    Real.sqrt_sq (norm_nonneg (directedIncMatrix ℝ src tgt))]

/-- Maximum-degree bound on the $\ell_2$ operator norm of `directedIncMatrix ℝ src tgt`:
$\|A\|_{2 \to 2} \le \sqrt{2 d_{\max}}$. -/
theorem l2_opNorm_directedIncMatrix_le (src tgt : E → V) :
    ‖directedIncMatrix ℝ src tgt‖ ≤ Real.sqrt (2 * (directedMaxDegree src tgt : ℝ)) := by
  rw [l2_opNorm_directedIncMatrix_eq_sqrt]
  exact Real.sqrt_le_sqrt (directedMaxLapEigenvalue_le_two_mul_directedMaxDegree src tgt)

/-- Right-multiplication Frobenius operator bound:
$\|F A^\top\|_F^2 \le \|A\|_{2 \to 2}^2 \|F\|_F^2$. -/
theorem sum_sq_mul_directedIncMatrix_transpose_le_opNorm_sq {W : Type*} [Fintype W]
    (src tgt : E → V) (F : Matrix W E ℝ) :
    ∑ i : W, ∑ j : V, (F * (directedIncMatrix ℝ src tgt)ᵀ) i j ^ 2 ≤
      ‖directedIncMatrix ℝ src tgt‖ ^ 2 * ∑ i : W, ∑ e : E, F i e ^ 2 := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  let f : EuclideanSpace ℝ E := WithLp.toLp 2 (F i)
  have hrow : ∀ j : V, (F * (directedIncMatrix ℝ src tgt)ᵀ) i j =
      (directedIncMatrix ℝ src tgt *ᵥ ⇑f) j := fun j ↦ by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, f, mul_comm]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ((directedIncMatrix ℝ src tgt).l2_opNorm_mulVec f) 2
  have hlhs : ‖(EuclideanSpace.equiv V ℝ).symm (directedIncMatrix ℝ src tgt *ᵥ ⇑f)‖ ^ 2 =
      ∑ j : V, (F * (directedIncMatrix ℝ src tgt)ᵀ) i j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs, hrow j]
  have hrhs : (‖directedIncMatrix ℝ src tgt‖ * ‖f‖) ^ 2 =
      ‖directedIncMatrix ℝ src tgt‖ ^ 2 * ∑ e : E, F i e ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq]; congr 1; simp [f, Real.norm_eq_abs]
  linarith
end IncidenceNorm

/-- Degree-governed Frobenius operator bound: $\|F A^\top\|_F^2 \le 2 d_{\max} \|F\|_F^2$. -/
theorem sum_sq_mul_directedIncMatrix_transpose_le_two_mul_degree {W V E : Type*} [Fintype W]
    [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (F : Matrix W E ℝ) :
    ∑ i : W, ∑ j : V, (F * (directedIncMatrix ℝ src tgt)ᵀ) i j ^ 2 ≤
      2 * (directedMaxDegree src tgt : ℝ) * ∑ i : W, ∑ e : E, F i e ^ 2 := by
  classical
  calc ∑ i : W, ∑ j : V, (F * (directedIncMatrix ℝ src tgt)ᵀ) i j ^ 2
      ≤ ‖directedIncMatrix ℝ src tgt‖ ^ 2 * ∑ i : W, ∑ e : E, F i e ^ 2 :=
        sum_sq_mul_directedIncMatrix_transpose_le_opNorm_sq src tgt F
    _ = directedMaxLapEigenvalue src tgt * ∑ i : W, ∑ e : E, F i e ^ 2 := by
        rw [l2_opNorm_directedIncMatrix_sq_eq_maxEigenvalue]
    _ ≤ 2 * (directedMaxDegree src tgt : ℝ) * ∑ i : W, ∑ e : E, F i e ^ 2 :=
        mul_le_mul_of_nonneg_right
          (directedMaxLapEigenvalue_le_two_mul_directedMaxDegree src tgt)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
end OpNormBounds

/-! ### 4. Quiver Directed Paths and Unit Path Flows -/

section QuiverPathFlows
variable {V E : Type*}

/-- `Quiver` on `V` whose arrows `u ⟶ v` are edges `{e : E // src e = u ∧ tgt e = v}`. -/
@[instance_reducible] def DirectedEdgeQuiver (src tgt : E → V) : Quiver V :=
  ⟨fun u v ↦ {e : E // src e = u ∧ tgt e = v}⟩

theorem directedEdgeQuiver_def (src tgt : E → V) :
    DirectedEdgeQuiver src tgt = ⟨fun u v ↦ {e : E // src e = u ∧ tgt e = v}⟩ := rfl

@[simp] theorem directedEdgeQuiver_hom (src tgt : E → V) (u v : V) :
    @Quiver.Hom V (DirectedEdgeQuiver src tgt) u v = {e : E // src e = u ∧ tgt e = v} := rfl

/-- Edge-multiplicity unit flow `E → ℝ` induced by a directed path `p` in
`DirectedEdgeQuiver src tgt`. -/
def unitPathFlow [DecidableEq E] (src tgt : E → V) {j i : V}
    (p : @Quiver.Path V (DirectedEdgeQuiver src tgt) j i) : E → ℝ :=
  let _ : Quiver V := DirectedEdgeQuiver src tgt
  Quiver.Path.recOn p (fun _ ↦ 0) (fun _ a prev e ↦ prev e + if e = a.1 then 1 else 0)

@[simp, grind =] theorem unitPathFlow_nil_apply [DecidableEq E] (src tgt : E → V) (j : V) (e : E) :
    unitPathFlow src tgt (@Quiver.Path.nil V (DirectedEdgeQuiver src tgt) j) e = 0 := rfl

theorem unitPathFlow_nil [DecidableEq E] (src tgt : E → V) (j : V) :
    unitPathFlow src tgt (@Quiver.Path.nil V (DirectedEdgeQuiver src tgt) j) = 0 := by ext e; simp

@[simp, grind =] theorem unitPathFlow_cons_apply [DecidableEq E] (src tgt : E → V) {j u i : V}
    (q : @Quiver.Path V (DirectedEdgeQuiver src tgt) j u)
    (a : @Quiver.Hom V (DirectedEdgeQuiver src tgt) u i) (e : E) :
    unitPathFlow src tgt (@Quiver.Path.cons V (DirectedEdgeQuiver src tgt) j u i q a) e =
      unitPathFlow src tgt q e + if e = a.1 then 1 else 0 := rfl

/-- `unitPathFlow` is additive under path concatenation `Quiver.Path.comp`. -/
theorem unitPathFlow_comp [DecidableEq E] (src tgt : E → V) {j u i : V}
    (p₁ : @Quiver.Path V (DirectedEdgeQuiver src tgt) j u)
    (p₂ : @Quiver.Path V (DirectedEdgeQuiver src tgt) u i) :
    unitPathFlow src tgt (@Quiver.Path.comp V (DirectedEdgeQuiver src tgt) j u i p₁ p₂) =
      unitPathFlow src tgt p₁ + unitPathFlow src tgt p₂ := by
  let _ : Quiver V := DirectedEdgeQuiver src tgt
  induction p₂ with
  | nil => ext e; simp
  | cons q a ih =>
    ext e; simp only [Quiver.Path.comp_cons, unitPathFlow_cons_apply, Pi.add_apply]
    rw [congr_fun ih e, Pi.add_apply, add_assoc]

/-- Every entry of `unitPathFlow src tgt p` is nonnegative. -/
theorem unitPathFlow_nonneg [DecidableEq E] (src tgt : E → V) {j i : V}
    (p : @Quiver.Path V (DirectedEdgeQuiver src tgt) j i) (e : E) :
    0 ≤ unitPathFlow src tgt p e := by
  let _ : Quiver V := DirectedEdgeQuiver src tgt; induction p with
  | nil => simp | cons _ _ _ => rw [unitPathFlow_cons_apply]; split_ifs <;> linarith

/-- The total edge mass `∑ e, unitPathFlow src tgt p e` equals `p.length`. -/
theorem sum_unitPathFlow [Fintype E] [DecidableEq E] (src tgt : E → V) {j i : V}
    (p : @Quiver.Path V (DirectedEdgeQuiver src tgt) j i) :
    ∑ e : E, unitPathFlow src tgt p e =
      (@Quiver.Path.length V (DirectedEdgeQuiver src tgt) j i p : ℝ) := by
  let _ : Quiver V := DirectedEdgeQuiver src tgt
  induction p with | nil => simp | cons _ _ ih => simp [Finset.sum_add_distrib, ih]

/-- Squared Euclidean norm bound: `∑ e, unitPathFlow src tgt p e ^ 2 ≤ (p.length : ℝ) ^ 2`. -/
theorem sum_sq_unitPathFlow_le_length_sq [Fintype E] [DecidableEq E] (src tgt : E → V) {j i : V}
    (p : @Quiver.Path V (DirectedEdgeQuiver src tgt) j i) : ∑ e : E, unitPathFlow src tgt p e ^ 2 ≤
      (@Quiver.Path.length V (DirectedEdgeQuiver src tgt) j i p : ℝ) ^ 2 := by
  rw [← sum_unitPathFlow src tgt p]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun e _ ↦ unitPathFlow_nonneg src tgt p e

/-- Indicator-difference form of telescoping divergence for `unitPathFlow`. -/
theorem directedIncMatrix_mulVec_unitPathFlow_eq_sub [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) {j i : V} (p : @Quiver.Path V (DirectedEdgeQuiver src tgt) j i) (v : V) :
    (directedIncMatrix ℝ src tgt *ᵥ unitPathFlow src tgt p) v =
      (if v = i then (1 : ℝ) else 0) - (if v = j then 1 else 0) := by
  let _ : Quiver V := DirectedEdgeQuiver src tgt
  induction p with
  | nil => rw [unitPathFlow_nil, Matrix.mulVec_zero, Pi.zero_apply, sub_self]
  | @cons u w q a ih =>
    have hsplit : unitPathFlow src tgt (@Quiver.Path.cons V (DirectedEdgeQuiver src tgt) j u w q a)
        = unitPathFlow src tgt q + fun e ↦ if e = a.1 then (1 : ℝ) else 0 := by
      ext e; simp [unitPathFlow_cons_apply]
    rw [hsplit, Matrix.mulVec_add, Pi.add_apply, ih]
    have hstep : (directedIncMatrix ℝ src tgt *ᵥ fun e ↦ if e = a.1 then (1 : ℝ) else 0) v =
        (if v = w then (1 : ℝ) else 0) - (if v = u then 1 else 0) := by
      simp [Matrix.mulVec, dotProduct, a.2.1, a.2.2]
    rw [hstep]; ring

/-- Telescoping divergence law for `unitPathFlow`: along any directed path `p` from `j` to `i`,
`A *ᵥ unitPathFlow src tgt p` vanishes when `j = i`, and otherwise equals `+1` at `i`, `-1` at
`j`, and `0` elsewhere. -/
theorem directedIncMatrix_mulVec_unitPathFlow [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) {j i : V} (p : @Quiver.Path V (DirectedEdgeQuiver src tgt) j i) (v : V) :
    (directedIncMatrix ℝ src tgt *ᵥ unitPathFlow src tgt p) v =
      if j = i then 0 else if v = i then 1 else if v = j then -1 else 0 := by
  rw [directedIncMatrix_mulVec_unitPathFlow_eq_sub]
  by_cases hji : j = i
  · subst hji; simp
  · by_cases hvi : v = i
    · subst hvi; simp [hji, Ne.symm hji]
    · by_cases hvj : v = j <;> simp [hji, hvi, hvj]

/-- At the source `j` of a directed path `p` to `i ≠ j`, `-(A *ᵥ unitPathFlow src tgt p) j = 1`. -/
theorem neg_directedIncMatrix_mulVec_unitPathFlow_source [DecidableEq V] [Fintype E]
    [DecidableEq E] (src tgt : E → V) {j i : V}
    (p : @Quiver.Path V (DirectedEdgeQuiver src tgt) j i) (hji : j ≠ i) :
    -(directedIncMatrix ℝ src tgt *ᵥ unitPathFlow src tgt p) j = 1 := by
  rw [directedIncMatrix_mulVec_unitPathFlow]; simp [hji]

/-- At the target `i` of a directed path `p` from `j ≠ i`, `(A *ᵥ unitPathFlow src tgt p) i = 1`.
-/
theorem directedIncMatrix_mulVec_unitPathFlow_target [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) {j i : V} (p : @Quiver.Path V (DirectedEdgeQuiver src tgt) j i)
    (hji : j ≠ i) : (directedIncMatrix ℝ src tgt *ᵥ unitPathFlow src tgt p) i = 1 := by
  rw [directedIncMatrix_mulVec_unitPathFlow]; simp [hji]
end QuiverPathFlows

/-! ### 5. Nontrivial and Sharpness Witnesses -/

section Witnesses
open scoped Matrix.Norms.L2Operator

/-- Source map of the bidirected $2$-vertex multigraph (`0 → 1` and `1 → 0`) on `Fin 2`. -/
def bidirectedTwoSrc (e : Fin 2) : Fin 2 := e

theorem bidirectedTwoSrc_def : bidirectedTwoSrc = fun e : Fin 2 ↦ e := rfl

@[simp, grind =] theorem bidirectedTwoSrc_apply (e : Fin 2) : bidirectedTwoSrc e = e := rfl

/-- Target map of the bidirected $2$-vertex multigraph (`0 → 1` and `1 → 0`) on `Fin 2`. -/
def bidirectedTwoTgt (e : Fin 2) : Fin 2 := if e = 0 then 1 else 0

theorem bidirectedTwoTgt_def :
    bidirectedTwoTgt = fun e : Fin 2 ↦ if e = 0 then (1 : Fin 2) else 0 := rfl

@[simp, grind =] theorem bidirectedTwoTgt_apply (e : Fin 2) :
    bidirectedTwoTgt e = if e = 0 then 1 else 0 := rfl

/-- The bidirected $2$-vertex multigraph `(bidirectedTwoSrc, bidirectedTwoTgt)` is loopless. -/
theorem bidirectedTwo_loopless : ∀ e : Fin 2, bidirectedTwoSrc e ≠ bidirectedTwoTgt e := by decide

/-- The bidirected $2$-vertex multigraph has maximum total degree `2`. -/
theorem directedMaxDegree_bidirectedTwo :
    directedMaxDegree bidirectedTwoSrc bidirectedTwoTgt = 2 := by decide

/-- Off-diagonal entry witness: `-(A Aᵀ)_{0, 1} = 2` on the bidirected $2$-vertex multigraph. -/
theorem neg_directedLapMatrix_bidirectedTwo_zero_one :
    -(directedLapMatrix ℝ bidirectedTwoSrc bidirectedTwoTgt 0 1) = 2 := by
  rw [directedLapMatrix_apply_ne ℝ bidirectedTwoSrc bidirectedTwoTgt (by decide : (0 : Fin 2) ≠ 1)]
  have hcnt : directedPairEdgeCount bidirectedTwoSrc bidirectedTwoTgt 0 1 = 2 := by decide
  rw [hcnt]; norm_num

/-- **Sharpness of `directedMaxLapEigenvalue_le_two_mul_directedMaxDegree`.** On the loopless
bidirected $2$-vertex multigraph, $\lambda_{\max}(A A^\top) = 4 = 2 d_{\max}$. -/
theorem directedMaxLapEigenvalue_bidirectedTwo :
    directedMaxLapEigenvalue bidirectedTwoSrc bidirectedTwoTgt = 4 ∧
      directedMaxLapEigenvalue bidirectedTwoSrc bidirectedTwoTgt =
        2 * (directedMaxDegree bidirectedTwoSrc bidirectedTwoTgt : ℝ) := by
  have hmax_le : directedMaxLapEigenvalue bidirectedTwoSrc bidirectedTwoTgt ≤ 4 := by
    have h := directedMaxLapEigenvalue_le_two_mul_directedMaxDegree
      bidirectedTwoSrc bidirectedTwoTgt
    rw [directedMaxDegree_bidirectedTwo] at h; norm_num at h; exact h
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hxx : x ⬝ᵥ x = 2 := by simp [dotProduct, Fin.sum_univ_two, x]; norm_num
  have hquad : x ⬝ᵥ (directedLapMatrix ℝ bidirectedTwoSrc bidirectedTwoTgt *ᵥ x) = 8 := by
    rw [dotProduct_directedLapMatrix_mulVec_eq_sum_sq, Fin.sum_univ_two]; simp [x]; norm_num
  have hray := dotProduct_directedLapMatrix_mulVec_le_maxEigenvalue
    bidirectedTwoSrc bidirectedTwoTgt x
  rw [hquad, hxx] at hray
  have heq : directedMaxLapEigenvalue bidirectedTwoSrc bidirectedTwoTgt = 4 := by linarith
  refine ⟨heq, ?_⟩; rw [heq, directedMaxDegree_bidirectedTwo]; norm_num

/-- **Sharpness of `l2_opNorm_directedIncMatrix_le`.** On the loopless bidirected $2$-vertex
multigraph, $\|A\|_{2 \to 2} = 2 = \sqrt{2 d_{\max}}$. -/
theorem l2_opNorm_directedIncMatrix_bidirectedTwo :
    ‖directedIncMatrix ℝ bidirectedTwoSrc bidirectedTwoTgt‖ = 2 := by
  rw [l2_opNorm_directedIncMatrix_eq_sqrt, directedMaxLapEigenvalue_bidirectedTwo.1,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

/-- **Sharpness of looplessness in `directedLapMatrix_apply_self`.** On `Fin 2` with a single
self-loop at `0`, `(A Aᵀ)_{0, 0} = 0 ≠ 2 = d(0)`. -/
theorem directedLapMatrix_selfLoopTwo_ne_directedDegree :
    let src : Fin 1 → Fin 2 := fun _ ↦ 0
    let tgt : Fin 1 → Fin 2 := fun _ ↦ 0
    directedLapMatrix ℝ src tgt 0 0 ≠ (directedDegree src tgt 0 : ℝ) := by
  intro src tgt
  have hlap : directedLapMatrix ℝ src tgt 0 0 = 0 := by simp [directedLapMatrix_apply, src, tgt]
  have hdeg : directedDegree src tgt 0 = 2 := by decide
  rw [hlap, hdeg]; norm_num

/-- Source map of the directed $3$-cycle (`0 → 1 → 2 → 0`) on `Fin 3`. -/
def cycleThreeSrc (e : Fin 3) : Fin 3 := e

theorem cycleThreeSrc_def : cycleThreeSrc = fun e : Fin 3 ↦ e := rfl

@[simp, grind =] theorem cycleThreeSrc_apply (e : Fin 3) : cycleThreeSrc e = e := rfl

/-- Target map of the directed $3$-cycle (`0 → 1 → 2 → 0`) on `Fin 3`. -/
def cycleThreeTgt (e : Fin 3) : Fin 3 := e + 1

theorem cycleThreeTgt_def : cycleThreeTgt = fun e : Fin 3 ↦ e + 1 := rfl

@[simp, grind =] theorem cycleThreeTgt_apply (e : Fin 3) : cycleThreeTgt e = e + 1 := rfl

/-- The directed $3$-cycle `(cycleThreeSrc, cycleThreeTgt)` is loopless. -/
theorem cycleThree_loopless : ∀ e : Fin 3, cycleThreeSrc e ≠ cycleThreeTgt e := by decide

/-- Strong connectivity of the directed $3$-cycle: every ordered pair of vertices in `Fin 3` is
connected by a directed path in `DirectedEdgeQuiver cycleThreeSrc cycleThreeTgt`. -/
theorem cycleThree_stronglyConnected (u v : Fin 3) :
    Nonempty (@Quiver.Path (Fin 3) (DirectedEdgeQuiver cycleThreeSrc cycleThreeTgt) u v) := by
  let _ : Quiver (Fin 3) := DirectedEdgeQuiver cycleThreeSrc cycleThreeTgt
  let e01 : (0 : Fin 3) ⟶ 1 := ⟨0, rfl, rfl⟩
  let e12 : (1 : Fin 3) ⟶ 2 := ⟨1, rfl, rfl⟩
  let e20 : (2 : Fin 3) ⟶ 0 := ⟨2, rfl, rfl⟩
  fin_cases u <;> fin_cases v
  exacts [⟨.nil⟩, ⟨e01.toPath⟩, ⟨e01.toPath.cons e12⟩,
    ⟨e12.toPath.cons e20⟩, ⟨.nil⟩, ⟨e12.toPath⟩,
    ⟨e20.toPath⟩, ⟨e20.toPath.cons e01⟩, ⟨.nil⟩]

/-- Canonical $2$-edge directed path `0 → 1 → 2` in the directed $3$-cycle. -/
def cycleThreePath02 :
    @Quiver.Path (Fin 3) (DirectedEdgeQuiver cycleThreeSrc cycleThreeTgt) 0 2 :=
  @Quiver.Path.cons (Fin 3) (DirectedEdgeQuiver cycleThreeSrc cycleThreeTgt) 0 1 2
    (@Quiver.Hom.toPath (Fin 3) (DirectedEdgeQuiver cycleThreeSrc cycleThreeTgt) 0 1 ⟨0, rfl, rfl⟩)
    ⟨1, rfl, rfl⟩

theorem cycleThreePath02_def : cycleThreePath02 =
    @Quiver.Path.cons (Fin 3) (DirectedEdgeQuiver cycleThreeSrc cycleThreeTgt) 0 1 2
      (@Quiver.Hom.toPath (Fin 3) (DirectedEdgeQuiver cycleThreeSrc cycleThreeTgt) 0 1
        ⟨0, rfl, rfl⟩)
      ⟨1, rfl, rfl⟩ := rfl

/-- Unit net outflow `-(A f) 0 = 1` at the source of `cycleThreePath02`. -/
theorem neg_directedIncMatrix_mulVec_unitPathFlow_cycleThree_zero :
    -(directedIncMatrix ℝ cycleThreeSrc cycleThreeTgt *ᵥ
        unitPathFlow cycleThreeSrc cycleThreeTgt cycleThreePath02) 0 = 1 :=
  neg_directedIncMatrix_mulVec_unitPathFlow_source cycleThreeSrc cycleThreeTgt cycleThreePath02
    (by decide)

/-- Flow conservation `(A f) 1 = 0` at the intermediate vertex `1` of `cycleThreePath02`. -/
theorem directedIncMatrix_mulVec_unitPathFlow_cycleThree_one :
    (directedIncMatrix ℝ cycleThreeSrc cycleThreeTgt *ᵥ
      unitPathFlow cycleThreeSrc cycleThreeTgt cycleThreePath02) 1 = 0 := by
  rw [directedIncMatrix_mulVec_unitPathFlow]; norm_num

/-- Unit net inflow `(A f) 2 = 1` at the target of `cycleThreePath02`. -/
theorem directedIncMatrix_mulVec_unitPathFlow_cycleThree_two :
    (directedIncMatrix ℝ cycleThreeSrc cycleThreeTgt *ᵥ
      unitPathFlow cycleThreeSrc cycleThreeTgt cycleThreePath02) 2 = 1 :=
  directedIncMatrix_mulVec_unitPathFlow_target cycleThreeSrc cycleThreeTgt cycleThreePath02
    (by decide)

end Witnesses

end DirectedGraph
