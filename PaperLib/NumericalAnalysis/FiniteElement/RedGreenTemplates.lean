module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Three-Dimensional Red–Green Simplicial Refinement Templates and Ancestor Trees

Geometric, algebraic, combinatorial, and hierarchical foundations for adaptive 3D red–green
tetrahedral mesh refinement in `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* Templates: `PaperLib.FiniteElement.edgeMidpoint`, `PaperLib.FiniteElement.OctaDiagonal`,
  `PaperLib.FiniteElement.octaDiagonalDist`, `PaperLib.FiniteElement.shortestOctaDiagonal`,
  `PaperLib.FiniteElement.redEdgePair`, `PaperLib.FiniteElement.redChild`,
  `PaperLib.FiniteElement.greenEdgeChild`, `PaperLib.FiniteElement.greenFaceChild`.
* Geometry: `PaperLib.FiniteElement.tetraEdgeMatrix`,
  `PaperLib.FiniteElement.affineIndependent_iff_det_tetraEdgeMatrix_ne_zero`,
  `PaperLib.FiniteElement.abs_det_tetraEdgeMatrix_redChild`,
  `PaperLib.FiniteElement.iUnion_convexHull_redChild`,
  `PaperLib.FiniteElement.abs_det_tetraEdgeMatrix_greenEdgeChild`,
  `PaperLib.FiniteElement.iUnion_convexHull_greenEdgeChild`,
  `PaperLib.FiniteElement.abs_det_tetraEdgeMatrix_greenFaceChild`,
  `PaperLib.FiniteElement.iUnion_convexHull_greenFaceChild`.
* Euler characteristic: `PaperLib.FiniteElement.SimplicialCounts3D`,
  `PaperLib.FiniteElement.simplicialCounts`, `PaperLib.FiniteElement.RedVertex`,
  `PaperLib.FiniteElement.redSubdivisionCells`, `PaperLib.FiniteElement.RedGreenTransition`,
  `PaperLib.FiniteElement.applyTransition`, `PaperLib.FiniteElement.applyTransitions`,
  `PaperLib.FiniteElement.eulerChar3D_applyTransitions`.
* Refinement trees: `PaperLib.FiniteElement.RefinementTree`,
  `PaperLib.FiniteElement.IsRedGreenTree`, `PaperLib.FiniteElement.RedGreenStep`,
  `PaperLib.FiniteElement.exists_height_le_one_ancestor_of_redGreenStep`,
  `PaperLib.FiniteElement.IsHullCovered`,
  `PaperLib.FiniteElement.exists_coarse_leaf_of_redGreenStep`,
  `PaperLib.FiniteElement.redTreeNode`, `PaperLib.FiniteElement.greenEdgeTreeNode`,
  `PaperLib.FiniteElement.greenFaceTreeNode`.

## References

* Jürgen Bey, *Tetrahedral grid refinement*, Computing 55 (1995), 355–378,
  `doi:10.1007/bf02238487`.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2007, `doi:10.1007/978-0-387-75934-0`.
-/

public section

namespace PaperLib.FiniteElement

open Set

/-! ### 1. Geometric Red and Green Simplicial Refinement Templates -/

section Templates

/-- Midpoint `(1 / 2 : ℝ) • (P a + P b)` of the edge joining vertices `P a` and `P b`. -/
noncomputable def edgeMidpoint (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (a b : Fin 4) :
    EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (P a + P b)

/-- Definitional formula for `edgeMidpoint`. -/
theorem edgeMidpoint_def (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (a b : Fin 4) :
    edgeMidpoint P a b = (1 / 2 : ℝ) • (P a + P b) := by rfl

/-- Edge midpoint is symmetric in its endpoint indices. -/
theorem edgeMidpoint_comm (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (a b : Fin 4) :
    edgeMidpoint P a b = edgeMidpoint P b a := by simp [edgeMidpoint_def, add_comm]

/-- Edge midpoint of a vertex with itself is that vertex. -/
@[simp, grind =] theorem edgeMidpoint_self (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (a : Fin 4) :
    edgeMidpoint P a a = P a := by rw [edgeMidpoint_def, ← two_smul ℝ (P a), smul_smul]; norm_num
/-- Precomposing vertex coordinates by an index map commutes with `edgeMidpoint`. -/
@[simp, grind =] theorem edgeMidpoint_comp (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (f : Fin 4 → Fin 4) (a b : Fin 4) :
    edgeMidpoint (P ∘ f) a b = edgeMidpoint P (f a) (f b) := by rfl
/-- Every edge midpoint lies in `convexHull ℝ (Set.range P)`. -/
theorem edgeMidpoint_mem_convexHull (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (a b : Fin 4) :
    edgeMidpoint P a b ∈ convexHull ℝ (Set.range P) := by
  rw [edgeMidpoint_def, smul_add]
  exact convex_convexHull ℝ (Set.range P) (subset_convexHull ℝ _ ⟨a, rfl⟩)
    (subset_convexHull ℝ _ ⟨b, rfl⟩) (by norm_num) (by norm_num) (by norm_num)

/-- The three opposite-midpoint diagonals of the central octahedron inside a red-refined
tetrahedron: `(P_{02}, P_{13})`, `(P_{03}, P_{12})`, and `(P_{01}, P_{23})`. -/
inductive OctaDiagonal
  /-- Diagonal joining midpoints `P_{02}` and `P_{13}`. -/ | diag02_13
  /-- Diagonal joining midpoints `P_{03}` and `P_{12}`. -/ | diag03_12
  /-- Diagonal joining midpoints `P_{01}` and `P_{23}`. -/ | diag01_23
  deriving DecidableEq, Repr
/-- `OctaDiagonal` has at least two distinct choices (`diag02_13 ≠ diag03_12`). -/
@[expose]
instance instNontrivialOctaDiagonal : Nontrivial OctaDiagonal := ⟨⟨.diag02_13, .diag03_12, nofun⟩⟩
/-- Finite equivalence identifying `OctaDiagonal` with `Fin 3`. -/
@[expose] def octaDiagonalEquivFinThree : OctaDiagonal ≃ Fin 3 where
  toFun | .diag02_13 => 0 | .diag03_12 => 1 | .diag01_23 => 2
  invFun i := match i.val with | 0 => .diag02_13 | 1 => .diag03_12 | _ => .diag01_23
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- Finite enumeration of the three central-octahedron diagonals. -/
instance instFintypeOctaDiagonal : Fintype OctaDiagonal := .ofEquiv _ octaDiagonalEquivFinThree.symm

/-- Euclidean length of an opposite-midpoint diagonal `d` of the central octahedron of `P`. -/
@[expose]
noncomputable def octaDiagonalDist (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) : OctaDiagonal → ℝ
  | .diag02_13 => dist (edgeMidpoint P 0 2) (edgeMidpoint P 1 3)
  | .diag03_12 => dist (edgeMidpoint P 0 3) (edgeMidpoint P 1 2)
  | .diag01_23 => dist (edgeMidpoint P 0 1) (edgeMidpoint P 2 3)
@[simp, grind =] theorem octaDiagonalDist_diag02_13 (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    octaDiagonalDist P .diag02_13 = dist (edgeMidpoint P 0 2) (edgeMidpoint P 1 3) := rfl
@[simp, grind =] theorem octaDiagonalDist_diag03_12 (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    octaDiagonalDist P .diag03_12 = dist (edgeMidpoint P 0 3) (edgeMidpoint P 1 2) := rfl
@[simp, grind =] theorem octaDiagonalDist_diag01_23 (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    octaDiagonalDist P .diag01_23 = dist (edgeMidpoint P 0 1) (edgeMidpoint P 2 3) := rfl
/-- Diagonal length is nonnegative. -/
theorem octaDiagonalDist_nonneg (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (d : OctaDiagonal) :
    0 ≤ octaDiagonalDist P d := by cases d <;> exact dist_nonneg

private lemma edgeMidpoint_ne_opposite_of_affineIndependent
    {P : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hP : AffineIndependent ℝ P)
    {a b c d : Fin 4} (hac : a ≠ c) (had : a ≠ d) :
    edgeMidpoint P a b ≠ edgeMidpoint P c d := by
  intro heq
  let w : Fin 4 → ℝ := fun x ↦ (if x = a then 1 else 0) + (if x = b then 1 else 0) -
    (if x = c then 1 else 0) - (if x = d then 1 else 0)
  have hw0 : ∑ x : Fin 4, w x = 0 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  have hwv : Finset.univ.weightedVSub P w = 0 := by
    rw [Finset.univ.weightedVSub_eq_linear_combination hw0]; ext k
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z k) heq
    simp only [edgeMidpoint_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hk
    simp only [w, sub_smul, add_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.sub_apply,
      PiLp.add_apply, PiLp.zero_apply]
    linarith
  have ha0 : w a = 0 := (affineIndependent_iff_of_fintype ℝ P).mp hP w hw0 hwv a
  simp only [w, ↓reduceIte, hac, had] at ha0; split_ifs at ha0 <;> norm_num at ha0

/-- For an affinely independent tetrahedron, every octahedral diagonal has positive length. -/
theorem octaDiagonalDist_pos_of_affineIndependent {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hP : AffineIndependent ℝ P) (d : OctaDiagonal) : 0 < octaDiagonalDist P d := by
  cases d <;> exact dist_pos.mpr
    (edgeMidpoint_ne_opposite_of_affineIndependent hP (by decide) (by decide))

/-- Shortest-diagonal selector on `OctaDiagonal` minimizing `octaDiagonalDist P`. -/
noncomputable def shortestOctaDiagonal (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) : OctaDiagonal :=
  let d02 := octaDiagonalDist P .diag02_13; let d03 := octaDiagonalDist P .diag03_12
  let d01 := octaDiagonalDist P .diag01_23
  if d02 ≤ d03 then (if d02 ≤ d01 then .diag02_13 else .diag01_23)
  else (if d03 ≤ d01 then .diag03_12 else .diag01_23)

/-- Definitional formula for `shortestOctaDiagonal`. -/
theorem shortestOctaDiagonal_def (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    shortestOctaDiagonal P =
      let d02 := octaDiagonalDist P .diag02_13; let d03 := octaDiagonalDist P .diag03_12
      let d01 := octaDiagonalDist P .diag01_23
      if d02 ≤ d03 then (if d02 ≤ d01 then .diag02_13 else .diag01_23)
      else (if d03 ≤ d01 then .diag03_12 else .diag01_23) := by rfl

/-- The shortest-diagonal choice minimizes Euclidean diagonal length over all `d : OctaDiagonal`. -/
theorem octaDiagonalDist_shortestOctaDiagonal_le (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (d : OctaDiagonal) :
    octaDiagonalDist P (shortestOctaDiagonal P) ≤ octaDiagonalDist P d := by
  rw [shortestOctaDiagonal_def]; cases d <;> dsimp only <;> split_ifs <;> linarith

/-- Combinatorial endpoint pair `(a, b)` for vertex `v : Fin 4` of child `m : Fin 8` in the red
subdivision with octahedral diagonal `d`. -/
@[expose] def redEdgePair (d : OctaDiagonal) (m : Fin 8) (v : Fin 4) : Fin 4 × Fin 4 :=
  match m.val with
  | 0 => ![(0, 0), (0, 1), (0, 2), (0, 3)] v | 1 => ![(0, 1), (1, 1), (1, 2), (1, 3)] v
  | 2 => ![(0, 2), (1, 2), (2, 2), (2, 3)] v | 3 => ![(0, 3), (1, 3), (2, 3), (3, 3)] v
  | 4 => match d with
    | .diag02_13 => ![(0, 2), (1, 3), (0, 1), (1, 2)] v
    | .diag03_12 => ![(0, 3), (1, 2), (0, 1), (1, 3)] v
    | .diag01_23 => ![(0, 1), (2, 3), (0, 2), (1, 2)] v
  | 5 => match d with
    | .diag02_13 => ![(0, 2), (1, 3), (1, 2), (2, 3)] v
    | .diag03_12 => ![(0, 3), (1, 2), (1, 3), (2, 3)] v
    | .diag01_23 => ![(0, 1), (2, 3), (1, 2), (1, 3)] v
  | 6 => match d with
    | .diag02_13 => ![(0, 2), (1, 3), (2, 3), (0, 3)] v
    | .diag03_12 => ![(0, 3), (1, 2), (2, 3), (0, 2)] v
    | .diag01_23 => ![(0, 1), (2, 3), (1, 3), (0, 3)] v
  | _ => match d with
    | .diag02_13 => ![(0, 2), (1, 3), (0, 3), (0, 1)] v
    | .diag03_12 => ![(0, 3), (1, 2), (0, 2), (0, 1)] v
    | .diag01_23 => ![(0, 1), (2, 3), (0, 3), (0, 2)] v

/-- The 8 child tetrahedra of the red refinement `redChild P d` (`0..3` corners, `4..7`
octahedral children sharing diagonal `d`). -/
noncomputable def redChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (d : OctaDiagonal)
    (m : Fin 8) (v : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  let p := redEdgePair d m v; if p.1 = p.2 then P p.1 else edgeMidpoint P p.1 p.2

/-- Definitional formula for `redChild`. -/
theorem redChild_def (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (d : OctaDiagonal)
    (m : Fin 8) (v : Fin 4) : redChild P d m v =
      let p := redEdgePair d m v; if p.1 = p.2 then P p.1 else edgeMidpoint P p.1 p.2 := by rfl

/-- Uniform midpoint expression for every vertex of `redChild P d m`. -/
theorem redChild_eq_edgeMidpoint (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (d : OctaDiagonal)
    (m : Fin 8) (v : Fin 4) :
    redChild P d m v = edgeMidpoint P (redEdgePair d m v).1 (redEdgePair d m v).2 := by
  rw [redChild_def]; dsimp only; split_ifs with h; exacts [by rw [h, edgeMidpoint_self], rfl]

/-- Corner similarity: each corner child `Fin.castAdd 4 a` (`0..3`) equals
`(1 / 2 : ℝ) • P a + (1 / 2 : ℝ) • P v`. -/
theorem redChild_corner_eq (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (d : OctaDiagonal)
    (a v : Fin 4) : redChild P d (Fin.castAdd 4 a) v = (1 / 2 : ℝ) • P a + (1 / 2 : ℝ) • P v := by
  fin_cases a <;> fin_cases v <;>
    (ext c; simp [redChild_eq_edgeMidpoint, redEdgePair, edgeMidpoint_def])
  all_goals ring

/-- The 2 child tetrahedra of the green edge template bisecting edge `P a P b`. -/
noncomputable def greenEdgeChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (a b : Fin 4)
    (m : Fin 2) : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  match m.val with
  | 0 => Function.update P a (edgeMidpoint P a b) | _ => Function.update P b (edgeMidpoint P a b)
/-- Definitional formula for `greenEdgeChild`. -/
theorem greenEdgeChild_def (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (a b : Fin 4) (m : Fin 2) :
    greenEdgeChild P a b m = match m.val with
      | 0 => Function.update P a (edgeMidpoint P a b)
      | _ => Function.update P b (edgeMidpoint P a b) := by rfl
@[simp, grind =] theorem greenEdgeChild_zero (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (a b : Fin 4) :
    greenEdgeChild P a b 0 = Function.update P a (edgeMidpoint P a b) := by rfl
@[simp, grind =] theorem greenEdgeChild_one (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (a b : Fin 4) :
    greenEdgeChild P a b 1 = Function.update P b (edgeMidpoint P a b) := by rfl

/-- The 4 child tetrahedra of the green face template opposite apex `P r`, connecting `P r` to the
four medial sub-triangles of face `(P i, P j, P k)`. -/
noncomputable def greenFaceChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (r : Fin 4)
    (m : Fin 4) (v : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  let i := r.succAbove 0; let j := r.succAbove 1; let k := r.succAbove 2
  match m.val with
  | 0 => ![P r, P i, edgeMidpoint P i j, edgeMidpoint P i k] v
  | 1 => ![P r, edgeMidpoint P i j, P j, edgeMidpoint P j k] v
  | 2 => ![P r, edgeMidpoint P i k, edgeMidpoint P j k, P k] v
  | _ => ![P r, edgeMidpoint P i j, edgeMidpoint P j k, edgeMidpoint P i k] v

/-- Definitional formula for `greenFaceChild`. -/
theorem greenFaceChild_def (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (r : Fin 4)
    (m : Fin 4) (v : Fin 4) :
    greenFaceChild P r m v =
      let i := r.succAbove 0; let j := r.succAbove 1; let k := r.succAbove 2
      match m.val with
      | 0 => ![P r, P i, edgeMidpoint P i j, edgeMidpoint P i k] v
      | 1 => ![P r, edgeMidpoint P i j, P j, edgeMidpoint P j k] v
      | 2 => ![P r, edgeMidpoint P i k, edgeMidpoint P j k, P k] v
      | _ => ![P r, edgeMidpoint P i j, edgeMidpoint P j k, edgeMidpoint P i k] v := by rfl

end Templates

/-! ### 2. Affine Independence, Determinant Partition, and Convex-Hull Covering -/

section GeometricProperties

/-- The `3 × 3` edge matrix of `P`, with `i`-th row `P i.succ - P 0`. -/
noncomputable def tetraEdgeMatrix (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i c ↦ (P i.succ - P 0) c
/-- Definitional formula for `tetraEdgeMatrix`. -/
theorem tetraEdgeMatrix_def (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    tetraEdgeMatrix P = Matrix.of fun i c ↦ (P i.succ - P 0) c := by rfl
@[simp, grind =] theorem tetraEdgeMatrix_apply (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (i c : Fin 3) : tetraEdgeMatrix P i c = (P i.succ - P 0) c := by rfl

/-- A tetrahedron `P` is affinely independent iff `(tetraEdgeMatrix P).det ≠ 0`. -/
theorem affineIndependent_iff_det_tetraEdgeMatrix_ne_zero
    (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    AffineIndependent ℝ P ↔ (tetraEdgeMatrix P).det ≠ 0 := by
  let e : Fin 3 ≃ {x : Fin 4 // x ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, invFun := fun x ↦ x.1.pred x.2
      left_inv := fun i ↦ Fin.pred_succ i, right_inv := fun x ↦ Subtype.ext (Fin.succ_pred _ x.2) }
  rw [affineIndependent_iff_linearIndependent_vsub ℝ P 0]
  have h1 : LinearIndependent ℝ (fun x : {x : Fin 4 // x ≠ 0} ↦ P x.1 - P 0) ↔
      LinearIndependent ℝ (fun i : Fin 3 ↦ P i.succ - P 0) :=
    ⟨fun h ↦ h.comp e e.injective, fun h ↦ by
      have h' : (fun x : {x : Fin 4 // x ≠ 0} ↦ P x.1 - P 0) =
          (fun i : Fin 3 ↦ P i.succ - P 0) ∘ e.symm := by ext x; simp [e]
      rw [h']; exact h.comp e.symm e.symm.injective⟩
  have h2 : LinearIndependent ℝ (fun i : Fin 3 ↦ P i.succ - P 0) ↔
      LinearIndependent ℝ (tetraEdgeMatrix P).row :=
    (LinearMap.linearIndependent_iff (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap
      (LinearEquiv.ker _)).symm
  simpa [vsub_eq_sub] using
    h1.trans (h2.trans (Matrix.linearIndependent_row_iff.trans Matrix.nonsingular_iff_det_ne_zero))

private noncomputable def barycentricEdgeMatrix (C : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ C i.succ j.succ - C 0 j.succ

private lemma tetraEdgeMatrix_eq_barycentricEdgeMatrix_mul
    {C : Matrix (Fin 4) (Fin 4) ℝ} {P Q : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hrow : ∀ v, ∑ a, C v a = 1) (hQ : ∀ v, Q v = ∑ a, C v a • P a) :
    tetraEdgeMatrix Q = barycentricEdgeMatrix C * tetraEdgeMatrix P := by
  ext i c; rw [tetraEdgeMatrix_apply, Matrix.mul_apply]
  have hdiff : (Q i.succ - Q 0) c = ∑ a : Fin 4, (C i.succ a - C 0 a) * P a c := by
    simp only [hQ, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, ← Finset.sum_sub_distrib, sub_mul]
  have hzero : ∑ a : Fin 4, (C i.succ a - C 0 a) = 0 := by
    rw [Finset.sum_sub_distrib, hrow i.succ, hrow 0, sub_self]
  rw [hdiff]
  calc ∑ a : Fin 4, (C i.succ a - C 0 a) * P a c
      = ∑ a : Fin 4, (C i.succ a - C 0 a) * (P a c - P 0 c) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero]
    _ = ∑ j : Fin 3, (C i.succ j.succ - C 0 j.succ) * (P j.succ - P 0) c := by
        rw [Fin.sum_univ_succ]; simp

private lemma barycentricEdgeMatrix_mul {C D : Matrix (Fin 4) (Fin 4) ℝ}
    (hD : ∀ v, ∑ a, D v a = 1) :
    barycentricEdgeMatrix (D * C) = barycentricEdgeMatrix D * barycentricEdgeMatrix C := by
  ext i k; simp only [barycentricEdgeMatrix, Matrix.of_apply, Matrix.mul_apply]
  have hzero : ∑ b : Fin 4, (D i.succ b - D 0 b) = 0 := by
    rw [Finset.sum_sub_distrib, hD i.succ, hD 0, sub_self]
  calc ∑ b : Fin 4, D i.succ b * C b k.succ - ∑ b : Fin 4, D 0 b * C b k.succ
      = ∑ b : Fin 4, (D i.succ b - D 0 b) * C b k.succ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ b : Fin 4, (D i.succ b - D 0 b) * (C b k.succ - C 0 k.succ) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero]
    _ = ∑ j : Fin 3, (D i.succ j.succ - D 0 j.succ) * (C j.succ k.succ - C 0 k.succ) := by
        rw [Fin.sum_univ_succ]; simp

private noncomputable def permMatrix4 (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun v a ↦ if a = σ v then 1 else 0

private def permIntEdgeMatrix (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    (if j.succ = σ i.succ then (1 : ℤ) else 0) - (if j.succ = σ 0 then 1 else 0)

private lemma det_map_int_cast (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
  simpa using ((Int.castRingHom ℝ).map_det M).symm

private lemma abs_det_tetraEdgeMatrix_comp_perm (σ : Equiv.Perm (Fin 4))
    (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    |(tetraEdgeMatrix (P ∘ σ)).det| = |(tetraEdgeMatrix P).det| := by
  have hrow : ∀ τ : Equiv.Perm (Fin 4), ∀ v, ∑ a, permMatrix4 τ v a = 1 :=
    fun τ v ↦ by simp [permMatrix4]
  have hP : ∀ v, (P ∘ σ) v = ∑ a, permMatrix4 σ v a • P a := fun v ↦ by simp [permMatrix4]
  have hmul : permMatrix4 σ⁻¹ * permMatrix4 σ = 1 := by
    ext v a; simp only [Matrix.mul_apply, permMatrix4, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ⁻¹ v)]
    · by_cases ha : a = v <;> simp [ha, show (v = a) ↔ (a = v) from eq_comm]
    · intro b _ hb; have hb' : b ≠ σ.symm v := hb; simp [hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hId : barycentricEdgeMatrix (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
    ext i j; have hne : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp [barycentricEdgeMatrix, Matrix.one_apply, hne]
  have hdet1 : (barycentricEdgeMatrix (permMatrix4 σ⁻¹)).det *
      (barycentricEdgeMatrix (permMatrix4 σ)).det = 1 := by
    rw [← Matrix.det_mul, ← barycentricEdgeMatrix_mul (hrow σ⁻¹), hmul, hId, Matrix.det_one]
  have hcast : ∀ τ : Equiv.Perm (Fin 4),
      barycentricEdgeMatrix (permMatrix4 τ) = (permIntEdgeMatrix τ).map Int.cast := fun τ ↦ by
    ext i j; simp only [barycentricEdgeMatrix, permMatrix4, permIntEdgeMatrix, Matrix.map_apply,
      Matrix.of_apply, Int.cast_sub]; split_ifs <;> simp
  have hdetInt : (permIntEdgeMatrix σ⁻¹).det * (permIntEdgeMatrix σ).det = 1 := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul, Int.cast_one, ← det_map_int_cast, ← det_map_int_cast, ← hcast σ⁻¹,
      ← hcast σ]
    exact hdet1
  have habs : |((permIntEdgeMatrix σ).det : ℝ)| = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact hdetInt) with h | h <;>
      simp [h]
  rw [tetraEdgeMatrix_eq_barycentricEdgeMatrix_mul (hrow σ) hP, Matrix.det_mul, abs_mul, hcast σ,
    det_map_int_cast, habs, one_mul]

private lemma range_comp_equiv {α β : Type*} (P : α → β) (σ : Equiv.Perm α) :
    Set.range (P ∘ σ) = Set.range P := by
  rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]

private lemma range_eq_of_perm4 {E : Type*} {P Q : Fin 4 → E} (e : Equiv.Perm (Fin 4))
    (h : ∀ v, P (e v) = Q v) : Set.range P = Set.range Q := by
  rw [← range_comp_equiv P e]; exact congrArg Set.range (funext h)

private lemma edgeMidpoint_eq_of_sym2 {P : Fin 4 → EuclideanSpace ℝ (Fin 3)} {a b c d : Fin 4}
    (h : s(a, b) = s(c, d)) : edgeMidpoint P a b = edgeMidpoint P c d := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact edgeMidpoint_comm P _ _

private lemma mem_convexHull_range_fin_four {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ convexHull ℝ (Set.range P) ↔
      ∃ w : Fin 4 → ℝ, (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧ ∑ a, w a • P a = x := by
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw₀, hw₁, rfl⟩
    refine ⟨(s : Set (Fin 4)).indicator w, fun a ↦ ?_, ?_, ?_⟩
    · by_cases ha : a ∈ s <;> simp [Set.indicator, ha, hw₀]
    · rwa [Finset.sum_indicator_subset w s.subset_univ]
    · rw [← Finset.affineCombination_eq_linear_combination Finset.univ P _
        (by rwa [Finset.sum_indicator_subset w s.subset_univ]),
        ← Finset.affineCombination_indicator_subset w P s.subset_univ]
  · rintro ⟨w, hw₀, hw₁, rfl⟩
    exact ⟨Finset.univ, w, fun a _ ↦ hw₀ a, hw₁,
      Finset.affineCombination_eq_linear_combination Finset.univ P w hw₁⟩

private lemma convexHull_subset_of_barycentric {P Q : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hQ : ∀ v, Q v ∈ convexHull ℝ (Set.range P)) :
    convexHull ℝ (Set.range Q) ⊆ convexHull ℝ (Set.range P) :=
  convexHull_min (Set.range_subset_iff.mpr hQ) (convex_convexHull ℝ (Set.range P))

/-- Every red child has convex hull contained in `convexHull ℝ (Set.range P)`. -/
theorem convexHull_redChild_subset (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (d : OctaDiagonal) (m : Fin 8) :
    convexHull ℝ (Set.range (redChild P d m)) ⊆ convexHull ℝ (Set.range P) :=
  convexHull_subset_of_barycentric fun v ↦ by
    rw [redChild_eq_edgeMidpoint]; exact edgeMidpoint_mem_convexHull P _ _

private noncomputable def redOctaMatrix02 (m : Fin 8) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun v a ↦
    let p := redEdgePair .diag02_13 m v
    (if a = p.1 then (1 / 2 : ℝ) else 0) + (if a = p.2 then (1 / 2 : ℝ) else 0)

private lemma det_tetraEdgeMatrix_redChild_diag02 (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (m : Fin 8) :
    (tetraEdgeMatrix (redChild P .diag02_13 m)).det = (1 / 8 : ℝ) * (tetraEdgeMatrix P).det := by
  by_cases hm : m.val < 4
  · have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    have hmat : tetraEdgeMatrix (redChild P .diag02_13 m) =
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * tetraEdgeMatrix P := by
      ext i c
      rcases hm4 with rfl | rfl | rfl | rfl <;> fin_cases i <;>
        (simp [tetraEdgeMatrix_apply, redChild_eq_edgeMidpoint, redEdgePair, edgeMidpoint_def,
          Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]; ring)
    rw [hmat, Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num
  · have hm4 : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    have hrow : ∀ v, ∑ a, redOctaMatrix02 m v a = 1 := fun v ↦ by
      simp [redOctaMatrix02, Finset.sum_add_distrib]; norm_num
    have hQ : ∀ v, redChild P .diag02_13 m v = ∑ a, redOctaMatrix02 m v a • P a := fun v ↦ by
      rw [redChild_eq_edgeMidpoint, edgeMidpoint_def]
      simp [redOctaMatrix02, add_smul, Finset.sum_add_distrib, smul_add]
    rw [tetraEdgeMatrix_eq_barycentricEdgeMatrix_mul hrow hQ, Matrix.det_mul]
    have hdet : (barycentricEdgeMatrix (redOctaMatrix02 m)).det = 1 / 8 := by
      rcases hm4 with rfl | rfl | rfl | rfl <;>
        (rw [Matrix.det_fin_three]; simp [barycentricEdgeMatrix, redOctaMatrix02, redEdgePair];
         norm_num)
    rw [hdet]

private lemma redChild_diag_eq_swap {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (d : OctaDiagonal) (σ : Equiv.Perm (Fin 4)) (m : Fin 8)
    (h : ∀ v, s((redEdgePair d m v).1, (redEdgePair d m v).2) =
      s(σ (redEdgePair .diag02_13 m v).1, σ (redEdgePair .diag02_13 m v).2)) :
    redChild P d m = redChild (P ∘ σ) .diag02_13 m := by
  ext1 v; rw [redChild_eq_edgeMidpoint, redChild_eq_edgeMidpoint, edgeMidpoint_comp]
  exact edgeMidpoint_eq_of_sym2 (h v)

/-- Determinant magnitude of every red child equals `(1 / 8) * |(tetraEdgeMatrix P).det|`. -/
theorem abs_det_tetraEdgeMatrix_redChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (d : OctaDiagonal) (m : Fin 8) :
    |(tetraEdgeMatrix (redChild P d m)).det| = (1 / 8 : ℝ) * |(tetraEdgeMatrix P).det| := by
  by_cases hm : m.val < 4
  · have hsame : redChild P d m = redChild P .diag02_13 m := by
      have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> rfl
    rw [hsame, det_tetraEdgeMatrix_redChild_diag02, abs_mul, abs_of_nonneg (by norm_num)]
  · have hm4 : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    cases d
    · rw [det_tetraEdgeMatrix_redChild_diag02, abs_mul, abs_of_nonneg (by norm_num)]
    · rw [redChild_diag_eq_swap .diag03_12 (Equiv.swap 2 3) m fun v ↦ by
        rcases hm4 with rfl | rfl | rfl | rfl <;> fin_cases v <;> decide,
        det_tetraEdgeMatrix_redChild_diag02, abs_mul, abs_of_nonneg (by norm_num),
        abs_det_tetraEdgeMatrix_comp_perm]
    · rw [redChild_diag_eq_swap .diag01_23 (Equiv.swap 1 2) m fun v ↦ by
        rcases hm4 with rfl | rfl | rfl | rfl <;> fin_cases v <;> decide,
        det_tetraEdgeMatrix_redChild_diag02, abs_mul, abs_of_nonneg (by norm_num),
        abs_det_tetraEdgeMatrix_comp_perm]

/-- Jacobian determinant partition: the absolute determinants of the eight red children sum to
`|(tetraEdgeMatrix P).det|`. -/
theorem sum_abs_det_tetraEdgeMatrix_redChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (d : OctaDiagonal) :
    ∑ m : Fin 8, |(tetraEdgeMatrix (redChild P d m)).det| = |(tetraEdgeMatrix P).det| := by
  simp_rw [abs_det_tetraEdgeMatrix_redChild, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

/-- Red refinement preserves affine independence on every child tetrahedron. -/
theorem affineIndependent_redChild {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hP : AffineIndependent ℝ P) (d : OctaDiagonal) (m : Fin 8) :
    AffineIndependent ℝ (redChild P d m) := by
  rw [affineIndependent_iff_det_tetraEdgeMatrix_ne_zero] at hP ⊢
  rw [← abs_ne_zero, abs_det_tetraEdgeMatrix_redChild]
  exact mul_ne_zero (by norm_num) (abs_ne_zero.mpr hP)

private lemma mem_convexHull_vec4 {Q : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (u₀ u₁ u₂ u₃ : ℝ)
    (h₀ : 0 ≤ u₀) (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) (h₃ : 0 ≤ u₃)
    (hs : u₀ + u₁ + u₂ + u₃ = 1) (hx : u₀ • Q 0 + u₁ • Q 1 + u₂ • Q 2 + u₃ • Q 3 = x) :
    x ∈ convexHull ℝ (Set.range Q) :=
  mem_convexHull_range_fin_four.mpr ⟨![u₀, u₁, u₂, u₃],
    fun v ↦ by fin_cases v <;> assumption,
    by simpa [Fin.sum_univ_four, add_assoc] using hs,
    by simpa [Fin.sum_univ_four, add_assoc] using hx⟩

private lemma mem_convexHull_redChild_diag02_of_weights {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {w : Fin 4 → ℝ}
    (hw₀ : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1) (hx : ∑ a, w a • P a = x) :
    ∃ m : Fin 8, x ∈ convexHull ℝ (Set.range (redChild P .diag02_13 m)) := by
  have hwsum : w 0 + w 1 + w 2 + w 3 = 1 := by simpa [Fin.sum_univ_four] using hw₁
  by_cases hcorner : ∃ a : Fin 4, (1 / 2 : ℝ) ≤ w a
  · obtain ⟨a, ha⟩ := hcorner
    refine ⟨Fin.castAdd 4 a, mem_convexHull_range_fin_four.mpr ?_⟩
    let u : Fin 4 → ℝ := fun v ↦ if v = a then 2 * w a - (w 0 + w 1 + w 2 + w 3) else 2 * w v
    refine ⟨u, fun v ↦ ?_, ?_, ?_⟩
    · dsimp [u]; split_ifs; exacts [by linarith, mul_nonneg (by norm_num) (hw₀ v)]
    · fin_cases a <;> simp [u, Fin.sum_univ_four] <;> linarith
    · rw [← hx]; ext c; fin_cases a <;>
        (simp [u, Fin.sum_univ_four, redChild_eq_edgeMidpoint, redEdgePair, edgeMidpoint_def]; ring)
  · push Not at hcorner
    have hlt0 := hcorner 0; have hlt1 := hcorner 1; have hlt2 := hcorner 2; have hlt3 := hcorner 3
    have hxt : w 0 • P 0 + w 1 • P 1 + w 2 • P 2 + w 3 • P 3 = x := by
      simpa [Fin.sum_univ_four, add_assoc] using hx
    by_cases h01 : (1 / 2 : ℝ) ≤ w 0 + w 1
    · by_cases h12 : (1 / 2 : ℝ) ≤ w 1 + w 2
      · exact ⟨4, mem_convexHull_vec4 (w 0 - w 1 + w 2 + w 3) (2 * w 3) (w 0 + w 1 - w 2 - w 3)
          (w 1 + w 2 - w 0 - w 3) (by linarith) (by linarith [hw₀ 3]) (by linarith) (by linarith)
          (by linarith) (by rw [← hxt]; ext c; simp [redChild_eq_edgeMidpoint, redEdgePair,
            edgeMidpoint_def]; ring)⟩
      · exact ⟨7, mem_convexHull_vec4 (2 * w 2) (w 1 + w 2 + w 3 - w 0) (w 0 + w 3 - w 1 - w 2)
          (w 0 + w 1 - w 2 - w 3) (by linarith [hw₀ 2]) (by linarith) (by linarith) (by linarith)
          (by linarith) (by rw [← hxt]; ext c; simp [redChild_eq_edgeMidpoint, redEdgePair,
            edgeMidpoint_def]; ring)⟩
    · by_cases h12 : (1 / 2 : ℝ) ≤ w 1 + w 2
      · exact ⟨5, mem_convexHull_vec4 (2 * w 0) (w 0 + w 1 - w 2 + w 3) (w 1 + w 2 - w 0 - w 3)
          (w 2 + w 3 - w 0 - w 1) (by linarith [hw₀ 0]) (by linarith) (by linarith) (by linarith)
          (by linarith) (by rw [← hxt]; ext c; simp [redChild_eq_edgeMidpoint, redEdgePair,
            edgeMidpoint_def]; ring)⟩
      · exact ⟨6, mem_convexHull_vec4 (w 0 + w 1 + w 2 - w 3) (2 * w 1) (w 2 + w 3 - w 0 - w 1)
          (w 0 + w 3 - w 1 - w 2) (by linarith) (by linarith [hw₀ 1]) (by linarith) (by linarith)
          (by linarith) (by rw [← hxt]; ext c; simp [redChild_eq_edgeMidpoint, redEdgePair,
            edgeMidpoint_def]; ring)⟩

private lemma iUnion_convexHull_redChild_diag02 (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (⋃ m : Fin 8, convexHull ℝ (Set.range (redChild P .diag02_13 m))) =
      convexHull ℝ (Set.range P) := by
  refine Subset.antisymm (iUnion_subset fun m ↦ convexHull_redChild_subset P .diag02_13 m) ?_
  intro x hx; obtain ⟨w, hw₀, hw₁, hwx⟩ := mem_convexHull_range_fin_four.mp hx
  obtain ⟨m, hm⟩ := mem_convexHull_redChild_diag02_of_weights hw₀ hw₁ hwx
  exact mem_iUnion.mpr ⟨m, hm⟩

private lemma range_redChild_eq_of_perm {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (σ τ : Equiv.Perm (Fin 4)) (d : OctaDiagonal) (m m' : Fin 8)
    (h : ∀ v, s(σ (redEdgePair .diag02_13 m (τ v)).1, σ (redEdgePair .diag02_13 m (τ v)).2) =
      s((redEdgePair d m' v).1, (redEdgePair d m' v).2)) :
    Set.range (redChild (P ∘ σ) .diag02_13 m) = Set.range (redChild P d m') :=
  range_eq_of_perm4 τ fun v ↦ by
    rw [redChild_eq_edgeMidpoint, redChild_eq_edgeMidpoint, edgeMidpoint_comp]
    exact edgeMidpoint_eq_of_sym2 (h v)

private lemma iUnion_convexHull_redChild_of_swap (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (σ : Equiv.Perm (Fin 4)) (d : OctaDiagonal)
    (hsub : ∀ m : Fin 8, ∃ m' : Fin 8,
      Set.range (redChild (P ∘ σ) .diag02_13 m) = Set.range (redChild P d m')) :
    (⋃ m : Fin 8, convexHull ℝ (Set.range (redChild P d m))) = convexHull ℝ (Set.range P) := by
  refine Subset.antisymm (iUnion_subset fun m ↦ convexHull_redChild_subset P d m) ?_
  intro x hx
  rw [← range_comp_equiv P σ, ← iUnion_convexHull_redChild_diag02] at hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx; obtain ⟨m', hm'⟩ := hsub m
  exact mem_iUnion.mpr ⟨m', hm' ▸ hm⟩

/-- Exact convex-hull covering for the red refinement template under any diagonal choice `d`. -/
theorem iUnion_convexHull_redChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (d : OctaDiagonal) :
    (⋃ m : Fin 8, convexHull ℝ (Set.range (redChild P d m))) = convexHull ℝ (Set.range P) := by
  cases d
  · exact iUnion_convexHull_redChild_diag02 P
  · refine iUnion_convexHull_redChild_of_swap P (Equiv.swap 2 3) .diag03_12 fun m ↦
      ⟨match m.val with | 2 => 3 | 3 => 2 | _ => m, range_redChild_eq_of_perm _
        (if m.val < 4 then Equiv.swap 2 3 else 1) _ _ _ fun v ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases v <;> decide⟩
  · refine iUnion_convexHull_redChild_of_swap P (Equiv.swap 1 2) .diag01_23 fun m ↦
      ⟨match m.val with | 1 => 2 | 2 => 1 | _ => m, range_redChild_eq_of_perm _
        (if m.val < 4 then Equiv.swap 1 2 else 1) _ _ _ fun v ↦ by
        have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases v <;> decide⟩

private noncomputable def greenEdgeMatrix (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun v c ↦
    if v = a then (if c = a ∨ c = b then 1 / 2 else 0) else (if c = v then 1 else 0)

private lemma det_barycentricEdgeMatrix_greenEdge {a b : Fin 4} (hab : a ≠ b) :
    (barycentricEdgeMatrix (greenEdgeMatrix a b)).det = 1 / 2 := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab
    | (rw [Matrix.det_fin_three]; simp [barycentricEdgeMatrix, greenEdgeMatrix])
  all_goals norm_num

private lemma det_tetraEdgeMatrix_greenEdgeStep {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {a b : Fin 4} (hab : a ≠ b) :
    (tetraEdgeMatrix (Function.update P a (edgeMidpoint P a b))).det =
      (1 / 2 : ℝ) * (tetraEdgeMatrix P).det := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hrow : ∀ v, ∑ c, greenEdgeMatrix a b v c = 1 := fun v ↦ by
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | (fin_cases v <;> simp [greenEdgeMatrix, Fin.sum_univ_four])
    all_goals norm_num
  have hQ : ∀ v, Function.update P a (edgeMidpoint P a b) v = ∑ c, greenEdgeMatrix a b v c • P c :=
    fun v ↦ by
      by_cases hv : v = a
      · subst hv; rw [Function.update_self, edgeMidpoint_def, smul_add]
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hab | (ext c; simp [greenEdgeMatrix, Fin.sum_univ_four])
        all_goals ring
      · rw [Function.update_of_ne hv]; simp [greenEdgeMatrix, hv]
  rw [tetraEdgeMatrix_eq_barycentricEdgeMatrix_mul hrow hQ, Matrix.det_mul,
    det_barycentricEdgeMatrix_greenEdge hab]

/-- Determinant identity for the green edge template (`a ≠ b`). -/
theorem det_tetraEdgeMatrix_greenEdgeChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    {a b : Fin 4} (hab : a ≠ b) (m : Fin 2) :
    (tetraEdgeMatrix (greenEdgeChild P a b m)).det = (1 / 2 : ℝ) * (tetraEdgeMatrix P).det := by
  fin_cases m
  · exact det_tetraEdgeMatrix_greenEdgeStep hab
  · simpa [greenEdgeChild_one, edgeMidpoint_comm] using det_tetraEdgeMatrix_greenEdgeStep hab.symm

/-- Determinant magnitude of every green edge child equals `(1 / 2) * |(tetraEdgeMatrix P).det|`. -/
theorem abs_det_tetraEdgeMatrix_greenEdgeChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    {a b : Fin 4} (hab : a ≠ b) (m : Fin 2) :
    |(tetraEdgeMatrix (greenEdgeChild P a b m)).det| = (1 / 2 : ℝ) * |(tetraEdgeMatrix P).det| := by
  rw [det_tetraEdgeMatrix_greenEdgeChild P hab m, abs_mul, abs_of_nonneg (by norm_num)]

/-- Jacobian determinant partition for the green edge template. -/
theorem sum_abs_det_tetraEdgeMatrix_greenEdgeChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    {a b : Fin 4} (hab : a ≠ b) :
    ∑ m : Fin 2, |(tetraEdgeMatrix (greenEdgeChild P a b m)).det| = |(tetraEdgeMatrix P).det| := by
  simp_rw [abs_det_tetraEdgeMatrix_greenEdgeChild P hab, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

/-- Green edge refinement preserves affine independence on both children (`a ≠ b`). -/
theorem affineIndependent_greenEdgeChild {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hP : AffineIndependent ℝ P) {a b : Fin 4} (hab : a ≠ b) (m : Fin 2) :
    AffineIndependent ℝ (greenEdgeChild P a b m) := by
  rw [affineIndependent_iff_det_tetraEdgeMatrix_ne_zero] at hP ⊢
  rw [det_tetraEdgeMatrix_greenEdgeChild P hab m]; exact mul_ne_zero (by norm_num) hP

/-- Each green edge-template child has convex hull contained in `convexHull ℝ (Set.range P)`. -/
theorem convexHull_greenEdgeChild_subset (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 4) (m : Fin 2) :
    convexHull ℝ (Set.range (greenEdgeChild P a b m)) ⊆ convexHull ℝ (Set.range P) := by
  refine convexHull_subset_of_barycentric fun v ↦ ?_
  have hm : m = 0 ∨ m = 1 := by omega
  rcases hm with rfl | rfl
  · by_cases hv : v = a
    · subst hv; simpa using edgeMidpoint_mem_convexHull P v b
    · rw [greenEdgeChild_zero, Function.update_of_ne hv]; exact subset_convexHull ℝ _ ⟨v, rfl⟩
  · by_cases hv : v = b
    · subst hv; simpa using edgeMidpoint_mem_convexHull P a v
    · rw [greenEdgeChild_one, Function.update_of_ne hv]; exact subset_convexHull ℝ _ ⟨v, rfl⟩

private lemma mem_convexHull_update_edgeMidpoint {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {w : Fin 4 → ℝ} {a b : Fin 4} (hab : a ≠ b)
    (hw₀ : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1) (hx : ∑ v, w v • P v = x) (hle : w a ≤ w b) :
    x ∈ convexHull ℝ (Set.range (Function.update P a (edgeMidpoint P a b))) := by
  let u : Fin 4 → ℝ := fun v ↦ if v = a then 2 * w a else if v = b then w b - w a else w v
  refine mem_convexHull_range_fin_four.mpr ⟨u, fun v ↦ ?_, ?_, ?_⟩
  · dsimp [u]; split_ifs
    · linarith [hw₀ a]
    · linarith
    · exact hw₀ v
  · have husum : ∀ v : Fin 4, u v = w v + (if v = a then w a else 0) - (if v = b then w a else 0) :=
      fun v ↦ by
        dsimp [u]; by_cases hva : v = a
        · subst hva; simp [hab]; ring
        · by_cases hvb : v = b
          · subst hvb; simp [hab.symm]
          · simp [hva, hvb]
    simp only [husum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hw₁]
    ring
  · rw [← hx]
    have huterm : ∀ v : Fin 4,
        u v • Function.update P a (edgeMidpoint P a b) v =
          w v • P v + (if v = a then w a • P b else 0) - (if v = b then w a • P b else 0) :=
      fun v ↦ by
        dsimp [u]; by_cases hva : v = a
        · subst hva
          simp only [↓reduceIte, Function.update_self, edgeMidpoint_def, smul_add, smul_smul, hab]
          rw [show (2 * w v * (1 / 2) : ℝ) = w v by ring]; abel
        · by_cases hvb : v = b
          · subst hvb; simp only [hva, ↓reduceIte, Function.update_of_ne hab.symm, sub_smul]; abel
          · simp [hva, hvb]
    simp only [huterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    abel

/-- Exact convex-hull covering for the green edge template (`a ≠ b`). -/
theorem iUnion_convexHull_greenEdgeChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    {a b : Fin 4} (hab : a ≠ b) :
    (⋃ m : Fin 2, convexHull ℝ (Set.range (greenEdgeChild P a b m))) =
      convexHull ℝ (Set.range P) := by
  refine Subset.antisymm (iUnion_subset fun m ↦ convexHull_greenEdgeChild_subset P a b m) ?_
  intro x hx; obtain ⟨w, hw₀, hw₁, hwx⟩ := mem_convexHull_range_fin_four.mp hx
  by_cases hle : w a ≤ w b
  · exact mem_iUnion.mpr ⟨0, mem_convexHull_update_edgeMidpoint hab hw₀ hw₁ hwx hle⟩
  · refine mem_iUnion.mpr ⟨1, ?_⟩
    simpa [greenEdgeChild_one, edgeMidpoint_comm] using
      mem_convexHull_update_edgeMidpoint hab.symm hw₀ hw₁ hwx (le_of_not_ge hle)

private noncomputable def facePerm (r : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (Fin.cases r r.succAbove) ((Finite.injective_iff_bijective).mp fun x y h ↦ by
    cases x using Fin.cases with
    | zero => cases y using Fin.cases with
      | zero => rfl | succ j => exact absurd h (Fin.succAbove_ne r j).symm
    | succ i => cases y using Fin.cases with
      | zero => exact absurd h (Fin.succAbove_ne r i)
      | succ j => exact congrArg Fin.succ (Fin.succAbove_right_injective h))

private lemma greenFaceChild_eq_comp (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (r m : Fin 4) :
    greenFaceChild P r m = greenFaceChild (P ∘ facePerm r) 0 m := by
  ext v c
  have h0 : facePerm r 0 = r := rfl; have h1 : facePerm r 1 = r.succAbove 0 := rfl
  have h2 : facePerm r 2 = r.succAbove 1 := rfl; have h3 : facePerm r 3 = r.succAbove 2 := rfl
  fin_cases m <;> fin_cases v <;> simp [greenFaceChild_def, edgeMidpoint_def, h0, h1, h2, h3]

private noncomputable def greenFaceMatrix0 (m : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun v a ↦ match m.val with
  | 0 => ![(if a = 0 then 1 else 0), (if a = 1 then 1 else 0),
           (if a = 1 ∨ a = 2 then 1 / 2 else 0), (if a = 1 ∨ a = 3 then 1 / 2 else 0)] v
  | 1 => ![(if a = 0 then 1 else 0), (if a = 1 ∨ a = 2 then 1 / 2 else 0),
           (if a = 2 then 1 else 0), (if a = 2 ∨ a = 3 then 1 / 2 else 0)] v
  | 2 => ![(if a = 0 then 1 else 0), (if a = 1 ∨ a = 3 then 1 / 2 else 0),
           (if a = 2 ∨ a = 3 then 1 / 2 else 0), (if a = 3 then 1 else 0)] v
  | _ => ![(if a = 0 then 1 else 0), (if a = 1 ∨ a = 2 then 1 / 2 else 0),
           (if a = 2 ∨ a = 3 then 1 / 2 else 0), (if a = 1 ∨ a = 3 then 1 / 2 else 0)] v

private lemma det_tetraEdgeMatrix_greenFaceChild_zero (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (m : Fin 4) :
    (tetraEdgeMatrix (greenFaceChild P 0 m)).det = (1 / 4 : ℝ) * (tetraEdgeMatrix P).det := by
  have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  have hrow : ∀ v, ∑ a, greenFaceMatrix0 m v a = 1 := fun v ↦ by
    rcases hm4 with rfl | rfl | rfl | rfl <;> fin_cases v <;>
      simp [greenFaceMatrix0, Fin.sum_univ_four] <;> norm_num
  have hQ : ∀ v, greenFaceChild P 0 m v = ∑ a, greenFaceMatrix0 m v a • P a := fun v ↦ by
    rcases hm4 with rfl | rfl | rfl | rfl <;> fin_cases v <;>
      (ext c; simp [greenFaceChild_def, greenFaceMatrix0, edgeMidpoint_def, Fin.sum_univ_four,
        Fin.succAbove])
  rw [tetraEdgeMatrix_eq_barycentricEdgeMatrix_mul hrow hQ, Matrix.det_mul]
  have hdet : (barycentricEdgeMatrix (greenFaceMatrix0 m)).det = 1 / 4 := by
    rcases hm4 with rfl | rfl | rfl | rfl <;>
      (rw [Matrix.det_fin_three]; simp [barycentricEdgeMatrix, greenFaceMatrix0]; norm_num)
  rw [hdet]

/-- Determinant magnitude of every green face child equals `(1 / 4) * |(tetraEdgeMatrix P).det|`. -/
theorem abs_det_tetraEdgeMatrix_greenFaceChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (r m : Fin 4) :
    |(tetraEdgeMatrix (greenFaceChild P r m)).det| = (1 / 4 : ℝ) * |(tetraEdgeMatrix P).det| := by
  rw [greenFaceChild_eq_comp, det_tetraEdgeMatrix_greenFaceChild_zero, abs_mul,
    abs_of_nonneg (by norm_num), abs_det_tetraEdgeMatrix_comp_perm]

/-- Jacobian determinant partition for the green face template. -/
theorem sum_abs_det_tetraEdgeMatrix_greenFaceChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (r : Fin 4) :
    ∑ m : Fin 4, |(tetraEdgeMatrix (greenFaceChild P r m)).det| = |(tetraEdgeMatrix P).det| := by
  simp_rw [abs_det_tetraEdgeMatrix_greenFaceChild, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

/-- Green face refinement preserves affine independence on all four children. -/
theorem affineIndependent_greenFaceChild {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hP : AffineIndependent ℝ P) (r m : Fin 4) :
    AffineIndependent ℝ (greenFaceChild P r m) := by
  rw [affineIndependent_iff_det_tetraEdgeMatrix_ne_zero] at hP ⊢
  rw [← abs_ne_zero, abs_det_tetraEdgeMatrix_greenFaceChild]
  exact mul_ne_zero (by norm_num) (abs_ne_zero.mpr hP)

/-- Each green face-template child has convex hull contained in `convexHull ℝ (Set.range P)`. -/
theorem convexHull_greenFaceChild_subset (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (r m : Fin 4) :
    convexHull ℝ (Set.range (greenFaceChild P r m)) ⊆ convexHull ℝ (Set.range P) := by
  refine convexHull_subset_of_barycentric fun v ↦ ?_
  fin_cases m <;> fin_cases v <;>
    first | exact subset_convexHull ℝ _ ⟨_, rfl⟩ | exact edgeMidpoint_mem_convexHull P _ _

private lemma iUnion_convexHull_greenFaceChild_zero (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (⋃ m : Fin 4, convexHull ℝ (Set.range (greenFaceChild P 0 m))) =
      convexHull ℝ (Set.range P) := by
  refine Subset.antisymm (iUnion_subset fun m ↦ convexHull_greenFaceChild_subset P 0 m) ?_
  intro x hx; obtain ⟨w, hw₀, hw₁, hwx⟩ := mem_convexHull_range_fin_four.mp hx
  have hwsum : w 0 + w 1 + w 2 + w 3 = 1 := by simpa [Fin.sum_univ_four] using hw₁
  have hxt : w 0 • P 0 + w 1 • P 1 + w 2 • P 2 + w 3 • P 3 = x := by
    simpa [Fin.sum_univ_four, add_assoc] using hwx
  by_cases h1 : w 2 + w 3 ≤ w 1
  · exact mem_iUnion.mpr ⟨0, mem_convexHull_vec4 (w 0) (w 1 - w 2 - w 3) (2 * w 2) (2 * w 3)
      (hw₀ 0) (by linarith) (by linarith [hw₀ 2]) (by linarith [hw₀ 3]) (by linarith)
      (by rw [← hxt]; ext c; simp [greenFaceChild_def, edgeMidpoint_def, Fin.succAbove]; ring)⟩
  · by_cases h2 : w 1 + w 3 ≤ w 2
    · exact mem_iUnion.mpr ⟨1, mem_convexHull_vec4 (w 0) (2 * w 1) (w 2 - w 1 - w 3) (2 * w 3)
        (hw₀ 0) (by linarith [hw₀ 1]) (by linarith) (by linarith [hw₀ 3]) (by linarith)
        (by rw [← hxt]; ext c; simp [greenFaceChild_def, edgeMidpoint_def, Fin.succAbove]; ring)⟩
    · by_cases h3 : w 1 + w 2 ≤ w 3
      · exact mem_iUnion.mpr ⟨2, mem_convexHull_vec4 (w 0) (2 * w 1) (2 * w 2) (w 3 - w 1 - w 2)
          (hw₀ 0) (by linarith [hw₀ 1]) (by linarith [hw₀ 2]) (by linarith) (by linarith)
          (by rw [← hxt]; ext c; simp [greenFaceChild_def, edgeMidpoint_def, Fin.succAbove]; ring)⟩
      · exact mem_iUnion.mpr ⟨3, mem_convexHull_vec4 (w 0) (w 1 + w 2 - w 3) (w 2 + w 3 - w 1)
          (w 1 + w 3 - w 2) (hw₀ 0) (by linarith) (by linarith) (by linarith) (by linarith)
          (by rw [← hxt]; ext c; simp [greenFaceChild_def, edgeMidpoint_def, Fin.succAbove]; ring)⟩

/-- Exact convex-hull covering for the green face template opposite vertex `P r`. -/
theorem iUnion_convexHull_greenFaceChild (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (r : Fin 4) :
    (⋃ m : Fin 4, convexHull ℝ (Set.range (greenFaceChild P r m))) =
      convexHull ℝ (Set.range P) := by
  have heq : (⋃ m : Fin 4, convexHull ℝ (Set.range (greenFaceChild P r m))) =
      (⋃ m : Fin 4, convexHull ℝ (Set.range (greenFaceChild (P ∘ facePerm r) 0 m))) :=
    iUnion_congr fun m ↦ by rw [greenFaceChild_eq_comp]
  rw [heq, iUnion_convexHull_greenFaceChild_zero, range_comp_equiv]

end GeometricProperties

/-! ### 3. 3D Euler Characteristic, Combinatorial Complexes, and Mesh Transitions -/

section EulerCharacteristic

/-- Entity counts `(V, E, F, C)` of a finite 3-dimensional tetrahedral simplicial complex. -/
@[ext]
structure SimplicialCounts3D where
  /-- Number of vertices `N_vert`. -/ nVert : ℕ
  /-- Number of edges `N_edge`. -/ nEdge : ℕ
  /-- Number of triangular faces `N_face`. -/ nFace : ℕ
  /-- Number of tetrahedral cells `N_cell`. -/ nCell : ℕ
  deriving DecidableEq, Repr

/-- The 3D simplicial Euler characteristic `χ = V - E + F - C`. -/
def SimplicialCounts3D.eulerChar3D (c : SimplicialCounts3D) : ℤ :=
  (c.nVert : ℤ) - c.nEdge + c.nFace - c.nCell
/-- Definitional formula for `SimplicialCounts3D.eulerChar3D`. -/
theorem SimplicialCounts3D.eulerChar3D_def (c : SimplicialCounts3D) :
    c.eulerChar3D = (c.nVert : ℤ) - c.nEdge + c.nFace - c.nCell := by rfl
@[simp, grind =] theorem SimplicialCounts3D.eulerChar3D_mk (v e f k : ℕ) :
    (⟨v, e, f, k⟩ : SimplicialCounts3D).eulerChar3D = (v : ℤ) - e + f - k := by rfl

/-- Handle count `N_handle = N_boundary - χ` associated with `nBoundary` boundary components. -/
def SimplicialCounts3D.handleCount (c : SimplicialCounts3D) (nBoundary : ℕ) : ℤ :=
  (nBoundary : ℤ) - c.eulerChar3D
/-- Definitional formula for `SimplicialCounts3D.handleCount`. -/
theorem SimplicialCounts3D.handleCount_def (c : SimplicialCounts3D) (nBoundary : ℕ) :
    c.handleCount nBoundary = (nBoundary : ℤ) - c.eulerChar3D := by rfl

/-- Cavity count `N_cavity = N_boundary - N_mesh` from boundary and mesh component counts. -/
def cavityCount (nBoundary nMesh : ℕ) : ℤ := (nBoundary : ℤ) - nMesh
/-- Definitional formula for `cavityCount`. -/
theorem cavityCount_def (nBoundary nMesh : ℕ) :
    cavityCount nBoundary nMesh = (nBoundary : ℤ) - nMesh := by rfl

private lemma sym2_map_injective {V W : Type*} {f : V → W} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y hxy; induction x using Sym2.ind with | _ x₁ x₂ =>
  induction y using Sym2.ind with | _ y₁ y₂ =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at hxy ⊢
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨hf h1, hf h2⟩; exact Or.inr ⟨hf h1, hf h2⟩]

section CombinatorialComplex
variable {V : Type*} [DecidableEq V]

/-- Vertex finset of a finite collection `C : Finset (Finset V)` of cells. -/
@[expose] def simplicialVertices (C : Finset (Finset V)) : Finset V := C.biUnion id
/-- Edge finset of `C : Finset (Finset V)` as non-diagonal unordered pairs `Sym2 V`. -/
@[expose] def simplicialEdges (C : Finset (Finset V)) : Finset (Sym2 V) :=
  C.biUnion fun s ↦ s.offDiag.image Sym2.mk.uncurry
/-- Triangular face finset of `C : Finset (Finset V)`. -/
@[expose] def simplicialFaces (C : Finset (Finset V)) : Finset (Finset V) :=
  C.biUnion fun s ↦ s.powersetCard 3
/-- Combinatorial entity counts `(V, E, F, C)` of a finite simplicial cell collection `C`. -/
def simplicialCounts (C : Finset (Finset V)) : SimplicialCounts3D :=
  ⟨(simplicialVertices C).card, (simplicialEdges C).card, (simplicialFaces C).card, C.card⟩
/-- Definitional formula for `simplicialCounts`. -/
theorem simplicialCounts_def (C : Finset (Finset V)) :
    simplicialCounts C = ⟨(simplicialVertices C).card, (simplicialEdges C).card,
      (simplicialFaces C).card, C.card⟩ := by rfl

private lemma simplicialCounts_map_equiv {W : Type*} [DecidableEq W] (e : V ≃ W)
    (C : Finset (Finset V)) :
    simplicialCounts (C.image (Finset.image e)) = simplicialCounts C := by
  have himg : Function.Injective (Finset.image e) := Finset.image_injective e.injective
  have hv : simplicialVertices (C.image (Finset.image e)) = (simplicialVertices C).image e := by
    ext w; simp only [simplicialVertices, Finset.mem_biUnion, Finset.mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨s, hs, h⟩, hw⟩ ↦ let ⟨v, hv, hv'⟩ := Finset.mem_image.mp (h ▸ hw);
        ⟨v, ⟨s, hs, hv⟩, hv'⟩,
      fun ⟨v, ⟨s, hs, hv⟩, hw⟩ ↦ ⟨s.image e, ⟨s, hs, rfl⟩, hw ▸ Finset.mem_image_of_mem e hv⟩⟩
  have he : simplicialEdges (C.image (Finset.image e)) =
      (simplicialEdges C).image (Sym2.map e) := by
    ext p; simp only [simplicialEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_offDiag,
      Prod.exists]
    constructor
    · rintro ⟨t, ⟨s, hs, rfl⟩, w₁, w₂, ⟨hw₁, hw₂, hne⟩, rfl⟩
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hw₂
      exact ⟨s(v₁, v₂), ⟨s, hs, v₁, v₂, ⟨hv₁, hv₂, fun h ↦ hne (congrArg e h)⟩, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨s, hs, v₁, v₂, ⟨hv₁, hv₂, hne⟩, rfl⟩, rfl⟩
      exact ⟨s.image e, ⟨s, hs, rfl⟩, e v₁, e v₂,
        ⟨Finset.mem_image_of_mem e hv₁, Finset.mem_image_of_mem e hv₂, e.injective.ne hne⟩, rfl⟩
  have hf : simplicialFaces (C.image (Finset.image e)) =
      (simplicialFaces C).image (Finset.image e) := by
    ext t
    simp only [simplicialFaces, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · rintro ⟨u, ⟨s, hs, rfl⟩, htu, hcard⟩
      let pre := s.filter (fun v ↦ e v ∈ t)
      have hpre_eq : pre.image e = t := by
        ext w; simp only [pre, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_v, ⟨_, hv⟩, heq⟩ ↦ heq ▸ hv, fun hw ↦ by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (htu hw); exact ⟨v, ⟨hv, hw⟩, rfl⟩⟩
      refine ⟨pre, ⟨s, hs, Finset.filter_subset _ _, ?_⟩, hpre_eq⟩
      rw [← Finset.card_image_of_injective pre e.injective, hpre_eq, hcard]
    · rintro ⟨f, ⟨s, hs, hfs, hcard⟩, rfl⟩
      exact ⟨s.image e, ⟨s, hs, rfl⟩, Finset.image_subset_image hfs,
        (Finset.card_image_of_injective f e.injective).trans hcard⟩
  rw [simplicialCounts_def, simplicialCounts_def, hv, he, hf,
    Finset.card_image_of_injective _ e.injective,
    Finset.card_image_of_injective _ (sym2_map_injective e.injective),
    Finset.card_image_of_injective _ himg, Finset.card_image_of_injective _ himg]

end CombinatorialComplex

/-- The single combinatorial tetrahedron on vertex set `Fin 4`. -/
@[expose] def unitTetraCells : Finset (Finset (Fin 4)) := {Finset.univ}

/-- A single tetrahedron has entity counts `(4, 6, 4, 1)` and Euler characteristic `1`. -/
theorem simplicialCounts_unitTetraCells :
    simplicialCounts unitTetraCells = ⟨4, 6, 4, 1⟩ ∧
      (simplicialCounts unitTetraCells).eulerChar3D = 1 := by
  have h : simplicialCounts unitTetraCells = ⟨4, 6, 4, 1⟩ := by decide
  exact ⟨h, by rw [h]; simp⟩

/-- The 10-vertex set of a red-subdivided tetrahedron: 4 original vertices `Fin 4` and 6 edge
midpoints `{e : Sym2 (Fin 4) // ¬ e.IsDiag}`. -/
abbrev RedVertex : Type := Fin 4 ⊕ {e : Sym2 (Fin 4) // ¬ e.IsDiag}

/-- Combinatorial `RedVertex` for endpoint pair `(a, b) : Fin 4 × Fin 4`. -/
@[expose] def redSubdivisionVert (a b : Fin 4) : RedVertex :=
  if h : a = b then Sum.inl a else Sum.inr ⟨s(a, b), by simpa using h⟩

/-- Combinatorial `RedVertex` at vertex `v : Fin 4` of child `m : Fin 8` under diagonal `d`. -/
@[expose] def redSubdivisionVertexAt (d : OctaDiagonal) (m : Fin 8) (v : Fin 4) : RedVertex :=
  let p := redEdgePair d m v; redSubdivisionVert p.1 p.2

/-- Geometric realization of `RedVertex` for a tetrahedron `P`. -/
@[expose] noncomputable def redVertexPoint (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    RedVertex → EuclideanSpace ℝ (Fin 3)
  | .inl a => P a | .inr e => Sym2.lift ⟨edgeMidpoint P, edgeMidpoint_comm P⟩ e.1

/-- `redVertexPoint` sends every vertex of `redSubdivisionCells d` to `redChild P d`. -/
theorem redVertexPoint_redSubdivisionVertexAt (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (d : OctaDiagonal) (m : Fin 8) (v : Fin 4) :
    redVertexPoint P (redSubdivisionVertexAt d m v) = redChild P d m v := by
  simp only [redSubdivisionVertexAt, redSubdivisionVert, redChild_def]; split_ifs <;> rfl

/-- The 8 combinatorial sub-tetrahedra of a red subdivision on `RedVertex` for diagonal `d`. -/
@[expose] def redSubdivisionCells (d : OctaDiagonal) : Finset (Finset RedVertex) :=
  Finset.univ.image fun m : Fin 8 ↦ Finset.univ.image (redSubdivisionVertexAt d m)

private def redPairToFin10 (a b : Fin 4) : Fin 10 :=
  match a.val, b.val with
  | 0, 1 | 1, 0 => 4 | 0, 2 | 2, 0 => 5 | 0, 3 | 3, 0 => 6
  | 1, 2 | 2, 1 => 7 | 1, 3 | 3, 1 => 8 | 2, 3 | 3, 2 => 9 | _, _ => 0

private def redVertexEquivFin10 : RedVertex ≃ Fin 10 where
  toFun
    | .inl a => ⟨a.val, by omega⟩
    | .inr e => Sym2.lift ⟨redPairToFin10, fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl⟩ e.1
  invFun x := match x.val with
    | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3
    | 4 => .inr ⟨s(0, 1), by decide⟩ | 5 => .inr ⟨s(0, 2), by decide⟩
    | 6 => .inr ⟨s(0, 3), by decide⟩ | 7 => .inr ⟨s(1, 2), by decide⟩
    | 8 => .inr ⟨s(1, 3), by decide⟩ | _ => .inr ⟨s(2, 3), by decide⟩
  left_inv x := by
    rcases x with a | ⟨e, he⟩; · fin_cases a <;> rfl
    · induction e with | _ a b =>
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl he | simp [redPairToFin10]
  right_inv x := by fin_cases x <;> rfl

private def redSubdivisionCellsFin10 (d : OctaDiagonal) : Finset (Finset (Fin 10)) :=
  Finset.univ.image fun m : Fin 8 ↦
    Finset.univ.image fun v : Fin 4 ↦ redVertexEquivFin10 (redSubdivisionVertexAt d m v)

private lemma redSubdivisionCellsFin10_eq (d : OctaDiagonal) :
    redSubdivisionCellsFin10 d =
      (redSubdivisionCells d).image (Finset.image redVertexEquivFin10) := by
  ext s; simp only [redSubdivisionCellsFin10, redSubdivisionCells, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨Finset.univ.image (redSubdivisionVertexAt d m), ⟨m, rfl⟩,
    hm ▸ Finset.image_image⟩, fun ⟨_t, ⟨m, hm⟩, ht⟩ ↦ ⟨m, ht ▸ hm ▸ Finset.image_image.symm⟩⟩

/-- Every combinatorial red subdivision on `RedVertex` has exact counts `(10, 25, 24, 8)` and
Euler characteristic `1`, independent of the octahedral diagonal choice `d`. -/
theorem simplicialCounts_redSubdivisionCells (d : OctaDiagonal) :
    simplicialCounts (redSubdivisionCells d) = ⟨10, 25, 24, 8⟩ ∧
      (simplicialCounts (redSubdivisionCells d)).eulerChar3D = 1 := by
  have h10 : simplicialCounts (redSubdivisionCellsFin10 d) = ⟨10, 25, 24, 8⟩ := by
    cases d <;> decide
  have heq : simplicialCounts (redSubdivisionCells d) = ⟨10, 25, 24, 8⟩ := by
    rw [← simplicialCounts_map_equiv redVertexEquivFin10, ← redSubdivisionCellsFin10_eq, h10]
  exact ⟨heq, by rw [heq]; simp⟩

section Transitions
variable (c : SimplicialCounts3D)

/-- Bisect one edge: `Δ(V, E, F, C) = (+1, +1, 0, 0)`. -/
@[expose] def bisectEdge : SimplicialCounts3D := ⟨c.nVert + 1, c.nEdge + 1, c.nFace, c.nCell⟩
/-- Split one face into two: `Δ(V, E, F, C) = (0, +1, +1, 0)`. -/
@[expose] def bisectFace2 : SimplicialCounts3D := ⟨c.nVert, c.nEdge + 1, c.nFace + 1, c.nCell⟩
/-- Split one face into four: `Δ(V, E, F, C) = (0, +3, +3, 0)`. -/
@[expose] def splitFace4 : SimplicialCounts3D := ⟨c.nVert, c.nEdge + 3, c.nFace + 3, c.nCell⟩
/-- Red-split one cell interior: `Δ(V, E, F, C) = (0, +1, +8, +7)`. -/
@[expose] def redSplitCell : SimplicialCounts3D := ⟨c.nVert, c.nEdge + 1, c.nFace + 8, c.nCell + 7⟩
/-- Green edge-split one cell interior: `Δ(V, E, F, C) = (0, 0, +1, +1)`. -/
@[expose]
def greenEdgeSplitCell : SimplicialCounts3D := ⟨c.nVert, c.nEdge, c.nFace + 1, c.nCell + 1⟩
/-- Green face-split one cell interior: `Δ(V, E, F, C) = (0, 0, +3, +3)`. -/
@[expose]
def greenFaceSplitCell : SimplicialCounts3D := ⟨c.nVert, c.nEdge, c.nFace + 3, c.nCell + 3⟩

/-- Elementary red–green 3D simplicial mesh transitions. -/
inductive RedGreenTransition
  /-- Bisect one edge (`+(1, 1, 0, 0)`). -/ | bisectEdge
  /-- Bisect one face into two (`+(0, 1, 1, 0)`). -/ | bisectFace2
  /-- Split one face into four (`+(0, 3, 3, 0)`). -/ | splitFace4
  /-- Red-split one cell interior (`+(0, 1, 8, 7)`). -/ | redSplitCell
  /-- Green edge-split one cell interior (`+(0, 0, 1, 1)`). -/ | greenEdgeSplitCell
  /-- Green face-split one cell interior (`+(0, 0, 3, 3)`). -/ | greenFaceSplitCell
  deriving DecidableEq, Repr

/-- Apply a single `RedGreenTransition` to entity counts `c : SimplicialCounts3D`. -/
@[expose] def applyTransition : RedGreenTransition → SimplicialCounts3D → SimplicialCounts3D
  | .bisectEdge => bisectEdge | .bisectFace2 => bisectFace2 | .splitFace4 => splitFace4
  | .redSplitCell => redSplitCell | .greenEdgeSplitCell => greenEdgeSplitCell
  | .greenFaceSplitCell => greenFaceSplitCell

@[simp, grind =] theorem applyTransition_bisectEdge :
    applyTransition .bisectEdge c = bisectEdge c := rfl
@[simp, grind =] theorem applyTransition_bisectFace2 :
    applyTransition .bisectFace2 c = bisectFace2 c := rfl
@[simp, grind =] theorem applyTransition_splitFace4 :
    applyTransition .splitFace4 c = splitFace4 c := rfl
@[simp, grind =] theorem applyTransition_redSplitCell :
    applyTransition .redSplitCell c = redSplitCell c := rfl
@[simp, grind =] theorem applyTransition_greenEdgeSplitCell :
    applyTransition .greenEdgeSplitCell c = greenEdgeSplitCell c := rfl
@[simp, grind =] theorem applyTransition_greenFaceSplitCell :
    applyTransition .greenFaceSplitCell c = greenFaceSplitCell c := rfl

/-- Apply a sequence `ts : List RedGreenTransition` left-to-right starting from `c`. -/
@[expose] def applyTransitions (ts : List RedGreenTransition) (c : SimplicialCounts3D) :
    SimplicialCounts3D := ts.foldl (fun acc t ↦ applyTransition t acc) c

@[simp, grind =] theorem applyTransitions_nil : applyTransitions [] c = c := rfl
@[simp, grind =] theorem applyTransitions_cons (t : RedGreenTransition)
    (ts : List RedGreenTransition) :
    applyTransitions (t :: ts) c = applyTransitions ts (applyTransition t c) := rfl

/-- Every elementary red–green mesh transition preserves `eulerChar3D`. -/
@[simp] theorem eulerChar3D_applyTransition (t : RedGreenTransition) :
    (applyTransition t c).eulerChar3D = c.eulerChar3D := by
  cases t <;> simp [applyTransition, bisectEdge, bisectFace2, splitFace4, redSplitCell,
    greenEdgeSplitCell, greenFaceSplitCell, SimplicialCounts3D.eulerChar3D] <;> omega

/-- Every sequence of elementary red–green mesh transitions preserves `eulerChar3D`. -/
theorem eulerChar3D_applyTransitions (ts : List RedGreenTransition) :
    (applyTransitions ts c).eulerChar3D = c.eulerChar3D := by
  induction ts generalizing c with | nil => rfl | cons t ts ih => simp [ih]

/-- When `nBoundary` is unchanged, every transition sequence preserves `handleCount`. -/
theorem handleCount_applyTransitions (ts : List RedGreenTransition) (nBoundary : ℕ) :
    (applyTransitions ts c).handleCount nBoundary = c.handleCount nBoundary := by
  simp [SimplicialCounts3D.handleCount, eulerChar3D_applyTransitions]

end Transitions

/-- Composing 6 edge bisections, 4 face 4-splits, and 1 red cell split on a single tetrahedron
produces `simplicialCounts (redSubdivisionCells d)` (`(4, 6, 4, 1) ↦ (10, 25, 24, 8)`). -/
theorem applyTransitions_redSubdivision_eq (d : OctaDiagonal) :
    applyTransitions (List.replicate 6 .bisectEdge ++ List.replicate 4 .splitFace4 ++
      [.redSplitCell]) (simplicialCounts unitTetraCells) =
      simplicialCounts (redSubdivisionCells d) := by
  rw [(simplicialCounts_unitTetraCells).1, (simplicialCounts_redSubdivisionCells d).1]; decide

end EulerCharacteristic

/-! ### 4. Refinement Trees, Height-One Common Ancestor, and Point Location -/

section RefinementTrees

/-- Hierarchical red–green refinement tree carrying cell payloads of type `α`. -/
inductive RefinementTree (α : Type*)
  /-- Active unsubdivided cell. -/ | leaf (cell : α)
  /-- Permanently red-subdivided node with child subtrees. -/
  | redNode (cell : α) (children : List (RefinementTree α))
  /-- Temporarily green-subdivided node whose children are subject to coarsening. -/
  | greenNode (cell : α) (children : List (RefinementTree α))

namespace RefinementTree

variable {α : Type*}

/-- Structural induction principle for `RefinementTree α`. -/
theorem induction_on {motive : RefinementTree α → Prop} (t : RefinementTree α)
    (leaf : ∀ c, motive (.leaf c))
    (redNode : ∀ c cs, (∀ t' ∈ cs, motive t') → motive (.redNode c cs))
    (greenNode : ∀ c cs, (∀ t' ∈ cs, motive t') → motive (.greenNode c cs)) : motive t :=
  @RefinementTree.rec α motive (fun cs ↦ ∀ t' ∈ cs, motive t') leaf
    (fun c cs ih ↦ redNode c cs ih) (fun c cs ih ↦ greenNode c cs ih)
    (by simp) (fun _ _ iht ihcs x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ iht) (ihcs x)) t

/-- Cell payload stored at the root of a refinement tree. -/
@[expose] def rootCell : RefinementTree α → α | .leaf c | .redNode c _ | .greenNode c _ => c
@[simp, grind =] theorem rootCell_leaf (c : α) : (leaf c).rootCell = c := rfl
@[simp, grind =] theorem rootCell_redNode (c : α) (cs : List (RefinementTree α)) :
    (redNode c cs).rootCell = c := rfl
@[simp, grind =] theorem rootCell_greenNode (c : α) (cs : List (RefinementTree α)) :
    (greenNode c cs).rootCell = c := rfl

/-- Immediate child subtrees of a node (`[]` at a leaf). -/
@[expose] def children : RefinementTree α → List (RefinementTree α)
  | .leaf _ => [] | .redNode _ cs | .greenNode _ cs => cs
@[simp, grind =] theorem children_leaf (c : α) : (leaf c).children = [] := rfl
@[simp, grind =] theorem children_redNode (c : α) (cs : List (RefinementTree α)) :
    (redNode c cs).children = cs := rfl
@[simp, grind =] theorem children_greenNode (c : α) (cs : List (RefinementTree α)) :
    (greenNode c cs).children = cs := rfl

/-- Active leaf cells of a refinement tree. -/
@[expose] def leaves : RefinementTree α → List α
  | .leaf c => [c] | .redNode _ cs | .greenNode _ cs => (cs.map leaves).flatten
@[simp, grind =] theorem leaves_leaf (c : α) : (leaf c).leaves = [c] := by rw [leaves]
@[simp, grind =] theorem leaves_redNode (c : α) (cs : List (RefinementTree α)) :
    (redNode c cs).leaves = (cs.map leaves).flatten := by rw [leaves]
@[simp, grind =] theorem leaves_greenNode (c : α) (cs : List (RefinementTree α)) :
    (greenNode c cs).leaves = (cs.map leaves).flatten := by rw [leaves]

/-- Height of a refinement tree (`0` at a leaf). -/
@[expose] def height : RefinementTree α → ℕ
  | .leaf _ => 0 | .redNode _ cs | .greenNode _ cs => 1 + (cs.map height).foldr max 0
@[simp, grind =] theorem height_leaf (c : α) : (leaf c).height = 0 := by rw [height]
@[simp, grind =] theorem height_redNode (c : α) (cs : List (RefinementTree α)) :
    (redNode c cs).height = 1 + (cs.map height).foldr max 0 := by rw [height]
@[simp, grind =] theorem height_greenNode (c : α) (cs : List (RefinementTree α)) :
    (greenNode c cs).height = 1 + (cs.map height).foldr max 0 := by rw [height]

private lemma foldr_max_eq_zero_of_forall_zero {l : List ℕ} (hl : ∀ x ∈ l, x = 0) :
    l.foldr max 0 = 0 := by
  induction l with | nil => rfl | cons a t ih =>
    simp only [List.foldr_cons, hl a (by simp), ih fun x hx ↦ hl x (by simp [hx]), max_self]

/-- Height of a `greenNode` whose children are all leaves equals `1`. -/
theorem height_greenNode_map_leaf (c : α) (gs : List α) :
    (greenNode c (gs.map leaf)).height = 1 := by
  rw [height_greenNode, List.map_map, foldr_max_eq_zero_of_forall_zero fun x hx ↦ by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx; exact height_leaf g]

/-- Leaves of a `greenNode` whose children are `gs.map leaf` equal `gs`. -/
theorem leaves_greenNode_map_leaf (c : α) (gs : List α) :
    (greenNode c (gs.map leaf)).leaves = gs := by
  rw [leaves_greenNode, List.map_map]; induction gs with | nil => rfl | cons _ _ ih => simp [ih]

/-- Leaves of a `redNode` whose children are `cs.map leaf` equal `cs`. -/
theorem leaves_redNode_map_leaf (c : α) (cs : List α) :
    (redNode c (cs.map leaf)).leaves = cs := by
  rw [leaves_redNode, List.map_map]; induction cs with | nil => rfl | cons _ _ ih => simp [ih]

/-- Subtree relation `IsSubtree S T`: `S` is `T` or a subtree of an immediate child of `T`. -/
inductive IsSubtree : RefinementTree α → RefinementTree α → Prop
  /-- Reflexivity: every tree is a subtree of itself. -/
  | refl (T : RefinementTree α) : IsSubtree T T
  /-- Descent to an immediate child `c ∈ T.children`. -/
  | child {S c T : RefinementTree α} : c ∈ T.children → IsSubtree S c → IsSubtree S T

/-- Transitivity of `RefinementTree.IsSubtree`. -/
theorem IsSubtree.trans {S T U : RefinementTree α}
    (hST : IsSubtree S T) (hTU : IsSubtree T U) : IsSubtree S U := by
  induction hTU with | refl => exact hST | child hc _ ih => exact .child hc ih

/-- Every leaf of a subtree `S` of `T` is a leaf of `T`. -/
theorem IsSubtree.mem_leaves {S T : RefinementTree α} (hST : IsSubtree S T)
    {x : α} (hx : x ∈ S.leaves) : x ∈ T.leaves := by
  induction hST with
  | refl => exact hx
  | child hc _ ih =>
    rename_i c T' _; cases T' with
    | leaf _ => cases hc
    | redNode _ cs =>
      exact (leaves_redNode _ cs).symm ▸ List.mem_flatten.mpr ⟨c.leaves, List.mem_map_of_mem hc, ih⟩
    | greenNode _ cs =>
      exact (leaves_greenNode _ cs).symm ▸
        List.mem_flatten.mpr ⟨c.leaves, List.mem_map_of_mem hc, ih⟩

end RefinementTree

/-- Admissibility invariant for red–green refinement trees: internal child lists are nonempty, and
every child of a `greenNode` is a `leaf`. -/
inductive IsRedGreenTree {α : Type*} : RefinementTree α → Prop
  /-- Every leaf is admissible. -/ | leaf (c : α) : IsRedGreenTree (.leaf c)
  /-- A `redNode` is admissible when `cs ≠ []` and all children are admissible. -/
  | redNode (c : α) (cs : List (RefinementTree α)) :
      cs ≠ [] → (∀ t ∈ cs, IsRedGreenTree t) → IsRedGreenTree (.redNode c cs)
  /-- A `greenNode` is admissible when `cs ≠ []` and every child is a leaf. -/
  | greenNode (c : α) (cs : List (RefinementTree α)) :
      cs ≠ [] → (∀ t ∈ cs, ∃ g, t = .leaf g) → IsRedGreenTree (.greenNode c cs)

@[simp] theorem isRedGreenTree_leaf {α : Type*} (c : α) : IsRedGreenTree (.leaf c) := .leaf c

/-- Single adaptive red–green refinement cycle `RedGreenStep Tc Tf`. -/
inductive RedGreenStep {α : Type*} : RefinementTree α → RefinementTree α → Prop
  /-- Untouched coarse leaf. -/ | keepLeaf (c : α) : RedGreenStep (.leaf c) (.leaf c)
  /-- Coarse leaf refined by a red template. -/
  | refineLeafRed (c : α) (cs : List α) :
      cs ≠ [] → RedGreenStep (.leaf c) (.redNode c (cs.map .leaf))
  /-- Coarse leaf resolved by a green template. -/
  | refineLeafGreen (c : α) (cs : List α) :
      cs ≠ [] → RedGreenStep (.leaf c) (.greenNode c (cs.map .leaf))
  /-- Unmarked green family retained intact. -/
  | keepGreen (c : α) (gs : List α) :
      gs ≠ [] → RedGreenStep (.greenNode c (gs.map .leaf)) (.greenNode c (gs.map .leaf))
  /-- Marked green family coarsened back to parent `c` and then red-refined. -/
  | coarsenGreenToRed (c : α) (gs rs : List α) :
      gs ≠ [] → rs ≠ [] → RedGreenStep (.greenNode c (gs.map .leaf)) (.redNode c (rs.map .leaf))
  /-- Recursive step on permanent red interior nodes. -/
  | congrRed (c : α) (ts ts' : List (RefinementTree α)) :
      ts ≠ [] → List.Forall₂ RedGreenStep ts ts' → RedGreenStep (.redNode c ts) (.redNode c ts')

private lemma forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {y : β} (hy : y ∈ l₂) : ∃ x ∈ l₁, R x y := by
  induction h with
  | nil => cases hy
  | cons r _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨x, hx, hxy⟩ := ih hy'; exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

private lemma isRedGreenTree_redNode_map_leaf {α : Type*} {c : α} {cs : List α} (hcs : cs ≠ []) :
    IsRedGreenTree (.redNode c (cs.map .leaf)) :=
  .redNode c (cs.map .leaf) (by simp [hcs]) fun _ ht ↦
    let ⟨g, _, h⟩ := List.mem_map.mp ht; h ▸ .leaf g

private lemma isRedGreenTree_greenNode_map_leaf {α : Type*} {c : α} {cs : List α} (hcs : cs ≠ []) :
    IsRedGreenTree (.greenNode c (cs.map .leaf)) :=
  .greenNode c (cs.map .leaf) (by simp [hcs]) fun _ ht ↦
    let ⟨g, _, h⟩ := List.mem_map.mp ht; ⟨g, h.symm⟩

/-- A single red–green adaptive cycle preserves tree admissibility `IsRedGreenTree`. -/
theorem isRedGreenTree_of_redGreenStep {α : Type*} {Tc Tf : RefinementTree α}
    (hTc : IsRedGreenTree Tc) (hstep : RedGreenStep Tc Tf) : IsRedGreenTree Tf := by
  induction Tc using RefinementTree.induction_on generalizing Tf with
  | leaf c =>
    cases hstep with
    | keepLeaf => exact .leaf c
    | refineLeafRed _ _ hcs => exact isRedGreenTree_redNode_map_leaf hcs
    | refineLeafGreen _ _ hcs => exact isRedGreenTree_greenNode_map_leaf hcs
  | redNode c ts ih =>
    cases hstep with
    | congrRed _ _ ts' hts hforall =>
      cases hTc with | redNode _ _ _ hsub =>
        refine .redNode c ts' (fun h ↦ by subst h; cases hforall; exact hts rfl) fun t' ht' ↦ ?_
        obtain ⟨t, ht, hst⟩ := forall₂_mem_right hforall ht'; exact ih t ht (hsub t ht) hst
  | greenNode c gs _ =>
    cases hstep with
    | keepGreen _ _ hgs' => exact isRedGreenTree_greenNode_map_leaf hgs'
    | coarsenGreenToRed _ _ _ _ hrs => exact isRedGreenTree_redNode_map_leaf hrs

/-- Every adaptive red–green cycle preserves the root cell payload. -/
theorem rootCell_eq_of_redGreenStep {α : Type*} {Tc Tf : RefinementTree α}
    (hstep : RedGreenStep Tc Tf) : Tf.rootCell = Tc.rootCell := by cases hstep <;> rfl

/-- **Height-One Common-Ancestor Theorem**: for every single adaptive cycle `RedGreenStep Tc Tf`
and every fine leaf `cell_f ∈ Tf.leaves`, there exist subtrees `S` of `Tc` and `Tp` of `Tf` with
`Tp.rootCell = S.rootCell` and `S.height ≤ 1` (`S.leaves ⊆ Tc.leaves`) such that either
`cell_f ∈ Tc.leaves` with `S = Tp = .leaf cell_f` or `.leaf cell_f ∈ Tp.children`. -/
theorem exists_height_le_one_ancestor_of_redGreenStep {α : Type*} {Tc Tf : RefinementTree α}
    (hstep : RedGreenStep Tc Tf) {cell_f : α} (hf : cell_f ∈ Tf.leaves) :
    ∃ S Tp : RefinementTree α,
      S.IsSubtree Tc ∧ Tp.IsSubtree Tf ∧ Tp.rootCell = S.rootCell ∧ S.height ≤ 1 ∧
        ((cell_f ∈ Tc.leaves ∧ S = .leaf cell_f ∧ Tp = .leaf cell_f) ∨
          (.leaf cell_f ∈ Tp.children)) := by
  induction Tc using RefinementTree.induction_on generalizing Tf with
  | leaf c =>
    cases hstep with
    | keepLeaf =>
      have hfc : cell_f = c := by simpa using hf
      subst hfc; exact ⟨.leaf cell_f, .leaf cell_f, .refl _, .refl _, rfl, by simp,
        Or.inl ⟨by simp, rfl, rfl⟩⟩
    | refineLeafRed _ cs _ =>
      rw [RefinementTree.leaves_redNode_map_leaf] at hf
      exact ⟨.leaf c, .redNode c (cs.map .leaf), .refl _, .refl _, rfl, by simp,
        Or.inr (List.mem_map_of_mem hf)⟩
    | refineLeafGreen _ cs _ =>
      rw [RefinementTree.leaves_greenNode_map_leaf] at hf
      exact ⟨.leaf c, .greenNode c (cs.map .leaf), .refl _, .refl _, rfl, by simp,
        Or.inr (List.mem_map_of_mem hf)⟩
  | redNode c ts ih =>
    cases hstep with
    | congrRed _ _ ts' _ hforall =>
      rw [RefinementTree.leaves_redNode, List.mem_flatten] at hf
      obtain ⟨l, hl, hfl⟩ := hf; obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hl
      obtain ⟨t, ht, hst⟩ := forall₂_mem_right hforall ht'
      obtain ⟨S, Tp, hST, hTp, hroot, hht, hdisj⟩ := ih t ht hst hfl
      exact ⟨S, Tp, .child ht hST, .child ht' hTp, hroot, hht,
        hdisj.imp (fun ⟨h1, h2, h3⟩ ↦
          ⟨RefinementTree.IsSubtree.mem_leaves (.child ht (.refl _)) h1, h2, h3⟩) id⟩
  | greenNode c gs _ =>
    cases hstep with
    | keepGreen _ gs' _ =>
      rw [RefinementTree.leaves_greenNode_map_leaf] at hf
      exact ⟨.leaf cell_f, .leaf cell_f, .child (List.mem_map_of_mem hf) (.refl _),
        .child (List.mem_map_of_mem hf) (.refl _), rfl, by simp, Or.inl ⟨by simp [hf], rfl, rfl⟩⟩
    | coarsenGreenToRed _ gs' rs _ _ =>
      rw [RefinementTree.leaves_redNode_map_leaf] at hf
      exact ⟨.greenNode c (gs'.map .leaf), .redNode c (rs.map .leaf), .refl _, .refl _, rfl,
        by rw [RefinementTree.height_greenNode_map_leaf], Or.inr (List.mem_map_of_mem hf)⟩

section HullCovering

variable {α E : Type*} (hull : α → Set E)

/-- Geometric covering invariant for a refinement tree relative to `hull : α → Set E`. -/
@[expose] def IsHullCovered : RefinementTree α → Prop
  | .leaf _ => True
  | .redNode c cs | .greenNode c cs =>
      hull c = (⋃ t ∈ cs, hull t.rootCell) ∧ ∀ t ∈ cs, IsHullCovered t
@[simp] theorem isHullCovered_leaf (c : α) : IsHullCovered hull (.leaf c) := by
  rw [IsHullCovered]; trivial
theorem isHullCovered_redNode (c : α) (cs : List (RefinementTree α)) :
    IsHullCovered hull (.redNode c cs) ↔
      hull c = (⋃ t ∈ cs, hull t.rootCell) ∧ ∀ t ∈ cs, IsHullCovered hull t := by rw [IsHullCovered]
theorem isHullCovered_greenNode (c : α) (cs : List (RefinementTree α)) :
    IsHullCovered hull (.greenNode c cs) ↔
      hull c = (⋃ t ∈ cs, hull t.rootCell) ∧ ∀ t ∈ cs, IsHullCovered hull t := by rw [IsHullCovered]

variable {hull}

private lemma isHullCovered_children_eq {T : RefinementTree α} (hT : IsHullCovered hull T)
    {c : RefinementTree α} (hc : c ∈ T.children) :
    (hull T.rootCell = ⋃ t ∈ T.children, hull t.rootCell) ∧ IsHullCovered hull c := by
  cases T with
  | leaf _ => cases hc
  | redNode p cs => obtain ⟨h1, h2⟩ := (isHullCovered_redNode hull p cs).mp hT; exact ⟨h1, h2 c hc⟩
  | greenNode p cs =>
    obtain ⟨h1, h2⟩ := (isHullCovered_greenNode hull p cs).mp hT; exact ⟨h1, h2 c hc⟩
/-- Every subtree of a hull-covered refinement tree is hull-covered. -/
theorem IsHullCovered.of_isSubtree {S T : RefinementTree α} (hST : S.IsSubtree T)
    (hT : IsHullCovered hull T) : IsHullCovered hull S := by
  induction hST with
  | refl => exact hT
  | child hc _ ih => exact ih (isHullCovered_children_eq hT hc).2
/-- In a hull-covered tree, every point of `hull T.rootCell` lies in `hull cell_c` for some
active leaf `cell_c ∈ T.leaves`. -/
theorem IsHullCovered.exists_mem_leaves {T : RefinementTree α} (hT : IsHullCovered hull T)
    {x : E} (hx : x ∈ hull T.rootCell) : ∃ cell_c ∈ T.leaves, x ∈ hull cell_c := by
  induction T using RefinementTree.induction_on with
  | leaf c => exact ⟨c, by simp, hx⟩
  | redNode c cs ih =>
    obtain ⟨heq, hsub⟩ := (isHullCovered_redNode hull c cs).mp hT
    rw [RefinementTree.rootCell_redNode, heq, mem_iUnion₂] at hx; obtain ⟨t, ht, hxt⟩ := hx
    obtain ⟨cell_c, hmem, hxc⟩ := ih t ht (hsub t ht) hxt
    exact ⟨cell_c, RefinementTree.IsSubtree.mem_leaves (.child ht (.refl _)) hmem, hxc⟩
  | greenNode c cs ih =>
    obtain ⟨heq, hsub⟩ := (isHullCovered_greenNode hull c cs).mp hT
    rw [RefinementTree.rootCell_greenNode, heq, mem_iUnion₂] at hx; obtain ⟨t, ht, hxt⟩ := hx
    obtain ⟨cell_c, hmem, hxc⟩ := ih t ht (hsub t ht) hxt
    exact ⟨cell_c, RefinementTree.IsSubtree.mem_leaves (.child ht (.refl _)) hmem, hxc⟩

/-- **Geometric Point-Location Theorem**: in a hull-covered cycle `RedGreenStep Tc Tf`, for
every fine leaf `cell_f ∈ Tf.leaves`, the height-one coarse subtree `S` of `Tc` satisfies
`hull cell_f ⊆ hull S.rootCell` and every `x ∈ hull cell_f` lies in `hull cell_c` for some
coarse leaf `cell_c ∈ S.leaves` (`⊆ Tc.leaves`). -/
theorem exists_coarse_leaf_of_redGreenStep {Tc Tf : RefinementTree α} (hTc : IsHullCovered hull Tc)
    (hTf : IsHullCovered hull Tf) (hstep : RedGreenStep Tc Tf) {cell_f : α}
    (hf : cell_f ∈ Tf.leaves) : ∃ S : RefinementTree α,
      S.IsSubtree Tc ∧ S.height ≤ 1 ∧ (∀ c ∈ S.leaves, c ∈ Tc.leaves) ∧
        hull cell_f ⊆ hull S.rootCell ∧
        ∀ x ∈ hull cell_f, ∃ cell_c ∈ S.leaves, cell_c ∈ Tc.leaves ∧ x ∈ hull cell_c := by
  obtain ⟨S, Tp, hSTc, hTpTf, hroot, hht, hdisj⟩ :=
    exists_height_le_one_ancestor_of_redGreenStep hstep hf
  have hS : IsHullCovered hull S := hTc.of_isSubtree hSTc
  have hTp : IsHullCovered hull Tp := hTf.of_isSubtree hTpTf
  have hsub : hull cell_f ⊆ hull S.rootCell := by
    rcases hdisj with ⟨_, hSeq, _⟩ | hchild
    · rw [hSeq]; exact Subset.rfl
    · rw [← hroot, (isHullCovered_children_eq hTp hchild).1]
      exact subset_iUnion₂_of_subset (.leaf cell_f) hchild Subset.rfl
  refine ⟨S, hSTc, hht, fun c hc ↦ hSTc.mem_leaves hc, hsub, fun x hx ↦ ?_⟩
  obtain ⟨cell_c, hmem, hxc⟩ := hS.exists_mem_leaves (hsub hx)
  exact ⟨cell_c, hmem, hSTc.mem_leaves hmem, hxc⟩

end HullCovering

/-- Geometric convex-hull domain `convexHull ℝ (Set.range P)` of a tetrahedron `P`. -/
@[expose] def tetraHull (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (Set.range P)
/-- One-level red refinement tree node for tetrahedron `P` and diagonal `d`. -/
@[expose] noncomputable def redTreeNode (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (d : OctaDiagonal) :
    RefinementTree (Fin 4 → EuclideanSpace ℝ (Fin 3)) :=
  .redNode P ((List.finRange 8).map fun m ↦ .leaf (redChild P d m))
/-- One-level green edge-template tree node for tetrahedron `P` and edge `(a, b)`. -/
@[expose] noncomputable def greenEdgeTreeNode (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (a b : Fin 4) :
    RefinementTree (Fin 4 → EuclideanSpace ℝ (Fin 3)) :=
  .greenNode P ((List.finRange 2).map fun m ↦ .leaf (greenEdgeChild P a b m))
/-- One-level green face-template tree node for tetrahedron `P` and opposite vertex `r`. -/
@[expose] noncomputable def greenFaceTreeNode (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (r : Fin 4) :
    RefinementTree (Fin 4 → EuclideanSpace ℝ (Fin 3)) :=
  .greenNode P ((List.finRange 4).map fun m ↦ .leaf (greenFaceChild P r m))
private lemma tetraHull_eq_iUnion_finRange {n : ℕ}
    {P : Fin 4 → EuclideanSpace ℝ (Fin 3)} {f : Fin n → Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (h : (⋃ m : Fin n, convexHull ℝ (Set.range (f m))) = convexHull ℝ (Set.range P)) :
    tetraHull P = ⋃ t ∈ (List.finRange n).map (fun m ↦ RefinementTree.leaf (f m)),
      tetraHull t.rootCell := by
  simp only [tetraHull, ← h]
  ext x; simp only [mem_iUnion, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨_, ⟨m, rfl⟩, hm⟩, fun ⟨_, ⟨m, rfl⟩, hm⟩ ↦ ⟨m, hm⟩⟩
/-- `redTreeNode P d` is hull-covered by `tetraHull`. -/
theorem isHullCovered_redTreeNode (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (d : OctaDiagonal) :
    IsHullCovered tetraHull (redTreeNode P d) := by
  rw [redTreeNode, isHullCovered_redNode]
  exact ⟨tetraHull_eq_iUnion_finRange (iUnion_convexHull_redChild P d), fun t ht ↦
    let ⟨_, _, h⟩ := List.mem_map.mp ht; h ▸ isHullCovered_leaf tetraHull _⟩
/-- `greenEdgeTreeNode P a b` (`a ≠ b`) is hull-covered by `tetraHull`. -/
theorem isHullCovered_greenEdgeTreeNode (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    {a b : Fin 4} (hab : a ≠ b) : IsHullCovered tetraHull (greenEdgeTreeNode P a b) := by
  rw [greenEdgeTreeNode, isHullCovered_greenNode]
  exact ⟨tetraHull_eq_iUnion_finRange (iUnion_convexHull_greenEdgeChild P hab), fun t ht ↦
    let ⟨_, _, h⟩ := List.mem_map.mp ht; h ▸ isHullCovered_leaf tetraHull _⟩
/-- `greenFaceTreeNode P r` is hull-covered by `tetraHull`. -/
theorem isHullCovered_greenFaceTreeNode (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (r : Fin 4) :
    IsHullCovered tetraHull (greenFaceTreeNode P r) := by
  rw [greenFaceTreeNode, isHullCovered_greenNode]
  exact ⟨tetraHull_eq_iUnion_finRange (iUnion_convexHull_greenFaceChild P r), fun t ht ↦
    let ⟨_, _, h⟩ := List.mem_map.mp ht; h ▸ isHullCovered_leaf tetraHull _⟩
/-- Standard unit tetrahedron `(0,0,0), (1,0,0), (0,1,0), (0,0,1)` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def unitRefTetrahedron : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => 0 | 1 => WithLp.toLp 2 ![1, 0, 0]
  | 2 => WithLp.toLp 2 ![0, 1, 0] | 3 => WithLp.toLp 2 ![0, 0, 1]
/-- `unitRefTetrahedron` is affinely independent (`det = 1 ≠ 0`). -/
theorem affineIndependent_unitRefTetrahedron : AffineIndependent ℝ unitRefTetrahedron := by
  rw [affineIndependent_iff_det_tetraEdgeMatrix_ne_zero]
  have hid : tetraEdgeMatrix unitRefTetrahedron = 1 := by
    ext i c; fin_cases i <;> fin_cases c <;> simp [tetraEdgeMatrix_apply, unitRefTetrahedron]
  rw [hid, Matrix.det_one]; exact one_ne_zero
/-- Sharpness witness 1: directly subdividing a green child without coarsening violates
`IsRedGreenTree` and yields height `2 > 1`. -/
theorem exists_direct_green_refinement_height_two :
    ∃ T : RefinementTree (Fin 4 → EuclideanSpace ℝ (Fin 3)),
      ¬ IsRedGreenTree T ∧ 1 < T.height ∧ T.height = 2 := by
  let P := unitRefTetrahedron; let g0 := greenEdgeChild P 0 1 0
  let T : RefinementTree (Fin 4 → EuclideanSpace ℝ (Fin 3)) :=
    .greenNode P [redTreeNode g0 .diag02_13, .leaf (greenEdgeChild P 0 1 1)]
  have hred : (redTreeNode g0 .diag02_13).height = 1 := by
    rw [redTreeNode, RefinementTree.height_redNode, List.map_map,
      RefinementTree.foldr_max_eq_zero_of_forall_zero fun _ hx ↦
        let ⟨_, _, h⟩ := List.mem_map.mp hx; h ▸ RefinementTree.height_leaf _]
  have hht : T.height = 2 := by
    simp only [T, RefinementTree.height_greenNode, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, hred, RefinementTree.height_leaf]; norm_num
  refine ⟨T, fun hT ↦ ?_, by rw [hht]; decide, hht⟩
  dsimp only [T] at hT; cases hT with | greenNode _ _ _ hleaf =>
    obtain ⟨w, hw⟩ := hleaf (redTreeNode g0 .diag02_13) (by simp); cases hw
/-- Sharpness witness 2: two consecutive `RedGreenStep` cycles produce a valid `IsRedGreenTree`
of height `2 > 1`, showing the single-cycle hypothesis is sharp. -/
theorem exists_two_step_redGreenStep_height_two :
    ∃ T₀ T₁ T₂ : RefinementTree (Fin 4 → EuclideanSpace ℝ (Fin 3)),
      RedGreenStep T₀ T₁ ∧ RedGreenStep T₁ T₂ ∧ IsRedGreenTree T₂ ∧ T₂.height = 2 := by
  let P := unitRefTetrahedron; let c0 := redChild P .diag02_13 0
  let tail := (List.finRange 7).map (fun j ↦ redChild P .diag02_13 j.succ)
  let gs := (List.finRange 2).map (greenEdgeChild c0 0 1)
  let T₀ : RefinementTree (Fin 4 → EuclideanSpace ℝ (Fin 3)) := .leaf P
  let T₁ : RefinementTree (Fin 4 → EuclideanSpace ℝ (Fin 3)) := .redNode P ((c0 :: tail).map .leaf)
  let ts' : List (RefinementTree (Fin 4 → EuclideanSpace ℝ (Fin 3))) :=
    .greenNode c0 (gs.map .leaf) :: tail.map .leaf
  let T₂ : RefinementTree (Fin 4 → EuclideanSpace ℝ (Fin 3)) := .redNode P ts'
  have hstep01 : RedGreenStep T₀ T₁ := .refineLeafRed P (c0 :: tail) (by simp)
  have htail : List.Forall₂ RedGreenStep (tail.map .leaf) (tail.map .leaf) :=
    List.forall₂_same.mpr fun _ ht ↦ let ⟨_, _, h⟩ := List.mem_map.mp ht; h ▸ .keepLeaf _
  have hstep12 : RedGreenStep T₁ T₂ := .congrRed P ((c0 :: tail).map .leaf) ts' (by simp)
    (List.Forall₂.cons (.refineLeafGreen c0 gs (by simp [gs])) htail)
  have hvalid₂ : IsRedGreenTree T₂ :=
    isRedGreenTree_of_redGreenStep (isRedGreenTree_of_redGreenStep (isRedGreenTree_leaf P) hstep01)
      hstep12
  have hz : ∀ x ∈ (tail.map RefinementTree.leaf).map RefinementTree.height, x = 0 := fun _ hx ↦
    let ⟨_, ht, h1⟩ := List.mem_map.mp hx; let ⟨_, _, h2⟩ := List.mem_map.mp ht
    h1 ▸ h2 ▸ RefinementTree.height_leaf _
  have hht₂ : T₂.height = 2 := by
    simp only [T₂, ts', RefinementTree.height_redNode, List.map_cons, List.foldr_cons,
      RefinementTree.height_greenNode_map_leaf, RefinementTree.foldr_max_eq_zero_of_forall_zero hz]
    norm_num
  exact ⟨T₀, T₁, T₂, hstep01, hstep12, hvalid₂, hht₂⟩

end RefinementTrees

end PaperLib.FiniteElement
