module

public import PaperLib.Combinatorics.Polytope.PolygonTriangulation.Basic
public import Mathlib.Data.Tree.Basic

/-!
# Bijection Between Polygon Triangulations and Planar Binary Trees

Canonical recursive bijection between triangulations of a convex `(m + 2)`-gon
(`PaperLib.PolygonTriangulation (m + 2)`) and unlabeled binary trees with `m` internal nodes
(`{ b : BinaryTree Unit // b.numNodes = m }`), constructed via base-edge triangle decomposition
(`PaperLib.PolygonTriangulation.baseTriangleEquiv`).

## Main definitions

- `PaperLib.PolygonTriangulation.equivBinaryTree`: canonical equivalence
  `PolygonTriangulation (m + 2) ≃ { b : BinaryTree Unit // b.numNodes = m }`.

## Main results

- `PaperLib.PolygonTriangulation.equivBinaryTree_zero`,
  `PaperLib.PolygonTriangulation.equivBinaryTree_symm_nil`,
  `PaperLib.PolygonTriangulation.equivBinaryTree_succ`,
  `PaperLib.PolygonTriangulation.equivBinaryTree_symm_node`:
  base and recursive evaluation equations.
- `PaperLib.PolygonTriangulation.card_polygonTriangulation_eq_card_binaryTree`,
  `PaperLib.PolygonTriangulation.card_binaryTree_numNodes_eq_catalan`: cardinality equality between
  `(m + 2)`-gon triangulations and `m`-node binary trees, matching the Catalan number `catalan m`.

## References

- R. P. Stanley, *Catalan Numbers*, Cambridge University Press (2015),
  DOI `10.1017/cbo9781139871495`.
- J.-L. Loday and M. O. Ronco, *Hopf algebra of the planar binary trees*, Advances in Mathematics
  **139** (1998), 293–309, DOI `10.1006/aima.1998.1759`.
- D. D. Sleator, R. E. Tarjan, and W. P. Thurston, *Rotation distance, triangulations, and
  hyperbolic geometry*, Journal of the American Mathematical Society **1** (1988), 647–681,
  DOI `10.1090/s0894-0347-1988-0928904-4`.
-/

public section

namespace PaperLib.PolygonTriangulation

private def binaryTreeZeroEquiv :
    PolygonTriangulation 2 ≃ { b : BinaryTree Unit // b.numNodes = 0 } where
  toFun _ := ⟨.nil, rfl⟩
  invFun _ := ⟨∅, by simp, by simp⟩
  left_inv T := PolygonTriangulation.ext (Finset.card_eq_zero.mp T.card_diagonals).symm
  right_inv
    | ⟨.nil, _⟩ => rfl
    | ⟨.node _ _ _, hb⟩ => by simp [BinaryTree.numNodes] at hb

private def binaryTreeNodeEquiv (r : ℕ) :
    (Σ k : Fin (r + 1),
      { b : BinaryTree Unit // b.numNodes = k.val } ×
        { b : BinaryTree Unit // b.numNodes = r - k.val }) ≃
      { b : BinaryTree Unit // b.numNodes = r + 1 } where
  toFun p :=
    ⟨BinaryTree.node () p.2.1.1 p.2.2.1, by
      simp only [BinaryTree.numNodes, p.2.1.2, p.2.2.2]
      have := p.1.isLt
      omega⟩
  invFun
    | ⟨.nil, hb⟩ => False.elim (by simp at hb)
    | ⟨.node _ l r', hb⟩ =>
      ⟨⟨l.numNodes, by simp only [BinaryTree.numNodes] at hb; omega⟩,
        ⟨l, rfl⟩,
        ⟨r', by simp only [BinaryTree.numNodes] at hb ⊢; omega⟩⟩
  left_inv
    | ⟨⟨kv, _⟩, ⟨_, hl⟩, ⟨_, _⟩⟩ => by
      have hkv : _ = kv := hl
      subst hkv
      rfl
  right_inv
    | ⟨.nil, hb⟩ => by simp at hb
    | ⟨.node u _ _, _⟩ => by cases u; rfl

private def equivBinaryTreeStep (r : ℕ)
    (ih : ∀ k ≤ r, PolygonTriangulation (k + 2) ≃ { b : BinaryTree Unit // b.numNodes = k }) :
    PolygonTriangulation (r + 3) ≃ { b : BinaryTree Unit // b.numNodes = r + 1 } :=
  (baseTriangleEquiv (show 3 ≤ r + 3 by omega)).trans
    ((Equiv.sigmaCongrRight fun k : Fin (r + 1) ↦
        (ih k.val (Nat.le_of_lt_succ k.isLt)).prodCongr
          ((Equiv.cast (congrArg PolygonTriangulation
              (show (r + 3) - 1 - k.val = (r - k.val) + 2 by omega))).trans
            (ih (r - k.val) (Nat.sub_le r k.val)))).trans
      (binaryTreeNodeEquiv r))

/-- Canonical bijection between triangulations of a convex `(m + 2)`-gon and planar binary trees
with `m` internal nodes, constructed recursively by splitting along the triangle incident to the
base edge `(0, m + 1)`. -/
def equivBinaryTree :
    (m : ℕ) → PolygonTriangulation (m + 2) ≃ { b : BinaryTree Unit // b.numNodes = m }
  | 0 => binaryTreeZeroEquiv
  | r + 1 => equivBinaryTreeStep r fun k _ ↦ equivBinaryTree k
termination_by m => m
decreasing_by
  exact Nat.lt_succ_of_le ‹_›

/-- At `m = 0` (a `2`-gon), `equivBinaryTree 0` sends every triangulation to the empty binary tree
`.nil`. -/
@[simp] theorem equivBinaryTree_zero (T : PolygonTriangulation 2) :
    (equivBinaryTree 0 T).1 = .nil := by
  rw [equivBinaryTree.eq_1]; rfl

/-- The inverse of `equivBinaryTree 0` sends `.nil` to the unique triangulation of the `2`-gon,
whose diagonal set is empty. -/
@[simp] theorem equivBinaryTree_symm_nil :
    ((equivBinaryTree 0).symm ⟨.nil, rfl⟩).diagonals = ∅ :=
  Finset.card_eq_zero.mp ((equivBinaryTree 0).symm ⟨.nil, rfl⟩).card_diagonals

/-- Recursive forward formula: `equivBinaryTree (r + 1)` splits a triangulation along its base
triangle via `baseTriangleEquiv` and combines the resulting left and right subtrees under a
root node. -/
theorem equivBinaryTree_succ (r : ℕ) (T : PolygonTriangulation (r + 3)) :
    (equivBinaryTree (r + 1) T).1 =
      BinaryTree.node ()
        (equivBinaryTree (baseTriangleEquiv (by omega) T).1.val
          (baseTriangleEquiv (by omega) T).2.1).1
        (equivBinaryTree (r - (baseTriangleEquiv (by omega) T).1.val)
          (Equiv.cast (congrArg PolygonTriangulation (by omega))
            (baseTriangleEquiv (by omega) T).2.2)).1 := by
  rw [equivBinaryTree.eq_2]; rfl

/-- Recursive inverse formula: `(equivBinaryTree (r + 1)).symm` reconstructs an `(r + 3)`-gon
triangulation from left and right subtrees of sizes `k` and `r - k` via
`(baseTriangleEquiv _).symm`. -/
theorem equivBinaryTree_symm_node (r : ℕ) (k : Fin (r + 1))
    (b₁ : { b : BinaryTree Unit // b.numNodes = k.val })
    (b₂ : { b : BinaryTree Unit // b.numNodes = r - k.val }) :
    (equivBinaryTree (r + 1)).symm
        ⟨BinaryTree.node () b₁.1 b₂.1, by simp [BinaryTree.numNodes, b₁.2, b₂.2]; omega⟩ =
      (baseTriangleEquiv (by omega)).symm
        ⟨k, (equivBinaryTree k.val).symm b₁,
          Equiv.cast (congrArg PolygonTriangulation (by omega))
            ((equivBinaryTree (r - k.val)).symm b₂)⟩ := by
  rcases k with ⟨kv, _⟩
  rcases b₁ with ⟨t₁, ht₁⟩
  have hkv : t₁.numNodes = kv := ht₁
  subst hkv
  rw [equivBinaryTree.eq_2]
  rfl

/-- Scoped `Fintype` structure on `{ b : BinaryTree Unit // b.numNodes = m }` transported from
`PolygonTriangulation (m + 2)` via `equivBinaryTree m`. -/
scoped instance instFintypeBinaryTreeNumNodes (m : ℕ) :
    Fintype { b : BinaryTree Unit // b.numNodes = m } :=
  Fintype.ofEquiv (PolygonTriangulation (m + 2)) (equivBinaryTree m)

/-- The number of triangulations of a convex `(m + 2)`-gon equals the number of unlabeled planar
binary trees with `m` internal nodes. -/
theorem card_polygonTriangulation_eq_card_binaryTree (m : ℕ)
    [Fintype { b : BinaryTree Unit // b.numNodes = m }] :
    Fintype.card (PolygonTriangulation (m + 2)) =
      Fintype.card { b : BinaryTree Unit // b.numNodes = m } :=
  Fintype.card_congr (equivBinaryTree m)

/-- The number of unlabeled planar binary trees with `m` internal nodes equals `catalan m`. -/
theorem card_binaryTree_numNodes_eq_catalan (m : ℕ)
    [Fintype { b : BinaryTree Unit // b.numNodes = m }] :
    Fintype.card { b : BinaryTree Unit // b.numNodes = m } = catalan m := by
  rw [← card_polygonTriangulation_eq_card_binaryTree m]
  simpa using card_polygonTriangulation (n := m + 2) (by omega)

end PaperLib.PolygonTriangulation
end
