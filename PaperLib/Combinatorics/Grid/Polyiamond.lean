module

public import PaperLib.Combinatorics.Grid.ArchimedeanGrid.TriangularSubgrids
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Planar Triangular-Lattice Polyiamonds, Hexagonal Layers, and Spanning-Tree Bounds

This module develops the combinatorial foundation of planar triangular-lattice polyiamonds
($n$-iamonds) on the equilateral triangular tiling of the plane. Each tile is represented by its
strip coordinates `(s1, s2, isUp) : TriTile` with third strip coordinate
`s3 := if isUp then s2 - s1 else s2 - s1 - 1`. The edge-adjacency dual graph `triTileGraph` is
$3$-regular, bipartite, connected, and canonically graph-isomorphic to
`PaperLib.SimpleGraph.hexagonalGrid`.

## Main declarations
- `Combinatorics.Grid.TriTile`, `Combinatorics.Grid.TriTile.s3`,
  `Combinatorics.Grid.triTileGraph`, `Combinatorics.Grid.triTileNeighbors`,
  `Combinatorics.Grid.triTileGraphIsoHexagonalGrid`: triangular-lattice tiles, $3$-regular
  edge-adjacency dual graph, and canonical graph isomorphism with
  `PaperLib.SimpleGraph.hexagonalGrid`.
- `Combinatorics.Grid.polyiamondGraph`, `Combinatorics.Grid.IsPolyiamond`,
  `Combinatorics.Grid.IsNiamond`, `Combinatorics.Grid.polyiamondGraphMapIso`: induced dual graphs,
  connected polyiamonds, $n$-iamonds, and automorphism invariance.
- `Combinatorics.Grid.polyiamondInternalEdges`, `Combinatorics.Grid.polyiamondExposedBoundary`,
  `Combinatorics.Grid.polyiamondPerimeter`,
  `Combinatorics.Grid.two_mul_polyiamondInternalEdges_add_polyiamondPerimeter`: internal shared
  edges, exposed boundary edges, perimeter, and the handshaking identity $2b(P) + p(P) = 3|P|$.
- `Combinatorics.Grid.card_sub_one_le_polyiamondInternalEdges`,
  `Combinatorics.Grid.rowPolyiamond`,
  `Combinatorics.Grid.isLeast_polyiamondInternalEdges_isNiamond`: spanning-tree lower bound
  $b(P) \ge |P| - 1$, explicit row $n$-iamonds attaining $b = n - 1$, and tree characterization
  when $b(P) = |P| - 1$.
- `Combinatorics.Grid.hexPolyiamond`, `Combinatorics.Grid.hexLayer`,
  `Combinatorics.Grid.card_hexPolyiamond`, `Combinatorics.Grid.card_hexLayer`,
  `Combinatorics.Grid.card_hexLayer_up`, `Combinatorics.Grid.card_hexLayer_down`,
  `Combinatorics.Grid.polyiamondPerimeter_hexPolyiamond`: regular hexagons $\mathrm{Hex}_k$ of
  size $6k^2$ and perimeter $6k$, and concentric hexagonal layers $L_k$ of size $12k - 6$ evenly
  split into $6k - 3$ up-triangles and $6k - 3$ down-triangles.
-/

@[expose] public section

namespace Combinatorics.Grid

section TriTileGraph

/-- A unit equilateral triangle tile in the planar triangular tiling, oriented so that each tile
has a horizontal edge. `s1` indexes the horizontal strip, `s2` indexes the `/`-strip, and `isUp`
is `true` for an up-triangle (horizontal edge at the base) and `false` for a down-triangle
(horizontal edge on top). -/
@[ext]
structure TriTile where
  /-- Horizontal strip index. -/
  s1 : ℤ
  /-- `/`-diagonal strip index. -/
  s2 : ℤ
  /-- Orientation: `true` for an up-triangle, `false` for a down-triangle. -/
  isUp : Bool
  deriving DecidableEq, Repr

/-- `TriTile` is nonempty. -/
instance instNonemptyTriTile : Nonempty TriTile := ⟨⟨0, 0, true⟩⟩

/-- The third (`\`-diagonal) strip coordinate of a `TriTile`, equal to `s2 - s1` for up-triangles
and `s2 - s1 - 1` for down-triangles. -/
def TriTile.s3 (t : TriTile) : ℤ :=
  if t.isUp then t.s2 - t.s1 else t.s2 - t.s1 - 1

/-- Definitional unfolding of `Combinatorics.Grid.TriTile.s3`. -/
lemma TriTile.s3_def (t : TriTile) :
    t.s3 = if t.isUp then t.s2 - t.s1 else t.s2 - t.s1 - 1 := rfl

/-- `s3` on an up-triangle. -/
@[simp] lemma TriTile.s3_up (s1 s2 : ℤ) : (TriTile.mk s1 s2 true).s3 = s2 - s1 := rfl

/-- `s3` on a down-triangle. -/
@[simp] lemma TriTile.s3_down (s1 s2 : ℤ) : (TriTile.mk s1 s2 false).s3 = s2 - s1 - 1 := rfl

/-- Two tiles with the same orientation and matching `(s1, s3)` are equal. -/
lemma TriTile.ext_s1_s3 {t₁ t₂ : TriTile} (h1 : t₁.s1 = t₂.s1) (h3 : t₁.s3 = t₂.s3)
    (hu : t₁.isUp = t₂.isUp) : t₁ = t₂ := by
  cases t₁ with | mk a1 a2 au =>
  cases t₂ with | mk b1 b2 bu =>
  simp only [TriTile.s3_def] at h1 h3 hu
  subst h1; subst hu
  cases au <;> simp only [↓reduceIte, Bool.false_eq_true] at h3 <;>
    exact TriTile.ext rfl (by dsimp at h3 ⊢; omega) rfl

/-- The three edge-adjacent neighbor tiles of `t` in the triangular tiling. -/
def triTileNeighbors (t : TriTile) : Finset TriTile :=
  if t.isUp then
    {⟨t.s1 - 1, t.s2, false⟩, ⟨t.s1, t.s2 + 1, false⟩, ⟨t.s1, t.s2, false⟩}
  else
    {⟨t.s1 + 1, t.s2, true⟩, ⟨t.s1, t.s2 - 1, true⟩, ⟨t.s1, t.s2, true⟩}

/-- Definitional unfolding of `Combinatorics.Grid.triTileNeighbors`. -/
lemma triTileNeighbors_def (t : TriTile) :
    triTileNeighbors t =
      if t.isUp then
        {⟨t.s1 - 1, t.s2, false⟩, ⟨t.s1, t.s2 + 1, false⟩, ⟨t.s1, t.s2, false⟩}
      else
        {⟨t.s1 + 1, t.s2, true⟩, ⟨t.s1, t.s2 - 1, true⟩, ⟨t.s1, t.s2, true⟩} := rfl

/-- Explicit neighbors of an up-triangle. -/
@[simp] lemma triTileNeighbors_up (s1 s2 : ℤ) :
    triTileNeighbors ⟨s1, s2, true⟩ =
      {⟨s1 - 1, s2, false⟩, ⟨s1, s2 + 1, false⟩, ⟨s1, s2, false⟩} := rfl

/-- Explicit neighbors of a down-triangle. -/
@[simp] lemma triTileNeighbors_down (s1 s2 : ℤ) :
    triTileNeighbors ⟨s1, s2, false⟩ =
      {⟨s1 + 1, s2, true⟩, ⟨s1, s2 - 1, true⟩, ⟨s1, s2, true⟩} := rfl

/-- Every triangular-lattice tile has exactly $3$ edge-adjacent neighbors. -/
@[simp] lemma card_triTileNeighbors (t : TriTile) : (triTileNeighbors t).card = 3 := by
  cases t with | mk s1 s2 u =>
  cases u
  · rw [triTileNeighbors_down]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, TriTile.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, TriTile.mk.injEq]; omega
  · rw [triTileNeighbors_up]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, TriTile.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, TriTile.mk.injEq]; omega

/-- Adjacency predicate on `TriTile`: two tiles share an edge if and only if they have opposite
orientations and match one of the three edge-sharing coordinate offsets. -/
def triTileAdj (t₁ t₂ : TriTile) : Prop :=
  t₂ ∈ triTileNeighbors t₁

/-- Definitional unfolding of `Combinatorics.Grid.triTileAdj`. -/
lemma triTileAdj_def (t₁ t₂ : TriTile) : triTileAdj t₁ t₂ = (t₂ ∈ triTileNeighbors t₁) := rfl

/-- Symmetry of `triTileAdj`. -/
lemma triTileAdj_symm {t₁ t₂ : TriTile} (h : triTileAdj t₁ t₂) : triTileAdj t₂ t₁ := by
  cases t₁ with | mk a1 a2 au =>
  cases t₂ with | mk b1 b2 bu =>
  cases au <;> cases bu <;>
    simp only [triTileAdj_def, triTileNeighbors_up, triTileNeighbors_down, Finset.mem_insert,
      Finset.mem_singleton, TriTile.mk.injEq, and_false, or_self, Bool.false_eq_true,
      Bool.true_eq_false] at h ⊢
  · rcases h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp
  · rcases h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp

/-- Irreflexivity of `triTileAdj`. -/
lemma triTileAdj_irrefl (t : TriTile) : ¬ triTileAdj t t := by
  cases t with | mk s1 s2 u =>
  cases u <;> simp [triTileAdj_def]

/-- The edge-adjacency dual graph on triangular-lattice tiles `TriTile`. -/
def triTileGraph : SimpleGraph TriTile where
  Adj := triTileAdj
  symm := ⟨fun _ _ h ↦ triTileAdj_symm h⟩
  loopless := ⟨triTileAdj_irrefl⟩

/-- Definitional unfolding of `Combinatorics.Grid.triTileGraph`. -/
lemma triTileGraph_def :
    triTileGraph =
      { Adj := triTileAdj
        symm := ⟨fun _ _ h ↦ triTileAdj_symm h⟩
        loopless := ⟨triTileAdj_irrefl⟩ } := rfl

/-- Adjacency in `triTileGraph` coincides with membership in `triTileNeighbors`. -/
@[simp] lemma triTileGraph_adj {t₁ t₂ : TriTile} :
    triTileGraph.Adj t₁ t₂ ↔ t₂ ∈ triTileNeighbors t₁ := Iff.rfl

/-- Adjacency in `triTileGraph` is decidable. -/
instance instDecidableRelTriTileGraphAdj : DecidableRel triTileGraph.Adj :=
  fun t₁ t₂ ↦ inferInstanceAs (Decidable (t₂ ∈ triTileNeighbors t₁))

/-- Adjacent tiles in `triTileGraph` have opposite orientations. -/
lemma isUp_ne_of_triTileGraph_adj {t₁ t₂ : TriTile} (h : triTileGraph.Adj t₁ t₂) :
    t₁.isUp ≠ t₂.isUp := by
  cases t₁ with | mk a1 a2 au =>
  cases t₂ with | mk b1 b2 bu =>
  cases au <;> cases bu <;> simp at h ⊢

/-- Coordinate characterization of adjacency in `triTileGraph`: two tiles are adjacent iff they have
opposite orientations and share two of `(s1, s2, s3)` while differing by `1` in the remaining
coordinate (with the up-tile larger in `s1, s3` and smaller in `s2`). -/
lemma triTileGraph_adj_iff_coords {t₁ t₂ : TriTile} :
    triTileGraph.Adj t₁ t₂ ↔
      (t₁.isUp = true ∧ t₂.isUp = false ∧
        ((t₂.s1 = t₁.s1 - 1 ∧ t₂.s2 = t₁.s2 ∧ t₂.s3 = t₁.s3) ∨
         (t₂.s1 = t₁.s1 ∧ t₂.s2 = t₁.s2 + 1 ∧ t₂.s3 = t₁.s3) ∨
         (t₂.s1 = t₁.s1 ∧ t₂.s2 = t₁.s2 ∧ t₂.s3 = t₁.s3 - 1))) ∨
      (t₁.isUp = false ∧ t₂.isUp = true ∧
        ((t₂.s1 = t₁.s1 + 1 ∧ t₂.s2 = t₁.s2 ∧ t₂.s3 = t₁.s3) ∨
         (t₂.s1 = t₁.s1 ∧ t₂.s2 = t₁.s2 - 1 ∧ t₂.s3 = t₁.s3) ∨
         (t₂.s1 = t₁.s1 ∧ t₂.s2 = t₁.s2 ∧ t₂.s3 = t₁.s3 + 1))) := by
  cases t₁ with | mk a1 a2 au =>
  cases t₂ with | mk b1 b2 bu =>
  cases au <;> cases bu <;> simp only [triTileGraph_adj, triTileNeighbors_up, triTileNeighbors_down,
    Finset.mem_insert, Finset.mem_singleton, TriTile.mk.injEq, TriTile.s3_up, TriTile.s3_down,
    Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, and_false, or_false,
    false_or]
  · constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> [left; right; right] <;> omega
  · constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> [left; right; right] <;> omega

/-- Each vertex of `triTileGraph` has finite neighbor set equal to `triTileNeighbors`. -/
instance instFintypeTriTileGraphNeighborSet (t : TriTile) :
    Fintype (triTileGraph.neighborSet t) :=
  Fintype.ofFinset (triTileNeighbors t) (fun _ ↦ by simp [SimpleGraph.mem_neighborSet])

/-- The neighbor finset of `t` in `triTileGraph` is `triTileNeighbors t`. -/
@[simp] lemma triTileGraph_neighborFinset (t : TriTile) :
    triTileGraph.neighborFinset t = triTileNeighbors t := by
  ext x; simp

/-- `triTileGraph` is $3$-regular. -/
theorem triTileGraph_degree (t : TriTile) : triTileGraph.degree t = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, triTileGraph_neighborFinset,
    card_triTileNeighbors]

/-- `triTileGraph` is regular of degree $3$. -/
theorem isRegularOfDegree_triTileGraph : triTileGraph.IsRegularOfDegree 3 :=
  triTileGraph_degree

/-- Forward map from `TriTile` to `PaperLib.SimpleGraph.HexagonalVertex`. -/
def triTileToHex (t : TriTile) : PaperLib.SimpleGraph.HexagonalVertex :=
  ⟨(t.s1 + t.s2, 2 * t.s1 - t.s2 + if t.isUp then 1 else 2), by
    cases t.isUp <;> simp <;> omega⟩

/-- Definitional unfolding of `Combinatorics.Grid.triTileToHex`. -/
lemma triTileToHex_def (t : TriTile) :
    (triTileToHex t).coords =
      (t.s1 + t.s2, 2 * t.s1 - t.s2 + if t.isUp then 1 else 2) := rfl

/-- Inverse map from `PaperLib.SimpleGraph.HexagonalVertex` to `TriTile`. -/
def hexToTriTile (v : PaperLib.SimpleGraph.HexagonalVertex) : TriTile :=
  if (v.coords.1 + v.coords.2) % 3 = 1 then
    let s1 := (v.coords.1 + v.coords.2 - 1) / 3
    ⟨s1, v.coords.1 - s1, true⟩
  else
    let s1 := (v.coords.1 + v.coords.2 - 2) / 3
    ⟨s1, v.coords.1 - s1, false⟩

/-- Canonical graph isomorphism `triTileGraph ≃g PaperLib.SimpleGraph.hexagonalGrid`. -/
def triTileGraphIsoHexagonalGrid : triTileGraph ≃g PaperLib.SimpleGraph.hexagonalGrid where
  toFun := triTileToHex
  invFun := hexToTriTile
  left_inv t := by
    cases t with | mk s1 s2 u =>
    cases u <;> simp only [triTileToHex, hexToTriTile, Bool.false_eq_true, ↓reduceIte]
    · have hmod : (s1 + s2 + (2 * s1 - s2 + 2)) % 3 = 2 := by omega
      have hdiv : (s1 + s2 + (2 * s1 - s2 + 2) - 2) / 3 = s1 := by omega
      simp [hmod, hdiv]
    · have hmod : (s1 + s2 + (2 * s1 - s2 + 1)) % 3 = 1 := by omega
      have hdiv : (s1 + s2 + (2 * s1 - s2 + 1) - 1) / 3 = s1 := by omega
      simp [hmod, hdiv]
  right_inv v := by
    rcases v with ⟨⟨a, b⟩, hv⟩
    change (a + b) % 3 ≠ 0 at hv
    dsimp only [hexToTriTile, triTileToHex]
    by_cases h1 : (a + b) % 3 = 1
    · simp only [h1, ↓reduceIte]
      exact PaperLib.SimpleGraph.HexagonalVertex.ext
        (Prod.ext (by dsimp; omega) (by dsimp; omega))
    · simp only [h1, ↓reduceIte, Bool.false_eq_true]
      exact PaperLib.SimpleGraph.HexagonalVertex.ext
        (Prod.ext (by dsimp; omega) (by dsimp; omega))
  map_rel_iff' {t₁ t₂} := by
    cases t₁ with | mk a1 a2 au =>
    cases t₂ with | mk b1 b2 bu =>
    change PaperLib.SimpleGraph.hexagonalGrid.Adj
        (triTileToHex ⟨a1, a2, au⟩) (triTileToHex ⟨b1, b2, bu⟩) ↔
      triTileGraph.Adj ⟨a1, a2, au⟩ ⟨b1, b2, bu⟩
    rw [PaperLib.SimpleGraph.hexagonalGrid_adj, SimpleGraph.triangularLatticeGraph_adj,
      triangularDist_def, triTileToHex_def, triTileToHex_def, Prod.mk_sub_mk,
      triangularNorm_mk, triTileGraph_adj]
    cases au <;> cases bu <;>
      simp only [triTileNeighbors_up, triTileNeighbors_down, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, Finset.mem_insert, Finset.mem_singleton,
        TriTile.mk.injEq, and_false, or_self, and_true]
    · exact ⟨fun h ↦ by omega, False.elim⟩
    · constructor
      · intro h
        have h' : (b1 = a1 + 1 ∧ b2 = a2) ∨ (b1 = a1 ∧ b2 = a2 - 1) ∨ (b1 = a1 ∧ b2 = a2) := by
          omega
        exact h'
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    · constructor
      · intro h
        have h' : (b1 = a1 - 1 ∧ b2 = a2) ∨ (b1 = a1 ∧ b2 = a2 + 1) ∨ (b1 = a1 ∧ b2 = a2) := by
          omega
        exact h'
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    · exact ⟨fun h ↦ by omega, False.elim⟩

/-- `triTileGraph` is connected. -/
theorem connected_triTileGraph : triTileGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  suffices h0 : ∀ t : TriTile, triTileGraph.Reachable ⟨0, 0, true⟩ t from
    (h0 u).symm.trans (h0 v)
  intro ⟨s1, s2, u⟩
  have step_s1_inc : ∀ a b : ℤ, triTileGraph.Reachable ⟨a, b, true⟩ ⟨a + 1, b, true⟩ := fun a b ↦
    SimpleGraph.Reachable.trans
      (SimpleGraph.Adj.reachable (by simp : triTileGraph.Adj ⟨a, b, true⟩ ⟨a, b, false⟩))
      (SimpleGraph.Adj.reachable (by simp : triTileGraph.Adj ⟨a, b, false⟩ ⟨a + 1, b, true⟩))
  have step_s2_inc : ∀ a b : ℤ, triTileGraph.Reachable ⟨a, b, true⟩ ⟨a, b + 1, true⟩ := fun a b ↦
    SimpleGraph.Reachable.trans
      (SimpleGraph.Adj.reachable (by simp : triTileGraph.Adj ⟨a, b, true⟩ ⟨a, b + 1, false⟩))
      (SimpleGraph.Adj.reachable (by simp : triTileGraph.Adj ⟨a, b + 1, false⟩ ⟨a, b + 1, true⟩))
  have reach_s1 : ∀ a : ℤ, triTileGraph.Reachable ⟨0, 0, true⟩ ⟨a, 0, true⟩ := by
    intro a
    refine Int.induction_on a (SimpleGraph.Reachable.refl _) ?_ ?_
    · intro n ih; exact ih.trans (step_s1_inc n 0)
    · intro n ih
      have h := (step_s1_inc (-(n : ℤ) - 1) 0).symm
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h
      exact ih.trans h
  have reach_s2 : ∀ a b : ℤ, triTileGraph.Reachable ⟨a, 0, true⟩ ⟨a, b, true⟩ := by
    intro a b
    refine Int.induction_on b (SimpleGraph.Reachable.refl _) ?_ ?_
    · intro n ih; exact ih.trans (step_s2_inc a n)
    · intro n ih
      have h := (step_s2_inc a (-(n : ℤ) - 1)).symm
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h
      exact ih.trans h
  have hup : triTileGraph.Reachable ⟨0, 0, true⟩ ⟨s1, s2, true⟩ :=
    (reach_s1 s1).trans (reach_s2 s1 s2)
  cases u
  · exact hup.trans (SimpleGraph.Adj.reachable (by simp))
  · exact hup

end TriTileGraph

section PolyiamondBasics

/-- The induced dual graph of a finite set of triangular-lattice tiles `P`. -/
def polyiamondGraph (P : Finset TriTile) : SimpleGraph P :=
  triTileGraph.induce (P : Set TriTile)

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondGraph`. -/
lemma polyiamondGraph_def (P : Finset TriTile) :
    polyiamondGraph P = triTileGraph.induce (P : Set TriTile) := rfl

/-- Adjacency in `polyiamondGraph P` is inherited from `triTileGraph`. -/
@[simp] lemma polyiamondGraph_adj {P : Finset TriTile} {u v : P} :
    (polyiamondGraph P).Adj u v ↔ triTileGraph.Adj u.1 v.1 := Iff.rfl

/-- Adjacency in `polyiamondGraph P` is decidable. -/
instance instDecidableRelPolyiamondGraphAdj (P : Finset TriTile) :
    DecidableRel (polyiamondGraph P).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (triTileGraph.Adj u.1 v.1))

/-- A finite set of triangular tiles `P` is a *polyiamond* if its dual graph is connected (which in
particular requires `P` to be nonempty). -/
def IsPolyiamond (P : Finset TriTile) : Prop :=
  (polyiamondGraph P).Connected

/-- Definitional unfolding of `Combinatorics.Grid.IsPolyiamond`. -/
lemma isPolyiamond_def (P : Finset TriTile) :
    IsPolyiamond P = (polyiamondGraph P).Connected := rfl

/-- Characterization of `IsPolyiamond P`. -/
lemma isPolyiamond_iff {P : Finset TriTile} :
    IsPolyiamond P ↔ (polyiamondGraph P).Connected := Iff.rfl

/-- Every polyiamond is nonempty. -/
lemma IsPolyiamond.nonempty {P : Finset TriTile} (hP : IsPolyiamond P) : P.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := SimpleGraph.Connected.nonempty hP
  exact ⟨v, hv⟩

/-- Every polyiamond has cardinality at least $1$. -/
lemma IsPolyiamond.one_le_card {P : Finset TriTile} (hP : IsPolyiamond P) : 1 ≤ P.card :=
  Finset.one_le_card.mpr hP.nonempty

/-- A finite set of triangular tiles `P` is an *$n$-iamond* if it is a polyiamond with `n` tiles. -/
def IsNiamond (n : ℕ) (P : Finset TriTile) : Prop :=
  IsPolyiamond P ∧ P.card = n

/-- Definitional unfolding of `Combinatorics.Grid.IsNiamond`. -/
lemma isNiamond_def (n : ℕ) (P : Finset TriTile) :
    IsNiamond n P = (IsPolyiamond P ∧ P.card = n) := rfl

/-- Characterization of `IsNiamond n P`. -/
lemma isNiamond_iff {n : ℕ} {P : Finset TriTile} :
    IsNiamond n P ↔ IsPolyiamond P ∧ P.card = n := Iff.rfl

/-- Extracting `IsPolyiamond` from `IsNiamond`. -/
lemma IsNiamond.isPolyiamond {n : ℕ} {P : Finset TriTile} (hP : IsNiamond n P) :
    IsPolyiamond P := hP.1

/-- Extracting cardinality from `IsNiamond`. -/
lemma IsNiamond.card_eq {n : ℕ} {P : Finset TriTile} (hP : IsNiamond n P) : P.card = n := hP.2

/-- Every $n$-iamond has $n \ge 1$. -/
lemma IsNiamond.pos {n : ℕ} {P : Finset TriTile} (hP : IsNiamond n P) : 1 ≤ n := by
  rw [← hP.card_eq]; exact hP.isPolyiamond.one_le_card

/-- The number of internal shared edges $b(P)$ of a tile configuration `P`, equal to the number of
edges in its dual graph `polyiamondGraph P`. -/
def polyiamondInternalEdges (P : Finset TriTile) : ℕ :=
  (polyiamondGraph P).edgeFinset.card

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondInternalEdges`. -/
lemma polyiamondInternalEdges_def (P : Finset TriTile) :
    polyiamondInternalEdges P = (polyiamondGraph P).edgeFinset.card := rfl

/-- The exposed boundary of `P`: directed pairs `(u, w)` with `u ∈ P`, `w ∉ P`, and `u ~ w`. -/
def polyiamondExposedBoundary (P : Finset TriTile) : Finset (TriTile × TriTile) :=
  P.biUnion fun u ↦ ((triTileNeighbors u).filter (· ∉ P)).image fun w ↦ (u, w)

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondExposedBoundary`. -/
lemma polyiamondExposedBoundary_def (P : Finset TriTile) :
    polyiamondExposedBoundary P =
      P.biUnion fun u ↦ ((triTileNeighbors u).filter (· ∉ P)).image fun w ↦ (u, w) := rfl

/-- Membership characterization for `polyiamondExposedBoundary`. -/
@[simp] lemma mem_polyiamondExposedBoundary {P : Finset TriTile} {e : TriTile × TriTile} :
    e ∈ polyiamondExposedBoundary P ↔ e.1 ∈ P ∧ e.2 ∉ P ∧ triTileGraph.Adj e.1 e.2 := by
  rcases e with ⟨u, w⟩
  simp only [polyiamondExposedBoundary_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Prod.mk.injEq, triTileGraph_adj]
  constructor
  · rintro ⟨u', hu', w', ⟨hw', hw'P⟩, rfl, rfl⟩
    exact ⟨hu', hw'P, hw'⟩
  · rintro ⟨hu, hwP, hadj⟩
    exact ⟨u, hu, w, ⟨hadj, hwP⟩, rfl, rfl⟩

/-- The perimeter $p(P)$ of a tile configuration `P`: the number of exposed edges. -/
def polyiamondPerimeter (P : Finset TriTile) : ℕ :=
  (polyiamondExposedBoundary P).card

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondPerimeter`. -/
lemma polyiamondPerimeter_def (P : Finset TriTile) :
    polyiamondPerimeter P = (polyiamondExposedBoundary P).card := rfl

/-- The empty configuration has $0$ internal edges. -/
@[simp] lemma polyiamondInternalEdges_empty : polyiamondInternalEdges ∅ = 0 := by
  rw [polyiamondInternalEdges_def, Finset.card_eq_zero]
  ext e
  rcases e with ⟨a, b⟩
  exact (Finset.notMem_empty a.1 a.2).elim

/-- The empty configuration has empty exposed boundary. -/
@[simp] lemma polyiamondExposedBoundary_empty : polyiamondExposedBoundary ∅ = ∅ := by
  simp [polyiamondExposedBoundary_def]

/-- The empty configuration has perimeter $0$. -/
@[simp] lemma polyiamondPerimeter_empty : polyiamondPerimeter ∅ = 0 := by
  simp [polyiamondPerimeter_def]

/-- The neighbor finset of `u` in `polyiamondGraph P` maps to
`(triTileNeighbors u.1).filter (· ∈ P)`. -/
lemma map_subtype_neighborFinset_polyiamondGraph (P : Finset TriTile) (u : P) :
    ((polyiamondGraph P).neighborFinset u).map (Function.Embedding.subtype (· ∈ P)) =
      (triTileNeighbors u.1).filter (· ∈ P) := by
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, polyiamondGraph_adj,
    Function.Embedding.coe_subtype, Finset.mem_filter, triTileGraph_adj]
  constructor
  · rintro ⟨⟨w, hw⟩, hadj, rfl⟩
    exact ⟨hadj, hw⟩
  · rintro ⟨hadj, hv⟩
    exact ⟨⟨v, hv⟩, hadj, rfl⟩

/-- The degree of `u` in `polyiamondGraph P` equals the number of neighbors of `u.1` in `P`. -/
lemma polyiamondGraph_degree (P : Finset TriTile) (u : P) :
    (polyiamondGraph P).degree u = ((triTileNeighbors u.1).filter (· ∈ P)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype (· ∈ P)),
    map_subtype_neighborFinset_polyiamondGraph]

/-- Every tile has degree at most $3$ in `polyiamondGraph P`. -/
lemma polyiamondGraph_degree_le_three (P : Finset TriTile) (u : P) :
    (polyiamondGraph P).degree u ≤ 3 := by
  rw [polyiamondGraph_degree]
  calc ((triTileNeighbors u.1).filter (· ∈ P)).card
      ≤ (triTileNeighbors u.1).card := Finset.card_filter_le _ _
    _ = 3 := card_triTileNeighbors u.1

/-- Double-counting internal edges: $2 b(P) = \sum_{u \in P} |N(u) \cap P|$. -/
lemma two_mul_polyiamondInternalEdges_eq_sum (P : Finset TriTile) :
    2 * polyiamondInternalEdges P = ∑ u ∈ P, ((triTileNeighbors u).filter (· ∈ P)).card := by
  rw [polyiamondInternalEdges_def, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simpa [polyiamondGraph_degree] using
    (Finset.sum_coe_sort P (fun u ↦ ((triTileNeighbors u).filter (· ∈ P)).card))

/-- Perimeter as a sum of exposed neighbor counts: $p(P) = \sum_{u \in P} |N(u) \setminus P|$. -/
lemma polyiamondPerimeter_eq_sum (P : Finset TriTile) :
    polyiamondPerimeter P = ∑ u ∈ P, ((triTileNeighbors u).filter (· ∉ P)).card := by
  rw [polyiamondPerimeter_def, polyiamondExposedBoundary_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
  · intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e heu hev
    simp only [Finset.mem_image, Finset.mem_filter] at heu hev
    rcases heu with ⟨_, _, rfl⟩
    rcases hev with ⟨_, _, h⟩
    exact huv (Prod.mk.inj h).1.symm

/-- **Handshaking identity for polyiamonds**: $2 b(P) + p(P) = 3 |P|$. -/
theorem two_mul_polyiamondInternalEdges_add_polyiamondPerimeter (P : Finset TriTile) :
    2 * polyiamondInternalEdges P + polyiamondPerimeter P = 3 * P.card := by
  rw [two_mul_polyiamondInternalEdges_eq_sum, polyiamondPerimeter_eq_sum, ← Finset.sum_add_distrib]
  calc ∑ u ∈ P,
        (((triTileNeighbors u).filter (· ∈ P)).card + ((triTileNeighbors u).filter (· ∉ P)).card)
      = ∑ u ∈ P, (triTileNeighbors u).card := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact Finset.card_filter_add_card_filter_not (· ∈ P)
    _ = ∑ _u ∈ P, 3 := Finset.sum_congr rfl fun u _ ↦ card_triTileNeighbors u
    _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Automorphism transport of the induced dual graph `polyiamondGraph`. -/
def polyiamondGraphMapIso (e : triTileGraph ≃g triTileGraph) (P : Finset TriTile) :
    polyiamondGraph P ≃g polyiamondGraph (P.map e.toEquiv.toEmbedding) where
  toFun u := ⟨e u.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
  invFun v := ⟨e.symm v.1, by
    obtain ⟨u, hu, huv⟩ := Finset.mem_map.mp v.2
    simpa [← huv] using hu⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv v := Subtype.ext (e.apply_symm_apply v.1)
  map_rel_iff' := by
    intro a b
    exact e.map_rel_iff

/-- Automorphisms of `triTileGraph` preserve `IsPolyiamond`. -/
lemma isPolyiamond_map_iff (e : triTileGraph ≃g triTileGraph) (P : Finset TriTile) :
    IsPolyiamond (P.map e.toEquiv.toEmbedding) ↔ IsPolyiamond P :=
  ⟨fun h ↦ (polyiamondGraphMapIso e P).symm.connected_iff.mp h,
   fun h ↦ (polyiamondGraphMapIso e P).connected_iff.mp h⟩

/-- Automorphisms of `triTileGraph` preserve `IsNiamond`. -/
lemma isNiamond_map_iff (e : triTileGraph ≃g triTileGraph) (n : ℕ) (P : Finset TriTile) :
    IsNiamond n (P.map e.toEquiv.toEmbedding) ↔ IsNiamond n P := by
  simp [IsNiamond, isPolyiamond_map_iff]

/-- Automorphisms of `triTileGraph` preserve `polyiamondInternalEdges`. -/
lemma polyiamondInternalEdges_map (e : triTileGraph ≃g triTileGraph) (P : Finset TriTile) :
    polyiamondInternalEdges (P.map e.toEquiv.toEmbedding) = polyiamondInternalEdges P := by
  rw [polyiamondInternalEdges_def, polyiamondInternalEdges_def,
    SimpleGraph.edgeFinset, SimpleGraph.edgeFinset, Set.toFinset_card, Set.toFinset_card]
  exact (Fintype.card_congr (polyiamondGraphMapIso e P).mapEdgeSet).symm

/-- Automorphisms of `triTileGraph` preserve `polyiamondPerimeter`. -/
lemma polyiamondPerimeter_map (e : triTileGraph ≃g triTileGraph) (P : Finset TriTile) :
    polyiamondPerimeter (P.map e.toEquiv.toEmbedding) = polyiamondPerimeter P := by
  have h1 := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter (P.map e.toEquiv.toEmbedding)
  have h2 := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter P
  rw [polyiamondInternalEdges_map, Finset.card_map] at h1
  omega

/-- Inserting a tile `v ∉ P` increases `polyiamondInternalEdges` by `|N(v) ∩ P|`. -/
lemma polyiamondInternalEdges_insert {P : Finset TriTile} {v : TriTile} (hv : v ∉ P) :
    polyiamondInternalEdges (insert v P) =
      polyiamondInternalEdges P + ((triTileNeighbors v).filter (· ∈ P)).card := by
  have h1 := two_mul_polyiamondInternalEdges_eq_sum (insert v P)
  have h2 := two_mul_polyiamondInternalEdges_eq_sum P
  rw [Finset.sum_insert hv] at h1
  have hv_self : v ∉ triTileNeighbors v := triTileAdj_irrefl v
  have hv_filt : (triTileNeighbors v).filter (· ∈ insert v P) =
      (triTileNeighbors v).filter (· ∈ P) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, rfl | hxP⟩
      · exact absurd hx hv_self
      · exact ⟨hx, hxP⟩
    · rintro ⟨hx, hxP⟩
      exact ⟨hx, Or.inr hxP⟩
  have hsum : ∑ u ∈ P, ((triTileNeighbors u).filter (· ∈ insert v P)).card =
      ∑ u ∈ P, ((triTileNeighbors u).filter (· ∈ P)).card +
        ((triTileNeighbors v).filter (· ∈ P)).card := by
    have hpt : ∀ u ∈ P, ((triTileNeighbors u).filter (· ∈ insert v P)).card =
        ((triTileNeighbors u).filter (· ∈ P)).card + (if v ∈ triTileNeighbors u then 1 else 0) := by
      intro u _
      by_cases hvu : v ∈ triTileNeighbors u
      · simp only [hvu, ↓reduceIte]
        have heq : (triTileNeighbors u).filter (· ∈ insert v P) =
            insert v ((triTileNeighbors u).filter (· ∈ P)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx, rfl | hxP⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxP⟩
          · rintro (rfl | ⟨hx, hxP⟩)
            · exact ⟨hvu, Or.inl rfl⟩
            · exact ⟨hx, Or.inr hxP⟩
        rw [heq, Finset.card_insert_of_notMem (by simp [hv])]
      · simp only [hvu, ↓reduceIte, add_zero]
        congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hx, rfl | hxP⟩
          · exact absurd hx hvu
          · exact ⟨hx, hxP⟩
        · rintro ⟨hx, hxP⟩
          exact ⟨hx, Or.inr hxP⟩
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext u
    simp only [Finset.mem_filter, ← triTileGraph_adj]
    exact ⟨fun ⟨huP, hadj⟩ ↦ ⟨hadj.symm, huP⟩, fun ⟨hadj, huP⟩ ↦ ⟨huP, hadj.symm⟩⟩
  rw [hv_filt, hsum] at h1
  omega

/-- Inserting a tile `v` adjacent to some `w ∈ P` preserves `IsPolyiamond`. -/
lemma IsPolyiamond.insert_of_adj {P : Finset TriTile} (hP : IsPolyiamond P)
    {v w : TriTile} (hw : w ∈ P) (hadj : triTileGraph.Adj v w) :
    IsPolyiamond (insert v P) := by
  have : Nonempty {t // t ∈ insert v P} := ⟨⟨w, by simp [hw]⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  have reach_w : ∀ x : {t // t ∈ insert v P},
      (polyiamondGraph (insert v P)).Reachable x ⟨w, by simp [hw]⟩ := by
    rintro ⟨x, hx⟩
    rcases Finset.mem_insert.mp hx with rfl | hxP
    · exact SimpleGraph.Adj.reachable hadj
    · obtain ⟨p⟩ := hP.preconnected ⟨x, hxP⟩ ⟨w, hw⟩
      let incl : polyiamondGraph P →g polyiamondGraph (insert v P) :=
        ⟨fun y ↦ ⟨y.1, Finset.mem_insert_of_mem y.2⟩, fun h ↦ h⟩
      exact ⟨p.map incl⟩
  exact (reach_w a).trans (reach_w b).symm

/-- Every singleton tile set is a polyiamond. -/
lemma isPolyiamond_singleton (t : TriTile) : IsPolyiamond {t} := by
  have : Nonempty ↥({t} : Finset TriTile) := ⟨⟨t, Finset.mem_singleton_self t⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  have ha : a = ⟨t, Finset.mem_singleton_self t⟩ := Subtype.ext (Finset.mem_singleton.mp a.2)
  have hb : b = ⟨t, Finset.mem_singleton_self t⟩ := Subtype.ext (Finset.mem_singleton.mp b.2)
  rw [ha, hb]

/-- Every singleton tile set has perimeter $3$. -/
@[simp] lemma polyiamondPerimeter_singleton (t : TriTile) : polyiamondPerimeter {t} = 3 := by
  have h := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter {t}
  have hb : polyiamondInternalEdges {t} = 0 := by
    have h2 := two_mul_polyiamondInternalEdges_eq_sum {t}
    have hni : t ∉ triTileNeighbors t := triTileAdj_irrefl t
    simp [Finset.filter_eq', hni] at h2
    omega
  rw [hb, Finset.card_singleton] at h
  omega

/-- **Spanning-tree lower bound**: every polyiamond $P$ has $b(P) \ge |P| - 1$. -/
theorem card_sub_one_le_polyiamondInternalEdges {P : Finset TriTile} (hP : IsPolyiamond P) :
    P.card - 1 ≤ polyiamondInternalEdges P := by
  classical
  obtain ⟨T, hTle, hTtree⟩ := hP.exists_isTree_le
  have hcardT := hTtree.card_edgeFinset
  have hle : T.edgeFinset.card ≤ (polyiamondGraph P).edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hTle)
  rw [polyiamondInternalEdges_def]
  have hV : Fintype.card P = P.card := Fintype.card_coe P
  omega

/-- A connected polyiamond $P$ has a tree dual graph if and only if $b(P) = |P| - 1$. -/
theorem isTree_polyiamondGraph_iff {P : Finset TriTile} (hP : IsPolyiamond P) :
    (polyiamondGraph P).IsTree ↔ polyiamondInternalEdges P = P.card - 1 := by
  rw [SimpleGraph.isTree_iff_connected_and_card, polyiamondInternalEdges_def,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
    SimpleGraph.edgeFinset, Set.toFinset_card]
  have h1 : 1 ≤ P.card := hP.one_le_card
  constructor
  · rintro ⟨_, h⟩; omega
  · intro h; exact ⟨hP, by omega⟩

/-- The $k$-th tile in the alternating horizontal row polyiamond along strip $s_1 = 0$:
`0 ↦ ▽(0,0), 1 ↦ △(0,0), 2 ↦ ▽(0,1), 3 ↦ △(0,1), ...`. -/
def rowTile (k : ℕ) : TriTile :=
  ⟨0, (k / 2 : ℤ), k % 2 = 1⟩

/-- `rowTile` is injective. -/
lemma rowTile_injective : Function.Injective rowTile := by
  intro i j h
  simp only [rowTile, TriTile.mk.injEq, decide_eq_decide] at h
  omega

/-- Consecutive tiles in `rowTile` are adjacent in `triTileGraph`. -/
lemma triTileGraph_adj_rowTile (k : ℕ) : triTileGraph.Adj (rowTile k) (rowTile (k + 1)) := by
  simp only [rowTile, triTileGraph_adj]
  by_cases h : k % 2 = 0
  · have h1 : ¬ (k % 2 = 1) := by omega
    have h2 : (k + 1) % 2 = 1 := by omega
    have h3 : ((k + 1) / 2 : ℤ) = (k / 2 : ℤ) := by omega
    simp [h1, h2, h3]
  · have h1 : k % 2 = 1 := by omega
    have h2 : ¬ ((k + 1) % 2 = 1) := by omega
    have h3 : ((k + 1) / 2 : ℤ) = (k / 2 : ℤ) + 1 := by omega
    simp [h1, h2, h3]

/-- The row polyiamond of `n` alternating tiles in the horizontal strip $s_1 = 0$. -/
def rowPolyiamond (n : ℕ) : Finset TriTile :=
  (Finset.range n).image rowTile

/-- Cardinality of `rowPolyiamond n`. -/
@[simp] lemma card_rowPolyiamond (n : ℕ) : (rowPolyiamond n).card = n := by
  rw [rowPolyiamond, Finset.card_image_of_injective _ rowTile_injective, Finset.card_range]

/-- Step relation for `rowPolyiamond`. -/
lemma rowPolyiamond_succ (n : ℕ) :
    rowPolyiamond (n + 1) = insert (rowTile n) (rowPolyiamond n) := by
  rw [rowPolyiamond, Finset.range_add_one, Finset.image_insert, rowPolyiamond]

/-- `rowTile n` is not in `rowPolyiamond n`. -/
lemma rowTile_notMem_rowPolyiamond (n : ℕ) : rowTile n ∉ rowPolyiamond n := by
  simp only [rowPolyiamond, Finset.mem_image, Finset.mem_range, not_exists, not_and]
  intro k hk heq
  have := rowTile_injective heq
  omega

/-- For `n ≥ 1`, `rowPolyiamond n` is a polyiamond. -/
theorem isPolyiamond_rowPolyiamond {n : ℕ} (hn : 1 ≤ n) : IsPolyiamond (rowPolyiamond n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · rw [rowPolyiamond, Finset.range_one, Finset.image_singleton]
      exact isPolyiamond_singleton _
    · rw [rowPolyiamond_succ]
      have hmem : rowTile (m - 1) ∈ rowPolyiamond m :=
        Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
      have hadj : triTileGraph.Adj (rowTile m) (rowTile (m - 1)) := by
        have := triTileGraph_adj_rowTile (m - 1)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact this.symm
      exact (ih (by omega)).insert_of_adj hmem hadj

/-- For `n ≥ 1`, `rowPolyiamond n` is an $n$-iamond. -/
theorem isNiamond_rowPolyiamond {n : ℕ} (hn : 1 ≤ n) : IsNiamond n (rowPolyiamond n) :=
  ⟨isPolyiamond_rowPolyiamond hn, card_rowPolyiamond n⟩

/-- `rowPolyiamond n` has exactly `n - 1` internal shared edges. -/
theorem polyiamondInternalEdges_rowPolyiamond (n : ℕ) :
    polyiamondInternalEdges (rowPolyiamond n) = n - 1 := by
  induction n with
  | zero => simp [rowPolyiamond]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · rw [rowPolyiamond, Finset.range_one, Finset.image_singleton]
      have h := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter {rowTile 0}
      rw [polyiamondPerimeter_singleton, Finset.card_singleton] at h
      omega
    · rw [rowPolyiamond_succ, polyiamondInternalEdges_insert (rowTile_notMem_rowPolyiamond m), ih]
      have hfilt : (triTileNeighbors (rowTile m)).filter (· ∈ rowPolyiamond m) =
          {rowTile (m - 1)} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_singleton, rowPolyiamond, Finset.mem_image,
          Finset.mem_range]
        constructor
        · rintro ⟨hnb, k, hk, rfl⟩
          rw [← triTileGraph_adj] at hnb
          have hk' : k = m - 1 := by
            simp only [rowTile, triTileGraph_adj, triTileNeighbors_def] at hnb
            by_cases hpar : m % 2 = 1
            · simp only [hpar, decide_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
                TriTile.mk.injEq, decide_eq_false_iff_not] at hnb
              omega
            · simp only [hpar, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
                Finset.mem_singleton, TriTile.mk.injEq, decide_eq_true_eq] at hnb
              omega
          rw [hk']
        · rintro rfl
          refine ⟨?_, m - 1, by omega, rfl⟩
          rw [← triTileGraph_adj]
          have := triTileGraph_adj_rowTile (m - 1)
          rw [Nat.sub_add_cancel (by omega)] at this
          exact this.symm
      rw [hfilt, Finset.card_singleton]
      omega

/-- The minimum number of internal edges among all $n$-iamonds is $b_{\min}(n) = n - 1$. -/
theorem isLeast_polyiamondInternalEdges_isNiamond {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (polyiamondInternalEdges '' {P : Finset TriTile | IsNiamond n P}) (n - 1) := by
  refine ⟨⟨rowPolyiamond n, isNiamond_rowPolyiamond hn,
    polyiamondInternalEdges_rowPolyiamond n⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [← hP.card_eq]
  exact card_sub_one_le_polyiamondInternalEdges hP.isPolyiamond

/-- Infimum form: $b_{\min}(n) = n - 1$ for $n \ge 1$. -/
theorem sInf_polyiamondInternalEdges_isNiamond {n : ℕ} (hn : 1 ≤ n) :
    sInf (polyiamondInternalEdges '' {P : Finset TriTile | IsNiamond n P}) = n - 1 :=
  (isLeast_polyiamondInternalEdges_isNiamond hn).csInf_eq

end PolyiamondBasics

section HexagonalBenchmarks

/-- The regular hexagon $\mathrm{Hex}_k$ of side length $k$ in the triangular lattice, centered at
the origin: all tiles with $-k \le s_1, s_2, s_3 < k$. -/
def hexPolyiamond (k : ℕ) : Finset TriTile :=
  ((Finset.Ico (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Ico (-(k : ℤ)) (k : ℤ)).biUnion fun p ↦
    ({⟨p.1, p.2, true⟩, ⟨p.1, p.2, false⟩} : Finset TriTile)).filter fun t ↦
      -(k : ℤ) ≤ t.s3 ∧ t.s3 < (k : ℤ)

/-- Membership characterization for `hexPolyiamond k`. -/
@[simp] lemma mem_hexPolyiamond {k : ℕ} {t : TriTile} :
    t ∈ hexPolyiamond k ↔
      -(k : ℤ) ≤ t.s1 ∧ t.s1 < (k : ℤ) ∧
      -(k : ℤ) ≤ t.s2 ∧ t.s2 < (k : ℤ) ∧
      -(k : ℤ) ≤ t.s3 ∧ t.s3 < (k : ℤ) := by
  cases t with | mk a1 a2 au =>
  simp only [hexPolyiamond, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton, TriTile.mk.injEq]
  constructor
  · rintro ⟨⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩⟩, h31, h32⟩ <;>
      exact ⟨hx1, hx2, hy1, hy2, h31, h32⟩
  · rintro ⟨h11, h12, h21, h22, h31, h32⟩
    refine ⟨⟨(a1, a2), ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩, ?_⟩, h31, h32⟩
    cases au <;> simp

/-- `hexPolyiamond 0` is empty. -/
@[simp] lemma hexPolyiamond_zero : hexPolyiamond 0 = ∅ := by
  ext t; simp

/-- Monotonicity of `hexPolyiamond` in `k`. -/
lemma hexPolyiamond_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    hexPolyiamond k₁ ⊆ hexPolyiamond k₂ := by
  intro t ht
  simp only [mem_hexPolyiamond] at ht ⊢
  omega

/-- Every finite tile configuration `P` is contained in `hexPolyiamond R` for some `R : ℕ`. -/
lemma exists_subset_hexPolyiamond (P : Finset TriTile) :
    ∃ R : ℕ, P ⊆ hexPolyiamond R := by
  let B : Finset ℕ := P.image fun t ↦ max (max t.s1.natAbs t.s2.natAbs) t.s3.natAbs + 1
  refine ⟨B.sup id, fun t ht ↦ ?_⟩
  have hle : max (max t.s1.natAbs t.s2.natAbs) t.s3.natAbs + 1 ≤ B.sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ ht)
  rw [mem_hexPolyiamond]
  have h1 : t.s1.natAbs < B.sup id := by omega
  have h2 : t.s2.natAbs < B.sup id := by omega
  have h3 : t.s3.natAbs < B.sup id := by omega
  omega

/-- The $k$-th concentric hexagonal layer $L_k = \mathrm{Hex}_k \setminus \mathrm{Hex}_{k-1}$. -/
def hexLayer (k : ℕ) : Finset TriTile :=
  hexPolyiamond k \ hexPolyiamond (k - 1)

/-- Definitional unfolding of `Combinatorics.Grid.hexLayer`. -/
lemma hexLayer_def (k : ℕ) : hexLayer k = hexPolyiamond k \ hexPolyiamond (k - 1) := rfl

/-- `hexLayer 0` is empty. -/
@[simp] lemma hexLayer_zero : hexLayer 0 = ∅ := by
  simp [hexLayer_def]

/-- `hexPolyiamond (k + 1)` decomposes disjointly as `hexPolyiamond k ∪ hexLayer (k + 1)`. -/
lemma hexPolyiamond_succ_eq_union (k : ℕ) :
    hexPolyiamond (k + 1) = hexPolyiamond k ∪ hexLayer (k + 1) := by
  rw [hexLayer_def, Nat.add_sub_cancel,
    Finset.union_sdiff_of_subset (hexPolyiamond_mono (by omega))]

/-- `hexPolyiamond k` and `hexLayer (k + 1)` are disjoint. -/
lemma disjoint_hexPolyiamond_hexLayer (k : ℕ) :
    Disjoint (hexPolyiamond k) (hexLayer (k + 1)) := by
  rw [hexLayer_def, Nat.add_sub_cancel]
  exact Finset.disjoint_sdiff

/-- Count of up-triangles in `hexPolyiamond k` is $3k^2$. -/
theorem card_hexPolyiamond_up (k : ℕ) :
    ((hexPolyiamond k).filter fun t ↦ t.isUp = true).card = 3 * k ^ 2 := by
  have hbij : ((hexPolyiamond k).filter fun t ↦ t.isUp = true).card =
      ((Finset.Ico (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Ico (-(k : ℤ)) (k : ℤ)).filter
        fun p : ℤ × ℤ ↦ -(k : ℤ) ≤ p.2 - p.1 ∧ p.2 - p.1 < (k : ℤ)).card := by
    refine Finset.card_bij (fun t _ ↦ (t.s1, t.s2)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, mem_hexPolyiamond, Finset.mem_product, Finset.mem_Ico] at ht ⊢
      rcases ht with ⟨⟨h11, h12, h21, h22, h31, h32⟩, hup⟩
      simp only [TriTile.s3_def, hup, ↓reduceIte] at h31 h32
      exact ⟨⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩, h31, h32⟩
    · intro t₁ ht₁ t₂ ht₂ h
      simp only [Finset.mem_filter] at ht₁ ht₂
      ext
      · exact (Prod.mk.inj h).1
      · exact (Prod.mk.inj h).2
      · rw [ht₁.2, ht₂.2]
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      refine ⟨⟨a, b, true⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, mem_hexPolyiamond, TriTile.s3_up, and_true]
      exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.1.2.2, hp.2.1, hp.2.2⟩
  rw [hbij]
  have hsum : ((Finset.Ico (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Ico (-(k : ℤ)) (k : ℤ)).filter
        fun p : ℤ × ℤ ↦ -(k : ℤ) ≤ p.2 - p.1 ∧ p.2 - p.1 < (k : ℤ)).card =
      ∑ a ∈ Finset.Ico (-(k : ℤ)) (k : ℤ),
        (Finset.Ico (max (-(k : ℤ)) (a - (k : ℤ))) (min (k : ℤ) (a + (k : ℤ)))).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1; ext b
    simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff, lt_min_iff]
    omega
  rw [hsum]
  have hsplit : Finset.Ico (-(k : ℤ)) (k : ℤ) =
      Finset.Ico (-(k : ℤ)) 0 ∪ Finset.Ico 0 (k : ℤ) :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hdisj : Disjoint (Finset.Ico (-(k : ℤ)) 0) (Finset.Ico 0 (k : ℤ)) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  rw [hsplit, Finset.sum_union hdisj]
  have hneg : ∑ a ∈ Finset.Ico (-(k : ℤ)) 0,
      (Finset.Ico (max (-(k : ℤ)) (a - (k : ℤ))) (min (k : ℤ) (a + (k : ℤ)))).card =
      ∑ i ∈ Finset.range k, (k + i) := by
    refine Finset.sum_bij (fun a _ ↦ (a + k).toNat) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_Ico] at ha₁ ha₂; omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      refine ⟨(i : ℤ) - k, ?_, by omega⟩
      simp only [Finset.mem_Ico]; omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Int.card_Ico]; omega
  have hpos : ∑ a ∈ Finset.Ico 0 (k : ℤ),
      (Finset.Ico (max (-(k : ℤ)) (a - (k : ℤ))) (min (k : ℤ) (a + (k : ℤ)))).card =
      ∑ i ∈ Finset.range k, (2 * k - i) := by
    refine Finset.sum_bij (fun a _ ↦ a.toNat) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_Ico] at ha₁ ha₂; omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      refine ⟨(i : ℤ), ?_, by omega⟩
      simp only [Finset.mem_Ico]; omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Int.card_Ico]; omega
  rw [hneg, hpos, ← Finset.sum_add_distrib]
  have hconst : ∑ i ∈ Finset.range k, (k + i + (2 * k - i)) = ∑ _i ∈ Finset.range k, (3 * k) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; omega
  rw [hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- Central inversion of `TriTile` preserving `hexPolyiamond k` and swapping up/down tiles. -/
def triTileCentralInv (t : TriTile) : TriTile :=
  ⟨-t.s1 - 1, -t.s2 - 1, !t.isUp⟩

/-- `triTileCentralInv` is involutive. -/
lemma triTileCentralInv_involutive : Function.Involutive triTileCentralInv := by
  intro ⟨a, b, u⟩
  cases u <;> simp [triTileCentralInv]

/-- `triTileCentralInv` maps `s3` to `-s3 - 1`. -/
lemma triTileCentralInv_s3 (t : TriTile) : (triTileCentralInv t).s3 = -t.s3 - 1 := by
  cases t with | mk a b u =>
  cases u <;> simp [triTileCentralInv] <;> omega

/-- `triTileCentralInv` preserves `hexPolyiamond k`. -/
lemma triTileCentralInv_mem_hexPolyiamond {k : ℕ} {t : TriTile} :
    triTileCentralInv t ∈ hexPolyiamond k ↔ t ∈ hexPolyiamond k := by
  rw [mem_hexPolyiamond, mem_hexPolyiamond, triTileCentralInv_s3]
  simp only [triTileCentralInv]
  omega

/-- Count of down-triangles in `hexPolyiamond k` is $3k^2$. -/
theorem card_hexPolyiamond_down (k : ℕ) :
    ((hexPolyiamond k).filter fun t ↦ t.isUp = false).card = 3 * k ^ 2 := by
  rw [← card_hexPolyiamond_up k]
  refine Finset.card_bij (fun t _ ↦ triTileCentralInv t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨triTileCentralInv_mem_hexPolyiamond.mpr ht.1, by simp [triTileCentralInv, ht.2]⟩
  · intro t₁ _ t₂ _ h
    exact triTileCentralInv_involutive.injective h
  · intro t ht
    simp only [Finset.mem_filter] at ht
    refine ⟨triTileCentralInv t, ?_, triTileCentralInv_involutive t⟩
    simp only [Finset.mem_filter]
    exact ⟨triTileCentralInv_mem_hexPolyiamond.mpr ht.1, by simp [triTileCentralInv, ht.2]⟩

/-- The regular hexagon $\mathrm{Hex}_k$ contains $6k^2$ tiles. -/
theorem card_hexPolyiamond (k : ℕ) : (hexPolyiamond k).card = 6 * k ^ 2 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := hexPolyiamond k) (p := fun t : TriTile ↦ t.isUp = true)
  have hneg : ((hexPolyiamond k).filter fun t ↦ ¬ t.isUp = true) =
      (hexPolyiamond k).filter fun t ↦ t.isUp = false := by
    ext t; simp
  rw [hneg, card_hexPolyiamond_up, card_hexPolyiamond_down] at h
  omega

/-- For $k \ge 1$, the hexagonal layer $L_k$ contains $6k - 3$ up-triangles. -/
theorem card_hexLayer_up {k : ℕ} (hk : 1 ≤ k) :
    ((hexLayer k).filter fun t ↦ t.isUp = true).card = 6 * k - 3 := by
  have hsub : (hexPolyiamond (k - 1)).filter (fun t ↦ t.isUp = true) ⊆
      (hexPolyiamond k).filter (fun t ↦ t.isUp = true) :=
    Finset.filter_subset_filter _ (hexPolyiamond_mono (by omega))
  have heq : (hexLayer k).filter (fun t ↦ t.isUp = true) =
      (hexPolyiamond k).filter (fun t ↦ t.isUp = true) \
        (hexPolyiamond (k - 1)).filter (fun t ↦ t.isUp = true) := by
    ext t; simp only [hexLayer_def, Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq, Finset.card_sdiff_of_subset hsub, card_hexPolyiamond_up, card_hexPolyiamond_up]
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel]
  exact Nat.sub_eq_of_eq_add (by rw [show 6 * (m + 1) - 3 = 6 * m + 3 by omega]; ring)

/-- For $k \ge 1$, the hexagonal layer $L_k$ contains $6k - 3$ down-triangles. -/
theorem card_hexLayer_down {k : ℕ} (hk : 1 ≤ k) :
    ((hexLayer k).filter fun t ↦ t.isUp = false).card = 6 * k - 3 := by
  have hsub : (hexPolyiamond (k - 1)).filter (fun t ↦ t.isUp = false) ⊆
      (hexPolyiamond k).filter (fun t ↦ t.isUp = false) :=
    Finset.filter_subset_filter _ (hexPolyiamond_mono (by omega))
  have heq : (hexLayer k).filter (fun t ↦ t.isUp = false) =
      (hexPolyiamond k).filter (fun t ↦ t.isUp = false) \
        (hexPolyiamond (k - 1)).filter (fun t ↦ t.isUp = false) := by
    ext t; simp only [hexLayer_def, Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq, Finset.card_sdiff_of_subset hsub, card_hexPolyiamond_down, card_hexPolyiamond_down]
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel]
  exact Nat.sub_eq_of_eq_add (by rw [show 6 * (m + 1) - 3 = 6 * m + 3 by omega]; ring)

/-- For $k \ge 1$, the hexagonal layer $L_k$ contains $12k - 6$ tiles. -/
theorem card_hexLayer {k : ℕ} (hk : 1 ≤ k) : (hexLayer k).card = 12 * k - 6 := by
  rw [hexLayer_def, Finset.card_sdiff_of_subset (hexPolyiamond_mono (by omega)),
    card_hexPolyiamond, card_hexPolyiamond]
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel]
  exact Nat.sub_eq_of_eq_add (by rw [show 12 * (m + 1) - 6 = 12 * m + 6 by omega]; ring)

/-- The exposed boundary of `hexPolyiamond k` has cardinality $6k$. -/
theorem polyiamondPerimeter_hexPolyiamond (k : ℕ) :
    polyiamondPerimeter (hexPolyiamond k) = 6 * k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  -- Partition exposed edges of Hex_k into the 6 sides of length k each.
  let side1 : Finset (TriTile × TriTile) :=
    (Finset.Ico (-(k : ℤ)) 0).image fun s2 ↦ (⟨-(k : ℤ), s2, true⟩, ⟨-(k : ℤ) - 1, s2, false⟩)
  let side2 : Finset (TriTile × TriTile) :=
    (Finset.Ico 0 (k : ℤ)).image fun s1 ↦ (⟨s1, (k : ℤ) - 1, true⟩, ⟨s1, (k : ℤ), false⟩)
  let side3 : Finset (TriTile × TriTile) :=
    (Finset.Ico 0 (k : ℤ)).image fun s1 ↦ (⟨s1, s1 - (k : ℤ), true⟩, ⟨s1, s1 - (k : ℤ), false⟩)
  let side4 : Finset (TriTile × TriTile) :=
    (Finset.Ico 0 (k : ℤ)).image fun s2 ↦ (⟨(k : ℤ) - 1, s2, false⟩, ⟨(k : ℤ), s2, true⟩)
  let side5 : Finset (TriTile × TriTile) :=
    (Finset.Ico (-(k : ℤ)) 0).image fun s1 ↦ (⟨s1, -(k : ℤ), false⟩, ⟨s1, -(k : ℤ) - 1, true⟩)
  let side6 : Finset (TriTile × TriTile) :=
    (Finset.Ico (-(k : ℤ)) 0).image fun s1 ↦ (⟨s1, s1 + (k : ℤ), false⟩, ⟨s1, s1 + (k : ℤ), true⟩)
  have hpart : polyiamondExposedBoundary (hexPolyiamond k) =
      side1 ∪ side2 ∪ side3 ∪ side4 ∪ side5 ∪ side6 := by
    ext ⟨u, v⟩
    simp only [mem_polyiamondExposedBoundary, mem_hexPolyiamond, triTileGraph_adj_iff_coords,
      Finset.mem_union, side1, side2, side3, side4, side5, side6, Finset.mem_image, Finset.mem_Ico,
      Prod.mk.injEq]
    cases u with | mk a1 a2 au =>
    cases v with | mk b1 b2 bu =>
    cases au <;> cases bu <;> simp only [TriTile.s3_up, TriTile.s3_down, TriTile.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, and_false, or_false,
      false_or, exists_false]
    · constructor
      · rintro ⟨⟨h11, h12, h21, h22, h31, h32⟩, hnot,
          ⟨hb1, hb2, _hb3⟩ | ⟨hb1, hb2, _hb3⟩ | ⟨hb1, hb2, _hb3⟩⟩
        · left; left; exact ⟨a2, ⟨by omega, by omega⟩, ⟨by omega, rfl⟩, ⟨by omega, by omega⟩⟩
        · left; right; exact ⟨a1, ⟨by omega, by omega⟩, ⟨rfl, by omega⟩, ⟨by omega, by omega⟩⟩
        · right; exact ⟨a1, ⟨by omega, by omega⟩, ⟨rfl, by omega⟩, ⟨by omega, by omega⟩⟩
      · rintro ((⟨x, hx, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨x, hx, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
          ⟨x, hx, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
        · exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
            by omega, Or.inl ⟨by omega, rfl, by omega⟩⟩
        · exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
            by omega, Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)⟩
        · exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
            by omega, Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)⟩
    · constructor
      · rintro ⟨⟨h11, h12, h21, h22, h31, h32⟩, hnot,
          ⟨hb1, hb2, _hb3⟩ | ⟨hb1, hb2, _hb3⟩ | ⟨hb1, hb2, _hb3⟩⟩
        · left; left
          exact ⟨a2, ⟨by omega, by omega⟩, ⟨by omega, rfl⟩, ⟨by omega, by omega⟩⟩
        · left; right
          exact ⟨a1, ⟨by omega, by omega⟩, ⟨rfl, by omega⟩, ⟨by omega, by omega⟩⟩
        · right
          exact ⟨a1, ⟨by omega, by omega⟩, ⟨rfl, by omega⟩, ⟨by omega, by omega⟩⟩
      · rintro ((⟨x, hx, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨x, hx, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
          ⟨x, hx, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
        · exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
            by omega, Or.inl ⟨by omega, rfl, by omega⟩⟩
        · exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
            by omega, Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)⟩
        · exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
            by omega, Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)⟩
  have hcard : ∀ (s : Finset ℤ) (f : ℤ → TriTile × TriTile),
      Function.Injective f → (s.image f).card = s.card := fun _ _ hf ↦
    Finset.card_image_of_injective _ hf
  have hdisj12 : Disjoint side1 side2 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [side1, side2, Finset.mem_image, Finset.mem_Ico] at h1 h2
    rcases h1 with ⟨_, _hx, rfl⟩; rcases h2 with ⟨_, hy, h⟩
    simp only [Prod.mk.injEq, TriTile.mk.injEq] at h; omega
  have hdisj123 : Disjoint (side1 ∪ side2) side3 := by
    rw [Finset.disjoint_left]; intro e h12 h3
    simp only [Finset.mem_union, side1, side2, side3, Finset.mem_image, Finset.mem_Ico] at h12 h3
    rcases h3 with ⟨_, hz, rfl⟩
    rcases h12 with ⟨_, _hx, h⟩ | ⟨_, hy, h⟩ <;>
      (simp only [Prod.mk.injEq, TriTile.mk.injEq] at h; omega)
  have hdisj1234 : Disjoint (side1 ∪ side2 ∪ side3) side4 := by
    rw [Finset.disjoint_left]; intro e h123 h4
    simp only [Finset.mem_union, side1, side2, side3, side4, Finset.mem_image,
      Finset.mem_Ico] at h123 h4
    rcases h4 with ⟨_, _hz, rfl⟩
    rcases h123 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> simp at h
  have hdisj12345 : Disjoint (side1 ∪ side2 ∪ side3 ∪ side4) side5 := by
    rw [Finset.disjoint_left]; intro e h1234 h5
    simp only [Finset.mem_union, side1, side2, side3, side4, side5, Finset.mem_image,
      Finset.mem_Ico] at h1234 h5
    rcases h5 with ⟨_, hz, rfl⟩
    rcases h1234 with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩
    · simp at h
    · simp at h
    · simp at h
    · simp only [Prod.mk.injEq, TriTile.mk.injEq] at h; omega
  have hdisj123456 : Disjoint (side1 ∪ side2 ∪ side3 ∪ side4 ∪ side5) side6 := by
    rw [Finset.disjoint_left]; intro e h12345 h6
    simp only [Finset.mem_union, side1, side2, side3, side4, side5, side6, Finset.mem_image,
      Finset.mem_Ico] at h12345 h6
    rcases h6 with ⟨_, hz, rfl⟩
    rcases h12345 with (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩
    · simp at h
    · simp at h
    · simp at h
    · simp only [Prod.mk.injEq, TriTile.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq, TriTile.mk.injEq] at h; omega
  rw [polyiamondPerimeter_def, hpart,
    Finset.card_union_of_disjoint hdisj123456,
    Finset.card_union_of_disjoint hdisj12345,
    Finset.card_union_of_disjoint hdisj1234,
    Finset.card_union_of_disjoint hdisj123,
    Finset.card_union_of_disjoint hdisj12]
  have hc1 : side1.card = k := by
    rw [hcard _ _ (fun x y h ↦ by simpa [Prod.mk.injEq, TriTile.mk.injEq] using h), Int.card_Ico]
    omega
  have hc2 : side2.card = k := by
    rw [hcard _ _ (fun x y h ↦ by simpa [Prod.mk.injEq, TriTile.mk.injEq] using h), Int.card_Ico]
    omega
  have hc3 : side3.card = k := by
    rw [hcard _ _ (fun x y h ↦ by simpa [Prod.mk.injEq, TriTile.mk.injEq] using h), Int.card_Ico]
    omega
  have hc4 : side4.card = k := by
    rw [hcard _ _ (fun x y h ↦ by simpa [Prod.mk.injEq, TriTile.mk.injEq] using h), Int.card_Ico]
    omega
  have hc5 : side5.card = k := by
    rw [hcard _ _ (fun x y h ↦ by simpa [Prod.mk.injEq, TriTile.mk.injEq] using h), Int.card_Ico]
    omega
  have hc6 : side6.card = k := by
    rw [hcard _ _ (fun x y h ↦ by simpa [Prod.mk.injEq, TriTile.mk.injEq] using h), Int.card_Ico]
    omega
  omega

/-- For $k \ge 1$, the regular hexagon $\mathrm{Hex}_k$ is a polyiamond. -/
theorem isPolyiamond_hexPolyiamond {k : ℕ} (hk : 1 ≤ k) : IsPolyiamond (hexPolyiamond k) := by
  have hmem0 : (⟨0, 0, true⟩ : TriTile) ∈ hexPolyiamond k := by
    simp [mem_hexPolyiamond]; omega
  have : Nonempty ↥(hexPolyiamond k) := ⟨⟨⟨0, 0, true⟩, hmem0⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  suffices hreach : ∀ t : hexPolyiamond k,
      (polyiamondGraph (hexPolyiamond k)).Reachable t ⟨⟨0, 0, true⟩, hmem0⟩ from
    (hreach u).trans (hreach v).symm
  -- Connect every tile along its horizontal strip to the diagonal tile ⟨s1, s1, true⟩,
  -- then step vertically along the diagonal to ⟨0, 0, true⟩.
  have hstrip_adj : ∀ (s1 s2 : ℤ)
      (h1 : (⟨s1, s2, false⟩ : TriTile) ∈ hexPolyiamond k)
      (h2 : (⟨s1, s2, true⟩ : TriTile) ∈ hexPolyiamond k),
      (polyiamondGraph (hexPolyiamond k)).Reachable ⟨⟨s1, s2, false⟩, h1⟩ ⟨⟨s1, s2, true⟩, h2⟩ :=
    fun s1 s2 _ _ ↦ SimpleGraph.Adj.reachable (by simp)
  have hstrip_step_right : ∀ (s1 s2 : ℤ)
      (h1 : (⟨s1, s2, true⟩ : TriTile) ∈ hexPolyiamond k)
      (h2 : (⟨s1, s2 + 1, false⟩ : TriTile) ∈ hexPolyiamond k),
      (polyiamondGraph (hexPolyiamond k)).Reachable ⟨⟨s1, s2, true⟩, h1⟩
        ⟨⟨s1, s2 + 1, false⟩, h2⟩ :=
    fun s1 s2 _ _ ↦ SimpleGraph.Adj.reachable (by simp)
  have hstrip_up_step : ∀ (s1 s2 : ℤ)
      (h1 : (⟨s1, s2, true⟩ : TriTile) ∈ hexPolyiamond k)
      (h2 : (⟨s1, s2 + 1, true⟩ : TriTile) ∈ hexPolyiamond k),
      (polyiamondGraph (hexPolyiamond k)).Reachable ⟨⟨s1, s2, true⟩, h1⟩
        ⟨⟨s1, s2 + 1, true⟩, h2⟩ := by
    intro s1 s2 h1 h2
    have hmid : (⟨s1, s2 + 1, false⟩ : TriTile) ∈ hexPolyiamond k := by
      simp only [mem_hexPolyiamond, TriTile.s3_up, TriTile.s3_down] at h1 h2 ⊢; omega
    exact (hstrip_step_right s1 s2 h1 hmid).trans (hstrip_adj s1 (s2 + 1) hmid h2)
  have hstrip_up_reach : ∀ (s1 a b : ℤ)
      (ha : (⟨s1, a, true⟩ : TriTile) ∈ hexPolyiamond k)
      (hb : (⟨s1, b, true⟩ : TriTile) ∈ hexPolyiamond k),
      (polyiamondGraph (hexPolyiamond k)).Reachable ⟨⟨s1, a, true⟩, ha⟩ ⟨⟨s1, b, true⟩, hb⟩ := by
    have hle_reach : ∀ (s1 a : ℤ) (d : ℕ)
        (ha : (⟨s1, a, true⟩ : TriTile) ∈ hexPolyiamond k)
        (hb : (⟨s1, a + d, true⟩ : TriTile) ∈ hexPolyiamond k),
        (polyiamondGraph (hexPolyiamond k)).Reachable ⟨⟨s1, a, true⟩, ha⟩
          ⟨⟨s1, a + d, true⟩, hb⟩ := by
      intro s1 a d
      induction d with
      | zero =>
        intro ha hb; simp only [Nat.cast_zero, add_zero] at hb ⊢; exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        intro ha hb
        have hmid : (⟨s1, a + n, true⟩ : TriTile) ∈ hexPolyiamond k := by
          simp only [mem_hexPolyiamond, TriTile.s3_up] at ha hb ⊢; omega
        have hstep := hstrip_up_step s1 (a + n) hmid (by simpa [add_assoc] using hb)
        exact (ih ha hmid).trans (by simpa [add_assoc] using hstep)
    intro s1 a b ha hb
    rcases le_total a b with hab | hba
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
      have hbd : b = a + d := by omega
      subst hbd
      exact hle_reach s1 a d ha hb
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hba)
      have had : a = b + d := by omega
      subst had
      exact (hle_reach s1 b d hb ha).symm
  -- Canonical up-triangle in strip s1: ⟨s1, s1, true⟩ (since s3 = 0 ∈ [-k, k)!)
  have hdiag_mem : ∀ s1 : ℤ, -(k : ℤ) ≤ s1 → s1 < (k : ℤ) →
      (⟨s1, s1, true⟩ : TriTile) ∈ hexPolyiamond k := by
    intro s1 h1 h2; simp only [mem_hexPolyiamond, TriTile.s3_up]; omega
  have hdiag_step : ∀ (s1 : ℤ) (h1 : -(k : ℤ) ≤ s1) (h2 : s1 + 1 < (k : ℤ)),
      (polyiamondGraph (hexPolyiamond k)).Reachable
        ⟨⟨s1, s1, true⟩, hdiag_mem s1 h1 (by omega)⟩
        ⟨⟨s1 + 1, s1 + 1, true⟩, hdiag_mem (s1 + 1) (by omega) h2⟩ := by
    intro s1 h1 h2
    have hm1 : (⟨s1, s1 + 1, false⟩ : TriTile) ∈ hexPolyiamond k := by
      simp only [mem_hexPolyiamond, TriTile.s3_down]; omega
    have ha1 : (polyiamondGraph (hexPolyiamond k)).Adj
        ⟨⟨s1, s1, true⟩, hdiag_mem s1 h1 (by omega)⟩ ⟨⟨s1, s1 + 1, false⟩, hm1⟩ := by simp
    have ha2 : (polyiamondGraph (hexPolyiamond k)).Adj
        ⟨⟨s1, s1 + 1, false⟩, hm1⟩ ⟨⟨s1 + 1, s1 + 1, true⟩, hdiag_mem (s1 + 1) (by omega) h2⟩ := by
      simp
    exact ha1.reachable.trans ha2.reachable
  have hdiag_reach : ∀ (s1 : ℤ) (h1 : -(k : ℤ) ≤ s1) (h2 : s1 < (k : ℤ)),
      (polyiamondGraph (hexPolyiamond k)).Reachable
        ⟨⟨s1, s1, true⟩, hdiag_mem s1 h1 h2⟩ ⟨⟨0, 0, true⟩, hmem0⟩ := by
    intro s1 h1 h2
    rcases le_total 0 s1 with hs | hs
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hs
      have hs1 : s1 = d := by omega
      subst hs1
      clear hs hd
      induction d with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        have hstep := hdiag_step n (by omega) (by omega)
        exact hstep.symm.trans (ih (by omega) (by omega))
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hs)
      have hs1 : s1 = -(d : ℤ) := by omega
      subst hs1
      clear hs hd
      induction d with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        have hstep := hdiag_step (-(n + 1 : ℕ)) (by omega) (by omega)
        have hstep' : (polyiamondGraph (hexPolyiamond k)).Reachable
            ⟨⟨-(↑(n + 1) : ℤ), -(↑(n + 1) : ℤ), true⟩, hdiag_mem _ h1 h2⟩
            ⟨⟨-(n : ℤ), -(n : ℤ), true⟩, hdiag_mem _ (by omega) (by omega)⟩ := by
          convert hstep using 2; simp
        exact hstep'.trans (ih (by omega) (by omega))
  rintro ⟨⟨s1, s2, u⟩, ht⟩
  have hbounds := mem_hexPolyiamond.mp ht
  cases u
  · -- Down-triangle ⟨s1, s2, false⟩ is adjacent to ⟨s1, s2, true⟩ or ⟨s1, s2 - 1, true⟩ in Hex_k.
    simp only [TriTile.s3_down] at hbounds
    by_cases hright : s2 - s1 < (k : ℤ)
    · have hup : (⟨s1, s2, true⟩ : TriTile) ∈ hexPolyiamond k := by
        simp only [mem_hexPolyiamond, TriTile.s3_up]; omega
      exact (hstrip_adj s1 s2 ht hup).trans
        ((hstrip_up_reach s1 s2 s1 hup (hdiag_mem s1 hbounds.1 hbounds.2.1)).trans
          (hdiag_reach s1 hbounds.1 hbounds.2.1))
    · have hup : (⟨s1, s2 - 1, true⟩ : TriTile) ∈ hexPolyiamond k := by
        simp only [mem_hexPolyiamond, TriTile.s3_up]; omega
      have hadj : (polyiamondGraph (hexPolyiamond k)).Reachable
          ⟨⟨s1, s2, false⟩, ht⟩ ⟨⟨s1, s2 - 1, true⟩, hup⟩ :=
        SimpleGraph.Adj.reachable (by simp)
      exact hadj.trans
        ((hstrip_up_reach s1 (s2 - 1) s1 hup (hdiag_mem s1 hbounds.1 hbounds.2.1)).trans
          (hdiag_reach s1 hbounds.1 hbounds.2.1))
  · exact (hstrip_up_reach s1 s2 s1 ht (hdiag_mem s1 hbounds.1 hbounds.2.1)).trans
      (hdiag_reach s1 hbounds.1 hbounds.2.1)

/-- For $k \ge 1$, the regular hexagon $\mathrm{Hex}_k$ is a $(6k^2)$-iamond. -/
theorem isNiamond_hexPolyiamond {k : ℕ} (hk : 1 ≤ k) : IsNiamond (6 * k ^ 2) (hexPolyiamond k) :=
  ⟨isPolyiamond_hexPolyiamond hk, card_hexPolyiamond k⟩

end HexagonalBenchmarks

end Combinatorics.Grid
