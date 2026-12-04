module

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.FailedZeroForcing.Products
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Metric Geometry of Strong Graph Products and King Grid Graphs

This module develops the shortest-walk metric theory of the strong graph product `G ⊠ H`
(`SimpleGraph.strongProd`) on canonical `SimpleGraph` carriers and applies it to rectangular
grid king graphs `pathGraph m ⊠ pathGraph n` and `Combinatorics.Chessboard.kingGraph`:

1. **Reachability, extended distances, and finite distances on `G ⊠ H`**:
   - Walk projection (`projStrongProdFst`, `projStrongProdSnd`) and synchronized walk zipping
     (`strongProdZip`) giving `SimpleGraph.reachable_strongProd` and the $L_\infty$ extended
     distance identity `SimpleGraph.edist_strongProd` unconditionally across arbitrary (possibly
     disconnected or infinite) graphs.
   - Finite graph distance formulas `SimpleGraph.dist_strongProd_of_reachable` and
     `SimpleGraph.dist_strongProd`.
2. **Extended and finite diameters on `G ⊠ H`**:
   - Exact extended diameter `SimpleGraph.ediam_strongProd` for arbitrary nonempty graphs, and
     finite diameter formulas `SimpleGraph.diam_strongProd` and
     `SimpleGraph.diam_strongProd_of_connected`.
3. **King grid graphs (`pathGraph m ⊠ pathGraph n`) and chessboard identification**:
   - Preconnectivity and connectivity (`SimpleGraph.preconnected_pathGraph_strongProd`,
     `SimpleGraph.connected_pathGraph_strongProd`,
     `SimpleGraph.connected_pathGraph_strongProd_of_pos`), exact Chebyshev distances
     (`SimpleGraph.edist_pathGraph_strongProd`, `SimpleGraph.dist_pathGraph_strongProd`), and
     exact diameters (`SimpleGraph.ediam_pathGraph_strongProd`,
     `SimpleGraph.diam_pathGraph_strongProd`).
   - Canonical graph isomorphism `SimpleGraph.pathGraphStrongProdIsoKingGraph` identifying
     `pathGraph m ⊠ pathGraph n` with `Combinatorics.Chessboard.kingGraph (rectBoard m n)` and
     transported Chebyshev distance and connectivity laws on `rectBoard m n`.
4. **Non-vacuity and sharpness witnesses**:
   - Concrete witnesses on `pathGraph 3 ⊠ pathGraph 4` and `kingGraph (rectBoard 3 4)`, plus
     sharpness witnesses for the reachability guard in `dist_strongProd_of_reachable` and the
     nonemptiness guard in `ediam_strongProd`.

## Main declarations

- `SimpleGraph.reachable_strongProd`, `SimpleGraph.edist_strongProd`,
  `SimpleGraph.dist_strongProd_of_reachable`, `SimpleGraph.dist_strongProd`
- `SimpleGraph.ediam_strongProd`, `SimpleGraph.diam_strongProd`,
  `SimpleGraph.diam_strongProd_of_connected`
- `SimpleGraph.preconnected_pathGraph_strongProd`, `SimpleGraph.connected_pathGraph_strongProd`,
  `SimpleGraph.connected_pathGraph_strongProd_of_pos`, `SimpleGraph.edist_pathGraph_strongProd`,
  `SimpleGraph.dist_pathGraph_strongProd`, `SimpleGraph.ediam_pathGraph_strongProd`,
  `SimpleGraph.diam_pathGraph_strongProd`
- `SimpleGraph.pathGraphStrongProdIsoKingGraph`,
  `SimpleGraph.pathGraphStrongProdIsoKingGraph_toEquiv`,
  `SimpleGraph.pathGraphStrongProdIsoKingGraph_apply`,
  `SimpleGraph.pathGraphStrongProdIsoKingGraph_symm_apply`,
  `SimpleGraph.connected_kingGraph_rectBoard`, `SimpleGraph.edist_kingGraph_rectBoard`,
  `SimpleGraph.dist_kingGraph_rectBoard`, `SimpleGraph.ediam_kingGraph_rectBoard`,
  `SimpleGraph.diam_kingGraph_rectBoard`
- `SimpleGraph.dist_pathGraph_strongProd_three_four_witness`,
  `SimpleGraph.edist_pathGraph_strongProd_three_four_witness`,
  `SimpleGraph.adj_pathGraph_strongProd_three_four_witness`,
  `SimpleGraph.diam_pathGraph_strongProd_three_four_witness`,
  `SimpleGraph.kingGraph_rectBoard_three_four_dist_witness`,
  `SimpleGraph.dist_strongProd_unreachable_witness`,
  `SimpleGraph.ediam_strongProd_empty_witness`
-/

public section

namespace SimpleGraph

/-! ### 1. Walk Projections, Zipping, Reachability, Distance, and Diameter on `G ⊠ H` -/

section StrongProductMetric

variable {V W : Type*}

private lemma natCast_max_enat (a b : ℕ) :
    ((max a b : ℕ) : ℕ∞) = max (a : ℕ∞) (b : ℕ∞) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (Nat.cast_le.mpr hab)]
  · rw [max_eq_left hba, max_eq_left (Nat.cast_le.mpr hba)]

private noncomputable def Walk.projStrongProdFst {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {x y : V × W}, (G ⊠ H).Walk x y → G.Walk x.1 y.1
  | _, _, .nil => .nil
  | x, _, .cons (v := z) hadj w => by
    classical
    by_cases hxz : x.1 = z.1
    · exact (w.projStrongProdFst).copy hxz.symm rfl
    · have hadj1 : G.Adj x.1 z.1 := (strongProd_adj.mp hadj).2.1.resolve_left hxz
      exact .cons hadj1 w.projStrongProdFst

private noncomputable def Walk.projStrongProdSnd {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {x y : V × W}, (G ⊠ H).Walk x y → H.Walk x.2 y.2
  | _, _, .nil => .nil
  | x, _, .cons (v := z) hadj w => by
    classical
    by_cases hxz : x.2 = z.2
    · exact (w.projStrongProdSnd).copy hxz.symm rfl
    · have hadj2 : H.Adj x.2 z.2 := (strongProd_adj.mp hadj).2.2.resolve_left hxz
      exact .cons hadj2 w.projStrongProdSnd

private lemma Walk.length_projStrongProdFst_le {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {x y : V × W} (w : (G ⊠ H).Walk x y), w.projStrongProdFst.length ≤ w.length
  | _, _, .nil => le_rfl
  | x, _, .cons (v := z) hadj w => by
    classical
    have ih := w.length_projStrongProdFst_le
    dsimp [Walk.projStrongProdFst]
    split_ifs with hxz
    · rw [Walk.length_copy]
      omega
    · rw [Walk.length_cons]
      omega

private lemma Walk.length_projStrongProdSnd_le {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {x y : V × W} (w : (G ⊠ H).Walk x y), w.projStrongProdSnd.length ≤ w.length
  | _, _, .nil => le_rfl
  | x, _, .cons (v := z) hadj w => by
    classical
    have ih := w.length_projStrongProdSnd_le
    dsimp [Walk.projStrongProdSnd]
    split_ifs with hxz
    · rw [Walk.length_copy]
      omega
    · rw [Walk.length_cons]
      omega

private def Walk.strongProdZip {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {a b : V} {c d : W}, G.Walk a b → H.Walk c d → (G ⊠ H).Walk (a, c) (b, d)
  | _, _, _, _, .nil, .nil => .nil
  | a, _, c, _, .nil, .cons (v := c') h₂ w₂ =>
    .cons (strongProd_adj_iff_three_cases (p := (a, c)) (q := (a, c')).mpr (Or.inl ⟨rfl, h₂⟩))
      (Walk.strongProdZip .nil w₂)
  | a, _, c, _, .cons (v := a') h₁ w₁, .nil =>
    .cons
      (strongProd_adj_iff_three_cases (p := (a, c)) (q := (a', c)).mpr
        (Or.inr (Or.inl ⟨rfl, h₁⟩)))
      (Walk.strongProdZip w₁ .nil)
  | a, _, c, _, .cons (v := a') h₁ w₁, .cons (v := c') h₂ w₂ =>
    .cons
      (strongProd_adj_iff_three_cases (p := (a, c)) (q := (a', c')).mpr
        (Or.inr (Or.inr ⟨h₁, h₂⟩)))
      (Walk.strongProdZip w₁ w₂)

private lemma Walk.length_strongProdZip {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {a b : V} {c d : W} (w₁ : G.Walk a b) (w₂ : H.Walk c d),
      (Walk.strongProdZip w₁ w₂).length = max w₁.length w₂.length
  | _, _, _, _, .nil, .nil => by simp [Walk.strongProdZip]
  | a, _, _, _, .nil, .cons h₂ w₂ => by
    have ih := Walk.length_strongProdZip (.nil : G.Walk a a) w₂
    simp [Walk.strongProdZip, ih]
  | _, _, c, _, .cons h₁ w₁, .nil => by
    have ih := Walk.length_strongProdZip w₁ (.nil : H.Walk c c)
    simp [Walk.strongProdZip, ih]
  | _, _, _, _, .cons h₁ w₁, .cons h₂ w₂ => by
    have ih := Walk.length_strongProdZip w₁ w₂
    simp [Walk.strongProdZip, ih]

/-- Two vertices in `G ⊠ H` are reachable from each other iff their first coordinates are
reachable in `G` and their second coordinates are reachable in `H`. -/
theorem reachable_strongProd {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W} :
    (G ⊠ H).Reachable x y ↔ G.Reachable x.1 y.1 ∧ H.Reachable x.2 y.2 := by
  constructor
  · rintro ⟨w⟩
    exact ⟨⟨w.projStrongProdFst⟩, ⟨w.projStrongProdSnd⟩⟩
  · rintro ⟨⟨w₁⟩, ⟨w₂⟩⟩
    exact ⟨Walk.strongProdZip w₁ w₂⟩

/-- Exact extended distance on the strong product `G ⊠ H`:
`(G ⊠ H).edist x y = max (G.edist x.1 y.1) (H.edist x.2 y.2)` without connectivity
assumptions. -/
@[local simp]
private theorem edist_strongProd (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) :
    (G ⊠ H).edist x y = max (G.edist x.1 y.1) (H.edist x.2 y.2) := by
  refine le_antisymm ?_ ?_
  · by_cases h₁ : G.Reachable x.1 y.1
    · by_cases h₂ : H.Reachable x.2 y.2
      · obtain ⟨w₁, hw₁⟩ := h₁.exists_walk_length_eq_edist
        obtain ⟨w₂, hw₂⟩ := h₂.exists_walk_length_eq_edist
        calc (G ⊠ H).edist x y
            ≤ ((Walk.strongProdZip w₁ w₂).length : ℕ∞) := edist_le _
          _ = ((max w₁.length w₂.length : ℕ) : ℕ∞) := by rw [Walk.length_strongProdZip]
          _ = max (w₁.length : ℕ∞) (w₂.length : ℕ∞) := natCast_max_enat _ _
          _ = max (G.edist x.1 y.1) (H.edist x.2 y.2) := by rw [hw₁, hw₂]
      · rw [edist_eq_top_of_not_reachable h₂, max_top_right]
        exact le_top
    · rw [edist_eq_top_of_not_reachable h₁, max_top_left]
      exact le_top
  · refine max_le ?_ ?_
    · rw [edist_eq_sInf]
      refine le_sInf ?_
      rintro _ ⟨w, rfl⟩
      exact (edist_le w.projStrongProdFst).trans
        (Nat.cast_le.mpr w.length_projStrongProdFst_le)
    · rw [edist_eq_sInf]
      refine le_sInf ?_
      rintro _ ⟨w, rfl⟩
      exact (edist_le w.projStrongProdSnd).trans
        (Nat.cast_le.mpr w.length_projStrongProdSnd_le)

/-- Exact natural-number graph distance on `G ⊠ H` for coordinatewise reachable vertices. -/
private theorem dist_strongProd_of_reachable {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (h₁ : G.Reachable x.1 y.1) (h₂ : H.Reachable x.2 y.2) :
    (G ⊠ H).dist x y = max (G.dist x.1 y.1) (H.dist x.2 y.2) := by
  have hr : (G ⊠ H).Reachable x y := reachable_strongProd.mpr ⟨h₁, h₂⟩
  have hcast :
      ((G ⊠ H).dist x y : ℕ∞) = ((max (G.dist x.1 y.1) (H.dist x.2 y.2) : ℕ) : ℕ∞) := by
    rw [hr.coe_dist_eq_edist, edist_strongProd, ← h₁.coe_dist_eq_edist,
      ← h₂.coe_dist_eq_edist, ← natCast_max_enat]
  exact Nat.cast_injective hcast

/-- Exact natural-number graph distance on the strong product `G ⊠ H` of connected graphs. -/
private theorem dist_strongProd {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hH : H.Connected) (x y : V × W) :
    (G ⊠ H).dist x y = max (G.dist x.1 y.1) (H.dist x.2 y.2) :=
  dist_strongProd_of_reachable (hG x.1 y.1) (hH x.2 y.2)

/-- Exact extended diameter of the strong product `G ⊠ H` of nonempty graphs:
`(G ⊠ H).ediam = max G.ediam H.ediam`. -/
theorem ediam_strongProd [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).ediam = max G.ediam H.ediam := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun x y ↦ ?_
    rw [edist_strongProd]
    exact max_le_max edist_le_ediam edist_le_ediam
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨w₀⟩ := ‹Nonempty W›
    refine max_le ?_ ?_
    · rw [ediam_def]
      refine iSup_le fun ⟨u₁, u₂⟩ ↦ ?_
      calc G.edist u₁ u₂
          = (G ⊠ H).edist (u₁, w₀) (u₂, w₀) := by simp
        _ ≤ (G ⊠ H).ediam := edist_le_ediam
    · rw [ediam_def]
      refine iSup_le fun ⟨w₁, w₂⟩ ↦ ?_
      calc H.edist w₁ w₂
          = (G ⊠ H).edist (v₀, w₁) (v₀, w₂) := by simp
        _ ≤ (G ⊠ H).ediam := edist_le_ediam

/-- Exact finite diameter of the strong product `G ⊠ H` of nonempty graphs with finite extended
diameters. -/
theorem diam_strongProd [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.ediam ≠ ⊤) (hH : H.ediam ≠ ⊤) :
    (G ⊠ H).diam = max G.diam H.diam := by
  have heq : (G ⊠ H).ediam = ((max G.diam H.diam : ℕ) : ℕ∞) := by
    rw [ediam_strongProd, ← natCast_diam_eq_ediam_iff.mpr hG,
      ← natCast_diam_eq_ediam_iff.mpr hH, ← natCast_max_enat]
  rw [diam, heq, ENat.toNat_natCast]

/-- Exact finite diameter of the strong product `G ⊠ H` of finite connected graphs. -/
theorem diam_strongProd_of_connected [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    (G ⊠ H).diam = max G.diam H.diam := by
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  exact diam_strongProd (connected_iff_ediam_ne_top.mp hG) (connected_iff_ediam_ne_top.mp hH)

end StrongProductMetric

/-! ### 2. King Grid Graphs (`pathGraph m ⊠ pathGraph n`) and Chessboard Isomorphism -/

section KingGrid

open Combinatorics.Chessboard

private lemma ediam_pathGraph_eq (n : ℕ) : (pathGraph n).ediam = ((n - 1 : ℕ) : ℕ∞) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ediam_eq_zero_of_subsingleton
  · refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
    · rw [edist_pathGraph, Nat.cast_le]
      omega
    · calc ((n - 1 : ℕ) : ℕ∞)
          = (pathGraph n).edist ⟨0, hn⟩ ⟨n - 1, by omega⟩ := by
            rw [edist_pathGraph]
            simp
        _ ≤ (pathGraph n).ediam := edist_le_ediam

/-- The strong product `pathGraph m ⊠ pathGraph n` is preconnected for all `m, n : ℕ`. -/
theorem preconnected_pathGraph_strongProd (m n : ℕ) :
    (pathGraph m ⊠ pathGraph n).Preconnected :=
  (preconnected_pathGraph m).strongProd (preconnected_pathGraph n)

/-- The strong product `pathGraph m ⊠ pathGraph n` is connected whenever `m` and `n` are
nonzero. -/
theorem connected_pathGraph_strongProd {m n : ℕ} [NeZero m] [NeZero n] :
    (pathGraph m ⊠ pathGraph n).Connected :=
  (connected_pathGraph.mpr (NeZero.ne m)).strongProd (connected_pathGraph.mpr (NeZero.ne n))

/-- The strong product `pathGraph m ⊠ pathGraph n` is connected whenever `0 < m` and `0 < n`. -/
theorem connected_pathGraph_strongProd_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (pathGraph m ⊠ pathGraph n).Connected :=
  (connected_pathGraph.mpr hm.ne').strongProd (connected_pathGraph.mpr hn.ne')

-- `@[simp]` omitted: `simp` already simplifies `(pathGraph m ⊠ pathGraph n).edist u v`
-- via `edist_strongProd` and `edist_pathGraph`.
/-- Exact extended Chebyshev distance on `pathGraph m ⊠ pathGraph n`. -/
theorem edist_pathGraph_strongProd {m n : ℕ} (u v : Fin m × Fin n) :
    (pathGraph m ⊠ pathGraph n).edist u v =
      (max (Int.natAbs ((u.1 : ℤ) - v.1)) (Int.natAbs ((u.2 : ℤ) - v.2)) : ℕ) := by
  rw [edist_strongProd, edist_pathGraph, edist_pathGraph, ← natCast_max_enat]

/-- Exact natural-number Chebyshev distance on `pathGraph m ⊠ pathGraph n`. -/
@[simp]
theorem dist_pathGraph_strongProd {m n : ℕ} (u v : Fin m × Fin n) :
    (pathGraph m ⊠ pathGraph n).dist u v =
      max (Int.natAbs ((u.1 : ℤ) - v.1)) (Int.natAbs ((u.2 : ℤ) - v.2)) := by
  rw [dist, edist_pathGraph_strongProd, ENat.toNat_natCast]

/-- Exact extended diameter of `pathGraph m ⊠ pathGraph n` for nonzero `m` and `n`. -/
theorem ediam_pathGraph_strongProd (m n : ℕ) [NeZero m] [NeZero n] :
    (pathGraph m ⊠ pathGraph n).ediam = ((max (m - 1) (n - 1) : ℕ) : ℕ∞) := by
  have hm : (pathGraph m).Connected := connected_pathGraph.mpr (NeZero.ne m)
  have hn : (pathGraph n).Connected := connected_pathGraph.mpr (NeZero.ne n)
  have : Nonempty (Fin m) := hm.nonempty
  have : Nonempty (Fin n) := hn.nonempty
  rw [ediam_strongProd, ediam_pathGraph_eq, ediam_pathGraph_eq, ← natCast_max_enat]

/-- Exact finite diameter of `pathGraph m ⊠ pathGraph n` for nonzero `m` and `n`. -/
theorem diam_pathGraph_strongProd (m n : ℕ) [NeZero m] [NeZero n] :
    (pathGraph m ⊠ pathGraph n).diam = max (m - 1) (n - 1) := by
  rw [diam, ediam_pathGraph_strongProd, ENat.toNat_natCast]

private lemma eq_or_pathGraph_adj_iff_abs_sub_le_one {k : ℕ} (a b : Fin k) :
    a = b ∨ (pathGraph k).Adj a b ↔ |(a : ℤ) - (b : ℤ)| ≤ 1 := by
  rw [pathGraph_adj, Fin.ext_iff, abs_le]
  omega

/-- Canonical bundled graph isomorphism identifying the `m × n` king grid
`pathGraph m ⊠ pathGraph n` with `Combinatorics.Chessboard.kingGraph (rectBoard m n)`. -/
def pathGraphStrongProdIsoKingGraph (m n : ℕ) :
    pathGraph m ⊠ pathGraph n ≃g kingGraph (rectBoard m n) where
  toEquiv := (rectBoardEquivFin m n).symm
  map_rel_iff' {u v} := by
    rw [kingGraph_adj, kingAdj_def, strongProd_adj,
      eq_or_pathGraph_adj_iff_abs_sub_le_one u.1 v.1,
      eq_or_pathGraph_adj_iff_abs_sub_le_one u.2 v.2]
    simp only [rectBoardEquivFin_symm_apply, add_sub_add_right_eq_sub, ne_eq, Prod.ext_iff,
      Fin.ext_iff]
    omega

/-- Definitional identification of the underlying equivalence of
`SimpleGraph.pathGraphStrongProdIsoKingGraph`. -/
theorem pathGraphStrongProdIsoKingGraph_toEquiv (m n : ℕ) :
    (pathGraphStrongProdIsoKingGraph m n).toEquiv = (rectBoardEquivFin m n).symm := by
  rfl

@[simp, grind =]
theorem pathGraphStrongProdIsoKingGraph_apply {m n : ℕ} (w : Fin m × Fin n) :
    (pathGraphStrongProdIsoKingGraph m n w : ℤ × ℤ) = ((w.1 : ℤ) + 1, (w.2 : ℤ) + 1) := by
  rfl

@[simp, grind =]
theorem pathGraphStrongProdIsoKingGraph_symm_apply {m n : ℕ} (u : rectBoard m n) :
    (pathGraphStrongProdIsoKingGraph m n).symm u =
      (⟨(u.1.1 - 1).toNat, by have := mem_rectBoard_iff.mp u.2; omega⟩,
       ⟨(u.1.2 - 1).toNat, by have := mem_rectBoard_iff.mp u.2; omega⟩) := by
  rfl

/-- The rectangular chessboard king graph `kingGraph (rectBoard m n)` is connected whenever
`m` and `n` are nonzero. -/
theorem connected_kingGraph_rectBoard {m n : ℕ} [NeZero m] [NeZero n] :
    (kingGraph (rectBoard m n)).Connected := by
  have hc : (pathGraph m ⊠ pathGraph n).Connected := connected_pathGraph_strongProd
  have _ : Nonempty (rectBoard m n) :=
    hc.nonempty.map (pathGraphStrongProdIsoKingGraph m n)
  exact ⟨(pathGraphStrongProdIsoKingGraph m n).preconnected_iff.mp hc.preconnected⟩

/-- Exact extended Chebyshev distance on `Combinatorics.Chessboard.kingGraph (rectBoard m n)`. -/
theorem edist_kingGraph_rectBoard {m n : ℕ} (u v : rectBoard m n) :
    (kingGraph (rectBoard m n)).edist u v =
      (max (Int.natAbs (u.1.1 - v.1.1)) (Int.natAbs (u.1.2 - v.1.2)) : ℕ) := by
  let e := pathGraphStrongProdIsoKingGraph m n
  have hu : u = e (e.symm u) := (e.apply_symm_apply u).symm
  have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
  conv_lhs => rw [hu, hv, e.edist_eq, edist_pathGraph_strongProd]
  have h1 : (((e.symm u).1 : ℤ) - ((e.symm v).1 : ℤ)) = u.1.1 - v.1.1 := by
    have hu' := mem_rectBoard_iff.mp u.2
    have hv' := mem_rectBoard_iff.mp v.2
    simp only [e, pathGraphStrongProdIsoKingGraph_symm_apply]
    omega
  have h2 : (((e.symm u).2 : ℤ) - ((e.symm v).2 : ℤ)) = u.1.2 - v.1.2 := by
    have hu' := mem_rectBoard_iff.mp u.2
    have hv' := mem_rectBoard_iff.mp v.2
    simp only [e, pathGraphStrongProdIsoKingGraph_symm_apply]
    omega
  rw [h1, h2]

/-- Exact natural-number Chebyshev distance on
`Combinatorics.Chessboard.kingGraph (rectBoard m n)`. -/
theorem dist_kingGraph_rectBoard {m n : ℕ} (u v : rectBoard m n) :
    (kingGraph (rectBoard m n)).dist u v =
      max (Int.natAbs (u.1.1 - v.1.1)) (Int.natAbs (u.1.2 - v.1.2)) := by
  rw [dist, edist_kingGraph_rectBoard, ENat.toNat_natCast]

private lemma iso_ediam_eq {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (e : G₁ ≃g G₂) : G₁.ediam = G₂.ediam := by
  refine le_antisymm (ediam_le_of_edist_le fun x y ↦ ?_) (ediam_le_of_edist_le fun u v ↦ ?_)
  · rw [← e.edist_eq]
    exact edist_le_ediam
  · calc G₂.edist u v
        = G₂.edist (e (e.symm u)) (e (e.symm v)) := by simp
      _ = G₁.edist (e.symm u) (e.symm v) := e.edist_eq _ _
      _ ≤ G₁.ediam := edist_le_ediam

/-- Exact extended diameter of `Combinatorics.Chessboard.kingGraph (rectBoard m n)` for
nonzero `m` and `n`. -/
theorem ediam_kingGraph_rectBoard (m n : ℕ) [NeZero m] [NeZero n] :
    (kingGraph (rectBoard m n)).ediam = ((max (m - 1) (n - 1) : ℕ) : ℕ∞) := by
  rw [← iso_ediam_eq (pathGraphStrongProdIsoKingGraph m n), ediam_pathGraph_strongProd]

/-- Exact finite diameter of `Combinatorics.Chessboard.kingGraph (rectBoard m n)` for
nonzero `m` and `n`. -/
theorem diam_kingGraph_rectBoard (m n : ℕ) [NeZero m] [NeZero n] :
    (kingGraph (rectBoard m n)).diam = max (m - 1) (n - 1) := by
  rw [diam, ediam_kingGraph_rectBoard, ENat.toNat_natCast]

end KingGrid

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open Combinatorics.Chessboard

/-- Non-vacuity distance witness on `pathGraph 3 ⊠ pathGraph 4`: the Chebyshev distance between
`(0, 0)` and `(2, 3)` is `3`. -/
theorem dist_pathGraph_strongProd_three_four_witness :
    (pathGraph 3 ⊠ pathGraph 4).dist ((0 : Fin 3), (0 : Fin 4)) ((2 : Fin 3), (3 : Fin 4)) =
      3 := by
  rw [dist_pathGraph_strongProd]
  decide

/-- Non-vacuity extended-distance witness on `pathGraph 3 ⊠ pathGraph 4`: the extended distance
between `(0, 0)` and `(2, 3)` is `3`. -/
theorem edist_pathGraph_strongProd_three_four_witness :
    (pathGraph 3 ⊠ pathGraph 4).edist ((0 : Fin 3), (0 : Fin 4)) ((2 : Fin 3), (3 : Fin 4)) =
      3 := by
  rw [edist_pathGraph_strongProd]
  decide

/-- Non-vacuity adjacency and non-adjacency witness on `pathGraph 3 ⊠ pathGraph 4`. -/
theorem adj_pathGraph_strongProd_three_four_witness :
    (pathGraph 3 ⊠ pathGraph 4).Adj ((0 : Fin 3), (0 : Fin 4)) ((1 : Fin 3), (1 : Fin 4)) ∧
      ¬ (pathGraph 3 ⊠ pathGraph 4).Adj
          ((0 : Fin 3), (0 : Fin 4)) ((2 : Fin 3), (1 : Fin 4)) := by
  decide

/-- Non-vacuity finite-diameter witness on `pathGraph 3 ⊠ pathGraph 4`. -/
theorem diam_pathGraph_strongProd_three_four_witness :
    (pathGraph 3 ⊠ pathGraph 4).diam = 3 := by
  rw [diam_pathGraph_strongProd]
  decide

/-- Non-vacuity Chebyshev distance witness on `kingGraph (rectBoard 3 4)`. -/
theorem kingGraph_rectBoard_three_four_dist_witness :
    (kingGraph (rectBoard 3 4)).dist
        ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
        ⟨(3, 4), by rw [mem_rectBoard_iff]; omega⟩ = 3 := by
  rw [dist_kingGraph_rectBoard]
  decide

/-- Sharpness witness for `SimpleGraph.dist_strongProd_of_reachable`: when the left
coordinates are unreachable (`⊥` on `Fin 2`), the totalized `dist` in
`(⊥ : SimpleGraph (Fin 2)) ⊠ pathGraph 3` is `0`, strictly smaller than
`max ((⊥ : SimpleGraph (Fin 2)).dist 0 1) ((pathGraph 3).dist 0 2)`. -/
theorem dist_strongProd_unreachable_witness :
    ((⊥ : SimpleGraph (Fin 2)) ⊠ pathGraph 3).dist ((0 : Fin 2), (0 : Fin 3))
        ((1 : Fin 2), (2 : Fin 3)) = 0 ∧
      max ((⊥ : SimpleGraph (Fin 2)).dist (0 : Fin 2) (1 : Fin 2))
          ((pathGraph 3).dist (0 : Fin 3) (2 : Fin 3)) = 2 := by
  refine ⟨?_, ?_⟩
  · apply dist_eq_zero_of_not_reachable
    rw [reachable_strongProd]
    rintro ⟨⟨w⟩, -⟩
    cases w with
    | cons h _ => exact h
  · simp [dist_bot, dist_pathGraph]

/-- Sharpness witness for `SimpleGraph.ediam_strongProd`: when the right factor is empty
(`pathGraph 0`), `(pathGraph 3 ⊠ pathGraph 0).ediam = 0 ≠ 2 = max (pathGraph 3).ediam
(pathGraph 0).ediam`. -/
theorem ediam_strongProd_empty_witness :
    (pathGraph 3 ⊠ pathGraph 0).ediam = 0 ∧
      max (pathGraph 3).ediam (pathGraph 0).ediam = 2 := by
  refine ⟨ediam_eq_zero_of_subsingleton, ?_⟩
  rw [ediam_pathGraph_eq, ediam_pathGraph_eq]
  decide

end Witnesses

end SimpleGraph
