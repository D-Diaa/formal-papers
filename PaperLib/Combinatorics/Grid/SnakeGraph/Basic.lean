module

public import PaperLib.Combinatorics.Grid.Polyomino
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Snake Graphs on $\mathbb{Z}^2$ and Perfect Matchings

Combinatorial foundations of planar lattice snake graphs $\mathcal{G}(dirs)$ embedded in the
integer grid graph `Combinatorics.Grid.gridGraphZ2`, with concrete vertex/edge sets, coordinate-sum
level grading, cardinality formulas ($2d + 2$ vertices and $3d + 1$ edges for $d$ tiles),
graph-constrained perfect matchings built on `TauCeti.PerfectMatching`, and the fourfold boundary
partition $S_A, S_B, S_C, S_D$.

## Main declarations

- `PaperLib.Combinatorics.SnakeGraph.SnakeDir`,
  `PaperLib.Combinatorics.SnakeGraph.SnakeDir.step`
- `PaperLib.Combinatorics.SnakeGraph.tileCoord`,
  `PaperLib.Combinatorics.SnakeGraph.tileSW`,
  `PaperLib.Combinatorics.SnakeGraph.tileSE`,
  `PaperLib.Combinatorics.SnakeGraph.tileNW`,
  `PaperLib.Combinatorics.SnakeGraph.tileNE`,
  `PaperLib.Combinatorics.SnakeGraph.tileCorners`,
  `PaperLib.Combinatorics.SnakeGraph.tileEdgeFinset`
- `PaperLib.Combinatorics.SnakeGraph.snakeVertices`,
  `PaperLib.Combinatorics.SnakeGraph.snakeEdges`,
  `PaperLib.Combinatorics.SnakeGraph.card_snakeVertices`,
  `PaperLib.Combinatorics.SnakeGraph.card_snakeEdges`,
  `PaperLib.Combinatorics.SnakeGraph.levelVertices_eq_pair`
- `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching`,
  `PaperLib.Combinatorics.SnakeGraph.initAEdge`,
  `PaperLib.Combinatorics.SnakeGraph.initBEdge`,
  `PaperLib.Combinatorics.SnakeGraph.finalWEdge`,
  `PaperLib.Combinatorics.SnakeGraph.finalZEdge`,
  `PaperLib.Combinatorics.SnakeGraph.sharedEdge`,
  `PaperLib.Combinatorics.SnakeGraph.matchingsA`,
  `PaperLib.Combinatorics.SnakeGraph.matchingsB`,
  `PaperLib.Combinatorics.SnakeGraph.matchingsC`,
  `PaperLib.Combinatorics.SnakeGraph.matchingsD`
-/

public section

open Finset
open Combinatorics.Grid

namespace PaperLib.Combinatorics.SnakeGraph

/-! ### 1. Gluing Directions and Tile Coordinates -/

/-- Cardinal gluing direction between consecutive square tiles of a snake graph. -/
inductive SnakeDir : Type
  | north
  | east
  deriving DecidableEq, Repr

namespace SnakeDir

instance : Fintype SnakeDir :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ cond b .north .east
      invFun := fun d ↦ match d with | .north => true | .east => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun d ↦ by cases d <;> rfl }

/-- Lattice unit step `(0, 1)` for `north` and `(1, 0)` for `east`. -/
def step : SnakeDir → ℤ × ℤ
  | .north => (0, 1)
  | .east => (1, 0)

@[simp, grind =]
theorem step_north : step .north = (0, 1) := by rfl

@[simp, grind =]
theorem step_east : step .east = (1, 0) := by rfl

end SnakeDir

/-- Bottom-left coordinate of the `k`-th tile (`0`-indexed) of the snake graph specified by `dirs`.
For `k > dirs.length`, it stays at the bottom-left coordinate of the final tile. -/
def tileCoord (dirs : List SnakeDir) (k : ℕ) : ℤ × ℤ :=
  ((↑((dirs.take k).count .east) : ℤ), (↑((dirs.take k).count .north) : ℤ))

/-- Definitional unfolding of `tileCoord`. -/
theorem tileCoord_def (dirs : List SnakeDir) (k : ℕ) :
    tileCoord dirs k =
      ((↑((dirs.take k).count .east) : ℤ), (↑((dirs.take k).count .north) : ℤ)) := by
  rfl

@[simp, grind =]
theorem tileCoord_zero (dirs : List SnakeDir) : tileCoord dirs 0 = (0, 0) := by
  simp [tileCoord]

theorem tileCoord_fst_nonneg (dirs : List SnakeDir) (k : ℕ) : 0 ≤ (tileCoord dirs k).1 := by
  simp [tileCoord]

theorem tileCoord_snd_nonneg (dirs : List SnakeDir) (k : ℕ) : 0 ≤ (tileCoord dirs k).2 := by
  simp [tileCoord]

private lemma count_east_add_count_north (l : List SnakeDir) :
    l.count .east + l.count .north = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases a <;> simp <;> omega

theorem tileCoord_sum_eq_min (dirs : List SnakeDir) (k : ℕ) :
    (tileCoord dirs k).1 + (tileCoord dirs k).2 = (↑(min k dirs.length) : ℤ) := by
  have h := count_east_add_count_north (dirs.take k)
  rw [List.length_take] at h
  simp only [tileCoord]
  omega

theorem tileCoord_sum {dirs : List SnakeDir} {k : ℕ} (hk : k ≤ dirs.length) :
    (tileCoord dirs k).1 + (tileCoord dirs k).2 = (k : ℤ) := by
  rw [tileCoord_sum_eq_min, Nat.min_eq_left hk]

theorem tileCoord_succ {dirs : List SnakeDir} {k : ℕ} (hk : k < dirs.length) :
    tileCoord dirs (k + 1) =
      ((tileCoord dirs k).1 + dirs[k].step.1, (tileCoord dirs k).2 + dirs[k].step.2) := by
  rw [tileCoord_def, tileCoord_def, List.take_succ_eq_append_getElem hk]
  cases dirs[k] <;> simp [List.count_append, SnakeDir.step]

theorem tileCoord_append_left {dirs : List SnakeDir} (dr : SnakeDir) {k : ℕ}
    (hk : k ≤ dirs.length) : tileCoord (dirs ++ [dr]) k = tileCoord dirs k := by
  simp [tileCoord_def, List.take_append_of_le_length hk]

theorem tileCoord_append_last (dirs : List SnakeDir) (dr : SnakeDir) :
    tileCoord (dirs ++ [dr]) (dirs.length + 1) =
      ((tileCoord dirs dirs.length).1 + dr.step.1,
        (tileCoord dirs dirs.length).2 + dr.step.2) := by
  have hlt : dirs.length < (dirs ++ [dr]).length := by simp
  rw [tileCoord_succ hlt, tileCoord_append_left dr le_rfl]
  simp

theorem tileCoord_fst_le_of_le {dirs : List SnakeDir} {j k : ℕ} (hjk : j ≤ k) :
    (tileCoord dirs j).1 ≤ (tileCoord dirs k).1 := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hmlt : m < dirs.length
    · have hs := tileCoord_succ hmlt
      have hs1 : (tileCoord dirs (m + 1)).1 = (tileCoord dirs m).1 + dirs[m].step.1 :=
        congrArg Prod.fst hs
      rw [hs1]
      cases dirs[m] <;> simp only [SnakeDir.step] <;> omega
    · have hle : dirs.length ≤ m := Nat.le_of_not_lt hmlt
      have heq : tileCoord dirs (m + 1) = tileCoord dirs m := by
        simp [tileCoord_def, List.take_of_length_le hle,
          List.take_of_length_le (Nat.le_succ_of_le hle)]
      rw [heq]; exact ih

theorem tileCoord_snd_le_of_le {dirs : List SnakeDir} {j k : ℕ} (hjk : j ≤ k) :
    (tileCoord dirs j).2 ≤ (tileCoord dirs k).2 := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hmlt : m < dirs.length
    · have hs := tileCoord_succ hmlt
      have hs2 : (tileCoord dirs (m + 1)).2 = (tileCoord dirs m).2 + dirs[m].step.2 :=
        congrArg Prod.snd hs
      rw [hs2]
      cases dirs[m] <;> simp only [SnakeDir.step] <;> omega
    · have hle : dirs.length ≤ m := Nat.le_of_not_lt hmlt
      have heq : tileCoord dirs (m + 1) = tileCoord dirs m := by
        simp [tileCoord_def, List.take_of_length_le hle,
          List.take_of_length_le (Nat.le_succ_of_le hle)]
      rw [heq]; exact ih

/-! ### 2. Tile Corners, Edges, Vertices, and Cardinalities -/

/-- Southwest corner `(x, y)` of tile `k`. -/
def tileSW (dirs : List SnakeDir) (k : ℕ) : ℤ × ℤ := tileCoord dirs k

/-- Southeast corner `(x + 1, y)` of tile `k`. -/
def tileSE (dirs : List SnakeDir) (k : ℕ) : ℤ × ℤ :=
  ((tileCoord dirs k).1 + 1, (tileCoord dirs k).2)

/-- Northwest corner `(x, y + 1)` of tile `k`. -/
def tileNW (dirs : List SnakeDir) (k : ℕ) : ℤ × ℤ :=
  ((tileCoord dirs k).1, (tileCoord dirs k).2 + 1)

/-- Northeast corner `(x + 1, y + 1)` of tile `k`. -/
def tileNE (dirs : List SnakeDir) (k : ℕ) : ℤ × ℤ :=
  ((tileCoord dirs k).1 + 1, (tileCoord dirs k).2 + 1)

theorem tileSW_def (dirs : List SnakeDir) (k : ℕ) : tileSW dirs k = tileCoord dirs k := by rfl

theorem tileSE_def (dirs : List SnakeDir) (k : ℕ) :
    tileSE dirs k = ((tileCoord dirs k).1 + 1, (tileCoord dirs k).2) := by rfl

theorem tileNW_def (dirs : List SnakeDir) (k : ℕ) :
    tileNW dirs k = ((tileCoord dirs k).1, (tileCoord dirs k).2 + 1) := by rfl

theorem tileNE_def (dirs : List SnakeDir) (k : ℕ) :
    tileNE dirs k = ((tileCoord dirs k).1 + 1, (tileCoord dirs k).2 + 1) := by rfl

theorem tileSE_ne_tileNW (dirs : List SnakeDir) (k : ℕ) : tileSE dirs k ≠ tileNW dirs k := by
  simp [tileSE, tileNW, Prod.ext_iff]

theorem tileCorners_sums {dirs : List SnakeDir} {k : ℕ} (hk : k ≤ dirs.length) :
    (tileSW dirs k).1 + (tileSW dirs k).2 = k ∧
    (tileSE dirs k).1 + (tileSE dirs k).2 = k + 1 ∧
    (tileNW dirs k).1 + (tileNW dirs k).2 = k + 1 ∧
    (tileNE dirs k).1 + (tileNE dirs k).2 = k + 2 := by
  have hs := tileCoord_sum hk
  simp [tileSW, tileSE, tileNW, tileNE]
  omega

/-- The four lattice corners of tile `k`. -/
def tileCorners (dirs : List SnakeDir) (k : ℕ) : Finset (ℤ × ℤ) :=
  {tileSW dirs k, tileSE dirs k, tileNW dirs k, tileNE dirs k}

theorem tileCorners_def (dirs : List SnakeDir) (k : ℕ) :
    tileCorners dirs k = {tileSW dirs k, tileSE dirs k, tileNW dirs k, tileNE dirs k} := by rfl

@[simp, grind =]
theorem mem_tileCorners {dirs : List SnakeDir} {k : ℕ} {v : ℤ × ℤ} :
    v ∈ tileCorners dirs k ↔
      v = tileSW dirs k ∨ v = tileSE dirs k ∨ v = tileNW dirs k ∨ v = tileNE dirs k := by
  simp only [tileCorners_def, Finset.mem_insert, Finset.mem_singleton]

/-- The four unit-grid boundary edges of tile `k`. -/
def tileEdgeFinset (dirs : List SnakeDir) (k : ℕ) : Finset (Sym2 (ℤ × ℤ)) :=
  {s(tileSW dirs k, tileSE dirs k), s(tileSW dirs k, tileNW dirs k),
   s(tileNW dirs k, tileNE dirs k), s(tileSE dirs k, tileNE dirs k)}

theorem tileEdgeFinset_def (dirs : List SnakeDir) (k : ℕ) :
    tileEdgeFinset dirs k =
      {s(tileSW dirs k, tileSE dirs k), s(tileSW dirs k, tileNW dirs k),
       s(tileNW dirs k, tileNE dirs k), s(tileSE dirs k, tileNE dirs k)} := by rfl

@[simp, grind =]
theorem mem_tileEdgeFinset {dirs : List SnakeDir} {k : ℕ} {e : Sym2 (ℤ × ℤ)} :
    e ∈ tileEdgeFinset dirs k ↔
      e = s(tileSW dirs k, tileSE dirs k) ∨ e = s(tileSW dirs k, tileNW dirs k) ∨
        e = s(tileNW dirs k, tileNE dirs k) ∨ e = s(tileSE dirs k, tileNE dirs k) := by
  simp only [tileEdgeFinset_def, Finset.mem_insert, Finset.mem_singleton]

/-- Vertex set of the snake graph $\mathcal{G}(dirs)$ on $\mathbb{Z}^2$. -/
def snakeVertices (dirs : List SnakeDir) : Finset (ℤ × ℤ) :=
  (Finset.range (dirs.length + 1)).biUnion (tileCorners dirs)

/-- Edge set of the snake graph $\mathcal{G}(dirs)$ on $\mathbb{Z}^2$. -/
def snakeEdges (dirs : List SnakeDir) : Finset (Sym2 (ℤ × ℤ)) :=
  (Finset.range (dirs.length + 1)).biUnion (tileEdgeFinset dirs)

theorem snakeVertices_def (dirs : List SnakeDir) :
    snakeVertices dirs = (Finset.range (dirs.length + 1)).biUnion (tileCorners dirs) := by rfl

theorem snakeEdges_def (dirs : List SnakeDir) :
    snakeEdges dirs = (Finset.range (dirs.length + 1)).biUnion (tileEdgeFinset dirs) := by rfl

theorem mem_snakeVertices {dirs : List SnakeDir} {v : ℤ × ℤ} :
    v ∈ snakeVertices dirs ↔ ∃ k ≤ dirs.length, v ∈ tileCorners dirs k := by
  simp [snakeVertices]

theorem mem_snakeEdges {dirs : List SnakeDir} {e : Sym2 (ℤ × ℤ)} :
    e ∈ snakeEdges dirs ↔ ∃ k ≤ dirs.length, e ∈ tileEdgeFinset dirs k := by
  simp [snakeEdges]

theorem tileSW_mem_snakeVertices {dirs : List SnakeDir} {k : ℕ} (hk : k ≤ dirs.length) :
    tileSW dirs k ∈ snakeVertices dirs :=
  mem_snakeVertices.mpr ⟨k, hk, by simp [tileCorners]⟩

theorem tileSE_mem_snakeVertices {dirs : List SnakeDir} {k : ℕ} (hk : k ≤ dirs.length) :
    tileSE dirs k ∈ snakeVertices dirs :=
  mem_snakeVertices.mpr ⟨k, hk, by simp [tileCorners]⟩

theorem tileNW_mem_snakeVertices {dirs : List SnakeDir} {k : ℕ} (hk : k ≤ dirs.length) :
    tileNW dirs k ∈ snakeVertices dirs :=
  mem_snakeVertices.mpr ⟨k, hk, by simp [tileCorners]⟩

theorem tileNE_mem_snakeVertices {dirs : List SnakeDir} {k : ℕ} (hk : k ≤ dirs.length) :
    tileNE dirs k ∈ snakeVertices dirs :=
  mem_snakeVertices.mpr ⟨k, hk, by simp [tileCorners]⟩

theorem zero_mem_snakeVertices (dirs : List SnakeDir) : (0, 0) ∈ snakeVertices dirs := by
  simpa [tileSW] using tileSW_mem_snakeVertices (Nat.zero_le dirs.length)

private lemma mem_snakeVertices_coord_bound {dirs : List SnakeDir} {v : ℤ × ℤ}
    (hv : v ∈ snakeVertices dirs) :
    0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 ≤ (tileCoord dirs dirs.length).1 + 1 ∧
      v.2 ≤ (tileCoord dirs dirs.length).2 + 1 ∧
      v.1 + v.2 ≤ (dirs.length : ℤ) + 2 := by
  rcases mem_snakeVertices.mp hv with ⟨k, hk, hmem⟩
  have h1 := tileCoord_fst_nonneg dirs k
  have h2 := tileCoord_snd_nonneg dirs k
  have h3 := tileCoord_fst_le_of_le (dirs := dirs) hk
  have h4 := tileCoord_snd_le_of_le (dirs := dirs) hk
  have hs := tileCoord_sum hk
  simp only [tileCorners, tileSW, tileSE, tileNW, tileNE, Finset.mem_insert,
    Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> omega

private lemma tileCorners_append_left {dirs : List SnakeDir} (dr : SnakeDir) {k : ℕ}
    (hk : k ≤ dirs.length) : tileCorners (dirs ++ [dr]) k = tileCorners dirs k := by
  simp [tileCorners, tileSW, tileSE, tileNW, tileNE, tileCoord_append_left dr hk]

private lemma tileEdgeFinset_append_left {dirs : List SnakeDir} (dr : SnakeDir) {k : ℕ}
    (hk : k ≤ dirs.length) : tileEdgeFinset (dirs ++ [dr]) k = tileEdgeFinset dirs k := by
  simp [tileEdgeFinset, tileSW, tileSE, tileNW, tileNE, tileCoord_append_left dr hk]

theorem snakeVertices_append_north (dirs : List SnakeDir) :
    snakeVertices (dirs ++ [.north]) =
      insert (tileNW (dirs ++ [.north]) (dirs.length + 1))
        (insert (tileNE (dirs ++ [.north]) (dirs.length + 1)) (snakeVertices dirs)) := by
  ext v
  simp only [mem_snakeVertices, List.length_append, List.length_cons, List.length_nil,
    Finset.mem_insert]
  constructor
  · rintro ⟨k, hk, hmem⟩
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hle : k ≤ dirs.length := Nat.lt_succ_iff.mp hlt
      rw [tileCorners_append_left .north hle] at hmem
      exact Or.inr (Or.inr ⟨k, hle, hmem⟩)
    · have hc : tileCoord (dirs ++ [.north]) (dirs.length + 1) =
          ((tileCoord dirs dirs.length).1, (tileCoord dirs dirs.length).2 + 1) := by
        simpa [SnakeDir.step] using tileCoord_append_last dirs .north
      simp only [tileCorners, tileSW, tileSE, tileNW, tileNE, hc, Finset.mem_insert,
        Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨dirs.length, le_rfl, by simp⟩)
      · exact Or.inr (Or.inr ⟨dirs.length, le_rfl, by simp⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | ⟨k, hk, hmem⟩)
    · exact ⟨dirs.length + 1, le_rfl, by simp [tileCorners]⟩
    · exact ⟨dirs.length + 1, le_rfl, by simp [tileCorners]⟩
    · exact ⟨k, Nat.le_succ_of_le hk, by rwa [tileCorners_append_left .north hk]⟩

theorem snakeVertices_append_east (dirs : List SnakeDir) :
    snakeVertices (dirs ++ [.east]) =
      insert (tileSE (dirs ++ [.east]) (dirs.length + 1))
        (insert (tileNE (dirs ++ [.east]) (dirs.length + 1)) (snakeVertices dirs)) := by
  ext v
  simp only [mem_snakeVertices, List.length_append, List.length_cons, List.length_nil,
    Finset.mem_insert]
  constructor
  · rintro ⟨k, hk, hmem⟩
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hle : k ≤ dirs.length := Nat.lt_succ_iff.mp hlt
      rw [tileCorners_append_left .east hle] at hmem
      exact Or.inr (Or.inr ⟨k, hle, hmem⟩)
    · have hc : tileCoord (dirs ++ [.east]) (dirs.length + 1) =
          ((tileCoord dirs dirs.length).1 + 1, (tileCoord dirs dirs.length).2) := by
        simpa [SnakeDir.step] using tileCoord_append_last dirs .east
      simp only [tileCorners, tileSW, tileSE, tileNW, tileNE, hc, Finset.mem_insert,
        Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨dirs.length, le_rfl, by simp⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨dirs.length, le_rfl, by simp⟩)
      · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | ⟨k, hk, hmem⟩)
    · exact ⟨dirs.length + 1, le_rfl, by simp [tileCorners]⟩
    · exact ⟨dirs.length + 1, le_rfl, by simp [tileCorners]⟩
    · exact ⟨k, Nat.le_succ_of_le hk, by rwa [tileCorners_append_left .east hk]⟩

/-- The snake graph with `d = dirs.length + 1` tiles has `2 * dirs.length + 4` vertices. -/
theorem card_snakeVertices (dirs : List SnakeDir) :
    #(snakeVertices dirs) = 2 * dirs.length + 4 := by
  induction dirs using List.reverseRecOn with
  | nil =>
    have h4 : (snakeVertices []).card = 4 := by decide
    simpa using h4
  | append_singleton dirs dr ih =>
    cases dr
    · have hc : tileCoord (dirs ++ [.north]) (dirs.length + 1) =
          ((tileCoord dirs dirs.length).1, (tileCoord dirs dirs.length).2 + 1) := by
        simpa [SnakeDir.step] using tileCoord_append_last dirs .north
      have hNW : tileNW (dirs ++ [.north]) (dirs.length + 1) ∉
          insert (tileNE (dirs ++ [.north]) (dirs.length + 1)) (snakeVertices dirs) := by
        simp only [Finset.mem_insert, tileNW, tileNE, hc, Prod.mk.injEq]
        rintro (⟨h1, _⟩ | hmem)
        · omega
        · have hb := mem_snakeVertices_coord_bound hmem; omega
      have hNE : tileNE (dirs ++ [.north]) (dirs.length + 1) ∉ snakeVertices dirs := by
        intro hmem
        have hb := mem_snakeVertices_coord_bound hmem
        simp only [tileNE, hc] at hb; omega
      rw [snakeVertices_append_north, Finset.card_insert_of_notMem hNW,
        Finset.card_insert_of_notMem hNE, ih]
      simp; omega
    · have hc : tileCoord (dirs ++ [.east]) (dirs.length + 1) =
          ((tileCoord dirs dirs.length).1 + 1, (tileCoord dirs dirs.length).2) := by
        simpa [SnakeDir.step] using tileCoord_append_last dirs .east
      have hSE : tileSE (dirs ++ [.east]) (dirs.length + 1) ∉
          insert (tileNE (dirs ++ [.east]) (dirs.length + 1)) (snakeVertices dirs) := by
        simp only [Finset.mem_insert, tileSE, tileNE, hc, Prod.mk.injEq]
        rintro (⟨_, h2⟩ | hmem)
        · omega
        · have hb := mem_snakeVertices_coord_bound hmem; omega
      have hNE : tileNE (dirs ++ [.east]) (dirs.length + 1) ∉ snakeVertices dirs := by
        intro hmem
        have hb := mem_snakeVertices_coord_bound hmem
        simp only [tileNE, hc] at hb; omega
      rw [snakeVertices_append_east, Finset.card_insert_of_notMem hSE,
        Finset.card_insert_of_notMem hNE, ih]
      simp; omega

theorem snakeEdges_append_north (dirs : List SnakeDir) :
    snakeEdges (dirs ++ [.north]) =
      insert s(tileSW (dirs ++ [.north]) (dirs.length + 1),
               tileNW (dirs ++ [.north]) (dirs.length + 1))
        (insert s(tileNW (dirs ++ [.north]) (dirs.length + 1),
                  tileNE (dirs ++ [.north]) (dirs.length + 1))
          (insert s(tileSE (dirs ++ [.north]) (dirs.length + 1),
                    tileNE (dirs ++ [.north]) (dirs.length + 1)) (snakeEdges dirs))) := by
  have hc : tileCoord (dirs ++ [.north]) (dirs.length + 1) =
      ((tileCoord dirs dirs.length).1, (tileCoord dirs dirs.length).2 + 1) := by
    simpa [SnakeDir.step] using tileCoord_append_last dirs .north
  ext e
  simp only [mem_snakeEdges, List.length_append, List.length_cons, List.length_nil,
    Finset.mem_insert]
  constructor
  · rintro ⟨k, hk, hmem⟩
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hle : k ≤ dirs.length := Nat.lt_succ_iff.mp hlt
      rw [tileEdgeFinset_append_left .north hle] at hmem
      exact Or.inr (Or.inr (Or.inr ⟨k, hle, hmem⟩))
    · simp only [tileEdgeFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · refine Or.inr (Or.inr (Or.inr ⟨dirs.length, le_rfl, ?_⟩))
        simp [tileEdgeFinset, tileSW, tileSE, tileNW, tileNE, hc]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  · rintro (rfl | rfl | rfl | ⟨k, hk, hmem⟩)
    · exact ⟨dirs.length + 1, le_rfl, by simp [tileEdgeFinset]⟩
    · exact ⟨dirs.length + 1, le_rfl, by simp [tileEdgeFinset]⟩
    · exact ⟨dirs.length + 1, le_rfl, by simp [tileEdgeFinset]⟩
    · exact ⟨k, Nat.le_succ_of_le hk, by rwa [tileEdgeFinset_append_left .north hk]⟩

theorem snakeEdges_append_east (dirs : List SnakeDir) :
    snakeEdges (dirs ++ [.east]) =
      insert s(tileSW (dirs ++ [.east]) (dirs.length + 1),
               tileSE (dirs ++ [.east]) (dirs.length + 1))
        (insert s(tileSE (dirs ++ [.east]) (dirs.length + 1),
                  tileNE (dirs ++ [.east]) (dirs.length + 1))
          (insert s(tileNW (dirs ++ [.east]) (dirs.length + 1),
                    tileNE (dirs ++ [.east]) (dirs.length + 1)) (snakeEdges dirs))) := by
  have hc : tileCoord (dirs ++ [.east]) (dirs.length + 1) =
      ((tileCoord dirs dirs.length).1 + 1, (tileCoord dirs dirs.length).2) := by
    simpa [SnakeDir.step] using tileCoord_append_last dirs .east
  ext e
  simp only [mem_snakeEdges, List.length_append, List.length_cons, List.length_nil,
    Finset.mem_insert]
  constructor
  · rintro ⟨k, hk, hmem⟩
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hle : k ≤ dirs.length := Nat.lt_succ_iff.mp hlt
      rw [tileEdgeFinset_append_left .east hle] at hmem
      exact Or.inr (Or.inr (Or.inr ⟨k, hle, hmem⟩))
    · simp only [tileEdgeFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · refine Or.inr (Or.inr (Or.inr ⟨dirs.length, le_rfl, ?_⟩))
        simp [tileEdgeFinset, tileSW, tileSE, tileNW, tileNE, hc]
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl | ⟨k, hk, hmem⟩)
    · exact ⟨dirs.length + 1, le_rfl, by simp [tileEdgeFinset]⟩
    · exact ⟨dirs.length + 1, le_rfl, by simp [tileEdgeFinset]⟩
    · exact ⟨dirs.length + 1, le_rfl, by simp [tileEdgeFinset]⟩
    · exact ⟨k, Nat.le_succ_of_le hk, by rwa [tileEdgeFinset_append_left .east hk]⟩

/-- Every edge of `snakeEdges dirs` joins two `gridGraphZ2`-adjacent vertices in
`snakeVertices dirs`. -/
theorem snakeEdges_adj {dirs : List SnakeDir} {u v : ℤ × ℤ} (h : s(u, v) ∈ snakeEdges dirs) :
    u ∈ snakeVertices dirs ∧ v ∈ snakeVertices dirs ∧ gridGraphZ2.Adj u v := by
  rcases mem_snakeEdges.mp h with ⟨k, hk, hmem⟩
  simp only [tileEdgeFinset, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
  have huw : tileSW dirs k ∈ snakeVertices dirs := tileSW_mem_snakeVertices hk
  have hue : tileSE dirs k ∈ snakeVertices dirs := tileSE_mem_snakeVertices hk
  have hun : tileNW dirs k ∈ snakeVertices dirs := tileNW_mem_snakeVertices hk
  have hne : tileNE dirs k ∈ snakeVertices dirs := tileNE_mem_snakeVertices hk
  rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨huw, hue, by rw [gridGraphZ2_adj]; simp [tileSW, tileSE]⟩
  · exact ⟨hue, huw, by rw [gridGraphZ2_adj]; simp [tileSW, tileSE]⟩
  · exact ⟨huw, hun, by rw [gridGraphZ2_adj]; simp [tileSW, tileNW]⟩
  · exact ⟨hun, huw, by rw [gridGraphZ2_adj]; simp [tileSW, tileNW]⟩
  · exact ⟨hun, hne, by rw [gridGraphZ2_adj]; simp [tileNW, tileNE]⟩
  · exact ⟨hne, hun, by rw [gridGraphZ2_adj]; simp [tileNW, tileNE]⟩
  · exact ⟨hue, hne, by rw [gridGraphZ2_adj]; simp [tileSE, tileNE]⟩
  · exact ⟨hne, hue, by rw [gridGraphZ2_adj]; simp [tileSE, tileNE]⟩

/-- The snake graph with `d = dirs.length + 1` tiles has `3 * dirs.length + 4` edges. -/
theorem card_snakeEdges (dirs : List SnakeDir) :
    #(snakeEdges dirs) = 3 * dirs.length + 4 := by
  induction dirs using List.reverseRecOn with
  | nil =>
    have h4 : (snakeEdges []).card = 4 := by decide
    simpa using h4
  | append_singleton dirs dr ih =>
    cases dr
    · have hc : tileCoord (dirs ++ [.north]) (dirs.length + 1) =
          ((tileCoord dirs dirs.length).1, (tileCoord dirs dirs.length).2 + 1) := by
        simpa [SnakeDir.step] using tileCoord_append_last dirs .north
      have hNW_notin :
          ((tileCoord dirs dirs.length).1, (tileCoord dirs dirs.length).2 + 1 + 1) ∉
            snakeVertices dirs := by
        intro hmem; have hb := mem_snakeVertices_coord_bound hmem; omega
      have hNE_notin :
          ((tileCoord dirs dirs.length).1 + 1, (tileCoord dirs dirs.length).2 + 1 + 1) ∉
            snakeVertices dirs := by
        intro hmem; have hb := mem_snakeVertices_coord_bound hmem; omega
      have he3 : s(tileSE (dirs ++ [.north]) (dirs.length + 1),
          tileNE (dirs ++ [.north]) (dirs.length + 1)) ∉ snakeEdges dirs := by
        intro h; have hv := (snakeEdges_adj h).2.1
        simp only [tileNE, hc] at hv; exact hNE_notin hv
      have he2 : s(tileNW (dirs ++ [.north]) (dirs.length + 1),
          tileNE (dirs ++ [.north]) (dirs.length + 1)) ∉
          insert s(tileSE (dirs ++ [.north]) (dirs.length + 1),
            tileNE (dirs ++ [.north]) (dirs.length + 1)) (snakeEdges dirs) := by
        simp only [Finset.mem_insert, Sym2.eq_iff, tileNW, tileNE, tileSE, hc, Prod.mk.injEq]
        rintro ((⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) | h)
        · omega
        · omega
        · exact hNE_notin (snakeEdges_adj h).2.1
      have he1 : s(tileSW (dirs ++ [.north]) (dirs.length + 1),
          tileNW (dirs ++ [.north]) (dirs.length + 1)) ∉
          insert s(tileNW (dirs ++ [.north]) (dirs.length + 1),
            tileNE (dirs ++ [.north]) (dirs.length + 1))
            (insert s(tileSE (dirs ++ [.north]) (dirs.length + 1),
              tileNE (dirs ++ [.north]) (dirs.length + 1)) (snakeEdges dirs)) := by
        simp only [Finset.mem_insert, Sym2.eq_iff, tileSW, tileNW, tileNE, tileSE, hc,
          Prod.mk.injEq]
        rintro ((⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) |
          (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) | h)
        · omega
        · omega
        · omega
        · omega
        · exact hNW_notin (snakeEdges_adj h).2.1
      rw [snakeEdges_append_north, Finset.card_insert_of_notMem he1,
        Finset.card_insert_of_notMem he2, Finset.card_insert_of_notMem he3, ih]
      simp; omega
    · have hc : tileCoord (dirs ++ [.east]) (dirs.length + 1) =
          ((tileCoord dirs dirs.length).1 + 1, (tileCoord dirs dirs.length).2) := by
        simpa [SnakeDir.step] using tileCoord_append_last dirs .east
      have hSE_notin :
          ((tileCoord dirs dirs.length).1 + 1 + 1, (tileCoord dirs dirs.length).2) ∉
            snakeVertices dirs := by
        intro hmem; have hb := mem_snakeVertices_coord_bound hmem; omega
      have hNE_notin :
          ((tileCoord dirs dirs.length).1 + 1 + 1, (tileCoord dirs dirs.length).2 + 1) ∉
            snakeVertices dirs := by
        intro hmem; have hb := mem_snakeVertices_coord_bound hmem; omega
      have he3 : s(tileNW (dirs ++ [.east]) (dirs.length + 1),
          tileNE (dirs ++ [.east]) (dirs.length + 1)) ∉ snakeEdges dirs := by
        intro h; have hv := (snakeEdges_adj h).2.1
        simp only [tileNE, hc] at hv; exact hNE_notin hv
      have he2 : s(tileSE (dirs ++ [.east]) (dirs.length + 1),
          tileNE (dirs ++ [.east]) (dirs.length + 1)) ∉
          insert s(tileNW (dirs ++ [.east]) (dirs.length + 1),
            tileNE (dirs ++ [.east]) (dirs.length + 1)) (snakeEdges dirs) := by
        simp only [Finset.mem_insert, Sym2.eq_iff, tileNW, tileNE, tileSE, hc, Prod.mk.injEq]
        rintro ((⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) | h)
        · omega
        · omega
        · exact hNE_notin (snakeEdges_adj h).2.1
      have he1 : s(tileSW (dirs ++ [.east]) (dirs.length + 1),
          tileSE (dirs ++ [.east]) (dirs.length + 1)) ∉
          insert s(tileSE (dirs ++ [.east]) (dirs.length + 1),
            tileNE (dirs ++ [.east]) (dirs.length + 1))
            (insert s(tileNW (dirs ++ [.east]) (dirs.length + 1),
              tileNE (dirs ++ [.east]) (dirs.length + 1)) (snakeEdges dirs)) := by
        simp only [Finset.mem_insert, Sym2.eq_iff, tileSW, tileNW, tileNE, tileSE, hc,
          Prod.mk.injEq]
        rintro ((⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) |
          (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) | h)
        · omega
        · omega
        · omega
        · omega
        · exact hSE_notin (snakeEdges_adj h).2.1
      rw [snakeEdges_append_east, Finset.card_insert_of_notMem he1,
        Finset.card_insert_of_notMem he2, Finset.card_insert_of_notMem he3, ih]
      simp; omega

/-! ### 3. Coordinate-Sum Level Grading -/

/-- Vertices of `snakeVertices dirs` having coordinate sum `x + y = m`. -/
def levelVertices (dirs : List SnakeDir) (m : ℤ) : Finset (ℤ × ℤ) :=
  (snakeVertices dirs).filter fun v ↦ v.1 + v.2 = m

theorem levelVertices_def (dirs : List SnakeDir) (m : ℤ) :
    levelVertices dirs m = (snakeVertices dirs).filter fun v ↦ v.1 + v.2 = m := by rfl

@[simp, grind =]
theorem mem_levelVertices {dirs : List SnakeDir} {m : ℤ} {v : ℤ × ℤ} :
    v ∈ levelVertices dirs m ↔ v ∈ snakeVertices dirs ∧ v.1 + v.2 = m := by
  simp [levelVertices]

theorem levelVertices_zero (dirs : List SnakeDir) :
    levelVertices dirs 0 = {(0, 0)} := by
  ext v
  simp only [mem_levelVertices, Finset.mem_singleton]
  refine ⟨fun ⟨hv, _⟩ ↦ ?_, ?_⟩
  · have hb := mem_snakeVertices_coord_bound hv
    ext <;> omega
  · rintro rfl
    exact ⟨zero_mem_snakeVertices dirs, by omega⟩

theorem levelVertices_top (dirs : List SnakeDir) :
    levelVertices dirs ((dirs.length : ℤ) + 2) = {tileNE dirs dirs.length} := by
  ext v
  simp only [mem_levelVertices, Finset.mem_singleton]
  refine ⟨fun ⟨hv, hs⟩ ↦ ?_, ?_⟩
  · rcases mem_snakeVertices.mp hv with ⟨k, hk, hmem⟩
    have hsum := tileCorners_sums hk
    simp only [tileCorners, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · have hk_eq : k = dirs.length := by omega
      subst hk_eq; rfl
  · rintro rfl
    exact ⟨tileNE_mem_snakeVertices le_rfl, (tileCorners_sums le_rfl).2.2.2⟩

/-- For every tile index `k ≤ dirs.length`, the vertices at coordinate sum `k + 1` are
precisely the two diagonal endpoints `{tileNW dirs k, tileSE dirs k}` of tile `k`. -/
theorem levelVertices_eq_pair {dirs : List SnakeDir} {k : ℕ} (hk : k ≤ dirs.length) :
    levelVertices dirs ((k : ℤ) + 1) = {tileNW dirs k, tileSE dirs k} := by
  ext v
  simp only [mem_levelVertices, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, hs⟩
    rcases mem_snakeVertices.mp hv with ⟨j, hj, hmem⟩
    have hjs := tileCorners_sums hj
    simp only [tileCorners, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · have hj_eq : j = k + 1 := by omega
      have hklt : k < dirs.length := by omega
      have hsucc := tileCoord_succ hklt
      simp only [tileSW, hj_eq, hsucc]
      cases hdir : dirs[k]
      · exact Or.inl (by simp [tileNW, SnakeDir.step])
      · exact Or.inr (by simp [tileSE, SnakeDir.step])
    · have hj_eq : j = k := by omega
      subst hj_eq; exact Or.inr rfl
    · have hj_eq : j = k := by omega
      subst hj_eq; exact Or.inl rfl
    · have hj1 : j + 1 = k := by omega
      have hsucc := tileCoord_succ (by omega : j < dirs.length)
      simp only [tileNE, tileNW, tileSE]
      cases hdir : dirs[j]
      · have h0 : (tileCoord dirs k).1 = (tileCoord dirs (j + 1)).1 := by rw [hj1]
        have h1 : (tileCoord dirs k).2 = (tileCoord dirs (j + 1)).2 := by rw [hj1]
        simp only [hsucc, hdir, SnakeDir.step] at h0 h1
        exact Or.inr (Prod.ext (by omega) (by omega))
      · have h0 : (tileCoord dirs k).1 = (tileCoord dirs (j + 1)).1 := by rw [hj1]
        have h1 : (tileCoord dirs k).2 = (tileCoord dirs (j + 1)).2 := by rw [hj1]
        simp only [hsucc, hdir, SnakeDir.step] at h0 h1
        exact Or.inl (Prod.ext (by omega) (by omega))
  · rintro (rfl | rfl)
    · exact ⟨tileNW_mem_snakeVertices hk, (tileCorners_sums hk).2.2.1⟩
    · exact ⟨tileSE_mem_snakeVertices hk, (tileCorners_sums hk).2.1⟩

/-- Every intermediate coordinate-sum level `k + 1` (`k ≤ dirs.length`) contains exactly two
vertices. -/
theorem card_levelVertices {dirs : List SnakeDir} {k : ℕ} (hk : k ≤ dirs.length) :
    #(levelVertices dirs ((k : ℤ) + 1)) = 2 := by
  rw [levelVertices_eq_pair hk, Finset.card_pair (tileSE_ne_tileNW dirs k).symm]

/-! ### 4. Boundary Edges and Perfect Matchings -/

/-- South boundary edge `s((0, 0), (1, 0))` of tile `0`, conventionally labeled `a`. -/
def initAEdge (dirs : List SnakeDir) : Sym2 (ℤ × ℤ) :=
  s(tileSW dirs 0, tileSE dirs 0)

/-- Definitional unfolding of `initAEdge`. -/
theorem initAEdge_def (dirs : List SnakeDir) :
    initAEdge dirs = s(tileSW dirs 0, tileSE dirs 0) := by rfl

/-- West boundary edge `s((0, 0), (0, 1))` of tile `0`, conventionally labeled `b`. -/
def initBEdge (dirs : List SnakeDir) : Sym2 (ℤ × ℤ) :=
  s(tileSW dirs 0, tileNW dirs 0)

/-- Definitional unfolding of `initBEdge`. -/
theorem initBEdge_def (dirs : List SnakeDir) :
    initBEdge dirs = s(tileSW dirs 0, tileNW dirs 0) := by rfl

/-- Final boundary edge incident to `tileNE dirs dirs.length`, conventionally labeled `w`.
Under the parity convention for `d = dirs.length + 1` tiles, this is the north edge
`s(tileNW, tileNE)` of the last tile when `d` is odd, and its east edge `s(tileSE, tileNE)`
when `d` is even. -/
def finalWEdge (dirs : List SnakeDir) : Sym2 (ℤ × ℤ) :=
  if (dirs.length + 1) % 2 = 1 then
    s(tileNW dirs dirs.length, tileNE dirs dirs.length)
  else
    s(tileSE dirs dirs.length, tileNE dirs dirs.length)

/-- Definitional unfolding of `finalWEdge`. -/
theorem finalWEdge_def (dirs : List SnakeDir) :
    finalWEdge dirs =
      if (dirs.length + 1) % 2 = 1 then
        s(tileNW dirs dirs.length, tileNE dirs dirs.length)
      else
        s(tileSE dirs dirs.length, tileNE dirs dirs.length) := by rfl

/-- Final boundary edge incident to `tileNE dirs dirs.length`, conventionally labeled `z`
(complementary to `finalWEdge`). Under the parity convention for `d = dirs.length + 1` tiles,
this is the east edge `s(tileSE, tileNE)` of the last tile when `d` is odd, and its north edge
`s(tileNW, tileNE)` when `d` is even. -/
def finalZEdge (dirs : List SnakeDir) : Sym2 (ℤ × ℤ) :=
  if (dirs.length + 1) % 2 = 1 then
    s(tileSE dirs dirs.length, tileNE dirs dirs.length)
  else
    s(tileNW dirs dirs.length, tileNE dirs dirs.length)

/-- Definitional unfolding of `finalZEdge`. -/
theorem finalZEdge_def (dirs : List SnakeDir) :
    finalZEdge dirs =
      if (dirs.length + 1) % 2 = 1 then
        s(tileSE dirs dirs.length, tileNE dirs dirs.length)
      else
        s(tileNW dirs dirs.length, tileNE dirs dirs.length) := by rfl

/-- Internal edge shared by tile `j` and tile `j + 1` (`j < dirs.length`): the north edge of
tile `j` if `dirs[j]? = some .north`, and its east edge otherwise. -/
def sharedEdge (dirs : List SnakeDir) (j : ℕ) : Sym2 (ℤ × ℤ) :=
  if dirs[j]? = some .north then
    s(tileNW dirs j, tileNE dirs j)
  else
    s(tileSE dirs j, tileNE dirs j)

/-- Definitional unfolding of `sharedEdge`. -/
theorem sharedEdge_def (dirs : List SnakeDir) (j : ℕ) :
    sharedEdge dirs j =
      if dirs[j]? = some .north then
        s(tileNW dirs j, tileNE dirs j)
      else
        s(tileSE dirs j, tileNE dirs j) := by rfl

theorem initAEdge_mem_snakeEdges (dirs : List SnakeDir) :
    initAEdge dirs ∈ snakeEdges dirs :=
  mem_snakeEdges.mpr ⟨0, Nat.zero_le _, by simp [initAEdge, tileEdgeFinset]⟩

theorem initBEdge_mem_snakeEdges (dirs : List SnakeDir) :
    initBEdge dirs ∈ snakeEdges dirs :=
  mem_snakeEdges.mpr ⟨0, Nat.zero_le _, by simp [initBEdge, tileEdgeFinset]⟩

theorem finalWEdge_mem_snakeEdges (dirs : List SnakeDir) :
    finalWEdge dirs ∈ snakeEdges dirs := by
  refine mem_snakeEdges.mpr ⟨dirs.length, le_rfl, ?_⟩
  rw [finalWEdge]; split_ifs <;> simp [tileEdgeFinset]

theorem finalZEdge_mem_snakeEdges (dirs : List SnakeDir) :
    finalZEdge dirs ∈ snakeEdges dirs := by
  refine mem_snakeEdges.mpr ⟨dirs.length, le_rfl, ?_⟩
  rw [finalZEdge]; split_ifs <;> simp [tileEdgeFinset]

theorem sharedEdge_mem_snakeEdges {dirs : List SnakeDir} {j : ℕ} (hj : j < dirs.length) :
    sharedEdge dirs j ∈ snakeEdges dirs := by
  refine mem_snakeEdges.mpr ⟨j, Nat.le_of_lt hj, ?_⟩
  rw [sharedEdge]; split_ifs <;> simp [tileEdgeFinset]

theorem initAEdge_ne_initBEdge (dirs : List SnakeDir) :
    initAEdge dirs ≠ initBEdge dirs := by
  simp [initAEdge, initBEdge, tileSW, tileSE, tileNW]

theorem finalWEdge_ne_finalZEdge (dirs : List SnakeDir) :
    finalWEdge dirs ≠ finalZEdge dirs := by
  rw [finalWEdge, finalZEdge]
  split_ifs <;> simp [tileNW, tileSE, tileNE, Prod.ext_iff]

/-- Every edge in `snakeEdges dirs` incident to `(0, 0)` is either `initAEdge dirs` or
`initBEdge dirs`. -/
theorem mem_snakeEdges_zero_iff {dirs : List SnakeDir} {v : ℤ × ℤ}
    (h : s((0, 0), v) ∈ snakeEdges dirs) :
    s((0, 0), v) = initAEdge dirs ∨ s((0, 0), v) = initBEdge dirs := by
  have hadj := (snakeEdges_adj h).2.2
  have hv := (snakeEdges_adj h).2.1
  rcases mem_snakeVertices_coord_bound hv with ⟨hv1, hv2, _, _, _⟩
  rw [gridGraphZ2_adj_iff] at hadj
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · exfalso; omega
  · have : v = (0, 1) := Prod.ext h1.symm (by omega)
    subst this; right; simp [initBEdge, tileSW, tileNW]
  · exfalso; omega
  · have : v = (1, 0) := Prod.ext (by omega) h2.symm
    subst this; left; simp [initAEdge, tileSW, tileSE]

/-- Every edge in `snakeEdges dirs` incident to the northeast corner `tileNE dirs dirs.length` is
either `finalWEdge dirs` or `finalZEdge dirs`. -/
theorem mem_snakeEdges_top_iff {dirs : List SnakeDir} {v : ℤ × ℤ}
    (h : s(tileNE dirs dirs.length, v) ∈ snakeEdges dirs) :
    s(tileNE dirs dirs.length, v) = finalWEdge dirs ∨
      s(tileNE dirs dirs.length, v) = finalZEdge dirs := by
  have hadj := (snakeEdges_adj h).2.2
  have hv := (snakeEdges_adj h).2.1
  rcases mem_snakeVertices_coord_bound hv with ⟨_, _, hb1, hb2, _⟩
  rw [gridGraphZ2_adj_iff] at hadj
  dsimp [tileNE] at hadj
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have hv_eq : v = tileSE dirs dirs.length :=
      Prod.ext (by simp [tileSE]; omega) (by simp [tileSE]; omega)
    rw [hv_eq, finalWEdge, finalZEdge]
    split_ifs <;> simp
  · exfalso; omega
  · have hv_eq : v = tileNW dirs dirs.length :=
      Prod.ext (by simp [tileNW]; omega) (by simp [tileNW]; omega)
    rw [hv_eq, finalWEdge, finalZEdge]
    split_ifs <;> simp
  · exfalso; omega

/-- A perfect matching of the snake graph $\mathcal{G}(dirs)$: a fixed-point-free involution on
`snakeVertices dirs` (`TauCeti.PerfectMatching`) whose matched vertex pairs all belong to
`snakeEdges dirs`. -/
@[ext]
structure SnakePerfectMatching (dirs : List SnakeDir) where
  /-- Underlying `TauCeti.PerfectMatching` on the vertex type `snakeVertices dirs`. -/
  toPerfectMatching : TauCeti.PerfectMatching (snakeVertices dirs)
  /-- Every matched pair of vertices forms an edge of the snake graph. -/
  mem_edges : ∀ v : snakeVertices dirs,
    s(v.1, (toPerfectMatching.val v).1) ∈ snakeEdges dirs

namespace SnakePerfectMatching

instance (dirs : List SnakeDir) : DecidableEq (SnakePerfectMatching dirs) :=
  fun P Q ↦ decidable_of_iff (P.toPerfectMatching = Q.toPerfectMatching)
    ⟨fun h ↦ SnakePerfectMatching.ext h, fun h ↦ by subst h; rfl⟩

instance (dirs : List SnakeDir) : Fintype (SnakePerfectMatching dirs) :=
  Fintype.ofEquiv
    { P : TauCeti.PerfectMatching (snakeVertices dirs) //
        ∀ v : snakeVertices dirs, s(v.1, (P.val v).1) ∈ snakeEdges dirs }
    { toFun := fun ⟨P, h⟩ ↦ ⟨P, h⟩
      invFun := fun P ↦ ⟨P.toPerfectMatching, P.mem_edges⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The finite set of grid edges belonging to a perfect matching `P`. -/
def edgeSet {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) : Finset (Sym2 (ℤ × ℤ)) :=
  (Finset.univ : Finset (snakeVertices dirs)).image fun v ↦
    s(v.1, (P.toPerfectMatching.val v).1)

theorem edgeSet_def {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.edgeSet = (Finset.univ : Finset (snakeVertices dirs)).image fun v ↦
      s(v.1, (P.toPerfectMatching.val v).1) := by rfl

theorem edgeSet_subset {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.edgeSet ⊆ snakeEdges dirs := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩
  exact P.mem_edges v

theorem mem_edgeSet_iff {dirs : List SnakeDir} {P : SnakePerfectMatching dirs}
    {u v : ℤ × ℤ} :
    s(u, v) ∈ P.edgeSet ↔
      ∃ hu : u ∈ snakeVertices dirs, (P.toPerfectMatching.val ⟨u, hu⟩).1 = v := by
  rw [edgeSet_def, Finset.mem_image]
  constructor
  · rintro ⟨w, _, hw⟩
    rw [Sym2.eq_iff] at hw
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w.2, rfl⟩
    · refine ⟨(P.toPerfectMatching.val w).2, ?_⟩
      exact congrArg Subtype.val (P.toPerfectMatching.apply_apply w)
  · rintro ⟨hu, hval⟩
    refine ⟨⟨u, hu⟩, Finset.mem_univ _, ?_⟩
    rw [hval, Sym2.eq_swap]

theorem edgeSet_injective (dirs : List SnakeDir) :
    Function.Injective (edgeSet (dirs := dirs)) := by
  intro P Q hPQ
  refine SnakePerfectMatching.ext (Subtype.ext (Equiv.ext fun v ↦ ?_))
  have hv : s(v.1, (P.toPerfectMatching.val v).1) ∈ P.edgeSet :=
    mem_edgeSet_iff.mpr ⟨v.2, rfl⟩
  rw [hPQ, mem_edgeSet_iff] at hv
  rcases hv with ⟨_, h⟩
  exact Subtype.ext h.symm

/-- Predicate asserting that the initial vertex `(0, 0)` is matched along `initAEdge` (`a`). -/
def usesA {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) : Prop :=
  initAEdge dirs ∈ P.edgeSet

/-- Definitional unfolding of `usesA`. -/
theorem usesA_def {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.usesA = (initAEdge dirs ∈ P.edgeSet) := by rfl

/-- Characterization of `usesA` in terms of `edgeSet`. -/
@[simp, grind =]
theorem usesA_iff {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.usesA ↔ initAEdge dirs ∈ P.edgeSet := by rfl

/-- Predicate asserting that the initial vertex `(0, 0)` is matched along `initBEdge` (`b`). -/
def usesB {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) : Prop :=
  initBEdge dirs ∈ P.edgeSet

/-- Definitional unfolding of `usesB`. -/
theorem usesB_def {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.usesB = (initBEdge dirs ∈ P.edgeSet) := by rfl

/-- Characterization of `usesB` in terms of `edgeSet`. -/
@[simp, grind =]
theorem usesB_iff {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.usesB ↔ initBEdge dirs ∈ P.edgeSet := by rfl

/-- Predicate asserting that the final vertex is matched along `finalWEdge` (`w`). -/
def usesW {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) : Prop :=
  finalWEdge dirs ∈ P.edgeSet

/-- Definitional unfolding of `usesW`. -/
theorem usesW_def {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.usesW = (finalWEdge dirs ∈ P.edgeSet) := by rfl

/-- Characterization of `usesW` in terms of `edgeSet`. -/
@[simp, grind =]
theorem usesW_iff {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.usesW ↔ finalWEdge dirs ∈ P.edgeSet := by rfl

/-- Predicate asserting that the final vertex is matched along `finalZEdge` (`z`). -/
def usesZ {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) : Prop :=
  finalZEdge dirs ∈ P.edgeSet

/-- Definitional unfolding of `usesZ`. -/
theorem usesZ_def {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.usesZ = (finalZEdge dirs ∈ P.edgeSet) := by rfl

/-- Characterization of `usesZ` in terms of `edgeSet`. -/
@[simp, grind =]
theorem usesZ_iff {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.usesZ ↔ finalZEdge dirs ∈ P.edgeSet := by rfl

theorem usesA_or_usesB {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.usesA ∨ P.usesB := by
  let v0 : snakeVertices dirs := ⟨(0, 0), zero_mem_snakeVertices dirs⟩
  have he := P.mem_edges v0
  have hmem : s(v0.1, (P.toPerfectMatching.val v0).1) ∈ P.edgeSet :=
    mem_edgeSet_iff.mpr ⟨v0.2, rfl⟩
  rcases mem_snakeEdges_zero_iff he with h | h
  · exact Or.inl (by rw [usesA_def, ← h]; exact hmem)
  · exact Or.inr (by rw [usesB_def, ← h]; exact hmem)

theorem not_usesA_and_usesB {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    ¬ (P.usesA ∧ P.usesB) := by
  rintro ⟨hA, hB⟩
  rw [usesA_def, initAEdge_def, tileSW_def, tileSE_def, tileCoord_zero, mem_edgeSet_iff] at hA
  rw [usesB_def, initBEdge_def, tileSW_def, tileNW_def, tileCoord_zero, mem_edgeSet_iff] at hB
  rcases hA with ⟨h0, hA⟩
  rcases hB with ⟨_, hB⟩
  have hsame : (P.toPerfectMatching.val ⟨(0, 0), h0⟩).1 = ((0 : ℤ), (1 : ℤ)) := hB
  rw [hA] at hsame
  exact (by decide : ((0 : ℤ) + 1, (0 : ℤ)) ≠ ((0 : ℤ), (0 : ℤ) + 1)) hsame

theorem usesW_or_usesZ {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P.usesW ∨ P.usesZ := by
  let vT : snakeVertices dirs :=
    ⟨tileNE dirs dirs.length, tileNE_mem_snakeVertices le_rfl⟩
  have he := P.mem_edges vT
  have hmem : s(vT.1, (P.toPerfectMatching.val vT).1) ∈ P.edgeSet :=
    mem_edgeSet_iff.mpr ⟨vT.2, rfl⟩
  rcases mem_snakeEdges_top_iff he with h | h
  · exact Or.inl (by rw [usesW_def, ← h]; exact hmem)
  · exact Or.inr (by rw [usesZ_def, ← h]; exact hmem)

theorem not_usesW_and_usesZ {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    ¬ (P.usesW ∧ P.usesZ) := by
  rintro ⟨hW, hZ⟩
  rw [usesW_def, finalWEdge_def] at hW
  rw [usesZ_def, finalZEdge_def] at hZ
  split_ifs at hW hZ
  · rw [Sym2.eq_swap, mem_edgeSet_iff] at hW
    rw [Sym2.eq_swap, mem_edgeSet_iff] at hZ
    rcases hW with ⟨h1, hW⟩
    rcases hZ with ⟨_, hZ⟩
    have hsame : tileNW dirs dirs.length = tileSE dirs dirs.length := hW.symm.trans hZ
    exact tileSE_ne_tileNW dirs dirs.length hsame.symm
  · rw [Sym2.eq_swap, mem_edgeSet_iff] at hW
    rw [Sym2.eq_swap, mem_edgeSet_iff] at hZ
    rcases hW with ⟨h1, hW⟩
    rcases hZ with ⟨_, hZ⟩
    have hsame : tileSE dirs dirs.length = tileNW dirs dirs.length := hW.symm.trans hZ
    exact tileSE_ne_tileNW dirs dirs.length hsame

end SnakePerfectMatching

/-- Perfect matchings of $\mathcal{G}(dirs)$ using the south initial edge `initAEdge` (`a`) and
the parity-selected final edge `finalWEdge` (`w`) (partition class $S_A$). -/
noncomputable def matchingsA (dirs : List SnakeDir) : Finset (SnakePerfectMatching dirs) :=
  @Finset.filter _ (fun P ↦ P.usesA ∧ P.usesW) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `matchingsA`. -/
theorem matchingsA_def (dirs : List SnakeDir) :
    matchingsA dirs =
      @Finset.filter _ (fun P ↦ P.usesA ∧ P.usesW) (Classical.decPred _) Finset.univ := by rfl

/-- Perfect matchings of $\mathcal{G}(dirs)$ using the west initial edge `initBEdge` (`b`) and
the parity-selected final edge `finalWEdge` (`w`) (partition class $S_B$). -/
noncomputable def matchingsB (dirs : List SnakeDir) : Finset (SnakePerfectMatching dirs) :=
  @Finset.filter _ (fun P ↦ P.usesB ∧ P.usesW) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `matchingsB`. -/
theorem matchingsB_def (dirs : List SnakeDir) :
    matchingsB dirs =
      @Finset.filter _ (fun P ↦ P.usesB ∧ P.usesW) (Classical.decPred _) Finset.univ := by rfl

/-- Perfect matchings of $\mathcal{G}(dirs)$ using the south initial edge `initAEdge` (`a`) and
the complementary final edge `finalZEdge` (`z`) (partition class $S_C$). -/
noncomputable def matchingsC (dirs : List SnakeDir) : Finset (SnakePerfectMatching dirs) :=
  @Finset.filter _ (fun P ↦ P.usesA ∧ P.usesZ) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `matchingsC`. -/
theorem matchingsC_def (dirs : List SnakeDir) :
    matchingsC dirs =
      @Finset.filter _ (fun P ↦ P.usesA ∧ P.usesZ) (Classical.decPred _) Finset.univ := by rfl

/-- Perfect matchings of $\mathcal{G}(dirs)$ using the west initial edge `initBEdge` (`b`) and
the complementary final edge `finalZEdge` (`z`) (partition class $S_D$). -/
noncomputable def matchingsD (dirs : List SnakeDir) : Finset (SnakePerfectMatching dirs) :=
  @Finset.filter _ (fun P ↦ P.usesB ∧ P.usesZ) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `matchingsD`. -/
theorem matchingsD_def (dirs : List SnakeDir) :
    matchingsD dirs =
      @Finset.filter _ (fun P ↦ P.usesB ∧ P.usesZ) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_matchingsA {dirs : List SnakeDir} {P : SnakePerfectMatching dirs} :
    P ∈ matchingsA dirs ↔ P.usesA ∧ P.usesW := by
  simp only [matchingsA_def, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_matchingsB {dirs : List SnakeDir} {P : SnakePerfectMatching dirs} :
    P ∈ matchingsB dirs ↔ P.usesB ∧ P.usesW := by
  simp only [matchingsB_def, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_matchingsC {dirs : List SnakeDir} {P : SnakePerfectMatching dirs} :
    P ∈ matchingsC dirs ↔ P.usesA ∧ P.usesZ := by
  simp only [matchingsC_def, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_matchingsD {dirs : List SnakeDir} {P : SnakePerfectMatching dirs} :
    P ∈ matchingsD dirs ↔ P.usesB ∧ P.usesZ := by
  simp only [matchingsD_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every perfect matching of $\mathcal{G}(dirs)$ belongs to exactly one of
`matchingsA`, `matchingsB`, `matchingsC`, or `matchingsD`. -/
theorem matchings_partition_mem {dirs : List SnakeDir} (P : SnakePerfectMatching dirs) :
    P ∈ matchingsA dirs ∨ P ∈ matchingsB dirs ∨ P ∈ matchingsC dirs ∨ P ∈ matchingsD dirs := by
  rcases P.usesA_or_usesB with hA | hB <;> rcases P.usesW_or_usesZ with hW | hZ
  · left; rw [mem_matchingsA]; exact ⟨hA, hW⟩
  · right; right; left; rw [mem_matchingsC]; exact ⟨hA, hZ⟩
  · right; left; rw [mem_matchingsB]; exact ⟨hB, hW⟩
  · right; right; right; rw [mem_matchingsD]; exact ⟨hB, hZ⟩

theorem pairwise_disjoint_matchings (dirs : List SnakeDir) :
    Disjoint (matchingsA dirs) (matchingsB dirs) ∧
    Disjoint (matchingsA dirs) (matchingsC dirs) ∧
    Disjoint (matchingsA dirs) (matchingsD dirs) ∧
    Disjoint (matchingsB dirs) (matchingsC dirs) ∧
    Disjoint (matchingsB dirs) (matchingsD dirs) ∧
    Disjoint (matchingsC dirs) (matchingsD dirs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro P h1 h2
  · rw [mem_matchingsA] at h1; rw [mem_matchingsB] at h2
    exact P.not_usesA_and_usesB ⟨h1.1, h2.1⟩
  · rw [mem_matchingsA] at h1; rw [mem_matchingsC] at h2
    exact P.not_usesW_and_usesZ ⟨h1.2, h2.2⟩
  · rw [mem_matchingsA] at h1; rw [mem_matchingsD] at h2
    exact P.not_usesA_and_usesB ⟨h1.1, h2.1⟩
  · rw [mem_matchingsB] at h1; rw [mem_matchingsC] at h2
    exact P.not_usesA_and_usesB ⟨h2.1, h1.1⟩
  · rw [mem_matchingsB] at h1; rw [mem_matchingsD] at h2
    exact P.not_usesW_and_usesZ ⟨h1.2, h2.2⟩
  · rw [mem_matchingsC] at h1; rw [mem_matchingsD] at h2
    exact P.not_usesA_and_usesB ⟨h1.1, h2.1⟩

end PaperLib.Combinatorics.SnakeGraph
