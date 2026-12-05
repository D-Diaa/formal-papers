module

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Peaceable Queens on Grid and Toroidal Chessboards

This module develops the hypergraph framework for the peaceable queens problem on finite square
grids and flat tori, together with the $(a, b)$-plaid construction on $\mathbb{T}_{2n}$ and the
Even Almost-Optimal Conjecture of Clinch, Drescher, Huynh, and Saffidine:

- **Grid and toroidal queen hypergraphs**: row, column, diagonal, and skew-diagonal subsets
  `boardRowSet`, `boardColSet`, `boardDiagSet`, `boardSkewDiagSet`, `torusDiagSet`, and
  `torusSkewDiagSet` on `squareBoard n`, `ZMod n` congruence bridges, the hypergraphs
  `gridHypergraph n` and `torusHypergraph n`, nonempty-edge characterizations, edge inclusions
  `exists_torus_edge_superset_of_grid_edge`, and the graph-adjacency bridge
  `isPeacefulBattle_gridHypergraph_iff_queenGraph` to `queenAdj`.
- **Peaceful battles and peaceable numbers**: `IsPeacefulBattle`, `IsPeaceable`,
  `peaceableNumber`, the classical peaceable queens number `peaceableQueensNumber n` ($a(n)$),
  and the toroidal peaceable queens number `torusPeaceableQueensNumber n` ($t(n)$), with full
  monotonicity, cardinality-shrinking (`IsPeaceable.of_le`,
  `isPeaceable_min_ncard_of_isPeacefulBattle`), attainment
  (`exists_isPeacefulBattle_peaceableNumber`), and comparison inequalities
  `torusPeaceableQueensNumber_le_peaceableQueensNumber` ($t(n) \le a(n)$) and
  `peaceableQueensNumber_mono` ($m \le n \implies a(m) \le a(n)$).
- **$(a, b)$-Plaids on $\mathbb{T}_{2n}$ and the Even Almost-Optimal Conjecture**: the explicit
  two-army constructions `plaidBlack n a b` and `plaidWhite n a b` on $[2n]^2$, the parity-based
  proof `isPeacefulBattle_torusHypergraph_plaidBattle` that $(B, W)$ is a peaceful battle on
  `torusHypergraph (2 * n)` whenever $a, b \le n$, the canonical conjecture predicate
  `EvenAlmostOptimalConjecture`, and its equivalent formulation
  `evenAlmostOptimalConjecture_iff_forall_max` over maximizers in $[1, k]^2$.
- **Exact small-$n$ evaluations and non-vacuity witnesses**: exact values $a(n) = t(n) = 0$
  for $n \le 2$, $a(3) = 1$, $t(3) = 0$ (the strict separation $t(3) < a(3)$), lower bounds
  $2 \le t(4)$ and $2 \le a(4)$, and an explicit $(2, 2)$-plaid witness yielding $4 \le t(6)$.

## Main declarations

- `Combinatorics.Chessboard.boardRowSet`, `Combinatorics.Chessboard.boardColSet`,
  `Combinatorics.Chessboard.boardDiagSet`, `Combinatorics.Chessboard.boardSkewDiagSet`,
  `Combinatorics.Chessboard.torusDiagSet`, `Combinatorics.Chessboard.torusSkewDiagSet`,
  `Combinatorics.Chessboard.gridHypergraph`, `Combinatorics.Chessboard.torusHypergraph`,
  `Combinatorics.Chessboard.exists_torus_edge_superset_of_grid_edge`,
  `Combinatorics.Chessboard.isPeacefulBattle_gridHypergraph_iff_queenGraph`.
- `Combinatorics.Chessboard.IsPeacefulBattle`, `Combinatorics.Chessboard.IsPeaceable`,
  `Combinatorics.Chessboard.peaceableNumber`, `Combinatorics.Chessboard.peaceableQueensNumber`,
  `Combinatorics.Chessboard.torusPeaceableQueensNumber`,
  `Combinatorics.Chessboard.torusPeaceableQueensNumber_le_peaceableQueensNumber`,
  `Combinatorics.Chessboard.peaceableQueensNumber_mono`.
- `Combinatorics.Chessboard.plaidBlack`, `Combinatorics.Chessboard.plaidWhite`,
  `Combinatorics.Chessboard.isPeacefulBattle_torusHypergraph_plaidBattle`,
  `Combinatorics.Chessboard.EvenAlmostOptimalConjecture`,
  `Combinatorics.Chessboard.evenAlmostOptimalConjecture_iff_forall_max`.
- `Combinatorics.Chessboard.peaceableQueensNumber_eq_zero_of_le_two`,
  `Combinatorics.Chessboard.torusPeaceableQueensNumber_eq_zero_of_le_two`,
  `Combinatorics.Chessboard.peaceableQueensNumber_three`,
  `Combinatorics.Chessboard.torusPeaceableQueensNumber_three`,
  `Combinatorics.Chessboard.two_le_torusPeaceableQueensNumber_four`,
  `Combinatorics.Chessboard.two_le_peaceableQueensNumber_four`,
  `Combinatorics.Chessboard.torusPeaceableQueensNumber_three_lt_peaceableQueensNumber_three`,
  `Combinatorics.Chessboard.plaidBattle_six_witness`.
-/

@[expose] public section

namespace Combinatorics.Chessboard

open Hypergraph

/-! ### 1. Grid and Torus Queen Hypergraphs -/

section GridAndTorusHypergraphs

/-- The $i$-th row $\{z \in [n]^2 : z_1 = i\}$ on `squareBoard n`. -/
def boardRowSet (n : ℕ) (i : ℤ) : Set (ℤ × ℤ) :=
  {z ∈ squareBoard n | z.1 = i}

/-- The $j$-th column $\{z \in [n]^2 : z_2 = j\}$ on `squareBoard n`. -/
def boardColSet (n : ℕ) (j : ℤ) : Set (ℤ × ℤ) :=
  {z ∈ squareBoard n | z.2 = j}

/-- The $k$-th grid diagonal $\{z \in [n]^2 : z_1 - z_2 = k\}$ on `squareBoard n`. -/
def boardDiagSet (n : ℕ) (k : ℤ) : Set (ℤ × ℤ) :=
  {z ∈ squareBoard n | z.1 - z.2 = k}

/-- The $k$-th grid skew-diagonal $\{z \in [n]^2 : z_1 + z_2 = k\}$ on `squareBoard n`. -/
def boardSkewDiagSet (n : ℕ) (k : ℤ) : Set (ℤ × ℤ) :=
  {z ∈ squareBoard n | z.1 + z.2 = k}

/-- The $k$-th $\mathbb{Z}_n$-diagonal $\{z \in [n]^2 : z_1 - z_2 \equiv k \pmod n\}$ on
`squareBoard n`. -/
def torusDiagSet (n : ℕ) (k : ℤ) : Set (ℤ × ℤ) :=
  {z ∈ squareBoard n | Int.ModEq n (z.1 - z.2) k}

/-- The $k$-th $\mathbb{Z}_n$-skew-diagonal $\{z \in [n]^2 : z_1 + z_2 \equiv k \pmod n\}$ on
`squareBoard n`. -/
def torusSkewDiagSet (n : ℕ) (k : ℤ) : Set (ℤ × ℤ) :=
  {z ∈ squareBoard n | Int.ModEq n (z.1 + z.2) k}

lemma boardRowSet_def (n : ℕ) (i : ℤ) :
    boardRowSet n i = {z ∈ squareBoard n | z.1 = i} := rfl

lemma boardColSet_def (n : ℕ) (j : ℤ) :
    boardColSet n j = {z ∈ squareBoard n | z.2 = j} := rfl

lemma boardDiagSet_def (n : ℕ) (k : ℤ) :
    boardDiagSet n k = {z ∈ squareBoard n | z.1 - z.2 = k} := rfl

lemma boardSkewDiagSet_def (n : ℕ) (k : ℤ) :
    boardSkewDiagSet n k = {z ∈ squareBoard n | z.1 + z.2 = k} := rfl

lemma torusDiagSet_def (n : ℕ) (k : ℤ) :
    torusDiagSet n k = {z ∈ squareBoard n | Int.ModEq n (z.1 - z.2) k} := rfl

lemma torusSkewDiagSet_def (n : ℕ) (k : ℤ) :
    torusSkewDiagSet n k = {z ∈ squareBoard n | Int.ModEq n (z.1 + z.2) k} := rfl

@[simp, grind =] lemma mem_boardRowSet_iff {n : ℕ} {i : ℤ} {z : ℤ × ℤ} :
    z ∈ boardRowSet n i ↔ 1 ≤ z.1 ∧ z.1 ≤ n ∧ 1 ≤ z.2 ∧ z.2 ≤ n ∧ z.1 = i := by
  simp only [boardRowSet_def, mem_squareBoard_iff, and_assoc]; rfl

@[simp, grind =] lemma mem_boardColSet_iff {n : ℕ} {j : ℤ} {z : ℤ × ℤ} :
    z ∈ boardColSet n j ↔ 1 ≤ z.1 ∧ z.1 ≤ n ∧ 1 ≤ z.2 ∧ z.2 ≤ n ∧ z.2 = j := by
  simp only [boardColSet_def, mem_squareBoard_iff, and_assoc]; rfl

@[simp, grind =] lemma mem_boardDiagSet_iff {n : ℕ} {k : ℤ} {z : ℤ × ℤ} :
    z ∈ boardDiagSet n k ↔ 1 ≤ z.1 ∧ z.1 ≤ n ∧ 1 ≤ z.2 ∧ z.2 ≤ n ∧ z.1 - z.2 = k := by
  simp only [boardDiagSet_def, mem_squareBoard_iff, and_assoc]; rfl

@[simp, grind =] lemma mem_boardSkewDiagSet_iff {n : ℕ} {k : ℤ} {z : ℤ × ℤ} :
    z ∈ boardSkewDiagSet n k ↔ 1 ≤ z.1 ∧ z.1 ≤ n ∧ 1 ≤ z.2 ∧ z.2 ≤ n ∧ z.1 + z.2 = k := by
  simp only [boardSkewDiagSet_def, mem_squareBoard_iff, and_assoc]; rfl

@[simp, grind =] lemma mem_torusDiagSet_iff {n : ℕ} {k : ℤ} {z : ℤ × ℤ} :
    z ∈ torusDiagSet n k ↔
      1 ≤ z.1 ∧ z.1 ≤ n ∧ 1 ≤ z.2 ∧ z.2 ≤ n ∧ Int.ModEq n (z.1 - z.2) k := by
  simp only [torusDiagSet_def, mem_squareBoard_iff, and_assoc]; rfl

@[simp, grind =] lemma mem_torusSkewDiagSet_iff {n : ℕ} {k : ℤ} {z : ℤ × ℤ} :
    z ∈ torusSkewDiagSet n k ↔
      1 ≤ z.1 ∧ z.1 ≤ n ∧ 1 ≤ z.2 ∧ z.2 ≤ n ∧ Int.ModEq n (z.1 + z.2) k := by
  simp only [torusSkewDiagSet_def, mem_squareBoard_iff, and_assoc]; rfl

lemma boardRowSet_subset_squareBoard (n : ℕ) (i : ℤ) : boardRowSet n i ⊆ squareBoard n :=
  fun _ hz ↦ hz.1

lemma boardColSet_subset_squareBoard (n : ℕ) (j : ℤ) : boardColSet n j ⊆ squareBoard n :=
  fun _ hz ↦ hz.1

lemma boardDiagSet_subset_squareBoard (n : ℕ) (k : ℤ) : boardDiagSet n k ⊆ squareBoard n :=
  fun _ hz ↦ hz.1

lemma boardSkewDiagSet_subset_squareBoard (n : ℕ) (k : ℤ) :
    boardSkewDiagSet n k ⊆ squareBoard n := fun _ hz ↦ hz.1

lemma torusDiagSet_subset_squareBoard (n : ℕ) (k : ℤ) : torusDiagSet n k ⊆ squareBoard n :=
  fun _ hz ↦ hz.1

lemma torusSkewDiagSet_subset_squareBoard (n : ℕ) (k : ℤ) :
    torusSkewDiagSet n k ⊆ squareBoard n := fun _ hz ↦ hz.1

/-- Every grid diagonal is contained in the corresponding $\mathbb{Z}_n$-diagonal. -/
theorem boardDiagSet_subset_torusDiagSet (n : ℕ) (k : ℤ) :
    boardDiagSet n k ⊆ torusDiagSet n k :=
  fun _ hz ↦ ⟨hz.1, hz.2 ▸ Int.ModEq.rfl⟩

/-- Every grid skew-diagonal is contained in the corresponding $\mathbb{Z}_n$-skew-diagonal. -/
theorem boardSkewDiagSet_subset_torusSkewDiagSet (n : ℕ) (k : ℤ) :
    boardSkewDiagSet n k ⊆ torusSkewDiagSet n k :=
  fun _ hz ↦ ⟨hz.1, hz.2 ▸ Int.ModEq.rfl⟩

/-- Characterization of `torusDiagSet n k` via equality in `ZMod n`. -/
lemma mem_torusDiagSet_iff_zmod {n : ℕ} {k : ℤ} {z : ℤ × ℤ} :
    z ∈ torusDiagSet n k ↔ z ∈ squareBoard n ∧ (z.1 - z.2 : ZMod n) = (k : ZMod n) := by
  rw [torusDiagSet_def, Set.mem_sep_iff, ← Int.cast_sub, ZMod.intCast_eq_intCast_iff]

/-- Set-level characterization of `torusDiagSet n k` in terms of `ZMod n`. -/
lemma torusDiagSet_eq_zmod (n : ℕ) (k : ℤ) :
    torusDiagSet n k = {z ∈ squareBoard n | (z.1 - z.2 : ZMod n) = (k : ZMod n)} := by
  ext z; exact mem_torusDiagSet_iff_zmod

/-- Characterization of `torusSkewDiagSet n k` via equality in `ZMod n`. -/
lemma mem_torusSkewDiagSet_iff_zmod {n : ℕ} {k : ℤ} {z : ℤ × ℤ} :
    z ∈ torusSkewDiagSet n k ↔ z ∈ squareBoard n ∧ (z.1 + z.2 : ZMod n) = (k : ZMod n) := by
  rw [torusSkewDiagSet_def, Set.mem_sep_iff, ← Int.cast_add, ZMod.intCast_eq_intCast_iff]

/-- Set-level characterization of `torusSkewDiagSet n k` in terms of `ZMod n`. -/
lemma torusSkewDiagSet_eq_zmod (n : ℕ) (k : ℤ) :
    torusSkewDiagSet n k = {z ∈ squareBoard n | (z.1 + z.2 : ZMod n) = (k : ZMod n)} := by
  ext z; exact mem_torusSkewDiagSet_iff_zmod

/-- The $n \times n$ chessboard queen hypergraph on `squareBoard n`, whose hyperedges are the
nonempty rows, columns, diagonals, and skew-diagonals. -/
def gridHypergraph (n : ℕ) : Hypergraph (ℤ × ℤ) where
  vertexSet := squareBoard n
  edgeSet :=
    {e | (∃ i : ℤ, 1 ≤ i ∧ i ≤ n ∧ e = boardRowSet n i) ∨
         (∃ j : ℤ, 1 ≤ j ∧ j ≤ n ∧ e = boardColSet n j) ∨
         (1 ≤ n ∧ ∃ k : ℤ, -(n - 1 : ℤ) ≤ k ∧ k ≤ (n - 1 : ℤ) ∧ e = boardDiagSet n k) ∨
         (1 ≤ n ∧ ∃ k : ℤ, 2 ≤ k ∧ k ≤ 2 * n ∧ e = boardSkewDiagSet n k)}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e (⟨i, _, _, rfl⟩ | ⟨j, _, _, rfl⟩ | ⟨_, k, _, _, rfl⟩ | ⟨_, k, _, _, rfl⟩)
    exacts [boardRowSet_subset_squareBoard n i, boardColSet_subset_squareBoard n j,
      boardDiagSet_subset_squareBoard n k, boardSkewDiagSet_subset_squareBoard n k]

@[simp] theorem gridHypergraph_vertexSet (n : ℕ) :
    V(gridHypergraph n) = squareBoard n := rfl

theorem gridHypergraph_edgeSet (n : ℕ) :
    E(gridHypergraph n) =
      {e | (∃ i : ℤ, 1 ≤ i ∧ i ≤ n ∧ e = boardRowSet n i) ∨
           (∃ j : ℤ, 1 ≤ j ∧ j ≤ n ∧ e = boardColSet n j) ∨
           (1 ≤ n ∧ ∃ k : ℤ, -(n - 1 : ℤ) ≤ k ∧ k ≤ (n - 1 : ℤ) ∧ e = boardDiagSet n k) ∨
           (1 ≤ n ∧ ∃ k : ℤ, 2 ≤ k ∧ k ≤ 2 * n ∧ e = boardSkewDiagSet n k)} := rfl

@[simp, grind =] theorem mem_gridHypergraph_edgeSet {n : ℕ} {e : Set (ℤ × ℤ)} :
    e ∈ E(gridHypergraph n) ↔
      (∃ i : ℤ, 1 ≤ i ∧ i ≤ n ∧ e = boardRowSet n i) ∨
      (∃ j : ℤ, 1 ≤ j ∧ j ≤ n ∧ e = boardColSet n j) ∨
      (1 ≤ n ∧ ∃ k : ℤ, -(n - 1 : ℤ) ≤ k ∧ k ≤ (n - 1 : ℤ) ∧ e = boardDiagSet n k) ∨
      (1 ≤ n ∧ ∃ k : ℤ, 2 ≤ k ∧ k ≤ 2 * n ∧ e = boardSkewDiagSet n k) := Iff.rfl

private lemma nonempty_boardDiagSet_iff {n : ℕ} {k : ℤ} :
    (boardDiagSet n k).Nonempty ↔ 1 ≤ n ∧ -(n - 1 : ℤ) ≤ k ∧ k ≤ (n - 1 : ℤ) := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨hn, hk1, hk2⟩ ↦ ?_⟩
  · rw [mem_boardDiagSet_iff] at hz; exact ⟨by omega, by omega, by omega⟩
  · by_cases hk : 0 ≤ k
    · exact ⟨(1 + k, 1), by rw [mem_boardDiagSet_iff]; omega⟩
    · exact ⟨(1, 1 - k), by rw [mem_boardDiagSet_iff]; omega⟩

private lemma nonempty_boardSkewDiagSet_iff {n : ℕ} {k : ℤ} :
    (boardSkewDiagSet n k).Nonempty ↔ 1 ≤ n ∧ 2 ≤ k ∧ k ≤ 2 * n := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨hn, hk1, hk2⟩ ↦ ?_⟩
  · rw [mem_boardSkewDiagSet_iff] at hz; exact ⟨by omega, by omega, by omega⟩
  · by_cases hk : k ≤ n + 1
    · exact ⟨(k - 1, 1), by rw [mem_boardSkewDiagSet_iff]; omega⟩
    · exact ⟨(n, k - n), by rw [mem_boardSkewDiagSet_iff]; omega⟩

/-- A subset $e \subseteq \mathbb{Z} \times \mathbb{Z}$ is a hyperedge of `gridHypergraph n` if and
only if $e$ is nonempty and equals a row, column, diagonal, or skew-diagonal on
`squareBoard n`. -/
theorem mem_gridHypergraph_edgeSet_iff_nonempty {n : ℕ} {e : Set (ℤ × ℤ)} :
    e ∈ E(gridHypergraph n) ↔
      e.Nonempty ∧
        ((∃ i : ℤ, e = boardRowSet n i) ∨
         (∃ j : ℤ, e = boardColSet n j) ∨
         (∃ k : ℤ, e = boardDiagSet n k) ∨
         (∃ k : ℤ, e = boardSkewDiagSet n k)) := by
  rw [mem_gridHypergraph_edgeSet]
  constructor
  · rintro (⟨i, hi1, hin, rfl⟩ | ⟨j, hj1, hjn, rfl⟩ | ⟨hn, k, hk1, hk2, rfl⟩ |
      ⟨hn, k, hk1, hk2, rfl⟩)
    · exact ⟨⟨(i, 1), by rw [mem_boardRowSet_iff]; omega⟩, Or.inl ⟨i, rfl⟩⟩
    · exact ⟨⟨(1, j), by rw [mem_boardColSet_iff]; omega⟩, Or.inr (Or.inl ⟨j, rfl⟩)⟩
    · exact ⟨nonempty_boardDiagSet_iff.mpr ⟨hn, hk1, hk2⟩, Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))⟩
    · exact ⟨nonempty_boardSkewDiagSet_iff.mpr ⟨hn, hk1, hk2⟩,
        Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))⟩
  · rintro ⟨hne, ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩⟩
    · obtain ⟨z, hz⟩ := hne; rw [mem_boardRowSet_iff] at hz
      exact Or.inl ⟨i, by omega, by omega, rfl⟩
    · obtain ⟨z, hz⟩ := hne; rw [mem_boardColSet_iff] at hz
      exact Or.inr (Or.inl ⟨j, by omega, by omega, rfl⟩)
    · obtain ⟨hn, hk1, hk2⟩ := nonempty_boardDiagSet_iff.mp hne
      exact Or.inr (Or.inr (Or.inl ⟨hn, k, hk1, hk2, rfl⟩))
    · obtain ⟨hn, hk1, hk2⟩ := nonempty_boardSkewDiagSet_iff.mp hne
      exact Or.inr (Or.inr (Or.inr ⟨hn, k, hk1, hk2, rfl⟩))

/-- Every hyperedge of `gridHypergraph n` is nonempty. -/
theorem hasNonemptyEdges_gridHypergraph (n : ℕ) : (gridHypergraph n).HasNonemptyEdges :=
  fun _ he ↦ (mem_gridHypergraph_edgeSet_iff_nonempty.mp he).1

/-- The $n \times n$ toroidal queen hypergraph on `squareBoard n`, whose hyperedges are the
rows, columns, $\mathbb{Z}_n$-diagonals, and $\mathbb{Z}_n$-skew-diagonals. -/
def torusHypergraph (n : ℕ) : Hypergraph (ℤ × ℤ) where
  vertexSet := squareBoard n
  edgeSet :=
    {e | (∃ i : ℤ, 1 ≤ i ∧ i ≤ n ∧ e = boardRowSet n i) ∨
         (∃ j : ℤ, 1 ≤ j ∧ j ≤ n ∧ e = boardColSet n j) ∨
         (∃ k : ℤ, e = torusDiagSet n k) ∨
         (∃ k : ℤ, e = torusSkewDiagSet n k)}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e (⟨i, _, _, rfl⟩ | ⟨j, _, _, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [boardRowSet_subset_squareBoard n i, boardColSet_subset_squareBoard n j,
      torusDiagSet_subset_squareBoard n k, torusSkewDiagSet_subset_squareBoard n k]

@[simp] theorem torusHypergraph_vertexSet (n : ℕ) :
    V(torusHypergraph n) = squareBoard n := rfl

theorem torusHypergraph_edgeSet (n : ℕ) :
    E(torusHypergraph n) =
      {e | (∃ i : ℤ, 1 ≤ i ∧ i ≤ n ∧ e = boardRowSet n i) ∨
           (∃ j : ℤ, 1 ≤ j ∧ j ≤ n ∧ e = boardColSet n j) ∨
           (∃ k : ℤ, e = torusDiagSet n k) ∨
           (∃ k : ℤ, e = torusSkewDiagSet n k)} := rfl

@[simp, grind =] theorem mem_torusHypergraph_edgeSet {n : ℕ} {e : Set (ℤ × ℤ)} :
    e ∈ E(torusHypergraph n) ↔
      (∃ i : ℤ, 1 ≤ i ∧ i ≤ n ∧ e = boardRowSet n i) ∨
      (∃ j : ℤ, 1 ≤ j ∧ j ≤ n ∧ e = boardColSet n j) ∨
      (∃ k : ℤ, e = torusDiagSet n k) ∨
      (∃ k : ℤ, e = torusSkewDiagSet n k) := Iff.rfl

/-- For every $n \ge 1$, every hyperedge of `torusHypergraph n` is nonempty. -/
theorem hasNonemptyEdges_torusHypergraph {n : ℕ} (hn : 1 ≤ n) :
    (torusHypergraph n).HasNonemptyEdges := by
  have hnZ : (0 : ℤ) < n := by omega
  rintro e (⟨i, hi1, hin, rfl⟩ | ⟨j, hj1, hjn, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
  · exact ⟨(i, 1), by rw [mem_boardRowSet_iff]; omega⟩
  · exact ⟨(1, j), by rw [mem_boardColSet_iff]; omega⟩
  · refine ⟨(k % (n : ℤ) + 1, 1), ?_⟩
    rw [mem_torusDiagSet_iff]
    refine ⟨by have := Int.emod_nonneg k hnZ.ne'; omega,
      by have := Int.emod_lt_of_pos k hnZ; omega, le_rfl, by omega, ?_⟩
    simpa [add_sub_cancel_right] using Int.mod_modEq k n
  · refine ⟨((k - 2) % (n : ℤ) + 1, 1), ?_⟩
    rw [mem_torusSkewDiagSet_iff]
    refine ⟨by have := Int.emod_nonneg (k - 2) hnZ.ne'; omega,
      by have := Int.emod_lt_of_pos (k - 2) hnZ; omega, le_rfl, by omega, ?_⟩
    have hmod : Int.ModEq n ((k - 2) % (n : ℤ)) (k - 2) := Int.mod_modEq (k - 2) n
    simpa [add_assoc] using hmod.add_right 2

/-- `torusHypergraph n` has nonempty hyperedges if and only if $1 \le n$. -/
theorem hasNonemptyEdges_torusHypergraph_iff {n : ℕ} :
    (torusHypergraph n).HasNonemptyEdges ↔ 1 ≤ n := by
  refine ⟨fun h ↦ ?_, hasNonemptyEdges_torusHypergraph⟩
  by_contra hn
  have h0 : n = 0 := by omega
  subst h0
  have hemp : (∅ : Set (ℤ × ℤ)) ∈ E(torusHypergraph 0) :=
    Or.inr (Or.inr (Or.inl ⟨0, by
      ext z
      simp only [mem_torusDiagSet_iff, Set.mem_empty_iff_false, false_iff]
      omega⟩))
  exact (h ∅ hemp).ne_empty rfl

/-- Every hyperedge of `gridHypergraph n` is contained in a hyperedge of `torusHypergraph n`. -/
theorem exists_torus_edge_superset_of_grid_edge {n : ℕ} {e : Set (ℤ × ℤ)}
    (he : e ∈ E(gridHypergraph n)) : ∃ f ∈ E(torusHypergraph n), e ⊆ f := by
  rcases mem_gridHypergraph_edgeSet.mp he with
    ⟨i, hi1, hin, rfl⟩ | ⟨j, hj1, hjn, rfl⟩ | ⟨_, k, _, _, rfl⟩ | ⟨_, k, _, _, rfl⟩
  · exact ⟨boardRowSet n i, Or.inl ⟨i, hi1, hin, rfl⟩, Set.Subset.rfl⟩
  · exact ⟨boardColSet n j, Or.inr (Or.inl ⟨j, hj1, hjn, rfl⟩), Set.Subset.rfl⟩
  · exact ⟨torusDiagSet n k, Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)),
      boardDiagSet_subset_torusDiagSet n k⟩
  · exact ⟨torusSkewDiagSet n k, Or.inr (Or.inr (Or.inr ⟨k, rfl⟩)),
      boardSkewDiagSet_subset_torusSkewDiagSet n k⟩

end GridAndTorusHypergraphs

/-! ### 2. Peaceful Battles and Peaceable Numbers -/

section PeacefulBattles

variable {V : Type*}

/-- A *peaceful battle* $(B, W)$ on a hypergraph $H$ consists of two disjoint vertex subsets
$B, W \subseteq V(H)$ such that no hyperedge $e \in E(H)$ meets both $B$ and $W$. -/
def IsPeacefulBattle (H : Hypergraph V) (B W : Set V) : Prop :=
  B ⊆ V(H) ∧ W ⊆ V(H) ∧ Disjoint B W ∧ ∀ e ∈ E(H), Disjoint e B ∨ Disjoint e W

/-- Definitional unfolding of `Combinatorics.Chessboard.IsPeacefulBattle`. -/
lemma isPeacefulBattle_def (H : Hypergraph V) (B W : Set V) :
    IsPeacefulBattle H B W ↔
      B ⊆ V(H) ∧ W ⊆ V(H) ∧ Disjoint B W ∧ ∀ e ∈ E(H), Disjoint e B ∨ Disjoint e W := Iff.rfl

/-- A hypergraph $H$ is *$m$-peaceable* if it admits a peaceful battle $(B, W)$ where $B$ and $W$
are finite sets of cardinality $m$. -/
def IsPeaceable (H : Hypergraph V) (m : ℕ) : Prop :=
  ∃ B W : Set V, IsPeacefulBattle H B W ∧ B.Finite ∧ W.Finite ∧ B.ncard = m ∧ W.ncard = m

/-- Definitional unfolding of `Combinatorics.Chessboard.IsPeaceable`. -/
lemma isPeaceable_def (H : Hypergraph V) (m : ℕ) :
    IsPeaceable H m ↔
      ∃ B W : Set V, IsPeacefulBattle H B W ∧ B.Finite ∧ W.Finite ∧ B.ncard = m ∧ W.ncard = m :=
  Iff.rfl

/-- The *peaceable number* of a hypergraph $H$: the supremum of all $m \in \mathbb{N}$ for which
$H$ is $m$-peaceable. -/
noncomputable def peaceableNumber (H : Hypergraph V) : ℕ :=
  sSup {m : ℕ | IsPeaceable H m}

/-- Definitional unfolding of `Combinatorics.Chessboard.peaceableNumber`. -/
lemma peaceableNumber_def (H : Hypergraph V) :
    peaceableNumber H = sSup {m : ℕ | IsPeaceable H m} := rfl

/-- The classical *peaceable queens number* $a(n)$ of the $n \times n$ chessboard. -/
noncomputable def peaceableQueensNumber (n : ℕ) : ℕ :=
  peaceableNumber (gridHypergraph n)

/-- Definitional unfolding of `Combinatorics.Chessboard.peaceableQueensNumber`. -/
lemma peaceableQueensNumber_def (n : ℕ) :
    peaceableQueensNumber n = peaceableNumber (gridHypergraph n) := rfl

/-- The *toroidal peaceable queens number* $t(n)$ of the $n \times n$ flat torus $\mathbb{T}_n$. -/
noncomputable def torusPeaceableQueensNumber (n : ℕ) : ℕ :=
  peaceableNumber (torusHypergraph n)

/-- Definitional unfolding of `Combinatorics.Chessboard.torusPeaceableQueensNumber`. -/
lemma torusPeaceableQueensNumber_def (n : ℕ) :
    torusPeaceableQueensNumber n = peaceableNumber (torusHypergraph n) := rfl

/-- The empty pair $(\varnothing, \varnothing)$ is a peaceful battle on any hypergraph $H$. -/
@[simp] theorem isPeacefulBattle_empty (H : Hypergraph V) : IsPeacefulBattle H ∅ ∅ :=
  ⟨Set.empty_subset _, Set.empty_subset _, Set.empty_disjoint _,
    fun _ _ ↦ Or.inl (Set.disjoint_empty _)⟩

/-- A pair $(B, W)$ is a peaceful battle on `⊥` if and only if $B = \varnothing$ and
$W = \varnothing$. -/
@[simp] theorem isPeacefulBattle_bot {B W : Set V} :
    IsPeacefulBattle (⊥ : Hypergraph V) B W ↔ B = ∅ ∧ W = ∅ := by
  rw [isPeacefulBattle_def, Hypergraph.bot_vertexSet, Hypergraph.bot_edgeSet]
  simp only [Set.subset_empty_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨fun ⟨hB, hW, _⟩ ↦ ⟨hB, hW⟩,
    fun ⟨hB, hW⟩ ↦ ⟨hB, hW, hB ▸ Set.empty_disjoint _⟩⟩

/-- Every hypergraph $H$ is $0$-peaceable. -/
@[simp] theorem isPeaceable_zero (H : Hypergraph V) : IsPeaceable H 0 :=
  ⟨∅, ∅, isPeacefulBattle_empty H, Set.finite_empty, Set.finite_empty,
    Set.ncard_empty _, Set.ncard_empty _⟩

/-- The empty hypergraph `⊥` is $m$-peaceable if and only if $m = 0$. -/
@[simp] theorem isPeaceable_bot {m : ℕ} : IsPeaceable (⊥ : Hypergraph V) m ↔ m = 0 := by
  refine ⟨?_, fun hm ↦ hm ▸ isPeaceable_zero ⊥⟩
  rintro ⟨B, W, hBW, _, _, hBc, _⟩
  obtain ⟨rfl, _⟩ := isPeacefulBattle_bot.mp hBW
  simpa using hBc.symm

/-- The peaceable number of the empty hypergraph `⊥` is $0$. -/
@[simp] theorem peaceableNumber_bot : peaceableNumber (⊥ : Hypergraph V) = 0 := by
  simp [peaceableNumber_def]

/-- Symmetry of peaceful battles: if $(B, W)$ is a peaceful battle on $H$, then so is
$(W, B)$. -/
theorem IsPeacefulBattle.symm {H : Hypergraph V} {B W : Set V} (h : IsPeacefulBattle H B W) :
    IsPeacefulBattle H W B :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun e he ↦ (h.2.2.2 e he).symm⟩

/-- Commutativity of `Combinatorics.Chessboard.IsPeacefulBattle`. -/
theorem isPeacefulBattle_comm (H : Hypergraph V) (B W : Set V) :
    IsPeacefulBattle H B W ↔ IsPeacefulBattle H W B :=
  ⟨IsPeacefulBattle.symm, IsPeacefulBattle.symm⟩

/-- Shrinking the second army preserves `Combinatorics.Chessboard.IsPeacefulBattle`. -/
theorem IsPeacefulBattle.mono_right {H : Hypergraph V} {B W W' : Set V}
    (h : IsPeacefulBattle H B W) (hW : W' ⊆ W) : IsPeacefulBattle H B W' :=
  ⟨h.1, hW.trans h.2.1, h.2.2.1.mono_right hW,
    fun e he ↦ (h.2.2.2 e he).imp_right fun hd ↦ hd.mono_right hW⟩

/-- Shrinking the first army preserves `Combinatorics.Chessboard.IsPeacefulBattle`. -/
theorem IsPeacefulBattle.mono_left {H : Hypergraph V} {B B' W : Set V}
    (h : IsPeacefulBattle H B W) (hB : B' ⊆ B) : IsPeacefulBattle H B' W :=
  (h.symm.mono_right hB).symm

/-- Shrinking both armies preserves `Combinatorics.Chessboard.IsPeacefulBattle`. -/
theorem IsPeacefulBattle.mono {H : Hypergraph V} {B B' W W' : Set V}
    (h : IsPeacefulBattle H B W) (hB : B' ⊆ B) (hW : W' ⊆ W) : IsPeacefulBattle H B' W' :=
  (h.mono_left hB).mono_right hW

/-- Transferring a peaceful battle from a hypergraph $H_2$ to a hypergraph $H_1$ with
$V(H_2) \subseteq V(H_1)$ whose hyperedges are each contained in a hyperedge of $H_2$. -/
theorem IsPeacefulBattle.of_forall_exists_superset (H₁ H₂ : Hypergraph V)
    (hV : V(H₂) ⊆ V(H₁)) (hE : ∀ e ∈ E(H₁), ∃ f ∈ E(H₂), e ⊆ f)
    {B W : Set V} (h : IsPeacefulBattle H₂ B W) : IsPeacefulBattle H₁ B W := by
  refine ⟨Set.Subset.trans h.1 hV, Set.Subset.trans h.2.1 hV, h.2.2.1, fun e he ↦ ?_⟩
  obtain ⟨f, hf, hef⟩ := hE e he
  exact (h.2.2.2 f hf).imp (fun hd ↦ hd.mono_left hef) (fun hd ↦ hd.mono_left hef)

private lemma exists_subset_finite_ncard_eq {S : Set V} (hS : S.Finite) {m : ℕ}
    (hm : m ≤ S.ncard) : ∃ S' ⊆ S, S'.Finite ∧ S'.ncard = m := by
  rw [Set.ncard_eq_toFinset_card S hS] at hm
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hm
  refine ⟨(T : Set V), ?_, T.finite_toSet, ?_⟩
  · intro x hx
    exact (hS.mem_toFinset).mp (hTS (Finset.mem_coe.mp hx))
  · rw [Set.ncard_coe_finset, hTcard]

/-- Downward closure of peaceability: if $H$ is $k$-peaceable and $m \le k$, then $H$ is
$m$-peaceable. -/
theorem IsPeaceable.of_le {H : Hypergraph V} {m k : ℕ} (hk : IsPeaceable H k) (hm : m ≤ k) :
    IsPeaceable H m := by
  obtain ⟨B, W, hBW, hBf, hWf, hBc, hWc⟩ := hk
  obtain ⟨B', hBB', hB'f, hB'c⟩ := exists_subset_finite_ncard_eq hBf (hm.trans_eq hBc.symm)
  obtain ⟨W', hWW', hW'f, hW'c⟩ := exists_subset_finite_ncard_eq hWf (hm.trans_eq hWc.symm)
  exact ⟨B', W', hBW.mono hBB' hWW', hB'f, hW'f, hB'c, hW'c⟩

/-- Any peaceful battle $(B, W)$ with finite armies witnesses peaceability of size
$\min(|B|, |W|)$. -/
theorem isPeaceable_min_ncard_of_isPeacefulBattle {H : Hypergraph V} {B W : Set V}
    (hBW : IsPeacefulBattle H B W) (hB : B.Finite) (hW : W.Finite) :
    IsPeaceable H (min B.ncard W.ncard) := by
  obtain ⟨B', hBB', hB'f, hB'c⟩ := exists_subset_finite_ncard_eq hB (min_le_left _ _)
  obtain ⟨W', hWW', hW'f, hW'c⟩ := exists_subset_finite_ncard_eq hW (min_le_right _ _)
  exact ⟨B', W', hBW.mono hBB' hWW', hB'f, hW'f, hB'c, hW'c⟩

/-- On a hypergraph with finite vertex set, any peaceful battle $(B, W)$ witnesses peaceability of
size $\min(|B|, |W|)$. -/
theorem isPeaceable_min_ncard_of_finite (H : Hypergraph V) (hV : V(H).Finite)
    {B W : Set V} (hBW : IsPeacefulBattle H B W) :
    IsPeaceable H (min B.ncard W.ncard) :=
  isPeaceable_min_ncard_of_isPeacefulBattle hBW (hV.subset hBW.1) (hV.subset hBW.2.1)

/-- In a hypergraph with finite vertex set, every $m$-peaceable battle satisfies $2m \le |V(H)|$.
-/
theorem two_mul_le_order_of_isPeaceable (H : Hypergraph V) (hV : V(H).Finite) {m : ℕ}
    (hm : IsPeaceable H m) : 2 * m ≤ H.order := by
  obtain ⟨B, W, hBW, hBf, hWf, hBc, hWc⟩ := hm
  have hunion : (B ∪ W).ncard ≤ V(H).ncard :=
    Set.ncard_le_ncard (Set.union_subset hBW.1 hBW.2.1) hV
  rw [Set.ncard_union_eq hBW.2.2.1 hBf hWf, hBc, hWc] at hunion
  change 2 * m ≤ V(H).ncard
  omega

/-- When $V(H)$ is finite, the set of peaceable sizes $\{m \in \mathbb{N} : \mathrm{IsPeaceable}(H,
m)\}$ is bounded above. -/
theorem bddAbove_isPeaceable (H : Hypergraph V) (hV : V(H).Finite) :
    BddAbove {m : ℕ | IsPeaceable H m} :=
  ⟨H.order, fun _ hm ↦ by have := two_mul_le_order_of_isPeaceable H hV hm; omega⟩

/-- Every $m$-peaceable size on a finite-vertex hypergraph is bounded above by `peaceableNumber H`.
-/
theorem le_peaceableNumber_of_isPeaceable (H : Hypergraph V) (hV : V(H).Finite) {m : ℕ}
    (hm : IsPeaceable H m) : m ≤ peaceableNumber H :=
  le_csSup (bddAbove_isPeaceable H hV) hm

/-- Any peaceful battle $(B, W)$ on a finite-vertex hypergraph satisfies
$\min(|B|, |W|) \le \mathrm{peaceableNumber}(H)$. -/
theorem le_peaceableNumber_of_isPeacefulBattle (H : Hypergraph V) (hV : V(H).Finite)
    {B W : Set V} (hBW : IsPeacefulBattle H B W) :
    min B.ncard W.ncard ≤ peaceableNumber H :=
  le_peaceableNumber_of_isPeaceable H hV (isPeaceable_min_ncard_of_finite H hV hBW)

/-- Attainment of `peaceableNumber H`: every hypergraph with finite vertex set admits a peaceful
battle $(B, W)$ with $|B| = |W| = \mathrm{peaceableNumber}(H)$. -/
theorem exists_isPeacefulBattle_peaceableNumber (H : Hypergraph V) (hV : V(H).Finite) :
    ∃ B W : Set V, IsPeacefulBattle H B W ∧ B.Finite ∧ W.Finite ∧
      B.ncard = peaceableNumber H ∧ W.ncard = peaceableNumber H :=
  Nat.sSup_mem ⟨0, isPeaceable_zero H⟩ (bddAbove_isPeaceable H hV)

/-- A finite-vertex hypergraph is peaceable of size `peaceableNumber H`. -/
theorem isPeaceable_peaceableNumber (H : Hypergraph V) (hV : V(H).Finite) :
    IsPeaceable H (peaceableNumber H) :=
  exists_isPeacefulBattle_peaceableNumber H hV

/-- Upper bound criterion for `peaceableNumber H`: if every balanced finite peaceful battle on $H$
has size at most $k$, then $\mathrm{peaceableNumber}(H) \le k$. -/
theorem peaceableNumber_le_of_forall (H : Hypergraph V) {k : ℕ}
    (h : ∀ B W : Set V, IsPeacefulBattle H B W → B.Finite → W.Finite →
      B.ncard = W.ncard → B.ncard ≤ k) :
    peaceableNumber H ≤ k :=
  csSup_le ⟨0, isPeaceable_zero H⟩ fun _ ⟨B, W, hBW, hB, hW, hBc, hWc⟩ ↦
    hBc ▸ h B W hBW hB hW (hBc.trans hWc.symm)

/-- Upper bound criterion via $\min(|B|, |W|)$: if every finite peaceful battle $(B, W)$ on $H$
satisfies $\min(|B|, |W|) \le k$, then $\mathrm{peaceableNumber}(H) \le k$. -/
theorem peaceableNumber_le_of_forall_min (H : Hypergraph V) {k : ℕ}
    (h : ∀ B W : Set V, IsPeacefulBattle H B W → B.Finite → W.Finite →
      min B.ncard W.ncard ≤ k) :
    peaceableNumber H ≤ k :=
  peaceableNumber_le_of_forall H fun B W hBW hB hW heq ↦ by
    have hle := h B W hBW hB hW
    rw [← heq, min_self] at hle
    exact hle

end PeacefulBattles

section GridAndTorusComparison

/-- Bridge equivalence connecting peaceful battles on `gridHypergraph n` with `queenAdj` on
`squareBoard n`. -/
theorem isPeacefulBattle_gridHypergraph_iff_queenGraph {n : ℕ} {B W : Set (ℤ × ℤ)} :
    IsPeacefulBattle (gridHypergraph n) B W ↔
      B ⊆ squareBoard n ∧ W ⊆ squareBoard n ∧ Disjoint B W ∧
        ∀ b ∈ B, ∀ w ∈ W, ¬ queenAdj b w := by
  rw [isPeacefulBattle_def, gridHypergraph_vertexSet]
  refine and_congr_right fun hB ↦ and_congr_right fun hW ↦ and_congr_right fun hdisj ↦ ?_
  constructor
  · intro h b hbB w hwW hadj
    have hbS := mem_squareBoard_iff.mp (hB hbB)
    have hwS := mem_squareBoard_iff.mp (hW hwW)
    rcases queenAdj_iff_sub_or_add.mp hadj with ⟨_, hline⟩
    rcases hline with hr | hc | hd | hs
    · rcases h (boardRowSet n b.1) (mem_gridHypergraph_edgeSet.mpr
        (Or.inl ⟨b.1, hbS.1, hbS.2.1, rfl⟩)) with hdis | hdis
      · exact Set.disjoint_left.mp hdis ⟨hB hbB, rfl⟩ hbB
      · exact Set.disjoint_left.mp hdis ⟨hW hwW, hr.symm⟩ hwW
    · rcases h (boardColSet n b.2) (mem_gridHypergraph_edgeSet.mpr
        (Or.inr (Or.inl ⟨b.2, hbS.2.2.1, hbS.2.2.2, rfl⟩))) with hdis | hdis
      · exact Set.disjoint_left.mp hdis ⟨hB hbB, rfl⟩ hbB
      · exact Set.disjoint_left.mp hdis ⟨hW hwW, hc.symm⟩ hwW
    · rcases h (boardDiagSet n (b.1 - b.2)) (mem_gridHypergraph_edgeSet.mpr
        (Or.inr (Or.inr (Or.inl ⟨by omega, b.1 - b.2, by omega, by omega, rfl⟩)))) with hdis | hdis
      · exact Set.disjoint_left.mp hdis ⟨hB hbB, rfl⟩ hbB
      · exact Set.disjoint_left.mp hdis ⟨hW hwW, hd.symm⟩ hwW
    · rcases h (boardSkewDiagSet n (b.1 + b.2)) (mem_gridHypergraph_edgeSet.mpr
        (Or.inr (Or.inr (Or.inr ⟨by omega, b.1 + b.2, by omega, by omega, rfl⟩)))) with hdis | hdis
      · exact Set.disjoint_left.mp hdis ⟨hB hbB, rfl⟩ hbB
      · exact Set.disjoint_left.mp hdis ⟨hW hwW, hs.symm⟩ hwW
  · intro h e he
    by_contra hnot
    rw [not_or, Set.not_disjoint_iff, Set.not_disjoint_iff] at hnot
    obtain ⟨⟨b, hbe, hbB⟩, ⟨w, hwe, hwW⟩⟩ := hnot
    have hne : b ≠ w := fun heq ↦ Set.disjoint_left.mp hdisj hbB (heq ▸ hwW)
    refine h b hbB w hwW ((queenAdj_iff_sub_or_add).mpr ⟨hne, ?_⟩)
    rcases mem_gridHypergraph_edgeSet_iff_nonempty.mp he with
      ⟨_, ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩⟩
    · rw [mem_boardRowSet_iff] at hbe hwe; exact Or.inl (hbe.2.2.2.2.trans hwe.2.2.2.2.symm)
    · rw [mem_boardColSet_iff] at hbe hwe
      exact Or.inr (Or.inl (hbe.2.2.2.2.trans hwe.2.2.2.2.symm))
    · rw [mem_boardDiagSet_iff] at hbe hwe
      exact Or.inr (Or.inr (Or.inl (hbe.2.2.2.2.trans hwe.2.2.2.2.symm)))
    · rw [mem_boardSkewDiagSet_iff] at hbe hwe
      exact Or.inr (Or.inr (Or.inr (hbe.2.2.2.2.trans hwe.2.2.2.2.symm)))

/-- Subtype `queenGraph (squareBoard n)` characterization of peaceful battles on
`gridHypergraph n`. -/
theorem isPeacefulBattle_gridHypergraph_iff_queenGraph_adj {n : ℕ}
    {B W : Set (squareBoard n)} :
    IsPeacefulBattle (gridHypergraph n) (Subtype.val '' B) (Subtype.val '' W) ↔
      Disjoint B W ∧ ∀ b ∈ B, ∀ w ∈ W, ¬ (queenGraph (squareBoard n)).Adj b w := by
  rw [isPeacefulBattle_gridHypergraph_iff_queenGraph]
  simp only [Subtype.coe_image_subset, true_and,
    Set.disjoint_image_iff Subtype.coe_injective, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, queenGraph_adj]

/-- Any peaceful battle on `torusHypergraph n` is also a peaceful battle on `gridHypergraph n`. -/
theorem isPeacefulBattle_gridHypergraph_of_torusHypergraph {n : ℕ} {B W : Set (ℤ × ℤ)}
    (h : IsPeacefulBattle (torusHypergraph n) B W) :
    IsPeacefulBattle (gridHypergraph n) B W :=
  IsPeacefulBattle.of_forall_exists_superset (gridHypergraph n) (torusHypergraph n) Set.Subset.rfl
    (fun _ he ↦ exists_torus_edge_superset_of_grid_edge he) h

/-- The toroidal peaceable queens number is bounded above by the classical peaceable queens number:
$t(n) \le a(n)$ for all $n \in \mathbb{N}$. -/
theorem torusPeaceableQueensNumber_le_peaceableQueensNumber (n : ℕ) :
    torusPeaceableQueensNumber n ≤ peaceableQueensNumber n := by
  obtain ⟨B, W, hBW, _, _, hBc, hWc⟩ :=
    exists_isPeacefulBattle_peaceableNumber (torusHypergraph n) (finite_squareBoard n)
  have hgrid := isPeacefulBattle_gridHypergraph_of_torusHypergraph hBW
  have hle := le_peaceableNumber_of_isPeacefulBattle (gridHypergraph n) (finite_squareBoard n) hgrid
  rw [hBc, hWc, min_self] at hle
  exact hle

private lemma squareBoard_mono {m n : ℕ} (hmn : m ≤ n) : squareBoard m ⊆ squareBoard n := by
  intro z hz
  rw [mem_squareBoard_iff] at hz ⊢
  omega

private lemma disjoint_of_line_mono {m : ℕ} {B W : Set (ℤ × ℤ)} (L_m L_n : Set (ℤ × ℤ))
    (hB : B ⊆ squareBoard m) (hW : W ⊆ squareBoard m)
    (hsub : ∀ z ∈ squareBoard m, z ∈ L_n → z ∈ L_m)
    (hmem : L_m.Nonempty → Disjoint L_m B ∨ Disjoint L_m W) :
    Disjoint L_n B ∨ Disjoint L_n W := by
  by_cases hne : L_m.Nonempty
  · exact (hmem hne).imp
      (fun hd ↦ Set.disjoint_left.mpr fun z hzn hzB ↦
        Set.disjoint_left.mp hd (hsub z (hB hzB) hzn) hzB)
      (fun hd ↦ Set.disjoint_left.mpr fun z hzn hzW ↦
        Set.disjoint_left.mp hd (hsub z (hW hzW) hzn) hzW)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact Or.inl (Set.disjoint_left.mpr fun z hzn hzB ↦ by
      have hzm : z ∈ L_m := hsub z (hB hzB) hzn
      rw [hne] at hzm; exact hzm)

/-- Monotonicity of the classical peaceable queens number: $m \le n \implies a(m) \le a(n)$. -/
theorem peaceableQueensNumber_mono : Monotone peaceableQueensNumber := by
  intro m n hmn
  obtain ⟨B, W, hBW, _, _, hBc, hWc⟩ :=
    exists_isPeacefulBattle_peaceableNumber (gridHypergraph m) (finite_squareBoard m)
  have hsub := squareBoard_mono hmn
  have hBWn : IsPeacefulBattle (gridHypergraph n) B W := by
    refine ⟨hBW.1.trans hsub, hBW.2.1.trans hsub, hBW.2.2.1, fun e he ↦ ?_⟩
    rcases mem_gridHypergraph_edgeSet_iff_nonempty.mp he with
      ⟨_, ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩⟩
    · exact disjoint_of_line_mono (boardRowSet m i) (boardRowSet n i) hBW.1 hBW.2.1
        (fun z hzm hzn ↦ ⟨hzm, (mem_boardRowSet_iff.mp hzn).2.2.2.2⟩)
        fun hne ↦ hBW.2.2.2 _ (mem_gridHypergraph_edgeSet_iff_nonempty.mpr ⟨hne, Or.inl ⟨i, rfl⟩⟩)
    · exact disjoint_of_line_mono (boardColSet m j) (boardColSet n j) hBW.1 hBW.2.1
        (fun z hzm hzn ↦ ⟨hzm, (mem_boardColSet_iff.mp hzn).2.2.2.2⟩)
        fun hne ↦ hBW.2.2.2 _
          (mem_gridHypergraph_edgeSet_iff_nonempty.mpr ⟨hne, Or.inr (Or.inl ⟨j, rfl⟩)⟩)
    · exact disjoint_of_line_mono (boardDiagSet m k) (boardDiagSet n k) hBW.1 hBW.2.1
        (fun z hzm hzn ↦ ⟨hzm, (mem_boardDiagSet_iff.mp hzn).2.2.2.2⟩)
        fun hne ↦ hBW.2.2.2 _
          (mem_gridHypergraph_edgeSet_iff_nonempty.mpr ⟨hne, Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))⟩)
    · exact disjoint_of_line_mono (boardSkewDiagSet m k) (boardSkewDiagSet n k) hBW.1 hBW.2.1
        (fun z hzm hzn ↦ ⟨hzm, (mem_boardSkewDiagSet_iff.mp hzn).2.2.2.2⟩)
        fun hne ↦ hBW.2.2.2 _
          (mem_gridHypergraph_edgeSet_iff_nonempty.mpr
            ⟨hne, Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))⟩)
  have hle := le_peaceableNumber_of_isPeacefulBattle (gridHypergraph n) (finite_squareBoard n) hBWn
  rw [hBc, hWc, min_self] at hle
  exact hle

end GridAndTorusComparison

/-! ### 3. $(a, b)$-Plaids on $\mathbb{T}_{2n}$ and the Even Almost-Optimal Conjecture -/

section PlaidsAndConjecture

/-- The black queen set $B(n, a, b)$ of the $(a, b)$-plaid on $[2n] \times [2n]$:
- odd-sum cells in $[a] \times [b]$,
- even-row, odd-column cells in $[a] \times [b + 1, 2n]$, and
- odd-row, even-column cells in $[a + 1, 2n] \times [b]$. -/
def plaidBlack (n a b : ℕ) : Set (ℤ × ℤ) :=
  {z : ℤ × ℤ |
    (1 ≤ z.1 ∧ z.1 ≤ a ∧ 1 ≤ z.2 ∧ z.2 ≤ b ∧ Odd (z.1 + z.2)) ∨
    (1 ≤ z.1 ∧ z.1 ≤ a ∧ (b : ℤ) + 1 ≤ z.2 ∧ z.2 ≤ 2 * n ∧ Even z.1 ∧ Odd z.2) ∨
    ((a : ℤ) + 1 ≤ z.1 ∧ z.1 ≤ 2 * n ∧ 1 ≤ z.2 ∧ z.2 ≤ b ∧ Odd z.1 ∧ Even z.2)}

/-- The white queen set $W(n, a, b)$ of the $(a, b)$-plaid on $[2n] \times [2n]$:
even-row, even-column cells in $[a + 1, 2n] \times [b + 1, 2n]$. -/
def plaidWhite (n a b : ℕ) : Set (ℤ × ℤ) :=
  {z : ℤ × ℤ |
    (a : ℤ) + 1 ≤ z.1 ∧ z.1 ≤ 2 * n ∧ (b : ℤ) + 1 ≤ z.2 ∧ z.2 ≤ 2 * n ∧ Even z.1 ∧ Even z.2}

lemma plaidBlack_def (n a b : ℕ) :
    plaidBlack n a b =
      {z : ℤ × ℤ |
        (1 ≤ z.1 ∧ z.1 ≤ a ∧ 1 ≤ z.2 ∧ z.2 ≤ b ∧ Odd (z.1 + z.2)) ∨
        (1 ≤ z.1 ∧ z.1 ≤ a ∧ (b : ℤ) + 1 ≤ z.2 ∧ z.2 ≤ 2 * n ∧ Even z.1 ∧ Odd z.2) ∨
        ((a : ℤ) + 1 ≤ z.1 ∧ z.1 ≤ 2 * n ∧ 1 ≤ z.2 ∧ z.2 ≤ b ∧ Odd z.1 ∧ Even z.2)} := rfl

lemma plaidWhite_def (n a b : ℕ) :
    plaidWhite n a b =
      {z : ℤ × ℤ |
        (a : ℤ) + 1 ≤ z.1 ∧ z.1 ≤ 2 * n ∧ (b : ℤ) + 1 ≤ z.2 ∧ z.2 ≤ 2 * n ∧
          Even z.1 ∧ Even z.2} := rfl

@[simp, grind =] lemma mem_plaidBlack_iff {n a b : ℕ} {z : ℤ × ℤ} :
    z ∈ plaidBlack n a b ↔
      (1 ≤ z.1 ∧ z.1 ≤ a ∧ 1 ≤ z.2 ∧ z.2 ≤ b ∧ Odd (z.1 + z.2)) ∨
      (1 ≤ z.1 ∧ z.1 ≤ a ∧ (b : ℤ) + 1 ≤ z.2 ∧ z.2 ≤ 2 * n ∧ Even z.1 ∧ Odd z.2) ∨
      ((a : ℤ) + 1 ≤ z.1 ∧ z.1 ≤ 2 * n ∧ 1 ≤ z.2 ∧ z.2 ≤ b ∧ Odd z.1 ∧ Even z.2) := Iff.rfl

@[simp, grind =] lemma mem_plaidWhite_iff {n a b : ℕ} {z : ℤ × ℤ} :
    z ∈ plaidWhite n a b ↔
      (a : ℤ) + 1 ≤ z.1 ∧ z.1 ≤ 2 * n ∧ (b : ℤ) + 1 ≤ z.2 ∧ z.2 ≤ 2 * n ∧
        Even z.1 ∧ Even z.2 := Iff.rfl

/-- Every cell in `plaidBlack n a b` has odd coordinate sum $z_1 + z_2$. -/
theorem odd_add_of_mem_plaidBlack {n a b : ℕ} {z : ℤ × ℤ} (hz : z ∈ plaidBlack n a b) :
    Odd (z.1 + z.2) := by
  rcases mem_plaidBlack_iff.mp hz with
    ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩
  · exact h
  · exact h1.add_odd h2
  · exact h1.add_even h2

/-- Every cell in `plaidWhite n a b` has even coordinate sum $z_1 + z_2$. -/
theorem even_add_of_mem_plaidWhite {n a b : ℕ} {z : ℤ × ℤ} (hz : z ∈ plaidWhite n a b) :
    Even (z.1 + z.2) :=
  (mem_plaidWhite_iff.mp hz).2.2.2.2.1.add (mem_plaidWhite_iff.mp hz).2.2.2.2.2

/-- When $a \le n$ and $b \le n$, `plaidBlack n a b` is contained in `squareBoard (2 * n)`. -/
theorem plaidBlack_subset_squareBoard {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    plaidBlack n a b ⊆ squareBoard (2 * n) := by
  intro z hz
  rw [mem_squareBoard_iff]
  rcases mem_plaidBlack_iff.mp hz with
    ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩ <;> omega

/-- `plaidWhite n a b` is contained in `squareBoard (2 * n)` for all $n, a, b \in \mathbb{N}$. -/
theorem plaidWhite_subset_squareBoard (n a b : ℕ) :
    plaidWhite n a b ⊆ squareBoard (2 * n) := by
  intro z hz
  rw [mem_squareBoard_iff]
  rcases mem_plaidWhite_iff.mp hz with ⟨h1, h2, h3, h4, _⟩
  omega

private lemma not_modEq_two_mul_of_odd_of_even {n : ℕ} {u v : ℤ} (hu : Odd u) (hv : Even v) :
    ¬ Int.ModEq (2 * n) u v := by
  intro hmod
  have h2 : (2 : ℤ) ∣ ((2 * n : ℕ) : ℤ) := ⟨n, by simp⟩
  obtain ⟨k, hk⟩ := hu
  obtain ⟨m, hm⟩ := hv
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hmod.of_dvd h2)
  omega

/-- For any $n, a, b \in \mathbb{N}$ with $a \le n$ and $b \le n$, the $(a, b)$-plaid
$(B(n, a, b), W(n, a, b))$ is a peaceful battle on the $2n \times 2n$ toroidal chessboard
`torusHypergraph (2 * n)`. -/
theorem isPeacefulBattle_torusHypergraph_plaidBattle {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    IsPeacefulBattle (torusHypergraph (2 * n)) (plaidBlack n a b) (plaidWhite n a b) := by
  refine ⟨plaidBlack_subset_squareBoard ha hb, plaidWhite_subset_squareBoard n a b, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun z hzB hzW ↦ ?_
    exact Int.not_even_iff_odd.mpr (odd_add_of_mem_plaidBlack hzB)
      (even_add_of_mem_plaidWhite hzW)
  · intro e he
    by_contra hnot
    rw [not_or, Set.not_disjoint_iff, Set.not_disjoint_iff] at hnot
    obtain ⟨⟨u, hue, huB⟩, ⟨v, hve, hvW⟩⟩ := hnot
    rcases mem_torusHypergraph_edgeSet.mp he with
      ⟨i, _, _, rfl⟩ | ⟨j, _, _, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [mem_boardRowSet_iff] at hue hve
      rcases mem_plaidWhite_iff.mp hvW with ⟨hv1, _, _, _, hvEven, _⟩
      rcases mem_plaidBlack_iff.mp huB with
        ⟨_, hu2, _, _, _⟩ | ⟨_, hu2, _, _, _⟩ | ⟨_, _, _, _, huOdd, _⟩
      · omega
      · omega
      · exact Int.not_even_iff_odd.mpr (hue.2.2.2.2 ▸ huOdd) (hve.2.2.2.2 ▸ hvEven)
    · rw [mem_boardColSet_iff] at hue hve
      rcases mem_plaidWhite_iff.mp hvW with ⟨_, _, hv3, _, _, hvEven⟩
      rcases mem_plaidBlack_iff.mp huB with
        ⟨_, _, _, hu4, _⟩ | ⟨_, _, _, _, _, huOdd⟩ | ⟨_, _, _, hu4, _⟩
      · omega
      · exact Int.not_even_iff_odd.mpr (hue.2.2.2.2 ▸ huOdd) (hve.2.2.2.2 ▸ hvEven)
      · omega
    · rw [mem_torusDiagSet_iff] at hue hve
      have hmod : Int.ModEq (2 * n) (u.1 - u.2) (v.1 - v.2) := hue.2.2.2.2.trans hve.2.2.2.2.symm
      obtain ⟨kB, hkB⟩ := odd_add_of_mem_plaidBlack huB
      obtain ⟨kW, hkW⟩ := even_add_of_mem_plaidWhite hvW
      have huSub : Odd (u.1 - u.2) := ⟨kB - u.2, by omega⟩
      have hvSub : Even (v.1 - v.2) := ⟨kW - v.2, by omega⟩
      exact not_modEq_two_mul_of_odd_of_even huSub hvSub hmod
    · rw [mem_torusSkewDiagSet_iff] at hue hve
      have hmod : Int.ModEq (2 * n) (u.1 + u.2) (v.1 + v.2) := hue.2.2.2.2.trans hve.2.2.2.2.symm
      exact not_modEq_two_mul_of_odd_of_even
        (odd_add_of_mem_plaidBlack huB) (even_add_of_mem_plaidWhite hvW) hmod

/-- The $(a, b)$-plaid lower bound on the toroidal peaceable queens number:
$\min(|B(n, a, b)|, |W(n, a, b)|) \le t(2n)$ whenever $a, b \le n$. -/
theorem min_plaid_le_torusPeaceableQueensNumber {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    min (plaidBlack n a b).ncard (plaidWhite n a b).ncard ≤ torusPeaceableQueensNumber (2 * n) :=
  le_peaceableNumber_of_isPeacefulBattle (torusHypergraph (2 * n)) (finite_squareBoard (2 * n))
    (isPeacefulBattle_torusHypergraph_plaidBattle ha hb)

/-- The **Even Almost-Optimal Conjecture** of Clinch, Drescher, Huynh, and Saffidine:
for every $k \ge 1$, the toroidal peaceable queens number $t(2k)$ exceeds the best $(a, b)$-plaid
bound with $1 \le a, b \le k$ by at most $2$. -/
def EvenAlmostOptimalConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ a ∈ Set.Icc 1 k, ∃ b ∈ Set.Icc 1 k,
    torusPeaceableQueensNumber (2 * k) ≤
      2 + min (plaidBlack k a b).ncard (plaidWhite k a b).ncard

/-- Definitional unfolding of `Combinatorics.Chessboard.EvenAlmostOptimalConjecture`. -/
lemma evenAlmostOptimalConjecture_def :
    EvenAlmostOptimalConjecture ↔
      ∀ k : ℕ, 1 ≤ k → ∃ a ∈ Set.Icc 1 k, ∃ b ∈ Set.Icc 1 k,
        torusPeaceableQueensNumber (2 * k) ≤
          2 + min (plaidBlack k a b).ncard (plaidWhite k a b).ncard := Iff.rfl

/-- Equivalent formulation of `Combinatorics.Chessboard.EvenAlmostOptimalConjecture`: for every
$k \ge 1$ and every pair $(a, b) \in [1, k]^2$ maximizing $\min(|B(k, a, b)|, |W(k, a, b)|)$ over
$[1, k]^2$, one has $t(2k) \le 2 + \min(|B(k, a, b)|, |W(k, a, b)|)$. -/
theorem evenAlmostOptimalConjecture_iff_forall_max :
    EvenAlmostOptimalConjecture ↔
      ∀ k : ℕ, 1 ≤ k → ∀ a ∈ Set.Icc 1 k, ∀ b ∈ Set.Icc 1 k,
        (∀ a' ∈ Set.Icc 1 k, ∀ b' ∈ Set.Icc 1 k,
          min (plaidBlack k a' b').ncard (plaidWhite k a' b').ncard ≤
            min (plaidBlack k a b).ncard (plaidWhite k a b).ncard) →
        torusPeaceableQueensNumber (2 * k) ≤
          2 + min (plaidBlack k a b).ncard (plaidWhite k a b).ncard := by
  constructor
  · intro hconj k hk a ha b hb hmax
    obtain ⟨a₀, ha₀, b₀, hb₀, hle⟩ := hconj k hk
    exact hle.trans (Nat.add_le_add_left (hmax a₀ ha₀ b₀ hb₀) 2)
  · intro hforall k hk
    let S : Finset (ℕ × ℕ) := Finset.Icc 1 k ×ˢ Finset.Icc 1 k
    have hSne : S.Nonempty := ⟨(1, 1), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩⟩
    let f : ℕ × ℕ → ℕ := fun p ↦ min (plaidBlack k p.1 p.2).ncard (plaidWhite k p.1 p.2).ncard
    obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_max_image S f hSne
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
    refine ⟨a, hab.1, b, hab.2, hforall k hk a hab.1 b hab.2 (fun a' ha' b' hb' ↦ ?_)⟩
    exact hmax (a', b') (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ha', Finset.mem_Icc.mpr hb'⟩)

end PlaidsAndConjecture

/-! ### 4. Small-$n$ Evaluations and Non-Vacuity Witnesses -/

section SmallValuesAndWitnesses

private lemma eq_zero_of_isPeacefulBattle_le_two {n : ℕ} (hn : n ≤ 2) {B W : Set (ℤ × ℤ)}
    (hBW : IsPeacefulBattle (gridHypergraph n) B W) (hBf : B.Finite) (hWf : W.Finite)
    (heq : B.ncard = W.ncard) : B.ncard = 0 := by
  by_contra hne
  have hBpos : 0 < B.ncard := Nat.pos_of_ne_zero hne
  have hWpos : 0 < W.ncard := heq ▸ hBpos
  obtain ⟨b, hbB⟩ := (Set.ncard_pos hBf).mp hBpos
  obtain ⟨w, hwW⟩ := (Set.ncard_pos hWf).mp hWpos
  obtain ⟨hBsub, hWsub, hdisj, hnadj⟩ := isPeacefulBattle_gridHypergraph_iff_queenGraph.mp hBW
  have hb := mem_squareBoard_iff.mp (hBsub hbB)
  have hw := mem_squareBoard_iff.mp (hWsub hwW)
  have hbw : b ≠ w := fun heq' ↦ Set.disjoint_left.mp hdisj hbB (heq' ▸ hwW)
  refine hnadj b hbB w hwW ((queenAdj_iff_sub_or_add).mpr ⟨hbw, ?_⟩)
  omega

/-- For $n \le 2$, the classical peaceable queens number vanishes: $a(n) = 0$. -/
theorem peaceableQueensNumber_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2) :
    peaceableQueensNumber n = 0 :=
  Nat.eq_zero_of_le_zero (peaceableNumber_le_of_forall (gridHypergraph n)
    fun _ _ hBW hBf hWf heq ↦ (eq_zero_of_isPeacefulBattle_le_two hn hBW hBf hWf heq).le)

/-- For $n \le 2$, the toroidal peaceable queens number vanishes: $t(n) = 0$. -/
theorem torusPeaceableQueensNumber_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2) :
    torusPeaceableQueensNumber n = 0 :=
  Nat.eq_zero_of_le_zero ((torusPeaceableQueensNumber_le_peaceableQueensNumber n).trans
    (peaceableQueensNumber_eq_zero_of_le_two hn).le)

/-- Exact value $a(0) = 0$ on the $0 \times 0$ chessboard. -/
@[simp] theorem peaceableQueensNumber_zero : peaceableQueensNumber 0 = 0 :=
  peaceableQueensNumber_eq_zero_of_le_two (by decide)

/-- Exact value $t(0) = 0$ on the $0 \times 0$ flat torus. -/
@[simp] theorem torusPeaceableQueensNumber_zero : torusPeaceableQueensNumber 0 = 0 :=
  torusPeaceableQueensNumber_eq_zero_of_le_two (by decide)

/-- Exact value $a(1) = 0$ on the $1 \times 1$ chessboard. -/
@[simp] theorem peaceableQueensNumber_one : peaceableQueensNumber 1 = 0 :=
  peaceableQueensNumber_eq_zero_of_le_two (by decide)

/-- Exact value $t(1) = 0$ on the $1 \times 1$ flat torus. -/
@[simp] theorem torusPeaceableQueensNumber_one : torusPeaceableQueensNumber 1 = 0 :=
  torusPeaceableQueensNumber_eq_zero_of_le_two (by decide)

/-- Exact value $a(2) = 0$ on the $2 \times 2$ chessboard. -/
@[simp] theorem peaceableQueensNumber_two : peaceableQueensNumber 2 = 0 :=
  peaceableQueensNumber_eq_zero_of_le_two (by decide)

/-- Exact value $t(2) = 0$ on the $2 \times 2$ flat torus. -/
@[simp] theorem torusPeaceableQueensNumber_two : torusPeaceableQueensNumber 2 = 0 :=
  torusPeaceableQueensNumber_eq_zero_of_le_two (by decide)

private lemma exists_two_mem_of_two_le_ncard {α : Type*} {S : Set α} (hS : S.Finite)
    (h2 : 2 ≤ S.ncard) : ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  have h1 : 0 < S.ncard := by omega
  obtain ⟨x, hx⟩ := (Set.ncard_pos hS).mp h1
  have hS' : (S \ {x}).Finite := hS.sdiff
  have hpos' : 0 < (S \ {x}).ncard := by
    have := Set.ncard_sdiff_singleton_add_one hx hS
    omega
  obtain ⟨y, hy⟩ := (Set.ncard_pos hS').mp hpos'
  exact ⟨x, hx, y, hy.1, fun hxy ↦ hy.2 (Set.mem_singleton_iff.mpr hxy.symm)⟩

private lemma not_queenAdj_split {u v : ℤ × ℤ} (_huv : u ≠ v) (h : ¬ queenAdj u v) :
    u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ u.1 - u.2 ≠ v.1 - v.2 ∧ u.1 + u.2 ≠ v.1 + v.2 := by
  rw [queenAdj_iff_sub_or_add] at h
  tauto

private lemma not_torus_adj_split {n : ℕ} {B W : Set (ℤ × ℤ)}
    (hBW : IsPeacefulBattle (torusHypergraph n) B W) {b w : ℤ × ℤ} (hb : b ∈ B) (hw : w ∈ W) :
    b.1 ≠ w.1 ∧ b.2 ≠ w.2 ∧
      (b.1 - b.2) % (n : ℤ) ≠ (w.1 - w.2) % (n : ℤ) ∧
      (b.1 + b.2) % (n : ℤ) ≠ (w.1 + w.2) % (n : ℤ) := by
  have hbS := mem_squareBoard_iff.mp (hBW.1 hb)
  have hwS := mem_squareBoard_iff.mp (hBW.2.1 hw)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rcases hBW.2.2.2 (boardRowSet n b.1) (Or.inl ⟨b.1, hbS.1, hbS.2.1, rfl⟩) with hd | hd
    · exact Set.disjoint_left.mp hd (by rw [mem_boardRowSet_iff]; omega) hb
    · exact Set.disjoint_left.mp hd (by rw [mem_boardRowSet_iff]; omega) hw
  · intro h
    rcases hBW.2.2.2 (boardColSet n b.2) (Or.inr (Or.inl ⟨b.2, hbS.2.2.1, hbS.2.2.2, rfl⟩)) with
      hd | hd
    · exact Set.disjoint_left.mp hd (by rw [mem_boardColSet_iff]; omega) hb
    · exact Set.disjoint_left.mp hd (by rw [mem_boardColSet_iff]; omega) hw
  · intro h
    rcases hBW.2.2.2 (torusDiagSet n (b.1 - b.2))
      (Or.inr (Or.inr (Or.inl ⟨b.1 - b.2, rfl⟩))) with hd | hd
    · exact Set.disjoint_left.mp hd
        (by rw [mem_torusDiagSet_iff]; exact ⟨hbS.1, hbS.2.1, hbS.2.2.1, hbS.2.2.2, Int.ModEq.rfl⟩)
        hb
    · exact Set.disjoint_left.mp hd
        (by rw [mem_torusDiagSet_iff]; exact ⟨hwS.1, hwS.2.1, hwS.2.2.1, hwS.2.2.2, h.symm⟩) hw
  · intro h
    rcases hBW.2.2.2 (torusSkewDiagSet n (b.1 + b.2))
      (Or.inr (Or.inr (Or.inr ⟨b.1 + b.2, rfl⟩))) with hd | hd
    · exact Set.disjoint_left.mp hd
        (by rw [mem_torusSkewDiagSet_iff]
            exact ⟨hbS.1, hbS.2.1, hbS.2.2.1, hbS.2.2.2, Int.ModEq.rfl⟩) hb
    · exact Set.disjoint_left.mp hd
        (by rw [mem_torusSkewDiagSet_iff]; exact ⟨hwS.1, hwS.2.1, hwS.2.2.1, hwS.2.2.2, h.symm⟩) hw

/-- Exact value $a(3) = 1$ on the $3 \times 3$ chessboard. -/
theorem peaceableQueensNumber_three : peaceableQueensNumber 3 = 1 := by
  refine le_antisymm ?_ ?_
  · refine peaceableNumber_le_of_forall (gridHypergraph 3) fun B W hBW hBf hWf heq ↦ ?_
    by_contra hgt
    have hB2 : 2 ≤ B.ncard := by omega
    have hW2 : 2 ≤ W.ncard := by omega
    obtain ⟨⟨b₁x, b₁y⟩, hb₁, ⟨b₂x, b₂y⟩, hb₂, hbne⟩ := exists_two_mem_of_two_le_ncard hBf hB2
    obtain ⟨⟨w₁x, w₁y⟩, hw₁, ⟨w₂x, w₂y⟩, hw₂, hwne⟩ := exists_two_mem_of_two_le_ncard hWf hW2
    obtain ⟨hBsub, hWsub, hdisj, hnadj⟩ := isPeacefulBattle_gridHypergraph_iff_queenGraph.mp hBW
    have hb₁' := mem_squareBoard_iff.mp (hBsub hb₁)
    have hb₂' := mem_squareBoard_iff.mp (hBsub hb₂)
    have hw₁' := mem_squareBoard_iff.mp (hWsub hw₁)
    have hw₂' := mem_squareBoard_iff.mp (hWsub hw₂)
    have h11 := not_queenAdj_split (fun (h : (b₁x, b₁y) = (w₁x, w₁y)) ↦
      Set.disjoint_left.mp hdisj hb₁ (h ▸ hw₁)) (hnadj _ hb₁ _ hw₁)
    have h12 := not_queenAdj_split (fun (h : (b₁x, b₁y) = (w₂x, w₂y)) ↦
      Set.disjoint_left.mp hdisj hb₁ (h ▸ hw₂)) (hnadj _ hb₁ _ hw₂)
    have h21 := not_queenAdj_split (fun (h : (b₂x, b₂y) = (w₁x, w₁y)) ↦
      Set.disjoint_left.mp hdisj hb₂ (h ▸ hw₁)) (hnadj _ hb₂ _ hw₁)
    have h22 := not_queenAdj_split (fun (h : (b₂x, b₂y) = (w₂x, w₂y)) ↦
      Set.disjoint_left.mp hdisj hb₂ (h ▸ hw₂)) (hnadj _ hb₂ _ hw₂)
    rw [ne_eq, Prod.mk.injEq, not_and_or] at hbne hwne
    dsimp at hb₁' hb₂' hw₁' hw₂' h11 h12 h21 h22
    omega
  · have hBW : IsPeacefulBattle (gridHypergraph 3) {((1 : ℤ), (1 : ℤ))} {((2 : ℤ), (3 : ℤ))} := by
      rw [isPeacefulBattle_gridHypergraph_iff_queenGraph]
      refine ⟨by simp, by simp, by simp, ?_⟩
      intro b hb w hw
      rw [Set.mem_singleton_iff] at hb hw
      subst hb hw
      rw [queenAdj_iff_sub_or_add]
      omega
    have hle := le_peaceableNumber_of_isPeacefulBattle (gridHypergraph 3) (finite_squareBoard 3) hBW
    have hBc : ({((1 : ℤ), (1 : ℤ))} : Set (ℤ × ℤ)).ncard = 1 := Set.ncard_singleton _
    have hWc : ({((2 : ℤ), (3 : ℤ))} : Set (ℤ × ℤ)).ncard = 1 := Set.ncard_singleton _
    rw [hBc, hWc, min_self] at hle
    exact hle

private lemma not_torus_three_cell_pair :
    ∀ bx by_ wx wy : ℤ,
      1 ≤ bx → bx ≤ 3 → 1 ≤ by_ → by_ ≤ 3 →
      1 ≤ wx → wx ≤ 3 → 1 ≤ wy → wy ≤ 3 →
      bx ≠ wx → by_ ≠ wy →
      (bx - by_) % 3 ≠ (wx - wy) % 3 →
      (bx + by_) % 3 ≠ (wx + wy) % 3 → False := by
  intro bx by_ wx wy h1 h2 h3 h4 h5 h6 h7 h8 hrow hcol hdiag hskew
  have h1' : bx = 1 ∨ bx = 2 ∨ bx = 3 := by omega
  have h2' : by_ = 1 ∨ by_ = 2 ∨ by_ = 3 := by omega
  have h3' : wx = 1 ∨ wx = 2 ∨ wx = 3 := by omega
  have h4' : wy = 1 ∨ wy = 2 ∨ wy = 3 := by omega
  rcases h1' with rfl | rfl | rfl <;>
    rcases h2' with rfl | rfl | rfl <;>
    rcases h3' with rfl | rfl | rfl <;>
    rcases h4' with rfl | rfl | rfl <;>
    omega

/-- Exact value $t(3) = 0$ on the $3 \times 3$ flat torus $\mathbb{T}_3$. -/
theorem torusPeaceableQueensNumber_three : torusPeaceableQueensNumber 3 = 0 := by
  refine Nat.eq_zero_of_le_zero (peaceableNumber_le_of_forall (torusHypergraph 3)
    fun B W hBW hBf hWf heq ↦ ?_)
  by_contra hgt
  have hBpos : 0 < B.ncard := by omega
  have hWpos : 0 < W.ncard := by omega
  obtain ⟨⟨bx, by_⟩, hbB⟩ := (Set.ncard_pos hBf).mp hBpos
  obtain ⟨⟨wx, wy⟩, hwW⟩ := (Set.ncard_pos hWf).mp hWpos
  have hb := mem_squareBoard_iff.mp (hBW.1 hbB)
  have hw := mem_squareBoard_iff.mp (hBW.2.1 hwW)
  obtain ⟨hrow, hcol, hdiag, hskew⟩ := not_torus_adj_split hBW hbB hwW
  dsimp at hb hw hrow hcol hdiag hskew
  exact not_torus_three_cell_pair bx by_ wx wy
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hrow hcol hdiag hskew

/-- Lower bound $2 \le t(4)$ on the $4 \times 4$ flat torus $\mathbb{T}_4$, witnessed by
$B = \{(1, 1), (1, 3)\}$ and $W = \{(3, 2), (3, 4)\}$. -/
theorem two_le_torusPeaceableQueensNumber_four : 2 ≤ torusPeaceableQueensNumber 4 := by
  let B : Set (ℤ × ℤ) := {(1, 1), (1, 3)}
  let W : Set (ℤ × ℤ) := {(3, 2), (3, 4)}
  have hBW : IsPeacefulBattle (torusHypergraph 4) B W := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz; simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> rw [torusHypergraph_vertexSet, mem_squareBoard_iff] <;> omega
    · intro z hz; simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> rw [torusHypergraph_vertexSet, mem_squareBoard_iff] <;> omega
    · rw [Set.disjoint_left]
      intro z hzB hzW
      simp only [B, W, Set.mem_insert_iff, Set.mem_singleton_iff] at hzB hzW
      rcases hzB with rfl | rfl <;> rcases hzW with hW | hW <;> simp at hW
    · intro e he
      rcases mem_torusHypergraph_edgeSet.mp he with
        ⟨i, _, _, rfl⟩ | ⟨j, _, _, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · by_cases hi : i = 1
        · right; rw [Set.disjoint_left]; intro z hz hzW
          simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hzW
          rw [mem_boardRowSet_iff] at hz; rcases hzW with rfl | rfl <;> omega
        · left; rw [Set.disjoint_left]; intro z hz hzB
          simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hzB
          rw [mem_boardRowSet_iff] at hz; rcases hzB with rfl | rfl <;> omega
      · by_cases hj : j = 1 ∨ j = 3
        · right; rw [Set.disjoint_left]; intro z hz hzW
          simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hzW
          rw [mem_boardColSet_iff] at hz
          rcases hzW with rfl | rfl <;> rcases hj with rfl | rfl <;> omega
        · left; rw [Set.disjoint_left]; intro z hz hzB
          simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hzB
          rw [mem_boardColSet_iff] at hz; rcases hzB with rfl | rfl <;> omega
      · by_cases hk : k % 2 = 0
        · right; rw [Set.disjoint_left]; intro z hz hzW
          simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hzW
          rw [mem_torusDiagSet_iff] at hz
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hz.2.2.2.2
          rcases hzW with rfl | rfl <;> omega
        · left; rw [Set.disjoint_left]; intro z hz hzB
          simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hzB
          rw [mem_torusDiagSet_iff] at hz
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hz.2.2.2.2
          rcases hzB with rfl | rfl <;> omega
      · by_cases hk : k % 2 = 0
        · right; rw [Set.disjoint_left]; intro z hz hzW
          simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hzW
          rw [mem_torusSkewDiagSet_iff] at hz
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hz.2.2.2.2
          rcases hzW with rfl | rfl <;> omega
        · left; rw [Set.disjoint_left]; intro z hz hzB
          simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hzB
          rw [mem_torusSkewDiagSet_iff] at hz
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hz.2.2.2.2
          rcases hzB with rfl | rfl <;> omega
  have hle := le_peaceableNumber_of_isPeacefulBattle (torusHypergraph 4) (finite_squareBoard 4) hBW
  have hBc : B.ncard = 2 := Set.ncard_pair (by decide)
  have hWc : W.ncard = 2 := Set.ncard_pair (by decide)
  rwa [hBc, hWc, min_self] at hle

/-- Lower bound $2 \le a(4)$ on the $4 \times 4$ chessboard, witnessed by
$B = \{(1, 1), (2, 4)\}$ and $W = \{(3, 2), (4, 3)\}$. -/
theorem two_le_peaceableQueensNumber_four : 2 ≤ peaceableQueensNumber 4 := by
  let B : Set (ℤ × ℤ) := {(1, 1), (2, 4)}
  let W : Set (ℤ × ℤ) := {(3, 2), (4, 3)}
  have hBW : IsPeacefulBattle (gridHypergraph 4) B W := by
    rw [isPeacefulBattle_gridHypergraph_iff_queenGraph]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz; simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> rw [mem_squareBoard_iff] <;> omega
    · intro z hz; simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> rw [mem_squareBoard_iff] <;> omega
    · rw [Set.disjoint_left]
      intro z hzB hzW
      simp only [B, W, Set.mem_insert_iff, Set.mem_singleton_iff] at hzB hzW
      rcases hzB with hB | hB <;> rcases hzW with hW | hW <;> rw [hB] at hW <;> simp at hW
    · intro b hb w hw
      simp only [B, W, Set.mem_insert_iff, Set.mem_singleton_iff] at hb hw
      rw [queenAdj_iff_sub_or_add]
      rcases hb with rfl | rfl <;> rcases hw with rfl | rfl <;> omega
  have hle := le_peaceableNumber_of_isPeacefulBattle (gridHypergraph 4) (finite_squareBoard 4) hBW
  have hBc : B.ncard = 2 := Set.ncard_pair (by decide)
  have hWc : W.ncard = 2 := Set.ncard_pair (by decide)
  rwa [hBc, hWc, min_self] at hle

/-- Strict separation $t(3) < a(3)$ between the toroidal and grid peaceable queens numbers at
$n = 3$. -/
theorem torusPeaceableQueensNumber_three_lt_peaceableQueensNumber_three :
    torusPeaceableQueensNumber 3 < peaceableQueensNumber 3 := by
  rw [torusPeaceableQueensNumber_three, peaceableQueensNumber_three]
  exact Nat.zero_lt_one

/-- Non-degenerate $(2, 2)$-plaid witness on $\mathbb{T}_6$: $(B(3, 2, 2), W(3, 2, 2))$ is a
peaceful battle on `torusHypergraph 6` with $|B(3, 2, 2)| \ge 4$ and $|W(3, 2, 2)| \ge 4$,
yielding $4 \le t(6)$. -/
theorem plaidBattle_six_witness :
    IsPeacefulBattle (torusHypergraph 6) (plaidBlack 3 2 2) (plaidWhite 3 2 2) ∧
      4 ≤ (plaidBlack 3 2 2).ncard ∧
      4 ≤ (plaidWhite 3 2 2).ncard ∧
      4 ≤ torusPeaceableQueensNumber 6 := by
  have hBW : IsPeacefulBattle (torusHypergraph 6) (plaidBlack 3 2 2) (plaidWhite 3 2 2) :=
    isPeacefulBattle_torusHypergraph_plaidBattle (n := 3) (a := 2) (b := 2)
      (by decide) (by decide)
  have hBf : (plaidBlack 3 2 2).Finite :=
    (finite_squareBoard 6).subset (plaidBlack_subset_squareBoard (by decide) (by decide))
  have hWf : (plaidWhite 3 2 2).Finite :=
    (finite_squareBoard 6).subset (plaidWhite_subset_squareBoard 3 2 2)
  have hBsub : ({((1 : ℤ), (2 : ℤ)), (2, 1), (2, 3), (2, 5)} : Set (ℤ × ℤ)) ⊆
      plaidBlack 3 2 2 := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> rw [mem_plaidBlack_iff]
    · exact Or.inl ⟨by decide, by decide, by decide, by decide, by decide⟩
    · exact Or.inl ⟨by decide, by decide, by decide, by decide, by decide⟩
    · exact Or.inr (Or.inl ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩)
    · exact Or.inr (Or.inl ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩)
  have hWsub : ({((4 : ℤ), (4 : ℤ)), (4, 6), (6, 4), (6, 6)} : Set (ℤ × ℤ)) ⊆
      plaidWhite 3 2 2 := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hBc : 4 ≤ (plaidBlack 3 2 2).ncard := by
    have h4 : ({((1 : ℤ), (2 : ℤ)), (2, 1), (2, 3), (2, 5)} : Set (ℤ × ℤ)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
        Set.ncard_pair (by decide)]
    exact h4 ▸ Set.ncard_le_ncard hBsub hBf
  have hWc : 4 ≤ (plaidWhite 3 2 2).ncard := by
    have h4 : ({((4 : ℤ), (4 : ℤ)), (4, 6), (6, 4), (6, 6)} : Set (ℤ × ℤ)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
        Set.ncard_pair (by decide)]
    exact h4 ▸ Set.ncard_le_ncard hWsub hWf
  have hle : 4 ≤ torusPeaceableQueensNumber 6 :=
    (le_min hBc hWc).trans (min_plaid_le_torusPeaceableQueensNumber (by decide) (by decide))
  exact ⟨hBW, hBc, hWc, hle⟩

end SmallValuesAndWitnesses

end Combinatorics.Chessboard
