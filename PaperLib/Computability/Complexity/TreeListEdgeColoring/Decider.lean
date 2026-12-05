module

public import PaperLib.Computability.Complexity.TreeListEdgeColoring.FeasibleSets

import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD

/-!
# Four-Stage Tree List Edge-Coloring Decider and Correctness Proof

This module implements the deterministic four-stage algorithm
`PaperLib.Complexity.decideTreeListEdgeCol` (`D_TLEC`) for `PaperLib.Complexity.TreeListEdgeCol`
and proves exact correctness (`PaperLib.Complexity.decideTreeListEdgeCol_eq_true_iff`) together
with structural size invariants (`PaperLib.Complexity.BfsSizeInv`,
`PaperLib.Complexity.DpSizeInv`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Stage 1 (`bfsRun`)**: validates graph well-formedness conditions (i)–(iii) via
   `tlecPreWellFormedBool` and executes `n` breadth-first search rounds from vertex `0`,
   computing distances `d_v` and parent pointers `p_v`.
2. **Stage 2 (`distinctColors`, `vertexEdgeColors`)**: deduplicates all colors occurring across
   input edge lists and builds per-vertex Boolean incidence masks `Λ_v` of parent-edge color
   lists.
3. **Stage 3 (`dpRun`)**: performs `n - 1` depth-decreasing bottom-up dynamic programming rounds,
   solving child-saturating bipartite matching subproblems via
   `PaperLib.Complexity.Edmonds.decideMaxWeightMatching` applied to
   `PaperLib.Complexity.bipartiteMatchingInstance`.
4. **Stage 4 (`rootDecision`)**: checks existence of a root-child saturating matching at `0`.

## Main definitions

* `PaperLib.Complexity.decideTreeListEdgeCol`: deterministic Boolean decider `D_TLEC`.

## Main results

* `PaperLib.Complexity.decideTreeListEdgeCol_eq_true_iff`:
  `decideTreeListEdgeCol x = true ↔ x ∈ TreeListEdgeCol`.

## References

* O. Marcotte and P. D. Seymour, *Extending an edge-coloring*,
  J. Graph Theory **14** (1990), no. 5, 565–573, doi:10.1002/jgt.3190140508.
* D. Marx, *The complexity of tree multicolorings*,
  Inform. Process. Lett. **89** (2004), no. 6, 307–311, doi:10.1016/j.ipl.2003.12.005.
-/

public section

namespace PaperLib.Complexity

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open _root_.SimpleGraph

/-- Executable check for conditions (i)–(iii) of `TreeListEdgeColInstance.IsPreWellFormed`. -/
@[expose]
def tlecPreWellFormedBool (x : TreeListEdgeColInstance) : Bool :=
  decide (1 ≤ x.numVertices) &&
    (x.edges.length == x.numVertices - 1) &&
    (x.edges.all fun e =>
      decide (e.u < x.numVertices) && decide (e.v < x.numVertices) && decide (e.u != e.v)) &&
    decide (x.edges.map ListColoredEdge.pairKey).Nodup

theorem tlecPreWellFormedBool_iff (x : TreeListEdgeColInstance) :
    tlecPreWellFormedBool x = true ↔ x.IsPreWellFormed := by
  rw [tlecPreWellFormedBool, TreeListEdgeColInstance.isPreWellFormed_iff x]
  simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Per-vertex BFS state `(visited, depth, parent)`. -/
@[ext]
structure BfsEntry where
  /-- Whether the vertex has been reached from `0`. -/
  visited : Bool
  /-- Distance from root `0`. -/
  depth : ℕ
  /-- Parent vertex on the BFS tree. -/
  parent : ℕ
  deriving DecidableEq

/-- Encoding of a `BfsEntry` with unary `depth` and `parent`. -/
enc_structure encBfsEntry : BfsEntry where
  visited : encBool, depth : encUnary, parent : encUnary

/-- List encoding of BFS entries. -/
abbrev encBfsEntryList : List BfsEntry ↪ List Bool := encList encBfsEntry

/-- State maintained across BFS rounds `(round, entries)`. -/
@[ext]
structure BfsState where
  /-- Current BFS round `t`. -/
  round : ℕ
  /-- Per-vertex entries indexed by vertex `0 ≤ v < n`. -/
  entries : List BfsEntry
  deriving DecidableEq

/-- Encoding of `BfsState`. -/
enc_structure encBfsState : BfsState where
  round : encUnary, entries : encBfsEntryList

/-- Initial BFS state rooted at vertex `0`. -/
@[expose]
def bfsInit (x : TreeListEdgeColInstance) : BfsState :=
  ⟨0, (List.range x.numVertices).map fun v => ⟨v == 0, 0, 0⟩⟩

/-- One BFS relaxation round updating unvisited vertices adjacent to a visited neighbor. -/
@[expose]
def bfsStep (x : TreeListEdgeColInstance) (st : BfsState) : BfsState :=
  let t := st.round
  let entries := st.entries
  let entries' := (List.range x.numVertices).map fun v =>
    let cur := entries.getD v ⟨false, 0, 0⟩
    if cur.visited then cur
    else
      let edge? := x.edges.find? fun e =>
        let u := min x.numVertices e.u
        let w := min x.numVertices e.v
        (u == v && (entries.getD w ⟨false, 0, 0⟩).visited) ||
          (w == v && (entries.getD u ⟨false, 0, 0⟩).visited)
      edge?.elim ⟨false, 0, 0⟩ fun e =>
        let u := min x.numVertices e.u
        let w := min x.numVertices e.v
        let z := if u == v then w else u
        ⟨true, t + 1, z⟩
  ⟨t + 1, entries'⟩

/-- Execute `x.numVertices` BFS rounds from vertex `0`. -/
@[expose]
def bfsRun (x : TreeListEdgeColInstance) : BfsState :=
  (bfsStep x)^[x.numVertices] (bfsInit x)

/-- Duplicate-free list of all colors occurring in `x.edges`. -/
@[expose]
def distinctColors (x : TreeListEdgeColInstance) : List ℕ :=
  (x.edges.flatMap ListColoredEdge.colors).eraseDupsBy (fun a b => decide (a = b))

/-- Boolean color incidence vectors `Λ_v` of parent-edge color lists indexed by `colors`. -/
@[expose]
def vertexEdgeColors (x : TreeListEdgeColInstance) (colors : List ℕ)
    (bfs : List BfsEntry) : List (List Bool) :=
  (List.range x.numVertices).map fun v =>
    if v == 0 then List.replicate colors.length false
    else
      let pv := (bfs.getD v ⟨false, 0, 0⟩).parent
      let edge? := x.edges.find? fun e =>
        let u := min x.numVertices e.u
        let w := min x.numVertices e.v
        (u == v && w == pv) || (w == v && u == pv)
      edge?.elim (List.replicate colors.length false) fun e =>
        colors.map fun c => e.colors.contains c

/-- Read-only parameters passed through the bottom-up dynamic programming loop. -/
@[ext]
structure DpPar where
  /-- Number of vertices `n`. -/
  numVertices : ℕ
  /-- Number of distinct colors `K`. -/
  numColors : ℕ
  /-- Final BFS entries. -/
  bfs : List BfsEntry
  /-- Per-vertex parent-edge color incidence masks. -/
  listMask : List (List Bool)
  deriving DecidableEq

/-- List encoding of Boolean rows. -/
abbrev encBitsList : List (List Bool) ↪ List Bool := encList encBits

/-- Encoding of `DpPar`. -/
enc_structure encDpPar : DpPar where
  numVertices : encUnary, numColors : encUnary, bfs : encBfsEntryList, listMask : encBitsList

/-- Bottom-up dynamic programming state `(depth, table)`. -/
@[ext]
structure DpState where
  /-- Current processed depth `d`. -/
  depth : ℕ
  /-- Feasible-color Boolean table `Φ` of size `n × K`. -/
  table : List (List Bool)
  deriving DecidableEq

/-- Encoding of `DpState`. -/
enc_structure encDpState : DpState where
  depth : encUnary, table : encBitsList

/-- Initial all-`false` DP table at depth `par.numVertices`. -/
@[expose]
def dpInit (par : DpPar) : DpState :=
  ⟨par.numVertices, List.replicate par.numVertices (List.replicate par.numColors false)⟩

/-- One bottom-up DP phase updating all vertices at depth `st.depth - 1`. -/
@[expose]
def dpStep (par : DpPar) (st : DpState) : DpState :=
  let d' := st.depth - 1
  let table' := (List.range par.numVertices).map fun v =>
    let curRow := st.table.getD v []
    if v == 0 || ((par.bfs.getD v ⟨false, 0, 0⟩).depth != d') then curRow
    else
      let children := (List.range par.numVertices).filter fun w =>
        w != 0 && ((par.bfs.getD w ⟨false, 0, 0⟩).parent == v)
      let r := children.length
      let maskV := par.listMask.getD v []
      (List.range par.numColors).map fun α =>
        if !(maskV.getD α false) then false
        else
          let rows := children.map fun w =>
            let rowW := st.table.getD w []
            (List.range par.numColors).map fun β => (β != α) && rowW.getD β false
          Edmonds.decideMaxWeightMatching (bipartiteMatchingInstance r par.numColors rows)
  ⟨d', table'⟩

/-- Execute `par.numVertices - 1` bottom-up DP phases. -/
@[expose]
def dpRun (par : DpPar) : DpState :=
  (dpStep par)^[par.numVertices - 1] (dpInit par)

/-- Stage 4 root decision testing whether `C(0)` admits a saturating feasible-color matching. -/
@[expose]
def rootDecision (par : DpPar) (dpTable : List (List Bool)) : Bool :=
  let children0 := (List.range par.numVertices).filter fun w =>
    w != 0 && ((par.bfs.getD w ⟨false, 0, 0⟩).parent == 0)
  let rows0 := children0.map fun w =>
    let rowW := dpTable.getD w []
    (List.range par.numColors).map fun β => rowW.getD β false
  Edmonds.decideMaxWeightMatching (bipartiteMatchingInstance children0.length par.numColors rows0)

/-- Executable deterministic polynomial-time decider `D_TLEC` for `TreeListEdgeCol`. -/
@[expose]
def decideTreeListEdgeCol (x : TreeListEdgeColInstance) : Bool :=
  if !tlecPreWellFormedBool x then
    false
  else
    let bfs := (bfsRun x).entries
    if !(List.range x.numVertices).all (fun v => (bfs.getD v ⟨false, 0, 0⟩).visited) then
      false
    else
      let colors := distinctColors x
      let listMask := vertexEdgeColors x colors bfs
      let par : DpPar := ⟨x.numVertices, colors.length, bfs, listMask⟩
      let dp := dpRun par
      rootDecision par dp.table

theorem tlecPreWellFormedBool_eq (x : TreeListEdgeColInstance) :
    tlecPreWellFormedBool x =
      (decide (1 ≤ x.numVertices) &&
        (x.edges.length == x.numVertices - 1) &&
        (x.edges.all fun e =>
          decide (e.u < x.numVertices) && decide (e.v < x.numVertices) && decide (e.u != e.v)) &&
        decide (x.edges.map ListColoredEdge.pairKey).Nodup) := rfl

theorem bfsStep_entries (x : TreeListEdgeColInstance) (st : BfsState) :
    (bfsStep x st).entries =
      (List.range x.numVertices).map fun v =>
        let cur := st.entries.getD v ⟨false, 0, 0⟩
        if cur.visited then cur
        else
          let edge? := x.edges.find? fun e =>
            let u := min x.numVertices e.u
            let w := min x.numVertices e.v
            (u == v && (st.entries.getD w ⟨false, 0, 0⟩).visited) ||
              (w == v && (st.entries.getD u ⟨false, 0, 0⟩).visited)
          edge?.elim ⟨false, 0, 0⟩ fun e =>
            let u := min x.numVertices e.u
            let w := min x.numVertices e.v
            let z := if u == v then w else u
            ⟨true, st.round + 1, z⟩ := rfl

theorem distinctColors_eq (x : TreeListEdgeColInstance) :
    distinctColors x =
      (x.edges.flatMap ListColoredEdge.colors).eraseDupsBy (fun a b => decide (a = b)) := rfl

theorem vertexEdgeColors_eq (x : TreeListEdgeColInstance) (colors : List ℕ)
    (bfs : List BfsEntry) :
    vertexEdgeColors x colors bfs =
      (List.range x.numVertices).map fun v =>
        if v == 0 then List.replicate colors.length false
        else
          let pv := (bfs.getD v ⟨false, 0, 0⟩).parent
          let edge? := x.edges.find? fun e =>
            let u := min x.numVertices e.u
            let w := min x.numVertices e.v
            (u == v && w == pv) || (w == v && u == pv)
          edge?.elim (List.replicate colors.length false) fun e =>
            colors.map fun c => e.colors.contains c := rfl

theorem dpStep_table (par : DpPar) (st : DpState) :
    (dpStep par st).table =
      (List.range par.numVertices).map fun v =>
        let curRow := st.table.getD v []
        if v == 0 || ((par.bfs.getD v ⟨false, 0, 0⟩).depth != st.depth - 1) then curRow
        else
          let children := (List.range par.numVertices).filter fun w =>
            w != 0 && ((par.bfs.getD w ⟨false, 0, 0⟩).parent == v)
          let r := children.length
          let maskV := par.listMask.getD v []
          (List.range par.numColors).map fun α =>
            if !(maskV.getD α false) then false
            else
              let rows := children.map fun w =>
                let rowW := st.table.getD w []
                (List.range par.numColors).map fun β => (β != α) && rowW.getD β false
              Edmonds.decideMaxWeightMatching
                (bipartiteMatchingInstance r par.numColors rows) := rfl

theorem rootDecision_eq (par : DpPar) (dpTable : List (List Bool)) :
    rootDecision par dpTable =
      let children0 := (List.range par.numVertices).filter fun w =>
        w != 0 && ((par.bfs.getD w ⟨false, 0, 0⟩).parent == 0)
      let rows0 := children0.map fun w =>
        let rowW := dpTable.getD w []
        (List.range par.numColors).map fun β => rowW.getD β false
      Edmonds.decideMaxWeightMatching
        (bipartiteMatchingInstance children0.length par.numColors rows0) := rfl

theorem decideTreeListEdgeCol_eq (x : TreeListEdgeColInstance) :
    decideTreeListEdgeCol x =
      if !tlecPreWellFormedBool x then
        false
      else
        let bfs := (bfsRun x).entries
        if !(List.range x.numVertices).all (fun v => (bfs.getD v ⟨false, 0, 0⟩).visited) then
          false
        else
          let colors := distinctColors x
          let listMask := vertexEdgeColors x colors bfs
          let par : DpPar := ⟨x.numVertices, colors.length, bfs, listMask⟩
          let dp := dpRun par
          rootDecision par dp.table := rfl

/-! ### Structural Size Invariants for Polynomial-Time Certificates -/

/-- Size invariant maintained across all BFS iterations (unconditionally on any instance `x`). -/
@[expose]
def BfsSizeInv (n i : ℕ) (st : BfsState) : Prop :=
  st.round ≤ i ∧
    st.entries.length = n ∧
    ∀ e ∈ st.entries, e.depth ≤ i ∧ e.parent ≤ n

private lemma list_getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, hi]

private lemma bfsSizeInv_init (x : TreeListEdgeColInstance) :
    BfsSizeInv x.numVertices 0 (bfsInit x) := by
  refine ⟨le_rfl, by simp [bfsInit], ?_⟩
  intro e he
  simp only [bfsInit, List.mem_map, List.mem_range] at he
  obtain ⟨_, _, rfl⟩ := he
  exact ⟨le_rfl, Nat.zero_le _⟩

private lemma bfsSizeInv_step (x : TreeListEdgeColInstance) {i : ℕ} {st : BfsState}
    (hinv : BfsSizeInv x.numVertices i st) :
    BfsSizeInv x.numVertices (i + 1) (bfsStep x st) := by
  rcases hinv with ⟨hr, _, he⟩
  refine ⟨by simp [bfsStep]; omega, by simp [bfsStep], ?_⟩
  intro entry hentry
  simp only [bfsStep, List.mem_map, List.mem_range] at hentry
  obtain ⟨v, _, rfl⟩ := hentry
  split_ifs
  · have hmem : st.entries.getD v ⟨false, 0, 0⟩ ∈ st.entries ∨
        st.entries.getD v ⟨false, 0, 0⟩ = ⟨false, 0, 0⟩ := by
      by_cases hlt : v < st.entries.length
      · left; rw [list_getD_eq_getElem_of_lt _ _ hlt]; exact List.getElem_mem hlt
      · right; simp [List.getD, hlt]
    rcases hmem with hmem | hdef
    · exact ⟨(he _ hmem).1.trans (Nat.le_succ i), (he _ hmem).2⟩
    · rw [hdef]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · cases x.edges.find? _ with
    | none => simp
    | some ed =>
      simp only [Option.elim_some]
      split_ifs
      · exact ⟨Nat.add_le_add_right hr 1, min_le_left _ _⟩
      · exact ⟨Nat.add_le_add_right hr 1, min_le_left _ _⟩

theorem bfsSizeInv_iter (x : TreeListEdgeColInstance) (i : ℕ) :
    BfsSizeInv x.numVertices i ((bfsStep x)^[i] (bfsInit x)) := by
  induction i with
  | zero => exact bfsSizeInv_init x
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact bfsSizeInv_step x ih

/-- Table dimension invariant maintained unconditionally across all DP phases. -/
@[expose]
def DpSizeInv (par : DpPar) (k : ℕ) (st : DpState) : Prop :=
  st.depth = par.numVertices - k ∧
    st.table.length = par.numVertices ∧
    ∀ v < par.numVertices, (st.table.getD v []).length = par.numColors

private lemma dpSizeInv_init (par : DpPar) : DpSizeInv par 0 (dpInit par) := by
  refine ⟨by simp [dpInit], by simp [dpInit], ?_⟩
  intro v hv
  dsimp [dpInit]
  rw [list_getD_eq_getElem_of_lt _ _ (by simp [hv]), List.getElem_replicate, List.length_replicate]

private lemma dpSizeInv_step (par : DpPar) {k : ℕ} {st : DpState} (hinv : DpSizeInv par k st) :
    DpSizeInv par (k + 1) (dpStep par st) := by
  rcases hinv with ⟨hd, _, hrow⟩
  refine ⟨by simp [dpStep, hd, Nat.sub_sub], by simp [dpStep], ?_⟩
  intro v hv
  dsimp [dpStep]
  rw [list_getD_eq_getElem_of_lt _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
  split_ifs
  · exact hrow v hv
  · simp

theorem dpSizeInv_iter (par : DpPar) (k : ℕ) :
    DpSizeInv par k ((dpStep par)^[k] (dpInit par)) := by
  induction k with
  | zero => exact dpSizeInv_init par
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact dpSizeInv_step par ih

/-! ### Semantic Invariants and Correctness of `decideTreeListEdgeCol` -/

private def BfsInv (x : TreeListEdgeColInstance) (hpos : 1 ≤ x.numVertices)
    (t : ℕ) (st : BfsState) : Prop :=
  let r : Fin x.numVertices := ⟨0, hpos⟩
  st.round = t ∧
    st.entries.length = x.numVertices ∧
    (∀ v < x.numVertices, (st.entries.getD v ⟨false, 0, 0⟩).depth ≤ t) ∧
    (∀ v < x.numVertices, (st.entries.getD v ⟨false, 0, 0⟩).parent < x.numVertices) ∧
    (∀ (v : ℕ) (hv : v < x.numVertices),
      (st.entries.getD v ⟨false, 0, 0⟩).visited = true ↔
        ∃ w : x.toSimpleGraph.Walk r ⟨v, hv⟩, w.length ≤ t) ∧
    (∀ (v : ℕ) (hv : v < x.numVertices),
      (st.entries.getD v ⟨false, 0, 0⟩).visited = true →
        (st.entries.getD v ⟨false, 0, 0⟩).depth = x.toSimpleGraph.dist r ⟨v, hv⟩) ∧
    (∀ (v : ℕ) (hv : v < x.numVertices), 0 < v →
      (st.entries.getD v ⟨false, 0, 0⟩).visited = true →
        ∃ hp : (st.entries.getD v ⟨false, 0, 0⟩).parent < x.numVertices,
          x.toSimpleGraph.Adj ⟨(st.entries.getD v ⟨false, 0, 0⟩).parent, hp⟩ ⟨v, hv⟩ ∧
            x.toSimpleGraph.dist r ⟨(st.entries.getD v ⟨false, 0, 0⟩).parent, hp⟩ + 1 =
              x.toSimpleGraph.dist r ⟨v, hv⟩)

private lemma bfsInv_init (x : TreeListEdgeColInstance) (hpos : 1 ≤ x.numVertices) :
    BfsInv x hpos 0 (bfsInit x) := by
  refine ⟨rfl, by simp [bfsInit], ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simp [bfsInit, hv]
  · intro v hv
    simpa [bfsInit, hv] using Nat.succ_le_iff.mp hpos
  · intro v hv
    dsimp [bfsInit]
    rw [list_getD_eq_getElem_of_lt _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
    dsimp only
    rw [beq_iff_eq]
    constructor
    · rintro rfl
      exact ⟨Walk.nil, Nat.le_refl 0⟩
    · rintro ⟨w, hw⟩
      have hnil : w.length = 0 := Nat.eq_zero_of_le_zero hw
      cases w with
      | nil => rfl
      | cons _ _ => simp at hnil
  · intro v hv hvis
    dsimp [bfsInit] at hvis ⊢
    rw [list_getD_eq_getElem_of_lt _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
      at hvis ⊢
    dsimp only at hvis ⊢
    rw [beq_iff_eq] at hvis
    subst hvis
    simp
  · intro v hv hvpos hvis
    dsimp [bfsInit] at hvis
    rw [list_getD_eq_getElem_of_lt _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
      at hvis
    dsimp only at hvis
    rw [beq_iff_eq] at hvis
    omega

private lemma exists_walk_of_dist_le {V : Type*} {G : SimpleGraph V} {u v : V} {t : ℕ}
    (hreach : G.Reachable u v) (hdist : G.dist u v ≤ t) :
    ∃ w : G.Walk u v, w.length ≤ t := by
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  exact ⟨w, hw ▸ hdist⟩

private lemma walk_first_edge_rev {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk b a) (hne : b ≠ a) :
    ∃ c, G.Adj c b ∧ ∃ w' : G.Walk a c, w'.length + 1 = w.length := by
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ c _ hadj rest =>
    exact ⟨c, hadj.symm, rest.reverse, by simp⟩

private lemma bfsInv_step {x : TreeListEdgeColInstance} (hpre : x.IsPreWellFormed)
    {t : ℕ} {st : BfsState} (hinv : BfsInv x hpre.1 t st) :
    BfsInv x hpre.1 (t + 1) (bfsStep x st) := by
  rcases hinv with ⟨hround, _, hdepth, hpar, hvis, hdist, hparent⟩
  have hentries : ∀ v (hv : v < x.numVertices),
      (bfsStep x st).entries.getD v ⟨false, 0, 0⟩ =
        let cur := st.entries.getD v ⟨false, 0, 0⟩
        if cur.visited then cur
        else
          let edge? := x.edges.find? fun e =>
            let u := min x.numVertices e.u
            let w := min x.numVertices e.v
            (u == v && (st.entries.getD w ⟨false, 0, 0⟩).visited) ||
              (w == v && (st.entries.getD u ⟨false, 0, 0⟩).visited)
          edge?.elim ⟨false, 0, 0⟩ fun e =>
            let u := min x.numVertices e.u
            let w := min x.numVertices e.v
            let z := if u == v then w else u
            ⟨true, t + 1, z⟩ := by
    intro v hv
    dsimp [bfsStep]
    rw [list_getD_eq_getElem_of_lt _ _ (by simp [hv]), List.getElem_map, List.getElem_range, hround]
  refine ⟨by simp [bfsStep, hround], by simp [bfsStep], ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [hentries v hv]
    dsimp only
    split_ifs with hcur
    · exact (hdepth v hv).trans (Nat.le_succ t)
    · cases x.edges.find? _ with
      | none => simp
      | some e => simp
  · intro v hv
    rw [hentries v hv]
    dsimp only
    split_ifs with hcur
    · exact hpar v hv
    · cases hfind : x.edges.find? _ with
      | none =>
        simp only [Option.elim_none]
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one hpre.1
      | some e =>
        have hed := List.mem_of_find?_eq_some hfind
        have hb := hpre.2.2.1 e hed
        simp only [Option.elim_some]
        split_ifs
        · simp only [min_eq_right hb.2.1.le]; exact hb.2.1
        · simp only [min_eq_right hb.1.le]; exact hb.1
  · intro v hv
    rw [hentries v hv]
    dsimp only
    split_ifs with hcur
    · constructor
      · intro _
        obtain ⟨w, hw⟩ := (hvis v hv).mp hcur
        exact ⟨w, hw.trans (Nat.le_succ t)⟩
      · intro _; exact hcur
    · cases hfind : x.edges.find? _ with
      | none =>
        simp only [Option.elim_none, Bool.false_eq_true, false_iff]
        rintro ⟨w, hw⟩
        have hv0 : v ≠ 0 := by
          intro hv0
          subst hv0
          exact hcur ((hvis 0 hv).mpr ⟨Walk.nil, Nat.zero_le t⟩)
        have hv_ne : (⟨v, hv⟩ : Fin x.numVertices) ≠ ⟨0, hpre.1⟩ := fun h =>
          hv0 (congrArg Fin.val h)
        obtain ⟨z, hadj, w', hw'⟩ := walk_first_edge_rev w.reverse hv_ne
        have hlen_w' : w'.length ≤ t := by
          have hrev := SimpleGraph.Walk.length_reverse w
          omega
        have hzvis : (st.entries.getD z.1 ⟨false, 0, 0⟩).visited = true :=
          (hvis z.1 z.isLt).mpr ⟨w', hlen_w'⟩
        obtain ⟨_, e, hed, hsym⟩ := (toSimpleGraph_adj_iff x).mp hadj
        have hb := hpre.2.2.1 e hed
        have hnone := List.find?_eq_none.mp hfind e hed
        rw [Sym2.eq_iff] at hsym
        simp only [min_eq_right hb.1.le, min_eq_right hb.2.1.le, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hnone
        rcases hsym with ⟨hu, hwv⟩ | ⟨hu, hwv⟩
        · exact hnone.2 hwv (by simpa [hu] using hzvis)
        · exact hnone.1 hu (by simpa [hwv] using hzvis)
      | some e =>
        simp only [Option.elim_some, true_iff]
        have hsome := List.find?_some hfind
        have hed := List.mem_of_find?_eq_some hfind
        have hb := hpre.2.2.1 e hed
        simp only [min_eq_right hb.1.le, min_eq_right hb.2.1.le, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq] at hsome
        rcases hsome with ⟨rfl, hzvis⟩ | ⟨rfl, hzvis⟩
        · obtain ⟨w, hw⟩ := (hvis e.v hb.2.1).mp hzvis
          have hadj : x.toSimpleGraph.Adj ⟨e.v, hb.2.1⟩ ⟨e.u, hv⟩ :=
            (toSimpleGraph_adj_iff x).mpr
              ⟨fun h => hb.2.2.symm (congrArg Fin.val h), e, hed, Sym2.eq_swap⟩
          exact ⟨w.append (.cons hadj .nil),
            by simpa [Walk.length_append] using Nat.add_le_add_right hw 1⟩
        · obtain ⟨w, hw⟩ := (hvis e.u hb.1).mp hzvis
          have hadj : x.toSimpleGraph.Adj ⟨e.u, hb.1⟩ ⟨e.v, hv⟩ :=
            (toSimpleGraph_adj_iff x).mpr
              ⟨fun h => hb.2.2 (congrArg Fin.val h), e, hed, rfl⟩
          exact ⟨w.append (.cons hadj .nil),
            by simpa [Walk.length_append] using Nat.add_le_add_right hw 1⟩
  · intro v hv hvis'
    rw [hentries v hv] at hvis' ⊢
    by_cases hcur : (st.entries.getD v ⟨false, 0, 0⟩).visited = true
    · simp only [hcur, ↓reduceIte] at hvis' ⊢
      exact hdist v hv hcur
    · simp only [hcur, Bool.false_eq_true, ↓reduceIte] at hvis' ⊢
      cases hfind : x.edges.find? _ with
      | none =>
        simp only [hfind, Option.elim_none] at hvis'
        simp at hvis'
      | some e =>
        simp only [Option.elim_some]
        have hsome := List.find?_some hfind
        have hed := List.mem_of_find?_eq_some hfind
        have hb := hpre.2.2.1 e hed
        simp only [min_eq_right hb.1.le, min_eq_right hb.2.1.le, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq] at hsome
        have hno : ¬ x.toSimpleGraph.dist ⟨0, hpre.1⟩ ⟨v, hv⟩ ≤ t := by
          intro hle
          rcases hsome with ⟨rfl, hzvis⟩ | ⟨rfl, hzvis⟩
          · obtain ⟨w, _⟩ := (hvis e.v hb.2.1).mp hzvis
            have hadj : x.toSimpleGraph.Adj ⟨e.v, hb.2.1⟩ ⟨e.u, hv⟩ :=
              (toSimpleGraph_adj_iff x).mpr
                ⟨fun h => hb.2.2.symm (congrArg Fin.val h), e, hed, Sym2.eq_swap⟩
            exact hcur ((hvis e.u hv).mpr
              (exists_walk_of_dist_le (w.reachable.trans hadj.reachable) hle))
          · obtain ⟨w, _⟩ := (hvis e.u hb.1).mp hzvis
            have hadj : x.toSimpleGraph.Adj ⟨e.u, hb.1⟩ ⟨e.v, hv⟩ :=
              (toSimpleGraph_adj_iff x).mpr
                ⟨fun h => hb.2.2 (congrArg Fin.val h), e, hed, rfl⟩
            exact hcur ((hvis e.v hv).mpr
              (exists_walk_of_dist_le (w.reachable.trans hadj.reachable) hle))
        have hle1 : x.toSimpleGraph.dist ⟨0, hpre.1⟩ ⟨v, hv⟩ ≤ t + 1 := by
          rcases hsome with ⟨rfl, hzvis⟩ | ⟨rfl, hzvis⟩
          · obtain ⟨w, hw⟩ := (hvis e.v hb.2.1).mp hzvis
            have hadj : x.toSimpleGraph.Adj ⟨e.v, hb.2.1⟩ ⟨e.u, hv⟩ :=
              (toSimpleGraph_adj_iff x).mpr
                ⟨fun h => hb.2.2.symm (congrArg Fin.val h), e, hed, Sym2.eq_swap⟩
            exact (x.toSimpleGraph.dist_le (w.append (.cons hadj .nil))).trans
              (by simpa [Walk.length_append] using Nat.add_le_add_right hw 1)
          · obtain ⟨w, hw⟩ := (hvis e.u hb.1).mp hzvis
            have hadj : x.toSimpleGraph.Adj ⟨e.u, hb.1⟩ ⟨e.v, hv⟩ :=
              (toSimpleGraph_adj_iff x).mpr
                ⟨fun h => hb.2.2 (congrArg Fin.val h), e, hed, rfl⟩
            exact (x.toSimpleGraph.dist_le (w.append (.cons hadj .nil))).trans
              (by simpa [Walk.length_append] using Nat.add_le_add_right hw 1)
        omega
  · intro v hv hvpos hvis'
    rw [hentries v hv] at hvis' ⊢
    by_cases hcur : (st.entries.getD v ⟨false, 0, 0⟩).visited = true
    · simp only [hcur, ↓reduceIte] at hvis' ⊢
      exact hparent v hv hvpos hcur
    · simp only [hcur, Bool.false_eq_true, ↓reduceIte] at hvis' ⊢
      have hfind_ex : ∃ e, (x.edges.find? fun e =>
          min x.numVertices e.u == v &&
              (st.entries.getD (min x.numVertices e.v) ⟨false, 0, 0⟩).visited ||
            min x.numVertices e.v == v &&
              (st.entries.getD (min x.numVertices e.u) ⟨false, 0, 0⟩).visited) = some e := by
        cases h : x.edges.find? _ with
        | none =>
          rw [h, Option.elim_none] at hvis'
          simp at hvis'
        | some e => exact ⟨e, rfl⟩
      obtain ⟨e, hfind⟩ := hfind_ex
      simp only [hfind, Option.elim_some]
      have hsome := List.find?_some hfind
      have hed := List.mem_of_find?_eq_some hfind
      have hb := hpre.2.2.1 e hed
      simp only [min_eq_right hb.1.le, min_eq_right hb.2.1.le, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq] at hsome
      have hno : ¬ x.toSimpleGraph.dist ⟨0, hpre.1⟩ ⟨v, hv⟩ ≤ t := by
        intro hle
        rcases hsome with ⟨rfl, hzvis⟩ | ⟨rfl, hzvis⟩
        · obtain ⟨w, _⟩ := (hvis e.v hb.2.1).mp hzvis
          have hadj : x.toSimpleGraph.Adj ⟨e.v, hb.2.1⟩ ⟨e.u, hv⟩ :=
            (toSimpleGraph_adj_iff x).mpr
              ⟨fun h => hb.2.2.symm (congrArg Fin.val h), e, hed, Sym2.eq_swap⟩
          exact hcur ((hvis e.u hv).mpr
            (exists_walk_of_dist_le (w.reachable.trans hadj.reachable) hle))
        · obtain ⟨w, _⟩ := (hvis e.u hb.1).mp hzvis
          have hadj : x.toSimpleGraph.Adj ⟨e.u, hb.1⟩ ⟨e.v, hv⟩ :=
            (toSimpleGraph_adj_iff x).mpr
              ⟨fun h => hb.2.2 (congrArg Fin.val h), e, hed, rfl⟩
          exact hcur ((hvis e.v hv).mpr
            (exists_walk_of_dist_le (w.reachable.trans hadj.reachable) hle))
      rcases hsome with ⟨rfl, hzvis⟩ | ⟨rfl, hzvis⟩
      · simp only [min_eq_right hv.le, min_eq_right hb.2.1.le, beq_self_eq_true, ↓reduceIte]
        have hadj : x.toSimpleGraph.Adj ⟨e.v, hb.2.1⟩ ⟨e.u, hv⟩ :=
          (toSimpleGraph_adj_iff x).mpr
            ⟨fun h => hb.2.2.symm (congrArg Fin.val h), e, hed, Sym2.eq_swap⟩
        obtain ⟨w, hw⟩ := (hvis e.v hb.2.1).mp hzvis
        have hdz : x.toSimpleGraph.dist ⟨0, hpre.1⟩ ⟨e.v, hb.2.1⟩ ≤ t :=
          (x.toSimpleGraph.dist_le w).trans hw
        obtain ⟨wmin, hwmin⟩ := w.reachable.exists_walk_length_eq_dist
        have hdv : x.toSimpleGraph.dist ⟨0, hpre.1⟩ ⟨e.u, hv⟩ ≤
            x.toSimpleGraph.dist ⟨0, hpre.1⟩ ⟨e.v, hb.2.1⟩ + 1 := by
          simpa [Walk.length_append, hwmin] using
            x.toSimpleGraph.dist_le (wmin.append (.cons hadj .nil))
        refine ⟨hb.2.1, hadj, ?_⟩
        omega
      · have hne : (e.u == e.v) = false := beq_false_of_ne hb.2.2
        simp only [min_eq_right hb.1.le, hne, Bool.false_eq_true, ↓reduceIte]
        have hadj : x.toSimpleGraph.Adj ⟨e.u, hb.1⟩ ⟨e.v, hv⟩ :=
          (toSimpleGraph_adj_iff x).mpr
            ⟨fun h => hb.2.2 (congrArg Fin.val h), e, hed, rfl⟩
        obtain ⟨w, hw⟩ := (hvis e.u hb.1).mp hzvis
        have hdz : x.toSimpleGraph.dist ⟨0, hpre.1⟩ ⟨e.u, hb.1⟩ ≤ t :=
          (x.toSimpleGraph.dist_le w).trans hw
        obtain ⟨wmin, hwmin⟩ := w.reachable.exists_walk_length_eq_dist
        have hdv : x.toSimpleGraph.dist ⟨0, hpre.1⟩ ⟨e.v, hv⟩ ≤
            x.toSimpleGraph.dist ⟨0, hpre.1⟩ ⟨e.u, hb.1⟩ + 1 := by
          simpa [Walk.length_append, hwmin] using
            x.toSimpleGraph.dist_le (wmin.append (.cons hadj .nil))
        refine ⟨hb.1, hadj, ?_⟩
        omega

private lemma bfsRun_inv {x : TreeListEdgeColInstance} (hpre : x.IsPreWellFormed) :
    BfsInv x hpre.1 x.numVertices (bfsRun x) := by
  have hiter : ∀ k, BfsInv x hpre.1 k ((bfsStep x)^[k] (bfsInit x)) := by
    intro k
    induction k with
    | zero => exact bfsInv_init x hpre.1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact bfsInv_step hpre ih
  exact hiter x.numVertices

private lemma bfsRun_all_visited_iff {x : TreeListEdgeColInstance} (hpre : x.IsPreWellFormed) :
    (List.range x.numVertices).all
      (fun v => ((bfsRun x).entries.getD v ⟨false, 0, 0⟩).visited) = true ↔
      x.IsWellFormed := by
  have hinv := bfsRun_inv hpre
  rcases hinv with ⟨_, _, _, _, hvis, _, _⟩
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro hall
    refine ⟨hpre, ?_⟩
    have : Nonempty (Fin x.numVertices) := ⟨⟨0, hpre.1⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨wa, _⟩ := (hvis a.1 a.isLt).mp (hall a.1 a.isLt)
    obtain ⟨wb, _⟩ := (hvis b.1 b.isLt).mp (hall b.1 b.isLt)
    exact (wa.reverse.append wb).reachable
  · rintro ⟨_, hconn⟩ v hv
    obtain ⟨p, hp⟩ := hconn.exists_isPath ⟨0, hpre.1⟩ ⟨v, hv⟩
    have hlen : p.length ≤ x.numVertices := by
      have hlt : p.length < Fintype.card (Fin x.numVertices) := hp.length_lt
      rw [Fintype.card_fin] at hlt
      exact hlt.le
    exact (hvis v hv).mpr ⟨p, hlen⟩

private lemma bfsRun_isChild_iff {x : TreeListEdgeColInstance} (hwell : x.IsWellFormed)
    (hG : x.toSimpleGraph.IsTree) (u w : Fin x.numVertices) :
    (w.1 != 0 && ((bfsRun x).entries.getD w.1 ⟨false, 0, 0⟩).parent == u.1) = true ↔
      hG.IsChild ⟨0, hwell.1.1⟩ u w := by
  have hinv := bfsRun_inv hwell.1
  rcases hinv with ⟨_, _, _, _, _, _, hparent⟩
  have hvis_w : ((bfsRun x).entries.getD w.1 ⟨false, 0, 0⟩).visited = true := by
    have := (bfsRun_all_visited_iff hwell.1).mpr hwell
    simp only [List.all_eq_true, List.mem_range] at this
    exact this w.1 w.isLt
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨hw0, hpu⟩
    have hwpos : 0 < w.1 := Nat.pos_of_ne_zero hw0
    obtain ⟨hp, hadj, hdist⟩ := hparent w.1 w.isLt hwpos hvis_w
    have hpeq : (⟨((bfsRun x).entries.getD w.1 ⟨false, 0, 0⟩).parent, hp⟩ :
        Fin x.numVertices) = u := Fin.ext hpu
    rw [hpeq] at hadj hdist
    exact hG.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, hdist.symm⟩
  · intro hch
    have hw0 : w.1 ≠ 0 := fun h => hch.ne_root (Fin.ext h)
    have hwpos : 0 < w.1 := Nat.pos_of_ne_zero hw0
    obtain ⟨hp, hadj, hdist⟩ := hparent w.1 w.isLt hwpos hvis_w
    let p : Fin x.numVertices := ⟨((bfsRun x).entries.getD w.1 ⟨false, 0, 0⟩).parent, hp⟩
    have hpch : hG.IsChild ⟨0, hwell.1.1⟩ p w :=
      hG.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, hdist.symm⟩
    have hp1 := hG.isAncestor_treeParent_of_isChild hpch
    have hp2 := hG.isAncestor_treeParent_of_isChild hch
    exact ⟨hw0, congrArg Fin.val (hp1.symm.trans hp2)⟩

private lemma distinctColors_nodup (x : TreeListEdgeColInstance) : (distinctColors x).Nodup := by
  unfold distinctColors
  exact List.nodup_eraseDupsBy_eq _

private lemma mem_distinctColors_iff (x : TreeListEdgeColInstance) (c : ℕ) :
    c ∈ distinctColors x ↔ ∃ e ∈ x.edges, c ∈ e.colors := by
  unfold distinctColors
  rw [List.mem_eraseDupsBy_eq, List.mem_flatMap]

private lemma vertexEdgeColors_getD (x : TreeListEdgeColInstance) (colors : List ℕ)
    (bfs : List BfsEntry) {v : ℕ} (hv : v < x.numVertices) :
    (vertexEdgeColors x colors bfs).getD v [] =
      if v == 0 then List.replicate colors.length false
      else
        let pv := (bfs.getD v ⟨false, 0, 0⟩).parent
        let edge? := x.edges.find? fun e =>
          let u := min x.numVertices e.u
          let w := min x.numVertices e.v
          (u == v && w == pv) || (w == v && u == pv)
        edge?.elim (List.replicate colors.length false) fun e =>
          colors.map fun c => e.colors.contains c := by
  unfold vertexEdgeColors
  rw [list_getD_eq_getElem_of_lt _ [] (by simp [hv]), List.getElem_map, List.getElem_range]

private lemma vertexEdgeColors_spec {x : TreeListEdgeColInstance} (hwell : x.IsWellFormed)
    (hG : x.toSimpleGraph.IsTree) {v : Fin x.numVertices} (hv : v ≠ ⟨0, hwell.1.1⟩)
    {α : ℕ} (hα : α < (distinctColors x).length) :
    ((vertexEdgeColors x (distinctColors x) (bfsRun x).entries).getD v.1 []).getD α false =
      true ↔
      (distinctColors x).getD α 0 ∈ x.toEdgeColors (parentEdge hG ⟨0, hwell.1.1⟩ v hv) := by
  have hinv := bfsRun_inv hwell.1
  rcases hinv with ⟨_, _, _, _, _, _, hparent⟩
  have hvis_v : ((bfsRun x).entries.getD v.1 ⟨false, 0, 0⟩).visited = true := by
    have := (bfsRun_all_visited_iff hwell.1).mpr hwell
    simp only [List.all_eq_true, List.mem_range] at this
    exact this v.1 v.isLt
  have hvpos : 0 < v.1 := Nat.pos_of_ne_zero (fun h => hv (Fin.ext h))
  obtain ⟨hp, hadj, hdist⟩ := hparent v.1 v.isLt hvpos hvis_v
  let p : Fin x.numVertices := ⟨((bfsRun x).entries.getD v.1 ⟨false, 0, 0⟩).parent, hp⟩
  have hpch : hG.IsChild ⟨0, hwell.1.1⟩ p v :=
    hG.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, hdist.symm⟩
  have hpe : parentEdge hG ⟨0, hwell.1.1⟩ v hv = ⟨s(p, v), hadj⟩ :=
    parentEdge_eq_of_isChild hG ⟨0, hwell.1.1⟩ hpch
  rw [vertexEdgeColors_getD x (distinctColors x) (bfsRun x).entries v.isLt]
  have hv0 : (v.1 == 0) = false := by simp [Nat.ne_of_gt hvpos]
  dsimp only
  rw [hv0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨_, ed, hed, hsym⟩ := (toSimpleGraph_adj_iff x).mp hadj
  have hfind_ex : ∃ e ∈ x.edges,
      ((min x.numVertices e.u == v.1 && min x.numVertices e.v == p.1) ||
        (min x.numVertices e.v == v.1 && min x.numVertices e.u == p.1)) = true := by
    refine ⟨ed, hed, ?_⟩
    have hb := hwell.1.2.2.1 ed hed
    rw [Sym2.eq_iff] at hsym
    simp only [min_eq_right hb.1.le, min_eq_right hb.2.1.le, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq]
    rcases hsym with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact Or.inr ⟨hw, hu⟩
    · exact Or.inl ⟨hu, hw⟩
  cases hfind : x.edges.find? _ with
  | none =>
    exfalso
    obtain ⟨ed', hed', htrue⟩ := hfind_ex
    dsimp only [p] at htrue
    have hnone := List.find?_eq_none.mp hfind ed' hed'
    exact hnone htrue
  | some e =>
    have hed_e := List.mem_of_find?_eq_some hfind
    have hsome := List.find?_some hfind
    have hbe := hwell.1.2.2.1 e hed_e
    simp only [min_eq_right hbe.1.le, min_eq_right hbe.2.1.le, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq] at hsome
    have hsym_e : s(e.u, e.v) = s(p.1, v.1) := by
      rw [Sym2.eq_iff]
      rcases hsome with ⟨hu, hv_⟩ | ⟨hv_, hu⟩
      · exact Or.inr ⟨hu, hv_⟩
      · exact Or.inl ⟨hu, hv_⟩
    have hcol : x.toEdgeColors (parentEdge hG ⟨0, hwell.1.1⟩ v hv) = e.colors.toFinset := by
      rw [hpe]
      exact toEdgeColors_eq_of_mem hwell.1.2.2.2 hed_e hadj hsym_e
    rw [Option.elim_some, list_getD_eq_getElem_of_lt _ false (by simp [hα]),
      List.getElem_map, hcol, List.mem_toFinset, list_getD_eq_getElem_of_lt _ 0 hα]
    simp

private lemma feasibleColors_subset_distinctColors {x : TreeListEdgeColInstance}
    (hwell : x.IsWellFormed) (hG : x.toSimpleGraph.IsTree) {v : Fin x.numVertices}
    (hv : v ≠ ⟨0, hwell.1.1⟩) {c : ℕ}
    (hc : c ∈ feasibleColors hG ⟨0, hwell.1.1⟩ x.toEdgeColors v) :
    c ∈ distinctColors x := by
  have hsub := feasibleColors_subset_list hG ⟨0, hwell.1.1⟩ x.toEdgeColors hv hc
  rw [TreeListEdgeColInstance.toEdgeColors_apply] at hsub
  cases hfind : x.edges.find?
      (fun ed => Sym2.map Fin.val (parentEdge hG ⟨0, hwell.1.1⟩ v hv).1 == s(ed.u, ed.v)) with
  | none =>
    rw [hfind, Option.elim_none] at hsub
    simp at hsub
  | some ed =>
    have hed := List.mem_of_find?_eq_some hfind
    rw [hfind, Option.elim_some, List.mem_toFinset] at hsub
    exact (mem_distinctColors_iff x c).mpr ⟨ed, hed, hsub⟩

private lemma dpRun_correct {x : TreeListEdgeColInstance} (hwell : x.IsWellFormed)
    (hG : x.toSimpleGraph.IsTree) (k : ℕ) (hk : k ≤ x.numVertices - 1) :
    let colors := distinctColors x
    let bfs := (bfsRun x).entries
    let par : DpPar := ⟨x.numVertices, colors.length, bfs, vertexEdgeColors x colors bfs⟩
    let st := (dpStep par)^[k] (dpInit par)
    ∀ (v : Fin x.numVertices) (_ : v ≠ ⟨0, hwell.1.1⟩),
      st.depth ≤ x.toSimpleGraph.dist ⟨0, hwell.1.1⟩ v →
      ∀ (α : ℕ) (_ : α < colors.length),
        (st.table.getD v.1 []).getD α false = true ↔
          colors.getD α 0 ∈ feasibleColors hG ⟨0, hwell.1.1⟩ x.toEdgeColors v := by
  have hbfs_inv := bfsRun_inv hwell.1
  rcases hbfs_inv with ⟨_, _, _, _, _, hdist_bfs, _⟩
  have hvis_all : ∀ v < x.numVertices,
      ((bfsRun x).entries.getD v ⟨false, 0, 0⟩).visited = true := by
    have := (bfsRun_all_visited_iff hwell.1).mpr hwell
    simpa [List.all_eq_true, List.mem_range] using this
  dsimp only
  let colors := distinctColors x
  let bfs := (bfsRun x).entries
  let par : DpPar := ⟨x.numVertices, colors.length, bfs, vertexEdgeColors x colors bfs⟩
  change ∀ (v : Fin x.numVertices) (_ : v ≠ ⟨0, hwell.1.1⟩),
    ((dpStep par)^[k] (dpInit par)).depth ≤ x.toSimpleGraph.dist ⟨0, hwell.1.1⟩ v →
    ∀ (α : ℕ) (_ : α < colors.length),
      (((dpStep par)^[k] (dpInit par)).table.getD v.1 []).getD α false = true ↔
        colors.getD α 0 ∈ feasibleColors hG ⟨0, hwell.1.1⟩ x.toEdgeColors v
  induction k with
  | zero =>
    intro v _ hle
    have hlt : x.toSimpleGraph.dist ⟨0, hwell.1.1⟩ v < x.numVertices := by
      rw [← hG.uniquePath_length_eq_dist]
      simpa using (hG.uniquePath_isPath ⟨0, hwell.1.1⟩ v).length_lt
    have hd : ((dpStep par)^[0] (dpInit par)).depth = x.numVertices := by
      simp [dpInit, par]
    omega
  | succ k ih =>
    intro v hv hle α hα
    let st := (dpStep par)^[k] (dpInit par)
    have hsz_k := dpSizeInv_iter par k
    have hsz_next := dpSizeInv_iter par (k + 1)
    have hdk : st.depth = x.numVertices - k := hsz_k.1
    have hdn : (dpStep par st).depth = x.numVertices - (k + 1) := by
      simpa [st, Function.iterate_succ_apply'] using hsz_next.1
    rw [Function.iterate_succ_apply'] at hle ⊢
    change ((dpStep par st).table.getD v.1 []).getD α false = true ↔ _
    change (dpStep par st).depth ≤ x.toSimpleGraph.dist ⟨0, hwell.1.1⟩ v at hle
    have hdv_bfs : (bfs.getD v.1 ⟨false, 0, 0⟩).depth = x.toSimpleGraph.dist ⟨0, hwell.1.1⟩ v :=
      hdist_bfs v.1 v.isLt (hvis_all v.1 v.isLt)
    have hv0 : (v.1 == 0) = false := by
      simp [show v.1 ≠ 0 from fun h => hv (Fin.ext h)]
    have hstep_val : ((dpStep par st).table.getD v.1 []).getD α false =
        if (bfs.getD v.1 ⟨false, 0, 0⟩).depth != st.depth - 1 then
          (st.table.getD v.1 []).getD α false
        else
          let children := (List.range x.numVertices).filter fun w =>
            w != 0 && ((bfs.getD w ⟨false, 0, 0⟩).parent == v.1)
          let maskV := (vertexEdgeColors x colors bfs).getD v.1 []
          if !(maskV.getD α false) then false
          else
            let rows := children.map fun w =>
              let rowW := st.table.getD w []
              (List.range colors.length).map fun β => (β != α) && rowW.getD β false
            Edmonds.decideMaxWeightMatching
              (bipartiteMatchingInstance children.length colors.length rows) := by
      dsimp [dpStep, par]
      rw [list_getD_eq_getElem_of_lt _ [] (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      rw [hv0]
      simp only [Bool.false_or]
      by_cases hne : ((bfs.getD v.1 ⟨false, 0, 0⟩).depth != st.depth - 1) = true
      · simp only [hne, ↓reduceIte]
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [list_getD_eq_getElem_of_lt _ false (by simp [hα]), List.getElem_map, List.getElem_range]
    rw [hstep_val]
    have hd_sub : st.depth - 1 = x.numVertices - (k + 1) := by rw [hdk]; omega
    by_cases hdeq : x.toSimpleGraph.dist ⟨0, hwell.1.1⟩ v = st.depth - 1
    · have hcond : ((bfs.getD v.1 ⟨false, 0, 0⟩).depth != st.depth - 1) = false := by
        rw [hdv_bfs]
        simp [hdeq]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rw [mem_feasibleColors_iff hG ⟨0, hwell.1.1⟩ x.toEdgeColors hv]
      have hmask : ((vertexEdgeColors x colors bfs).getD v.1 []).getD α false = true ↔
          colors.getD α 0 ∈ x.toEdgeColors (parentEdge hG ⟨0, hwell.1.1⟩ v hv) :=
        vertexEdgeColors_spec hwell hG hv hα
      by_cases hmask_b : ((vertexEdgeColors x colors bfs).getD v.1 []).getD α false = true
      · simp only [hmask_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Edmonds.decideMaxWeightMatching_eq_true_iff, bipartiteMatchingInstance_mem_iff]
        have hαL := hmask.mp hmask_b
        simp only [hαL, true_and]
        let children := (List.range x.numVertices).filter fun w =>
          w != 0 && ((bfs.getD w ⟨false, 0, 0⟩).parent == v.1)
        have hch_mem : ∀ w, w ∈ children ↔
            ∃ hw : w < x.numVertices, hG.IsChild ⟨0, hwell.1.1⟩ v ⟨w, hw⟩ := by
          intro w
          simp only [children, List.mem_filter, List.mem_range]
          constructor
          · rintro ⟨hwlt, htest⟩
            exact ⟨hwlt, (bfsRun_isChild_iff hwell hG v ⟨w, hwlt⟩).mp htest⟩
          · rintro ⟨hwlt, hch⟩
            exact ⟨hwlt, (bfsRun_isChild_iff hwell hG v ⟨w, hwlt⟩).mpr hch⟩
        have hch_nodup : children.Nodup := List.nodup_range.filter _
        have hchild_ih : ∀ w (hw : w < x.numVertices) (hch : hG.IsChild ⟨0, hwell.1.1⟩ v ⟨w, hw⟩)
            (β : ℕ) (hβ : β < colors.length),
            (st.table.getD w []).getD β false = true ↔
              colors.getD β 0 ∈ feasibleColors hG ⟨0, hwell.1.1⟩ x.toEdgeColors ⟨w, hw⟩ := by
          intro w hw hch β hβ
          have hdw : x.toSimpleGraph.dist ⟨0, hwell.1.1⟩ ⟨w, hw⟩ =
              x.toSimpleGraph.dist ⟨0, hwell.1.1⟩ v + 1 :=
            (hG.isChild_iff_adj_and_dist_eq.mp hch).2
          have hdst : st.depth ≤ x.toSimpleGraph.dist ⟨0, hwell.1.1⟩ ⟨w, hw⟩ := by
            have hk_pos : 1 ≤ st.depth := by rw [hdk]; omega
            omega
          exact ih (Nat.le_of_succ_le hk) ⟨w, hw⟩ hch.ne_root hdst β hβ
        have hrows_spec : ∀ (j : Fin children.length) (β : Fin colors.length),
            let w := children[j]
            let rows := children.map fun w =>
              let rowW := st.table.getD w []
              (List.range colors.length).map fun β => (β != α) && rowW.getD β false
            (rows.getD j.1 []).getD β.1 false = true ↔
              β.1 ≠ α ∧
                colors.getD β.1 0 ∈
                  feasibleColors hG ⟨0, hwell.1.1⟩ x.toEdgeColors
                    ⟨w, (hch_mem w).mp (List.getElem_mem j.isLt) |>.1⟩ := by
          intro j β
          have hjmem := List.getElem_mem j.isLt
          obtain ⟨hwlt, hch⟩ := (hch_mem children[j]).mp hjmem
          dsimp only
          rw [list_getD_eq_getElem_of_lt _ [] (by simp [j.isLt]), List.getElem_map,
            list_getD_eq_getElem_of_lt _ false (by simp [β.isLt]), List.getElem_map,
            List.getElem_range, Bool.and_eq_true, bne_iff_ne]
          exact and_congr_right fun _ => hchild_ih children[j.1] hwlt hch β.1 β.isLt
        constructor
        · rintro ⟨μ, hμinj, hμtrue⟩
          let g : hG.children ⟨0, hwell.1.1⟩ v → Fin children.length := fun w =>
            ⟨children.idxOf w.1.1,
              List.idxOf_lt_length_iff.mpr ((hch_mem w.1.1).mpr ⟨w.1.isLt, w.2⟩)⟩
          have hg_inj : Function.Injective g := by
            intro w₁ w₂ heq
            have hidx : children.idxOf w₁.1.1 = children.idxOf w₂.1.1 :=
              congrArg Fin.val heq
            have hw1m := (hch_mem w₁.1.1).mpr ⟨w₁.1.isLt, w₁.2⟩
            have hw2m := (hch_mem w₂.1.1).mpr ⟨w₂.1.isLt, w₂.2⟩
            have h1lt : children.idxOf w₁.1.1 < children.length :=
              List.idxOf_lt_length_iff.mpr hw1m
            have h2lt : children.idxOf w₂.1.1 < children.length :=
              List.idxOf_lt_length_iff.mpr hw2m
            have hval : w₁.1.1 = w₂.1.1 := by
              calc w₁.1.1 = children[children.idxOf w₁.1.1]'h1lt := (List.getElem_idxOf h1lt).symm
                _ = children[children.idxOf w₂.1.1]'h2lt := by simp [hidx]
                _ = w₂.1.1 := List.getElem_idxOf h2lt
            exact Subtype.ext (Fin.ext hval)
          refine ⟨fun w => colors.getD (μ (g w)).1 0, ?_, ?_⟩
          · intro w₁ w₂ heq
            dsimp only at heq
            have hcol_eq : colors[(μ (g w₁)).1]'(μ (g w₁)).isLt =
                colors[(μ (g w₂)).1]'(μ (g w₂)).isLt := by
              rw [list_getD_eq_getElem_of_lt _ 0 (μ (g w₁)).isLt,
                list_getD_eq_getElem_of_lt _ 0 (μ (g w₂)).isLt] at heq
              exact heq
            have hidx_eq : (μ (g w₁)).1 = (μ (g w₂)).1 :=
              (distinctColors_nodup x).getElem_inj_iff.mp hcol_eq
            exact hg_inj (hμinj (Fin.ext hidx_eq))
          · intro w
            have hspec := (hrows_spec (g w) (μ (g w))).mp (hμtrue (g w))
            have hget : children[(g w).1] = w.1.1 :=
              List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
                ((hch_mem w.1.1).mpr ⟨w.1.isLt, w.2⟩))
            have hw_eq : (⟨children[(g w).1],
                ((hch_mem children[(g w).1]).mp (List.getElem_mem (g w).isLt)).1⟩ :
                Fin x.numVertices) = w.1 := Fin.ext hget
            have hm : colors.getD (μ (g w)).1 0 ∈
                feasibleColors hG ⟨0, hwell.1.1⟩ x.toEdgeColors w.1 := by
              rw [← hw_eq]; exact hspec.2
            refine ⟨hm, ?_⟩
            intro heq
            dsimp only at heq
            have hcol_eq : colors[(μ (g w)).1]'(μ (g w)).isLt = colors[α]'hα := by
              rw [list_getD_eq_getElem_of_lt _ 0 (μ (g w)).isLt,
                list_getD_eq_getElem_of_lt _ 0 hα] at heq
              exact heq
            exact hspec.1 ((distinctColors_nodup x).getElem_inj_iff.mp hcol_eq)
        · rintro ⟨μ, hμinj, hμmem⟩
          have hch_idx : ∀ j : Fin children.length, ∃ β : Fin colors.length,
              colors.getD β.1 0 = μ ⟨⟨children[j.1],
                ((hch_mem children[j.1]).mp (List.getElem_mem j.isLt)).1⟩,
                ((hch_mem children[j.1]).mp (List.getElem_mem j.isLt)).2⟩ := by
            intro j
            let wv : Fin x.numVertices :=
              ⟨children[j.1], ((hch_mem children[j.1]).mp (List.getElem_mem j.isLt)).1⟩
            have hwch : hG.IsChild ⟨0, hwell.1.1⟩ v wv :=
              ((hch_mem children[j.1]).mp (List.getElem_mem j.isLt)).2
            have hmem_c : μ ⟨wv, hwch⟩ ∈ distinctColors x :=
              feasibleColors_subset_distinctColors hwell hG hwch.ne_root (hμmem ⟨wv, hwch⟩).1
            obtain ⟨β, hβlt, hβeq⟩ := List.mem_iff_getElem.mp hmem_c
            refine ⟨⟨β, hβlt⟩, ?_⟩
            rw [list_getD_eq_getElem_of_lt _ 0 hβlt]
            exact hβeq
          choose betaOf hbetaOf using hch_idx
          refine ⟨betaOf, ?_, ?_⟩
          · intro j₁ j₂ heq
            have h1 := hbetaOf j₁
            have h2 := hbetaOf j₂
            rw [heq, h2] at h1
            have hw_eq := hμinj h1.symm
            have hval : children[j₁.1] = children[j₂.1] :=
              congrArg (fun z : hG.children ⟨0, hwell.1.1⟩ v => z.1.1) hw_eq
            exact Fin.ext (hch_nodup.getElem_inj_iff.mp hval)
          · intro j
            apply (hrows_spec j (betaOf j)).mpr
            let wv : Fin x.numVertices :=
              ⟨children[j.1], ((hch_mem children[j.1]).mp (List.getElem_mem j.isLt)).1⟩
            have hwch : hG.IsChild ⟨0, hwell.1.1⟩ v wv :=
              ((hch_mem children[j.1]).mp (List.getElem_mem j.isLt)).2
            have hm := hμmem ⟨wv, hwch⟩
            refine ⟨?_, ?_⟩
            · intro hβα
              apply hm.2
              rw [← hbetaOf j, hβα]
            · rw [hbetaOf j]
              exact hm.1
      · have hnotL :
            colors.getD α 0 ∉ x.toEdgeColors (parentEdge hG ⟨0, hwell.1.1⟩ v hv) := by
          intro hmem
          exact hmask_b (hmask.mpr hmem)
        simp only [hmask_b, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨hL, _⟩
        exact hnotL hL
    · have hdst_k : st.depth ≤ x.toSimpleGraph.dist ⟨0, hwell.1.1⟩ v := by
        rw [hdk]
        rw [hdn] at hle
        rw [hdk] at hdeq
        omega
      have hcond : ((bfs.getD v.1 ⟨false, 0, 0⟩).depth != st.depth - 1) = true := by
        rw [hdv_bfs]
        simp [hdeq]
      simp only [hcond, ↓reduceIte]
      exact ih (Nat.le_of_succ_le hk) v hv hdst_k α hα

/-- Exact decision theorem: `decideTreeListEdgeCol x = true ↔ x ∈ TreeListEdgeCol`. -/
theorem decideTreeListEdgeCol_eq_true_iff (x : TreeListEdgeColInstance) :
    decideTreeListEdgeCol x = true ↔ x ∈ TreeListEdgeCol := by
  unfold decideTreeListEdgeCol
  by_cases hpre : tlecPreWellFormedBool x = true
  · have hpre' : x.IsPreWellFormed := (tlecPreWellFormedBool_iff x).mp hpre
    simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hvis : (List.range x.numVertices).all
        (fun v => ((bfsRun x).entries.getD v ⟨false, 0, 0⟩).visited) = true
    · have hwell : x.IsWellFormed := (bfsRun_all_visited_iff hpre').mp hvis
      have hG : x.toSimpleGraph.IsTree := (x.isWellFormed_iff_isTree hpre').2.mp hwell
      simp only [hvis, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [mem_treeListEdgeCol_iff]
      simp only [hwell, true_and]
      let colors := distinctColors x
      let bfs := (bfsRun x).entries
      let par : DpPar := ⟨x.numVertices, colors.length, bfs, vertexEdgeColors x colors bfs⟩
      let dp := dpRun par
      have hdp_sz : DpSizeInv par (x.numVertices - 1) dp :=
        dpSizeInv_iter par (x.numVertices - 1)
      have hdp_corr : ∀ (v : Fin x.numVertices) (hv : v ≠ ⟨0, hwell.1.1⟩)
          (α : ℕ) (hα : α < colors.length),
          (dp.table.getD v.1 []).getD α false = true ↔
            colors.getD α 0 ∈ feasibleColors hG ⟨0, hwell.1.1⟩ x.toEdgeColors v := by
        intro v hv α hα
        have hdepth_le : dp.depth ≤ x.toSimpleGraph.dist ⟨0, hwell.1.1⟩ v := by
          have hd_eq : dp.depth = 1 := by
            have h1 := hdp_sz.1
            have h2 := hwell.1.1
            dsimp [par] at h1
            omega
          have hpos : 0 < x.toSimpleGraph.dist ⟨0, hwell.1.1⟩ v :=
            hG.connected.pos_dist_of_ne (fun h => hv h.symm)
          omega
        exact dpRun_correct hwell hG (x.numVertices - 1) le_rfl v hv hdepth_le α hα
      unfold rootDecision
      rw [Edmonds.decideMaxWeightMatching_eq_true_iff, bipartiteMatchingInstance_mem_iff,
        isListEdgeColorable_iff_exists_injective hG ⟨0, hwell.1.1⟩ x.toEdgeColors]
      let children0 := (List.range x.numVertices).filter fun w =>
        w != 0 && ((bfs.getD w ⟨false, 0, 0⟩).parent == 0)
      have hch_mem : ∀ w, w ∈ children0 ↔
          ∃ hw : w < x.numVertices, hG.IsChild ⟨0, hwell.1.1⟩ ⟨0, hwell.1.1⟩ ⟨w, hw⟩ := by
        intro w
        simp only [children0, List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨hwlt, htest⟩
          exact ⟨hwlt, (bfsRun_isChild_iff hwell hG ⟨0, hwell.1.1⟩ ⟨w, hwlt⟩).mp htest⟩
        · rintro ⟨hwlt, hch⟩
          exact ⟨hwlt, (bfsRun_isChild_iff hwell hG ⟨0, hwell.1.1⟩ ⟨w, hwlt⟩).mpr hch⟩
      have hch_nodup : children0.Nodup := List.nodup_range.filter _
      have hrows_spec : ∀ (j : Fin children0.length) (β : Fin colors.length),
          let w := children0[j]
          let rows0 := children0.map fun w =>
            let rowW := dp.table.getD w []
            (List.range colors.length).map fun β => rowW.getD β false
          (rows0.getD j.1 []).getD β.1 false = true ↔
            colors.getD β.1 0 ∈
              feasibleColors hG ⟨0, hwell.1.1⟩ x.toEdgeColors
                ⟨w, (hch_mem w).mp (List.getElem_mem j.isLt) |>.1⟩ := by
        intro j β
        have hjmem := List.getElem_mem j.isLt
        obtain ⟨hwlt, hch⟩ := (hch_mem children0[j]).mp hjmem
        dsimp only
        rw [list_getD_eq_getElem_of_lt _ [] (by simp [j.isLt]), List.getElem_map,
          list_getD_eq_getElem_of_lt _ false (by simp [β.isLt]), List.getElem_map,
          List.getElem_range]
        exact hdp_corr ⟨children0[j], hwlt⟩ hch.ne_root β.1 β.isLt
      constructor
      · rintro ⟨μ, hμinj, hμtrue⟩
        let g : hG.children ⟨0, hwell.1.1⟩ ⟨0, hwell.1.1⟩ → Fin children0.length := fun w =>
          ⟨children0.idxOf w.1.1,
            List.idxOf_lt_length_iff.mpr ((hch_mem w.1.1).mpr ⟨w.1.isLt, w.2⟩)⟩
        have hg_inj : Function.Injective g := by
          intro w₁ w₂ heq
          have hidx : children0.idxOf w₁.1.1 = children0.idxOf w₂.1.1 := congrArg Fin.val heq
          have hw1m := (hch_mem w₁.1.1).mpr ⟨w₁.1.isLt, w₁.2⟩
          have hw2m := (hch_mem w₂.1.1).mpr ⟨w₂.1.isLt, w₂.2⟩
          have h1lt : children0.idxOf w₁.1.1 < children0.length := List.idxOf_lt_length_iff.mpr hw1m
          have h2lt : children0.idxOf w₂.1.1 < children0.length := List.idxOf_lt_length_iff.mpr hw2m
          have hval : w₁.1.1 = w₂.1.1 := by
            calc w₁.1.1 = children0[children0.idxOf w₁.1.1]'h1lt := (List.getElem_idxOf h1lt).symm
              _ = children0[children0.idxOf w₂.1.1]'h2lt := by simp [hidx]
              _ = w₂.1.1 := List.getElem_idxOf h2lt
          exact Subtype.ext (Fin.ext hval)
        refine ⟨fun w => colors.getD (μ (g w)).1 0, ?_, ?_⟩
        · intro w₁ w₂ heq
          dsimp only at heq
          have hcol_eq : colors[(μ (g w₁)).1]'(μ (g w₁)).isLt =
              colors[(μ (g w₂)).1]'(μ (g w₂)).isLt := by
            rw [list_getD_eq_getElem_of_lt _ 0 (μ (g w₁)).isLt,
              list_getD_eq_getElem_of_lt _ 0 (μ (g w₂)).isLt] at heq
            exact heq
          have hidx_eq : (μ (g w₁)).1 = (μ (g w₂)).1 :=
            (distinctColors_nodup x).getElem_inj_iff.mp hcol_eq
          exact hg_inj (hμinj (Fin.ext hidx_eq))
        · intro w
          have hspec := (hrows_spec (g w) (μ (g w))).mp (hμtrue (g w))
          have hget : children0[(g w).1] = w.1.1 :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
              ((hch_mem w.1.1).mpr ⟨w.1.isLt, w.2⟩))
          have hw_eq : (⟨children0[(g w).1],
              ((hch_mem children0[(g w).1]).mp (List.getElem_mem (g w).isLt)).1⟩ :
              Fin x.numVertices) = w.1 := Fin.ext hget
          rw [← hw_eq]; exact hspec
      · rintro ⟨μ, hμinj, hμmem⟩
        have hch_idx : ∀ j : Fin children0.length, ∃ β : Fin colors.length,
            colors.getD β.1 0 = μ ⟨⟨children0[j.1],
              ((hch_mem children0[j.1]).mp (List.getElem_mem j.isLt)).1⟩,
              ((hch_mem children0[j.1]).mp (List.getElem_mem j.isLt)).2⟩ := by
          intro j
          let wv : Fin x.numVertices :=
            ⟨children0[j.1], ((hch_mem children0[j.1]).mp (List.getElem_mem j.isLt)).1⟩
          have hwch : hG.IsChild ⟨0, hwell.1.1⟩ ⟨0, hwell.1.1⟩ wv :=
            ((hch_mem children0[j.1]).mp (List.getElem_mem j.isLt)).2
          have hmem_c : μ ⟨wv, hwch⟩ ∈ distinctColors x :=
            feasibleColors_subset_distinctColors hwell hG hwch.ne_root (hμmem ⟨wv, hwch⟩)
          obtain ⟨β, hβlt, hβeq⟩ := List.mem_iff_getElem.mp hmem_c
          refine ⟨⟨β, hβlt⟩, ?_⟩
          rw [list_getD_eq_getElem_of_lt _ 0 hβlt]
          exact hβeq
        choose betaOf hbetaOf using hch_idx
        refine ⟨betaOf, ?_, ?_⟩
        · intro j₁ j₂ heq
          have h1 := hbetaOf j₁
          have h2 := hbetaOf j₂
          rw [heq, h2] at h1
          have hw_eq := hμinj h1.symm
          have hval : children0[j₁.1] = children0[j₂.1] :=
            congrArg (fun z : hG.children ⟨0, hwell.1.1⟩ ⟨0, hwell.1.1⟩ => z.1.1) hw_eq
          exact Fin.ext (hch_nodup.getElem_inj_iff.mp hval)
        · intro j
          apply (hrows_spec j (betaOf j)).mpr
          rw [hbetaOf j]
          exact hμmem _
    · have hnot_well : ¬ x.IsWellFormed := fun hw =>
        hvis ((bfsRun_all_visited_iff hpre').mpr hw)
      have hvis_f : ((List.range x.numVertices).all
          (fun v => ((bfsRun x).entries.getD v ⟨false, 0, 0⟩).visited)) = false :=
        Bool.eq_false_iff.mpr hvis
      rw [hvis_f, mem_treeListEdgeCol_iff]
      simp [hnot_well]
  · have hnot_pre : ¬ x.IsPreWellFormed := fun hp =>
      hpre ((tlecPreWellFormedBool_iff x).mpr hp)
    have hpre_f : tlecPreWellFormedBool x = false := Bool.eq_false_iff.mpr hpre
    rw [hpre_f, mem_treeListEdgeCol_iff, TreeListEdgeColInstance.isWellFormed_iff]
    simp [hnot_pre]

end PaperLib.Complexity
