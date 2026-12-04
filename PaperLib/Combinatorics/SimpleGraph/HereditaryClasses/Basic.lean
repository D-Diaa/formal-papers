module

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.PerfectDivisibility.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.SimpleGraph.LineGraph.ForbiddenSubgraphs
import PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Hereditary Graph Classes: Perfection, Vertex Replication, and Taxonomy

This module develops a unified hereditary graph class interface built directly on canonical
`SimpleGraph` predicates across `Mathlib` and `PaperLib`, under standard Lean axioms.

## Main Definitions

- `SimpleGraph.IsWeaklyPerfect`: a graph `G` satisfying `G.chromaticNumber = G.cliqueNum`.
- `SimpleGraph.IsPerfectGraph`: a graph `G` in which every finite induced subgraph is weakly
  perfect (equivalent to `SimpleGraph.IsPerfect`).

## Main Results

1. **Weakly perfect and perfect graphs (`namespace SimpleGraph`)**:
   - Isomorphism invariance, `⊥`/`⊤` base cases, hereditary closure under induced embeddings,
     and the cardinality inequality `|V| ≤ ω(G) · α(G)` (for finite graphs and finite induced
     subgraphs).
   - **Lovász's Replication Lemma** (`SimpleGraph.IsPerfectGraph.replicateVertex`) on arbitrary
     (possibly infinite) vertex types.
2. **Hereditary class taxonomy (`namespace SimpleGraph.Hereditary`)**:
   - Claw-free graphs and line graphs, including the forbidden induced $K_{1,3}$ characterization.
   - Split graphs, unifying `SimpleGraph.IsSplitGraph` and `SimpleGraph.IsSplit`, together with
     the Földes–Hammer characterizations and inclusion into chordal and perfect graphs.
   - Interval graphs, chordal graphs, and cographs: hereditary closure and perfection.
3. **Strict class-separation and non-vacuity witnesses**:
   - `diamondGraph`, `cycleGraph 4`, `cycleGraph 5`, `netGraph`, the claw $K_{1,3}$, and the
     disjoint union $C_5 \oplus K_3$ strictly separating `IsWeaklyPerfect` from `IsPerfectGraph`.
-/

public section

universe u v

namespace SimpleGraph

variable {V : Type u} {W : Type v}

/-! ### 1. Weakly Perfect and Perfect Graphs -/

/-- A simple graph `G` is **weakly perfect** if its chromatic number equals its clique number. -/
def IsWeaklyPerfect (G : SimpleGraph V) : Prop :=
  G.chromaticNumber = G.cliqueNum

/-- Definitional unfolding of `SimpleGraph.IsWeaklyPerfect`. -/
theorem isWeaklyPerfect_def (G : SimpleGraph V) :
    G.IsWeaklyPerfect = (G.chromaticNumber = G.cliqueNum) := by
  rfl

/-- Characterization of `SimpleGraph.IsWeaklyPerfect`. -/
@[simp, grind =]
theorem isWeaklyPerfect_iff {G : SimpleGraph V} :
    G.IsWeaklyPerfect ↔ G.chromaticNumber = G.cliqueNum :=
  Iff.rfl

/-- Weak perfection is invariant under graph isomorphism. -/
theorem Iso.isWeaklyPerfect_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsWeaklyPerfect ↔ H.IsWeaklyPerfect := by
  simp only [SimpleGraph.isWeaklyPerfect_iff, chromaticNumber_congr e, cliqueNum_congr e]

private lemma cliqueNum_bot_of_nonempty {α : Type*} [Nonempty α] :
    (⊥ : SimpleGraph α).cliqueNum = 1 := by
  classical
  have hle : ∀ n : ℕ, (∃ s : Finset α, (⊥ : SimpleGraph α).IsNClique n s) → n ≤ 1 := by
    rintro n ⟨s, hs⟩
    by_contra! hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (hs.card_eq ▸ hgt)
    exact hs.isClique ha hb hab
  have hbdd : BddAbove {n : ℕ | ∃ s : Finset α, (⊥ : SimpleGraph α).IsNClique n s} :=
    ⟨1, fun n hn ↦ hle n hn⟩
  apply le_antisymm
  · exact csSup_le ⟨1, ⟨{Classical.arbitrary α}, by simp⟩⟩ (fun n hn ↦ hle n hn)
  · exact le_csSup hbdd ⟨{Classical.arbitrary α}, by simp⟩

private lemma cliqueNum_eq_zero_of_isEmpty {α : Type*} [IsEmpty α] (G : SimpleGraph α) :
    G.cliqueNum = 0 := by
  have h0 : ∀ n : ℕ, (∃ s : Finset α, G.IsNClique n s) → n = 0 := by
    rintro n ⟨s, hs⟩
    rw [← hs.card_eq, Finset.eq_empty_of_isEmpty s, Finset.card_empty]
  apply le_antisymm _ (Nat.zero_le _)
  exact csSup_le ⟨0, ⟨∅, by simp⟩⟩ (fun n hn ↦ (h0 n hn).le)

/-- Every edgeless graph is weakly perfect. -/
theorem isWeaklyPerfect_bot : (⊥ : SimpleGraph V).IsWeaklyPerfect := by
  rw [isWeaklyPerfect_iff]
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [chromaticNumber_eq_zero_of_isEmpty, cliqueNum_eq_zero_of_isEmpty]
    simp
  · rw [chromaticNumber_bot, cliqueNum_bot_of_nonempty]
    simp

/-- Every finite complete graph is weakly perfect. -/
theorem isWeaklyPerfect_top [Finite V] : (⊤ : SimpleGraph V).IsWeaklyPerfect := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [isWeaklyPerfect_iff, chromaticNumber_top, cliqueNum_top, Nat.card_eq_fintype_card]

/-- Every weakly perfect graph is colorable with `G.cliqueNum` colors. -/
theorem IsWeaklyPerfect.colorable_cliqueNum {G : SimpleGraph V} (hG : G.IsWeaklyPerfect) :
    G.Colorable G.cliqueNum :=
  chromaticNumber_le_iff_colorable.mp hG.le

/-- In any finite weakly perfect graph, the number of vertices is at most `ω(G) · α(G)`. -/
theorem IsWeaklyPerfect.card_le_cliqueNum_mul_indepNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsWeaklyPerfect) :
    Fintype.card V ≤ G.cliqueNum * G.indepNum := by
  classical
  obtain ⟨c⟩ := hG.colorable_cliqueNum
  let fiber (i : Fin G.cliqueNum) : Finset V := Finset.univ.filter (fun v ↦ c v = i)
  have hcard : Fintype.card V = ∑ i : Fin G.cliqueNum, (fiber i).card := by
    simpa [fiber] using
      (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin G.cliqueNum))) (fun _ _ ↦ Finset.mem_univ _))
  calc
    Fintype.card V = ∑ i : Fin G.cliqueNum, (fiber i).card := hcard
    _ ≤ ∑ _i : Fin G.cliqueNum, G.indepNum := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hind : G.IsIndepSet (fiber i : Set V) := by
        intro u hu v hv _ hadj
        have hcu : c u = i := (Finset.mem_filter.mp hu).2
        have hcv : c v = i := (Finset.mem_filter.mp hv).2
        exact c.valid hadj (hcu.trans hcv.symm)
      exact hind.card_le_indepNum
    _ = G.cliqueNum * G.indepNum := by simp

/-- A simple graph `G` is **perfect** if every finite induced subgraph of `G` is weakly perfect. -/
def IsPerfectGraph (G : SimpleGraph V) : Prop :=
  ∀ ⦃S : Set V⦄, S.Finite → (G.induce S).IsWeaklyPerfect

/-- Definitional unfolding of `SimpleGraph.IsPerfectGraph`. -/
theorem isPerfectGraph_def (G : SimpleGraph V) :
    G.IsPerfectGraph = ∀ ⦃S : Set V⦄, S.Finite → (G.induce S).IsWeaklyPerfect := by
  rfl

/-- Characterization of `SimpleGraph.IsPerfectGraph`. -/
@[simp, grind =]
theorem isPerfectGraph_iff {G : SimpleGraph V} :
    G.IsPerfectGraph ↔ ∀ ⦃S : Set V⦄, S.Finite → (G.induce S).IsWeaklyPerfect :=
  Iff.rfl

/-- `SimpleGraph.IsPerfectGraph` is logically equivalent to `SimpleGraph.IsPerfect`. -/
theorem isPerfectGraph_iff_isPerfect {G : SimpleGraph V} :
    G.IsPerfectGraph ↔ G.IsPerfect := by
  simp only [isPerfectGraph_iff, isPerfect_iff, isWeaklyPerfect_iff]

/-- On a finite vertex set, perfection quantifies over all subsets of vertices. -/
theorem isPerfectGraph_iff_forall_set [Finite V] {G : SimpleGraph V} :
    G.IsPerfectGraph ↔ ∀ S : Set V, (G.induce S).IsWeaklyPerfect :=
  ⟨fun h S ↦ h (Set.toFinite S), fun h S _ ↦ h S⟩

/-- Every finite perfect graph is weakly perfect. -/
theorem IsPerfectGraph.isWeaklyPerfect [Finite V] {G : SimpleGraph V} (hG : G.IsPerfectGraph) :
    G.IsWeaklyPerfect :=
  isWeaklyPerfect_iff.mpr
    (PaperLib.SimpleGraph.IsPerfect.chromaticNumber_eq_cliqueNum
      (isPerfectGraph_iff_isPerfect.mp hG))

/-- Perfection is hereditary under induced graph embeddings. -/
theorem Embedding.isPerfectGraph {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (hH : H.IsPerfectGraph) : G.IsPerfectGraph :=
  isPerfectGraph_iff_isPerfect.mpr (f.isPerfect (isPerfectGraph_iff_isPerfect.mp hH))

/-- Every induced subgraph of a perfect graph is perfect. -/
theorem IsPerfectGraph.induce {G : SimpleGraph V} (hG : G.IsPerfectGraph) (S : Set V) :
    (G.induce S).IsPerfectGraph :=
  isPerfectGraph_iff_isPerfect.mpr ((isPerfectGraph_iff_isPerfect.mp hG).induce S)

/-- Perfection is invariant under graph isomorphism. -/
theorem Iso.isPerfectGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsPerfectGraph ↔ H.IsPerfectGraph :=
  isPerfectGraph_iff_isPerfect.trans <|
    e.isPerfect_iff.trans isPerfectGraph_iff_isPerfect.symm

/-- Every edgeless graph is perfect. -/
theorem isPerfectGraph_bot : (⊥ : SimpleGraph V).IsPerfectGraph :=
  isPerfectGraph_iff_isPerfect.mpr isChordal_bot.isPerfect

/-- Every complete graph is perfect. -/
theorem isPerfectGraph_top : (⊤ : SimpleGraph V).IsPerfectGraph :=
  isPerfectGraph_iff_isPerfect.mpr isChordal_top.isPerfect

/-- In any finite perfect graph, `Fintype.card V ≤ G.cliqueNum * G.indepNum`. -/
theorem IsPerfectGraph.card_le_cliqueNum_mul_indepNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsPerfectGraph) :
    Fintype.card V ≤ G.cliqueNum * G.indepNum :=
  hG.isWeaklyPerfect.card_le_cliqueNum_mul_indepNum

/-- In any finite perfect graph, `Nat.card V ≤ G.cliqueNum * G.indepNum`. -/
theorem IsPerfectGraph.natCard_le_cliqueNum_mul_indepNum [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfectGraph) :
    Nat.card V ≤ G.cliqueNum * G.indepNum := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact hG.card_le_cliqueNum_mul_indepNum

/-- In any perfect graph, every finite induced subgraph on `S` satisfies
`S.ncard ≤ ω(G[S]) · α(G[S])`. -/
theorem IsPerfectGraph.ncard_le_cliqueNum_mul_indepNum {G : SimpleGraph V} (hG : G.IsPerfectGraph)
    {S : Set V} (hS : S.Finite) :
    S.ncard ≤ (G.induce S).cliqueNum * (G.induce S).indepNum := by
  have _ : Finite S := hS.to_subtype
  rw [← Nat.card_coe_set_eq S]
  exact (hG.induce S).natCard_le_cliqueNum_mul_indepNum

/-- **Lovász's Replication Lemma** (Lovász, 1972) on arbitrary vertex sets: true-twin replication
of a vertex `v₀` preserves perfection of `G` without finiteness assumptions on `V`. -/
theorem IsPerfectGraph.replicateVertex {G : SimpleGraph V} (hG : G.IsPerfectGraph) (v₀ : V) :
    (PaperLib.SimpleGraph.replicateVertex G v₀).IsPerfectGraph := by
  rw [isPerfectGraph_iff]
  intro S hS
  let T : Set V := insert v₀ (Option.some ⁻¹' S)
  have hT : T.Finite := (hS.preimage (Option.some_injective V).injOn).insert v₀
  have _ : Finite T := hT.to_subtype
  have hGT : (G.induce T).IsPerfect := (isPerfectGraph_iff_isPerfect.mp hG).induce T
  have hrep : (PaperLib.SimpleGraph.replicateVertex (G.induce T)
      ⟨v₀, Set.mem_insert v₀ _⟩).IsPerfect :=
    PaperLib.SimpleGraph.IsPerfect.replicateVertex hGT ⟨v₀, Set.mem_insert v₀ _⟩
  let f : S → Option T := fun x ↦ match x with
    | ⟨none, _⟩ => none
    | ⟨some u, hu⟩ => some ⟨u, Or.inr hu⟩
  let emb : (PaperLib.SimpleGraph.replicateVertex G v₀).induce S ↪g
      PaperLib.SimpleGraph.replicateVertex (G.induce T) ⟨v₀, Set.mem_insert v₀ _⟩ :=
    { toFun := f
      inj' := by
        rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ heq <;> dsimp [f] at heq
        · rfl
        · cases heq
        · cases heq
        · injection heq with hsub
          exact Subtype.ext (congrArg some (congrArg Subtype.val hsub))
      map_rel_iff' := by
        rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩
        · exact Iff.rfl
        · change (PaperLib.SimpleGraph.replicateVertex (G.induce T)
              ⟨v₀, Set.mem_insert v₀ _⟩).Adj none (some ⟨b, Or.inr hb⟩) ↔ _
          simp [Subtype.ext_iff]
        · change (PaperLib.SimpleGraph.replicateVertex (G.induce T)
              ⟨v₀, Set.mem_insert v₀ _⟩).Adj (some ⟨a, Or.inr ha⟩) none ↔ _
          simp [Subtype.ext_iff]
        · exact Iff.rfl }
  have _ : Finite S := hS.to_subtype
  exact isWeaklyPerfect_iff.mpr
    (PaperLib.SimpleGraph.IsPerfect.chromaticNumber_eq_cliqueNum (emb.isPerfect hrep))

/-! ### 2. Hereditary Graph Class Unification and Inclusions -/

namespace Hereditary

open PaperLib.Combinatorics.IntervalGraph (IsIntervalGraph IsClosedIntervalRepr
  isIntervalGraph_iff_exists_isClosedIntervalRepr isIntervalGraph_diamondGraph
  not_isIntervalGraph_cycleGraph not_isIntervalGraph_cycleGraph_four
  netGraph isChordal_netGraph not_isIntervalGraph_netGraph)

/-! #### 2.1 Claw-Free Graphs and Line Graphs -/

/-- Every line graph is claw-free. -/
theorem isClawFree_lineGraph (G : SimpleGraph V) : G.lineGraph.IsClawFree :=
  (PaperLib.SimpleGraph.isLineGraph_lineGraph G).isClawFree

private def clawIsoBeinekeL1 :
    completeBipartiteGraph (Fin 1) (Fin 3) ≃g PaperLib.SimpleGraph.beinekeL1 where
  toFun
    | .inl _ => 0
    | .inr i => i.succ
  invFun
    | ⟨0, _⟩ => .inl 0
    | ⟨1, _⟩ => .inr 0
    | ⟨2, _⟩ => .inr 1
    | ⟨3, _⟩ => .inr 2
  left_inv := by
    rintro (a | b)
    · fin_cases a; rfl
    · fin_cases b <;> rfl
  right_inv := by
    intro x
    fin_cases x <;> rfl
  map_rel_iff' := by
    rintro (a | a) (b | b)
    · fin_cases a; fin_cases b
      simp only [Equiv.coe_fn_mk, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl]
      decide
    · fin_cases a; fin_cases b <;>
      · simp only [Equiv.coe_fn_mk, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr,
          and_self, true_or, iff_true]
        decide
    · fin_cases a <;> fin_cases b <;>
      · simp only [Equiv.coe_fn_mk, completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inl,
          Sum.isLeft_inl, Sum.isRight_inr, and_self, or_true, iff_true]
        decide
    · fin_cases a <;> fin_cases b <;>
      · simp only [Equiv.coe_fn_mk, completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr]
        decide

/-- A graph is claw-free if and only if it admits no induced embedding of the claw `K_{1,3}`. -/
theorem isClawFree_iff_isEmpty_claw_embedding (G : SimpleGraph V) :
    G.IsClawFree ↔ IsEmpty (completeBipartiteGraph (Fin 1) (Fin 3) ↪g G) := by
  rw [PaperLib.SimpleGraph.isClawFree_iff_isInducedSubgraphFree_beinekeL1,
    isInducedSubgraphFree_iff]
  constructor
  · intro h
    refine ⟨fun f ↦ h.false (clawIsoBeinekeL1.symm.toEmbedding.trans f)⟩
  · intro h
    refine ⟨fun f ↦ h.false (clawIsoBeinekeL1.toEmbedding.trans f)⟩

/-- Claw-freeness is hereditary under induced graph embeddings. -/
theorem isClawFree_of_embedding {H : SimpleGraph V} {G : SimpleGraph W} (f : H ↪g G)
    (hG : G.IsClawFree) : H.IsClawFree := by
  rw [isClawFree_iff_isEmpty_claw_embedding] at hG ⊢
  exact ⟨fun g ↦ hG.false (g.trans f)⟩

/-- Every induced subgraph of a claw-free graph is claw-free. -/
theorem isClawFree_induce {G : SimpleGraph V} (hG : G.IsClawFree) (S : Set V) :
    (G.induce S).IsClawFree :=
  isClawFree_of_embedding (Embedding.induce S) hG

/-! #### 2.2 Split Graphs and the Földes–Hammer Theorem -/

/-- `SimpleGraph.IsSplitGraph` coincides with `SimpleGraph.IsSplit`. -/
theorem isSplitGraph_iff_isSplit (G : SimpleGraph V) : G.IsSplitGraph ↔ G.IsSplit :=
  isSplitGraph_iff.trans isSplit_iff_exists_isClique_isIndepSet_compl.symm

/-- A graph is a split graph if and only if its vertex set partitions into a clique and an
independent set. -/
theorem isSplitGraph_iff_partition (G : SimpleGraph V) :
    G.IsSplitGraph ↔
      ∃ K I : Set V, Disjoint K I ∧ K ∪ I = Set.univ ∧ G.IsClique K ∧ G.IsIndepSet I := by
  rw [isSplitGraph_iff_isSplit, isSplit_iff]
  simp only [isSplitPartition_iff]

/-- Split graphs are closed under graph complementation. -/
theorem isSplitGraph_compl_iff (G : SimpleGraph V) : Gᶜ.IsSplitGraph ↔ G.IsSplitGraph :=
  isSplitGraph_compl

/-- Every induced subgraph of a split graph is a split graph. -/
theorem isSplitGraph_induce {G : SimpleGraph V} (hG : G.IsSplitGraph) (S : Set V) :
    (G.induce S).IsSplitGraph :=
  hG.induce S

/-- **Földes–Hammer Forbidden-Subgraph Characterization**: a finite graph is a split graph if and
only if it contains no induced `2K_2`, `C_4`, or `C_5`. -/
theorem isSplitGraph_iff_forbidden [Finite V] (G : SimpleGraph V) :
    G.IsSplitGraph ↔
      IsEmpty (twoK2Graph ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 5 ↪g G) :=
  (isSplitGraph_iff_isSplit G).trans isSplit_iff_isEmpty_twoK2_c4_c5

/-- **Földes–Hammer Chordality Characterization**: a finite graph is a split graph if and only if
both `G` and its complement `Gᶜ` are chordal. -/
theorem isSplitGraph_iff_isChordal_and_compl [Finite V] (G : SimpleGraph V) :
    G.IsSplitGraph ↔ G.IsChordal ∧ Gᶜ.IsChordal :=
  (isSplitGraph_iff_isSplit G).trans isSplit_iff_isChordal_and_isChordal_compl

/-- Every split graph is chordal. -/
theorem isChordal_of_isSplitGraph {G : SimpleGraph V} (hG : G.IsSplitGraph) : G.IsChordal :=
  ((isSplitGraph_iff_isSplit G).mp hG).isChordal

/-- Every split graph is perfect. -/
theorem isPerfectGraph_of_isSplitGraph {G : SimpleGraph V} (hG : G.IsSplitGraph) :
    G.IsPerfectGraph :=
  isPerfectGraph_iff_isPerfect.mpr ((isSplitGraph_iff_isSplit G).mp hG).isPerfect

/-! #### 2.3 Interval Graphs, Chordal Graphs, and Cographs -/

/-- A finite graph is an interval graph if and only if it admits a closed real-interval
representation. -/
theorem isIntervalGraph_iff_closed [Finite V] (G : SimpleGraph V) :
    IsIntervalGraph G ↔ ∃ l r : V → ℝ, IsClosedIntervalRepr G l r :=
  isIntervalGraph_iff_exists_isClosedIntervalRepr

/-- Every induced subgraph of an interval graph is an interval graph. -/
theorem isIntervalGraph_induce {G : SimpleGraph V} (hG : IsIntervalGraph G) (S : Set V) :
    IsIntervalGraph (G.induce S) :=
  hG.induce S

/-- Every interval graph is chordal. -/
theorem isChordal_of_isIntervalGraph {G : SimpleGraph V} (hG : IsIntervalGraph G) : G.IsChordal :=
  hG.isChordal

/-- Every interval graph is perfect. -/
theorem isPerfectGraph_of_isIntervalGraph {G : SimpleGraph V} (hG : IsIntervalGraph G) :
    G.IsPerfectGraph :=
  isPerfectGraph_iff_isPerfect.mpr hG.isPerfect

/-- Every induced subgraph of a chordal graph is chordal. -/
theorem isChordal_induce {G : SimpleGraph V} (hG : G.IsChordal) (S : Set V) :
    (G.induce S).IsChordal :=
  hG.induce S

/-- Every chordal graph is perfect. -/
theorem isPerfectGraph_of_isChordal {G : SimpleGraph V} (hG : G.IsChordal) : G.IsPerfectGraph :=
  isPerfectGraph_iff_isPerfect.mpr hG.isPerfect

/-- Every induced subgraph of a cograph is a cograph. -/
theorem isCograph_induce {G : SimpleGraph V} (hG : G.IsCograph) (S : Set V) :
    (G.induce S).IsCograph :=
  hG.induce S

/-- Every cograph is perfect. -/
theorem isPerfectGraph_of_isCograph {G : SimpleGraph V} (hG : G.IsCograph) : G.IsPerfectGraph :=
  isPerfectGraph_iff_isPerfect.mpr hG.isPerfect

/-! ### 3. Non-Vacuity and Strict Class-Separation Witnesses -/

/-- The diamond graph $K_4 - e$ is a split graph. -/
theorem isSplitGraph_diamondGraph : diamondGraph.IsSplitGraph :=
  (isSplitGraph_iff_isSplit diamondGraph).mpr isSplit_diamondGraph

/-- The diamond graph $K_4 - e$ is claw-free. -/
theorem isClawFree_diamondGraph : diamondGraph.IsClawFree := by
  rw [isClawFree_iff]
  intro v t ht hnt
  have hcard : t.card = 3 := hnt.card_eq
  have hv_notMem : v ∉ t := fun hv ↦ diamondGraph.loopless.irrefl v (ht hv)
  have hcompl : ∀ x : Fin 4, x ≠ v → x ∈ t := by
    intro x hxv
    by_contra hx
    have hsub : t ⊆ (Finset.univ.erase v).erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun h ↦ hx (h ▸ hy),
        Finset.mem_erase.mpr ⟨fun h ↦ hv_notMem (h ▸ hy), Finset.mem_univ y⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin] at hle
    omega
  fin_cases v
  · exact hnt.1 (hcompl 1 (by decide)) (hcompl 2 (by decide)) (by decide) (by decide)
  · exact hnt.1 (hcompl 0 (by decide)) (hcompl 2 (by decide)) (by decide) (by decide)
  · exact hnt.1 (hcompl 0 (by decide)) (hcompl 1 (by decide)) (by decide) (by decide)
  · exact hnt.1 (hcompl 1 (by decide)) (hcompl 2 (by decide)) (by decide) (by decide)

/-- The diamond graph $K_4 - e$ is perfect. -/
theorem isPerfectGraph_diamondGraph : diamondGraph.IsPerfectGraph :=
  isPerfectGraph_of_isChordal isChordal_diamondGraph

/-- Non-vacuity witness: `diamondGraph` belongs simultaneously to the classes of interval, split,
chordal, claw-free, and perfect graphs. -/
theorem diamondGraph_witness :
    IsIntervalGraph diamondGraph ∧ diamondGraph.IsSplitGraph ∧ diamondGraph.IsChordal ∧
      diamondGraph.IsClawFree ∧ diamondGraph.IsPerfectGraph :=
  ⟨isIntervalGraph_diamondGraph, isSplitGraph_diamondGraph, isChordal_diamondGraph,
    isClawFree_diamondGraph, isPerfectGraph_diamondGraph⟩

/-- The 4-cycle $C_4$ is perfect. -/
theorem isPerfectGraph_cycleGraph_four : (cycleGraph 4).IsPerfectGraph :=
  isPerfectGraph_iff_isPerfect.mpr isPerfect_cycleGraph_four

/-- The 4-cycle $C_4$ is not a split graph. -/
theorem not_isSplitGraph_cycleGraph_four : ¬ (cycleGraph 4).IsSplitGraph := fun h ↦
  not_isSplit_cycleGraph_four ((isSplitGraph_iff_isSplit _).mp h)

/-- Strict separation witness: $C_4$ is perfect and a cograph, yet is neither chordal, nor split,
nor an interval graph. -/
theorem cycleGraph_four_separation :
    (cycleGraph 4).IsPerfectGraph ∧ (cycleGraph 4).IsCograph ∧ ¬ (cycleGraph 4).IsChordal ∧
      ¬ (cycleGraph 4).IsSplitGraph ∧ ¬ IsIntervalGraph (cycleGraph 4) :=
  ⟨isPerfectGraph_cycleGraph_four, isCograph_cycleGraph_four, not_isChordal_cycleGraph_four,
    not_isSplitGraph_cycleGraph_four, not_isIntervalGraph_cycleGraph_four⟩

/-- The 5-cycle $C_5$ is not weakly perfect ($\chi(C_5) = 3 \ne 2 = \omega(C_5)$). -/
theorem not_isWeaklyPerfect_cycleGraph_five : ¬ (cycleGraph 5).IsWeaklyPerfect := by
  rw [isWeaklyPerfect_iff, chromaticNumber_cycleGraph_five, cliqueNum_cycleGraph_five]
  decide

/-- The 5-cycle $C_5$ is not perfect. -/
theorem not_isPerfectGraph_cycleGraph_five : ¬ (cycleGraph 5).IsPerfectGraph := fun h ↦
  not_isPerfect_cycleGraph_five (isPerfectGraph_iff_isPerfect.mp h)

/-- The 5-cycle $C_5$ is not a split graph. -/
theorem not_isSplitGraph_cycleGraph_five : ¬ (cycleGraph 5).IsSplitGraph := fun h ↦
  not_isSplit_cycleGraph_five ((isSplitGraph_iff_isSplit _).mp h)

/-- The 5-cycle $C_5$ is not an interval graph. -/
theorem not_isIntervalGraph_cycleGraph_five : ¬ IsIntervalGraph (cycleGraph 5) :=
  not_isIntervalGraph_cycleGraph (by decide)

/-- Strict separation witness: $C_5$ is neither weakly perfect, nor perfect, nor split, nor
chordal, nor an interval graph. -/
theorem cycleGraph_five_separation :
    ¬ (cycleGraph 5).IsWeaklyPerfect ∧ ¬ (cycleGraph 5).IsPerfectGraph ∧
      ¬ (cycleGraph 5).IsSplitGraph ∧ ¬ (cycleGraph 5).IsChordal ∧
      ¬ IsIntervalGraph (cycleGraph 5) :=
  ⟨not_isWeaklyPerfect_cycleGraph_five, not_isPerfectGraph_cycleGraph_five,
    not_isSplitGraph_cycleGraph_five, not_isChordal_cycleGraph_five,
    not_isIntervalGraph_cycleGraph_five⟩

/-- The net graph is perfect. -/
theorem isPerfectGraph_netGraph : netGraph.IsPerfectGraph :=
  isPerfectGraph_of_isChordal isChordal_netGraph

/-- Strict separation witness: `netGraph` is chordal and perfect, yet is not an interval graph. -/
theorem netGraph_separation :
    netGraph.IsChordal ∧ netGraph.IsPerfectGraph ∧ ¬ IsIntervalGraph netGraph :=
  ⟨isChordal_netGraph, isPerfectGraph_netGraph, not_isIntervalGraph_netGraph⟩

/-- The claw $K_{1,3}$ is not claw-free. -/
theorem not_isClawFree_claw : ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsClawFree := by
  rw [isClawFree_iff_isEmpty_claw_embedding]
  exact fun h ↦ h.false Embedding.refl

/-- The claw $K_{1,3}$ is a split graph (with clique `Set.range Sum.inl` and independent set
`Set.range Sum.inr`). -/
theorem isSplitGraph_claw : (completeBipartiteGraph (Fin 1) (Fin 3)).IsSplitGraph := by
  rw [isSplitGraph_iff]
  refine ⟨Set.range Sum.inl, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact (hab (congrArg Sum.inl (Subsingleton.elim a b))).elim
  · rintro (a | a) ha (b | b) hb _ hadj
    · exact ha ⟨a, rfl⟩
    · exact ha ⟨a, rfl⟩
    · exact hb ⟨b, rfl⟩
    · simp at hadj

/-- The claw $K_{1,3}$ is perfect. -/
theorem isPerfectGraph_claw : (completeBipartiteGraph (Fin 1) (Fin 3)).IsPerfectGraph :=
  isPerfectGraph_of_isSplitGraph isSplitGraph_claw

/-- Strict separation witness: the claw $K_{1,3}$ is bipartite and perfect, yet not claw-free. -/
theorem claw_separation :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsClawFree ∧
      (completeBipartiteGraph (Fin 1) (Fin 3)).IsBipartite ∧
      (completeBipartiteGraph (Fin 1) (Fin 3)).IsPerfectGraph :=
  ⟨not_isClawFree_claw, IsBipartite.completeBipartiteGraph (Fin 1) (Fin 3), isPerfectGraph_claw⟩

/-- The disjoint union $C_5 \oplus K_3$ is weakly perfect ($\chi = \max(3, 3) = 3 = \max(2, 3) =
\omega$). -/
theorem isWeaklyPerfect_cycleGraph_five_sum_completeGraph_three :
    (cycleGraph 5 ⊕g completeGraph (Fin 3)).IsWeaklyPerfect := by
  rw [isWeaklyPerfect_iff, chromaticNumber_sum, cliqueNum_sum,
    chromaticNumber_cycleGraph_five, cliqueNum_cycleGraph_five]
  have hχ : (completeGraph (Fin 3)).chromaticNumber = 3 := by
    simp [completeGraph]
  have hω : (completeGraph (Fin 3)).cliqueNum = 3 := by
    simp [completeGraph]
  rw [hχ, hω]
  decide

/-- The disjoint union $C_5 \oplus K_3$ is not perfect because it contains an induced $C_5$. -/
theorem not_isPerfectGraph_cycleGraph_five_sum_completeGraph_three :
    ¬ (cycleGraph 5 ⊕g completeGraph (Fin 3)).IsPerfectGraph := by
  intro hP
  let emb : cycleGraph 5 ↪g (cycleGraph 5 ⊕g completeGraph (Fin 3)) :=
    { toFun := Sum.inl
      inj' := Sum.inl_injective
      map_rel_iff' := Iff.rfl }
  exact not_isPerfectGraph_cycleGraph_five (emb.isPerfectGraph hP)

/-- Strict separation between weak perfection and perfection: $C_5 \oplus K_3$ is weakly perfect
yet not perfect. -/
theorem weaklyPerfect_not_isPerfectGraph_witness :
    (cycleGraph 5 ⊕g completeGraph (Fin 3)).IsWeaklyPerfect ∧
      ¬ (cycleGraph 5 ⊕g completeGraph (Fin 3)).IsPerfectGraph :=
  ⟨isWeaklyPerfect_cycleGraph_five_sum_completeGraph_three,
    not_isPerfectGraph_cycleGraph_five_sum_completeGraph_three⟩

end Hereditary

end SimpleGraph
