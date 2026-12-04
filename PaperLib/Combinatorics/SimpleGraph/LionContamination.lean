/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Tactic.FinCases

/-!
# Lions and Contamination Game on Finite Simple Graphs

This module formalizes the **Lions and Contamination** pursuit-evasion game on finite simple graphs
(Berger–Gilbers–Grüne–Klein 2019; Adams–Gibson–Pfaffinger 2020; Bertschinger–Reddy–Mann 2022) and
defines the associated **lion number** $l(G)$. All results are proved under standard Lean axioms.

In this game, $l$ lions occupy vertices of a finite simple graph $G = (V, E)$. Initially, every
vertex not occupied by a lion is contaminated. On each turn, every lion either remains at its
current vertex or moves along an incident edge, while contamination simultaneously spreads along
every edge not traversed (in either direction) by a lion during that turn. A vertex occupied by a
lion after the turn is cleared, while an unoccupied vertex is contaminated if and only if it was
previously contaminated or has a previously contaminated neighbor connected by an unblocked edge.
A winning strategy clears the entire graph after finitely many turns, and the lion number $l(G)$ is
the minimum number of lions admitting a winning strategy.

## Main definitions

- `PaperLib.SimpleGraph.lionPositions`: the finite set of vertices occupied by a configuration of
  lions.
- `PaperLib.SimpleGraph.IsLegalLionMove`: legal simultaneous moves of $l$ lions along edges of $G$.
- `PaperLib.SimpleGraph.lionBlockedEdge`: edges blocked against contamination spread during a
  simultaneous transition.
- `PaperLib.SimpleGraph.lionContamStep`, `PaperLib.SimpleGraph.lionClearedStep`: one-step
  contamination and cleared-set transition operators.
- `PaperLib.SimpleGraph.IsLionStrategy`, `PaperLib.SimpleGraph.lionContamAt`,
  `PaperLib.SimpleGraph.lionClearedAt`, `PaperLib.SimpleGraph.IsLionWin`,
  `PaperLib.SimpleGraph.HasLionWin`: multi-step strategies, contamination/cleared trajectories, and
  winning conditions.
- `PaperLib.SimpleGraph.lionNumber`: the lion number $l(G)$ of a finite simple graph.

## Main results

- `PaperLib.SimpleGraph.mem_lionPositions_iff`, `PaperLib.SimpleGraph.card_lionPositions_le`,
  `PaperLib.SimpleGraph.isLegalLionMove_refl`, `PaperLib.SimpleGraph.isLegalLionMove_symm`,
  `PaperLib.SimpleGraph.lionBlockedEdge_symm`: basic configuration, move, and edge-blocking laws.
- `PaperLib.SimpleGraph.mem_lionContamStep_iff`, `PaperLib.SimpleGraph.mem_lionClearedStep_iff`,
  `PaperLib.SimpleGraph.lionContamStep_mono`, `PaperLib.SimpleGraph.lionClearedStep_mono`,
  `PaperLib.SimpleGraph.mem_lionClearedStep_of_notMem_positions`,
  `PaperLib.SimpleGraph.insert_subset_lionClearedStep_of_single_move`: step characterizations,
  monotonicity, the unoccupied-vertex bridge lemma, and the single-lion monotonic sweep lemma.
- `PaperLib.SimpleGraph.exists_hasLionWin`, `PaperLib.SimpleGraph.hasLionWin_lionNumber`,
  `PaperLib.SimpleGraph.hasLionWin_mono`, `PaperLib.SimpleGraph.lionNumber_le_iff`,
  `PaperLib.SimpleGraph.lionNumber_le_of_hasLionWin`, `PaperLib.SimpleGraph.one_le_lionNumber`,
  `PaperLib.SimpleGraph.lionNumber_le_card`, `PaperLib.SimpleGraph.Iso.lionNumber_eq`: existence,
  monotonicity, bounds, and graph-isomorphism invariance of the lion number.
- `PaperLib.SimpleGraph.lionNumber_top_fin2`, `PaperLib.SimpleGraph.lionNumber_top_fin3`: exact
  evaluations on the complete graphs $K_2$ and $K_3$.

## References

- D. Bertschinger, M. M. Reddy, and E. Mann, *Lions and contamination: Monotone clearings*,
  *Computational Geometry* (2022), doi:10.1016/j.comgeo.2022.101961.
- A. Bonato and R. J. Nowakowski, *The Game of Cops and Robbers on Graphs*, American
  Mathematical Society, 2011, doi:10.1090/stml/061.
- R. Diestel, *Graph Theory*, Springer, 2017, doi:10.1007/978-3-662-53622-3.

## Tags

graph theory, pursuit-evasion, lions and contamination, lion number, graph searching
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Lion configurations, legal moves, and blocked edges -/

section Config

variable {V : Type*}

/-- The finite set of vertices occupied by a configuration `p : Fin l → V` of `l` lions. -/
@[expose] def lionPositions [DecidableEq V] {l : ℕ} (p : Fin l → V) : Finset V :=
  Finset.univ.image p

/-- A vertex `v` lies in `lionPositions p` if and only if some lion `i` occupies `v`. -/
@[grind =]
lemma mem_lionPositions_iff [DecidableEq V] {l : ℕ} {p : Fin l → V} {v : V} :
    v ∈ lionPositions p ↔ ∃ i : Fin l, p i = v := by
  simp [lionPositions]

/-- Every lion's vertex lies in `lionPositions p`. -/
@[simp]
lemma apply_mem_lionPositions [DecidableEq V] {l : ℕ} (p : Fin l → V) (i : Fin l) :
    p i ∈ lionPositions p :=
  mem_lionPositions_iff.mpr ⟨i, rfl⟩

/-- At most `l` distinct vertices are occupied by `l` lions. -/
lemma card_lionPositions_le [DecidableEq V] {l : ℕ} (p : Fin l → V) :
    (lionPositions p).card ≤ l := by
  calc (lionPositions p).card
      = (Finset.univ.image p).card := rfl
    _ ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_image_le
    _ = l := by simp

/-- A configuration of zero lions occupies no vertices. -/
@[simp]
lemma lionPositions_zero [DecidableEq V] (p : Fin 0 → V) :
    lionPositions p = ∅ := by
  ext v
  simp [lionPositions]

/-- A transition from lion configuration `p` to `q` is legal in `G` if every lion either remains
at its current vertex or moves to an adjacent vertex. -/
def IsLegalLionMove (G : SimpleGraph V) {l : ℕ} (p q : Fin l → V) : Prop :=
  ∀ i : Fin l, p i = q i ∨ G.Adj (p i) (q i)

/-- Characterization of legal lion moves `IsLegalLionMove G p q`. -/
lemma isLegalLionMove_iff (G : SimpleGraph V) {l : ℕ} (p q : Fin l → V) :
    IsLegalLionMove G p q ↔ ∀ i : Fin l, p i = q i ∨ G.Adj (p i) (q i) := by rfl

/-- Every lion configuration admits a stationary legal move to itself. -/
@[simp]
lemma isLegalLionMove_refl (G : SimpleGraph V) {l : ℕ} (p : Fin l → V) :
    IsLegalLionMove G p p :=
  fun _ ↦ Or.inl rfl

/-- Legal lion moves are symmetric: if `p ↦ q` is legal in `G`, then `q ↦ p` is legal in `G`. -/
lemma isLegalLionMove_symm {G : SimpleGraph V} {l : ℕ} {p q : Fin l → V}
    (h : IsLegalLionMove G p q) : IsLegalLionMove G q p := fun i ↦
  (h i).imp Eq.symm (fun hadj ↦ hadj.symm)

/-- An edge between `u` and `v` is blocked during the transition `p ↦ q` if some lion traverses
between `u` and `v` in either direction. -/
def lionBlockedEdge {l : ℕ} (p q : Fin l → V) (u v : V) : Prop :=
  ∃ i : Fin l, (p i = u ∧ q i = v) ∨ (p i = v ∧ q i = u)

/-- Characterization of edge blocking `lionBlockedEdge p q u v`. -/
lemma lionBlockedEdge_iff {l : ℕ} (p q : Fin l → V) (u v : V) :
    lionBlockedEdge p q u v ↔ ∃ i : Fin l, (p i = u ∧ q i = v) ∨ (p i = v ∧ q i = u) := by rfl

/-- Edge blocking is symmetric in its two endpoint vertices. -/
lemma lionBlockedEdge_symm {l : ℕ} {p q : Fin l → V} {u v : V}
    (h : lionBlockedEdge p q u v) : lionBlockedEdge p q v u := by
  rcases h with ⟨i, h1 | h2⟩
  · exact ⟨i, Or.inr h1⟩
  · exact ⟨i, Or.inl h2⟩

/-- Edge blocking between `u` and `v` holds if and only if edge blocking between `v` and `u`
holds. -/
lemma lionBlockedEdge_comm {l : ℕ} (p q : Fin l → V) (u v : V) :
    lionBlockedEdge p q u v ↔ lionBlockedEdge p q v u :=
  ⟨lionBlockedEdge_symm, lionBlockedEdge_symm⟩

end Config

/-! ### Contamination and cleared-set step transitions -/

section Step

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of contaminated vertices after one simultaneous turn in which the lions transition
from `p` to `q`, starting from contaminated set `K`. A vertex `v` is contaminated after the turn
iff it is not occupied by `q` and either was already in `K` or has a neighbor `u ∈ K` whose
connecting edge `{u, v}` is not blocked by any lion traversing it. -/
noncomputable def lionContamStep (G : SimpleGraph V) {l : ℕ}
    (K : Finset V) (p q : Fin l → V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    v ∉ lionPositions q ∧ (v ∈ K ∨ ∃ u ∈ K, G.Adj u v ∧ ¬ lionBlockedEdge p q u v)

/-- Membership characterization for one-step contamination `lionContamStep G K p q`. -/
@[grind =]
lemma mem_lionContamStep_iff {G : SimpleGraph V} {l : ℕ}
    {K : Finset V} {p q : Fin l → V} {v : V} :
    v ∈ lionContamStep G K p q ↔
      v ∉ lionPositions q ∧ (v ∈ K ∨ ∃ u ∈ K, G.Adj u v ∧ ¬ lionBlockedEdge p q u v) := by
  classical
  simp [lionContamStep]

/-- Any vertex occupied by a lion after the step is excluded from the contaminated set. -/
lemma notMem_lionContamStep_of_mem_lionPositions {G : SimpleGraph V} {l : ℕ}
    {K : Finset V} {p q : Fin l → V} {v : V} (hv : v ∈ lionPositions q) :
    v ∉ lionContamStep G K p q :=
  fun h ↦ (mem_lionContamStep_iff.mp h).1 hv

/-- An unoccupied, previously contaminated vertex remains contaminated after a step. -/
lemma mem_lionContamStep_of_mem {G : SimpleGraph V} {l : ℕ}
    {K : Finset V} {p q : Fin l → V} {v : V}
    (hvq : v ∉ lionPositions q) (hvK : v ∈ K) : v ∈ lionContamStep G K p q :=
  mem_lionContamStep_iff.mpr ⟨hvq, Or.inl hvK⟩

/-- Contamination spreads to an unoccupied vertex along any unblocked edge from `K`. -/
lemma mem_lionContamStep_of_adj {G : SimpleGraph V} {l : ℕ}
    {K : Finset V} {p q : Fin l → V} {u v : V}
    (hvq : v ∉ lionPositions q) (huK : u ∈ K) (huv : G.Adj u v)
    (hnb : ¬ lionBlockedEdge p q u v) : v ∈ lionContamStep G K p q :=
  mem_lionContamStep_iff.mpr ⟨hvq, Or.inr ⟨u, huK, huv, hnb⟩⟩

/-- If no vertex is contaminated before a step, no vertex is contaminated after it. -/
@[simp]
lemma lionContamStep_empty (G : SimpleGraph V) {l : ℕ} (p q : Fin l → V) :
    lionContamStep G ∅ p q = ∅ := by
  ext v
  simp [mem_lionContamStep_iff]

/-- The set of cleared (contamination-free) vertices after one simultaneous turn in which the
lions transition from `p` to `q`, starting from cleared set `C`. -/
noncomputable def lionClearedStep (G : SimpleGraph V) {l : ℕ}
    (C : Finset V) (p q : Fin l → V) : Finset V :=
  (lionContamStep G Cᶜ p q)ᶜ

/-- One-step clearing is the complement of one-step contamination from the complement. -/
lemma lionClearedStep_eq_compl (G : SimpleGraph V) {l : ℕ} (C : Finset V) (p q : Fin l → V) :
    lionClearedStep G C p q = (lionContamStep G Cᶜ p q)ᶜ := by rfl

/-- Membership characterization for one-step clearing `lionClearedStep G C p q`. -/
@[grind =]
lemma mem_lionClearedStep_iff {G : SimpleGraph V} {l : ℕ}
    {C : Finset V} {p q : Fin l → V} {v : V} :
    v ∈ lionClearedStep G C p q ↔
      v ∈ lionPositions q ∨ (v ∈ C ∧ ∀ u, G.Adj u v → u ∈ C ∨ lionBlockedEdge p q u v) := by
  simp only [lionClearedStep, Finset.mem_compl, mem_lionContamStep_iff]
  constructor
  · intro h
    by_cases hq : v ∈ lionPositions q
    · exact Or.inl hq
    · right
      have hnot : ¬ (v ∉ C ∨ ∃ u, u ∉ C ∧ G.Adj u v ∧ ¬ lionBlockedEdge p q u v) :=
        fun h' ↦ h ⟨hq, h'⟩
      push Not at hnot
      refine ⟨hnot.1, fun u huv ↦ ?_⟩
      by_cases hu : u ∈ C
      · exact Or.inl hu
      · exact Or.inr (hnot.2 u hu huv)
  · rintro (hq | ⟨hvC, hadj⟩) ⟨hnq, hv | ⟨u, huC, huv, hnb⟩⟩
    · exact hnq hq
    · exact hnq hq
    · exact hv hvC
    · exact (hadj u huv).elim huC hnb

/-- Every vertex occupied by a lion after a step is cleared. -/
lemma lionPositions_subset_lionClearedStep (G : SimpleGraph V) {l : ℕ}
    (C : Finset V) (p q : Fin l → V) :
    lionPositions q ⊆ lionClearedStep G C p q := fun _ hv ↦
  mem_lionClearedStep_iff.mpr (Or.inl hv)

/-- Every lion's destination vertex is cleared after a step. -/
@[simp]
lemma apply_mem_lionClearedStep (G : SimpleGraph V) {l : ℕ}
    (C : Finset V) (p q : Fin l → V) (i : Fin l) :
    q i ∈ lionClearedStep G C p q :=
  lionPositions_subset_lionClearedStep G C p q (apply_mem_lionPositions q i)

/-- Once the entire graph is cleared, it remains completely cleared after any step. -/
@[simp]
lemma lionClearedStep_univ (G : SimpleGraph V) {l : ℕ} (p q : Fin l → V) :
    lionClearedStep G Finset.univ p q = Finset.univ := by
  simp [lionClearedStep_eq_compl]

/-- One-step contamination is monotone in the prior contaminated set. -/
@[gcongr]
lemma lionContamStep_mono (G : SimpleGraph V) {l : ℕ} {K₁ K₂ : Finset V}
    (hK : K₁ ⊆ K₂) (p q : Fin l → V) :
    lionContamStep G K₁ p q ⊆ lionContamStep G K₂ p q := by
  intro v hv
  rw [mem_lionContamStep_iff] at hv ⊢
  refine ⟨hv.1, hv.2.imp (fun h ↦ hK h) ?_⟩
  rintro ⟨u, hu, huv, hnb⟩
  exact ⟨u, hK hu, huv, hnb⟩

/-- One-step clearing is monotone in the prior cleared set. -/
@[gcongr]
lemma lionClearedStep_mono (G : SimpleGraph V) {l : ℕ} {C₁ C₂ : Finset V}
    (hC : C₁ ⊆ C₂) (p q : Fin l → V) :
    lionClearedStep G C₁ p q ⊆ lionClearedStep G C₂ p q := by
  rw [lionClearedStep_eq_compl, lionClearedStep_eq_compl]
  exact Finset.compl_subset_compl.mpr
    (lionContamStep_mono G (Finset.compl_subset_compl.mpr hC) p q)

/-- If a vertex `v` is cleared after the transition `p ↦ q` and is occupied neither before nor
after the turn, then `v` and all of its neighbors in `G` were already cleared before the turn.
This is the key bridge relating Lions and Contamination to Zero-Visibility search. -/
theorem mem_lionClearedStep_of_notMem_positions {G : SimpleGraph V} {l : ℕ}
    {C : Finset V} {p q : Fin l → V} {v : V}
    (hv : v ∈ lionClearedStep G C p q)
    (hp : v ∉ lionPositions p) (hq : v ∉ lionPositions q) :
    v ∈ C ∧ ∀ u, G.Adj u v → u ∈ C := by
  rcases mem_lionClearedStep_iff.mp hv with hvq | ⟨hvC, hadj⟩
  · exact absurd hvq hq
  · refine ⟨hvC, fun u huv ↦ ?_⟩
    rcases hadj u huv with huC | ⟨i, ⟨_, hqi⟩ | ⟨hpi, _⟩⟩
    · exact huC
    · exact absurd (mem_lionPositions_iff.mpr ⟨i, hqi⟩) hq
    · exact absurd (mem_lionPositions_iff.mpr ⟨i, hpi⟩) hp

/-- Monotonic single-lion sweep lemma: suppose every unoccupied vertex in `C` has all of its
neighbors in `C`, and a single lion `j` moves from `p j` to `q j` while every other lion remains
stationary, with every neighbor of `p j` other than `q j` already in `C`. Then every vertex of
`insert (q j) C` is cleared after the move. -/
theorem insert_subset_lionClearedStep_of_single_move {G : SimpleGraph V} {l : ℕ}
    {C : Finset V} {p q : Fin l → V} {j : Fin l}
    (hother : ∀ i, i ≠ j → q i = p i)
    (hclosed : ∀ u ∈ C, u ∉ lionPositions p → ∀ w, G.Adj w u → w ∈ C)
    (hmove : ∀ w, G.Adj w (p j) → w ≠ q j → w ∈ C) :
    insert (q j) C ⊆ lionClearedStep G C p q := by
  intro v hv
  rw [mem_lionClearedStep_iff]
  rcases Finset.mem_insert.mp hv with rfl | hvC
  · exact Or.inl (apply_mem_lionPositions q j)
  · by_cases hvj : v = p j
    · subst hvj
      refine Or.inr ⟨hvC, fun w hw ↦ ?_⟩
      by_cases hwq : w = q j
      · exact Or.inr ⟨j, Or.inr ⟨rfl, hwq.symm⟩⟩
      · exact Or.inl (hmove w hw hwq)
    · by_cases hvp : v ∈ lionPositions p
      · rcases mem_lionPositions_iff.mp hvp with ⟨i, rfl⟩
        have hij : i ≠ j := fun h ↦ hvj (congrArg p h)
        exact Or.inl (mem_lionPositions_iff.mpr ⟨i, hother i hij⟩)
      · exact Or.inr ⟨hvC, fun w hw ↦ Or.inl (hclosed v hvC hvp w hw)⟩

end Step

/-! ### Strategies, trajectories, and the lion number -/

section Strategy

variable {V : Type*}

/-- A `T`-turn sequence `p : Fin (T + 1) → Fin l → V` of configurations of `l` lions is a legal
lion strategy on `G` if every consecutive transition is a legal lion move. -/
def IsLionStrategy (G : SimpleGraph V) (T l : ℕ) (p : Fin (T + 1) → Fin l → V) : Prop :=
  ∀ k : Fin T, IsLegalLionMove G (p k.castSucc) (p k.succ)

/-- Characterization of legal `T`-turn lion strategies `IsLionStrategy G T l p`. -/
lemma isLionStrategy_iff (G : SimpleGraph V) (T l : ℕ) (p : Fin (T + 1) → Fin l → V) :
    IsLionStrategy G T l p ↔ ∀ k : Fin T, IsLegalLionMove G (p k.castSucc) (p k.succ) := by rfl

variable [Fintype V] [DecidableEq V]

/-- The set of contaminated vertices at time `k : Fin (T + 1)` under lion strategy `p`.
Initially every vertex outside `lionPositions (p 0)` is contaminated, and each subsequent step
applies `lionContamStep`. -/
noncomputable def lionContamAt (G : SimpleGraph V) {T l : ℕ}
    (p : Fin (T + 1) → Fin l → V) : Fin (T + 1) → Finset V :=
  Fin.induction (lionPositions (p 0))ᶜ fun k ih ↦
    lionContamStep G ih (p k.castSucc) (p k.succ)

/-- Initially, every vertex not occupied by a lion in `p 0` is contaminated. -/
@[simp]
lemma lionContamAt_zero (G : SimpleGraph V) {T l : ℕ} (p : Fin (T + 1) → Fin l → V) :
    lionContamAt G p 0 = (lionPositions (p 0))ᶜ :=
  Fin.induction_zero _ _

/-- Recursive step of the contamination trajectory `lionContamAt G p`. -/
@[simp]
lemma lionContamAt_succ (G : SimpleGraph V) {T l : ℕ} (p : Fin (T + 1) → Fin l → V) (k : Fin T) :
    lionContamAt G p k.succ =
      lionContamStep G (lionContamAt G p k.castSucc) (p k.castSucc) (p k.succ) :=
  Fin.induction_succ _ _ k

/-- The set of cleared (contamination-free) vertices at time `k : Fin (T + 1)` under lion
strategy `p`. -/
noncomputable def lionClearedAt (G : SimpleGraph V) {T l : ℕ}
    (p : Fin (T + 1) → Fin l → V) (k : Fin (T + 1)) : Finset V :=
  (lionContamAt G p k)ᶜ

/-- At every step `k`, the cleared set is the complement of the contaminated set. -/
lemma lionClearedAt_eq_compl (G : SimpleGraph V) {T l : ℕ}
    (p : Fin (T + 1) → Fin l → V) (k : Fin (T + 1)) :
    lionClearedAt G p k = (lionContamAt G p k)ᶜ := by rfl

/-- Initially, the cleared set under `p` is the set of vertices occupied by lions in `p 0`. -/
@[simp]
lemma lionClearedAt_zero (G : SimpleGraph V) {T l : ℕ} (p : Fin (T + 1) → Fin l → V) :
    lionClearedAt G p 0 = lionPositions (p 0) := by
  simp [lionClearedAt]

/-- Recursive step of the cleared trajectory `lionClearedAt G p`. -/
@[simp]
lemma lionClearedAt_succ (G : SimpleGraph V) {T l : ℕ} (p : Fin (T + 1) → Fin l → V) (k : Fin T) :
    lionClearedAt G p k.succ =
      lionClearedStep G (lionClearedAt G p k.castSucc) (p k.castSucc) (p k.succ) := by
  simp [lionClearedAt, lionClearedStep]

/-- At every step `k`, every vertex currently occupied by a lion is cleared. -/
lemma lionPositions_subset_lionClearedAt (G : SimpleGraph V) {T l : ℕ}
    (p : Fin (T + 1) → Fin l → V) (k : Fin (T + 1)) :
    lionPositions (p k) ⊆ lionClearedAt G p k := by
  refine Fin.cases ?_ ?_ k
  · rw [lionClearedAt_zero]
  · intro j
    rw [lionClearedAt_succ]
    exact lionPositions_subset_lionClearedStep G _ _ _

/-- At every step `k`, every lion's current vertex is cleared. -/
@[simp]
lemma apply_mem_lionClearedAt (G : SimpleGraph V) {T l : ℕ}
    (p : Fin (T + 1) → Fin l → V) (k : Fin (T + 1)) (i : Fin l) :
    p k i ∈ lionClearedAt G p k :=
  lionPositions_subset_lionClearedAt G p k (apply_mem_lionPositions (p k) i)

/-- At step `k`, all contamination is eliminated if and only if every vertex of `G` is cleared. -/
lemma lionContamAt_eq_empty_iff_lionClearedAt_eq_univ (G : SimpleGraph V) {T l : ℕ}
    (p : Fin (T + 1) → Fin l → V) (k : Fin (T + 1)) :
    lionContamAt G p k = ∅ ↔ lionClearedAt G p k = Finset.univ := by
  rw [lionClearedAt_eq_compl, Finset.compl_eq_univ_iff]

/-- A `T`-turn strategy `p` of `l` lions is a winning strategy on `G` if it is legal and all
contamination is cleared by the final step `Fin.last T`. -/
def IsLionWin (G : SimpleGraph V) (T l : ℕ) (p : Fin (T + 1) → Fin l → V) : Prop :=
  IsLionStrategy G T l p ∧ lionContamAt G p (Fin.last T) = ∅

/-- Characterization of a winning `T`-turn lion strategy `IsLionWin G T l p`. -/
lemma isLionWin_iff (G : SimpleGraph V) (T l : ℕ) (p : Fin (T + 1) → Fin l → V) :
    IsLionWin G T l p ↔ IsLionStrategy G T l p ∧ lionContamAt G p (Fin.last T) = ∅ := by rfl

/-- `HasLionWin G l` holds if `l` lions admit a finite winning strategy on `G`. -/
def HasLionWin (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∃ (T : ℕ) (p : Fin (T + 1) → Fin l → V), IsLionWin G T l p

/-- Characterization of admitting an `l`-lion winning strategy `HasLionWin G l`. -/
lemma hasLionWin_iff (G : SimpleGraph V) (l : ℕ) :
    HasLionWin G l ↔ ∃ (T : ℕ) (p : Fin (T + 1) → Fin l → V), IsLionWin G T l p := by rfl

/-- Placing one lion on every vertex of a finite graph clears it in zero turns. -/
lemma hasLionWin_card (G : SimpleGraph V) : HasLionWin G (Fintype.card V) := by
  refine ⟨0, fun _ ↦ (Fintype.equivFin V).symm, fun k ↦ Fin.elim0 k, ?_⟩
  change lionContamAt G _ 0 = ∅
  rw [lionContamAt_zero, Finset.compl_eq_empty_iff]
  ext v
  simp only [mem_lionPositions_iff, Finset.mem_univ, iff_true]
  exact ⟨Fintype.equivFin V v, Equiv.symm_apply_apply _ v⟩

/-- Every finite simple graph admits a winning lion strategy with finitely many lions. -/
theorem exists_hasLionWin (G : SimpleGraph V) : ∃ l : ℕ, HasLionWin G l :=
  ⟨Fintype.card V, hasLionWin_card G⟩

/-- The **lion number** $l(G)$ of a finite simple graph $G$: the minimum number of lions for which
there exists a winning strategy clearing $G$ of contamination. -/
noncomputable def lionNumber (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_hasLionWin G)

/-- The lion number is attained by a winning strategy. -/
theorem hasLionWin_lionNumber (G : SimpleGraph V) : HasLionWin G (lionNumber G) := by
  classical
  exact Nat.find_spec (exists_hasLionWin G)

/-- Any winning strategy with `l` lions witnesses `lionNumber G ≤ l`. -/
theorem lionNumber_le_of_hasLionWin {G : SimpleGraph V} {l : ℕ} (h : HasLionWin G l) :
    lionNumber G ≤ l := by
  classical
  exact Nat.find_min' (exists_hasLionWin G) h

/-- The lion number of a finite graph is at most its number of vertices. -/
theorem lionNumber_le_card (G : SimpleGraph V) : lionNumber G ≤ Fintype.card V :=
  lionNumber_le_of_hasLionWin (hasLionWin_card G)

/-- On an empty graph, zero lions suffice to clear the graph. -/
theorem lionNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : lionNumber G = 0 := by
  have hle := lionNumber_le_card G
  rw [Fintype.card_eq_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- With zero lions, contamination stays `Finset.univ` at every step. -/
private lemma lionContamAt_zero_lions (G : SimpleGraph V) {T : ℕ}
    (p : Fin (T + 1) → Fin 0 → V) (k : Fin (T + 1)) :
    lionContamAt G p k = Finset.univ := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    rw [lionContamAt_succ, ih]
    ext v
    simp [mem_lionContamStep_iff]

/-- On a nonempty finite graph, zero lions cannot clear the graph. -/
theorem not_hasLionWin_zero [Nonempty V] (G : SimpleGraph V) : ¬ HasLionWin G 0 := by
  rintro ⟨T, p, -, hwin⟩
  rw [lionContamAt_zero_lions G p (Fin.last T)] at hwin
  exact Finset.univ_nonempty.ne_empty hwin

/-- Every nonempty finite graph has lion number at least `1`. -/
theorem one_le_lionNumber [Nonempty V] (G : SimpleGraph V) : 1 ≤ lionNumber G := by
  by_contra h
  have h0 : lionNumber G = 0 := by omega
  have hwin := hasLionWin_lionNumber G
  rw [h0] at hwin
  exact not_hasLionWin_zero G hwin

/-- Padding a lion strategy with extra stationary lions placed at a fixed vertex `v₀` preserves
legality and does not increase contamination at any step. -/
private lemma lionContamAt_pad_subset (G : SimpleGraph V) {T l₁ l₂ : ℕ} (hle : l₁ ≤ l₂)
    (v₀ : V) (p : Fin (T + 1) → Fin l₁ → V) :
    let q : Fin (T + 1) → Fin l₂ → V := fun k i ↦
      if h : i.val < l₁ then p k ⟨i.val, h⟩ else v₀
    ∀ k : Fin (T + 1), lionContamAt G q k ⊆ lionContamAt G p k := by
  intro q k
  have hpos : ∀ m : Fin (T + 1), lionPositions (p m) ⊆ lionPositions (q m) := by
    intro m v hv
    rcases mem_lionPositions_iff.mp hv with ⟨i, rfl⟩
    refine mem_lionPositions_iff.mpr ⟨⟨i.val, lt_of_lt_of_le i.isLt hle⟩, ?_⟩
    simp [q, i.isLt]
  have hblock : ∀ (m : Fin T) (u v : V),
      lionBlockedEdge (p m.castSucc) (p m.succ) u v →
      lionBlockedEdge (q m.castSucc) (q m.succ) u v := by
    intro m u v ⟨i, hi⟩
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hle⟩, ?_⟩
    simpa [q, i.isLt] using hi
  refine Fin.induction ?_ ?_ k
  · rw [lionContamAt_zero, lionContamAt_zero]
    exact Finset.compl_subset_compl.mpr (hpos 0)
  · intro m ih v hv
    rw [lionContamAt_succ, mem_lionContamStep_iff] at hv ⊢
    refine ⟨fun hvp ↦ hv.1 (hpos m.succ hvp), ?_⟩
    rcases hv.2 with hvK | ⟨u, huK, huv, hnb⟩
    · exact Or.inl (ih hvK)
    · exact Or.inr ⟨u, ih huK, huv, fun hb ↦ hnb (hblock m u v hb)⟩

/-- On a nonempty finite graph, admitting a winning strategy is monotone in the number of lions. -/
theorem hasLionWin_mono [Nonempty V] {G : SimpleGraph V} {l₁ l₂ : ℕ}
    (hle : l₁ ≤ l₂) (h : HasLionWin G l₁) : HasLionWin G l₂ := by
  rcases h with ⟨T, p, hstrat, hwin⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let q : Fin (T + 1) → Fin l₂ → V := fun k i ↦
    if h : i.val < l₁ then p k ⟨i.val, h⟩ else v₀
  refine ⟨T, q, ?_, ?_⟩
  · intro k i
    dsimp only [q]
    split_ifs with hi
    · exact hstrat k ⟨i.val, hi⟩
    · exact Or.inl rfl
  · have hsub := lionContamAt_pad_subset G hle v₀ p (Fin.last T)
    rw [hwin, Finset.subset_empty] at hsub
    exact hsub

/-- On a nonempty finite graph, `lionNumber G ≤ l` iff `l` lions have a winning strategy. -/
theorem lionNumber_le_iff [Nonempty V] {G : SimpleGraph V} {l : ℕ} :
    lionNumber G ≤ l ↔ HasLionWin G l :=
  ⟨fun h ↦ hasLionWin_mono h (hasLionWin_lionNumber G), lionNumber_le_of_hasLionWin⟩

end Strategy

/-! ### Graph isomorphism invariance -/

section Iso

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private lemma lionContamStep_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {l : ℕ} (K : Finset V) (p q : Fin l → V) :
    lionContamStep H (K.map e.toEquiv.toEmbedding) (e ∘ p) (e ∘ q) =
      (lionContamStep G K p q).map e.toEquiv.toEmbedding := by
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  simp only [mem_lionContamStep_iff, Finset.mem_map, Equiv.toEmbedding_apply,
    RelIso.coe_fn_toEquiv, mem_lionPositions_iff, Function.comp_apply,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨w', ⟨u, huK, rfl⟩, huv, hnb⟩
    refine ⟨u, huK, e.map_rel_iff.mp huv, ?_⟩
    rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hnb ⟨i, Or.inl ⟨congrArg e h1, congrArg e h2⟩⟩
    · exact hnb ⟨i, Or.inr ⟨congrArg e h1, congrArg e h2⟩⟩
  · rintro ⟨u, huK, huv, hnb⟩
    refine ⟨e u, ⟨u, huK, rfl⟩, e.map_rel_iff.mpr huv, ?_⟩
    rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hnb ⟨i, Or.inl ⟨e.injective h1, e.injective h2⟩⟩
    · exact hnb ⟨i, Or.inr ⟨e.injective h1, e.injective h2⟩⟩

private lemma lionContamAt_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T l : ℕ} (p : Fin (T + 1) → Fin l → V) (k : Fin (T + 1)) :
    lionContamAt H (fun m ↦ e ∘ p m) k =
      (lionContamAt G p k).map e.toEquiv.toEmbedding := by
  refine Fin.induction ?_ ?_ k
  · rw [lionContamAt_zero, lionContamAt_zero]
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    simp only [Finset.mem_compl, mem_lionPositions_iff, Function.comp_apply,
      EmbeddingLike.apply_eq_iff_eq, Finset.mem_map, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv, exists_eq_right]
  · intro m ih
    rw [lionContamAt_succ, lionContamAt_succ, ih]
    exact lionContamStep_map_iso e _ _ _

private lemma hasLionWin_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {l : ℕ}
    (h : HasLionWin G l) : HasLionWin H l := by
  rcases h with ⟨T, p, hstrat, hwin⟩
  refine ⟨T, fun m ↦ e ∘ p m, ?_, ?_⟩
  · intro k i
    exact (hstrat k i).imp (congrArg e) (e.map_rel_iff.mpr)
  · rw [lionContamAt_map_iso e p (Fin.last T), hwin, Finset.map_empty]

/-- Graph isomorphisms preserve the existence of an `l`-lion winning strategy. -/
theorem Iso.hasLionWin_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {l : ℕ} :
    HasLionWin G l ↔ HasLionWin H l :=
  ⟨hasLionWin_of_iso e, hasLionWin_of_iso e.symm⟩

/-- Isomorphic finite simple graphs have equal lion numbers. -/
theorem Iso.lionNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    lionNumber H = lionNumber G :=
  le_antisymm
    (lionNumber_le_of_hasLionWin ((Iso.hasLionWin_iff e).mp (hasLionWin_lionNumber G)))
    (lionNumber_le_of_hasLionWin ((Iso.hasLionWin_iff e).mpr (hasLionWin_lionNumber H)))

end Iso

/-! ### Exact evaluations on small complete graphs -/

section Examples

/-- The complete graph $K_2$ has lion number $1$: a single lion starting at $0$ and moving to $1$
blocks the unique edge $\{0, 1\}$, clearing both vertices in one turn. -/
theorem lionNumber_top_fin2 : lionNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
  refine le_antisymm ?_ (one_le_lionNumber _)
  refine lionNumber_le_of_hasLionWin ⟨1, fun k _ ↦ k, ?_, ?_⟩
  · intro k i
    fin_cases k
    exact Or.inr (show (0 : Fin 2) ≠ 1 by decide)
  · change lionContamAt (⊤ : SimpleGraph (Fin 2)) (fun k _ ↦ k) (Fin.succ 0) = ∅
    rw [lionContamAt_succ]
    change lionContamStep (⊤ : SimpleGraph (Fin 2))
      (lionContamAt (⊤ : SimpleGraph (Fin 2)) (fun k _ ↦ k) 0) (fun _ ↦ 0) (fun _ ↦ 1) = ∅
    rw [lionContamAt_zero]
    ext v
    simp only [mem_lionContamStep_iff, mem_lionPositions_iff, Finset.mem_compl,
      Finset.notMem_empty, iff_false, not_and]
    intro hne hspread
    have hv0 : v = 0 := by
      fin_cases v
      · rfl
      · exfalso; exact hne ⟨0, rfl⟩
    subst hv0
    rcases hspread with h0 | ⟨u, hu, huv, hnb⟩
    · exact h0 ⟨0, rfl⟩
    · have hu1 : u = 1 := by
        fin_cases u
        · exact absurd rfl huv
        · rfl
      subst hu1
      exact hnb ⟨0, Or.inr ⟨rfl, rfl⟩⟩

/-- With a single lion on $K_3$, at least two vertices remain contaminated at every step. -/
private lemma card_lionContamAt_top_fin3_ge_two {T : ℕ}
    (p : Fin (T + 1) → Fin 1 → Fin 3) (k : Fin (T + 1)) :
    2 ≤ (lionContamAt (⊤ : SimpleGraph (Fin 3)) p k).card := by
  refine Fin.induction ?_ ?_ k
  · rw [lionContamAt_zero, Finset.card_compl, Fintype.card_fin]
    have hcard : (lionPositions (p 0)).card ≤ 1 := card_lionPositions_le (p 0)
    omega
  · intro m ih
    rw [lionContamAt_succ]
    set b : Fin 3 := p m.succ 0
    have hsub : (Finset.univ.erase b) ⊆
        lionContamStep (⊤ : SimpleGraph (Fin 3))
          (lionContamAt (⊤ : SimpleGraph (Fin 3)) p m.castSucc)
          (p m.castSucc) (p m.succ) := by
      intro v hv
      have hvb : v ≠ b := Finset.ne_of_mem_erase hv
      rw [mem_lionContamStep_iff]
      refine ⟨?_, ?_⟩
      · intro hvp
        rcases mem_lionPositions_iff.mp hvp with ⟨i, hi⟩
        exact hvb (by simpa [b, Fin.eq_zero i] using hi.symm)
      · by_cases hvK : v ∈ lionContamAt (⊤ : SimpleGraph (Fin 3)) p m.castSucc
        · exact Or.inl hvK
        · right
          have hex : ∃ u ∈ lionContamAt (⊤ : SimpleGraph (Fin 3)) p m.castSucc, u ≠ b := by
            by_contra hnone
            push Not at hnone
            have hle : (lionContamAt (⊤ : SimpleGraph (Fin 3)) p m.castSucc).card ≤ 1 := by
              calc (lionContamAt (⊤ : SimpleGraph (Fin 3)) p m.castSucc).card
                  ≤ ({b} : Finset (Fin 3)).card :=
                    Finset.card_le_card fun u hu ↦ Finset.mem_singleton.mpr (hnone u hu)
                _ = 1 := Finset.card_singleton b
            omega
          rcases hex with ⟨u, huK, hub⟩
          refine ⟨u, huK, ?_, ?_⟩
          · exact fun huv ↦ hvK (huv ▸ huK)
          · rintro ⟨i, ⟨_, h2⟩ | ⟨_, h2⟩⟩
            · exact hvb (by simpa [b, Fin.eq_zero i] using h2.symm)
            · exact hub (by simpa [b, Fin.eq_zero i] using h2.symm)
    calc 2 = (Finset.univ.erase b : Finset (Fin 3)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card hsub

/-- The complete graph $K_3$ has lion number $2$: two lions clear $K_3$ in one turn by moving one
lion from $0$ to $2$ while the other stays at $1$, whereas one lion leaves at least two vertices
contaminated at every turn. -/
theorem lionNumber_top_fin3 : lionNumber (⊤ : SimpleGraph (Fin 3)) = 2 := by
  refine le_antisymm ?_ ?_
  · let p : Fin 2 → Fin 2 → Fin 3
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 2
      | 1, 1 => 1
    refine lionNumber_le_of_hasLionWin ⟨1, p, ?_, ?_⟩
    · intro k i
      fin_cases k
      fin_cases i
      · exact Or.inr (show (0 : Fin 3) ≠ 2 by decide)
      · exact Or.inl rfl
    · rw [lionContamAt_eq_empty_iff_lionClearedAt_eq_univ]
      change lionClearedAt (⊤ : SimpleGraph (Fin 3)) p (Fin.succ 0) = Finset.univ
      rw [lionClearedAt_succ]
      change lionClearedStep (⊤ : SimpleGraph (Fin 3))
        (lionClearedAt (⊤ : SimpleGraph (Fin 3)) p 0) (p 0) (p 1) = Finset.univ
      rw [lionClearedAt_zero]
      have hsub : insert (p 1 0) (lionPositions (p 0)) ⊆
          lionClearedStep (⊤ : SimpleGraph (Fin 3)) (lionPositions (p 0)) (p 0) (p 1) := by
        refine insert_subset_lionClearedStep_of_single_move (j := 0) ?_ ?_ ?_
        · intro i hi
          fin_cases i
          · exact absurd rfl hi
          · rfl
        · intro u hu hnot
          exact absurd hu hnot
        · intro w _ hwq
          fin_cases w
          · exact apply_mem_lionPositions (p 0) 0
          · exact apply_mem_lionPositions (p 0) 1
          · exact absurd rfl hwq
      refine Finset.eq_univ_iff_forall.mpr fun v ↦ hsub ?_
      fin_cases v
      · exact Finset.mem_insert_of_mem (apply_mem_lionPositions (p 0) 0)
      · exact Finset.mem_insert_of_mem (apply_mem_lionPositions (p 0) 1)
      · exact Finset.mem_insert_self _ _
  · by_contra hlt
    have hle1 : lionNumber (⊤ : SimpleGraph (Fin 3)) ≤ 1 := by omega
    have hwin1 : HasLionWin (⊤ : SimpleGraph (Fin 3)) 1 := lionNumber_le_iff.mp hle1
    rcases hwin1 with ⟨T, p, -, hwin⟩
    have hcard := card_lionContamAt_top_fin3_ge_two p (Fin.last T)
    rw [hwin, Finset.card_empty] at hcard
    omega

end Examples

end PaperLib.SimpleGraph
