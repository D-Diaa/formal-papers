/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Two-Distance Graphs, Metric Lower Bounds, and Diameter Conjecture

This module develops the **$2$-distance graph** `SimpleGraph.twoDistanceGraph` ($D_2(G)$) of an
undirected simple graph $G = (V, E)$, its functorial and complement duality API, general
walk-lifting and ceiling half-diameter lower bounds, and the canonical open conjecture predicate
`SimpleGraph.TwoDistanceDiamConjecture` (Jafari and Musawi 2024):

1. **Definition, basic properties, and complement coincidence**:
   `SimpleGraph.twoDistanceGraph`, `SimpleGraph.twoDistanceGraph_def`,
   `SimpleGraph.twoDistanceGraph_adj`, `SimpleGraph.twoDistanceGraph_adj_iff_commonNeighbors`,
   `SimpleGraph.twoDistanceGraph_adj_iff_dist`, `SimpleGraph.Iso.twoDistanceGraph`,
   `SimpleGraph.twoDistanceGraph_bot`, `SimpleGraph.twoDistanceGraph_top`, and exact complement
   equality `SimpleGraph.twoDistanceGraph_eq_compl_of_ediam_le_two` ($D_2(G) = G^c$ whenever
   $\mathrm{ediam}(G) \le 2$, and $D_2(G^c) = G$ whenever $\mathrm{ediam}(G^c) \le 2$).
2. **Walk lifting and metric lower bounds**:
   `SimpleGraph.Walk.exists_walk_two_mul_length_of_twoDistanceGraph`,
   `SimpleGraph.edist_le_two_mul_edist_twoDistanceGraph`,
   `SimpleGraph.Reachable.of_twoDistanceGraph`, `SimpleGraph.Connected.of_twoDistanceGraph`,
   `SimpleGraph.Reachable.dist_le_two_mul_dist_twoDistanceGraph`,
   `SimpleGraph.Reachable.div_add_one_le_dist_twoDistanceGraph`,
   `SimpleGraph.Reachable.ceil_half_dist_le_dist_twoDistanceGraph`,
   `SimpleGraph.Connected.ceil_half_dist_le_dist_twoDistanceGraph`,
   `SimpleGraph.ediam_le_two_mul_ediam_twoDistanceGraph`,
   `SimpleGraph.Connected.diam_le_two_mul_diam_twoDistanceGraph`,
   `SimpleGraph.Connected.div_add_one_le_diam_twoDistanceGraph`, and
   `SimpleGraph.Connected.ceil_half_diam_le_diam_twoDistanceGraph`.
3. **Upper-bound conjecture predicate and low-order witnesses**:
   `SimpleGraph.SatisfiesTwoDistanceDiamBound`, `SimpleGraph.TwoDistanceDiamConjecture`,
   `SimpleGraph.twoDistanceDiamConjecture_iff_finite`,
   `SimpleGraph.diam_twoDistanceGraph_cycle_five`,
   `SimpleGraph.not_connected_twoDistanceGraph_path_four`, and
   `SimpleGraph.satisfiesTwoDistanceDiamBound_path_four`.

## Main declarations

- `SimpleGraph.twoDistanceGraph`, `SimpleGraph.twoDistanceGraph_def`,
  `SimpleGraph.twoDistanceGraph_adj`, `SimpleGraph.twoDistanceGraph_adj_iff_commonNeighbors`,
  `SimpleGraph.twoDistanceGraph_adj_iff_dist`, `SimpleGraph.Iso.twoDistanceGraph`,
  `SimpleGraph.Iso.twoDistanceGraph_apply`, `SimpleGraph.Iso.twoDistanceGraph_symm_apply`,
  `SimpleGraph.twoDistanceGraph_bot`, `SimpleGraph.twoDistanceGraph_top`,
  `SimpleGraph.twoDistanceGraph_eq_compl_of_ediam_le_two`,
  `SimpleGraph.twoDistanceGraph_eq_compl_of_diam_eq_two`,
  `SimpleGraph.twoDistanceGraph_compl_eq_of_ediam_compl_le_two`,
  `SimpleGraph.twoDistanceGraph_compl_eq_of_diam_compl_eq_two`
- `SimpleGraph.Walk.exists_walk_two_mul_length_of_twoDistanceGraph`,
  `SimpleGraph.edist_le_two_mul_edist_twoDistanceGraph`,
  `SimpleGraph.Reachable.of_twoDistanceGraph`, `SimpleGraph.Connected.of_twoDistanceGraph`,
  `SimpleGraph.Reachable.dist_le_two_mul_dist_twoDistanceGraph`,
  `SimpleGraph.Reachable.div_add_one_le_dist_twoDistanceGraph`,
  `SimpleGraph.Reachable.ceil_half_dist_le_dist_twoDistanceGraph`,
  `SimpleGraph.Connected.ceil_half_dist_le_dist_twoDistanceGraph`,
  `SimpleGraph.ediam_le_two_mul_ediam_twoDistanceGraph`,
  `SimpleGraph.Connected.diam_le_two_mul_diam_twoDistanceGraph`,
  `SimpleGraph.Connected.div_add_one_le_diam_twoDistanceGraph`,
  `SimpleGraph.Connected.ceil_half_diam_le_diam_twoDistanceGraph`
- `SimpleGraph.SatisfiesTwoDistanceDiamBound`, `SimpleGraph.satisfiesTwoDistanceDiamBound_def`,
  `SimpleGraph.satisfiesTwoDistanceDiamBound_iff`,
  `SimpleGraph.Iso.satisfiesTwoDistanceDiamBound_iff`, `SimpleGraph.TwoDistanceDiamConjecture`,
  `SimpleGraph.twoDistanceDiamConjecture_def`, `SimpleGraph.twoDistanceDiamConjecture_iff`,
  `SimpleGraph.twoDistanceDiamConjecture_iff_finite`,
  `SimpleGraph.diam_twoDistanceGraph_cycle_five`,
  `SimpleGraph.not_connected_twoDistanceGraph_path_four`,
  `SimpleGraph.satisfiesTwoDistanceDiamBound_path_four`
-/

namespace SimpleGraph

/-! ### 1. Definition, Basic Properties, and Complement Duality -/

section TwoDistanceGraphDef

variable {V W : Type*}

/-- The **$2$-distance graph** $D_2(G)$ of a simple graph `G : SimpleGraph V`: two vertices are
adjacent in `G.twoDistanceGraph` if and only if their extended shortest-path distance in `G` is
equal to `2`. -/
@[expose] public def twoDistanceGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.edist u v = 2
  symm.symm _ _ h := by rwa [edist_comm]
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Definitional unfolding of `SimpleGraph.twoDistanceGraph`. -/
public theorem twoDistanceGraph_def (G : SimpleGraph V) :
    G.twoDistanceGraph.Adj = fun u v ↦ G.edist u v = 2 := rfl

/-- Adjacency characterization in `SimpleGraph.twoDistanceGraph`: two vertices are adjacent iff
their extended distance in `G` equals `2`. -/
@[simp, grind =]
public theorem twoDistanceGraph_adj (G : SimpleGraph V) (u v : V) :
    G.twoDistanceGraph.Adj u v ↔ G.edist u v = 2 := Iff.rfl

/-- Adjacency in `G.twoDistanceGraph` via distinctness, non-adjacency in `G`, and existence of a
common neighbor in `G`. -/
public theorem twoDistanceGraph_adj_iff_commonNeighbors (G : SimpleGraph V) (u v : V) :
    G.twoDistanceGraph.Adj u v ↔
      u ≠ v ∧ ¬ G.Adj u v ∧ (G.commonNeighbors u v).Nonempty :=
  edist_eq_two_iff

/-- Adjacency in `G.twoDistanceGraph` via the natural-valued shortest-path distance `G.dist u v = 2`
(valid without connectedness because disconnected pairs evaluate to `0 ≠ 2`). -/
public theorem twoDistanceGraph_adj_iff_dist (G : SimpleGraph V) (u v : V) :
    G.twoDistanceGraph.Adj u v ↔ G.dist u v = 2 := by
  rw [twoDistanceGraph_adj, dist, ENat.toNat_eq_iff (by norm_num)]
  rfl

/-- Any graph isomorphism `e : G ≃g H` induces a graph isomorphism
`G.twoDistanceGraph ≃g H.twoDistanceGraph`. -/
@[expose] public def Iso.twoDistanceGraph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.twoDistanceGraph ≃g H.twoDistanceGraph where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [twoDistanceGraph_adj, RelIso.coe_fn_toEquiv, e.edist_eq]

/-- Forward evaluation of `SimpleGraph.Iso.twoDistanceGraph`. -/
@[simp, grind =]
public theorem Iso.twoDistanceGraph_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u : V) : e.twoDistanceGraph u = e u := rfl

/-- Inverse evaluation of `SimpleGraph.Iso.twoDistanceGraph`. -/
@[simp, grind =]
public theorem Iso.twoDistanceGraph_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (w : W) : e.twoDistanceGraph.symm w = e.symm w := rfl

/-- The $2$-distance graph of the edgeless graph `⊥` is `⊥`. -/
@[simp]
public theorem twoDistanceGraph_bot (V : Type*) : (⊥ : SimpleGraph V).twoDistanceGraph = ⊥ := by
  ext u v
  simp only [twoDistanceGraph_adj, bot_adj, iff_false]
  by_cases huv : u = v
  · subst huv; simp
  · rw [edist_bot_of_ne huv]; simp

/-- The $2$-distance graph of the complete graph `⊤` is `⊥`. -/
@[simp]
public theorem twoDistanceGraph_top (V : Type*) : (⊤ : SimpleGraph V).twoDistanceGraph = ⊥ := by
  ext u v
  simp only [twoDistanceGraph_adj, bot_adj, iff_false]
  by_cases huv : u = v
  · subst huv; simp
  · rw [edist_top_of_ne huv]; simp

/-- Whenever `G.ediam ≤ 2`, the $2$-distance graph `G.twoDistanceGraph` coincides with the graph
complement `Gᶜ`. -/
public theorem twoDistanceGraph_eq_compl_of_ediam_le_two {G : SimpleGraph V} (hG : G.ediam ≤ 2) :
    G.twoDistanceGraph = Gᶜ := by
  ext u v
  rw [twoDistanceGraph_adj, compl_adj]
  constructor
  · intro h
    refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
    · subst heq; simp at h
    · rw [edist_eq_one_iff_adj.mpr hadj] at h; simp at h
  · rintro ⟨hne, hnadj⟩
    refine le_antisymm (G.edist_le_ediam.trans hG) ?_
    by_contra! hlt
    have hlt' : G.edist u v < (1 : ℕ∞) + 1 := by simpa only [one_add_one_eq_two] using hlt
    have hle1 : G.edist u v ≤ 1 := (ENat.lt_add_one_iff (by simp)).mp hlt'
    rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | heq
    · exact hnadj hadj
    · exact hne heq

/-- Whenever `G.diam = 2`, the $2$-distance graph `G.twoDistanceGraph` coincides with `Gᶜ`. -/
public theorem twoDistanceGraph_eq_compl_of_diam_eq_two {G : SimpleGraph V} (hG : G.diam = 2) :
    G.twoDistanceGraph = Gᶜ := by
  apply twoDistanceGraph_eq_compl_of_ediam_le_two
  rw [diam, ENat.toNat_eq_iff (by norm_num)] at hG
  exact hG.le

/-- Whenever `(Gᶜ).ediam ≤ 2`, the $2$-distance graph `(Gᶜ).twoDistanceGraph` equals `G`. -/
public theorem twoDistanceGraph_compl_eq_of_ediam_compl_le_two {G : SimpleGraph V}
    (hG : Gᶜ.ediam ≤ 2) : Gᶜ.twoDistanceGraph = G :=
  (twoDistanceGraph_eq_compl_of_ediam_le_two hG).trans (compl_compl G)

/-- Whenever `(Gᶜ).diam = 2`, the $2$-distance graph `(Gᶜ).twoDistanceGraph` equals `G`. -/
public theorem twoDistanceGraph_compl_eq_of_diam_compl_eq_two {G : SimpleGraph V}
    (hG : Gᶜ.diam = 2) : Gᶜ.twoDistanceGraph = G :=
  (twoDistanceGraph_eq_compl_of_diam_eq_two hG).trans (compl_compl G)

end TwoDistanceGraphDef

/-! ### 2. Walk Lifting and Metric Diameter Lower Bounds -/

section LowerBound

variable {V : Type*}

/-- Every walk of length `k` in `G.twoDistanceGraph` lifts to a walk of length `2 * k` in `G`
between the same endpoints. -/
public theorem Walk.exists_walk_two_mul_length_of_twoDistanceGraph {G : SimpleGraph V} {u v : V}
    (p : G.twoDistanceGraph.Walk u v) : ∃ q : G.Walk u v, q.length = 2 * p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z hxy p' ih =>
    obtain ⟨_, _, w, hw⟩ := (twoDistanceGraph_adj_iff_commonNeighbors G x y).mp hxy
    rw [mem_commonNeighbors] at hw
    obtain ⟨q', hq'⟩ := ih
    refine ⟨.cons hw.1 (.cons hw.2.symm q'), ?_⟩
    simp only [Walk.length_cons, hq']
    ring

/-- Pairwise extended distance lower bound: `G.edist u v ≤ 2 * G.twoDistanceGraph.edist u v` for all
`u, v : V`. -/
public theorem edist_le_two_mul_edist_twoDistanceGraph (G : SimpleGraph V) (u v : V) :
    G.edist u v ≤ 2 * G.twoDistanceGraph.edist u v := by
  by_cases htop : G.twoDistanceGraph.edist u v = ⊤
  · rw [htop, ENat.mul_top (by norm_num)]
    exact le_top
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
    obtain ⟨q, hq⟩ := Walk.exists_walk_two_mul_length_of_twoDistanceGraph p
    calc G.edist u v
        ≤ (q.length : ℕ∞) := q.edist_le
      _ = ((2 * p.length : ℕ) : ℕ∞) := by rw [hq]
      _ = 2 * (p.length : ℕ∞) := by push_cast; rfl
      _ = 2 * G.twoDistanceGraph.edist u v := by rw [hp]

/-- Reachability in `G.twoDistanceGraph` implies reachability in `G`. -/
theorem Reachable.of_twoDistanceGraph {G : SimpleGraph V} {u v : V}
    (h : G.twoDistanceGraph.Reachable u v) : G.Reachable u v := by
  obtain ⟨p⟩ := h
  obtain ⟨q, _⟩ := Walk.exists_walk_two_mul_length_of_twoDistanceGraph p
  exact ⟨q⟩

/-- Connectedness of `G.twoDistanceGraph` implies connectedness of `G`. -/
theorem Connected.of_twoDistanceGraph {G : SimpleGraph V} (h : G.twoDistanceGraph.Connected) :
    G.Connected := by
  have := h.nonempty
  exact Connected.mk fun u v ↦ (h u v).of_twoDistanceGraph

/-- Pairwise natural-valued distance inequality when `u` and `v` are reachable in
`G.twoDistanceGraph`: `G.dist u v ≤ 2 * G.twoDistanceGraph.dist u v`. -/
theorem Reachable.dist_le_two_mul_dist_twoDistanceGraph {G : SimpleGraph V} {u v : V}
    (h : G.twoDistanceGraph.Reachable u v) : G.dist u v ≤ 2 * G.twoDistanceGraph.dist u v := by
  have hed := edist_le_two_mul_edist_twoDistanceGraph G u v
  rw [← h.coe_dist_eq_edist, ← h.of_twoDistanceGraph.coe_dist_eq_edist] at hed
  exact_mod_cast hed

/-- Natural ceiling lower bound `(G.dist u v + 1) / 2 ≤ G.twoDistanceGraph.dist u v` when `u` and
`v` are reachable in `G.twoDistanceGraph`. -/
theorem Reachable.div_add_one_le_dist_twoDistanceGraph {G : SimpleGraph V} {u v : V}
    (h : G.twoDistanceGraph.Reachable u v) :
    (G.dist u v + 1) / 2 ≤ G.twoDistanceGraph.dist u v := by
  have := h.dist_le_two_mul_dist_twoDistanceGraph
  omega

/-- Real ceiling lower bound `⌈(1 / 2 : ℝ) * G.dist u v⌉₊ ≤ G.twoDistanceGraph.dist u v` when `u`
and `v` are reachable in `G.twoDistanceGraph`. -/
theorem Reachable.ceil_half_dist_le_dist_twoDistanceGraph {G : SimpleGraph V} {u v : V}
    (h : G.twoDistanceGraph.Reachable u v) :
    ⌈(1 / 2 : ℝ) * G.dist u v⌉₊ ≤ G.twoDistanceGraph.dist u v := by
  rw [Nat.ceil_le]
  have hreal : (G.dist u v : ℝ) ≤ 2 * G.twoDistanceGraph.dist u v := by
    exact_mod_cast h.dist_le_two_mul_dist_twoDistanceGraph
  linarith

/-- Pairwise real ceiling lower bound `⌈(1 / 2 : ℝ) * G.dist u v⌉₊ ≤ G.twoDistanceGraph.dist u v`
for all `u, v : V` whenever `G.twoDistanceGraph` is connected. -/
theorem Connected.ceil_half_dist_le_dist_twoDistanceGraph {G : SimpleGraph V}
    (h : G.twoDistanceGraph.Connected) (u v : V) :
    ⌈(1 / 2 : ℝ) * G.dist u v⌉₊ ≤ G.twoDistanceGraph.dist u v :=
  (h u v).ceil_half_dist_le_dist_twoDistanceGraph

/-- Extended diameter lower bound: `G.ediam ≤ 2 * G.twoDistanceGraph.ediam` for any simple graph
`G`. -/
theorem ediam_le_two_mul_ediam_twoDistanceGraph (G : SimpleGraph V) :
    G.ediam ≤ 2 * G.twoDistanceGraph.ediam := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  refine (edist_le_two_mul_edist_twoDistanceGraph G u v).trans ?_
  gcongr
  exact edist_le_ediam

/-- Finite diameter inequality `G.diam ≤ 2 * G.twoDistanceGraph.diam` when `G.twoDistanceGraph` is
connected. -/
theorem Connected.diam_le_two_mul_diam_twoDistanceGraph {G : SimpleGraph V} [Finite V]
    (h : G.twoDistanceGraph.Connected) : G.diam ≤ 2 * G.twoDistanceGraph.diam := by
  have := h.nonempty
  have h1 : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp h.of_twoDistanceGraph
  have h2 : G.twoDistanceGraph.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp h
  have hed := ediam_le_two_mul_ediam_twoDistanceGraph G
  rw [← natCast_diam_eq_ediam_iff.mpr h1, ← natCast_diam_eq_ediam_iff.mpr h2] at hed
  exact_mod_cast hed

/-- Natural ceiling diameter lower bound `(G.diam + 1) / 2 ≤ G.twoDistanceGraph.diam` when `V` is
finite and `G.twoDistanceGraph` is connected. -/
theorem Connected.div_add_one_le_diam_twoDistanceGraph {G : SimpleGraph V} [Finite V]
    (h : G.twoDistanceGraph.Connected) : (G.diam + 1) / 2 ≤ G.twoDistanceGraph.diam := by
  have := h.diam_le_two_mul_diam_twoDistanceGraph
  omega

/-- Real ceiling diameter lower bound `⌈(1 / 2 : ℝ) * G.diam⌉₊ ≤ G.twoDistanceGraph.diam` when `V`
is finite and `G.twoDistanceGraph` is connected. -/
theorem Connected.ceil_half_diam_le_diam_twoDistanceGraph {G : SimpleGraph V} [Finite V]
    (h : G.twoDistanceGraph.Connected) : ⌈(1 / 2 : ℝ) * G.diam⌉₊ ≤ G.twoDistanceGraph.diam := by
  rw [Nat.ceil_le]
  have hreal : (G.diam : ℝ) ≤ 2 * G.twoDistanceGraph.diam := by
    exact_mod_cast h.diam_le_two_mul_diam_twoDistanceGraph
  linarith

end LowerBound

/-! ### 3. Upper-Bound Conjecture Predicate and Low-Order Witnesses -/

section ConjectureAndWitnesses

variable {V W : Type*}

/-- A simple graph `G` satisfies the **$2$-distance diameter upper bound** if whenever
`G.twoDistanceGraph` is connected, `G.twoDistanceGraph.ediam ≤ G.ediam + 2`. -/
def SatisfiesTwoDistanceDiamBound (G : SimpleGraph V) : Prop :=
  G.twoDistanceGraph.Connected → G.twoDistanceGraph.ediam ≤ G.ediam + 2

/-- Definitional expansion of `SimpleGraph.SatisfiesTwoDistanceDiamBound`. -/
theorem satisfiesTwoDistanceDiamBound_def (G : SimpleGraph V) :
    G.SatisfiesTwoDistanceDiamBound =
      (G.twoDistanceGraph.Connected → G.twoDistanceGraph.ediam ≤ G.ediam + 2) := rfl

/-- Characterization of `SimpleGraph.SatisfiesTwoDistanceDiamBound`. -/
@[simp, grind =]
theorem satisfiesTwoDistanceDiamBound_iff (G : SimpleGraph V) :
    G.SatisfiesTwoDistanceDiamBound ↔
      (G.twoDistanceGraph.Connected → G.twoDistanceGraph.ediam ≤ G.ediam + 2) := Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.SatisfiesTwoDistanceDiamBound`. -/
theorem Iso.satisfiesTwoDistanceDiamBound_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.SatisfiesTwoDistanceDiamBound ↔ H.SatisfiesTwoDistanceDiamBound := by
  have hed1 : G.ediam = H.ediam := by
    apply le_antisymm
    · refine ediam_le_of_edist_le fun u v ↦ ?_
      rw [← e.edist_eq u v]
      exact edist_le_ediam
    · refine ediam_le_of_edist_le fun u v ↦ ?_
      rw [← e.symm.edist_eq u v]
      exact edist_le_ediam
  have hed2 : G.twoDistanceGraph.ediam = H.twoDistanceGraph.ediam := by
    apply le_antisymm
    · refine ediam_le_of_edist_le fun u v ↦ ?_
      rw [← e.twoDistanceGraph.edist_eq u v]
      exact edist_le_ediam
    · refine ediam_le_of_edist_le fun u v ↦ ?_
      rw [← e.twoDistanceGraph.symm.edist_eq u v]
      exact edist_le_ediam
  rw [SimpleGraph.satisfiesTwoDistanceDiamBound_iff G,
    SimpleGraph.satisfiesTwoDistanceDiamBound_iff H,
    e.twoDistanceGraph.connected_iff, hed1, hed2]

/-- The **Jafari–Musawi $2$-distance diameter conjecture** (2024): every finite simple graph `G`
with `3 ≤ G.diam` satisfies `G.twoDistanceGraph.ediam ≤ G.ediam + 2` whenever `G.twoDistanceGraph`
is connected. -/
def TwoDistanceDiamConjecture : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), 3 ≤ G.diam → G.SatisfiesTwoDistanceDiamBound

/-- Definitional expansion of `SimpleGraph.TwoDistanceDiamConjecture`. -/
theorem twoDistanceDiamConjecture_def :
    TwoDistanceDiamConjecture =
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        3 ≤ G.diam → G.SatisfiesTwoDistanceDiamBound) := rfl

/-- Characterization of `SimpleGraph.TwoDistanceDiamConjecture`. -/
@[simp, grind =]
theorem twoDistanceDiamConjecture_iff :
    TwoDistanceDiamConjecture ↔
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        3 ≤ G.diam → G.SatisfiesTwoDistanceDiamBound) := Iff.rfl

/-- Universe-polymorphic `[Finite V]` equivalence for `SimpleGraph.TwoDistanceDiamConjecture`. -/
theorem twoDistanceDiamConjecture_iff_finite.{u} :
    TwoDistanceDiamConjecture ↔
      (∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        3 ≤ G.diam → G.SatisfiesTwoDistanceDiamBound) := by
  constructor
  · intro h V _ G hdiam
    obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin V
    let H : SimpleGraph (Fin n) := G.map eqv
    have iso : G ≃g H := Iso.map eqv G
    have hdiamH : 3 ≤ H.diam := by
      have hed : G.ediam = H.ediam := by
        apply le_antisymm
        · exact ediam_le_of_edist_le fun x y ↦ (iso.edist_eq x y).symm.le.trans edist_le_ediam
        · exact ediam_le_of_edist_le fun x y ↦ (iso.symm.edist_eq x y).symm.le.trans edist_le_ediam
      simpa [diam, hed] using hdiam
    exact (iso.satisfiesTwoDistanceDiamBound_iff).mpr (h H hdiamH)
  · intro h V _ G hdiam
    let iso : G ≃g G.map (Equiv.ulift.{u, 0}).symm := Iso.map (Equiv.ulift.{u, 0}).symm G
    have hdiamU : 3 ≤ (G.map (Equiv.ulift.{u, 0}).symm).diam := by
      have hed : G.ediam = (G.map (Equiv.ulift.{u, 0}).symm).ediam := by
        apply le_antisymm
        · exact ediam_le_of_edist_le fun x y ↦ (iso.edist_eq x y).symm.le.trans edist_le_ediam
        · exact ediam_le_of_edist_le fun x y ↦ (iso.symm.edist_eq x y).symm.le.trans edist_le_ediam
      simpa [diam, hed] using hdiam
    exact iso.satisfiesTwoDistanceDiamBound_iff.mpr (h (G.map (Equiv.ulift.{u, 0}).symm) hdiamU)

private lemma ediam_eq_two_fin_five (G : SimpleGraph (Fin 5))
    (a b : Fin 5) (hab : G.edist a b = 2)
    (hcov : ∀ u v : Fin 5, u ≠ v → ¬ G.Adj u v → ∃ w : Fin 5, G.Adj u w ∧ G.Adj v w) :
    G.ediam = 2 := by
  classical
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) (hab ▸ edist_le_ediam)
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · rw [edist_eq_one_iff_adj.mpr hadj]; exact one_le_two
    · exact ((edist_eq_two_iff).mpr ⟨huv, hadj, hcov u v huv hadj⟩).le

/-- Concrete diameter-$2$ witness: `(cycleGraph 5).twoDistanceGraph` has diameter `2`. -/
theorem diam_twoDistanceGraph_cycle_five : (cycleGraph 5).twoDistanceGraph.diam = 2 := by
  have hed5 : (cycleGraph 5).ediam = 2 :=
    ediam_eq_two_fin_five (cycleGraph 5) 0 2
      (edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide⟩⟩) (by decide)
  have hcompl : (cycleGraph 5).twoDistanceGraph = (cycleGraph 5)ᶜ :=
    twoDistanceGraph_eq_compl_of_ediam_le_two hed5.le
  rw [hcompl]
  have hed : (cycleGraph 5)ᶜ.ediam = 2 :=
    ediam_eq_two_fin_five (cycleGraph 5)ᶜ 0 1
      (edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨3, by decide⟩⟩) (by decide)
  rw [diam, hed, ENat.toNat_ofNat]

private lemma pathGraph_four_twoDistanceGraph_parity {u v : Fin 4}
    (p : (pathGraph 4).twoDistanceGraph.Walk u v) : u.val % 2 = v.val % 2 := by
  induction p with
  | nil => rfl
  | @cons x z _ hxz _ ih =>
    have hadj : (pathGraph 4).edist x z = 2 := hxz
    rw [edist_pathGraph] at hadj
    have hadj' : ((x.val : ℤ) - z.val).natAbs = 2 := by exact_mod_cast hadj
    have hxz_par : x.val % 2 = z.val % 2 := by omega
    exact hxz_par.trans ih

/-- Concrete disconnected-$D_2$ witness at diameter `3`: `(pathGraph 4).twoDistanceGraph` is not
connected (its vertex set splits into `{0, 2}` and `{1, 3}`). -/
theorem not_connected_twoDistanceGraph_path_four : ¬ (pathGraph 4).twoDistanceGraph.Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn 0 1
  have h01 := pathGraph_four_twoDistanceGraph_parity p
  simp at h01

/-- Concrete satisfaction witness: `pathGraph 4` satisfies
`SimpleGraph.SatisfiesTwoDistanceDiamBound` vacuously because `(pathGraph 4).twoDistanceGraph` is
disconnected. -/
theorem satisfiesTwoDistanceDiamBound_path_four :
    (pathGraph 4).SatisfiesTwoDistanceDiamBound := fun hconn ↦
  (not_connected_twoDistanceGraph_path_four hconn).elim

end ConjectureAndWitnesses

end SimpleGraph
