module

public import PaperLib.Combinatorics.ImpartialGame.Remoteness
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Finset.Order

/-!
# The Game of Graph Nim: Digraph Model, P/N Classification, and Subgraph Reduction

This module formalizes the impartial normal-play game of **Graph Nim** introduced by Williams
directly on Mathlib's canonical simple-graph carrier `SimpleGraph V` and `Digraph` impartial-game
framework:

1. **Bisimulation invariance for impartial game digraphs**:
   `Digraph.isPPosition_iff_of_bisimulation` and `Digraph.isNPosition_iff_of_bisimulation`, showing
   that any functional forward-backward move bisimulation between well-founded game digraphs
   preserves and reflects P-positions and N-positions even when non-injective.
2. **Graph Nim move digraph and termination**:
   `SimpleGraph.graphNimAdj` and `SimpleGraph.graphNimDigraph G`, whose vertices are weight
   assignments `w : G.edgeSet → ℕ` and whose arcs correspond to selecting a vertex `u : V` and
   removing non-negative integer weights summing to a positive integer from edges incident to `u`;
   strict total-weight decrease (`SimpleGraph.graphNimWeight_lt_of_adj`), well-foundedness of
   reverse play (`SimpleGraph.wellFounded_flip_graphNimDigraph`), and out-local finiteness
   (`SimpleGraph.isOutLocallyFinite_graphNimDigraph`) under `[Finite G.edgeSet]`.
3. **Losing/winning positions, symmetry, isolated-vertex deletion, and subgraph restriction**:
   `SimpleGraph.IsGraphNimLosing`, `SimpleGraph.IsGraphNimWinning`, sink and one- and two-move
   characterizations, graph isomorphism invariance (`SimpleGraph.Iso.isGraphNimLosing_iff`,
   `SimpleGraph.Iso.isGraphNimWinning_iff`), isolated-vertex deletion invariance
   (`SimpleGraph.isGraphNimLosing_iff_induce_nonisolated`,
   `SimpleGraph.isGraphNimWinning_iff_induce_nonisolated`), and
   `SimpleGraph.isGraphNimLosing_iff_restrict_of_eq_zero`, establishing that removing zero-weight
   edges yields an equivalent Graph Nim position.
4. **Concrete benchmarks**:
   `SimpleGraph.exists_top_fin_two_graphNim_witness` on `⊤ : SimpleGraph (Fin 2)`.

## Main declarations

- `Digraph.isPPosition_iff_of_bisimulation`, `Digraph.isNPosition_iff_of_bisimulation`
- `SimpleGraph.graphNimAdj`, `SimpleGraph.graphNimAdj_def`, `SimpleGraph.graphNimAdj_iff`,
  `SimpleGraph.graphNimDigraph`, `SimpleGraph.graphNimDigraph_adj`,
  `SimpleGraph.graphNimAdj_of_le_of_lt`, `SimpleGraph.graphNimAdj_single_edge`
- `SimpleGraph.graphNimWeight`, `SimpleGraph.graphNimWeight_lt_of_adj`,
  `SimpleGraph.wellFounded_flip_graphNimDigraph`,
  `SimpleGraph.isOutLocallyFinite_graphNimDigraph`
- `SimpleGraph.IsGraphNimLosing`, `SimpleGraph.isGraphNimLosing_def`,
  `SimpleGraph.isGraphNimLosing_iff`, `SimpleGraph.IsGraphNimWinning`,
  `SimpleGraph.isGraphNimWinning_def`, `SimpleGraph.isGraphNimWinning_iff`,
  `SimpleGraph.isGraphNimWinning_iff_not_isGraphNimLosing`,
  `SimpleGraph.isGraphNimLosing_iff_not_isGraphNimWinning`,
  `SimpleGraph.isSink_graphNimDigraph_iff`, `SimpleGraph.isGraphNimLosing_of_eq_zero`,
  `SimpleGraph.Iso.mapWeight`, `SimpleGraph.Iso.mapWeight_apply`,
  `SimpleGraph.Iso.graphNimDigraphIso`, `SimpleGraph.Iso.isGraphNimLosing_iff`,
  `SimpleGraph.Iso.isGraphNimWinning_iff`,
  `SimpleGraph.restrictNonisolated`,
  `SimpleGraph.isGraphNimLosing_iff_induce_nonisolated`,
  `SimpleGraph.isGraphNimWinning_iff_induce_nonisolated`,
  `SimpleGraph.isGraphNimLosing_iff_restrict_of_eq_zero`,
  `SimpleGraph.isGraphNimWinning_iff_restrict_of_eq_zero`
- `SimpleGraph.exists_top_fin_two_graphNim_witness`
-/

@[expose] public section

open Function Relation

namespace Digraph

section Bisimulation

variable {V W : Type*}

/-- A functional forward-backward bisimulation between two well-founded impartial game digraphs
preserves and reflects P-positions. -/
theorem isPPosition_iff_of_bisimulation {D₁ : Digraph V} {D₂ : Digraph W}
    (hwf₁ : WellFounded (flip D₁.Adj)) (hwf₂ : WellFounded (flip D₂.Adj))
    (f : V → W)
    (hfwd : ∀ ⦃s t : V⦄, D₁.Adj s t → D₂.Adj (f s) (f t))
    (hbwd : ∀ ⦃s : V⦄ ⦃u : W⦄, D₂.Adj (f s) u → ∃ t : V, D₁.Adj s t ∧ f t = u)
    (s : V) :
    D₂.IsPPosition hwf₂ (f s) ↔ D₁.IsPPosition hwf₁ s := by
  induction s using hwf₁.induction with
  | h s ih =>
    rw [isPPosition_iff, isPPosition_iff]
    constructor
    · intro h2 t hst
      exact (ih t hst).not.mp (h2 (f t) (hfwd hst))
    · intro h1 u hfu
      obtain ⟨t, hst, rfl⟩ := hbwd hfu
      exact (ih t hst).not.mpr (h1 t hst)

/-- A functional forward-backward bisimulation between two well-founded impartial game digraphs
preserves and reflects N-positions. -/
theorem isNPosition_iff_of_bisimulation {D₁ : Digraph V} {D₂ : Digraph W}
    (hwf₁ : WellFounded (flip D₁.Adj)) (hwf₂ : WellFounded (flip D₂.Adj))
    (f : V → W)
    (hfwd : ∀ ⦃s t : V⦄, D₁.Adj s t → D₂.Adj (f s) (f t))
    (hbwd : ∀ ⦃s : V⦄ ⦃u : W⦄, D₂.Adj (f s) u → ∃ t : V, D₁.Adj s t ∧ f t = u)
    (s : V) :
    D₂.IsNPosition hwf₂ (f s) ↔ D₁.IsNPosition hwf₁ s := by
  rw [isNPosition_iff_not_isPPosition, isNPosition_iff_not_isPPosition,
    isPPosition_iff_of_bisimulation hwf₁ hwf₂ f hfwd hbwd s]

end Bisimulation

end Digraph

namespace SimpleGraph

section GraphNimMoves

variable {V : Type*} (G : SimpleGraph V)

/-- Legal Graph Nim move from edge-weight assignment `w` to `w'` on a simple graph `G`:
some vertex `u : V` is selected, every edge weight decreases or stays fixed (`w' e ≤ w e`),
every strictly reduced edge is incident on `u`, and at least one edge weight strictly decreases. -/
def graphNimAdj (w w' : G.edgeSet → ℕ) : Prop :=
  ∃ u : V, (∀ e : G.edgeSet, w' e ≤ w e) ∧
    (∀ e : G.edgeSet, w' e < w e → u ∈ (e : Sym2 V)) ∧
    ∃ e : G.edgeSet, w' e < w e

/-- Definitional unfolding of `SimpleGraph.graphNimAdj`. -/
lemma graphNimAdj_def (w w' : G.edgeSet → ℕ) :
    G.graphNimAdj w w' =
      (∃ u : V, (∀ e : G.edgeSet, w' e ≤ w e) ∧
        (∀ e : G.edgeSet, w' e < w e → u ∈ (e : Sym2 V)) ∧
        ∃ e : G.edgeSet, w' e < w e) := rfl

/-- Characterization of a legal Graph Nim move on `G`. -/
@[simp, grind =] theorem graphNimAdj_iff {w w' : G.edgeSet → ℕ} :
    G.graphNimAdj w w' ↔
      ∃ u : V, (∀ e : G.edgeSet, w' e ≤ w e) ∧
        (∀ e : G.edgeSet, w' e < w e → u ∈ (e : Sym2 V)) ∧
        ∃ e : G.edgeSet, w' e < w e := .rfl

/-- The game digraph of Graph Nim on `G`, whose vertices are edge-weight functions
`G.edgeSet → ℕ` and whose arcs are legal Graph Nim moves. -/
def graphNimDigraph : Digraph (G.edgeSet → ℕ) where
  Adj := G.graphNimAdj

/-- Adjacency in `G.graphNimDigraph` coincides with `G.graphNimAdj`. -/
@[simp, grind =] theorem graphNimDigraph_adj {w w' : G.edgeSet → ℕ} :
    G.graphNimDigraph.Adj w w' ↔ G.graphNimAdj w w' := .rfl

variable {G}

/-- Every legal move makes each edge weight no larger than before. -/
theorem le_of_graphNimAdj {w w' : G.edgeSet → ℕ} (h : G.graphNimAdj w w') (e : G.edgeSet) :
    w' e ≤ w e := by
  obtain ⟨_, hle, _, _⟩ := h
  exact hle e

/-- Every legal move strictly reduces at least one edge weight. -/
theorem exists_lt_of_graphNimAdj {w w' : G.edgeSet → ℕ} (h : G.graphNimAdj w w') :
    ∃ e : G.edgeSet, w' e < w e := by
  obtain ⟨_, _, _, hex⟩ := h
  exact hex

/-- Constructor for a legal Graph Nim move at vertex `u` with non-increasing weights bounded
above by `w`, strictly decreasing on at least one edge, and unchanged on edges off `u`. -/
theorem graphNimAdj_of_le_of_lt {w w' : G.edgeSet → ℕ} (u : V)
    (hle : ∀ e : G.edgeSet, w' e ≤ w e)
    (hinc : ∀ e : G.edgeSet, w' e < w e → u ∈ (e : Sym2 V))
    (hex : ∃ e : G.edgeSet, w' e < w e) :
    G.graphNimAdj w w' :=
  ⟨u, hle, hinc, hex⟩

/-- Reducing the weight on a single edge `e = s(u, v)` from `w e` to `k < w e` is a legal move. -/
theorem graphNimAdj_single_edge [DecidableEq G.edgeSet] {w : G.edgeSet → ℕ} {u v : V}
    (huv : G.Adj u v) {k : ℕ} (hk : k < w ⟨s(u, v), huv⟩) :
    G.graphNimAdj w (Function.update w ⟨s(u, v), huv⟩ k) := by
  refine ⟨u, ?_, ?_, ⟨s(u, v), huv⟩, ?_⟩
  · intro e
    by_cases he : e = ⟨s(u, v), huv⟩
    · subst he
      simpa using hk.le
    · simp [he]
  · intro e he
    by_cases hne : e = ⟨s(u, v), huv⟩
    · subst hne
      simp
    · rw [Function.update_of_ne hne] at he
      exact (lt_irrefl _ he).elim
  · simpa using hk

/-- A configuration in Graph Nim is terminal (a sink of `G.graphNimDigraph`) if and only if
every edge has weight `0`. -/
theorem isSink_graphNimDigraph_iff {w : G.edgeSet → ℕ} :
    G.graphNimDigraph.IsSink w ↔ ∀ e : G.edgeSet, w e = 0 := by
  constructor
  · intro hs e
    by_contra hne
    have hpos : 0 < w e := Nat.pos_of_ne_zero hne
    rcases e with ⟨⟨u, v⟩, huv⟩
    classical
    exact hs _ (graphNimAdj_single_edge huv (k := 0) hpos)
  · intro hz w' hw'
    obtain ⟨_, _, _, e₀, he₀⟩ := hw'
    have := hz e₀
    omega

end GraphNimMoves

section FiniteGraphNim

variable {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet]

/-- Total edge-weight of a configuration `w : G.edgeSet → ℕ` on an edge-finite simple graph `G`. -/
noncomputable def graphNimWeight (w : G.edgeSet → ℕ) : ℕ :=
  let _ := Fintype.ofFinite G.edgeSet
  ∑ e : G.edgeSet, w e

/-- Definitional unfolding of `SimpleGraph.graphNimWeight`. -/
lemma graphNimWeight_def (w : G.edgeSet → ℕ) :
    G.graphNimWeight w =
      let _ := Fintype.ofFinite G.edgeSet
      ∑ e : G.edgeSet, w e := rfl

variable {G}

/-- A legal Graph Nim move strictly decreases the total edge weight. -/
theorem graphNimWeight_lt_of_adj {w w' : G.edgeSet → ℕ} (h : G.graphNimAdj w w') :
    G.graphNimWeight w' < G.graphNimWeight w := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  obtain ⟨_, hle, _, e₀, he₀⟩ := h
  change ∑ e : G.edgeSet, w' e < ∑ e : G.edgeSet, w e
  exact Finset.sum_lt_sum (fun e _ ↦ hle e) ⟨e₀, Finset.mem_univ e₀, he₀⟩

/-- Total edge weight is `0` if and only if every edge has weight `0`. -/
@[simp] theorem graphNimWeight_eq_zero_iff {w : G.edgeSet → ℕ} :
    G.graphNimWeight w = 0 ↔ ∀ e : G.edgeSet, w e = 0 := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  change (∑ e : G.edgeSet, w e) = 0 ↔ ∀ e : G.edgeSet, w e = 0
  simp [Finset.sum_eq_zero_iff]

variable (G)

/-- The reverse move relation of Graph Nim on any edge-finite simple graph is well-founded. -/
theorem wellFounded_flip_graphNimDigraph : WellFounded (flip G.graphNimDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := G.graphNimWeight) fun h ↦ graphNimWeight_lt_of_adj h

/-- Every configuration in Graph Nim on an edge-finite simple graph has finitely many legal
options. -/
theorem isOutLocallyFinite_graphNimDigraph : G.graphNimDigraph.IsOutLocallyFinite := by
  intro w
  refine (Set.Finite.pi' fun e : G.edgeSet ↦ Set.finite_Iic (w e)).subset fun w' hw' ↦ ?_
  intro e
  exact le_of_graphNimAdj hw' e

/-- A configuration `w : G.edgeSet → ℕ` is a **losing** position in Graph Nim on `G` if the
player to move loses under optimal play (a P-position of `G.graphNimDigraph`). -/
def IsGraphNimLosing (w : G.edgeSet → ℕ) : Prop :=
  G.graphNimDigraph.IsPPosition G.wellFounded_flip_graphNimDigraph w

/-- Definitional unfolding of `SimpleGraph.IsGraphNimLosing`. -/
lemma isGraphNimLosing_def (w : G.edgeSet → ℕ) :
    G.IsGraphNimLosing w =
      G.graphNimDigraph.IsPPosition G.wellFounded_flip_graphNimDigraph w := rfl

/-- A configuration `w : G.edgeSet → ℕ` is a **winning** position in Graph Nim on `G` if the
player to move can force a win under optimal play (an N-position of `G.graphNimDigraph`). -/
def IsGraphNimWinning (w : G.edgeSet → ℕ) : Prop :=
  G.graphNimDigraph.IsNPosition G.wellFounded_flip_graphNimDigraph w

/-- Definitional unfolding of `SimpleGraph.IsGraphNimWinning`. -/
lemma isGraphNimWinning_def (w : G.edgeSet → ℕ) :
    G.IsGraphNimWinning w =
      G.graphNimDigraph.IsNPosition G.wellFounded_flip_graphNimDigraph w := rfl

variable {G}

/-- A configuration is Graph Nim losing if and only if no legal move leads to a losing
configuration. -/
theorem isGraphNimLosing_iff {w : G.edgeSet → ℕ} :
    G.IsGraphNimLosing w ↔ ∀ w' : G.edgeSet → ℕ, G.graphNimAdj w w' → ¬ G.IsGraphNimLosing w' :=
  Digraph.isPPosition_iff

/-- A configuration is Graph Nim winning if and only if some legal move leads to a losing
configuration. -/
theorem isGraphNimWinning_iff {w : G.edgeSet → ℕ} :
    G.IsGraphNimWinning w ↔ ∃ w' : G.edgeSet → ℕ, G.graphNimAdj w w' ∧ G.IsGraphNimLosing w' :=
  Digraph.isNPosition_iff

/-- A configuration is winning in Graph Nim if and only if it is not losing. -/
theorem isGraphNimWinning_iff_not_isGraphNimLosing {w : G.edgeSet → ℕ} :
    G.IsGraphNimWinning w ↔ ¬ G.IsGraphNimLosing w :=
  Digraph.isNPosition_iff_not_isPPosition

/-- A configuration is losing in Graph Nim if and only if it is not winning. -/
theorem isGraphNimLosing_iff_not_isGraphNimWinning {w : G.edgeSet → ℕ} :
    G.IsGraphNimLosing w ↔ ¬ G.IsGraphNimWinning w := by
  rw [isGraphNimWinning_iff_not_isGraphNimLosing, not_not]

/-- A configuration is Graph Nim losing if and only if every legal move leads to a winning
configuration. -/
theorem isGraphNimLosing_iff_forall_winning {w : G.edgeSet → ℕ} :
    G.IsGraphNimLosing w ↔ ∀ w' : G.edgeSet → ℕ, G.graphNimAdj w w' → G.IsGraphNimWinning w' :=
  Digraph.isPPosition_iff_forall_isNPosition

/-- A single-move witness suffices to prove a Graph Nim position winning. -/
theorem isGraphNimWinning_of_step {w w' : G.edgeSet → ℕ} (hstep : G.graphNimAdj w w')
    (hwin : G.IsGraphNimLosing w') : G.IsGraphNimWinning w :=
  ⟨w', hstep, hwin⟩

/-- A position is losing if every legal move leads to a winning position. -/
theorem isGraphNimLosing_of_forall_reply {w : G.edgeSet → ℕ}
    (h : ∀ w' : G.edgeSet → ℕ, G.graphNimAdj w w' → G.IsGraphNimWinning w') :
    G.IsGraphNimLosing w :=
  isGraphNimLosing_iff_forall_winning.mpr h

/-- The all-zero weight configuration is losing in Graph Nim. -/
theorem isGraphNimLosing_of_eq_zero {w : G.edgeSet → ℕ} (hz : ∀ e : G.edgeSet, w e = 0) :
    G.IsGraphNimLosing w :=
  Digraph.isPPosition_of_isSink (isSink_graphNimDigraph_iff.mpr hz)

/-- The zero weight function is losing in Graph Nim. -/
@[simp] theorem isGraphNimLosing_zero : G.IsGraphNimLosing 0 :=
  isGraphNimLosing_of_eq_zero fun _ ↦ rfl

/-- The zero weight function is not winning in Graph Nim. -/
@[simp] theorem not_isGraphNimWinning_zero : ¬ G.IsGraphNimWinning (0 : G.edgeSet → ℕ) :=
  fun h ↦ (isGraphNimWinning_iff_not_isGraphNimLosing.mp h) isGraphNimLosing_zero

end FiniteGraphNim

section GraphIso

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Pull back edge weights from `G` to `H` along a simple-graph isomorphism `e : G ≃g H`. -/
def Iso.mapWeight (e : G ≃g H) (w : G.edgeSet → ℕ) : H.edgeSet → ℕ :=
  fun x ↦ w ⟨Sym2.map e.symm x.1, by
    rcases x with ⟨⟨a, b⟩, hab⟩
    exact e.symm.map_rel_iff.mpr hab⟩

/-- Definitional evaluation of `SimpleGraph.Iso.mapWeight`. -/
@[simp] theorem Iso.mapWeight_apply (e : G ≃g H) (w : G.edgeSet → ℕ) (x : H.edgeSet) :
    e.mapWeight w x = w ⟨Sym2.map e.symm x.1, by
      rcases x with ⟨⟨a, b⟩, hab⟩
      exact e.symm.map_rel_iff.mpr hab⟩ := rfl

private lemma graphNimAdj_mapWeight_iff (e : G ≃g H) {w w' : G.edgeSet → ℕ} :
    H.graphNimAdj (e.mapWeight w) (e.mapWeight w') ↔ G.graphNimAdj w w' := by
  have he_symm : ∀ a : G.edgeSet,
      (⟨Sym2.map e.symm (Sym2.map e a.1), by
        rcases a with ⟨⟨x, y⟩, hxy⟩; simpa using hxy⟩ : G.edgeSet) = a := by
    rintro ⟨⟨x, y⟩, hxy⟩
    ext1
    simp
  constructor
  · rintro ⟨v, hle, hinc, ⟨⟨a, b⟩, hab⟩, hlt⟩
    refine ⟨e.symm v, ?_, ?_, ?_⟩
    · intro x
      have hx := hle ⟨Sym2.map e x.1, by
        rcases x with ⟨⟨p, q⟩, hpq⟩; exact e.map_rel_iff.mpr hpq⟩
      simpa [Iso.mapWeight_apply, he_symm] using hx
    · rintro ⟨⟨p, q⟩, hpq⟩ hlt'
      have hx := hinc ⟨Sym2.map e s(p, q), e.map_rel_iff.mpr hpq⟩
        (by simpa [Iso.mapWeight_apply, Sym2.map_mk] using hlt')
      simp only [Sym2.map_mk, Sym2.mem_iff] at hx
      simp only [Sym2.mem_iff]
      rcases hx with hv | hv
      · exact Or.inl (by rw [hv, e.symm_apply_apply])
      · exact Or.inr (by rw [hv, e.symm_apply_apply])
    · refine ⟨⟨s(e.symm a, e.symm b), e.symm.map_rel_iff.mpr hab⟩, ?_⟩
      simpa [Iso.mapWeight_apply] using hlt
  · rintro ⟨u, hle, hinc, ⟨⟨p, q⟩, hpq⟩, hlt⟩
    refine ⟨e u, ?_, ?_, ?_⟩
    · intro x
      exact hle ⟨Sym2.map e.symm x.1, by
        rcases x with ⟨⟨a, b⟩, hab⟩; exact e.symm.map_rel_iff.mpr hab⟩
    · rintro ⟨⟨a, b⟩, hab⟩ hlt'
      have hx := hinc ⟨s(e.symm a, e.symm b), e.symm.map_rel_iff.mpr hab⟩ hlt'
      simp only [Sym2.mem_iff] at hx ⊢
      rcases hx with hu | hu
      · exact Or.inl (by rw [hu, e.apply_symm_apply])
      · exact Or.inr (by rw [hu, e.apply_symm_apply])
    · refine ⟨⟨s(e p, e q), e.map_rel_iff.mpr hpq⟩, ?_⟩
      simpa [Iso.mapWeight_apply, Sym2.map_mk, he_symm] using hlt

/-- A simple-graph isomorphism `e : G ≃g H` induces an isomorphism between the Graph Nim game
digraphs `G.graphNimDigraph` and `H.graphNimDigraph`. -/
def Iso.graphNimDigraphIso (e : G ≃g H) :
    G.graphNimDigraph.Iso H.graphNimDigraph where
  toFun := e.mapWeight
  invFun := e.symm.mapWeight
  left_inv w := by
    ext x
    rcases x with ⟨⟨a, b⟩, hab⟩
    simp
  right_inv w := by
    ext x
    rcases x with ⟨⟨a, b⟩, hab⟩
    simp
  map_rel_iff' := by
    intro w w'
    exact graphNimAdj_mapWeight_iff e

/-- Graph isomorphisms preserve and reflect Graph Nim losing positions. -/
theorem Iso.isGraphNimLosing_iff [Finite G.edgeSet] [Finite H.edgeSet] (e : G ≃g H)
    (w : G.edgeSet → ℕ) :
    H.IsGraphNimLosing (e.mapWeight w) ↔ G.IsGraphNimLosing w :=
  e.graphNimDigraphIso.isPPosition_iff
    G.wellFounded_flip_graphNimDigraph H.wellFounded_flip_graphNimDigraph w

/-- Graph isomorphisms preserve and reflect Graph Nim winning positions. -/
theorem Iso.isGraphNimWinning_iff [Finite G.edgeSet] [Finite H.edgeSet] (e : G ≃g H)
    (w : G.edgeSet → ℕ) :
    H.IsGraphNimWinning (e.mapWeight w) ↔ G.IsGraphNimWinning w := by
  rw [isGraphNimWinning_iff_not_isGraphNimLosing, isGraphNimWinning_iff_not_isGraphNimLosing,
    e.isGraphNimLosing_iff]

end GraphIso

section SubgraphReduction

variable {V : Type*}

/-- Restrict an edge-weight configuration on `G` to the induced subgraph
`G.induce {v : V | ∃ u : V, G.Adj v u}` obtained by removing all isolated vertices. -/
def restrictNonisolated {G : SimpleGraph V} (w : G.edgeSet → ℕ) :
    (G.induce {v : V | ∃ u : V, G.Adj v u}).edgeSet → ℕ :=
  fun x ↦ w ⟨Sym2.map Subtype.val x.1, by
    rcases x with ⟨⟨a, b⟩, hab⟩
    exact hab⟩

/-- Definitional evaluation of `SimpleGraph.restrictNonisolated`. -/
@[simp] theorem restrictNonisolated_apply {G : SimpleGraph V} (w : G.edgeSet → ℕ)
    (x : (G.induce {v : V | ∃ u : V, G.Adj v u}).edgeSet) :
    G.restrictNonisolated w x = w ⟨Sym2.map Subtype.val x.1, by
      rcases x with ⟨⟨a, b⟩, hab⟩
      exact hab⟩ := rfl

private lemma mem_nonisolated_of_mem_edge {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) {v : V} (hv : v ∈ e) : ∃ u : V, G.Adj v u := by
  induction e using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨b, he⟩
  · exact ⟨a, (G.mem_edgeSet.mp he).symm⟩

private def toInduceNonisolatedEdge {G : SimpleGraph V} (e : G.edgeSet) :
    (G.induce {v : V | ∃ u : V, G.Adj v u}).edgeSet :=
  ⟨e.1.pmap (fun v hv ↦ ⟨v, mem_nonisolated_of_mem_edge e.2 hv⟩) (fun _ h ↦ h), by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    exact he⟩

private def extendNonisolated {G : SimpleGraph V}
    (w : (G.induce {v : V | ∃ u : V, G.Adj v u}).edgeSet → ℕ) : G.edgeSet → ℕ :=
  fun e ↦ w (toInduceNonisolatedEdge e)

private def graphNimDigraphIsoNonisolated (G : SimpleGraph V) :
    G.graphNimDigraph.Iso (G.induce {v : V | ∃ u : V, G.Adj v u}).graphNimDigraph where
  toFun := G.restrictNonisolated
  invFun := extendNonisolated
  left_inv w := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    rfl
  right_inv w := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    rfl
  map_rel_iff' := by
    intro w w'
    constructor
    · rintro ⟨⟨u, _⟩, hle, hinc, ⟨⟨e₀, he₀⟩, hlt⟩⟩
      induction e₀ using Sym2.ind with | _ a b =>
      refine ⟨u, ?_, ?_, ⟨s(a.1, b.1), he₀⟩, hlt⟩
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ x y =>
        exact hle (toInduceNonisolatedEdge ⟨s(x, y), he⟩)
      · rintro ⟨e, he⟩ hlt'
        induction e using Sym2.ind with | _ x y =>
        have hx := hinc (toInduceNonisolatedEdge ⟨s(x, y), he⟩) hlt'
        simp only [toInduceNonisolatedEdge, Sym2.pmap_pair, Sym2.mem_iff, Subtype.ext_iff] at hx ⊢
        exact hx
    · rintro ⟨u, hle, hinc, ⟨e₀, he₀⟩, hlt⟩
      have hu : ∃ z : V, G.Adj u z := mem_nonisolated_of_mem_edge he₀ (hinc ⟨e₀, he₀⟩ hlt)
      refine ⟨⟨u, hu⟩, ?_, ?_, toInduceNonisolatedEdge ⟨e₀, he₀⟩, ?_⟩
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ x y =>
        exact hle ⟨s(x.1, y.1), he⟩
      · rintro ⟨e, he⟩ hlt'
        induction e using Sym2.ind with | _ x y =>
        have hx' := hinc ⟨s(x.1, y.1), he⟩ hlt'
        simp only [Sym2.mem_iff, Subtype.ext_iff] at hx' ⊢
        exact hx'
      · rcases e₀ with ⟨⟩
        exact hlt

/-- Removing all isolated vertices from an edge-finite simple graph `G` preserves and reflects
Graph Nim losing positions. -/
theorem isGraphNimLosing_iff_induce_nonisolated {G : SimpleGraph V} [Finite G.edgeSet]
    [Finite (G.induce {v : V | ∃ u : V, G.Adj v u}).edgeSet] (w : G.edgeSet → ℕ) :
    G.IsGraphNimLosing w ↔
      (G.induce {v : V | ∃ u : V, G.Adj v u}).IsGraphNimLosing (G.restrictNonisolated w) :=
  ((graphNimDigraphIsoNonisolated G).isPPosition_iff
    G.wellFounded_flip_graphNimDigraph
    (G.induce {v : V | ∃ u : V, G.Adj v u}).wellFounded_flip_graphNimDigraph w).symm

/-- Removing all isolated vertices from an edge-finite simple graph `G` preserves and reflects
Graph Nim winning positions. -/
theorem isGraphNimWinning_iff_induce_nonisolated {G : SimpleGraph V} [Finite G.edgeSet]
    [Finite (G.induce {v : V | ∃ u : V, G.Adj v u}).edgeSet] (w : G.edgeSet → ℕ) :
    G.IsGraphNimWinning w ↔
      (G.induce {v : V | ∃ u : V, G.Adj v u}).IsGraphNimWinning (G.restrictNonisolated w) := by
  rw [isGraphNimWinning_iff_not_isGraphNimLosing, isGraphNimWinning_iff_not_isGraphNimLosing,
    isGraphNimLosing_iff_induce_nonisolated w]

private noncomputable def extendZero {H G : SimpleGraph V} (w : H.edgeSet → ℕ) :
    G.edgeSet → ℕ :=
  fun e ↦ by
    classical
    exact if he : e.1 ∈ H.edgeSet then w ⟨e.1, he⟩ else 0

private lemma extendZero_of_mem {H G : SimpleGraph V} (hle : H ≤ G) (w : H.edgeSet → ℕ)
    (e : H.edgeSet) :
    extendZero (G := G) w ⟨e.1, edgeSet_mono hle e.2⟩ = w e := by
  classical
  simp [extendZero, e.2]

private lemma extendZero_of_not_mem {H G : SimpleGraph V} (w : H.edgeSet → ℕ)
    {e : G.edgeSet} (he : e.1 ∉ H.edgeSet) :
    extendZero (G := G) w e = 0 := by
  classical
  simp [extendZero, he]

/-- Deleting edges of `G` outside a spanning subgraph `H ≤ G` that already carry weight `0`
preserves and reflects Graph Nim losing positions. -/
theorem isGraphNimLosing_iff_restrict_of_eq_zero {H G : SimpleGraph V} (hle : H ≤ G)
    [Finite G.edgeSet] [Finite H.edgeSet]
    (w : G.edgeSet → ℕ) (hzero : ∀ e : G.edgeSet, e.1 ∉ H.edgeSet → w e = 0) :
    G.IsGraphNimLosing w ↔
      H.IsGraphNimLosing (fun e : H.edgeSet ↦ w ⟨e.1, edgeSet_mono hle e.2⟩) := by
  have hwfG := G.wellFounded_flip_graphNimDigraph
  induction w using hwfG.induction with
  | h w ih =>
    rw [isGraphNimLosing_iff, isGraphNimLosing_iff]
    constructor
    · intro hG wH' hH'
      let w' : G.edgeSet → ℕ := extendZero wH'
      have hsub : G.graphNimAdj w w' := by
        obtain ⟨u, hle', hinc', e₀, he₀⟩ := hH'
        refine ⟨u, ?_, ?_, ⟨e₀.1, edgeSet_mono hle e₀.2⟩, ?_⟩
        · intro e
          classical
          by_cases he : e.1 ∈ H.edgeSet
          · simp only [w', extendZero, he, ↓reduceDIte]
            exact hle' ⟨e.1, he⟩
          · simp only [w', extendZero, he, ↓reduceDIte]
            exact Nat.zero_le _
        · intro e he_lt
          classical
          by_cases he : e.1 ∈ H.edgeSet
          · simp only [w', extendZero, he, ↓reduceDIte] at he_lt
            exact hinc' ⟨e.1, he⟩ he_lt
          · rw [hzero e he] at he_lt
            exact (Nat.not_lt_zero _ he_lt).elim
        · simpa [w', extendZero_of_mem hle] using he₀
      have hzero' : ∀ e : G.edgeSet, e.1 ∉ H.edgeSet → w' e = 0 :=
        fun _ he ↦ extendZero_of_not_mem wH' he
      have hw'_not := hG w' hsub
      have hiff := ih w' hsub hzero'
      have heq : (fun e : H.edgeSet ↦ w' ⟨e.1, edgeSet_mono hle e.2⟩) = wH' := by
        ext e
        exact extendZero_of_mem hle wH' e
      rw [heq] at hiff
      exact hiff.not.mp hw'_not
    · intro hH w' hw'
      obtain ⟨u, hle', hinc', e₀, he₀⟩ := hw'
      have hzero' : ∀ e : G.edgeSet, e.1 ∉ H.edgeSet → w' e = 0 := by
        intro e he
        have h1 : w' e ≤ w e := hle' e
        rw [hzero e he] at h1
        exact Nat.eq_zero_of_le_zero h1
      have he₀H : e₀.1 ∈ H.edgeSet := by
        by_contra hnot
        rw [hzero e₀ hnot] at he₀
        exact Nat.not_lt_zero _ he₀
      let wH' : H.edgeSet → ℕ := fun e ↦ w' ⟨e.1, edgeSet_mono hle e.2⟩
      have hsubH : H.graphNimAdj (fun e : H.edgeSet ↦ w ⟨e.1, edgeSet_mono hle e.2⟩) wH' :=
        ⟨u, fun e ↦ hle' _, fun e he ↦ hinc' _ he, ⟨e₀.1, he₀H⟩, he₀⟩
      have hwH'_not := hH wH' hsubH
      have hiff := ih w' ⟨u, hle', hinc', e₀, he₀⟩ hzero'
      exact hiff.not.mpr hwH'_not

/-- Deleting edges of `G` outside a spanning subgraph `H ≤ G` that already carry weight `0`
preserves and reflects Graph Nim winning positions. -/
theorem isGraphNimWinning_iff_restrict_of_eq_zero {H G : SimpleGraph V} (hle : H ≤ G)
    [Finite G.edgeSet] [Finite H.edgeSet]
    (w : G.edgeSet → ℕ) (hzero : ∀ e : G.edgeSet, e.1 ∉ H.edgeSet → w e = 0) :
    G.IsGraphNimWinning w ↔
      H.IsGraphNimWinning (fun e : H.edgeSet ↦ w ⟨e.1, edgeSet_mono hle e.2⟩) := by
  rw [isGraphNimWinning_iff_not_isGraphNimLosing, isGraphNimWinning_iff_not_isGraphNimLosing,
    isGraphNimLosing_iff_restrict_of_eq_zero hle w hzero]

end SubgraphReduction

section Witnesses

/-- Concrete benchmark on `⊤ : SimpleGraph (Fin 2)`: the single edge `s(0, 1)` with weight `0`
is Graph Nim losing, while weight `1` is Graph Nim winning. -/
theorem exists_top_fin_two_graphNim_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    G.IsGraphNimLosing (fun _ ↦ 0) ∧ G.IsGraphNimWinning (fun _ ↦ 1) := by
  intro G
  refine ⟨isGraphNimLosing_zero, ?_⟩
  have h01 : G.Adj 0 1 := by decide
  refine isGraphNimWinning_of_step (w' := 0) ?_ isGraphNimLosing_zero
  refine ⟨0, fun _ ↦ Nat.zero_le 1, fun e _ ↦ ?_, ⟨s(0, 1), h01⟩, Nat.zero_lt_one⟩
  rcases e with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · simp
  · simp
  · exact absurd rfl hab

end Witnesses

end SimpleGraph
