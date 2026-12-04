module

public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Bunkbed Graphs and Bunkbed Bond Percolation

This module develops the foundational definitions and structural, measure-theoretic, and symmetry
properties of the **bunkbed graph** and **bunkbed bond percolation** on a simple undirected graph
$G = (V, E)$ with vertical rung subset $H \subseteq V$:

1. **Bunkbed graphs and open subgraphs**: `SimpleGraph.bunkbedGraph` on $V \times \mathrm{Bool}$
   (two horizontal copies of $G$ joined by vertical rungs $\{v\} \times \mathrm{Bool}$ for
   $v \in H$), its subgraph comparison with the box product $G \mathbin{\square} \top$,
   monotonicity in $H$, layer-flip automorphism `SimpleGraph.bunkbedGraphFlipIso`, and the
   random open subgraph `SimpleGraph.bunkbedOpenGraph` retaining horizontal edges open in
   $\omega : \mathrm{Bool} \times E(G) \to \mathrm{Bool}$ together with all vertical rungs in $H$.
2. **Bunkbed percolation measure, connectivity events, and two-point probabilities**: the product
   measure `SimpleGraph.bunkbedMeasure` at density $p \in [0, 1]$, two-point connectivity events
   `SimpleGraph.bunkbedConnEvent` (upper-set monotonicity, rung monotonicity, symmetry, empty-rung
   and disconnected-component vanishing, and countable measurability), and two-point probabilities
   `SimpleGraph.bunkbedProb` including layer-flip and graph-isomorphism invariance.

## Main declarations

All declarations are placed in the `SimpleGraph` namespace so that they support dot notation on
graphs (such as `G.bunkbedGraph H` and `G.bunkbedProb H p u v b₁ b₂`).

- `SimpleGraph.bunkbedGraph`, `SimpleGraph.bunkbedGraphFlipIso`,
  `SimpleGraph.bunkbedOpenGraph`, `SimpleGraph.bunkbedOpenGraphFlipIso`: bunkbed graph, open
  percolation subgraph, and layer-flip symmetries.
- `SimpleGraph.bunkbedMeasure`, `SimpleGraph.bunkbedConnEvent`, `SimpleGraph.bunkbedProb`,
  `SimpleGraph.Iso.bunkbedProb_eq`: bunkbed product probability space, connectivity events, and
  two-point probabilities.
-/

public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Bunkbed graphs and open bunkbed subgraphs -/

section BunkbedGraphs

/-- The bunkbed graph on $V \times \mathrm{Bool}$ associated to $G = (V, E)$ and rung set
$H \subseteq V$: two vertices $(u, b_1)$ and $(v, b_2)$ are adjacent iff either $b_1 = b_2$ and
$u \sim_G v$ (horizontal edge), or $u = v$, $b_1 \ne b_2$, and $u \in H$ (vertical rung). -/
@[expose]
def bunkbedGraph {V : Type*} (G : SimpleGraph V) (H : Set V) : SimpleGraph (V × Bool) where
  Adj x y := (G.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ x.1 ∈ H)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hadj, hb⟩ | ⟨hv, hne, hvH⟩
    · exact Or.inl ⟨hadj.symm, hb.symm⟩
    · exact Or.inr ⟨hv.symm, hne.symm, hv ▸ hvH⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hadj, _⟩ | ⟨_, hne, _⟩
    · exact G.loopless.irrefl x.1 hadj
    · exact hne rfl⟩

/-- Definitional expansion of `bunkbedGraph`. -/
theorem bunkbedGraph_def {V : Type*} (G : SimpleGraph V) (H : Set V) :
    G.bunkbedGraph H =
      { Adj := fun x y ↦ (G.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ x.1 ∈ H)
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hadj, hb⟩ | ⟨hv, hne, hvH⟩
          · exact Or.inl ⟨hadj.symm, hb.symm⟩
          · exact Or.inr ⟨hv.symm, hne.symm, hv ▸ hvH⟩⟩
        loopless := ⟨fun x h ↦ by
          rcases h with ⟨hadj, _⟩ | ⟨_, hne, _⟩
          · exact G.loopless.irrefl x.1 hadj
          · exact hne rfl⟩ } := rfl

/-- Adjacency characterization in the bunkbed graph `G.bunkbedGraph H`. -/
@[simp, grind =]
theorem bunkbedGraph_adj {V : Type*} (G : SimpleGraph V) (H : Set V) (x y : V × Bool) :
    (G.bunkbedGraph H).Adj x y ↔
      (G.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ x.1 ∈ H) := Iff.rfl

/-- Within the same Boolean layer $b$, adjacency in `G.bunkbedGraph H` reduces to adjacency in
$G$. -/
theorem bunkbedGraph_adj_same {V : Type*} (G : SimpleGraph V) (H : Set V) (u v : V) (b : Bool) :
    (G.bunkbedGraph H).Adj (u, b) (v, b) ↔ G.Adj u v := by
  simp

/-- Between layers `true` and `false`, adjacency in `G.bunkbedGraph H` holds iff $u = v$ and
$u \in H$. -/
theorem bunkbedGraph_adj_true_false {V : Type*} (G : SimpleGraph V) (H : Set V) (u v : V) :
    (G.bunkbedGraph H).Adj (u, true) (v, false) ↔ u = v ∧ u ∈ H := by
  simp

/-- Between layers `false` and `true`, adjacency in `G.bunkbedGraph H` holds iff $u = v$ and
$u \in H$. -/
theorem bunkbedGraph_adj_false_true {V : Type*} (G : SimpleGraph V) (H : Set V) (u v : V) :
    (G.bunkbedGraph H).Adj (u, false) (v, true) ↔ u = v ∧ u ∈ H := by
  simp

/-- For every rung set $H \subseteq V$, `G.bunkbedGraph H` is a spanning subgraph of the box
product $G \mathbin{\square} \top$. -/
theorem bunkbedGraph_le_boxProd {V : Type*} (G : SimpleGraph V) (H : Set V) :
    G.bunkbedGraph H ≤ G □ (⊤ : SimpleGraph Bool) := by
  intro x y h
  rw [bunkbedGraph_adj] at h
  rcases h with ⟨hadj, hb⟩ | ⟨hv, hne, _⟩
  · exact Or.inl ⟨hadj, hb⟩
  · exact Or.inr ⟨hne, hv⟩

/-- When all vertices have vertical rungs ($H = \mathrm{univ}$), `G.bunkbedGraph Set.univ` equals
the box product $G \mathbin{\square} \top$. -/
@[simp]
theorem bunkbedGraph_univ {V : Type*} (G : SimpleGraph V) :
    G.bunkbedGraph Set.univ = G □ (⊤ : SimpleGraph Bool) := by
  ext x y
  simp [boxProd_adj, and_comm]

/-- `G.bunkbedGraph` is monotone with respect to inclusion of the rung set $H \subseteq V$. -/
theorem bunkbedGraph_mono {V : Type*} (G : SimpleGraph V) :
    Monotone G.bunkbedGraph := by
  intro H₁ H₂ hH x y h
  rw [bunkbedGraph_adj] at h ⊢
  rcases h with ⟨hadj, hb⟩ | ⟨hv, hne, hvH⟩
  · exact Or.inl ⟨hadj, hb⟩
  · exact Or.inr ⟨hv, hne, hH hvH⟩

/-- Layer-flip graph automorphism $(v, b) \mapsto (v, \neg b)$ of `G.bunkbedGraph H`. -/
@[expose]
def bunkbedGraphFlipIso {V : Type*} (G : SimpleGraph V) (H : Set V) :
    G.bunkbedGraph H ≃g G.bunkbedGraph H where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by rcases x with ⟨v, b⟩; cases b <;> rfl
  right_inv x := by rcases x with ⟨v, b⟩; cases b <;> rfl
  map_rel_iff' := by simp

/-- Pointwise evaluation of `bunkbedGraphFlipIso`. -/
@[simp]
theorem bunkbedGraphFlipIso_apply {V : Type*} (G : SimpleGraph V) (H : Set V) (x : V × Bool) :
    G.bunkbedGraphFlipIso H x = (x.1, !x.2) := rfl

/-- Pointwise evaluation of `(bunkbedGraphFlipIso G H).symm`. -/
@[simp]
theorem bunkbedGraphFlipIso_symm_apply {V : Type*} (G : SimpleGraph V) (H : Set V)
    (x : V × Bool) :
    (G.bunkbedGraphFlipIso H).symm x = (x.1, !x.2) := rfl

/-- Open bunkbed subgraph on $V \times \mathrm{Bool}$ induced by horizontal edge configuration
$\omega : \mathrm{Bool} \times E(G) \to \mathrm{Bool}$ and deterministic vertical rungs $H$. -/
@[expose]
def bunkbedOpenGraph {V : Type*} (G : SimpleGraph V) (H : Set V)
    (ω : Bool × G.edgeSet → Bool) : SimpleGraph (V × Bool) where
  Adj x y :=
    (x.2 = y.2 ∧ ∃ h : G.Adj x.1 y.1, ω (x.2, ⟨s(x.1, y.1), G.mem_edgeSet.mpr h⟩) = true) ∨
      (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ x.1 ∈ H)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hb, hadj, hω⟩ | ⟨hv, hne, hvH⟩
    · exact Or.inl ⟨hb.symm, hadj.symm, by simpa only [hb, Sym2.eq_swap] using hω⟩
    · exact Or.inr ⟨hv.symm, hne.symm, hv ▸ hvH⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, hadj, _⟩ | ⟨_, hne, _⟩
    · exact G.loopless.irrefl x.1 hadj
    · exact hne rfl⟩

/-- Definitional expansion of `bunkbedOpenGraph`. -/
theorem bunkbedOpenGraph_def {V : Type*} (G : SimpleGraph V) (H : Set V)
    (ω : Bool × G.edgeSet → Bool) :
    G.bunkbedOpenGraph H ω =
      { Adj := fun x y ↦
          (x.2 = y.2 ∧ ∃ h : G.Adj x.1 y.1,
            ω (x.2, ⟨s(x.1, y.1), G.mem_edgeSet.mpr h⟩) = true) ∨
            (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ x.1 ∈ H)
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hb, hadj, hω⟩ | ⟨hv, hne, hvH⟩
          · exact Or.inl ⟨hb.symm, hadj.symm, by simpa only [hb, Sym2.eq_swap] using hω⟩
          · exact Or.inr ⟨hv.symm, hne.symm, hv ▸ hvH⟩⟩
        loopless := ⟨fun x h ↦ by
          rcases h with ⟨_, hadj, _⟩ | ⟨_, hne, _⟩
          · exact G.loopless.irrefl x.1 hadj
          · exact hne rfl⟩ } := rfl

/-- Adjacency characterization in the open bunkbed subgraph `G.bunkbedOpenGraph H ω`. -/
@[simp, grind =]
theorem bunkbedOpenGraph_adj {V : Type*} (G : SimpleGraph V) (H : Set V)
    (ω : Bool × G.edgeSet → Bool) (x y : V × Bool) :
    (G.bunkbedOpenGraph H ω).Adj x y ↔
      (x.2 = y.2 ∧ ∃ h : G.Adj x.1 y.1, ω (x.2, ⟨s(x.1, y.1), G.mem_edgeSet.mpr h⟩) = true) ∨
        (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ x.1 ∈ H) := Iff.rfl

/-- Within layer $b$, adjacency in `G.bunkbedOpenGraph H ω` holds iff $u \sim_G v$ and edge
$(b, \{u, v\})$ is open in $\omega$. -/
theorem bunkbedOpenGraph_adj_same {V : Type*} (G : SimpleGraph V) (H : Set V)
    (ω : Bool × G.edgeSet → Bool) (u v : V) (b : Bool) :
    (G.bunkbedOpenGraph H ω).Adj (u, b) (v, b) ↔
      ∃ h : G.Adj u v, ω (b, ⟨s(u, v), G.mem_edgeSet.mpr h⟩) = true := by
  simp

/-- Between layers `true` and `false`, adjacency in `G.bunkbedOpenGraph H ω` holds iff $u = v$
and $u \in H$. -/
theorem bunkbedOpenGraph_adj_true_false {V : Type*} (G : SimpleGraph V) (H : Set V)
    (ω : Bool × G.edgeSet → Bool) (u v : V) :
    (G.bunkbedOpenGraph H ω).Adj (u, true) (v, false) ↔ u = v ∧ u ∈ H := by
  simp

/-- Between layers `false` and `true`, adjacency in `G.bunkbedOpenGraph H ω` holds iff $u = v$
and $u \in H$. -/
theorem bunkbedOpenGraph_adj_false_true {V : Type*} (G : SimpleGraph V) (H : Set V)
    (ω : Bool × G.edgeSet → Bool) (u v : V) :
    (G.bunkbedOpenGraph H ω).Adj (u, false) (v, true) ↔ u = v ∧ u ∈ H := by
  simp

/-- Every open bunkbed subgraph is a spanning subgraph of `G.bunkbedGraph H`. -/
theorem bunkbedOpenGraph_le {V : Type*} (G : SimpleGraph V) (H : Set V)
    (ω : Bool × G.edgeSet → Bool) :
    G.bunkbedOpenGraph H ω ≤ G.bunkbedGraph H := by
  intro x y h
  rw [bunkbedOpenGraph_adj] at h
  rcases h with ⟨hb, hadj, _⟩ | ⟨hv, hne, hvH⟩
  · exact (bunkbedGraph_adj G H x y).mpr (Or.inl ⟨hadj, hb⟩)
  · exact (bunkbedGraph_adj G H x y).mpr (Or.inr ⟨hv, hne, hvH⟩)

/-- `G.bunkbedOpenGraph H` is monotone with respect to the pointwise order on edge
configurations. -/
theorem bunkbedOpenGraph_mono_config {V : Type*} (G : SimpleGraph V) (H : Set V) :
    Monotone (G.bunkbedOpenGraph H) := by
  intro ω₁ ω₂ hle x y h
  rw [bunkbedOpenGraph_adj] at h ⊢
  rcases h with ⟨hb, hadj, hω⟩ | ⟨hv, hne, hvH⟩
  · exact Or.inl ⟨hb, hadj, Bool.le_iff_imp.mp (hle _) hω⟩
  · exact Or.inr ⟨hv, hne, hvH⟩

/-- `bunkbedOpenGraph` is monotone with respect to inclusion of the vertical rung set $H$. -/
theorem bunkbedOpenGraph_mono_rungs {V : Type*} (G : SimpleGraph V)
    (ω : Bool × G.edgeSet → Bool) :
    Monotone (fun H ↦ G.bunkbedOpenGraph H ω) := by
  intro H₁ H₂ hH x y h
  rw [bunkbedOpenGraph_adj] at h ⊢
  rcases h with ⟨hb, hadj, hω⟩ | ⟨hv, hne, hvH⟩
  · exact Or.inl ⟨hb, hadj, hω⟩
  · exact Or.inr ⟨hv, hne, hH hvH⟩

/-- When all horizontal edges are open (`true`), `G.bunkbedOpenGraph H` equals
`G.bunkbedGraph H`. -/
@[simp]
theorem bunkbedOpenGraph_true {V : Type*} (G : SimpleGraph V) (H : Set V) :
    G.bunkbedOpenGraph H (fun _ ↦ true) = G.bunkbedGraph H := by
  ext x y
  simp [and_comm]

/-- Layer-flip isomorphism between `G.bunkbedOpenGraph H ω` and the open subgraph under the
layer-flipped edge configuration `(b, e) ↦ ω (!b, e)`. -/
@[expose]
def bunkbedOpenGraphFlipIso {V : Type*} (G : SimpleGraph V) (H : Set V)
    (ω : Bool × G.edgeSet → Bool) :
    G.bunkbedOpenGraph H ω ≃g G.bunkbedOpenGraph H (fun x ↦ ω (!x.1, x.2)) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by rcases x with ⟨v, b⟩; cases b <;> rfl
  right_inv x := by rcases x with ⟨v, b⟩; cases b <;> rfl
  map_rel_iff' := by simp

/-- Pointwise evaluation of `bunkbedOpenGraphFlipIso`. -/
@[simp]
theorem bunkbedOpenGraphFlipIso_apply {V : Type*} (G : SimpleGraph V) (H : Set V)
    (ω : Bool × G.edgeSet → Bool) (x : V × Bool) :
    G.bunkbedOpenGraphFlipIso H ω x = (x.1, !x.2) := rfl

/-- Pointwise evaluation of `(bunkbedOpenGraphFlipIso G H ω).symm`. -/
@[simp]
theorem bunkbedOpenGraphFlipIso_symm_apply {V : Type*} (G : SimpleGraph V) (H : Set V)
    (ω : Bool × G.edgeSet → Bool) (x : V × Bool) :
    (G.bunkbedOpenGraphFlipIso H ω).symm x = (x.1, !x.2) := rfl

end BunkbedGraphs

/-! ### Bunkbed percolation measure, connectivity events, and probabilities -/

section BunkbedPercolation

/-- Homogeneous Bernoulli bond percolation measure on `Bool × G.edgeSet → Bool` at density
$p \in [0, 1]$. -/
@[expose]
noncomputable def bunkbedMeasure {V : Type*} (G : SimpleGraph V) (p : unitInterval) :
    Measure (Bool × G.edgeSet → Bool) :=
  bernoulliHomMeasure (Bool × G.edgeSet) p

/-- Definitional expansion of `bunkbedMeasure`. -/
theorem bunkbedMeasure_def {V : Type*} (G : SimpleGraph V) (p : unitInterval) :
    G.bunkbedMeasure p = bernoulliHomMeasure (Bool × G.edgeSet) p := rfl

/-- Every bunkbed bond percolation measure is a probability measure. -/
instance instIsProbabilityMeasureBunkbedMeasure {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) : IsProbabilityMeasure (G.bunkbedMeasure p) := by
  rw [bunkbedMeasure_def]; infer_instance

/-- Two-point connectivity event $\{(u, b_1) \leftrightarrow (v, b_2)\}$ in the open bunkbed
subgraph `G.bunkbedOpenGraph H ω`. -/
@[expose]
def bunkbedConnEvent {V : Type*} (G : SimpleGraph V) (H : Set V) (u v : V)
    (b₁ b₂ : Bool) : Set (Bool × G.edgeSet → Bool) :=
  {ω | (G.bunkbedOpenGraph H ω).Reachable (u, b₁) (v, b₂)}

/-- Definitional expansion of `bunkbedConnEvent`. -/
theorem bunkbedConnEvent_def {V : Type*} (G : SimpleGraph V) (H : Set V) (u v : V)
    (b₁ b₂ : Bool) :
    G.bunkbedConnEvent H u v b₁ b₂ =
      {ω | (G.bunkbedOpenGraph H ω).Reachable (u, b₁) (v, b₂)} := rfl

/-- Membership characterization of `G.bunkbedConnEvent H u v b₁ b₂`. -/
@[simp, grind =]
theorem mem_bunkbedConnEvent {V : Type*} (G : SimpleGraph V) (H : Set V) (u v : V)
    (b₁ b₂ : Bool) (ω : Bool × G.edgeSet → Bool) :
    ω ∈ G.bunkbedConnEvent H u v b₁ b₂ ↔
      (G.bunkbedOpenGraph H ω).Reachable (u, b₁) (v, b₂) := Iff.rfl

/-- Every bunkbed connectivity event `G.bunkbedConnEvent H u v b₁ b₂` is an upper set. -/
theorem isUpperSet_bunkbedConnEvent {V : Type*} (G : SimpleGraph V) (H : Set V) (u v : V)
    (b₁ b₂ : Bool) : IsUpperSet (G.bunkbedConnEvent H u v b₁ b₂) :=
  fun _ _ hle hω ↦ Reachable.mono (G.bunkbedOpenGraph_mono_config H hle) hω

/-- `G.bunkbedConnEvent` grows monotonically with respect to inclusion of the rung set $H$. -/
theorem bunkbedConnEvent_mono_rungs {V : Type*} (G : SimpleGraph V) (u v : V) (b₁ b₂ : Bool) :
    Monotone (fun H ↦ G.bunkbedConnEvent H u v b₁ b₂) :=
  fun _ _ hH _ hω ↦ Reachable.mono (G.bunkbedOpenGraph_mono_rungs _ hH) hω

/-- Symmetry of `bunkbedConnEvent` in the endpoint pair `(u, b₁)` and `(v, b₂)`. -/
theorem bunkbedConnEvent_comm {V : Type*} (G : SimpleGraph V) (H : Set V) (u v : V)
    (b₁ b₂ : Bool) :
    G.bunkbedConnEvent H u v b₁ b₂ = G.bunkbedConnEvent H v u b₂ b₁ := by
  ext ω
  exact reachable_comm

private lemma reachable_fst_of_bunkbedGraph {V : Type*} {G : SimpleGraph V} {H : Set V} :
    ∀ {x y : V × Bool}, (G.bunkbedGraph H).Walk x y → G.Reachable x.1 y.1
  | _, _, .nil => Reachable.refl _
  | _, _, .cons h q => by
    rw [bunkbedGraph_adj] at h
    rcases h with ⟨hadj, _⟩ | ⟨hv, _, _⟩
    · exact hadj.reachable.trans (reachable_fst_of_bunkbedGraph q)
    · exact hv ▸ reachable_fst_of_bunkbedGraph q

/-- If $u$ and $v$ are not connected in $G$, then `G.bunkbedConnEvent H u v b₁ b₂` is empty. -/
theorem bunkbedConnEvent_eq_empty_of_not_reachable {V : Type*} (G : SimpleGraph V) (H : Set V)
    {u v : V} (h : ¬ G.Reachable u v) (b₁ b₂ : Bool) :
    G.bunkbedConnEvent H u v b₁ b₂ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ω hω ↦ h ?_
  obtain ⟨w⟩ := hω.mono (G.bunkbedOpenGraph_le H ω)
  exact reachable_fst_of_bunkbedGraph w

private lemma snd_eq_of_bunkbedOpenGraph_empty {V : Type*} {G : SimpleGraph V}
    {ω : Bool × G.edgeSet → Bool} :
    ∀ {x y : V × Bool}, (G.bunkbedOpenGraph ∅ ω).Walk x y → x.2 = y.2
  | _, _, .nil => rfl
  | _, _, .cons h q => by
    rw [bunkbedOpenGraph_adj] at h
    rcases h with ⟨hb, _⟩ | ⟨_, _, hvH⟩
    · exact hb.trans (snd_eq_of_bunkbedOpenGraph_empty q)
    · exact False.elim hvH

/-- Without vertical rungs ($H = \emptyset$), connectivity between distinct layers $b_1 \ne b_2$
is impossible. -/
theorem bunkbedConnEvent_empty_rungs_of_ne {V : Type*} (G : SimpleGraph V) (u v : V)
    {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    G.bunkbedConnEvent ∅ u v b₁ b₂ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ω ⟨w⟩ ↦ h ?_
  exact snd_eq_of_bunkbedOpenGraph_empty w

private lemma reachable_of_fin_tuple_bunkbed {V : Type*} (H : SimpleGraph V) :
    ∀ (k : ℕ) {u v : V} (w : Fin (k + 1) → V),
      w 0 = u → w (Fin.last k) = v →
        (∀ j : Fin k, H.Adj (w j.castSucc) (w j.succ)) → H.Reachable u v
  | 0, _, _, w, h0, hlast, _ => h0 ▸ hlast ▸ Reachable.refl (w 0)
  | k + 1, _, _, w, h0, hlast, hadj => (h0 ▸ (hadj 0).reachable).trans
      (reachable_of_fin_tuple_bunkbed H k (fun i ↦ w i.succ) rfl hlast fun j ↦ by
        simpa only [Fin.succ_castSucc] using hadj j.succ)

private lemma reachable_iff_exists_fin_tuple_bunkbed {V : Type*} (H : SimpleGraph V) (u v : V) :
    H.Reachable u v ↔ ∃ (k : ℕ) (w : Fin (k + 1) → V),
      w 0 = u ∧ w (Fin.last k) = v ∧ ∀ j : Fin k, H.Adj (w j.castSucc) (w j.succ) :=
  ⟨fun ⟨p⟩ ↦ ⟨p.length, fun i ↦ p.getVert i, p.getVert_zero, p.getVert_length, fun j ↦ by
    simpa only [Fin.val_castSucc, Fin.val_succ] using p.adj_getVert_succ j.isLt⟩,
    fun ⟨k, w, h0, hlast, hadj⟩ ↦ reachable_of_fin_tuple_bunkbed H k w h0 hlast hadj⟩

/-- Over a countable vertex type $V$, every bunkbed connectivity event
`G.bunkbedConnEvent H u v b₁ b₂` is measurable. -/
theorem measurableSet_bunkbedConnEvent {V : Type*} [Countable V] (G : SimpleGraph V) (H : Set V)
    (u v : V) (b₁ b₂ : Bool) : MeasurableSet (G.bunkbedConnEvent H u v b₁ b₂) := by
  have hadj : ∀ x y : V × Bool,
      MeasurableSet {ω : Bool × G.edgeSet → Bool | (G.bunkbedOpenGraph H ω).Adj x y} := by
    intro x y
    by_cases h3 : x.1 = y.1 ∧ x.2 ≠ y.2 ∧ x.1 ∈ H
    · have huniv : {ω : Bool × G.edgeSet → Bool | (G.bunkbedOpenGraph H ω).Adj x y} =
          Set.univ :=
        Set.eq_univ_iff_forall.mpr fun _ ↦ (bunkbedOpenGraph_adj G H _ x y).mpr (Or.inr h3)
      rw [huniv]; exact MeasurableSet.univ
    · by_cases h1 : x.2 = y.2
      · by_cases h2 : G.Adj x.1 y.1
        · have heq : {ω : Bool × G.edgeSet → Bool | (G.bunkbedOpenGraph H ω).Adj x y} =
              {ω | ω (x.2, ⟨s(x.1, y.1), G.mem_edgeSet.mpr h2⟩) = true} := by
            ext ω; simp [h1, h2]
          rw [heq]
          exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
        · have hemp : {ω : Bool × G.edgeSet → Bool | (G.bunkbedOpenGraph H ω).Adj x y} = ∅ := by
            ext ω; simp [h1, h2]
          rw [hemp]; exact MeasurableSet.empty
      · have hemp : {ω : Bool × G.edgeSet → Bool | (G.bunkbedOpenGraph H ω).Adj x y} = ∅ := by
          ext ω
          simp only [bunkbedOpenGraph_adj, h1, false_and, false_or, Set.mem_empty_iff_false,
            iff_false]
          exact fun h ↦ h3 ⟨h.1, h1, h.2.2⟩
        rw [hemp]; exact MeasurableSet.empty
  rw [show G.bunkbedConnEvent H u v b₁ b₂ =
      ⋃ (k : ℕ) (w : Fin (k + 1) → V × Bool) (_ : w 0 = (u, b₁))
        (_ : w (Fin.last k) = (v, b₂)),
        ⋂ j : Fin k, {ω | (G.bunkbedOpenGraph H ω).Adj (w j.castSucc) (w j.succ)} by
    ext ω
    simp only [mem_bunkbedConnEvent, reachable_iff_exists_fin_tuple_bunkbed, Set.mem_iUnion,
      Set.mem_iInter, Set.mem_ofPred_eq, exists_prop]]
  exact .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ .iInter fun _ ↦
    hadj _ _

/-- Two-point bunkbed percolation connectivity probability
$\mathbb{P}_{G, H, p}((u, b_1) \leftrightarrow (v, b_2)) \in [0, 1]$. -/
@[expose]
noncomputable def bunkbedProb {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    (u v : V) (b₁ b₂ : Bool) : ℝ :=
  (G.bunkbedMeasure p).real (G.bunkbedConnEvent H u v b₁ b₂)

/-- Definitional expansion of `bunkbedProb`. -/
theorem bunkbedProb_def {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    (u v : V) (b₁ b₂ : Bool) :
    G.bunkbedProb H p u v b₁ b₂ =
      (G.bunkbedMeasure p).real (G.bunkbedConnEvent H u v b₁ b₂) := rfl

/-- Bunkbed connectivity probabilities are nonnegative. -/
theorem bunkbedProb_nonneg {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    (u v : V) (b₁ b₂ : Bool) : 0 ≤ G.bunkbedProb H p u v b₁ b₂ :=
  measureReal_nonneg

/-- Bunkbed connectivity probabilities are at most $1$. -/
theorem bunkbedProb_le_one {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    (u v : V) (b₁ b₂ : Bool) : G.bunkbedProb H p u v b₁ b₂ ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- For all parameters, `G.bunkbedProb H p u v b₁ b₂` lies in $[0, 1]$. -/
theorem bunkbedProb_mem_Icc {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    (u v : V) (b₁ b₂ : Bool) : G.bunkbedProb H p u v b₁ b₂ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨G.bunkbedProb_nonneg H p u v b₁ b₂, G.bunkbedProb_le_one H p u v b₁ b₂⟩

/-- Every vertex in `G.bunkbedGraph H` is connected to itself on the same layer with
probability $1$. -/
@[simp]
theorem bunkbedProb_self_same {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    (u : V) (b : Bool) : G.bunkbedProb H p u u b b = 1 := by
  rw [bunkbedProb_def, show G.bunkbedConnEvent H u u b b = Set.univ from
    Set.ext fun _ ↦ by simp, probReal_univ]

/-- If $u \in H$, then $(u, b_1)$ and $(u, b_2)$ are connected with probability $1$ for all
$b_1, b_2 \in \mathrm{Bool}$. -/
theorem bunkbedProb_self_diff_of_mem {V : Type*} (G : SimpleGraph V) (H : Set V)
    (p : unitInterval) {u : V} (hu : u ∈ H) (b₁ b₂ : Bool) :
    G.bunkbedProb H p u u b₁ b₂ = 1 := by
  by_cases hb : b₁ = b₂
  · subst hb; exact G.bunkbedProb_self_same H p u b₁
  · have huniv : G.bunkbedConnEvent H u u b₁ b₂ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦
        ((bunkbedOpenGraph_adj G H ω (u, b₁) (u, b₂)).mpr (Or.inr ⟨rfl, hb, hu⟩)).reachable
    rw [bunkbedProb_def, huniv, probReal_univ]

/-- If $u$ and $v$ are not connected in $G$, then `G.bunkbedProb H p u v b₁ b₂ = 0`. -/
theorem bunkbedProb_eq_zero_of_not_reachable {V : Type*} (G : SimpleGraph V) (H : Set V)
    (p : unitInterval) {u v : V} (h : ¬ G.Reachable u v) (b₁ b₂ : Bool) :
    G.bunkbedProb H p u v b₁ b₂ = 0 := by
  rw [bunkbedProb_def, G.bunkbedConnEvent_eq_empty_of_not_reachable H h b₁ b₂, measureReal_empty]

/-- Without vertical rungs ($H = \emptyset$), the cross-layer connectivity probability vanishes
whenever $b_1 \ne b_2$. -/
theorem bunkbedProb_empty_rungs_of_ne {V : Type*} (G : SimpleGraph V) (p : unitInterval)
    (u v : V) {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    G.bunkbedProb ∅ p u v b₁ b₂ = 0 := by
  rw [bunkbedProb_def, G.bunkbedConnEvent_empty_rungs_of_ne u v h, measureReal_empty]

/-- Base case $H = \emptyset$ of the bunkbed inequality: cross-layer connectivity probability is
$0 \le \mathbb{P}_{G, \emptyset, p}((u, \mathrm{true}) \leftrightarrow (v, \mathrm{true}))$. -/
theorem bunkbedProb_empty_rungs_le {V : Type*} (G : SimpleGraph V) (p : unitInterval)
    (u v : V) :
    G.bunkbedProb ∅ p u v true false ≤ G.bunkbedProb ∅ p u v true true := by
  rw [G.bunkbedProb_empty_rungs_of_ne p u v (by decide)]
  exact G.bunkbedProb_nonneg ∅ p u v true true

/-- Symmetry of `bunkbedProb` in the endpoint pair `(u, b₁)` and `(v, b₂)`. -/
theorem bunkbedProb_symm {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    (u v : V) (b₁ b₂ : Bool) :
    G.bunkbedProb H p u v b₁ b₂ = G.bunkbedProb H p v u b₂ b₁ := by
  rw [bunkbedProb_def, bunkbedProb_def, bunkbedConnEvent_comm]

private lemma bunkbedProb_eq_of_equiv {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : Set V} {H' : Set V'} (p : unitInterval) {u v : V} {u' v' : V'}
    {b₁ b₂ b₁' b₂' : Bool} (eIdx : (Bool × G.edgeSet) ≃ (Bool × G'.edgeSet))
    (g : ∀ ω : Bool × G.edgeSet → Bool,
      G.bunkbedOpenGraph H ω ≃g G'.bunkbedOpenGraph H' (fun x ↦ ω (eIdx.symm x)))
    (hu : g (fun _ ↦ true) (u, b₁) = (u', b₁'))
    (hv : g (fun _ ↦ true) (v, b₂) = (v', b₂'))
    (hmap : ∀ ω, (g ω : V × Bool → V' × Bool) = (g (fun _ ↦ true) : V × Bool → V' × Bool)) :
    G'.bunkbedProb H' p u' v' b₁' b₂' = G.bunkbedProb H p u v b₁ b₂ := by
  let em : (Bool × G.edgeSet → Bool) ≃ᵐ (Bool × G'.edgeSet → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eIdx
  have hem_apply : ∀ ω x, em ω x = ω (eIdx.symm x) := fun ω x ↦ by
    simp [em, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hmeas_eq : (G.bunkbedMeasure p).map em = G'.bunkbedMeasure p := by
    rw [bunkbedMeasure_def, bunkbedMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ : Bool × G'.edgeSet ↦ p) eIdx
  have hpre : em ⁻¹' (G'.bunkbedConnEvent H' u' v' b₁' b₂') =
      G.bunkbedConnEvent H u v b₁ b₂ := by
    ext ω
    have hem_eq : em ω = fun x ↦ ω (eIdx.symm x) := funext (hem_apply ω)
    have hgu : (g ω) (u, b₁) = (u', b₁') := by rw [hmap ω]; exact hu
    have hgv : (g ω) (v, b₂) = (v', b₂') := by rw [hmap ω]; exact hv
    simp only [Set.mem_preimage, mem_bunkbedConnEvent, hem_eq, ← hgu, ← hgv]
    exact (g ω).reachable_iff
  rw [bunkbedProb_def, bunkbedProb_def, ← hmeas_eq, measureReal_def,
    MeasurableEquiv.map_apply em (G'.bunkbedConnEvent H' u' v' b₁' b₂'), hpre, measureReal_def]

/-- Layer-flip invariance of `bunkbedProb`: negating both layer indices $b_1, b_2$ preserves
`G.bunkbedProb H p u v b₁ b₂`. -/
theorem bunkbedProb_flip {V : Type*} (G : SimpleGraph V) (H : Set V) (p : unitInterval)
    (u v : V) (b₁ b₂ : Bool) :
    G.bunkbedProb H p u v (!b₁) (!b₂) = G.bunkbedProb H p u v b₁ b₂ := by
  let flipBool : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let eIdx : (Bool × G.edgeSet) ≃ (Bool × G.edgeSet) :=
    Equiv.prodCongr flipBool (Equiv.refl G.edgeSet)
  refine bunkbedProb_eq_of_equiv p eIdx (fun ω ↦ G.bunkbedOpenGraphFlipIso H ω)
    rfl rfl (fun _ ↦ rfl)

/-- Graph-isomorphism invariance of `bunkbedProb`: any graph isomorphism $e : G \simeq_g G'$
preserves bunkbed connectivity probabilities under transporting $H, u, v$. -/
theorem Iso.bunkbedProb_eq {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (H : Set V) (p : unitInterval) (u v : V) (b₁ b₂ : Bool) :
    G'.bunkbedProb (e '' H) p (e u) (e v) b₁ b₂ = G.bunkbedProb H p u v b₁ b₂ := by
  let eIdx : (Bool × G.edgeSet) ≃ (Bool × G'.edgeSet) :=
    Equiv.prodCongr (Equiv.refl Bool) e.mapEdgeSet
  let isoOpen : ∀ ω : Bool × G.edgeSet → Bool,
      G.bunkbedOpenGraph H ω ≃g G'.bunkbedOpenGraph (e '' H) (fun x ↦ ω (eIdx.symm x)) :=
    fun ω ↦
      { toFun := fun x ↦ (e x.1, x.2)
        invFun := fun x ↦ (e.symm x.1, x.2)
        left_inv := fun ⟨x, b⟩ ↦ by simp
        right_inv := fun ⟨x, b⟩ ↦ by simp
        map_rel_iff' := by
          intro ⟨x, bx⟩ ⟨y, by_⟩
          simp only [bunkbedOpenGraph_adj, Equiv.coe_fn_mk, e.map_adj_iff,
            e.injective.eq_iff, e.injective.mem_set_image]
          refine or_congr (and_congr Iff.rfl (exists_congr fun hG ↦ ?_)) Iff.rfl
          have he_eq : eIdx.symm (bx, ⟨s(e x, e y), G'.mem_edgeSet.mpr (e.map_adj_iff.mpr hG)⟩) =
              (bx, ⟨s(x, y), G.mem_edgeSet.mpr hG⟩) := by
            ext
            · rfl
            · simp [eIdx, SimpleGraph.Iso.mapEdgeSet]
          rw [he_eq] }
  exact bunkbedProb_eq_of_equiv p eIdx isoOpen rfl rfl (fun _ ↦ rfl)

end BunkbedPercolation

end SimpleGraph
