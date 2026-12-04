module

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Cyclic Base Orderings, Uniform Graph Density, and the Kajitani–Ueno–Miyano Conjecture

This module develops the structural, extremal, and constructive theory of **cyclic base orderings**
(CBOs) and **uniform graph density** on finite simple graphs `[Finite V]`:

1. **Progressions and cyclic base orderings**: `SimpleGraph.progressionEdges` and
   `SimpleGraph.progressionGraph` model cyclically consecutive windows of `Nat.card V - 1` edges,
   together with modular periodicity, exact progression size `Nat.card V - 1`, per-edge window
   incidence `SimpleGraph.card_filter_mem_progressionEdges`, `SimpleGraph.CyclicBaseOrdering`,
   `SimpleGraph.IsCyclicallyOrderable`, connected-progression constructors, a pure-`Bool`
   neighborhood-expansion verifier `SimpleGraph.isCyclicallyOrderable_of_checkFin`, and graph
   isomorphism invariance.
2. **Spanning-tree density, uniform density, and the Kajitani–Ueno–Miyano conjecture**:
   `SimpleGraph.cboDensity` (`|E(G)| / (|V(G)| - 1)` in `ℚ`), `SimpleGraph.IsUniformlyDense`,
   induced-subgraph equivalence, cross-multiplied integer characterization, and the open conjecture
   predicate `SimpleGraph.KajitaniUenoMiyanoConjecture` (Kajitani–Ueno–Miyano, 1988).
3. **Unconditional necessity and minimum-degree obstructions**: double-counting proofs of
   `SimpleGraph.IsCyclicallyOrderable.isUniformlyDense` (Kajitani–Ueno–Miyano, 1988) and
   `SimpleGraph.IsCyclicallyOrderable.cboDensity_le_degree` /
   `SimpleGraph.IsCyclicallyOrderable.cboDensity_le_minDegree` (Li–Yang–Zhang, 2021).
4. **Unconditional cyclically orderable families**: singleton graphs, finite trees, cycle graphs
   `cycleGraph n` (`3 ≤ n`), and nonempty complete graphs (`⊤` and `completeGraph V`).
5. **Sharpness and separation witnesses**: disconnected `(⊥ : SimpleGraph (Fin 2))` and the
   connected `4`-vertex paw graph `SimpleGraph.pawGraph`.

## Main declarations

- **Progressions & CBOs**: `SimpleGraph.progressionEdges`, `SimpleGraph.progressionGraph`,
  `SimpleGraph.ncard_progressionEdges`, `SimpleGraph.card_filter_mem_progressionEdges`,
  `SimpleGraph.CyclicBaseOrdering`, `SimpleGraph.IsCyclicallyOrderable`,
  `SimpleGraph.cyclicBaseOrdering_iff_fin`,
  `SimpleGraph.CyclicBaseOrdering.ofConnectedProgressions`, `SimpleGraph.finProgressionGraph`,
  `SimpleGraph.CyclicBaseOrdering.ofFinEquiv`, `SimpleGraph.isCyclicallyOrderable_of_finEquiv`,
  `SimpleGraph.checkFinCyclicBaseOrdering`, `SimpleGraph.isCyclicallyOrderable_of_checkFin`,
  `SimpleGraph.Iso.cyclicBaseOrderingEquiv`, `SimpleGraph.Iso.isCyclicallyOrderable_iff`.
- **Density, uniform density & conjecture**: `SimpleGraph.cboDensity`,
  `SimpleGraph.cboDensity_fintype`, `SimpleGraph.coe_cboDensity_real`,
  `SimpleGraph.Iso.cboDensity_eq`, `SimpleGraph.IsUniformlyDense`,
  `SimpleGraph.Iso.isUniformlyDense_iff`, `SimpleGraph.isUniformlyDense_iff_induce`,
  `SimpleGraph.isUniformlyDense_iff_mul_le`, `SimpleGraph.KajitaniUenoMiyanoConjecture`,
  `SimpleGraph.kajitaniUenoMiyanoConjecture_iff_forall_fintype`,
  `SimpleGraph.kajitaniUenoMiyanoConjecture_iff_sufficiency`.
- **Necessity, degree bounds & families**: `SimpleGraph.IsCyclicallyOrderable.isUniformlyDense`,
  `SimpleGraph.IsCyclicallyOrderable.cboDensity_le_degree`,
  `SimpleGraph.IsCyclicallyOrderable.cboDensity_le_minDegree`,
  `SimpleGraph.IsCyclicallyOrderable.cboDensity_le_minDegree_of_edgeSet_nonempty`,
  `SimpleGraph.isCyclicallyOrderable_of_subsingleton`, `SimpleGraph.IsTree.isCyclicallyOrderable`,
  `SimpleGraph.isCyclicallyOrderable_cycleGraph`, `SimpleGraph.isCyclicallyOrderable_top`,
  `SimpleGraph.isCyclicallyOrderable_completeGraph`, `SimpleGraph.isUniformlyDense_bot_fin_two`,
  `SimpleGraph.not_isCyclicallyOrderable_bot_fin_two`,
  `SimpleGraph.connected_pawGraph`, `SimpleGraph.not_isUniformlyDense_pawGraph`,
  `SimpleGraph.not_isCyclicallyOrderable_pawGraph`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

private lemma subsingleton_of_natCard_le_one {α : Type*} [Finite α] (h : Nat.card α ≤ 1) :
    Subsingleton α := by
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h
  exact Fintype.card_le_one_iff_subsingleton.mp h

private lemma natCard_le_one_of_subsingleton {α : Type*} [Finite α] [Subsingleton α] :
    Nat.card α ≤ 1 := by
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

private lemma two_le_natCard_of_nontrivial {α : Type*} [Finite α] [Nontrivial α] :
    2 ≤ Nat.card α := by
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

/-! ### 1. Edge Progressions, Cyclic Base Orderings, and Structural Characterizations -/

section Progressions

variable {V V' : Type*}

private lemma add_mod_inj_of_lt {m i a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (i + a) % m = (i + b) % m) : a = b := by
  have hab : a ≡ b [MOD m] := Nat.ModEq.add_left_cancel' i h
  change a % m = b % m at hab
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab

/-- The `i`-th cyclic progression edge set of an edge ordering
`order : G.edgeSet ≃ Fin G.edgeSet.ncard`, consisting of the `Nat.card V - 1` cyclically
consecutive edges starting at index `i` modulo `G.edgeSet.ncard`. -/
def progressionEdges {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ) : Set (Sym2 V) :=
  { e : Sym2 V | ∃ (he : e ∈ G.edgeSet) (j : ℕ),
      j < Nat.card V - 1 ∧ (order ⟨e, he⟩ : ℕ) = (i + j) % G.edgeSet.ncard }

/-- Definitional expansion of `SimpleGraph.progressionEdges`. -/
lemma progressionEdges_def {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ) :
    progressionEdges order i =
      { e : Sym2 V | ∃ (he : e ∈ G.edgeSet) (j : ℕ),
          j < Nat.card V - 1 ∧ (order ⟨e, he⟩ : ℕ) = (i + j) % G.edgeSet.ncard } :=
  rfl

@[simp, grind =]
theorem mem_progressionEdges {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ) {e : Sym2 V} :
    e ∈ progressionEdges order i ↔
      ∃ (he : e ∈ G.edgeSet) (j : ℕ),
        j < Nat.card V - 1 ∧ (order ⟨e, he⟩ : ℕ) = (i + j) % G.edgeSet.ncard :=
  Iff.rfl

/-- The `i`-th cyclic progression spanning subgraph of `G` determined by `order`. -/
def progressionGraph {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (progressionEdges order i)

/-- Definitional expansion of `SimpleGraph.progressionGraph`. -/
lemma progressionGraph_def {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ) :
    progressionGraph order i = SimpleGraph.fromEdgeSet (progressionEdges order i) :=
  rfl

/-- Every progression edge set is contained in `G.edgeSet`. -/
theorem progressionEdges_subset_edgeSet {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ) :
    progressionEdges order i ⊆ G.edgeSet :=
  fun _ ⟨he, _, _, _⟩ ↦ he

/-- The edge set of `progressionGraph order i` equals `progressionEdges order i`. -/
@[simp, grind =]
theorem edgeSet_progressionGraph {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ) :
    (progressionGraph order i).edgeSet = progressionEdges order i := by
  rw [progressionGraph_def, edgeSet_fromEdgeSet, sdiff_eq_left]
  exact Set.disjoint_left.mpr fun _ he hdiag ↦
    G.not_isDiag_of_mem_edgeSet (progressionEdges_subset_edgeSet order i he) hdiag

@[simp, grind =]
theorem progressionGraph_adj {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ) {u v : V} :
    (progressionGraph order i).Adj u v ↔ s(u, v) ∈ progressionEdges order i := by
  rw [← mem_edgeSet, edgeSet_progressionGraph]

/-- Every progression graph `progressionGraph order i` is a spanning subgraph of `G`. -/
theorem progressionGraph_le {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ) :
    progressionGraph order i ≤ G := by
  rw [← edgeSet_subset_edgeSet, edgeSet_progressionGraph]
  exact progressionEdges_subset_edgeSet order i

/-- Modular periodicity of `SimpleGraph.progressionEdges` modulo `G.edgeSet.ncard`. -/
@[simp, grind =]
theorem progressionEdges_mod {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ) :
    progressionEdges order (i % G.edgeSet.ncard) = progressionEdges order i := by
  ext e; simp only [mem_progressionEdges, Nat.mod_add_mod]

/-- Modular periodicity of `SimpleGraph.progressionGraph` modulo `G.edgeSet.ncard`. -/
@[simp, grind =]
theorem progressionGraph_mod {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ) :
    progressionGraph order (i % G.edgeSet.ncard) = progressionGraph order i := by
  rw [progressionGraph_def, progressionEdges_mod, ← progressionGraph_def]

/-- Whenever `Nat.card V - 1 ≤ G.edgeSet.ncard`, every progression edge set has exact cardinality
`Nat.card V - 1`. -/
theorem ncard_progressionEdges {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ)
    (hlen : Nat.card V - 1 ≤ G.edgeSet.ncard) :
    (progressionEdges order i).ncard = Nat.card V - 1 := by
  rcases Nat.eq_zero_or_pos (Nat.card V - 1) with hk0 | hkpos
  · have hemp : progressionEdges order i = ∅ := by ext e; simp [hk0]
    simp [hemp, hk0]
  · have hm : 0 < G.edgeSet.ncard := lt_of_lt_of_le hkpos hlen
    let f : Fin (Nat.card V - 1) → Sym2 V :=
      fun j ↦ (order.symm ⟨(i + j.1) % G.edgeSet.ncard, Nat.mod_lt _ hm⟩).1
    have hrange : progressionEdges order i = Set.range f := by
      ext e; simp only [mem_progressionEdges, Set.mem_range, f]
      refine ⟨fun ⟨he, j, hj, hord⟩ ↦ ⟨⟨j, hj⟩, ?_⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      · have hfin : order ⟨e, he⟩ = ⟨(i + j) % G.edgeSet.ncard, Nat.mod_lt _ hm⟩ := Fin.ext hord
        exact congrArg Subtype.val (order.symm_apply_eq.mpr hfin.symm)
      · subst hj; exact ⟨(order.symm _).2, j.1, j.2, by simp⟩
    have hinj : Function.Injective f := fun j₁ j₂ hEq ↦ by
      have hmod : (i + j₁.1) % G.edgeSet.ncard = (i + j₂.1) % G.edgeSet.ncard :=
        congrArg Fin.val (order.symm.injective (Subtype.ext hEq))
      exact Fin.ext (add_mod_inj_of_lt (lt_of_lt_of_le j₁.2 hlen) (lt_of_lt_of_le j₂.2 hlen) hmod)
    rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Whenever `Nat.card V - 1 ≤ G.edgeSet.ncard`, every progression graph has `Nat.card V - 1`
edges. -/
theorem ncard_edgeSet_progressionGraph {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ)
    (hlen : Nat.card V - 1 ≤ G.edgeSet.ncard) :
    (progressionGraph order i).edgeSet.ncard = Nat.card V - 1 := by
  rw [edgeSet_progressionGraph, ncard_progressionEdges order i hlen]

/-- When `Nat.card V - 1 ≤ G.edgeSet.ncard`, every edge `e ∈ G.edgeSet` belongs to
`progressionEdges order i.1` for exactly `Nat.card V - 1` indices `i : Fin G.edgeSet.ncard`. -/
theorem card_filter_mem_progressionEdges {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (hlen : Nat.card V - 1 ≤ G.edgeSet.ncard)
    {e : Sym2 V} (he : e ∈ G.edgeSet)
    [DecidablePred fun i : Fin G.edgeSet.ncard ↦ e ∈ progressionEdges order i.1] :
    #{i : Fin G.edgeSet.ncard | e ∈ progressionEdges order i.1} = Nat.card V - 1 := by
  let m := G.edgeSet.ncard
  rcases Nat.eq_zero_or_pos (Nat.card V - 1) with hk0 | hkpos
  · rw [hk0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; simp [mem_progressionEdges, hk0]
  · have hm : 0 < m := lt_of_lt_of_le hkpos hlen
    let r : ℕ := (order ⟨e, he⟩ : ℕ)
    have hr_lt : r < m := (order ⟨e, he⟩).2
    rw [← Finset.card_fin (Nat.card V - 1)]; symm
    refine Finset.card_bij
      (fun (j : Fin (Nat.card V - 1)) _ ↦ (⟨(r + (m - j.1) % m) % m, Nat.mod_lt _ hm⟩ : Fin m))
      (fun j _ ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_filter]
      have hjle : j.1 ≤ m := le_of_lt (lt_of_lt_of_le j.2 hlen)
      refine ⟨Finset.mem_univ _, he, j.1, j.2, ?_⟩
      change r = ((r + (m - j.1) % m) % m + j.1) % m
      symm
      rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod, Nat.mod_add_mod,
        Nat.sub_add_cancel hjle, Nat.mod_self, add_zero, Nat.mod_eq_of_lt hr_lt]
    · have hval : (r + (m - j₁.1) % m) % m = (r + (m - j₂.1) % m) % m := congrArg Fin.val hEq
      have hmod := add_mod_inj_of_lt (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) hval
      have hj₁ : j₁.1 < m := lt_of_lt_of_le j₁.2 hlen
      have hj₂ : j₂.1 < m := lt_of_lt_of_le j₂.2 hlen
      rcases Nat.eq_zero_or_pos j₁.1 with h1 | h1 <;> rcases Nat.eq_zero_or_pos j₂.1 with h2 | h2
      · exact Fin.ext (by omega)
      · rw [h1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [h2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        exact Fin.ext (by omega)
    · rw [Finset.mem_filter] at hi
      rcases hi.2 with ⟨he', j, hj, hord⟩
      have hord' : r = (i.1 + j) % m := hord
      have hjm : j ≤ m := le_of_lt (lt_of_lt_of_le hj hlen)
      refine ⟨⟨j, hj⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change (r + (m - j) % m) % m = i.1
      calc (r + (m - j) % m) % m
          = ((i.1 + j) % m + (m - j) % m) % m := by rw [hord']
        _ = (i.1 + j + (m - j)) % m := (Nat.add_mod _ _ m).symm
        _ = i.1 := by rw [Nat.add_assoc, Nat.add_sub_of_le hjm, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.2]

/-- A **cyclic base ordering** (CBO) of a finite simple graph `G` is a bijection from `G.edgeSet`
onto `Fin G.edgeSet.ncard` such that every cyclic progression of `Nat.card V - 1` consecutive
edges forms a spanning tree of `G`. -/
structure CyclicBaseOrdering (G : SimpleGraph V) where
  /-- Bijection numbering the edges of `G` by `0, ..., G.edgeSet.ncard - 1`. -/
  order : G.edgeSet ≃ Fin G.edgeSet.ncard
  /-- Every progression of `Nat.card V - 1` cyclically consecutive edges induces a spanning tree. -/
  isTree_progression : ∀ i : ℕ, (progressionGraph order i).IsTree

/-- A finite simple graph `G` is **cyclically orderable** if it admits a cyclic base ordering. -/
def IsCyclicallyOrderable (G : SimpleGraph V) : Prop :=
  Nonempty G.CyclicBaseOrdering

/-- Definitional expansion of `SimpleGraph.IsCyclicallyOrderable`. -/
lemma isCyclicallyOrderable_def (G : SimpleGraph V) :
    G.IsCyclicallyOrderable = Nonempty G.CyclicBaseOrdering := rfl

@[simp, grind =]
theorem isCyclicallyOrderable_iff {G : SimpleGraph V} :
    G.IsCyclicallyOrderable ↔ Nonempty G.CyclicBaseOrdering := Iff.rfl

/-- Any graph admitting a cyclic base ordering has a nonempty vertex type. -/
theorem CyclicBaseOrdering.nonempty {G : SimpleGraph V}
    (O : G.CyclicBaseOrdering) : Nonempty V :=
  (O.isTree_progression 0).connected.nonempty

/-- Any graph admitting a cyclic base ordering is connected. -/
theorem CyclicBaseOrdering.connected {G : SimpleGraph V}
    (O : G.CyclicBaseOrdering) : G.Connected :=
  (O.isTree_progression 0).connected.mono (progressionGraph_le O.order 0)

/-- Every cyclically orderable finite simple graph is connected. -/
theorem IsCyclicallyOrderable.connected {G : SimpleGraph V}
    (hG : G.IsCyclicallyOrderable) : G.Connected :=
  let ⟨O⟩ := hG; O.connected

/-- Every graph admitting a cyclic base ordering has at least `Nat.card V - 1` edges. -/
theorem CyclicBaseOrdering.card_vert_sub_one_le_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    (O : G.CyclicBaseOrdering) : Nat.card V - 1 ≤ G.edgeSet.ncard := by
  have htree := (O.isTree_progression 0).ncard_edgeSet_add_one
  have hle : (progressionGraph O.order 0).edgeSet.ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (edgeSet_progressionGraph O.order 0 ▸ progressionEdges_subset_edgeSet _ _)
  omega

/-- Every cyclically orderable finite simple graph has at least `Nat.card V - 1` edges. -/
theorem IsCyclicallyOrderable.card_vert_sub_one_le_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    (hG : G.IsCyclicallyOrderable) : Nat.card V - 1 ≤ G.edgeSet.ncard :=
  let ⟨O⟩ := hG; O.card_vert_sub_one_le_ncard_edgeSet

/-- Equivalence between checking all `i : ℕ` and checking `G.Connected` together with
`i : Fin G.edgeSet.ncard`. -/
theorem cyclicBaseOrdering_iff_fin [Finite V] {G : SimpleGraph V}
    (order : G.edgeSet ≃ Fin G.edgeSet.ncard) :
    (∀ i : ℕ, (progressionGraph order i).IsTree) ↔
      G.Connected ∧ ∀ i : Fin G.edgeSet.ncard, (progressionGraph order i.1).IsTree := by
  refine ⟨fun h ↦ ⟨(CyclicBaseOrdering.mk order h).connected, fun i ↦ h i.1⟩,
    fun ⟨hconn, hfin⟩ i ↦ ?_⟩
  rcases Nat.eq_zero_or_pos G.edgeSet.ncard with hm0 | hmpos
  · have _ : Nonempty V := hconn.nonempty
    have hle := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq, hm0] at hle
    have _ : Subsingleton V := subsingleton_of_natCard_le_one (by omega)
    exact IsTree.of_subsingleton
  · rw [← progressionGraph_mod]
    exact hfin ⟨i % G.edgeSet.ncard, Nat.mod_lt _ hmpos⟩

/-- Constructs a `CyclicBaseOrdering` from connectedness of all progressions once
`Nat.card V - 1 ≤ G.edgeSet.ncard`. -/
noncomputable def CyclicBaseOrdering.ofConnectedProgressions [Finite V] {G : SimpleGraph V}
    (hlen : Nat.card V - 1 ≤ G.edgeSet.ncard) (order : G.edgeSet ≃ Fin G.edgeSet.ncard)
    (hconn : ∀ i : ℕ, (progressionGraph order i).Connected) : G.CyclicBaseOrdering where
  order := order
  isTree_progression i := by
    have _ : Nonempty V := (hconn i).nonempty
    have hVpos : 1 ≤ Nat.card V := Nat.card_pos
    refine isTree_iff_connected_and_card.mpr ⟨hconn i, ?_⟩
    rw [Nat.card_coe_set_eq, ncard_edgeSet_progressionGraph order i hlen]; omega

/-- The `i`-th cyclic progression graph associated to an inverse edge indexing
`e : Fin m ≃ G.edgeSet`. -/
def finProgressionGraph {G : SimpleGraph V} {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (i : ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    { s : Sym2 V | ∃ (j : ℕ) (hm : 0 < m),
        j < Nat.card V - 1 ∧ s = (e ⟨(i + j) % m, Nat.mod_lt _ hm⟩).1 }

/-- Adjacency in `finProgressionGraph e i` when `0 < m`. -/
theorem finProgressionGraph_adj_of_pos {G : SimpleGraph V} {m : ℕ} (hm : 0 < m)
    (e : Fin m ≃ G.edgeSet) (i : ℕ) {u v : V} :
    (finProgressionGraph e i).Adj u v ↔
      ∃ j : Fin (Nat.card V - 1), (e ⟨(i + j.1) % m, Nat.mod_lt _ hm⟩).1 = s(u, v) := by
  rw [finProgressionGraph, fromEdgeSet_adj]
  refine ⟨fun ⟨⟨j, _, hj, hs⟩, _⟩ ↦ ⟨⟨j, hj⟩, hs.symm⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  exact ⟨⟨j.1, hm, j.2, hj.symm⟩, (G.mem_edgeSet.mp (hj ▸ (e _).2)).ne⟩

/-- Identification of `finProgressionGraph e i` with `progressionGraph` along `e.symm`. -/
theorem finProgressionGraph_eq_progressionGraph {G : SimpleGraph V} {m : ℕ}
    (e : Fin m ≃ G.edgeSet) (i : ℕ) :
    finProgressionGraph e i =
      progressionGraph (e.symm.trans (finCongr
        (by rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_fin]))) i := by
  have hm_eq : G.edgeSet.ncard = m := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_fin]
  rw [finProgressionGraph, progressionGraph_def]; congr 1; ext s
  simp only [Set.mem_ofPred_eq, mem_progressionEdges, Equiv.trans_apply, finCongr_apply,
    Fin.val_cast]
  refine ⟨fun ⟨j, hm, hj, hs⟩ ↦ ?_, fun ⟨hs, j, hj, hord⟩ ↦ ?_⟩
  · subst hs; exact ⟨(e _).2, j, hj, by simp [hm_eq]⟩
  · have hm : 0 < m := Nat.zero_lt_of_lt (e.symm ⟨s, hs⟩).2
    have hfin : e.symm ⟨s, hs⟩ = ⟨(i + j) % m, Nat.mod_lt _ hm⟩ := by
      ext; simpa [hm_eq] using hord
    exact ⟨j, hm, hj, congrArg Subtype.val ((e.eq_symm_apply.mp hfin.symm).symm)⟩

/-- Constructs a `CyclicBaseOrdering` from an edge indexing `e : Fin m ≃ G.edgeSet` by checking
connectedness of `G` and of the `m` windows `finProgressionGraph e i.1` (`i : Fin m`). -/
noncomputable def CyclicBaseOrdering.ofFinEquiv [Finite V] {G : SimpleGraph V} {m : ℕ}
    (hlen : Nat.card V - 1 ≤ m) (e : Fin m ≃ G.edgeSet) (hconn : G.Connected)
    (hprog : ∀ i : Fin m, (finProgressionGraph e i.1).Connected) :
    G.CyclicBaseOrdering :=
  have hm_eq : G.edgeSet.ncard = m := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_fin]
  CyclicBaseOrdering.ofConnectedProgressions (hm_eq ▸ hlen)
    (e.symm.trans (finCongr hm_eq.symm)) fun i ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have _ : Nonempty V := hconn.nonempty
        have hle := hconn.card_vert_le_card_edgeSet_add_one
        rw [Nat.card_coe_set_eq, hm_eq] at hle
        let _ := Fintype.ofFinite V
        rw [Nat.card_eq_fintype_card] at hle
        have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact Connected.of_subsingleton
      · have hmod_idx : i % G.edgeSet.ncard = i % m := by rw [hm_eq]
        rw [← progressionGraph_mod, hmod_idx, ← finProgressionGraph_eq_progressionGraph]
        exact hprog ⟨i % m, Nat.mod_lt _ hmpos⟩

/-- Proves `G.IsCyclicallyOrderable` from a positive-length edge indexing `e : Fin m ≃ G.edgeSet`
whose `m` progressions are all connected. -/
theorem isCyclicallyOrderable_of_finEquiv [Finite V] {G : SimpleGraph V} {m : ℕ}
    (hm : 0 < m) (hlen : Nat.card V - 1 ≤ m) (e : Fin m ≃ G.edgeSet)
    (hprog : ∀ i : Fin m, (finProgressionGraph e i.1).Connected) :
    G.IsCyclicallyOrderable := by
  have h0 : (finProgressionGraph e 0).Connected := hprog ⟨0, hm⟩
  rw [finProgressionGraph_eq_progressionGraph] at h0
  exact ⟨CyclicBaseOrdering.ofFinEquiv hlen e (h0.mono (progressionGraph_le _ 0)) hprog⟩

/-! #### Pure-`Bool` Neighborhood-Expansion Verifier on `Fin n` -/

/-- One neighborhood-expansion pass over a progression window `win` on `Fin n`. -/
def cboExpandOnce {n : ℕ} (win : List (Fin n × Fin n)) (vis : List (Fin n)) : List (Fin n) :=
  win.foldl (fun acc p ↦
    let acc1 := if decide (p.1 ∈ acc) && decide (p.2 ∉ acc) then p.2 :: acc else acc
    if decide (p.2 ∈ acc1) && decide (p.1 ∉ acc1) then p.1 :: acc1 else acc1) vis

/-- Iterated neighborhood expansion over `win` for at most `steps` passes on `Fin n`. -/
def cboExpandIter {n : ℕ} (win : List (Fin n × Fin n)) : ℕ → List (Fin n) → List (Fin n)
  | 0, vis => vis
  | k + 1, vis =>
    if (List.finRange n).all fun v ↦ decide (v ∈ vis) then vis
    else cboExpandIter win k (cboExpandOnce win vis)

/-- Pure-`Bool` certificate checking whether a list `es : List (Fin n × Fin n)` of directed
representatives defines a cyclic base ordering of `G : SimpleGraph (Fin n)`. -/
def checkFinCyclicBaseOrdering {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (es : List (Fin n × Fin n)) : Bool :=
  if hn : 0 < n then
    let v₀ : Fin n := ⟨0, hn⟩
    let verts := List.finRange n
    let m := es.length
    let idx := List.finRange m
    let valid := idx.all fun k ↦ decide (G.Adj (es.get k).1 (es.get k).2)
    let distinct := idx.all fun k₁ ↦ idx.all fun k₂ ↦ (k₁ == k₂) ||
      (!((es.get k₁).1 == (es.get k₂).1 && (es.get k₁).2 == (es.get k₂).2) &&
       !((es.get k₁).1 == (es.get k₂).2 && (es.get k₁).2 == (es.get k₂).1))
    let covers := verts.all fun u ↦ verts.all fun v ↦ !(decide (G.Adj u v)) || idx.any fun k ↦
      ((es.get k).1 == u && (es.get k).2 == v) || ((es.get k).1 == v && (es.get k).2 == u)
    let windows := if hm : 0 < m then
      decide (n - 1 ≤ m) && idx.all fun i ↦
        let win := (List.range (n - 1)).map fun j ↦ es.get ⟨(i.1 + j) % m, Nat.mod_lt _ hm⟩
        let vis := cboExpandIter win (n - 1) [v₀]
        verts.all fun v ↦ decide (v ∈ vis)
    else decide (n ≤ 1)
    valid && distinct && covers && windows
  else false

private lemma reachable_of_mem_cboExpandOnce {n : ℕ} {H : SimpleGraph (Fin n)} {v₀ : Fin n}
    {win : List (Fin n × Fin n)} (hwin : ∀ p ∈ win, H.Adj p.1 p.2)
    {vis : List (Fin n)} (hvis : ∀ x ∈ vis, H.Reachable v₀ x) :
    ∀ x ∈ cboExpandOnce win vis, H.Reachable v₀ x := by
  induction win generalizing vis with
  | nil => exact hvis
  | cons p ps ih =>
    simp only [cboExpandOnce, List.foldl_cons]
    refine ih (fun q hq ↦ hwin q (List.mem_cons_of_mem p hq)) fun x hx ↦ ?_
    have hp : H.Adj p.1 p.2 := hwin p List.mem_cons_self
    set acc1 := if (decide (p.1 ∈ vis) && decide (p.2 ∉ vis)) = true then p.2 :: vis else vis
    have hacc1 : ∀ y ∈ acc1, H.Reachable v₀ y := by
      intro y hy; dsimp only [acc1] at hy; split_ifs at hy with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact (List.mem_cons.mp hy).elim (fun h ↦ h ▸ (hvis p.1 hc.1).trans hp.reachable) (hvis y)
      · exact hvis y hy
    split_ifs at hx with hc2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      exact (List.mem_cons.mp hx).elim
        (fun h ↦ h ▸ (hacc1 p.2 hc2.1).trans hp.symm.reachable) (hacc1 x)
    · exact hacc1 x hx

private lemma reachable_of_mem_cboExpandIter {n : ℕ} {H : SimpleGraph (Fin n)} {v₀ : Fin n}
    {win : List (Fin n × Fin n)} (hwin : ∀ p ∈ win, H.Adj p.1 p.2) :
    ∀ (steps : ℕ) {vis : List (Fin n)}, (∀ x ∈ vis, H.Reachable v₀ x) →
      ∀ x ∈ cboExpandIter win steps vis, H.Reachable v₀ x
  | 0, _, hvis => hvis
  | k + 1, _, hvis => by
    unfold cboExpandIter; split_ifs
    · exact hvis
    · exact reachable_of_mem_cboExpandIter hwin k (reachable_of_mem_cboExpandOnce hwin hvis)

/-- Soundness of `SimpleGraph.checkFinCyclicBaseOrdering`: if
`checkFinCyclicBaseOrdering G es = true` (verifiable via `decide` on concrete small graphs), then
`G` is cyclically orderable. -/
theorem isCyclicallyOrderable_of_checkFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (es : List (Fin n × Fin n)) (h : checkFinCyclicBaseOrdering G es = true) :
    G.IsCyclicallyOrderable := by
  unfold checkFinCyclicBaseOrdering at h
  split_ifs at h with hn
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hvalid, hdist⟩, hcov⟩, hwin⟩ := h
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hmpos : 0 < es.length
  · simp only [hmpos, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hwin
    obtain ⟨hlen_nm, hwin_all⟩ := hwin
    simp only [List.all_eq_true, List.mem_finRange, forall_const] at hvalid hdist hcov hwin_all
    let toEdge : Fin es.length → G.edgeSet := fun k ↦
      ⟨s((es.get k).1, (es.get k).2), G.mem_edgeSet.mpr (of_decide_eq_true (hvalid k))⟩
    have hinj : Function.Injective toEdge := fun k₁ k₂ hEq ↦ by
      by_contra hne
      have hd := hdist k₁ k₂
      rw [beq_false_of_ne hne, Bool.false_or] at hd
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        at hd
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hd.1.elim (fun h ↦ h h1) (fun h ↦ h h2)
      · exact hd.2.elim (fun h ↦ h h1) (fun h ↦ h h2)
    have hsurj : Function.Surjective toEdge := by
      rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      have hc := hcov u v
      simp only [huv, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true,
        List.mem_finRange, true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hc
      · refine ⟨k, Subtype.ext ?_⟩
        change s((es.get k).1, (es.get k).2) = s(u, v); rw [h1, h2]
      · refine ⟨k, Subtype.ext ?_⟩
        change s((es.get k).1, (es.get k).2) = s(u, v); rw [h1, h2, Sym2.eq_swap]
    let eEquiv : Fin es.length ≃ G.edgeSet := Equiv.ofBijective toEdge ⟨hinj, hsurj⟩
    have hcardV : Nat.card (Fin n) - 1 ≤ es.length := by simpa using hlen_nm
    refine isCyclicallyOrderable_of_finEquiv hmpos hcardV eEquiv fun i ↦ ?_
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨0, hn⟩, fun v ↦ ?_⟩
    let win := (List.range (n - 1)).map fun j ↦ es.get ⟨(i.1 + j) % es.length, Nat.mod_lt _ hmpos⟩
    have hwin_adj : ∀ p ∈ win, (finProgressionGraph eEquiv i.1).Adj p.1 p.2 := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj' : j < Nat.card (Fin n) - 1 := by simpa [Nat.card_fin] using List.mem_range.mp hj
      exact (finProgressionGraph_adj_of_pos hmpos eEquiv i.1).mpr ⟨⟨j, hj'⟩, rfl⟩
    exact reachable_of_mem_cboExpandIter hwin_adj (n - 1)
      (fun x hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact Reachable.refl _)
      v (of_decide_eq_true (hwin_all i v))
  · simp only [hmpos, ↓reduceDIte, decide_eq_true_eq] at hwin
    have _ : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hwin
    exact ⟨⟨(Finite.equivFin G.edgeSet).trans (finCongr (Nat.card_coe_set_eq G.edgeSet)),
      fun _ ↦ IsTree.of_subsingleton⟩⟩

/-! #### Graph Isomorphism Invariance -/

/-- Graph isomorphisms preserve `.edgeSet.ncard`. -/
theorem CyclicBaseOrdering.iso_ncard_edgeSet_eq {G : SimpleGraph V} {G' : SimpleGraph V'}
    (φ : G ≃g G') : G.edgeSet.ncard = G'.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr φ.mapEdgeSet

/-- A graph isomorphism `φ : G ≃g G'` induces an isomorphism of corresponding progression graphs. -/
noncomputable def Iso.progressionGraphIso {G : SimpleGraph V}
    {G' : SimpleGraph V'} (φ : G ≃g G') (order : G.edgeSet ≃ Fin G.edgeSet.ncard) (i : ℕ) :
    progressionGraph order i ≃g progressionGraph (φ.mapEdgeSet.symm.trans
      (order.trans (finCongr (CyclicBaseOrdering.iso_ncard_edgeSet_eq φ)))) i where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    have hV : Nat.card V = Nat.card V' := Nat.card_congr φ.toEquiv
    have hE : G.edgeSet.ncard = G'.edgeSet.ncard := CyclicBaseOrdering.iso_ncard_edgeSet_eq φ
    simp only [progressionGraph_adj, mem_progressionEdges, RelIso.coe_fn_toEquiv]
    refine ⟨fun ⟨hab', j, hj, hord⟩ ↦ ?_, fun ⟨hab, j, hj, hord⟩ ↦ ?_⟩
    · have hab : s(a, b) ∈ G.edgeSet :=
        G.mem_edgeSet.mpr (φ.map_adj_iff.mp (G'.mem_edgeSet.mp hab'))
      have hmap : φ.mapEdgeSet.symm ⟨s(φ a, φ b), hab'⟩ = ⟨s(a, b), hab⟩ :=
        φ.mapEdgeSet.injective (φ.mapEdgeSet.apply_symm_apply _)
      exact ⟨hab, j, hV ▸ hj, by simpa [hmap, hE] using hord⟩
    · have hab' : s(φ a, φ b) ∈ G'.edgeSet :=
        G'.mem_edgeSet.mpr (φ.map_adj_iff.mpr (G.mem_edgeSet.mp hab))
      have hmap : φ.mapEdgeSet.symm ⟨s(φ a, φ b), hab'⟩ = ⟨s(a, b), hab⟩ :=
        φ.mapEdgeSet.injective (φ.mapEdgeSet.apply_symm_apply _)
      exact ⟨hab', j, hV.symm ▸ hj, by simpa [hmap, hE] using hord⟩

/-- Graph isomorphism induces a canonical equivalence of cyclic base orderings. -/
noncomputable def Iso.cyclicBaseOrderingEquiv {G : SimpleGraph V}
    {G' : SimpleGraph V'} (φ : G ≃g G') : G.CyclicBaseOrdering ≃ G'.CyclicBaseOrdering where
  toFun O := ⟨φ.mapEdgeSet.symm.trans
      (O.order.trans (finCongr (CyclicBaseOrdering.iso_ncard_edgeSet_eq φ))),
    fun i ↦ (Iso.progressionGraphIso φ O.order i).isTree_iff.mp (O.isTree_progression i)⟩
  invFun O' := ⟨φ.symm.mapEdgeSet.symm.trans
      (O'.order.trans (finCongr (CyclicBaseOrdering.iso_ncard_edgeSet_eq φ.symm))),
    fun i ↦ (Iso.progressionGraphIso φ.symm O'.order i).isTree_iff.mp (O'.isTree_progression i)⟩
  left_inv := fun ⟨ord, _⟩ ↦ by
    simp only [CyclicBaseOrdering.mk.injEq]; ext e
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    exact congrArg (fun x ↦ (ord x : ℕ)) (φ.mapEdgeSet.symm_apply_apply e)
  right_inv := fun ⟨ord', _⟩ ↦ by
    simp only [CyclicBaseOrdering.mk.injEq]; ext e
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    exact congrArg (fun x ↦ (ord' x : ℕ)) (φ.mapEdgeSet.apply_symm_apply e)

/-- Graph isomorphism preserves and reflects cyclic orderability. -/
theorem Iso.isCyclicallyOrderable_iff {G : SimpleGraph V}
    {G' : SimpleGraph V'} (φ : G ≃g G') :
    G.IsCyclicallyOrderable ↔ G'.IsCyclicallyOrderable :=
  (Iso.cyclicBaseOrderingEquiv φ).nonempty_congr

end Progressions

/-! ### 2. Spanning-Tree Density, Uniform Density, and the Kajitani–Ueno–Miyano Conjecture -/

section Density

universe u

variable {V V' : Type*}

/-- The **spanning-tree density** `|E(G)| / (|V(G)| - 1)` of a finite simple graph `G` in `ℚ`
(taking the value `0` when `Nat.card V ≤ 1`). -/
noncomputable def cboDensity (G : SimpleGraph V) : ℚ :=
  (G.edgeSet.ncard : ℚ) / ((Nat.card V - 1 : ℕ) : ℚ)

/-- Definitional expansion of `SimpleGraph.cboDensity`. -/
lemma cboDensity_def (G : SimpleGraph V) :
    G.cboDensity = (G.edgeSet.ncard : ℚ) / ((Nat.card V - 1 : ℕ) : ℚ) := rfl

/-- `SimpleGraph.cboDensity` is always nonnegative. -/
theorem cboDensity_nonneg (G : SimpleGraph V) : 0 ≤ G.cboDensity := by
  rw [cboDensity_def]; positivity

/-- Because `SimpleGraph.cboDensity` is nonnegative, `|G.cboDensity| = G.cboDensity`. -/
@[simp, grind =]
theorem abs_cboDensity (G : SimpleGraph V) : |G.cboDensity| = G.cboDensity :=
  abs_of_nonneg G.cboDensity_nonneg

/-- On a vertex type with at most one vertex, `SimpleGraph.cboDensity` is `0`. -/
@[simp]
theorem cboDensity_eq_zero_of_subsingleton [Finite V] [Subsingleton V] (G : SimpleGraph V) :
    G.cboDensity = 0 := by
  have hcard : Nat.card V ≤ 1 := natCard_le_one_of_subsingleton
  simp [cboDensity_def, show Nat.card V - 1 = 0 by omega]

/-- Formula for `SimpleGraph.cboDensity` on `[Fintype V]` with `[DecidableRel G.Adj]`. -/
theorem cboDensity_fintype [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.cboDensity = (#G.edgeFinset : ℚ) / ((Fintype.card V - 1 : ℕ) : ℚ) := by
  rw [cboDensity_def, ← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]

/-- Real cast of `SimpleGraph.cboDensity`. -/
theorem coe_cboDensity_real (G : SimpleGraph V) :
    (G.cboDensity : ℝ) = (G.edgeSet.ncard : ℝ) / ((Nat.card V - 1 : ℕ) : ℝ) := by
  simp [cboDensity_def]

/-- Graph isomorphisms preserve `SimpleGraph.cboDensity`. -/
theorem Iso.cboDensity_eq {G : SimpleGraph V} {G' : SimpleGraph V'}
    (φ : G ≃g G') : G.cboDensity = G'.cboDensity := by
  rw [cboDensity_def, cboDensity_def, CyclicBaseOrdering.iso_ncard_edgeSet_eq φ,
    Nat.card_congr φ.toEquiv]

/-- A finite simple graph `G` is **uniformly dense** if every nontrivial connected subgraph `H` of
`G` satisfies `H.coe.cboDensity ≤ G.cboDensity`. -/
def IsUniformlyDense (G : SimpleGraph V) : Prop :=
  ∀ H : G.Subgraph, H.Connected → H.verts.Nontrivial → H.coe.cboDensity ≤ G.cboDensity

/-- Definitional expansion of `SimpleGraph.IsUniformlyDense`. -/
lemma isUniformlyDense_def (G : SimpleGraph V) :
    G.IsUniformlyDense =
      ∀ H : G.Subgraph, H.Connected → H.verts.Nontrivial → H.coe.cboDensity ≤ G.cboDensity := rfl

private def Subgraph.mapIso {G : SimpleGraph V} {G' : SimpleGraph V'}
    (φ : G ≃g G') (H : G.Subgraph) : H.coe ≃g (H.map φ.toHom).coe where
  toEquiv :=
    { toFun := fun x ↦ ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨φ.symm y.1, by obtain ⟨x, hx, hEq⟩ := y.2; simpa [← hEq] using hx⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
  map_rel_iff' := by
    intro a b; simp only [Subgraph.coe_adj, Subgraph.map_adj]
    exact ⟨fun ⟨_, _, huv, hu, hv⟩ ↦ by rwa [← φ.injective hu, ← φ.injective hv],
      fun hab ↦ ⟨a.1, b.1, hab, rfl, rfl⟩⟩

private theorem Iso.isUniformlyDense_imp {G : SimpleGraph V}
    {G' : SimpleGraph V'} (φ : G ≃g G') (hG : G.IsUniformlyDense) : G'.IsUniformlyDense := by
  intro HB hHBconn hHBnt
  let HA : G.Subgraph := HB.map φ.symm.toHom
  let eSub : HB.coe ≃g HA.coe := Subgraph.mapIso φ.symm HB
  obtain ⟨u, hu, v, hv, huv⟩ := hHBnt
  rw [Iso.cboDensity_eq eSub, ← Iso.cboDensity_eq φ]
  exact hG HA ⟨eSub.connected_iff.mp hHBconn.coe⟩
    ⟨φ.symm u, ⟨u, hu, rfl⟩, φ.symm v, ⟨v, hv, rfl⟩, fun hEq ↦ huv (φ.symm.injective hEq)⟩

/-- Graph isomorphisms preserve and reflect uniform density. -/
theorem Iso.isUniformlyDense_iff {G : SimpleGraph V} {G' : SimpleGraph V'}
    (φ : G ≃g G') : G.IsUniformlyDense ↔ G'.IsUniformlyDense :=
  ⟨Iso.isUniformlyDense_imp φ, Iso.isUniformlyDense_imp φ.symm⟩

private lemma ncard_coe_edgeSet_eq (G : SimpleGraph V) (H : G.Subgraph) :
    H.coe.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- Uniform density over all nontrivial connected subgraphs is equivalent to uniform density over
all nontrivial connected induced subgraphs `G.induce S`. -/
theorem isUniformlyDense_iff_induce [Finite V] {G : SimpleGraph V} :
    G.IsUniformlyDense ↔
      ∀ S : Set V, S.Nontrivial → (G.induce S).Connected →
        (G.induce S).cboDensity ≤ G.cboDensity := by
  refine ⟨fun hG S hSnt hSconn ↦ ?_, fun hInd H hHconn hHnt ↦ ?_⟩
  · let H : G.Subgraph := (⊤ : G.Subgraph).induce S
    have hverts : H.verts = S := by simp [H]
    let hcoe : H.coe ≃g G.induce S :=
      { toFun := fun x ↦ ⟨x.1, by simpa [H] using x.2⟩
        invFun := fun y ↦ ⟨y.1, by simp [H, y.2]⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := fun {a b} ↦ by
          have ha : a.1 ∈ S := by simpa [H] using a.2
          have hb : b.1 ∈ S := by simpa [H] using b.2
          simp [H, ha, hb] }
    rw [← Iso.cboDensity_eq hcoe]
    exact hG H ⟨hcoe.symm.connected_iff.mp hSconn⟩ (hverts ▸ hSnt)
  · have hSconn : (G.induce H.verts).Connected := hHconn.coe.mono fun _ _ huv ↦ H.adj_sub huv
    have hle_edges : H.coe.edgeSet.ncard ≤ (G.induce H.verts).edgeSet.ncard :=
      Set.ncard_le_ncard (edgeSet_mono fun _ _ huv ↦ H.adj_sub huv)
    have hle_dens : H.coe.cboDensity ≤ (G.induce H.verts).cboDensity := by
      rw [cboDensity_def, cboDensity_def]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_edges) (Nat.cast_nonneg _)
    exact hle_dens.trans (hInd H.verts hHnt hSconn)

/-- Cross-multiplied integer characterization of `SimpleGraph.IsUniformlyDense`. -/
theorem isUniformlyDense_iff_mul_le [Finite V] {G : SimpleGraph V} :
    G.IsUniformlyDense ↔
      ∀ H : G.Subgraph, H.Connected → H.verts.Nontrivial →
        H.edgeSet.ncard * (Nat.card V - 1) ≤ G.edgeSet.ncard * (Nat.card H.verts - 1) := by
  refine forall_congr' fun H ↦ imp_congr_right fun _ ↦ imp_congr_right fun hHnt ↦ ?_
  have _ : Nontrivial H.verts := hHnt.coe_sort
  have hcardH : 2 ≤ Nat.card H.verts := two_le_natCard_of_nontrivial
  have hcardV : Nat.card H.verts ≤ Nat.card V :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hposH : (0 : ℚ) < ((Nat.card H.verts - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < _ by omega)
  have hposV : (0 : ℚ) < ((Nat.card V - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < _ by omega)
  rw [cboDensity_def, cboDensity_def, ncard_coe_edgeSet_eq, div_le_div_iff₀ hposH hposV]
  exact_mod_cast Iff.rfl

/-- **Kajitani–Ueno–Miyano Conjecture (1988)** (open): a finite connected simple graph is
cyclically orderable if and only if it is uniformly dense.

Reference: Y. Kajitani, S. Ueno, and H. Miyano, *"Ordering of the elements of a matroid such that
its consecutive $w$ elements are independent,"* Discrete Mathematics **72** (1988), 187–194. -/
def KajitaniUenoMiyanoConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    G.Connected → (G.IsCyclicallyOrderable ↔ G.IsUniformlyDense)

/-- Definitional expansion of `SimpleGraph.KajitaniUenoMiyanoConjecture`. -/
lemma kajitaniUenoMiyanoConjecture_def :
    KajitaniUenoMiyanoConjecture =
      ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        G.Connected → (G.IsCyclicallyOrderable ↔ G.IsUniformlyDense) := rfl

/-- Universe-polymorphic equivalence of `SimpleGraph.KajitaniUenoMiyanoConjecture` with
quantification over `[Fintype V]` in an arbitrary universe `u`. -/
theorem kajitaniUenoMiyanoConjecture_iff_forall_fintype :
    KajitaniUenoMiyanoConjecture ↔
      ∀ ⦃V : Type u⦄ [Fintype V] (G : SimpleGraph V),
        G.Connected → (G.IsCyclicallyOrderable ↔ G.IsUniformlyDense) := by
  refine ⟨fun h V _ G hG ↦ ?_, fun h V _ G hG ↦ ?_⟩
  · let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let φ : G ≃g G.map eV.toEmbedding := Iso.map eV G
    rw [Iso.isCyclicallyOrderable_iff φ, Iso.isUniformlyDense_iff φ]
    exact h (G.map eV.toEmbedding) (φ.connected_iff.mp hG)
  · obtain ⟨n, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
    let eLift : V ≃ ULift.{u} (Fin n) := eV.trans Equiv.ulift.symm
    let φ : G ≃g G.map eLift.toEmbedding := Iso.map eLift G
    rw [Iso.isCyclicallyOrderable_iff φ, Iso.isUniformlyDense_iff φ]
    exact h (G.map eLift.toEmbedding) (φ.connected_iff.mp hG)

end Density

/-! ### 3. Unconditional Necessity and Minimum-Degree Bounds -/

section NecessityAndDegree

variable {V : Type*}

/-- **Necessity of Uniform Density (Kajitani–Ueno–Miyano, 1988)**: every cyclically orderable
finite simple graph is uniformly dense. -/
theorem IsCyclicallyOrderable.isUniformlyDense [Finite V] {G : SimpleGraph V}
    (hG : G.IsCyclicallyOrderable) : G.IsUniformlyDense := by
  obtain ⟨O⟩ := hG; rw [isUniformlyDense_iff_mul_le]; intro H hHconn _
  let _ := Fintype.ofFinite V; classical
  have _ : Nonempty H.verts := hHconn.nonempty.to_subtype
  have hlen : Nat.card V - 1 ≤ G.edgeSet.ncard := O.card_vert_sub_one_le_ncard_edgeSet
  set m := G.edgeSet.ncard
  let EH : Finset (Sym2 V) := H.edgeSet.toFinset
  have hEH_card : #EH = H.edgeSet.ncard := (Set.ncard_eq_toFinset_card' H.edgeSet).symm
  have hrow : ∀ e ∈ EH,
      #{i : Fin m | e ∈ progressionEdges O.order i.1} = Nat.card V - 1 := fun e he ↦
    card_filter_mem_progressionEdges O.order hlen (H.edgeSet_subset (Set.mem_toFinset.mp he))
  have hcol : ∀ i : Fin m,
      #{e ∈ EH | e ∈ progressionEdges O.order i.1} ≤ Nat.card H.verts - 1 := by
    intro i
    let Ki : SimpleGraph H.verts := H.coe ⊓ (progressionGraph O.order i.1).induce H.verts
    have hAcyc : Ki.IsAcyclic :=
      ((O.isTree_progression i.1).isAcyclic.induce H.verts).anti inf_le_right
    have hKi_bound : Ki.edgeSet.ncard + 1 ≤ Nat.card H.verts := hAcyc.ncard_edgeSet_add_one_le_card
    have hsub : (({e ∈ EH | e ∈ progressionEdges O.order i.1} : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
        Sym2.map Subtype.val '' Ki.edgeSet := by
      intro e he; simp only [Finset.coe_filter, Set.mem_ofPred_eq, EH, Set.mem_toFinset] at he
      induction e using Sym2.ind with | _ u v =>
      have huv : H.Adj u v := H.mem_edgeSet.mp he.1
      exact ⟨s(⟨u, H.edge_vert huv⟩, ⟨v, H.edge_vert (H.adj_symm huv)⟩),
        Ki.mem_edgeSet.mpr ⟨huv, (progressionGraph_adj O.order i.1).mpr he.2⟩, rfl⟩
    have hle_ncard : #{e ∈ EH | e ∈ progressionEdges O.order i.1} ≤ Ki.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub).trans
        (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).le
    omega
  have hswap : (∑ e ∈ EH, #{i : Fin m | e ∈ progressionEdges O.order i.1}) =
      ∑ i : Fin m, #{e ∈ EH | e ∈ progressionEdges O.order i.1} := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hLHS : (∑ e ∈ EH, #{i : Fin m | e ∈ progressionEdges O.order i.1}) =
      H.edgeSet.ncard * (Nat.card V - 1) := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, hEH_card]
  have hRHS : (∑ i : Fin m, #{e ∈ EH | e ∈ progressionEdges O.order i.1}) ≤
      m * (Nat.card H.verts - 1) := (Finset.sum_le_sum fun i _ ↦ hcol i).trans (by simp)
  omega

/-- Because necessity holds unconditionally, `SimpleGraph.KajitaniUenoMiyanoConjecture` is
equivalent to its sufficiency direction (every finite connected uniformly dense graph is
cyclically orderable). -/
theorem kajitaniUenoMiyanoConjecture_iff_sufficiency :
    KajitaniUenoMiyanoConjecture ↔
      ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        G.Connected → G.IsUniformlyDense → G.IsCyclicallyOrderable :=
  ⟨fun h _ _ G hconn hd ↦ (h G hconn).mpr hd,
   fun h _ _ G hconn ↦ ⟨IsCyclicallyOrderable.isUniformlyDense, h G hconn⟩⟩

/-- **Vertex-Degree Lower Bound for Cyclically Orderable Graphs (Li–Yang–Zhang, 2021)**: in any
cyclically orderable finite simple graph on at least two vertices, every vertex `v` satisfies
`G.cboDensity ≤ G.degree v`. -/
theorem IsCyclicallyOrderable.cboDensity_le_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nontrivial V] (hG : G.IsCyclicallyOrderable) (v : V) :
    G.cboDensity ≤ (G.degree v : ℚ) := by
  obtain ⟨O⟩ := hG; classical
  have hcardV : 2 ≤ Nat.card V := two_le_natCard_of_nontrivial
  have hlen : Nat.card V - 1 ≤ G.edgeSet.ncard := O.card_vert_sub_one_le_ncard_edgeSet
  set m := G.edgeSet.ncard; let Iv : Finset (Sym2 V) := G.incidenceFinset v
  have hrow : ∀ e ∈ Iv,
      #{i : Fin m | e ∈ progressionEdges O.order i.1} = Nat.card V - 1 := fun e he ↦
    card_filter_mem_progressionEdges O.order hlen
      (G.incidenceSet_subset v (G.mem_incidenceFinset.mp he))
  have hcol : ∀ i : Fin m, 1 ≤ #{e ∈ Iv | e ∈ progressionEdges O.order i.1} := by
    intro i; obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨p⟩ := (O.isTree_progression i.1).connected v u
    have hadj_i : (progressionGraph O.order i.1).Adj v p.snd :=
      p.adj_snd (Walk.not_nil_of_ne huv.symm)
    have hadj_G : G.Adj v p.snd := progressionGraph_le O.order i.1 hadj_i
    exact Finset.card_pos.mpr ⟨s(v, p.snd), Finset.mem_filter.mpr
      ⟨G.mem_incidenceFinset.mpr ⟨G.mem_edgeSet.mpr hadj_G, Sym2.mem_mk_left v p.snd⟩,
       (progressionGraph_adj O.order i.1).mp hadj_i⟩⟩
  have hswap : (∑ i : Fin m, #{e ∈ Iv | e ∈ progressionEdges O.order i.1}) =
      ∑ e ∈ Iv, #{i : Fin m | e ∈ progressionEdges O.order i.1} := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hmul : m ≤ G.degree v * (Nat.card V - 1) := by
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, #{e ∈ Iv | e ∈ progressionEdges O.order i.1} :=
          Finset.sum_le_sum fun i _ ↦ hcol i
      _ = G.degree v * (Nat.card V - 1) := by
          rw [hswap, Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul,
            G.card_incidenceFinset_eq_degree v]
  have hpos : (0 : ℚ) < ((Nat.card V - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < _ by omega)
  rw [cboDensity_def, div_le_iff₀ hpos]; exact_mod_cast hmul

/-- **Minimum-Degree Lower Bound for Cyclically Orderable Graphs (Li–Yang–Zhang, 2021)**: in any
cyclically orderable finite simple graph on at least two vertices, `G.cboDensity ≤ G.minDegree`. -/
theorem IsCyclicallyOrderable.cboDensity_le_minDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nontrivial V] (hG : G.IsCyclicallyOrderable) :
    G.cboDensity ≤ (G.minDegree : ℚ) := by
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex; exact hv ▸ hG.cboDensity_le_degree v

private lemma nontrivial_of_edgeSet_nonempty {G : SimpleGraph V} (hne : G.edgeSet.Nonempty) :
    Nontrivial V := by
  obtain ⟨e, he⟩ := hne; induction e using Sym2.ind with | _ u v =>
  exact ⟨⟨u, v, (G.mem_edgeSet.mp he).ne⟩⟩

/-- Edge-nonempty formulation of `SimpleGraph.IsCyclicallyOrderable.cboDensity_le_degree`. -/
theorem IsCyclicallyOrderable.cboDensity_le_degree_of_edgeSet_nonempty [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCyclicallyOrderable)
    (hne : G.edgeSet.Nonempty) (v : V) : G.cboDensity ≤ (G.degree v : ℚ) := by
  have _ : Nontrivial V := nontrivial_of_edgeSet_nonempty hne; exact hG.cboDensity_le_degree v

/-- Edge-nonempty formulation of `SimpleGraph.IsCyclicallyOrderable.cboDensity_le_minDegree`. -/
theorem IsCyclicallyOrderable.cboDensity_le_minDegree_of_edgeSet_nonempty [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCyclicallyOrderable)
    (hne : G.edgeSet.Nonempty) : G.cboDensity ≤ (G.minDegree : ℚ) := by
  have _ : Nontrivial V := nontrivial_of_edgeSet_nonempty hne; exact hG.cboDensity_le_minDegree

end NecessityAndDegree

/-! ### 4. Unconditional Cyclically Orderable Graph Families -/

section Families

variable {V : Type*}

/-- Every simple graph on a nonempty vertex type with at most one element is cyclically
orderable. -/
theorem isCyclicallyOrderable_of_subsingleton [Finite V] [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) : G.IsCyclicallyOrderable :=
  ⟨⟨(Finite.equivFin G.edgeSet).trans (finCongr (Nat.card_coe_set_eq G.edgeSet)),
    fun _ ↦ IsTree.of_subsingleton⟩⟩

/-- Every finite tree is cyclically orderable: every progression has `Nat.card V - 1 = |E(G)|`
edges and therefore coincides with the tree itself. -/
theorem IsTree.isCyclicallyOrderable [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.IsCyclicallyOrderable := by
  let order : G.edgeSet ≃ Fin G.edgeSet.ncard :=
    (Finite.equivFin G.edgeSet).trans (finCongr (Nat.card_coe_set_eq G.edgeSet))
  have hcard : G.edgeSet.ncard + 1 = Nat.card V := hG.ncard_edgeSet_add_one
  refine ⟨⟨order, fun i ↦ ?_⟩⟩
  have hprog_eq : progressionEdges order i = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le (progressionEdges_subset_edgeSet order i)
      (by rw [ncard_progressionEdges order i (by omega)]; omega)
  rwa [progressionGraph_def, hprog_eq, fromEdgeSet_edgeSet]

/-- Every cycle graph `cycleGraph n` on `n ≥ 3` vertices is cyclically orderable. -/
theorem isCyclicallyOrderable_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsCyclicallyOrderable := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let N := m + 3
  have hN_pos : 0 < N := by omega
  let toEdge : Fin N → (cycleGraph N).edgeSet := fun k ↦
    ⟨s(k, k + 1),
      (cycleGraph N).mem_edgeSet.mpr (cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left k 1)))⟩
  have hinj : Function.Injective toEdge := fun a b hEq ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have hsum : b + ((1 : Fin N) + 1) = b + 0 := by rw [← add_assoc, ← h1, h2, add_zero]
      have htwo : ((1 : Fin N) + 1).val = 0 := congrArg Fin.val (add_left_cancel hsum)
      have hval : ((1 : Fin N) + 1).val = 2 := by
        simp [Fin.add_def, Nat.mod_eq_of_lt (show 1 < N by omega),
          Nat.mod_eq_of_lt (show 2 < N by omega)]
      rw [htwo] at hval; omega
  have hsurj : Function.Surjective toEdge := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    rcases cycleGraph_adj.mp ((cycleGraph N).mem_edgeSet.mp he) with huv | hvu
    · refine ⟨v, Subtype.ext ?_⟩
      change s(v, v + 1) = s(u, v); rw [eq_add_of_sub_eq' huv, Sym2.eq_swap]
    · refine ⟨u, Subtype.ext ?_⟩
      change s(u, u + 1) = s(u, v); rw [eq_add_of_sub_eq' hvu]
  let eEquiv : Fin N ≃ (cycleGraph N).edgeSet := Equiv.ofBijective toEdge ⟨hinj, hsurj⟩
  refine isCyclicallyOrderable_of_finEquiv hN_pos (by rw [Nat.card_fin]; omega) eEquiv fun i ↦ ?_
  refine (connected_iff_exists_forall_reachable _).mpr ⟨i, fun x ↦ ?_⟩
  have hstep : ∀ r : ℕ, (hr : r < N) →
      (finProgressionGraph eEquiv i.1).Reachable i (i + ⟨r, hr⟩) := by
    intro r; induction r with
    | zero => intro hr; have hz : (⟨0, hr⟩ : Fin N) = 0 := rfl; rw [hz, add_zero]
    | succ r ih =>
      intro hr
      have hr' : r < N := Nat.lt_of_succ_lt hr
      have hj : r < Nat.card (Fin N) - 1 := by rw [Nat.card_fin]; omega
      have hadj : (finProgressionGraph eEquiv i.1).Adj (i + ⟨r, hr'⟩) (i + ⟨r, hr'⟩ + 1) := by
        rw [finProgressionGraph_adj_of_pos hN_pos]; refine ⟨⟨r, hj⟩, ?_⟩
        have hidx : (⟨(i.1 + r) % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = i + ⟨r, hr'⟩ := by
          ext; simp [Fin.add_def]
        change (toEdge ⟨(i.1 + r) % N, Nat.mod_lt _ hN_pos⟩).1 = _; rw [hidx]
      have hnext : i + ⟨r, hr'⟩ + 1 = i + ⟨r + 1, hr⟩ := by ext; simp [Fin.add_def, Nat.add_assoc]
      exact (ih hr').trans (hnext ▸ hadj.reachable)
  have hx : i + ⟨(x - i).val, (x - i).isLt⟩ = x := by simp
  exact hx ▸ hstep (x - i).val (x - i).isLt

/-! #### Complete Graphs (`⊤` and `completeGraph`) -/

private noncomputable def equivEdgeSetTopOfInj [Fintype V] {m : ℕ}
    (hm : 2 * m = Fintype.card V * (Fintype.card V - 1))
    (f : Fin m → (⊤ : SimpleGraph V).edgeSet) (hf : Function.Injective f) :
    Fin m ≃ (⊤ : SimpleGraph V).edgeSet := by
  classical
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, ?_⟩)
  have hsum : 2 * #(⊤ : SimpleGraph V).edgeFinset = Fintype.card V * (Fintype.card V - 1) := by
    rw [← (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges]
    simp [(IsRegularOfDegree.top (V := V)).degree_eq]
  have hc : Fintype.card (⊤ : SimpleGraph V).edgeSet = #(⊤ : SimpleGraph V).edgeFinset :=
    (Set.toFinset_card _).symm
  rw [Fintype.card_fin, hc]; omega

private lemma mul_mod_div_eq {n k a q r : ℕ} (hk : 0 < k) (hr : r < k) (hn : 0 < n) :
    ((a * k + (q * k + r)) % (n * k)) / k = (a + q) % n ∧
      ((a * k + (q * k + r)) % (n * k)) % k = r := by
  let t' := (a + q) % n
  have ht' : t' < n := Nat.mod_lt _ hn
  have hlt_m : t' * k + r < n * k :=
    (Nat.add_lt_add_left hr _).trans_le (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right k ht')
  have hexp : a * k + (q * k + r) = (t' * k + r) + (n * k) * ((a + q) / n) := by
    have hdiv := (Nat.div_add_mod (a + q) n).symm
    calc a * k + (q * k + r) = (a + q) * k + r := by ring
      _ = (n * ((a + q) / n) + t') * k + r := by rw [← hdiv]
      _ = (t' * k + r) + (n * k) * ((a + q) / n) := by ring
  rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_m]
  exact ⟨by rw [Nat.add_comm (t' * k) r, Nat.add_mul_div_right _ _ hk,
      Nat.div_eq_of_lt hr, zero_add],
    by rw [Nat.add_comm (t' * k) r, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩

private lemma zmod_add_sub_of_add_eq {N a c r : ℕ} (b : ZMod N) (h : a + c = N + r) :
    b + (r : ZMod N) - (a : ZMod N) = b + (c : ZMod N) := by
  have hc : ((a + c : ℕ) : ZMod N) = ((N + r : ℕ) : ZMod N) := congrArg Nat.cast h
  have h0 : (N : ZMod N) = 0 := ZMod.natCast_self N
  push_cast at hc
  rw [h0, zero_add] at hc
  linear_combination -hc

private lemma zmod_pred_identities {N z : ℕ} (b : ZMod N) (hz : 1 ≤ z) :
    b + 1 - ((z - 1 : ℕ) : ZMod N) = b + 2 - (z : ZMod N) ∧
      b + 1 + ((z - 1 : ℕ) : ZMod N) = b + (z : ZMod N) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hz
  simp only [Nat.add_sub_cancel]; push_cast; exact ⟨by ring, by ring⟩

private lemma zmod_chord_ne {N d : ℕ} (hd1 : 1 ≤ d) (hd2 : 2 * d < N) (t : ZMod N) :
    t - (d : ZMod N) ≠ t + (d : ZMod N) := by
  intro hEq
  have hzero : ((2 * d : ℕ) : ZMod N) = 0 := by push_cast; linear_combination hEq.symm
  have hle : N ≤ 2 * d := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ N).mp hzero)
  omega

private lemma zmod_chord_inj {k t₁ t₂ d₁ d₂ : ℕ} (ht₁ : t₁ < 2 * k + 1) (ht₂ : t₂ < 2 * k + 1)
    (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ k) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ k)
    (hEq : (s((t₁ : ZMod (2 * k + 1)) - (d₁ : ZMod (2 * k + 1)),
              (t₁ : ZMod (2 * k + 1)) + (d₁ : ZMod (2 * k + 1))) : Sym2 (ZMod (2 * k + 1))) =
           s((t₂ : ZMod (2 * k + 1)) - (d₂ : ZMod (2 * k + 1)),
             (t₂ : ZMod (2 * k + 1)) + (d₂ : ZMod (2 * k + 1)))) :
    t₁ = t₂ ∧ d₁ = d₂ := by
  let N := 2 * k + 1
  rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h2d : ((2 * d₁ : ℕ) : ZMod N) = ((2 * d₂ : ℕ) : ZMod N) := by
      push_cast; linear_combination h2 - h1
    have hv := congrArg ZMod.val h2d
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have hd : d₁ = d₂ := by omega
    subst hd
    have htv := congrArg ZMod.val (by linear_combination h1 : (t₁ : ZMod N) = (t₂ : ZMod N))
    rw [ZMod.val_natCast_of_lt ht₁, ZMod.val_natCast_of_lt ht₂] at htv
    exact ⟨htv, rfl⟩
  · exfalso
    have hsum0 : ((2 * d₁ + 2 * d₂ : ℕ) : ZMod N) = 0 := by push_cast; linear_combination h2 - h1
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ N).mp hsum0
    have hc1 : c = 1 := by dsimp only [N] at hc; nlinarith
    subst hc1; dsimp only [N] at hc; omega

private theorem isCyclicallyOrderable_top_odd {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (ZMod (2 * k + 1))).IsCyclicallyOrderable := by
  let N := 2 * k + 1; let m := N * k
  have hm_pos : 0 < m := Nat.mul_pos (by omega) hk
  have hcardZ : Nat.card (ZMod N) = N := by rw [Nat.card_eq_fintype_card, ZMod.card]
  let toEdge : Fin m → (⊤ : SimpleGraph (ZMod N)).edgeSet := fun p ↦
    ⟨s(((p.1 / k : ℕ) : ZMod N) - ((p.1 % k + 1 : ℕ) : ZMod N),
       ((p.1 / k : ℕ) : ZMod N) + ((p.1 % k + 1 : ℕ) : ZMod N)), by
      rw [mem_edgeSet, top_adj]; have hrp : p.1 % k < k := Nat.mod_lt _ hk
      exact zmod_chord_ne (by omega) (by omega) _⟩
  have hinj : Function.Injective toEdge := fun p₁ p₂ hEq ↦ by
    have ht₁ : p₁.1 / k < N := Nat.div_lt_of_lt_mul (by simpa [m, mul_comm] using p₁.2)
    have ht₂ : p₂.1 / k < N := Nat.div_lt_of_lt_mul (by simpa [m, mul_comm] using p₂.2)
    have hr₁ : p₁.1 % k < k := Nat.mod_lt _ hk; have hr₂ : p₂.1 % k < k := Nat.mod_lt _ hk
    obtain ⟨ht, hd⟩ := zmod_chord_inj ht₁ ht₂ (by omega) (by omega) (by omega) (by omega)
      (congrArg Subtype.val hEq)
    ext; rw [← Nat.div_add_mod p₁.1 k, ← Nat.div_add_mod p₂.1 k, ht,
      show p₁.1 % k = p₂.1 % k by omega]
  let eEquiv := equivEdgeSetTopOfInj
    (by rw [ZMod.card]; dsimp only [N, m]; simp only [Nat.add_sub_cancel]; ring) toEdge hinj
  have hlen : Nat.card (ZMod N) - 1 ≤ m := by
    rw [hcardZ]; dsimp only [N, m]; simp only [Nat.add_sub_cancel]; nlinarith
  refine isCyclicallyOrderable_of_finEquiv hm_pos hlen eEquiv fun i ↦ ?_
  let t₀ := i.1 / k; let r₀ := i.1 % k
  have hr₀ : r₀ < k := Nat.mod_lt _ hk
  have hi_decomp : i.1 = t₀ * k + r₀ := by dsimp only [t₀, r₀]; rw [mul_comm, Nat.div_add_mod]
  let b : ZMod N := (t₀ : ZMod N)
  have hadj_w : ∀ q d : ℕ, 1 ≤ d → d ≤ k → r₀ ≤ q * k + (d - 1) → q * k + (d - 1) - r₀ < 2 * k →
      (finProgressionGraph eEquiv i.1).Adj
        (b + (q : ZMod N) - (d : ZMod N)) (b + (q : ZMod N) + (d : ZMod N)) := by
    intro q d hd1 hdk hlow hhigh
    rw [finProgressionGraph_adj_of_pos hm_pos]
    refine ⟨⟨q * k + (d - 1) - r₀, by rw [hcardZ]; omega⟩, ?_⟩
    have hij : i.1 + (q * k + (d - 1) - r₀) = t₀ * k + (q * k + (d - 1)) := by omega
    obtain ⟨hdiv, hmod⟩ := mul_mod_div_eq (n := N) hk (by omega : d - 1 < k) (by omega)
      (a := t₀) (q := q)
    change (toEdge ⟨(i.1 + (q * k + (d - 1) - r₀)) % m, _⟩).1 = _
    dsimp only [toEdge, m]
    rw [hij, hdiv, hmod, show d - 1 + 1 = d by omega, ZMod.natCast_mod, Nat.cast_add]
  have hq0 : ∀ d : ℕ, r₀ < d → d ≤ k →
      (finProgressionGraph eEquiv i.1).Adj (b - (d : ZMod N)) (b + (d : ZMod N)) :=
    fun d hdr hdk ↦ by simpa using hadj_w 0 d (by omega) hdk (by omega) (by omega)
  have hq1 : ∀ d : ℕ, 1 ≤ d → d ≤ k →
      (finProgressionGraph eEquiv i.1).Adj (b + 1 - (d : ZMod N)) (b + 1 + (d : ZMod N)) :=
    fun d hd1 hdk ↦ by simpa using hadj_w 1 d hd1 hdk (by omega) (by omega)
  have hq2 : ∀ d : ℕ, 1 ≤ d → d ≤ r₀ →
      (finProgressionGraph eEquiv i.1).Adj (b + 2 - (d : ZMod N)) (b + 2 + (d : ZMod N)) :=
    fun d hd1 hdr ↦ by
      simpa [show ((2 : ℕ) : ZMod N) = 2 from rfl] using
        hadj_w 2 d hd1 (by omega) (by omega) (by omega)
  have hreach_top : ∀ s z : ℕ, 1 ≤ z → z ≤ k + 1 → k + 1 - z ≤ s →
      (finProgressionGraph eEquiv i.1).Reachable
        (b + (z : ZMod N)) (b + ((k + 1 : ℕ) : ZMod N)) := by
    intro s; induction s with
    | zero => intro z _ hz2 hzs; have hzk : z = k + 1 := (by omega); rw [hzk]
    | succ s ih =>
      intro z hz1 hz2 hzs
      rcases eq_or_lt_of_le hz2 with hzk1 | hz_lt
      · rw [hzk1]
      · rcases eq_or_lt_of_le (show z ≤ k by omega) with hzk | hz_lt_k
        · rw [hzk]
          have hneg : b - (k : ZMod N) = b + ((k + 1 : ℕ) : ZMod N) := by
            simpa using zmod_add_sub_of_add_eq b (show k + (k + 1) = N + 0 by omega)
          exact hneg ▸ (hq0 k hr₀ le_rfl).symm.reachable
        · rcases lt_or_ge r₀ z with hrz | hzr
          · have h2 := hq1 (z + 1) (by omega) (by omega)
            rw [show b + 1 - ((z + 1 : ℕ) : ZMod N) = b - (z : ZMod N) by push_cast; ring,
                show b + 1 + ((z + 1 : ℕ) : ZMod N) = b + ((z + 2 : ℕ) : ZMod N) by
                  push_cast; ring] at h2
            exact ((hq0 z hrz (by omega)).symm.reachable.trans h2.reachable).trans
              (ih (z + 2) (by omega) (by omega) (by omega))
          · rcases eq_or_lt_of_le hz1 with rfl | hz_gt1
            · have h2 := hq2 1 le_rfl hzr
              rw [show b + 2 - ((1 : ℕ) : ZMod N) = b + ((1 : ℕ) : ZMod N) by push_cast; ring,
                  show b + 2 + ((1 : ℕ) : ZMod N) = b + ((3 : ℕ) : ZMod N) by push_cast; ring] at h2
              exact h2.reachable.trans (ih 3 (by omega) (by omega) (by omega))
            · have h1 := (hq1 (z - 1) (by omega) (by omega)).symm
              obtain ⟨he1, he2⟩ := zmod_pred_identities b (by omega : 1 ≤ z)
              rw [he1, he2] at h1
              have h2 := hq2 z (by omega) hzr
              rw [show b + 2 + (z : ZMod N) = b + ((z + 2 : ℕ) : ZMod N) by push_cast; ring] at h2
              exact (h1.reachable.trans h2.reachable).trans
                (ih (z + 2) (by omega) (by omega) (by omega))
  refine (connected_iff_exists_forall_reachable _).mpr ⟨b + ((k + 1 : ℕ) : ZMod N), fun v ↦ ?_⟩
  symm; let x : ℕ := (v - b).val; have hx_lt : x < N := (v - b).val_lt
  rw [show v = b + (x : ZMod N) by simp [x]]
  rcases Nat.eq_zero_or_pos x with hx0 | hx_pos
  · rw [hx0]; have h0 := hq1 1 le_rfl hk
    rw [show b + 1 - ((1 : ℕ) : ZMod N) = b + ((0 : ℕ) : ZMod N) by push_cast; ring,
        show b + 1 + ((1 : ℕ) : ZMod N) = b + ((2 : ℕ) : ZMod N) by push_cast; ring] at h0
    exact h0.reachable.trans (hreach_top (k + 1) 2 (by omega) (by omega) (by omega))
  · rcases le_or_gt x (k + 1) with hx_le | hx_gt
    · exact hreach_top (k + 1) x hx_pos hx_le (by omega)
    · let d : ℕ := 2 * k + 2 - x
      have hstep := hq1 d (by omega) (by omega)
      have heq1 : b + 1 - (d : ZMod N) = b + (x : ZMod N) := by
        simpa using zmod_add_sub_of_add_eq b (show d + x = N + 1 by omega)
      rw [heq1, show b + 1 + (d : ZMod N) = b + ((1 + d : ℕ) : ZMod N) by push_cast; ring] at hstep
      exact hstep.reachable.trans (hreach_top (k + 1) (1 + d) (by omega) (by omega) (by omega))

private theorem isCyclicallyOrderable_top_even (k₀ : ℕ) :
    (⊤ : SimpleGraph (Option (ZMod (2 * (k₀ + 1) + 1)))).IsCyclicallyOrderable := by
  let k' := k₀ + 1; let k := k' + 1; let M := 2 * k' + 1; let m := M * k
  have hm_pos : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hcard_opt : Nat.card (Option (ZMod M)) = 2 * k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]; omega
  let toEdge : Fin m → (⊤ : SimpleGraph (Option (ZMod M))).edgeSet := fun p ↦
    if hr0 : p.1 % k = 0 then ⟨s(some ((p.1 / k : ℕ) : ZMod M), none), by simp⟩
    else ⟨s(some (((p.1 / k : ℕ) : ZMod M) - ((p.1 % k : ℕ) : ZMod M)),
            some (((p.1 / k : ℕ) : ZMod M) + ((p.1 % k : ℕ) : ZMod M))), by
      rw [mem_edgeSet, top_adj, ne_eq, Option.some.injEq]
      have hlt : p.1 % k < k := Nat.mod_lt _ (by omega)
      exact zmod_chord_ne (by omega) (by dsimp only [M, k] at hlt ⊢; omega) _⟩
  have hinj : Function.Injective toEdge := fun p₁ p₂ hEq ↦ by
    have ht₁ : p₁.1 / k < M := Nat.div_lt_of_lt_mul (by simpa [m, mul_comm] using p₁.2)
    have ht₂ : p₂.1 / k < M := Nat.div_lt_of_lt_mul (by simpa [m, mul_comm] using p₂.2)
    have hr₁ : p₁.1 % k < k := Nat.mod_lt _ (by omega)
    have hr₂ : p₂.1 % k < k := Nat.mod_lt _ (by omega)
    have hval := congrArg Subtype.val hEq; dsimp only [toEdge] at hval
    split_ifs at hval with h10 h20 h20
    · rcases Sym2.eq_iff.mp hval with ⟨hs, _⟩ | ⟨hs, _⟩
      · have htv := congrArg ZMod.val (Option.some.inj hs)
        rw [ZMod.val_natCast_of_lt ht₁, ZMod.val_natCast_of_lt ht₂] at htv
        ext; rw [← Nat.div_add_mod p₁.1 k, ← Nat.div_add_mod p₂.1 k, htv, h10, h20]
      · exact absurd hs (by simp)
    · rcases Sym2.eq_iff.mp hval with ⟨_, hs⟩ | ⟨_, hs⟩ <;> exact absurd hs (by simp)
    · rcases Sym2.eq_iff.mp hval with ⟨_, hs⟩ | ⟨hs, _⟩ <;> exact absurd hs (by simp)
    · have hsym :
          (s(((p₁.1 / k : ℕ) : ZMod M) - ((p₁.1 % k : ℕ) : ZMod M),
             ((p₁.1 / k : ℕ) : ZMod M) + ((p₁.1 % k : ℕ) : ZMod M)) : Sym2 (ZMod M)) =
          s(((p₂.1 / k : ℕ) : ZMod M) - ((p₂.1 % k : ℕ) : ZMod M),
            ((p₂.1 / k : ℕ) : ZMod M) + ((p₂.1 % k : ℕ) : ZMod M)) := by
        rcases Sym2.eq_iff.mp hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Option.some.inj ha, Option.some.inj hb⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Option.some.inj ha, Option.some.inj hb⟩)
      obtain ⟨ht, hr⟩ := zmod_chord_inj ht₁ ht₂ (by omega) (by omega) (by omega) (by omega) hsym
      ext; rw [← Nat.div_add_mod p₁.1 k, ← Nat.div_add_mod p₂.1 k, ht, hr]
  let eEquiv := equivEdgeSetTopOfInj
    (by rw [Fintype.card_option, ZMod.card]; dsimp only [k, M, m]; simp only [Nat.add_sub_cancel];
        ring) toEdge hinj
  have hlen : Nat.card (Option (ZMod M)) - 1 ≤ m := by
    rw [hcard_opt, show 2 * k - 1 = M by omega]; exact Nat.le_mul_of_pos_right M (by omega)
  refine isCyclicallyOrderable_of_finEquiv hm_pos hlen eEquiv fun i ↦ ?_
  let t₀ := i.1 / k; let r₀ := i.1 % k
  have hr₀ : r₀ < k := Nat.mod_lt _ (by omega)
  have hi_decomp : i.1 = t₀ * k + r₀ := by dsimp only [t₀, r₀]; rw [mul_comm, Nat.div_add_mod]
  let b : ZMod M := (t₀ : ZMod M)
  have hadj_apex : ∀ q : ℕ, r₀ ≤ q * k → q * k - r₀ < M →
      (finProgressionGraph eEquiv i.1).Adj (some (b + (q : ZMod M))) none := by
    intro q hlow hhigh; rw [finProgressionGraph_adj_of_pos hm_pos]
    refine ⟨⟨q * k - r₀, by rw [hcard_opt]; omega⟩, ?_⟩
    have hij : i.1 + (q * k - r₀) = t₀ * k + (q * k + 0) := by omega
    obtain ⟨hdiv, hmod⟩ := mul_mod_div_eq (n := M) (by omega : 0 < k) (by omega : 0 < k)
      (by omega) (a := t₀) (q := q)
    change (toEdge ⟨(i.1 + (q * k - r₀)) % m, _⟩).1 = _
    dsimp only [toEdge, m]; rw [hij]; split_ifs
    dsimp only; rw [hdiv, ZMod.natCast_mod, Nat.cast_add]
  have hadj_chord : ∀ q d : ℕ, 1 ≤ d → d ≤ k - 1 → r₀ ≤ q * k + d → q * k + d - r₀ < M →
      (finProgressionGraph eEquiv i.1).Adj
        (some (b + (q : ZMod M) - (d : ZMod M))) (some (b + (q : ZMod M) + (d : ZMod M))) := by
    intro q d hd1 hdk hlow hhigh; rw [finProgressionGraph_adj_of_pos hm_pos]
    refine ⟨⟨q * k + d - r₀, by rw [hcard_opt]; omega⟩, ?_⟩
    have hij : i.1 + (q * k + d - r₀) = t₀ * k + (q * k + d) := by omega
    obtain ⟨hdiv, hmod⟩ := mul_mod_div_eq (n := M) (by omega : 0 < k) (by omega : d < k)
      (by omega) (a := t₀) (q := q)
    change (toEdge ⟨(i.1 + (q * k + d - r₀)) % m, _⟩).1 = _
    dsimp only [toEdge, m]; rw [hij]; split_ifs with hr0
    · omega
    · dsimp only; rw [hdiv, hmod, ZMod.natCast_mod, Nat.cast_add]
  rcases Nat.eq_zero_or_pos r₀ with hr₀0 | hr₀_pos
  · have hapex0 : (finProgressionGraph eEquiv i.1).Adj (some b) none := by
      simpa using hadj_apex 0 (by omega) (by omega)
    have hapex1 : (finProgressionGraph eEquiv i.1).Adj (some (b + 1)) none := by
      simpa using hadj_apex 1 (by omega) (by omega)
    have hq0 : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
        (finProgressionGraph eEquiv i.1).Adj (some (b - (d : ZMod M))) (some (b + (d : ZMod M))) :=
      fun d hd1 hdk ↦ by simpa using hadj_chord 0 d hd1 hdk (by omega) (by omega)
    have hq1 : ∀ d : ℕ, 1 ≤ d → d ≤ k - 2 →
        (finProgressionGraph eEquiv i.1).Adj
          (some (b + 1 - (d : ZMod M))) (some (b + 1 + (d : ZMod M))) :=
      fun d hd1 hdk ↦ by simpa using hadj_chord 1 d hd1 (by omega) (by omega) (by omega)
    have hreach_none : ∀ s z : ℕ, z ≤ k - 1 → z ≤ s →
        (finProgressionGraph eEquiv i.1).Reachable (some (b + (z : ZMod M))) none := by
      intro s; induction s with
      | zero =>
        intro z _ hzs; have hz0 : z = 0 := (by omega); rw [hz0]; simpa using hapex0.reachable
      | succ s ih =>
        intro z hzk hzs; rcases le_or_gt z s with hle_s | hgt_s
        · exact ih z hzk hle_s
        · rcases eq_or_lt_of_le (show 1 ≤ z by omega) with rfl | hz_ge2
          · simpa using hapex1.reachable
          · have h1 := (hq1 (z - 1) (by omega) (by omega)).symm
            obtain ⟨he1, he2⟩ := zmod_pred_identities b (by omega : 1 ≤ z); rw [he1, he2] at h1
            rcases eq_or_lt_of_le (show 2 ≤ z by omega) with rfl | hz_ge3
            · rw [show b + 2 - ((2 : ℕ) : ZMod M) = b by push_cast; ring] at h1
              exact h1.reachable.trans hapex0.reachable
            · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hz_ge3
              rw [show b + 2 - ((u + 3 : ℕ) : ZMod M) = b - ((u + 1 : ℕ) : ZMod M) by
                push_cast; ring] at h1
              exact (h1.reachable.trans (hq0 (u + 1) (by omega) (by omega)).reachable).trans
                (ih (u + 1) (by omega) (by omega))
    refine (connected_iff_exists_forall_reachable _).mpr ⟨none, fun v ↦ ?_⟩
    symm; cases v with
    | none => exact Reachable.refl _
    | some u =>
      let x : ℕ := (u - b).val; have hx_lt : x < M := (u - b).val_lt
      rw [show u = b + (x : ZMod M) by simp [x]]
      rcases le_or_gt x (k - 1) with hx_le | hx_gt
      · exact hreach_none x x hx_le le_rfl
      · let d : ℕ := M - x; have h0 := hq0 d (by omega) (by omega)
        have heq1 : b - (d : ZMod M) = b + (x : ZMod M) := by
          simpa using zmod_add_sub_of_add_eq b (show d + x = M + 0 by omega)
        rw [heq1] at h0; exact h0.reachable.trans (hreach_none d d (by omega) le_rfl)
  · have hapex1 : (finProgressionGraph eEquiv i.1).Adj (some (b + 1)) none := by
      simpa using hadj_apex 1 (by omega) (by omega)
    have hq0 : ∀ d : ℕ, r₀ ≤ d → d ≤ k - 1 →
        (finProgressionGraph eEquiv i.1).Adj (some (b - (d : ZMod M))) (some (b + (d : ZMod M))) :=
      fun d hdr hdk ↦ by simpa using hadj_chord 0 d (by omega) hdk (by omega) (by omega)
    have hq1 : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
        (finProgressionGraph eEquiv i.1).Adj
          (some (b + 1 - (d : ZMod M))) (some (b + 1 + (d : ZMod M))) :=
      fun d hd1 hdk ↦ by simpa using hadj_chord 1 d hd1 hdk (by omega) (by omega)
    have hreach_high : ∀ s z : ℕ, r₀ ≤ z → z ≤ k → k - z ≤ s →
        (finProgressionGraph eEquiv i.1).Reachable
          (some (b + (z : ZMod M))) (some (b + (k : ZMod M))) := by
      intro s; induction s with
      | zero => intro z _ hzk hzs; have hzeq : z = k := (by omega); rw [hzeq]
      | succ s ih =>
        intro z hrz hzk hzs; rcases eq_or_lt_of_le hzk with hzk_eq | hz_lt_k
        · rw [hzk_eq]
        · rcases eq_or_lt_of_le (show z ≤ k - 1 by omega) with hzk1 | hz_lt_k1
          · rw [hzk1]
            have heq : b - ((k - 1 : ℕ) : ZMod M) = b + (k : ZMod M) := by
              simpa using zmod_add_sub_of_add_eq b (show (k - 1) + k = M + 0 by omega)
            exact heq ▸ (hq0 (k - 1) (hzk1 ▸ hrz) le_rfl).symm.reachable
          · have h2 := hq1 (z + 1) (by omega) (by omega)
            rw [show b + 1 - ((z + 1 : ℕ) : ZMod M) = b - (z : ZMod M) by push_cast; ring,
                show b + 1 + ((z + 1 : ℕ) : ZMod M) = b + ((z + 2 : ℕ) : ZMod M) by
                  push_cast; ring] at h2
            exact ((hq0 z hrz (by omega)).symm.reachable.trans h2.reachable).trans
              (ih (z + 2) (by omega) (by omega) (by omega))
    have hreach_low : ∀ z : ℕ, 1 ≤ z → z ≤ r₀ →
        (finProgressionGraph eEquiv i.1).Reachable
          (some (b + (z : ZMod M))) (some (b + (r₀ : ZMod M))) := by
      rcases eq_or_lt_of_le (show 1 ≤ r₀ from hr₀_pos) with hr1 | hr_ge2
      · intro z hz1 hzr; have hzeq : z = r₀ := (by omega); rw [hzeq]
      · have hapex2 : (finProgressionGraph eEquiv i.1).Adj (some (b + 2)) none := by
          simpa [show ((2 : ℕ) : ZMod M) = 2 from rfl] using hadj_apex 2 (by omega) (by omega)
        have h12 : (finProgressionGraph eEquiv i.1).Reachable
            (some (b + ((2 : ℕ) : ZMod M))) (some (b + ((1 : ℕ) : ZMod M))) := by
          simpa using hapex2.reachable.trans hapex1.symm.reachable
        have hq2 : ∀ d : ℕ, 1 ≤ d → d ≤ r₀ - 2 →
            (finProgressionGraph eEquiv i.1).Adj
              (some (b + 2 - (d : ZMod M))) (some (b + 2 + (d : ZMod M))) :=
          fun d hd1 hdr ↦ by
            simpa [show ((2 : ℕ) : ZMod M) = 2 from rfl] using
              hadj_chord 2 d hd1 (by omega) (by omega) (by omega)
        have hto1 : ∀ s z : ℕ, 1 ≤ z → z ≤ r₀ → z ≤ s →
            (finProgressionGraph eEquiv i.1).Reachable
              (some (b + (z : ZMod M))) (some (b + ((1 : ℕ) : ZMod M))) := by
          intro s; induction s with
          | zero => intro z hz1 _ hzs; omega
          | succ s ih =>
            intro z hz1 hzr hzs; rcases le_or_gt z s with hle_s | hgt_s
            · exact ih z hz1 hzr hle_s
            · rcases eq_or_lt_of_le hz1 with rfl | hz_gt1
              · exact Reachable.refl _
              · rcases eq_or_lt_of_le (show 2 ≤ z by omega) with rfl | hz_ge3
                · exact h12
                · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hz_ge3
                  let w := u + 1; have hstep2 := (hq2 w (by omega) (by omega)).symm
                  rw [show b + 2 + (w : ZMod M) = b + ((u + 3 : ℕ) : ZMod M) by
                    dsimp [w]; push_cast; ring] at hstep2
                  rcases Nat.eq_zero_or_pos u with rfl | hu_pos
                  · rw [show b + 2 - (w : ZMod M) = b + ((1 : ℕ) : ZMod M) by
                      dsimp [w]; push_cast; ring] at hstep2
                    exact hstep2.reachable
                  · have hstep1 := hq1 (w - 1) (by omega) (by omega)
                    obtain ⟨he1, he2⟩ := zmod_pred_identities b (show 1 ≤ w by omega)
                    rw [he1, he2] at hstep1
                    exact (hstep2.reachable.trans hstep1.reachable).trans
                      (ih w (by omega) (by omega) (by omega))
        intro z hz1 hzr
        exact (hto1 z z hz1 hzr le_rfl).trans (hto1 r₀ r₀ hr₀_pos le_rfl le_rfl).symm
    have hreach_all_z : ∀ z : ℕ, 1 ≤ z → z ≤ k →
        (finProgressionGraph eEquiv i.1).Reachable
          (some (b + (z : ZMod M))) (some (b + (k : ZMod M))) := fun z hz1 hzk ↦
      if hrz : r₀ ≤ z then hreach_high k z hrz hzk (by omega)
      else (hreach_low z hz1 (by omega)).trans (hreach_high k r₀ le_rfl (by omega) (by omega))
    refine (connected_iff_exists_forall_reachable _).mpr ⟨some (b + (k : ZMod M)), fun v ↦ ?_⟩
    symm; cases v with
    | none =>
      have h1 : some (b + 1) = some (b + ((1 : ℕ) : ZMod M)) := by simp
      exact hapex1.symm.reachable.trans (h1 ▸ hreach_all_z 1 le_rfl (by omega))
    | some u =>
      let x : ℕ := (u - b).val; have hx_lt : x < M := (u - b).val_lt
      rw [show u = b + (x : ZMod M) by simp [x]]
      rcases Nat.eq_zero_or_pos x with hx0 | hx_pos
      · rw [hx0]; have h0 := hq1 1 le_rfl (by omega)
        rw [show b + 1 - ((1 : ℕ) : ZMod M) = b + ((0 : ℕ) : ZMod M) by push_cast; ring,
            show b + 1 + ((1 : ℕ) : ZMod M) = b + ((2 : ℕ) : ZMod M) by push_cast; ring] at h0
        exact h0.reachable.trans (hreach_all_z 2 (by omega) (by omega))
      · rcases le_or_gt x k with hx_le | hx_gt
        · exact hreach_all_z x hx_pos hx_le
        · let d : ℕ := 2 * k - x; have hstep := hq1 d (by omega) (by omega)
          have heq1 : b + 1 - (d : ZMod M) = b + (x : ZMod M) := by
            simpa using zmod_add_sub_of_add_eq b (show d + x = M + 1 by omega)
          rw [heq1, show b + 1 + (d : ZMod M) = b + ((1 + d : ℕ) : ZMod M) by push_cast; ring]
            at hstep
          exact hstep.reachable.trans (hreach_all_z (1 + d) (by omega) (by omega))

/-- Every complete simple graph `(⊤ : SimpleGraph V)` on a nonempty finite vertex type `V` is
cyclically orderable. -/
theorem isCyclicallyOrderable_top [Finite V] [Nonempty V] :
    (⊤ : SimpleGraph V).IsCyclicallyOrderable := by
  have hn_pos : 1 ≤ Nat.card V := Nat.card_pos
  rcases eq_or_lt_of_le hn_pos with hn1 | hn_gt1
  · have _ : Subsingleton V := subsingleton_of_natCard_le_one hn1.symm.le
    exact isCyclicallyOrderable_of_subsingleton ⊤
  · rcases eq_or_lt_of_le (show 2 ≤ Nat.card V from hn_gt1) with hn2 | hn_gt2
    · have eV : V ≃ Fin 2 := Finite.equivFinOfCardEq hn2.symm
      have htop2 : (⊤ : SimpleGraph (Fin 2)) = pathGraph 2 := by
        ext a b; fin_cases a <;> fin_cases b <;> decide
      have φ : (⊤ : SimpleGraph V) ≃g pathGraph 2 := htop2 ▸ Iso.completeGraph eV
      exact (Iso.isCyclicallyOrderable_iff φ).mpr (isTree_pathGraph_add_one 1).isCyclicallyOrderable
    · rcases Nat.even_or_odd (Nat.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 2 := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
        have hcard_opt : Nat.card (Option (ZMod (2 * (k₀ + 1) + 1))) = Nat.card V := by
          rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]; omega
        let eV : V ≃ Option (ZMod (2 * (k₀ + 1) + 1)) :=
          (Finite.equivFin V).trans (Finite.equivFinOfCardEq hcard_opt).symm
        exact (Iso.isCyclicallyOrderable_iff (Iso.completeGraph eV)).mpr
          (isCyclicallyOrderable_top_even k₀)
      · have hk1 : 1 ≤ k := by omega
        have hcard_zmod : Nat.card (ZMod (2 * k + 1)) = Nat.card V := by
          rw [Nat.card_eq_fintype_card, ZMod.card]; omega
        let eV : V ≃ ZMod (2 * k + 1) :=
          (Finite.equivFin V).trans (Finite.equivFinOfCardEq hcard_zmod).symm
        exact (Iso.isCyclicallyOrderable_iff (Iso.completeGraph eV)).mpr
          (isCyclicallyOrderable_top_odd hk1)

/-- Every complete graph `completeGraph V` on a nonempty finite vertex type `V` is cyclically
orderable. -/
theorem isCyclicallyOrderable_completeGraph [Finite V] [Nonempty V] :
    (completeGraph V).IsCyclicallyOrderable :=
  isCyclicallyOrderable_top

end Families

/-! ### 5. Sharpness and Separation Witnesses -/

section Witnesses

/-- The disconnected edgeless graph `(⊥ : SimpleGraph (Fin 2))` is vacuously uniformly dense, since
it admits no connected subgraphs on at least two vertices. -/
theorem isUniformlyDense_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).IsUniformlyDense := by
  intro H hHconn ⟨u, hu, v, hv, huv⟩; obtain ⟨p⟩ := hHconn ⟨u, hu⟩ ⟨v, hv⟩
  exact False.elim (H.adj_sub (p.adj_snd (Walk.not_nil_of_ne fun h ↦ huv (congrArg Subtype.val h))))

/-- The disconnected edgeless graph `(⊥ : SimpleGraph (Fin 2))` is not cyclically orderable,
showing that connectedness in `SimpleGraph.KajitaniUenoMiyanoConjecture` cannot be omitted. -/
theorem not_isCyclicallyOrderable_bot_fin_two :
    ¬(⊥ : SimpleGraph (Fin 2)).IsCyclicallyOrderable := fun h ↦ by
  obtain ⟨p⟩ := h.connected (0 : Fin 2) 1; exact p.adj_snd (Walk.not_nil_of_ne (by decide))

/-- The `4`-vertex paw graph `SimpleGraph.pawGraph` is connected. -/
theorem connected_pawGraph : pawGraph.Connected := by
  refine connected_of_exists_adj_lt (0 : Fin 4) fun v hv ↦ ?_
  fin_cases v
  · exact absurd rfl hv
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩

/-- The spanning-tree density of `SimpleGraph.pawGraph` equals `4 / 3`. -/
theorem cboDensity_pawGraph : pawGraph.cboDensity = 4 / 3 := by
  rw [cboDensity_fintype, show #pawGraph.edgeFinset = 4 by decide, Fintype.card_fin]; norm_num

/-- The minimum degree of `SimpleGraph.pawGraph` equals `1` (strictly below `4 / 3`). -/
theorem minDegree_pawGraph : pawGraph.minDegree = 1 := by decide

/-- The `4`-vertex paw graph is not uniformly dense: its induced triangle on `{0, 1, 2}` is
isomorphic to `⊤ : SimpleGraph (Fin 3)` and has density `3 / 2 > 4 / 3`. -/
theorem not_isUniformlyDense_pawGraph : ¬pawGraph.IsUniformlyDense := by
  rw [isUniformlyDense_iff_induce]; push Not
  let S : Set (Fin 4) := {v : Fin 4 | v.val < 3}
  let φ : (⊤ : SimpleGraph (Fin 3)) ≃g pawGraph.induce S :=
    { toFun := fun x ↦ ⟨⟨x.val, by omega⟩, x.isLt⟩
      invFun := fun y ↦ ⟨y.1.val, y.2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide }
  have htop_dens : (⊤ : SimpleGraph (Fin 3)).cboDensity = 3 / 2 := by
    rw [cboDensity_fintype, show #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 by decide,
      Fintype.card_fin]; norm_num
  refine ⟨S, ⟨0, by simp [S], 1, by simp [S], by decide⟩, φ.connected_iff.mp connected_top, ?_⟩
  rw [← Iso.cboDensity_eq φ, htop_dens, cboDensity_pawGraph]; norm_num

/-- The `4`-vertex paw graph is not cyclically orderable. -/
theorem not_isCyclicallyOrderable_pawGraph : ¬pawGraph.IsCyclicallyOrderable :=
  fun h ↦ not_isUniformlyDense_pawGraph h.isUniformlyDense

end Witnesses

end SimpleGraph
