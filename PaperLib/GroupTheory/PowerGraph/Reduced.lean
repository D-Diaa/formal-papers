module

public import PaperLib.Combinatorics.Digraph.Twin
public import PaperLib.GroupTheory.PowerGraph.Basic

/-!
# Reduced Power Digraphs, Reduced Power Graphs, and Twin Equivalence

This module develops the foundational theory of the **reduced power digraph**
`Group.reducedPowerDigraph G` and **reduced power graph** `Group.reducedPowerGraph G` of an
arbitrary group `G`, together with neighborhood-twin equivalence (`reducedPowerTwinClass`) and
functorial isomorphism transport:

1. **Definitions, orientations, and comparison with the power graph**: for any `[Group G]`, defines
   `Group.reducedPowerDigraph G` (arc `u → v` iff `Subgroup.zpowers v < Subgroup.zpowers u`,
   equivalently `v ∈ Subgroup.zpowers u` and `Subgroup.zpowers v ≠ Subgroup.zpowers u`) and its
   underlying undirected graph `Group.reducedPowerGraph G` (distinct cyclic generators with one
   strictly contained in the other). Establishes looplessness, asymmetry (`Digraph.IsOriented`),
   the orientation relation `Digraph.IsOrientationOf`, spanning-subgraph inclusion
   `reducedPowerGraph G ≤ powerGraph G`, the exact edge decomposition of `powerGraph G` into
   `reducedPowerGraph G` plus same-generator pairs, identity domination, connectedness, finite-group
   power/order characterizations, and degree/cardinality identities at `1`.
2. **Neighborhood equivalence (Anitha–Rajkumar Proposition 2.2)**: proves unconditionally for any
   group `G` that two elements share the same neighbor set in `Group.reducedPowerGraph G` if and
   only if they are twins in `Group.reducedPowerDigraph G`
   (`Group.neighborSet_reducedPowerGraph_eq_iff_sameNeighbor`), defines the equivalence classes
   `Group.reducedPowerTwinClass`, proves partition/disjointness and inclusion of cyclic generator
   classes `Subgroup.zpowers x`, and shows `reducedPowerTwinClass 1 = {1}`.
3. **Functoriality and automorphism embeddings**: constructs `MulEquiv.reducedPowerDigraphIso` and
   `MulEquiv.reducedPowerGraphIso` with full simp/functorial APIs, equips `SimpleGraph.Iso` with
   the faithful permutation embedding `SimpleGraph.Iso.toPermHom`, embeds `Aut (reducedPowerDigraph
   G)` into `Aut (reducedPowerGraph G)`, and proves automorphism-invariance of twin classes.
4. **Concrete examples**: exhibits strict inclusion `reducedPowerGraph < powerGraph` on
   `Multiplicative (ZMod 4)` and computes a composite twin class uniting distinct prime orders on
   `Multiplicative (ZMod 6)`.

## Main declarations

- `Group.reducedPowerDigraph`, `Group.reducedPowerGraph`,
  `Group.reducedPowerDigraph_adj_iff_mem_and_ne`, `Group.isLoopless_reducedPowerDigraph`,
  `Group.isOriented_reducedPowerDigraph`, `Group.reducedPowerGraph_eq_toSimpleGraphInclusive`,
  `Group.isOrientationOf_reducedPowerDigraph_reducedPowerGraph`,
  `Group.reducedPowerGraph_le_powerGraph`,
  `Group.powerGraph_adj_iff_reducedPowerGraph_or_zpowers_eq`,
  `Group.reducedPowerGraph_adj_one_left`, `Group.reducedPowerGraph_adj_one_right`,
  `Group.reducedPowerDigraph_adj_one_iff`, `Group.not_reducedPowerDigraph_adj_one_left`,
  `Group.connected_reducedPowerGraph`, `Group.outDegree_reducedPowerDigraph_eq_zero_iff`,
  `Group.inDegree_reducedPowerDigraph_one`, `Group.degree_reducedPowerGraph_one`,
  `Group.reducedPowerDigraph_adj_iff_exists_pow_and_ne`,
  `Group.orderOf_dvd_of_reducedPowerDigraph_adj`, `Group.orderOf_lt_of_reducedPowerDigraph_adj`.
- `Group.neighborSet_reducedPowerGraph_eq_iff_sameNeighbor`, `Group.reducedPowerTwinClass`,
  `Group.mem_reducedPowerTwinClass_iff_neighborSet_eq`, `Group.reducedPowerTwinClass_eq_inter`,
  `Group.disjoint_or_eq_reducedPowerTwinClass`, `Group.sameNeighbor_of_zpowers_eq`,
  `Group.reducedPowerTwinClass_one`.
- `MulEquiv.reducedPowerDigraphIso`, `MulEquiv.reducedPowerGraphIso`,
  `SimpleGraph.Iso.toPermHom`, `SimpleGraph.Iso.injective_toPermHom`,
  `Group.reducedPowerDigraphAutToGraphHom`, `Group.injective_reducedPowerDigraphAutToGraphHom`,
  `Group.image_reducedPowerTwinClass_of_graphIso`.
- `Group.reducedPowerGraph_lt_powerGraph_zmod_four`, `Group.reducedPowerTwinClass_two_zmod_six`.
-/

public section

namespace Group

/-! ### Reduced Power Digraph and Reduced Power Graph -/

section ReducedPowerGraphs

variable {G : Type*} [Group G]

variable (G) in
/-- The reduced power digraph of a group `G`: there is a directed arc from `u` to `v` if and only
if `Subgroup.zpowers v < Subgroup.zpowers u` (equivalently `v ∈ Subgroup.zpowers u` and
`Subgroup.zpowers v ≠ Subgroup.zpowers u`). -/
@[expose]
def reducedPowerDigraph : Digraph G where
  Adj u v := Subgroup.zpowers v < Subgroup.zpowers u

variable (G) in
/-- Definitional expansion of `Group.reducedPowerDigraph`. -/
lemma reducedPowerDigraph_def :
    reducedPowerDigraph G = ⟨fun u v ↦ Subgroup.zpowers v < Subgroup.zpowers u⟩ := rfl

@[simp, grind =]
theorem reducedPowerDigraph_adj {u v : G} :
    (reducedPowerDigraph G).Adj u v ↔ Subgroup.zpowers v < Subgroup.zpowers u := Iff.rfl

/-- Characterization of arcs in `Group.reducedPowerDigraph G` in terms of cyclic-subgroup
membership and distinct generated subgroups. -/
theorem reducedPowerDigraph_adj_iff_mem_and_ne {u v : G} :
    (reducedPowerDigraph G).Adj u v ↔
      v ∈ Subgroup.zpowers u ∧ Subgroup.zpowers v ≠ Subgroup.zpowers u := by
  rw [reducedPowerDigraph_adj, lt_iff_le_and_ne, Subgroup.zpowers_le]

/-- Every arc `u → v` in `Group.reducedPowerDigraph G` connects distinct elements. -/
theorem ne_of_reducedPowerDigraph_adj {u v : G} (h : (reducedPowerDigraph G).Adj u v) :
    u ≠ v := by
  rintro rfl
  exact lt_irrefl _ h

/-- The reduced power digraph of any group `G` is loopless. -/
theorem isLoopless_reducedPowerDigraph : (reducedPowerDigraph G).IsLoopless :=
  fun _ h ↦ lt_irrefl _ h

/-- The reduced power digraph of any group `G` is oriented (asymmetric). -/
theorem isOriented_reducedPowerDigraph : (reducedPowerDigraph G).IsOriented :=
  fun _ _ h₁ h₂ ↦ lt_asymm h₁ h₂

/-- In a finite group `G`, there is a directed arc from `u` to `v` in `Group.reducedPowerDigraph G`
if and only if `v` is a natural-number power of `u` and
`Subgroup.zpowers v ≠ Subgroup.zpowers u`. -/
theorem reducedPowerDigraph_adj_iff_exists_pow_and_ne [Finite G] {u v : G} :
    (reducedPowerDigraph G).Adj u v ↔
      (∃ n : ℕ, u ^ n = v) ∧ Subgroup.zpowers v ≠ Subgroup.zpowers u := by
  rw [reducedPowerDigraph_adj_iff_mem_and_ne, ← mem_powers_iff_mem_zpowers,
    Submonoid.mem_powers_iff]

/-- If there is an arc from `u` to `v` in `Group.reducedPowerDigraph G`, then
`orderOf v ∣ orderOf u`. -/
theorem orderOf_dvd_of_reducedPowerDigraph_adj {u v : G} (h : (reducedPowerDigraph G).Adj u v) :
    orderOf v ∣ orderOf u :=
  orderOf_dvd_of_mem_zpowers (Subgroup.zpowers_le.mp h.le)

/-- In a finite group `G`, every arc `u → v` in `Group.reducedPowerDigraph G` satisfies
`orderOf v < orderOf u`. -/
theorem orderOf_lt_of_reducedPowerDigraph_adj [Finite G] {u v : G}
    (h : (reducedPowerDigraph G).Adj u v) :
    orderOf v < orderOf u := by
  refine lt_of_le_of_ne
    (Nat.le_of_dvd (orderOf_pos u) (orderOf_dvd_of_reducedPowerDigraph_adj h)) ?_
  intro heq
  apply h.ne
  apply SetLike.coe_injective
  have hle : (Subgroup.zpowers v : Set G) ⊆ Subgroup.zpowers u := Subgroup.zpowers_le.mpr
    (Subgroup.zpowers_le.mp h.le)
  have hcard : Nat.card (Subgroup.zpowers u) ≤ Nat.card (Subgroup.zpowers v) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, heq]
  exact (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle
    (by simpa [Nat.card_eq_fintype_card] using hcard))

variable (G) in
/-- The (undirected) reduced power graph of a group `G`: distinct cyclic generators `u` and `v`
are adjacent if and only if one strictly contains the other (`Subgroup.zpowers u < Subgroup.zpowers
v` or `Subgroup.zpowers v < Subgroup.zpowers u`). -/
@[expose]
def reducedPowerGraph : SimpleGraph G where
  Adj u v := Subgroup.zpowers u < Subgroup.zpowers v ∨ Subgroup.zpowers v < Subgroup.zpowers u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (lt_irrefl _) (lt_irrefl _)⟩

variable (G) in
/-- Definitional expansion of `Group.reducedPowerGraph`. -/
lemma reducedPowerGraph_def :
    reducedPowerGraph G =
      { Adj := fun u v ↦
          Subgroup.zpowers u < Subgroup.zpowers v ∨ Subgroup.zpowers v < Subgroup.zpowers u
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.elim (lt_irrefl _) (lt_irrefl _)⟩ } := rfl

@[simp, grind =]
theorem reducedPowerGraph_adj {u v : G} :
    (reducedPowerGraph G).Adj u v ↔
      Subgroup.zpowers u < Subgroup.zpowers v ∨ Subgroup.zpowers v < Subgroup.zpowers u := Iff.rfl

/-- `Group.reducedPowerGraph G` equals `(Group.reducedPowerDigraph G).toSimpleGraphInclusive`. -/
theorem reducedPowerGraph_eq_toSimpleGraphInclusive :
    reducedPowerGraph G = (reducedPowerDigraph G).toSimpleGraphInclusive := by
  ext u v
  simp only [reducedPowerGraph_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    reducedPowerDigraph_adj]
  refine ⟨fun h ↦ ⟨?_, h.symm⟩, fun h ↦ h.2.symm⟩
  rintro rfl
  exact h.elim (lt_irrefl _) (lt_irrefl _)

/-- `Group.reducedPowerDigraph G` is an orientation of `Group.reducedPowerGraph G`. -/
theorem isOrientationOf_reducedPowerDigraph_reducedPowerGraph :
    (reducedPowerDigraph G).IsOrientationOf (reducedPowerGraph G) :=
  ⟨isOriented_reducedPowerDigraph, reducedPowerGraph_eq_toSimpleGraphInclusive.symm⟩

variable (G) in
/-- The reduced power graph of any group `G` is a spanning subgraph of its power graph. -/
theorem reducedPowerGraph_le_powerGraph : reducedPowerGraph G ≤ powerGraph G := by
  intro u v huv
  rw [reducedPowerGraph_adj] at huv
  refine ⟨(reducedPowerGraph G).ne_of_adj huv, ?_⟩
  rcases huv with hlt | hlt
  · exact .inl (Subgroup.zpowers_le.mp hlt.le)
  · exact .inr (Subgroup.zpowers_le.mp hlt.le)

/-- Adjacency in `Group.reducedPowerGraph G` holds if and only if adjacency holds in
`Group.powerGraph G` and the generated cyclic subgroups are distinct. -/
theorem reducedPowerGraph_adj_iff_powerGraph_and_ne {u v : G} :
    (reducedPowerGraph G).Adj u v ↔
      (powerGraph G).Adj u v ∧ Subgroup.zpowers u ≠ Subgroup.zpowers v := by
  refine ⟨fun huv ↦ ⟨reducedPowerGraph_le_powerGraph G huv, ?_⟩, fun ⟨hp, hne⟩ ↦ ?_⟩
  · rw [reducedPowerGraph_adj] at huv
    rcases huv with h | h
    exacts [h.ne, h.ne.symm]
  · rw [reducedPowerGraph_adj]
    rcases hp.2 with hmem | hmem
    · exact .inl (lt_of_le_of_ne (Subgroup.zpowers_le.mpr hmem) hne)
    · exact .inr (lt_of_le_of_ne (Subgroup.zpowers_le.mpr hmem) hne.symm)

/-- Two vertices are adjacent in `Group.powerGraph G` if and only if they are adjacent in
`Group.reducedPowerGraph G` or are distinct generators of the same cyclic subgroup. -/
theorem powerGraph_adj_iff_reducedPowerGraph_or_zpowers_eq {u v : G} :
    (powerGraph G).Adj u v ↔
      (reducedPowerGraph G).Adj u v ∨ (u ≠ v ∧ Subgroup.zpowers u = Subgroup.zpowers v) := by
  by_cases h : Subgroup.zpowers u = Subgroup.zpowers v
  · rw [reducedPowerGraph_adj_iff_powerGraph_and_ne]
    simp [h]
  · rw [reducedPowerGraph_adj_iff_powerGraph_and_ne]
    simp [h]

/-- In `Group.reducedPowerDigraph G`, there is an arc from `u` to `1` if and only if `u ≠ 1`. -/
theorem reducedPowerDigraph_adj_one_iff {u : G} :
    (reducedPowerDigraph G).Adj u 1 ↔ u ≠ 1 := by
  rw [reducedPowerDigraph_adj, Subgroup.zpowers_one_eq_bot, bot_lt_iff_ne_bot, ne_eq,
    Subgroup.zpowers_eq_bot]

/-- No arc leaves the identity `1` in `Group.reducedPowerDigraph G`. -/
theorem not_reducedPowerDigraph_adj_one_left {u : G} :
    ¬ (reducedPowerDigraph G).Adj 1 u := by
  rw [reducedPowerDigraph_adj, Subgroup.zpowers_one_eq_bot]
  exact not_lt_bot

/-- In `Group.reducedPowerGraph G`, `1` is adjacent to `u` if and only if `u ≠ 1`. -/
theorem reducedPowerGraph_adj_one_left {u : G} :
    (reducedPowerGraph G).Adj 1 u ↔ u ≠ 1 := by
  rw [reducedPowerGraph_adj, Subgroup.zpowers_one_eq_bot]
  simp only [bot_lt_iff_ne_bot, ne_eq, Subgroup.zpowers_eq_bot, not_lt_bot, or_false]

/-- In `Group.reducedPowerGraph G`, `u` is adjacent to `1` if and only if `u ≠ 1`. -/
theorem reducedPowerGraph_adj_one_right {u : G} :
    (reducedPowerGraph G).Adj u 1 ↔ u ≠ 1 := by
  rw [SimpleGraph.adj_comm, reducedPowerGraph_adj_one_left]

/-- The reduced power graph of any group `G` is connected (every element is reachable from `1` in
at most one step). -/
theorem connected_reducedPowerGraph : (reducedPowerGraph G).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hu : (reducedPowerGraph G).Reachable u 1 := by
    by_cases h : u = 1
    · subst h; exact SimpleGraph.Reachable.refl 1
    · exact (reducedPowerGraph_adj_one_right.mpr h).reachable
  have hv : (reducedPowerGraph G).Reachable 1 v := by
    by_cases h : v = 1
    · subst h; exact SimpleGraph.Reachable.refl 1
    · exact (reducedPowerGraph_adj_one_left.mpr h).reachable
  exact hu.trans hv

/-- The out-neighborhood of the identity `1` in `Group.reducedPowerDigraph G` is empty. -/
@[simp]
theorem outNeighborSet_reducedPowerDigraph_one :
    (reducedPowerDigraph G).outNeighborSet 1 = ∅ := by
  ext u
  simp

/-- The in-neighborhood of the identity `1` in `Group.reducedPowerDigraph G` is `{u | u ≠ 1}`. -/
@[simp]
theorem inNeighborSet_reducedPowerDigraph_one :
    (reducedPowerDigraph G).inNeighborSet 1 = {u : G | u ≠ 1} := by
  ext u
  rw [Digraph.mem_inNeighborSet_iff, reducedPowerDigraph_adj_one_iff, Set.mem_ofPred_eq]

/-- The neighbor set of the identity `1` in `Group.reducedPowerGraph G` is `{u | u ≠ 1}`. -/
@[simp]
theorem neighborSet_reducedPowerGraph_one :
    (reducedPowerGraph G).neighborSet 1 = {u : G | u ≠ 1} := by
  ext u
  rw [SimpleGraph.mem_neighborSet, reducedPowerGraph_adj_one_left, Set.mem_ofPred_eq]

/-- In a finite group `G`, a vertex `u` has outdegree `0` in `Group.reducedPowerDigraph G` if and
only if `u = 1`. -/
theorem outDegree_reducedPowerDigraph_eq_zero_iff [Fintype G] {u : G} :
    (reducedPowerDigraph G).outDegree u = 0 ↔ u = 1 := by
  rw [Digraph.outDegree_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h w ↦ h ▸ not_reducedPowerDigraph_adj_one_left⟩
  by_contra hu
  exact h 1 (reducedPowerDigraph_adj_one_iff.mpr hu)

/-- In a finite group `G`, the indegree of `1` in `Group.reducedPowerDigraph G` is
`Fintype.card G - 1`. -/
@[simp]
theorem inDegree_reducedPowerDigraph_one [Fintype G] :
    (reducedPowerDigraph G).inDegree 1 = Fintype.card G - 1 := by
  rw [Digraph.inDegree_eq_ncard, inNeighborSet_reducedPowerDigraph_one]
  have hset : {u : G | u ≠ 1} = (Set.univ : Set G) \ {1} := by ext u; simp
  rw [hset, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ (1 : G)), Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- In a finite group `G`, the degree of `1` in `Group.reducedPowerGraph G` is
`Fintype.card G - 1`. -/
@[simp]
theorem degree_reducedPowerGraph_one [Fintype G] [DecidableRel (reducedPowerGraph G).Adj] :
    (reducedPowerGraph G).degree 1 = Fintype.card G - 1 := by
  have hcard : ((reducedPowerGraph G).neighborFinset 1).card =
      ((Set.univ : Set G) \ {1}).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, reducedPowerGraph_adj_one_left,
      Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard,
    Set.ncard_sdiff_singleton_of_mem (Set.mem_univ (1 : G)), Set.ncard_univ,
    Nat.card_eq_fintype_card]

end ReducedPowerGraphs

/-! ### Neighborhood Equivalence -/

section TwinEquivalence

variable {G : Type*} [Group G]

/-- Two elements `u` and `v` of an arbitrary group `G` share the same neighbor set in
`Group.reducedPowerGraph G` if and only if they share both the same out-neighborhood and the same
in-neighborhood in `Group.reducedPowerDigraph G`. -/
theorem neighborSet_reducedPowerGraph_eq_iff_sameNeighbor {u v : G} :
    (reducedPowerGraph G).neighborSet u = (reducedPowerGraph G).neighborSet v ↔
      (reducedPowerDigraph G).SameNeighbor u v := by
  constructor
  · intro h
    have hout : (reducedPowerDigraph G).SameOutNeighbor u v := by
      rw [Digraph.sameOutNeighbor_iff]
      have hsub : ∀ x y : G,
          (reducedPowerGraph G).neighborSet x = (reducedPowerGraph G).neighborSet y →
            ∀ w, (reducedPowerDigraph G).Adj x w → (reducedPowerDigraph G).Adj y w := by
        intro x y hxy w hxw
        have hyw : (reducedPowerGraph G).Adj y w := by
          rw [← SimpleGraph.mem_neighborSet, ← hxy, SimpleGraph.mem_neighborSet,
            reducedPowerGraph_adj]
          exact .inr hxw
        rw [reducedPowerGraph_adj] at hyw
        rcases hyw with hwy | hyw
        · exfalso
          have hyx : y ∈ (reducedPowerGraph G).neighborSet x := by
            rw [SimpleGraph.mem_neighborSet, reducedPowerGraph_adj]
            exact .inr (lt_trans hwy hxw)
          rw [hxy, SimpleGraph.mem_neighborSet] at hyx
          exact (reducedPowerGraph G).loopless.irrefl y hyx
        · exact hyw
      exact fun w ↦ ⟨hsub u v h w, hsub v u h.symm w⟩
    have hin : (reducedPowerDigraph G).SameInNeighbor u v := by
      rw [Digraph.sameInNeighbor_iff]
      have hsub : ∀ x y : G,
          (reducedPowerGraph G).neighborSet x = (reducedPowerGraph G).neighborSet y →
            ∀ w, (reducedPowerDigraph G).Adj w x → (reducedPowerDigraph G).Adj w y := by
        intro x y hxy w hwx
        have hwy : (reducedPowerGraph G).Adj y w := by
          rw [← SimpleGraph.mem_neighborSet, ← hxy, SimpleGraph.mem_neighborSet,
            reducedPowerGraph_adj]
          exact .inl hwx
        rw [reducedPowerGraph_adj] at hwy
        rcases hwy with hwy | hyw
        · exact hwy
        · exfalso
          have hyx : y ∈ (reducedPowerGraph G).neighborSet x := by
            rw [SimpleGraph.mem_neighborSet, reducedPowerGraph_adj]
            exact .inl (lt_trans hwx hyw)
          rw [hxy, SimpleGraph.mem_neighborSet] at hyx
          exact (reducedPowerGraph G).loopless.irrefl y hyx
      exact fun w ↦ ⟨hsub u v h w, hsub v u h.symm w⟩
    exact ⟨hout, hin⟩
  · rintro ⟨hout, hin⟩
    rw [Digraph.sameOutNeighbor_iff] at hout
    rw [Digraph.sameInNeighbor_iff] at hin
    ext w
    simp only [SimpleGraph.mem_neighborSet, reducedPowerGraph_adj]
    rw [← reducedPowerDigraph_adj (G := G), ← reducedPowerDigraph_adj (G := G),
      ← reducedPowerDigraph_adj (G := G), ← reducedPowerDigraph_adj (G := G)]
    exact or_congr (hin w) (hout w)

/-- The twin equivalence class `{y : G | (reducedPowerDigraph G).SameNeighbor y x}` of `x : G`,
denoted `\widehat{x}` in the reduced-power-graph literature. -/
@[expose]
def reducedPowerTwinClass (x : G) : Set G :=
  {y : G | (reducedPowerDigraph G).SameNeighbor y x}

/-- Definitional expansion of `Group.reducedPowerTwinClass`. -/
lemma reducedPowerTwinClass_def (x : G) :
    reducedPowerTwinClass x = {y : G | (reducedPowerDigraph G).SameNeighbor y x} := rfl

@[simp, grind =]
theorem mem_reducedPowerTwinClass_iff {x y : G} :
    y ∈ reducedPowerTwinClass x ↔ (reducedPowerDigraph G).SameNeighbor y x := .rfl

/-- Characterization of `Group.reducedPowerTwinClass` via equal neighbor sets in
`Group.reducedPowerGraph G`. -/
theorem mem_reducedPowerTwinClass_iff_neighborSet_eq {x y : G} :
    y ∈ reducedPowerTwinClass x ↔
      (reducedPowerGraph G).neighborSet y = (reducedPowerGraph G).neighborSet x :=
  neighborSet_reducedPowerGraph_eq_iff_sameNeighbor.symm

/-- `Group.reducedPowerTwinClass x` is the intersection of the out- and in-neighborhood equivalence
classes of `x` in `Group.reducedPowerDigraph G`. -/
theorem reducedPowerTwinClass_eq_inter (x : G) :
    reducedPowerTwinClass x =
      (reducedPowerDigraph G).outEquivClass x ∩ (reducedPowerDigraph G).inEquivClass x := rfl

/-- Every element `x : G` belongs to its own twin class `Group.reducedPowerTwinClass x`. -/
theorem self_mem_reducedPowerTwinClass (x : G) : x ∈ reducedPowerTwinClass x :=
  Digraph.SameNeighbor.refl _ x

/-- Every twin class `Group.reducedPowerTwinClass x` is nonempty. -/
theorem reducedPowerTwinClass_nonempty (x : G) : (reducedPowerTwinClass x).Nonempty :=
  ⟨x, self_mem_reducedPowerTwinClass x⟩

/-- Elements lying in the same twin class determine the same twin class. -/
theorem reducedPowerTwinClass_eq_of_mem {x y : G} (h : y ∈ reducedPowerTwinClass x) :
    reducedPowerTwinClass y = reducedPowerTwinClass x := by
  ext z
  exact ⟨fun hzy ↦ hzy.trans h, fun hzx ↦ hzx.trans h.symm⟩

/-- Two elements determine the same twin class if and only if they are twins. -/
theorem reducedPowerTwinClass_eq_iff {x y : G} :
    reducedPowerTwinClass x = reducedPowerTwinClass y ↔ (reducedPowerDigraph G).SameNeighbor x y :=
  ⟨fun h ↦ mem_reducedPowerTwinClass_iff.mp (h ▸ self_mem_reducedPowerTwinClass x),
    reducedPowerTwinClass_eq_of_mem⟩

/-- Any two twin classes are either disjoint or equal. -/
theorem disjoint_or_eq_reducedPowerTwinClass (x y : G) :
    Disjoint (reducedPowerTwinClass x) (reducedPowerTwinClass y) ∨
      reducedPowerTwinClass x = reducedPowerTwinClass y := by
  by_cases h : ∃ z, z ∈ reducedPowerTwinClass x ∧ z ∈ reducedPowerTwinClass y
  · rcases h with ⟨z, hzx, hzy⟩
    exact .inr ((reducedPowerTwinClass_eq_of_mem hzx).symm.trans
      (reducedPowerTwinClass_eq_of_mem hzy))
  · exact .inl (Set.disjoint_left.mpr fun z hzx hzy ↦ h ⟨z, hzx, hzy⟩)

/-- Elements generating the same cyclic subgroup are twins in `Group.reducedPowerDigraph G`. -/
theorem sameNeighbor_of_zpowers_eq {x y : G} (h : Subgroup.zpowers x = Subgroup.zpowers y) :
    (reducedPowerDigraph G).SameNeighbor x y := by
  rw [← neighborSet_reducedPowerGraph_eq_iff_sameNeighbor]
  ext w
  simp only [SimpleGraph.mem_neighborSet, reducedPowerGraph_adj, h]

/-- If `Subgroup.zpowers y = Subgroup.zpowers x`, then `y ∈ Group.reducedPowerTwinClass x`. -/
theorem mem_reducedPowerTwinClass_of_zpowers_eq {x y : G}
    (h : Subgroup.zpowers y = Subgroup.zpowers x) :
    y ∈ reducedPowerTwinClass x :=
  sameNeighbor_of_zpowers_eq h

/-- The twin class of the identity `1 : G` is always the singleton `{1}`. -/
@[simp]
theorem reducedPowerTwinClass_one : reducedPowerTwinClass (1 : G) = {1} := by
  ext y
  rw [mem_reducedPowerTwinClass_iff_neighborSet_eq, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  by_contra hy
  have hy1 : y ∈ (reducedPowerGraph G).neighborSet 1 := by
    rw [SimpleGraph.mem_neighborSet, reducedPowerGraph_adj_one_left]
    exact hy
  rw [← h, SimpleGraph.mem_neighborSet] at hy1
  exact (reducedPowerGraph G).loopless.irrefl y hy1

end TwinEquivalence

end Group

/-! ### Functoriality and Automorphism Embeddings -/

namespace MulEquiv

section ReducedPowerIso

variable {G H K : Type*} [Group G] [Group H] [Group K]

private lemma zpowers_lt_map_iff (e : G ≃* H) {x y : G} :
    Subgroup.zpowers (e x) < Subgroup.zpowers (e y) ↔
      Subgroup.zpowers x < Subgroup.zpowers y := by
  have hle : ∀ a b : G,
      Subgroup.zpowers (e a) ≤ Subgroup.zpowers (e b) ↔
        Subgroup.zpowers a ≤ Subgroup.zpowers b := by
    intro a b
    rw [Subgroup.zpowers_le, Subgroup.zpowers_le, Subgroup.mem_zpowers_iff,
      Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, e.injective (by rw [map_zpow]; exact hk)⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, map_zpow]⟩⟩
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle x y, hle y x]

/-- A group isomorphism `e : G ≃* H` induces a digraph isomorphism between
`Group.reducedPowerDigraph G` and `Group.reducedPowerDigraph H`. -/
@[expose]
def reducedPowerDigraphIso (e : G ≃* H) :
    (Group.reducedPowerDigraph G).Iso (Group.reducedPowerDigraph H) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    exact zpowers_lt_map_iff e

/-- Definitional expansion of `MulEquiv.reducedPowerDigraphIso`. -/
lemma reducedPowerDigraphIso_def (e : G ≃* H) :
    (e.reducedPowerDigraphIso : G → H) = e := rfl

@[simp, grind =]
theorem reducedPowerDigraphIso_apply (e : G ≃* H) (x : G) :
    e.reducedPowerDigraphIso x = e x := rfl

@[simp, grind =]
theorem reducedPowerDigraphIso_symm_apply (e : G ≃* H) (y : H) :
    e.reducedPowerDigraphIso.symm y = e.symm y := rfl

@[simp]
theorem reducedPowerDigraphIso_refl :
    (MulEquiv.refl G).reducedPowerDigraphIso = RelIso.refl _ := rfl

@[simp]
theorem reducedPowerDigraphIso_symm (e : G ≃* H) :
    e.symm.reducedPowerDigraphIso = e.reducedPowerDigraphIso.symm := rfl

@[simp]
theorem reducedPowerDigraphIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    (e₁.trans e₂).reducedPowerDigraphIso =
      e₁.reducedPowerDigraphIso.trans e₂.reducedPowerDigraphIso := rfl

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between
`Group.reducedPowerGraph G` and `Group.reducedPowerGraph H`. -/
@[expose]
def reducedPowerGraphIso (e : G ≃* H) :
    Group.reducedPowerGraph G ≃g Group.reducedPowerGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp [Group.reducedPowerGraph_adj, zpowers_lt_map_iff e]

/-- Definitional expansion of `MulEquiv.reducedPowerGraphIso`. -/
lemma reducedPowerGraphIso_def (e : G ≃* H) :
    (e.reducedPowerGraphIso : G → H) = e := rfl

@[simp, grind =]
theorem reducedPowerGraphIso_apply (e : G ≃* H) (x : G) :
    e.reducedPowerGraphIso x = e x := rfl

@[simp, grind =]
theorem reducedPowerGraphIso_symm_apply (e : G ≃* H) (y : H) :
    e.reducedPowerGraphIso.symm y = e.symm y := rfl

@[simp]
theorem reducedPowerGraphIso_refl :
    (MulEquiv.refl G).reducedPowerGraphIso = SimpleGraph.Iso.refl := rfl

@[simp]
theorem reducedPowerGraphIso_symm (e : G ≃* H) :
    e.symm.reducedPowerGraphIso = e.reducedPowerGraphIso.symm := rfl

@[simp]
theorem reducedPowerGraphIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    (e₁.trans e₂).reducedPowerGraphIso =
      e₁.reducedPowerGraphIso.trans e₂.reducedPowerGraphIso := rfl

end ReducedPowerIso

end MulEquiv

namespace SimpleGraph.Iso

section ToPermHom

variable {V : Type*}

/-- Faithful group homomorphism embedding the simple-graph automorphism group `Γ ≃g Γ` into
`Equiv.Perm V`. -/
@[expose]
def toPermHom (Γ : SimpleGraph V) : (Γ ≃g Γ) →* Equiv.Perm V where
  toFun φ := φ.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `SimpleGraph.Iso.toPermHom`. -/
lemma toPermHom_def (Γ : SimpleGraph V) (φ : Γ ≃g Γ) :
    toPermHom Γ φ = φ.toEquiv := rfl

/-- Evaluation of `SimpleGraph.Iso.toPermHom Γ φ` on a vertex `v : V`. -/
@[simp, grind =]
theorem toPermHom_apply {Γ : SimpleGraph V} (φ : Γ ≃g Γ) (v : V) :
    toPermHom Γ φ v = φ v := rfl

/-- The canonical homomorphism `SimpleGraph.Iso.toPermHom Γ` is injective. -/
theorem injective_toPermHom (Γ : SimpleGraph V) : Function.Injective (toPermHom Γ) :=
  fun _ _ h ↦ RelIso.ext fun v ↦ Equiv.congr_fun h v

end ToPermHom

end SimpleGraph.Iso

namespace Group

section AutomorphismBridge

variable {G : Type*} [Group G]

variable (G) in
/-- Every automorphism of `Group.reducedPowerDigraph G` induces an automorphism of its underlying
undirected graph `Group.reducedPowerGraph G`, yielding an injective group homomorphism. -/
@[expose]
def reducedPowerDigraphAutToGraphHom :
    ((reducedPowerDigraph G).Iso (reducedPowerDigraph G)) →*
      (reducedPowerGraph G ≃g reducedPowerGraph G) where
  toFun φ :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        simp only [RelIso.coe_fn_toEquiv, reducedPowerGraph_adj]
        rw [← reducedPowerDigraph_adj (G := G), ← reducedPowerDigraph_adj (G := G),
          ← reducedPowerDigraph_adj (G := G), ← reducedPowerDigraph_adj (G := G)]
        exact or_congr φ.map_rel_iff φ.map_rel_iff }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =]
theorem reducedPowerDigraphAutToGraphHom_apply
    (φ : (reducedPowerDigraph G).Iso (reducedPowerDigraph G)) (x : G) :
    reducedPowerDigraphAutToGraphHom G φ x = φ x := rfl

/-- `Group.reducedPowerDigraphAutToGraphHom G` is injective. -/
theorem injective_reducedPowerDigraphAutToGraphHom :
    Function.Injective (reducedPowerDigraphAutToGraphHom G) :=
  fun _ _ h ↦ RelIso.ext fun x ↦ DFunLike.congr_fun h x

/-- The permutation action of `Aut (reducedPowerDigraph G)` factors through
`Aut (reducedPowerGraph G)`. -/
theorem toPermHom_comp_reducedPowerDigraphAutToGraphHom :
    (SimpleGraph.Iso.toPermHom (reducedPowerGraph G)).comp (reducedPowerDigraphAutToGraphHom G) =
      Digraph.Iso.toPermHom (reducedPowerDigraph G) := rfl

/-- Every graph automorphism of `Group.reducedPowerGraph G` preserves and reflects
`SameNeighbor` on `Group.reducedPowerDigraph G`. -/
theorem sameNeighbor_apply_iff_of_graphIso
    (φ : reducedPowerGraph G ≃g reducedPowerGraph G) {x y : G} :
    (reducedPowerDigraph G).SameNeighbor (φ x) (φ y) ↔
      (reducedPowerDigraph G).SameNeighbor x y := by
  rw [← neighborSet_reducedPowerGraph_eq_iff_sameNeighbor,
    ← neighborSet_reducedPowerGraph_eq_iff_sameNeighbor]
  have himg : ∀ z : G,
      (reducedPowerGraph G).neighborSet (φ z) = φ '' (reducedPowerGraph G).neighborSet z :=
    fun z ↦ by
      ext w
      refine ⟨fun hw ↦ ?_, fun ⟨u, hu, huw⟩ ↦ huw ▸ φ.map_rel_iff.mpr hu⟩
      obtain ⟨u, rfl⟩ := φ.surjective w
      exact ⟨u, φ.map_rel_iff.mp hw, rfl⟩
  rw [himg x, himg y, Set.image_eq_image φ.injective]

/-- Every graph automorphism of `Group.reducedPowerGraph G` carries twin classes onto twin
classes. -/
theorem image_reducedPowerTwinClass_of_graphIso
    (φ : reducedPowerGraph G ≃g reducedPowerGraph G) (x : G) :
    φ '' reducedPowerTwinClass x = reducedPowerTwinClass (φ x) := by
  ext w
  refine ⟨fun ⟨u, hu, huw⟩ ↦ huw ▸ (sameNeighbor_apply_iff_of_graphIso φ).mpr hu, fun hw ↦ ?_⟩
  obtain ⟨u, rfl⟩ := φ.surjective w
  exact ⟨u, (sameNeighbor_apply_iff_of_graphIso φ).mp hw, rfl⟩

end AutomorphismBridge

/-! ### Concrete Examples -/

section Witnesses

/-- In `Multiplicative (ZMod 4)`, the reduced power graph is strictly contained in the power graph,
witnessed by the distinct generators `1` and `3` of order `4`. -/
theorem reducedPowerGraph_lt_powerGraph_zmod_four :
    reducedPowerGraph (Multiplicative (ZMod 4)) < powerGraph (Multiplicative (ZMod 4)) := by
  refine lt_of_le_of_ne (reducedPowerGraph_le_powerGraph _) fun heq ↦ ?_
  let u : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
  let v : Multiplicative (ZMod 4) := Multiplicative.ofAdd (3 : ZMod 4)
  have huv : u ≠ v := fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide)
  have hzp : Subgroup.zpowers u = Subgroup.zpowers v := by
    refine le_antisymm (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
    · rw [Subgroup.mem_zpowers_iff]
      refine ⟨3, ?_⟩
      change Multiplicative.ofAdd ((3 : ℤ) • (3 : ZMod 4)) = Multiplicative.ofAdd 1
      decide
    · rw [Subgroup.mem_zpowers_iff]
      refine ⟨3, ?_⟩
      change Multiplicative.ofAdd ((3 : ℤ) • (1 : ZMod 4)) = Multiplicative.ofAdd 3
      decide
  have hpow : (powerGraph (Multiplicative (ZMod 4))).Adj u v :=
    ⟨huv, .inl (Subgroup.zpowers_le.mp hzp.le)⟩
  have hred : (reducedPowerGraph (Multiplicative (ZMod 4))).Adj u v := heq.symm ▸ hpow
  exact (reducedPowerGraph_adj_iff_powerGraph_and_ne.mp hred).2 hzp

private lemma zmod6_cases (b : ZMod 6) : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by
  revert b
  decide

private lemma zmod6_zpowers_gen_top (g : ZMod 6) (hg : g = 1 ∨ g = 5) :
    Subgroup.zpowers (Multiplicative.ofAdd g) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_
  rw [Subgroup.mem_zpowers_iff]
  rcases hg with rfl | rfl
  · refine ⟨(Multiplicative.toAdd x).val, Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
  · refine ⟨-((Multiplicative.toAdd x).val : ℤ), Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_neg, Int.cast_natCast]
    have h5 : (5 : ZMod 6) = -1 := by decide
    rw [h5, mul_neg_one, neg_neg, ZMod.natCast_zmod_val]

private lemma zmod6_order_two :
    orderOf (Multiplicative.ofAdd (2 : ZMod 6)) = 3 := by
  refine orderOf_eq_prime (p := 3) (hp := ⟨Nat.prime_three⟩) ?_ ?_
  · exact Multiplicative.toAdd.injective (by
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_ofNat, toAdd_one]
      decide)
  · intro h; exact absurd (Multiplicative.ofAdd.injective h) (by decide)

private lemma zmod6_order_four :
    orderOf (Multiplicative.ofAdd (4 : ZMod 6)) = 3 := by
  refine orderOf_eq_prime (p := 3) (hp := ⟨Nat.prime_three⟩) ?_ ?_
  · exact Multiplicative.toAdd.injective (by
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_ofNat, toAdd_one]
      decide)
  · intro h; exact absurd (Multiplicative.ofAdd.injective h) (by decide)

private lemma zmod6_order_three :
    orderOf (Multiplicative.ofAdd (3 : ZMod 6)) = 2 := by
  refine orderOf_eq_prime (p := 2) (hp := ⟨Nat.prime_two⟩) ?_ ?_
  · exact Multiplicative.toAdd.injective (by
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_ofNat, toAdd_one]
      decide)
  · intro h; exact absurd (Multiplicative.ofAdd.injective h) (by decide)

private lemma zmod6_not_lt_mid {a b : ZMod 6}
    (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : b = 2 ∨ b = 3 ∨ b = 4) :
    ¬ Subgroup.zpowers (Multiplicative.ofAdd a) <
        Subgroup.zpowers (Multiplicative.ofAdd b) := by
  intro hlt
  have hdvd := orderOf_dvd_of_reducedPowerDigraph_adj (u := Multiplicative.ofAdd b)
    (v := Multiplicative.ofAdd a) hlt
  have hord := orderOf_lt_of_reducedPowerDigraph_adj (u := Multiplicative.ofAdd b)
    (v := Multiplicative.ofAdd a) hlt
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp only [zmod6_order_two, zmod6_order_three, zmod6_order_four] at hdvd hord <;>
    omega

/-- In `Multiplicative (ZMod 6)`, elements of orders `3` and `2` belong to the same non-trivial
twin class `{2, 3, 4}`, demonstrating that a single twin class can unite distinct cyclic subgroups
of different prime orders. -/
theorem reducedPowerTwinClass_two_zmod_six :
    reducedPowerTwinClass (Multiplicative.ofAdd (2 : ZMod 6)) =
      {Multiplicative.ofAdd (2 : ZMod 6), Multiplicative.ofAdd (3 : ZMod 6),
        Multiplicative.ofAdd (4 : ZMod 6)} := by
  have hnb : ∀ a : ZMod 6, (a = 2 ∨ a = 3 ∨ a = 4) →
      (reducedPowerGraph (Multiplicative (ZMod 6))).neighborSet (Multiplicative.ofAdd a) =
        {Multiplicative.ofAdd (0 : ZMod 6), Multiplicative.ofAdd (1 : ZMod 6),
          Multiplicative.ofAdd (5 : ZMod 6)} := by
    intro a ha
    have ha_ne0 : Multiplicative.ofAdd a ≠ (1 : Multiplicative (ZMod 6)) := by
      rcases ha with rfl | rfl | rfl <;> intro h <;>
        exact absurd (Multiplicative.ofAdd.injective h) (by decide)
    have ha_lt_top : Subgroup.zpowers (Multiplicative.ofAdd a) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      have hcard : Nat.card (Subgroup.zpowers (Multiplicative.ofAdd a)) = 6 := by
        rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
          ZMod.card]
      rw [Nat.card_zpowers] at hcard
      rcases ha with rfl | rfl | rfl <;>
        [have := zmod6_order_two; have := zmod6_order_three; have := zmod6_order_four] <;>
        omega
    ext y
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
    simp only [SimpleGraph.mem_neighborSet, reducedPowerGraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro hadj
      by_cases hb0 : b = 0
      · exact .inl (congrArg Multiplicative.ofAdd hb0)
      · by_cases hb1 : b = 1
        · exact .inr (.inl (congrArg Multiplicative.ofAdd hb1))
        · by_cases hb5 : b = 5
          · exact .inr (.inr (congrArg Multiplicative.ofAdd hb5))
          · have hb_all := zmod6_cases b
            have hb_mid : b = 2 ∨ b = 3 ∨ b = 4 := by tauto
            rcases hadj with h | h
            · exact (zmod6_not_lt_mid ha hb_mid h).elim
            · exact (zmod6_not_lt_mid hb_mid ha h).elim
    · rintro (h | h | h)
      · have : b = 0 := Multiplicative.ofAdd.injective h
        subst this
        exact (reducedPowerGraph_adj_one_right (G := Multiplicative (ZMod 6))).mpr ha_ne0
      · have : b = 1 := Multiplicative.ofAdd.injective h
        subst this
        exact .inl (zmod6_zpowers_gen_top 1 (.inl rfl) ▸ ha_lt_top)
      · have : b = 5 := Multiplicative.ofAdd.injective h
        subst this
        exact .inl (zmod6_zpowers_gen_top 5 (.inr rfl) ▸ ha_lt_top)
  ext y
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
  rw [mem_reducedPowerTwinClass_iff_neighborSet_eq, hnb 2 (.inl rfl)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro heq
    by_contra hnot
    have hb_all := zmod6_cases b
    have hb_other : b = 0 ∨ b = 1 ∨ b = 5 := by
      have : ¬ (b = 2 ∨ b = 3 ∨ b = 4) := fun h' ↦ hnot (by
        rcases h' with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl))
      tauto
    rcases hb_other with rfl | rfl | rfl
    · have h2 : Multiplicative.ofAdd (2 : ZMod 6) ∈
          (reducedPowerGraph (Multiplicative (ZMod 6))).neighborSet
            (Multiplicative.ofAdd (0 : ZMod 6)) := by
        rw [SimpleGraph.mem_neighborSet]
        exact (reducedPowerGraph_adj_one_left (G := Multiplicative (ZMod 6))).mpr
          (fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide))
      rw [heq] at h2
      rcases h2 with h | h | h <;> exact absurd (Multiplicative.ofAdd.injective h) (by decide)
    · have h1 : Multiplicative.ofAdd (1 : ZMod 6) ∈
          ({Multiplicative.ofAdd (0 : ZMod 6), Multiplicative.ofAdd (1 : ZMod 6),
            Multiplicative.ofAdd (5 : ZMod 6)} : Set (Multiplicative (ZMod 6))) := by simp
      rw [← heq, SimpleGraph.mem_neighborSet] at h1
      exact (reducedPowerGraph _).loopless.irrefl _ h1
    · have h5 : Multiplicative.ofAdd (5 : ZMod 6) ∈
          ({Multiplicative.ofAdd (0 : ZMod 6), Multiplicative.ofAdd (1 : ZMod 6),
            Multiplicative.ofAdd (5 : ZMod 6)} : Set (Multiplicative (ZMod 6))) := by simp
      rw [← heq, SimpleGraph.mem_neighborSet] at h5
      exact (reducedPowerGraph _).loopless.irrefl _ h5
  · rintro (h | h | h) <;>
      [have hb : b = 2 := Multiplicative.ofAdd.injective h;
       have hb : b = 3 := Multiplicative.ofAdd.injective h;
       have hb : b = 4 := Multiplicative.ofAdd.injective h] <;>
      subst hb
    · exact hnb 2 (.inl rfl)
    · exact hnb 3 (.inr (.inl rfl))
    · exact hnb 4 (.inr (.inr rfl))

end Witnesses

end Group
