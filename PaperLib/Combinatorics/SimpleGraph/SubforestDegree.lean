/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

/-!
# Spanning Subforests and Subgraph Degree Sequences of Simple Graphs

This module develops the enumerative and structural foundations comparing the spanning
subforests of a simple graph with the vertex-degree functions realized by its spanning
subgraphs, proved unconditionally under standard Lean axioms:

1. **Spanning subforests and subgraph degree-sequence sets**:
   - `SimpleGraph.subforestSet`, `SimpleGraph.subforestCount`: the set and cardinality of
     spanning acyclic subgraphs (`H ≤ G ∧ H.IsAcyclic`) of a simple graph `G`.
   - `SimpleGraph.subgraphDegreeSet`, `SimpleGraph.subgraphDegreeCount`: the set and
     cardinality of vertex-degree functions `v ↦ (H.neighborSet v).ncard` realized by
     spanning subgraphs `H ≤ G`.
   - `SimpleGraph.IsFED`, `SimpleGraph.IsFLD`: predicates asserting
     `G.subforestCount = G.subgraphDegreeCount` ($\mathsf{FED}$-graphs) and
     `G.subforestCount < G.subgraphDegreeCount` ($\mathsf{FLD}$-graphs), together with order
     consequences (`IsFED.le`, `IsFLD.le`, `IsFLD.not_isFED`, `IsFED.not_isFLD`).
2. **Powerset enumeration formulas and isomorphism invariance**:
   - `SimpleGraph.subforestCount_eq_ncard_powerset` and
     `SimpleGraph.subgraphDegreeCount_eq_card_image_powerset`: finite deleted-edge powerset
     formulas on finite vertex types.
   - `SimpleGraph.Iso.subforestCount_eq`, `SimpleGraph.Iso.subgraphDegreeCount_eq`,
     `SimpleGraph.Iso.isFED_iff`, `SimpleGraph.Iso.isFLD_iff`: invariance under graph
     isomorphisms across arbitrary universes.
3. **Base cases and concrete small-graph evaluations**:
   - Edgeless and subsingleton graphs (`SimpleGraph.subforestCount_bot`,
     `SimpleGraph.subgraphDegreeCount_bot`, `SimpleGraph.isFED_bot`,
     `SimpleGraph.isFED_of_subsingleton`).
   - Exact evaluations on $K_2$ (`SimpleGraph.subforestCount_top_fin_two`,
     `SimpleGraph.subgraphDegreeCount_top_fin_two`, `SimpleGraph.isFED_top_fin_two`) and on
     $K_3$ (`SimpleGraph.subforestCount_top_fin_three`,
     `SimpleGraph.subgraphDegreeCount_top_fin_three`, `SimpleGraph.isFLD_top_fin_three`).
4. **Canonical open conjecture predicate**:
   - `SimpleGraph.SubforestDegreeConjecture` (Shteiner and Shteyner, 2025): every finite
     simple graph satisfies `G.subforestCount ≤ G.subgraphDegreeCount`, with equality if and
     only if `G.IsBipartite`, together with `SimpleGraph.subforestDegreeConjecture_iff`
     and universe-polymorphic instantiation `SimpleGraph.SubforestDegreeConjecture.apply`.

## Main declarations

- `SimpleGraph.subforestSet`, `SimpleGraph.subforestCount`
- `SimpleGraph.subgraphDegreeSet`, `SimpleGraph.subgraphDegreeCount`
- `SimpleGraph.IsFED`, `SimpleGraph.IsFED.le`, `SimpleGraph.IsFLD`, `SimpleGraph.IsFLD.le`,
  `SimpleGraph.IsFLD.not_isFED`, `SimpleGraph.IsFED.not_isFLD`
- `SimpleGraph.subforestCount_eq_ncard_powerset`,
  `SimpleGraph.subgraphDegreeCount_eq_card_image_powerset`
- `SimpleGraph.Iso.subforestCount_eq`, `SimpleGraph.Iso.subgraphDegreeCount_eq`,
  `SimpleGraph.Iso.isFED_iff`, `SimpleGraph.Iso.isFLD_iff`
- `SimpleGraph.isFED_bot`, `SimpleGraph.isFED_of_subsingleton`,
  `SimpleGraph.isFED_top_fin_two`, `SimpleGraph.isFLD_top_fin_three`
- `SimpleGraph.SubforestDegreeConjecture`, `SimpleGraph.subforestDegreeConjecture_iff`,
  `SimpleGraph.SubforestDegreeConjecture.apply`
-/

open Finset Set

namespace SimpleGraph

section SubforestAndDegreeSets

variable {V W : Type*}

/-- The set of spanning acyclic subgraphs (subforests) of a simple graph `G`. -/
@[expose] public def subforestSet (G : SimpleGraph V) : Set (SimpleGraph V) :=
  {H : SimpleGraph V | H ≤ G ∧ H.IsAcyclic}

/-- Definitional expansion of `SimpleGraph.subforestSet`. -/
public theorem subforestSet_def (G : SimpleGraph V) :
    G.subforestSet = {H : SimpleGraph V | H ≤ G ∧ H.IsAcyclic} := rfl

/-- Membership characterization for `SimpleGraph.subforestSet`. -/
@[simp, grind =]
public theorem mem_subforestSet {G H : SimpleGraph V} :
    H ∈ G.subforestSet ↔ H ≤ G ∧ H.IsAcyclic := Iff.rfl

/-- The number of spanning subforests of a simple graph `G` (totalized to `0` if infinite). -/
@[expose] public noncomputable def subforestCount (G : SimpleGraph V) : ℕ :=
  G.subforestSet.ncard

/-- Definitional expansion of `SimpleGraph.subforestCount`. -/
public theorem subforestCount_def (G : SimpleGraph V) :
    G.subforestCount = G.subforestSet.ncard := rfl

/-- The set of vertex-degree functions realized by spanning subgraphs of `G`. -/
@[expose] public def subgraphDegreeSet (G : SimpleGraph V) : Set (V → ℕ) :=
  {d : V → ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v, (H.neighborSet v).ncard = d v}

/-- Definitional expansion of `SimpleGraph.subgraphDegreeSet`. -/
public theorem subgraphDegreeSet_def (G : SimpleGraph V) :
    G.subgraphDegreeSet =
      {d : V → ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v, (H.neighborSet v).ncard = d v} := rfl

/-- Membership characterization for `SimpleGraph.subgraphDegreeSet`. -/
@[simp, grind =]
public theorem mem_subgraphDegreeSet {G : SimpleGraph V} {d : V → ℕ} :
    d ∈ G.subgraphDegreeSet ↔
      ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v, (H.neighborSet v).ncard = d v :=
  Iff.rfl

/-- On a finite vertex type, `d ∈ G.subgraphDegreeSet` if and only if `d` is the
`SimpleGraph.degree` function of some spanning subgraph `H ≤ G`. -/
public theorem mem_subgraphDegreeSet_iff_exists_degree [Fintype V]
    {G : SimpleGraph V} {d : V → ℕ} :
    d ∈ G.subgraphDegreeSet ↔
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧ (fun v ↦ H.degree v) = d := by
  constructor
  · rintro ⟨H, hHG, hdeg⟩
    classical
    refine ⟨H, inferInstance, hHG, funext fun v ↦ ?_⟩
    rw [← H.ncard_neighborSet v, hdeg v]
  · rintro ⟨H, _, hHG, rfl⟩
    exact ⟨H, hHG, fun v ↦ H.ncard_neighborSet v⟩

/-- The number of distinct vertex-degree functions realized by spanning subgraphs of `G`
(totalized to `0` if infinite). -/
@[expose] public noncomputable def subgraphDegreeCount (G : SimpleGraph V) : ℕ :=
  G.subgraphDegreeSet.ncard

/-- Definitional expansion of `SimpleGraph.subgraphDegreeCount`. -/
public theorem subgraphDegreeCount_def (G : SimpleGraph V) :
    G.subgraphDegreeCount = G.subgraphDegreeSet.ncard := rfl

/-- A simple graph `G` is an **FED-graph** (`subforestCount = subgraphDegreeCount`) when its
number of spanning subforests equals the number of vertex-degree functions realized by its
spanning subgraphs.

Because `subforestCount` and `subgraphDegreeCount` use `Set.ncard` (which assigns `0` to infinite
sets), this predicate holds vacuously whenever both sets are infinite; it is primarily intended
for finite graphs. -/
@[expose] public def IsFED (G : SimpleGraph V) : Prop :=
  G.subforestCount = G.subgraphDegreeCount

/-- Definitional expansion of `SimpleGraph.IsFED`. -/
public theorem isFED_def (G : SimpleGraph V) :
    G.IsFED = (G.subforestCount = G.subgraphDegreeCount) := rfl

/-- Logical characterization of `SimpleGraph.IsFED`. -/
@[simp, grind =]
public theorem isFED_iff {G : SimpleGraph V} :
    G.IsFED ↔ G.subforestCount = G.subgraphDegreeCount := Iff.rfl

/-- Every `IsFED` graph satisfies `G.subforestCount ≤ G.subgraphDegreeCount`. -/
public theorem IsFED.le {G : SimpleGraph V} (h : G.IsFED) :
    G.subforestCount ≤ G.subgraphDegreeCount :=
  Nat.le_of_eq h

/-- A simple graph `G` is an **FLD-graph** (`subforestCount < subgraphDegreeCount`) when its
number of spanning subforests is strictly smaller than the number of vertex-degree functions
realized by its spanning subgraphs.

Because `subforestCount` and `subgraphDegreeCount` use `Set.ncard` (which assigns `0` to infinite
sets), this predicate is primarily intended for finite graphs. -/
@[expose] public def IsFLD (G : SimpleGraph V) : Prop :=
  G.subforestCount < G.subgraphDegreeCount

/-- Definitional expansion of `SimpleGraph.IsFLD`. -/
public theorem isFLD_def (G : SimpleGraph V) :
    G.IsFLD = (G.subforestCount < G.subgraphDegreeCount) := rfl

/-- Logical characterization of `SimpleGraph.IsFLD`. -/
@[simp, grind =]
public theorem isFLD_iff {G : SimpleGraph V} :
    G.IsFLD ↔ G.subforestCount < G.subgraphDegreeCount := Iff.rfl

/-- Every `IsFLD` graph satisfies `G.subforestCount ≤ G.subgraphDegreeCount`. -/
public theorem IsFLD.le {G : SimpleGraph V} (h : G.IsFLD) :
    G.subforestCount ≤ G.subgraphDegreeCount :=
  Nat.le_of_lt h

/-- Every `IsFLD` graph fails `IsFED`. -/
public theorem IsFLD.not_isFED {G : SimpleGraph V} (h : G.IsFLD) : ¬ G.IsFED :=
  Nat.ne_of_lt h

/-- Every `IsFED` graph fails `IsFLD`. -/
public theorem IsFED.not_isFLD {G : SimpleGraph V} (h : G.IsFED) : ¬ G.IsFLD :=
  Nat.not_lt_of_ge h.symm.le

/-- On a finite vertex type, `G.subforestSet` is finite. -/
public theorem subforestSet_finite [Finite V] (G : SimpleGraph V) : G.subforestSet.Finite :=
  Set.Finite.subset Set.finite_univ (Set.subset_univ _)

/-- On a finite vertex type, `G.subgraphDegreeSet` is finite. -/
public theorem subgraphDegreeSet_finite [Finite V] (G : SimpleGraph V) :
    G.subgraphDegreeSet.Finite := by
  have himg : G.subgraphDegreeSet =
      (fun H : SimpleGraph V ↦ fun v ↦ (H.neighborSet v).ncard) ''
        {H : SimpleGraph V | H ≤ G} := by
    ext d
    simp only [mem_subgraphDegreeSet, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨H, hHG, hdeg⟩
      exact ⟨H, hHG, funext hdeg⟩
    · rintro ⟨H, hHG, rfl⟩
      exact ⟨H, hHG, fun _ ↦ rfl⟩
  rw [himg]
  exact (Set.Finite.subset Set.finite_univ (Set.subset_univ _)).image _

private lemma deleteEdges_injOn_powerset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Set.InjOn (fun D : Finset (Sym2 V) ↦ G.deleteEdges (D : Set (Sym2 V)))
      (G.edgeFinset.powerset : Set (Finset (Sym2 V))) := by
  classical
  intro D₁ hD₁ D₂ hD₂ hEq
  rw [Finset.mem_coe, Finset.mem_powerset] at hD₁ hD₂
  have hEdge : (G.deleteEdges (D₁ : Set (Sym2 V))).edgeSet =
      (G.deleteEdges (D₂ : Set (Sym2 V))).edgeSet :=
    congrArg SimpleGraph.edgeSet hEq
  rw [G.edgeSet_deleteEdges, G.edgeSet_deleteEdges] at hEdge
  ext e
  constructor
  · intro heD₁
    have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp (hD₁ heD₁)
    by_contra heD₂
    have hemem : e ∈ G.edgeSet \ (D₂ : Set (Sym2 V)) := ⟨heG, heD₂⟩
    rw [← hEdge] at hemem
    exact hemem.2 heD₁
  · intro heD₂
    have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp (hD₂ heD₂)
    by_contra heD₁
    have hemem : e ∈ G.edgeSet \ (D₁ : Set (Sym2 V)) := ⟨heG, heD₁⟩
    rw [hEdge] at hemem
    exact hemem.2 heD₂

private lemma exists_powerset_deleteEdges_eq [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : SimpleGraph V} (hHG : H ≤ G) :
    ∃ D ∈ G.edgeFinset.powerset, G.deleteEdges (D : Set (Sym2 V)) = H := by
  classical
  refine ⟨G.edgeFinset \ H.edgeFinset, Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
  ext u v
  simp only [deleteEdges_adj, Finset.mem_coe, Finset.mem_sdiff, mem_edgeFinset]
  constructor
  · rintro ⟨hG, hnot⟩
    by_contra hH
    exact hnot ⟨hG, hH⟩
  · intro hH
    exact ⟨hHG hH, fun ⟨_, hnH⟩ ↦ hnH hH⟩

/-- Powerset cardinality formula for `G.subforestCount` via deleted edge sets. -/
public theorem subforestCount_eq_ncard_powerset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.subforestCount =
      ({D : Finset (Sym2 V) |
        D ⊆ G.edgeFinset ∧ (G.deleteEdges (D : Set (Sym2 V))).IsAcyclic}).ncard := by
  rw [subforestCount_def]
  have himg : (fun D : Finset (Sym2 V) ↦ G.deleteEdges (D : Set (Sym2 V))) ''
      {D : Finset (Sym2 V) |
        D ⊆ G.edgeFinset ∧ (G.deleteEdges (D : Set (Sym2 V))).IsAcyclic} =
      G.subforestSet := by
    ext H
    simp only [Set.mem_image, Set.mem_ofPred_eq, mem_subforestSet]
    constructor
    · rintro ⟨D, ⟨_, hacyc⟩, rfl⟩
      exact ⟨G.deleteEdges_le _, hacyc⟩
    · rintro ⟨hHG, hacyc⟩
      obtain ⟨D, hD, rfl⟩ := exists_powerset_deleteEdges_eq G hHG
      exact ⟨D, ⟨Finset.mem_powerset.mp hD, hacyc⟩, rfl⟩
  rw [← himg]
  have hsub : {D : Finset (Sym2 V) |
      D ⊆ G.edgeFinset ∧ (G.deleteEdges (D : Set (Sym2 V))).IsAcyclic} ⊆
      (G.edgeFinset.powerset : Set (Finset (Sym2 V))) :=
    fun D hD ↦ Finset.mem_powerset.mpr hD.1
  exact ((deleteEdges_injOn_powerset G).mono hsub).ncard_image

/-- Computable powerset image formula for `G.subgraphDegreeCount`. -/
public theorem subgraphDegreeCount_eq_card_image_powerset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.subgraphDegreeCount =
      #(G.edgeFinset.powerset.image fun D : Finset (Sym2 V) ↦
        fun v ↦ (G.deleteEdges (D : Set (Sym2 V))).degree v) := by
  rw [subgraphDegreeCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext d
  simp only [mem_subgraphDegreeSet_iff_exists_degree, Finset.coe_image, Set.mem_image,
    Finset.mem_coe]
  constructor
  · rintro ⟨H, _, hHG, rfl⟩
    obtain ⟨D, hD, hEq⟩ := exists_powerset_deleteEdges_eq G hHG
    refine ⟨D, hD, funext fun v ↦ ?_⟩
    rw [← SimpleGraph.ncard_neighborSet, hEq, SimpleGraph.ncard_neighborSet]
  · rintro ⟨D, _, rfl⟩
    exact ⟨G.deleteEdges (D : Set (Sym2 V)), inferInstance, G.deleteEdges_le _, rfl⟩

private lemma neighborSet_map_apply {G : SimpleGraph V} (e : V ≃ W) (w : W) :
    (G.map e.toEmbedding).neighborSet w = e '' G.neighborSet (e.symm w) := by
  ext u
  simp only [mem_neighborSet, map_adj, Equiv.toEmbedding_apply, Set.mem_image]
  exact ⟨fun ⟨a, b, hab, haw, hbu⟩ ↦ ⟨b, by simpa [← haw] using hab, hbu⟩,
    fun ⟨b, hwb, hbu⟩ ↦ ⟨e.symm w, b, hwb, e.apply_symm_apply w, hbu⟩⟩

private lemma isAcyclic_map_equiv {K : SimpleGraph V} (e : V ≃ W) (hK : K.IsAcyclic) :
    (K.map e.toEmbedding).IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle] at hK ⊢
  intro w c hc
  let φ : K.map e.toEmbedding →g K :=
    { toFun := e.symm
      map_rel' := by
        intro x y hxy
        obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj e.toEmbedding K x y).mp hxy
        simpa using hab }
  exact hK (c.map φ) (hc.map e.symm.injective)

/-- Graph isomorphisms preserve `SimpleGraph.subforestCount`. -/
public theorem Iso.subforestCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.subforestCount = G.subforestCount := by
  rw [subforestCount_def, subforestCount_def]
  have himg : (fun K : SimpleGraph V ↦ K.map e.toEquiv.toEmbedding) '' G.subforestSet =
      H.subforestSet := by
    ext L
    simp only [Set.mem_image, mem_subforestSet]
    constructor
    · rintro ⟨K, ⟨hKG, hKacyc⟩, rfl⟩
      refine ⟨fun u v huv ↦ ?_, isAcyclic_map_equiv e.toEquiv hKacyc⟩
      obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj e.toEquiv.toEmbedding K u v).mp huv
      exact e.map_rel_iff.mpr (hKG hab)
    · intro ⟨hLH, hLacyc⟩
      refine ⟨L.map e.symm.toEquiv.toEmbedding,
        ⟨fun u v huv ↦ ?_, isAcyclic_map_equiv e.symm.toEquiv hLacyc⟩, ?_⟩
      · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj e.symm.toEquiv.toEmbedding L u v).mp huv
        exact e.symm.map_rel_iff.mpr (hLH hab)
      · ext u v
        simp only [map_adj, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨x, y, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩
          simpa using hab
        · intro huv
          exact ⟨e.symm u, e.symm v, ⟨u, v, huv, rfl, rfl⟩,
            e.apply_symm_apply u, e.apply_symm_apply v⟩
  have hinj : Function.Injective (fun K : SimpleGraph V ↦ K.map e.toEquiv.toEmbedding) := by
    intro K₁ K₂ hK
    ext u v
    have h : (K₁.map e.toEquiv.toEmbedding).Adj (e u) (e v) ↔
        (K₂.map e.toEquiv.toEmbedding).Adj (e u) (e v) :=
      iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hK) (e u)) (e v))
    simp only [map_adj, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at h
    exact ⟨fun huv ↦ by
        obtain ⟨x, y, hxy, hx, hy⟩ := h.mp ⟨u, v, huv, rfl, rfl⟩
        exact e.injective hx ▸ e.injective hy ▸ hxy,
      fun huv ↦ by
        obtain ⟨x, y, hxy, hx, hy⟩ := h.mpr ⟨u, v, huv, rfl, rfl⟩
        exact e.injective hx ▸ e.injective hy ▸ hxy⟩
  rw [← himg, Set.ncard_image_of_injective _ hinj]

/-- Graph isomorphisms preserve `SimpleGraph.subgraphDegreeCount`. -/
public theorem Iso.subgraphDegreeCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.subgraphDegreeCount = G.subgraphDegreeCount := by
  rw [subgraphDegreeCount_def, subgraphDegreeCount_def]
  have himg : (fun (d : V → ℕ) (w : W) ↦ d (e.symm w)) '' G.subgraphDegreeSet =
      H.subgraphDegreeSet := by
    ext d'
    simp only [Set.mem_image, mem_subgraphDegreeSet]
    constructor
    · rintro ⟨d, ⟨K, hKG, hdeg⟩, rfl⟩
      refine ⟨K.map e.toEquiv.toEmbedding, fun u v huv ↦ ?_, fun w ↦ ?_⟩
      · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj e.toEquiv.toEmbedding K u v).mp huv
        exact e.map_rel_iff.mpr (hKG hab)
      · rw [neighborSet_map_apply e.toEquiv,
          Set.ncard_image_of_injective _ e.toEquiv.injective, hdeg]
        rfl
    · intro ⟨L, hLH, hdeg⟩
      refine ⟨fun v ↦ d' (e v),
        ⟨L.map e.symm.toEquiv.toEmbedding, fun u v huv ↦ ?_, fun v ↦ ?_⟩, ?_⟩
      · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj e.symm.toEquiv.toEmbedding L u v).mp huv
        exact e.symm.map_rel_iff.mpr (hLH hab)
      · rw [neighborSet_map_apply e.symm.toEquiv,
          Set.ncard_image_of_injective _ e.symm.toEquiv.injective, hdeg]
        rfl
      · ext w
        simp
  have hinj : Function.Injective (fun (d : V → ℕ) (w : W) ↦ d (e.symm w)) := by
    intro d₁ d₂ hd
    ext v
    have h := congrFun hd (e v)
    simpa using h
  rw [← himg, Set.ncard_image_of_injective _ hinj]

/-- Graph isomorphisms preserve `SimpleGraph.IsFED`. -/
theorem Iso.isFED_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.IsFED ↔ G.IsFED := by
  rw [SimpleGraph.isFED_iff, SimpleGraph.isFED_iff, e.subforestCount_eq,
    e.subgraphDegreeCount_eq]

/-- Graph isomorphisms preserve `SimpleGraph.IsFLD`. -/
theorem Iso.isFLD_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.IsFLD ↔ G.IsFLD := by
  rw [SimpleGraph.isFLD_iff, SimpleGraph.isFLD_iff, e.subforestCount_eq,
    e.subgraphDegreeCount_eq]

/-- The edgeless graph `⊥` has `subforestCount = 1`. -/
theorem subforestCount_bot : (⊥ : SimpleGraph V).subforestCount = 1 := by
  rw [subforestCount_def]
  have hset : (⊥ : SimpleGraph V).subforestSet = {⊥} := by
    ext H
    simp only [mem_subforestSet, le_bot_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨rfl, _⟩ ↦ rfl, fun h ↦ ⟨h, h ▸ isAcyclic_bot⟩⟩
  rw [hset, Set.ncard_singleton]

/-- The edgeless graph `⊥` has `subgraphDegreeCount = 1`. -/
theorem subgraphDegreeCount_bot : (⊥ : SimpleGraph V).subgraphDegreeCount = 1 := by
  rw [subgraphDegreeCount_def]
  have hset : (⊥ : SimpleGraph V).subgraphDegreeSet = {fun _ ↦ 0} := by
    ext d
    simp only [mem_subgraphDegreeSet, le_bot_iff, exists_eq_left, Set.mem_singleton_iff]
    constructor
    · intro h; ext v; simpa using (h v).symm
    · rintro rfl v; simp
  rw [hset, Set.ncard_singleton]

/-- Every edgeless graph is an `FED`-graph. -/
theorem isFED_bot : (⊥ : SimpleGraph V).IsFED := by
  rw [isFED_iff, subforestCount_bot, subgraphDegreeCount_bot]

/-- Every simple graph on a subsingleton vertex type is an `FED`-graph. -/
@[nontriviality]
theorem isFED_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : G.IsFED := by
  have hbot : G = ⊥ := by ext u v; cases Subsingleton.elim u v; simp
  exact hbot ▸ isFED_bot

/-- The complete graph on `Fin 2` ($K_2$) has `2` spanning subforests. -/
theorem subforestCount_top_fin_two : (⊤ : SimpleGraph (Fin 2)).subforestCount = 2 := by
  rw [subforestCount_eq_ncard_powerset]
  have hset : {D : Finset (Sym2 (Fin 2)) |
      D ⊆ (⊤ : SimpleGraph (Fin 2)).edgeFinset ∧
        ((⊤ : SimpleGraph (Fin 2)).deleteEdges (D : Set (Sym2 (Fin 2)))).IsAcyclic} =
      ((⊤ : SimpleGraph (Fin 2)).edgeFinset.powerset : Set (Finset (Sym2 (Fin 2)))) := by
    ext D
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powerset, and_iff_left_iff_imp]
    intro _
    rw [isAcyclic_iff_forall_not_isCycle]
    intro v c hc
    have hlen := hc.three_le_length
    have hsub_len : c.support.tail.length ≤ Fintype.card (Fin 2) :=
      hc.support_nodup.length_le_card
    simp only [List.length_tail, Walk.length_support, add_tsub_cancel_right,
      Fintype.card_fin] at hsub_len
    omega
  rw [hset, Set.ncard_coe_finset]
  decide

/-- The complete graph on `Fin 2` ($K_2$) realizes `2` subgraph degree functions. -/
theorem subgraphDegreeCount_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).subgraphDegreeCount = 2 := by
  rw [subgraphDegreeCount_eq_card_image_powerset]
  decide

/-- Concrete `[Nontrivial]` `FED` witness: the complete graph on `Fin 2` ($K_2$) has `2`
subforests and `2` realized degree sequences. -/
theorem isFED_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsFED := by
  rw [isFED_iff, subforestCount_top_fin_two, subgraphDegreeCount_top_fin_two]

/-- The complete graph on `Fin 3` ($K_3 = C_3$) has `7` spanning subforests. -/
theorem subforestCount_top_fin_three : (⊤ : SimpleGraph (Fin 3)).subforestCount = 7 := by
  rw [subforestCount_eq_ncard_powerset]
  have hset : {D : Finset (Sym2 (Fin 3)) |
      D ⊆ (⊤ : SimpleGraph (Fin 3)).edgeFinset ∧
        ((⊤ : SimpleGraph (Fin 3)).deleteEdges (D : Set (Sym2 (Fin 3)))).IsAcyclic} =
      (((⊤ : SimpleGraph (Fin 3)).edgeFinset.powerset.erase ∅ :
        Finset (Finset (Sym2 (Fin 3)))) : Set (Finset (Sym2 (Fin 3)))) := by
    ext D
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset,
      ne_eq, and_comm]
    refine and_congr_left fun hD ↦ ?_
    constructor
    · rintro hacyc rfl
      have htop : (⊤ : SimpleGraph (Fin 3)).deleteEdges
          ((∅ : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) = ⊤ := by
        ext u v; simp
      rw [htop] at hacyc
      let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
        Walk.cons (v := (1 : Fin 3)) (by decide)
          (Walk.cons (v := (2 : Fin 3)) (by decide) (Walk.cons (by decide) Walk.nil))
      have hc : c.IsCycle := ⟨⟨⟨by decide⟩, by decide⟩, by decide⟩
      exact (isAcyclic_iff_forall_not_isCycle.mp hacyc) c hc
    · intro hne
      rw [isAcyclic_iff_forall_not_isCycle]
      intro v c hc
      have hlen := hc.three_le_length
      have hsub_len : c.support.tail.length ≤ Fintype.card (Fin 3) :=
        hc.support_nodup.length_le_card
      simp only [List.length_tail, Walk.length_support, add_tsub_cancel_right,
        Fintype.card_fin] at hsub_len
      have hlen3 : c.length = 3 := by omega
      have hcard_edges : c.edges.toFinset.card = 3 := by
        rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, Walk.length_edges, hlen3]
      have hsub_edges : c.edges.toFinset ⊆
          ((⊤ : SimpleGraph (Fin 3)).deleteEdges (D : Set (Sym2 (Fin 3)))).edgeFinset := by
        intro e he
        rw [mem_edgeFinset]
        exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)
      have hcard_le := Finset.card_le_card hsub_edges
      rw [hcard_edges] at hcard_le
      have hdel_card :
          ((⊤ : SimpleGraph (Fin 3)).deleteEdges (D : Set (Sym2 (Fin 3)))).edgeFinset.card =
            3 - D.card := by
        have hset : ((⊤ : SimpleGraph (Fin 3)).deleteEdges (D : Set (Sym2 (Fin 3)))).edgeFinset =
            (⊤ : SimpleGraph (Fin 3)).edgeFinset \ D := by
          ext e; simp
        rw [hset, Finset.card_sdiff_of_subset hD]
        rfl
      have hDpos : 0 < D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      omega
  rw [hset, Set.ncard_coe_finset]
  decide

/-- The complete graph on `Fin 3` ($K_3 = C_3$) realizes `8` subgraph degree functions. -/
theorem subgraphDegreeCount_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).subgraphDegreeCount = 8 := by
  rw [subgraphDegreeCount_eq_card_image_powerset]
  decide

/-- Concrete `[Nontrivial]` `FLD` witness: the complete graph on `Fin 3` ($K_3 = C_3$) has `7`
subforests and `8` realized degree sequences (`7 < 8`). -/
theorem isFLD_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsFLD := by
  rw [isFLD_iff, subforestCount_top_fin_three, subgraphDegreeCount_top_fin_three]
  omega

end SubforestAndDegreeSets

section Conjecture

/-- **Subforest--Degree-Tuple Conjecture** (Shteiner and Shteyner, 2025):
for every finite simple graph `G`, the number of spanning subforests of `G` is at most the
number of distinct vertex-degree functions realized by spanning subgraphs of `G`, with equality
if and only if `G` is bipartite (equivalently, bipartite graphs are `IsFED` and non-bipartite
graphs are `IsFLD`). -/
def SubforestDegreeConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    G.subforestCount ≤ G.subgraphDegreeCount ∧ (G.IsBipartite ↔ G.IsFED)

/-- Definitional expansion of `SimpleGraph.SubforestDegreeConjecture`. -/
theorem subforestDegreeConjecture_def :
    SubforestDegreeConjecture =
      ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        G.subforestCount ≤ G.subgraphDegreeCount ∧ (G.IsBipartite ↔ G.IsFED) := rfl

/-- Logical characterization of `SimpleGraph.SubforestDegreeConjecture` in terms of `IsFED` on
bipartite graphs and `IsFLD` on non-bipartite graphs. -/
@[simp, grind =]
theorem subforestDegreeConjecture_iff :
    SubforestDegreeConjecture ↔
      (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), G.IsBipartite → G.IsFED) ∧
      (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), ¬ G.IsBipartite → G.IsFLD) := by
  rw [subforestDegreeConjecture_def]
  constructor
  · intro h
    refine ⟨fun V _ G hbip ↦ (h G).2.mp hbip, fun V _ G hnbip ↦ ?_⟩
    obtain ⟨hle, heqv⟩ := h G
    exact lt_of_le_of_ne hle fun heq ↦ hnbip (heqv.mpr heq)
  · rintro ⟨hbip, hnbip⟩ V _ G
    by_cases hG : G.IsBipartite
    · have hfed := hbip G hG
      exact ⟨hfed.le, ⟨fun _ ↦ hfed, fun _ ↦ hG⟩⟩
    · have hfld := hnbip G hG
      exact ⟨hfld.le, ⟨fun h ↦ (hG h).elim, fun h ↦ (hfld.not_isFED h).elim⟩⟩

/-- Universe-polymorphic instantiation of `SimpleGraph.SubforestDegreeConjecture` for any
finite vertex type `W : Type*`. -/
theorem SubforestDegreeConjecture.apply {W : Type*} [Finite W] (h : SubforestDegreeConjecture)
    (G : SimpleGraph W) :
    G.subforestCount ≤ G.subgraphDegreeCount ∧ (G.IsBipartite ↔ G.IsFED) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin W
  let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
  have iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [G', map_adj, Equiv.toEmbedding_apply]
        exact ⟨fun ⟨x, y, hxy, hxa, hyb⟩ ↦ e.injective hxa ▸ e.injective hyb ▸ hxy,
          fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩ }
  obtain ⟨hle, heqv⟩ := h G'
  rw [iso.subforestCount_eq, iso.subgraphDegreeCount_eq] at hle
  have hbip : G.IsBipartite ↔ G'.IsBipartite :=
    ⟨fun ⟨c⟩ ↦ ⟨c.comp iso.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp iso.toHom⟩⟩
  rw [← hbip, iso.isFED_iff] at heqv
  exact ⟨hle, heqv⟩

end Conjecture

end SimpleGraph
