module

public import PaperLib.AlgebraicGeometry.Moduli.StableCurve

import Mathlib.Algebra.BigOperators.Fin

/-!
# Boundary-Strata Component Profiles and Dual-Graph Realizations

Boundary strata of the Deligne–Mumford compactification $\overline{\mathcal{M}}_g$ of stable
curves of genus $g \ge 2$ are stratified by the multiset of topological types
`(g(v), val(v) + n(v))` of their irreducible normalization components. This module develops the
canonical component-type profile on `TauCeti.DualGraph`, characterizes realizable boundary strata
via `HasBoundaryStratum`, constructs modular two-marked building blocks (`oneHandleChainGraph`,
`pantsChainGraph`, `singleVertexGraph`) and gluing operations (`closeTwoMarked`,
`chainJoinTwoMarked`, `ringJoinTwoMarked`), and proves complete realization theorems for
pair-of-pants, one-handle, and prescribed-genus-component boundary strata.

## Main declarations

* `TauCeti.DualGraph.componentType`, `TauCeti.DualGraph.isStable_iff_forall_componentType`:
  component profile `(g(v), val(v) + n(v))` and stability characterization.
* `TauCeti.DualGraph.HasBoundaryStratum`, `TauCeti.DualGraph.two_le_of_hasBoundaryStratum`,
  `TauCeti.DualGraph.forall_stable_of_hasBoundaryStratum`,
  `TauCeti.DualGraph.sum_euler_of_hasBoundaryStratum`,
  `TauCeti.DualGraph.sum_euler_int_of_hasBoundaryStratum`,
  `TauCeti.DualGraph.card_pos_of_hasBoundaryStratum`,
  `TauCeti.DualGraph.card_le_of_hasBoundaryStratum`: unmarked boundary stratum realizability and
  Euler-characteristic / vertex-count bounds.
* `TauCeti.DualGraph.singleVertexGraph`, `TauCeti.DualGraph.oneHandleChainGraph`,
  `TauCeti.DualGraph.pantsChainGraph`, `TauCeti.DualGraph.closeTwoMarked`,
  `TauCeti.DualGraph.chainJoinTwoMarked`, `TauCeti.DualGraph.ringJoinTwoMarked`,
  `TauCeti.DualGraph.stratumDim_closeTwoMarked`, `TauCeti.DualGraph.stratumDim_chainJoinTwoMarked`,
  `TauCeti.DualGraph.stratumDim_ringJoinTwoMarked`, `TauCeti.DualGraph.stratumDim_pantsChainGraph`,
  `TauCeti.DualGraph.isMaximalDegenerate_pantsChainGraph`,
  `TauCeti.DualGraph.isMaximalDegenerate_closeTwoMarked_pantsChainGraph`: building-block
  two-marked and closed dual graphs via `TauCeti.DualGraph.clutch`, `TauCeti.DualGraph.selfClutch`,
  and `TauCeti.DualGraph.reindex`, with stratum-dimension additivity and maximal degeneration.
* `TauCeti.DualGraph.hasBoundaryStratum_pants_and_oneHandles`,
  `TauCeti.DualGraph.hasBoundaryStratum_pants_oneHandles_and_tail`,
  `TauCeti.DualGraph.exists_pants_oneHandle_stratum`,
  `TauCeti.DualGraph.exists_pants_oneHandle_largeGenus_stratum`,
  `TauCeti.DualGraph.hasBoundaryStratum_maximalDegenerate`,
  `TauCeti.DualGraph.hasBoundaryStratum_pants_and_single_oneHandle`: realization theorems for
  pair-of-pants, one-handle, and large-genus-tail boundary strata.
* `TauCeti.DualGraph.hasBoundaryStratum_two_pants`,
  `TauCeti.DualGraph.hasBoundaryStratum_two_oneHandle`,
  `TauCeti.DualGraph.not_hasBoundaryStratum_one_pants`,
  `TauCeti.DualGraph.not_hasBoundaryStratum_two_unstable`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

namespace TauCeti.DualGraph

open Finset Function

universe u u₁ u₂ v w

/-! ### 1. Component-type profile and boundary strata predicate -/

section ComponentProfile

variable {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]

/-- The **component-type profile** `(G.genus v, G.valence v + G.numMarkings v)` of a vertex `v`
in a dual graph `G`, recording its normalized genus and total number of special points (nodal
branches plus markings). -/
def componentType (G : DualGraph.{u, v} ι) (v : G.Vertex) : ℕ × ℕ :=
  (G.genus v, G.valence v + G.numMarkings v)

/-- Definitional equation for `G.componentType v`. -/
lemma componentType_def (G : DualGraph.{u, v} ι) (v : G.Vertex) :
    G.componentType v = (G.genus v, G.valence v + G.numMarkings v) := rfl

/-- First coordinate of `G.componentType v` is the normalized vertex genus `G.genus v`. -/
@[simp, grind =] theorem componentType_fst (G : DualGraph.{u, v} ι) (v : G.Vertex) :
    (G.componentType v).1 = G.genus v := rfl

/-- Second coordinate of `G.componentType v` is `G.valence v + G.numMarkings v`. -/
@[simp, grind =] theorem componentType_snd (G : DualGraph.{u, v} ι) (v : G.Vertex) :
    (G.componentType v).2 = G.valence v + G.numMarkings v := rfl

/-- A dual graph `G` is stable if and only if every vertex satisfies
`2 < 2 * (G.componentType v).1 + (G.componentType v).2`. -/
theorem isStable_iff_forall_componentType {G : DualGraph.{u, v} ι} :
    G.IsStable ↔ ∀ v : G.Vertex, 2 < 2 * (G.componentType v).1 + (G.componentType v).2 := by
  rw [isStable_iff]
  refine forall_congr' fun v ↦ ?_
  rw [logCanonicalDegree_def, componentType_fst, componentType_snd]
  omega

/-- Dual-graph isomorphisms preserve `componentType`. -/
@[simp, grind =] theorem Iso.componentType_vertexEquiv {G : DualGraph.{u, v} ι}
    {H : DualGraph.{u, v} ι} (f : G.Iso H) (v : G.Vertex) :
    H.componentType (f.vertexEquiv v) = G.componentType v := by
  rw [componentType_def, componentType_def, f.genus_vertexEquiv, f.valence_vertexEquiv,
    f.numMarkings_vertexEquiv]

/-- Reindexing markings along an equivalence preserves `componentType`. -/
@[simp] theorem componentType_reindex_equiv (G : DualGraph.{u, v} ι) (e : κ ≃ ι)
    (v : G.Vertex) : (G.reindex e).componentType v = G.componentType v := by
  rw [componentType_def, componentType_def, genus_reindex, valence_reindex,
    numMarkings_reindex_equiv]

/-- External clutching preserves `componentType` on vertices from the left factor. -/
@[simp] theorem componentType_clutch_inl (G₁ : DualGraph.{u₁, v} (Option ι))
    (G₂ : DualGraph.{u₂, w} (Option κ)) (v : G₁.Vertex) :
    (G₁.clutch G₂).componentType (.inl v) = G₁.componentType v := by
  have hval := G₁.valence_clutch_inl G₂ v
  have hnum := G₁.numMarkings_clutch_inl G₂ v
  rw [componentType_def, componentType_def, genus_clutch_inl]
  congr 1; omega

/-- External clutching preserves `componentType` on vertices from the right factor. -/
@[simp] theorem componentType_clutch_inr (G₁ : DualGraph.{u₁, v} (Option ι))
    (G₂ : DualGraph.{u₂, w} (Option κ)) (v : G₂.Vertex) :
    (G₁.clutch G₂).componentType (.inr v) = G₂.componentType v := by
  have hval := G₁.valence_clutch_inr G₂ v
  have hnum := G₁.numMarkings_clutch_inr G₂ v
  rw [componentType_def, componentType_def, genus_clutch_inr]
  congr 1; omega

/-- Multiset of component types of an externally clutched graph is the sum of factor multisets. -/
theorem map_componentType_clutch (G₁ : DualGraph.{u₁, v} (Option ι))
    (G₂ : DualGraph.{u₂, w} (Option κ)) :
    Finset.univ.val.map (G₁.clutch G₂).componentType =
      Finset.univ.val.map G₁.componentType + Finset.univ.val.map G₂.componentType := by
  have hdisj : Disjoint (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ :
      Finset (G₁.Vertex ⊕ G₂.Vertex)) (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, hb⟩ := hy; cases hb
  have huniv : (Finset.univ : Finset (G₁.Vertex ⊕ G₂.Vertex)) =
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) hdisj := by
    ext x; rcases x with x | x <;> simp
  rw [huniv, Finset.disjUnion_val, Multiset.map_add, Finset.map_val, Finset.map_val,
    Multiset.map_map, Multiset.map_map]
  congr 1 <;> refine Multiset.map_congr rfl fun v _ ↦ by simp

/-- Self-clutching preserves `componentType` at every vertex. -/
@[simp] theorem componentType_selfClutch (G : DualGraph.{u, v} (ι ⊕ Fin 2)) (v : G.Vertex) :
    G.selfClutch.componentType v = G.componentType v := by
  have hval := G.valence_selfClutch v
  have hnum := G.numMarkings_selfClutch v
  rw [componentType_def, componentType_def, genus_selfClutch]
  congr 1; omega

/-- Multiset of component types is preserved by self-clutching. -/
theorem map_componentType_selfClutch (G : DualGraph.{u, v} (ι ⊕ Fin 2)) :
    Finset.univ.val.map G.selfClutch.componentType = Finset.univ.val.map G.componentType :=
  Multiset.map_congr rfl fun v _ ↦ G.componentType_selfClutch v

end ComponentProfile

section BoundaryStratum

/-- A multiset `m : Multiset (ℕ × ℕ)` of component types `(g(v), val(v))` **realizes a boundary
stratum** of $\partial\overline{\mathcal{M}}_g$ if there exists an unmarked stable dual graph `G`
of arithmetic genus `g` with at least one node (`1 ≤ Fintype.card G.Edge`) whose multiset of
component types equals `m`. -/
def HasBoundaryStratum (g : ℕ) (m : Multiset (ℕ × ℕ)) : Prop :=
  ∃ G : DualGraph.{0} Empty, G.IsStable ∧ G.arithmeticGenus = g ∧ 1 ≤ Fintype.card G.Edge ∧
    Finset.univ.val.map G.componentType = m

/-- Definitional characterization of `HasBoundaryStratum g m`. -/
lemma hasBoundaryStratum_iff {g : ℕ} {m : Multiset (ℕ × ℕ)} :
    HasBoundaryStratum g m ↔
      ∃ G : DualGraph.{0} Empty, G.IsStable ∧ G.arithmeticGenus = g ∧ 1 ≤ Fintype.card G.Edge ∧
        Finset.univ.val.map G.componentType = m := Iff.rfl

/-- Any boundary stratum in genus `g` requires `2 ≤ g`. -/
theorem two_le_of_hasBoundaryStratum {g : ℕ} {m : Multiset (ℕ × ℕ)}
    (h : HasBoundaryStratum g m) : 2 ≤ g := by
  obtain ⟨G, hstab, rfl, -, -⟩ := hasBoundaryStratum_iff.mp h
  have hpos := hstab.two_mul_arithmeticGenus_sub_two_add_card_pos
  rw [Fintype.card_empty, Nat.cast_zero, add_zero] at hpos
  omega

/-- Every component type `p ∈ m` of a realizable boundary stratum satisfies the stability bound
`2 < 2 * p.1 + p.2`. -/
theorem forall_stable_of_hasBoundaryStratum {g : ℕ} {m : Multiset (ℕ × ℕ)}
    (h : HasBoundaryStratum g m) : ∀ p ∈ m, 2 < 2 * p.1 + p.2 := by
  obtain ⟨G, hstab, -, -, rfl⟩ := hasBoundaryStratum_iff.mp h
  intro p hp
  obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hp
  exact isStable_iff_forall_componentType.mp hstab v

/-- **Integer Euler-characteristic sum law**: for any realizable genus-`g` boundary stratum `m`,
the signed degrees `2 * p.1 + p.2 - 2` sum to `2 * g - 2`. -/
theorem sum_euler_int_of_hasBoundaryStratum {g : ℕ} {m : Multiset (ℕ × ℕ)}
    (h : HasBoundaryStratum g m) :
    (m.map fun p ↦ 2 * (p.1 : ℤ) + (p.2 : ℤ) - 2).sum = 2 * (g : ℤ) - 2 := by
  obtain ⟨G, -, rfl, -, rfl⟩ := hasBoundaryStratum_iff.mp h
  rw [Multiset.map_map]
  have hsum : (Finset.univ.val.map ((fun p : ℕ × ℕ ↦ 2 * (p.1 : ℤ) + (p.2 : ℤ) - 2) ∘
      G.componentType)).sum = ∑ v : G.Vertex, G.logCanonicalDegree v := by
    rw [← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Function.comp_apply, componentType_fst, componentType_snd, Nat.cast_add,
      logCanonicalDegree_def]
    omega
  rw [hsum, G.sum_logCanonicalDegree, Fintype.card_empty, Nat.cast_zero, add_zero]

/-- **Natural-number Euler-characteristic sum law**: for any realizable genus-`g` boundary stratum
`m`, `(m.map fun p ↦ 2 * p.1 + p.2 - 2).sum = 2 * g - 2`. -/
theorem sum_euler_of_hasBoundaryStratum {g : ℕ} {m : Multiset (ℕ × ℕ)}
    (h : HasBoundaryStratum g m) :
    (m.map fun p ↦ 2 * p.1 + p.2 - 2).sum = 2 * g - 2 := by
  have hint := sum_euler_int_of_hasBoundaryStratum h
  have hstab := forall_stable_of_hasBoundaryStratum h
  have hg : 2 ≤ g := two_le_of_hasBoundaryStratum h
  have hcast : ∀ s : Multiset (ℕ × ℕ), (∀ p ∈ s, 2 < 2 * p.1 + p.2) →
      (Nat.cast (s.map fun p ↦ 2 * p.1 + p.2 - 2).sum : ℤ) =
        (s.map fun p ↦ 2 * (p.1 : ℤ) + (p.2 : ℤ) - 2).sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have ha : 2 < 2 * a.1 + a.2 := hs a (Multiset.mem_cons_self a t)
      have iht := ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp)
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, iht]
      have hsub : (Nat.cast (2 * a.1 + a.2 - 2) : ℤ) = 2 * (a.1 : ℤ) + (a.2 : ℤ) - 2 := by omega
      rw [hsub]
  have hEq : (Nat.cast (m.map fun p ↦ 2 * p.1 + p.2 - 2).sum : ℤ) =
      (Nat.cast (2 * g - 2) : ℤ) := by
    rw [hcast m hstab, hint]
    omega
  exact Nat.cast_injective hEq

/-- Every realizable boundary stratum has at least one irreducible component (`0 < m.card`). -/
theorem card_pos_of_hasBoundaryStratum {g : ℕ} {m : Multiset (ℕ × ℕ)}
    (h : HasBoundaryStratum g m) : 0 < m.card := by
  obtain ⟨G, -, -, -, rfl⟩ := hasBoundaryStratum_iff.mp h
  simpa using Fintype.card_pos (α := G.Vertex)

/-- Every realizable genus-`g` boundary stratum has at most `2 * g - 2` irreducible components. -/
theorem card_le_of_hasBoundaryStratum {g : ℕ} {m : Multiset (ℕ × ℕ)}
    (h : HasBoundaryStratum g m) : m.card ≤ 2 * g - 2 := by
  have hg : 2 ≤ g := two_le_of_hasBoundaryStratum h
  obtain ⟨G, hstab, rfl, -, rfl⟩ := hasBoundaryStratum_iff.mp h
  have hle := hstab.card_vertex_le
  rw [Fintype.card_empty, Nat.cast_zero, add_zero] at hle
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ]
  omega

end BoundaryStratum

/-! ### 2. Concrete building-block dual graphs and two-marked gluings -/

section BuildingBlocks

/-- Edge-free single-vertex dual graph of genus `g` with `n` markings (`Fin n`). -/
abbrev singleVertexGraph (g n : ℕ) : DualGraph.{0} (Fin n) where
  Vertex := Fin 1
  Edge := Fin 0
  endpoint := Fin.elim0
  genus _ := g
  marking _ := 0
  connected v w := by rw [Subsingleton.elim v w]

/-- Arithmetic genus of `singleVertexGraph g n` is `g`. -/
@[simp] theorem arithmeticGenus_singleVertexGraph (g n : ℕ) :
    (singleVertexGraph g n).arithmeticGenus = g := by
  rw [arithmeticGenus_def, firstBetti_def]
  change (∑ _ : Fin 1, g) + (Fintype.card (Fin 0) + 1 - Fintype.card (Fin 1)) = g
  simp

/-- Every vertex of `singleVertexGraph g n` has valence `0`. -/
@[simp] theorem valence_singleVertexGraph (g n : ℕ) (v : Fin 1) :
    (singleVertexGraph g n).valence v = 0 := by
  rw [valence_def]; simp

/-- Every vertex of `singleVertexGraph g n` carries all `n` markings. -/
@[simp] theorem numMarkings_singleVertexGraph (g n : ℕ) (v : Fin 1) :
    (singleVertexGraph g n).numMarkings v = n := by
  rw [numMarkings_def, Subsingleton.elim v 0]
  change (Finset.univ.filter fun _ : Fin n ↦ (0 : Fin 1) = 0).card = n
  simp

/-- Component type of the unique vertex of `singleVertexGraph g n` is `(g, n)`. -/
@[simp] theorem componentType_singleVertexGraph (g n : ℕ) (v : Fin 1) :
    (singleVertexGraph g n).componentType v = (g, n) := by
  rw [componentType_def, valence_singleVertexGraph, numMarkings_singleVertexGraph, zero_add]

/-- `singleVertexGraph g n` is stable if and only if `2 < 2 * g + n`. -/
theorem isStable_singleVertexGraph_iff {g n : ℕ} :
    (singleVertexGraph g n).IsStable ↔ 2 < 2 * g + n := by
  rw [isStable_iff_forall_componentType, Fin.forall_fin_one, componentType_singleVertexGraph]

/-- Linear chain of `j ≥ 1` genus-`1` components joined by `j - 1` bridges, carrying one marking
at each endpoint (`0` and `j - 1`). Every vertex has component type `(1, 2)`. -/
abbrev oneHandleChainGraph (j : ℕ) (hj : 1 ≤ j) : DualGraph.{0} (Fin 2) where
  Vertex := Fin j
  vertexNonempty := ⟨⟨0, hj⟩⟩
  Edge := Fin (j - 1)
  endpoint e i := if i = 0 then ⟨e.1, by omega⟩ else ⟨e.1 + 1, by omega⟩
  genus _ := 1
  marking i := if i = 0 then ⟨0, hj⟩ else ⟨j - 1, by omega⟩
  connected v w := by
    have hto : ∀ n (hn : n < j), Relation.ReflTransGen
        (fun a b : Fin j ↦ ∃ e : Fin (j - 1),
          ((if (0 : Fin 2) = 0 then (⟨e.1, by omega⟩ : Fin j) else ⟨e.1 + 1, by omega⟩) = a ∧
           (if (1 : Fin 2) = 0 then (⟨e.1, by omega⟩ : Fin j) else ⟨e.1 + 1, by omega⟩) = b) ∨
          ((if (0 : Fin 2) = 0 then (⟨e.1, by omega⟩ : Fin j) else ⟨e.1 + 1, by omega⟩) = b ∧
           (if (1 : Fin 2) = 0 then (⟨e.1, by omega⟩ : Fin j) else ⟨e.1 + 1, by omega⟩) = a))
        ⟨n, hn⟩ ⟨0, hj⟩ := by
      intro n hn
      induction n with
      | zero => exact .refl
      | succ n ih => exact .head ⟨⟨n, by omega⟩, .inr ⟨rfl, rfl⟩⟩ (ih (by omega))
    have hfrom : ∀ n (hn : n < j), Relation.ReflTransGen
        (fun a b : Fin j ↦ ∃ e : Fin (j - 1),
          ((if (0 : Fin 2) = 0 then (⟨e.1, by omega⟩ : Fin j) else ⟨e.1 + 1, by omega⟩) = a ∧
           (if (1 : Fin 2) = 0 then (⟨e.1, by omega⟩ : Fin j) else ⟨e.1 + 1, by omega⟩) = b) ∨
          ((if (0 : Fin 2) = 0 then (⟨e.1, by omega⟩ : Fin j) else ⟨e.1 + 1, by omega⟩) = b ∧
           (if (1 : Fin 2) = 0 then (⟨e.1, by omega⟩ : Fin j) else ⟨e.1 + 1, by omega⟩) = a))
        ⟨0, hj⟩ ⟨n, hn⟩ := by
      intro n hn
      induction n with
      | zero => exact .refl
      | succ n ih => exact (ih (by omega)).tail ⟨⟨n, by omega⟩, .inl ⟨rfl, rfl⟩⟩
    exact (hto v.1 v.2).trans (hfrom w.1 w.2)

/-- Nontriviality of the vertex carrier of `oneHandleChainGraph j hj` whenever `2 ≤ j`. -/
scoped instance instNontrivialVertexOneHandleChainGraph (j : ℕ) (hj : 2 ≤ j) :
    Nontrivial (oneHandleChainGraph j (by omega)).Vertex :=
  Fin.nontrivial_iff_two_le.mpr hj

/-- Edge count of `oneHandleChainGraph j hj` is `j - 1`. -/
theorem card_edge_oneHandleChainGraph (j : ℕ) (hj : 1 ≤ j) :
    Fintype.card (oneHandleChainGraph j hj).Edge = j - 1 :=
  Fintype.card_fin (j - 1)

/-- Arithmetic genus of `oneHandleChainGraph j hj` is `j`. -/
@[simp] theorem arithmeticGenus_oneHandleChainGraph (j : ℕ) (hj : 1 ≤ j) :
    (oneHandleChainGraph j hj).arithmeticGenus = j := by
  rw [arithmeticGenus_def, firstBetti_def]
  change (∑ _ : Fin j, 1) + (Fintype.card (Fin (j - 1)) + 1 - Fintype.card (Fin j)) = j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Every vertex of `oneHandleChainGraph j hj` has `valence + numMarkings = 2`. -/
private lemma valence_add_numMarkings_oneHandleChainGraph (j : ℕ) (hj : 1 ≤ j) (v : Fin j) :
    (oneHandleChainGraph j hj).valence v + (oneHandleChainGraph j hj).numMarkings v = 2 := by
  have hv := v.2
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hval : (oneHandleChainGraph j hj).valence v =
      #{e : Fin (j - 1) | e.1 = v.1} + #{e : Fin (j - 1) | e.1 + 1 = v.1} := by
    rw [valence_eq_sum]
    change ∑ e : Fin (j - 1),
      #{i : Fin 2 | (if i = 0 then (⟨e.1, by omega⟩ : Fin j) else ⟨e.1 + 1, by omega⟩) = v} = _
    simp only [Finset.card_filter, Fin.sum_univ_two, ↓reduceIte, h10]
    simp only [Finset.sum_add_distrib, Fin.ext_iff]
  have hc0 : #{e : Fin (j - 1) | e.1 = v.1} = if v.1 < j - 1 then 1 else 0 := by
    split_ifs with hlt
    · rw [Finset.card_eq_one]
      refine ⟨⟨v.1, hlt⟩, Finset.ext fun e ↦ ?_⟩
      simp [Fin.ext_iff]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _; omega
  have hc1 : #{e : Fin (j - 1) | e.1 + 1 = v.1} = if 0 < v.1 then 1 else 0 := by
    split_ifs with hpos
    · rw [Finset.card_eq_one]
      refine ⟨⟨v.1 - 1, by omega⟩, Finset.ext fun e ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _; omega
  have hmark : (oneHandleChainGraph j hj).numMarkings v =
      (if v.1 = 0 then 1 else 0) + (if v.1 = j - 1 then 1 else 0) := by
    rw [numMarkings_def]
    change #{i : Fin 2 | (if i = 0 then (⟨0, hj⟩ : Fin j) else ⟨j - 1, by omega⟩) = v} = _
    rw [Finset.card_filter, Fin.sum_univ_two]
    simp only [↓reduceIte, h10, Fin.ext_iff]
    by_cases hv0 : v.1 = 0 <;> by_cases hvj : v.1 = j - 1 <;> simp [hv0, hvj, eq_comm]
  rw [hval, hc0, hc1, hmark]
  split_ifs <;> omega

/-- Every vertex of `oneHandleChainGraph j hj` has component type `(1, 2)`. -/
@[simp] theorem componentType_oneHandleChainGraph (j : ℕ) (hj : 1 ≤ j) (v : Fin j) :
    (oneHandleChainGraph j hj).componentType v = (1, 2) := by
  rw [componentType_def, valence_add_numMarkings_oneHandleChainGraph j hj v]

/-- `oneHandleChainGraph j hj` is stable for every `1 ≤ j`. -/
theorem isStable_oneHandleChainGraph (j : ℕ) (hj : 1 ≤ j) :
    (oneHandleChainGraph j hj).IsStable := by
  rw [isStable_iff_forall_componentType]
  intro v; rw [componentType_oneHandleChainGraph]; omega

/-- Multiset of component types of `oneHandleChainGraph j hj` is `j` copies of `(1, 2)`. -/
theorem map_componentType_oneHandleChainGraph (j : ℕ) (hj : 1 ≤ j) :
    Finset.univ.val.map (oneHandleChainGraph j hj).componentType =
      Multiset.replicate j (1, 2) := by
  have hmap : Finset.univ.val.map (oneHandleChainGraph j hj).componentType =
      Finset.univ.val.map (fun _ : Fin j ↦ (1, 2)) :=
    Multiset.map_congr rfl fun v _ ↦ componentType_oneHandleChainGraph j hj v
  rw [hmap, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- Linear chain of `k ≥ 1` rational bubbles: `2 * k` genus-`0` vertices where each pair
`(2 * m, 2 * m + 1)` is joined by two parallel edges, adjacent bubbles `(2 * m + 1, 2 * m + 2)`
are joined by one edge, and markings lie at `0` and `2 * k - 1`. Every vertex has component type
`(0, 3)`. -/
abbrev pantsChainGraph (k : ℕ) (hk : 1 ≤ k) : DualGraph.{0} (Fin 2) where
  Vertex := Fin (2 * k)
  vertexNonempty := ⟨⟨0, by omega⟩⟩
  Edge := (Fin k × Fin 2) ⊕ Fin (k - 1)
  endpoint e i := match e with
    | .inl (m, _) => if i = 0 then ⟨2 * m.1, by omega⟩ else ⟨2 * m.1 + 1, by omega⟩
    | .inr m => if i = 0 then ⟨2 * m.1 + 1, by omega⟩ else ⟨2 * m.1 + 2, by omega⟩
  genus _ := 0
  marking i := if i = 0 then ⟨0, by omega⟩ else ⟨2 * k - 1, by omega⟩
  connected v w := by
    let ep : (Fin k × Fin 2) ⊕ Fin (k - 1) → Fin 2 → Fin (2 * k) := fun e i ↦ match e with
      | .inl (m, _) => if i = 0 then ⟨2 * m.1, by omega⟩ else ⟨2 * m.1 + 1, by omega⟩
      | .inr m => if i = 0 then ⟨2 * m.1 + 1, by omega⟩ else ⟨2 * m.1 + 2, by omega⟩
    have hto : ∀ n (hn : n < 2 * k), Relation.ReflTransGen
        (fun a b : Fin (2 * k) ↦ ∃ e, (ep e 0 = a ∧ ep e 1 = b) ∨ (ep e 0 = b ∧ ep e 1 = a))
        ⟨n, hn⟩ ⟨0, by omega⟩ := by
      intro n hn
      induction n with
      | zero => exact .refl
      | succ n ih =>
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · refine .head ⟨.inl (⟨m, by omega⟩, 0), .inr ⟨?_, ?_⟩⟩ (ih (by omega))
          · simp [ep, two_mul]
          · simp [ep, two_mul]
        · exact .head ⟨.inr ⟨m, by omega⟩, .inr ⟨rfl, rfl⟩⟩ (ih (by omega))
    have hfrom : ∀ n (hn : n < 2 * k), Relation.ReflTransGen
        (fun a b : Fin (2 * k) ↦ ∃ e, (ep e 0 = a ∧ ep e 1 = b) ∨ (ep e 0 = b ∧ ep e 1 = a))
        ⟨0, by omega⟩ ⟨n, hn⟩ := by
      intro n hn
      induction n with
      | zero => exact .refl
      | succ n ih =>
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · refine (ih (by omega)).tail ⟨.inl (⟨m, by omega⟩, 0), .inl ⟨?_, ?_⟩⟩
          · simp [ep, two_mul]
          · simp [ep, two_mul]
        · refine (ih (by omega)).tail ⟨.inr ⟨m, by omega⟩, .inl ⟨rfl, rfl⟩⟩
    exact (hto v.1 v.2).trans (hfrom w.1 w.2)

/-- Nontriviality of the vertex carrier `Fin (2 * k)` of `pantsChainGraph k hk` (`2 ≤ 2 * k`). -/
scoped instance instNontrivialVertexPantsChainGraph (k : ℕ) (hk : 1 ≤ k) :
    Nontrivial (pantsChainGraph k hk).Vertex :=
  Fin.nontrivial_iff_two_le.mpr (by omega)

/-- Edge count of `pantsChainGraph k hk` is `3 * k - 1`. -/
theorem card_edge_pantsChainGraph (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (pantsChainGraph k hk).Edge = 3 * k - 1 := by
  change Fintype.card ((Fin k × Fin 2) ⊕ Fin (k - 1)) = 3 * k - 1
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Arithmetic genus of `pantsChainGraph k hk` is `k`. -/
@[simp] theorem arithmeticGenus_pantsChainGraph (k : ℕ) (hk : 1 ≤ k) :
    (pantsChainGraph k hk).arithmeticGenus = k := by
  rw [arithmeticGenus_def, firstBetti_def]
  have hcardE : Fintype.card (pantsChainGraph k hk).Edge = 3 * k - 1 :=
    card_edge_pantsChainGraph k hk
  change (∑ _ : Fin (2 * k), 0) + (Fintype.card (pantsChainGraph k hk).Edge + 1 -
    Fintype.card (Fin (2 * k))) = k
  rw [hcardE, Fintype.card_fin]
  simp only [Finset.sum_const_zero, zero_add]
  omega

private lemma card_filter_double_eq {k n : ℕ} (hn : n < 2 * k) :
    #{m : Fin k | 2 * m.1 = n} = if n % 2 = 0 then 1 else 0 := by
  split_ifs with hmod
  · rw [Finset.card_eq_one]
    refine ⟨⟨n / 2, by omega⟩, Finset.ext fun m ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _; omega

private lemma card_filter_double_add_one_eq {k n : ℕ} (hn : n < 2 * k) :
    #{m : Fin k | 2 * m.1 + 1 = n} = if n % 2 = 1 then 1 else 0 := by
  split_ifs with hmod
  · rw [Finset.card_eq_one]
    refine ⟨⟨n / 2, by omega⟩, Finset.ext fun m ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _; omega

private lemma card_filter_double_add_one_pred_eq {k n : ℕ} (hk : 1 ≤ k) :
    #{m : Fin (k - 1) | 2 * m.1 + 1 = n} = if n % 2 = 1 ∧ n + 1 < 2 * k then 1 else 0 := by
  split_ifs with hcond
  · rw [Finset.card_eq_one]
    refine ⟨⟨n / 2, by omega⟩, Finset.ext fun m ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _; omega

private lemma card_filter_double_add_two_pred_eq {k n : ℕ} :
    #{m : Fin (k - 1) | 2 * m.1 + 2 = n} =
      if n % 2 = 0 ∧ 0 < n ∧ n ≤ 2 * (k - 1) then 1 else 0 := by
  split_ifs with hcond
  · rw [Finset.card_eq_one]
    refine ⟨⟨(n - 2) / 2, by omega⟩, Finset.ext fun m ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _; omega

/-- Every vertex of `pantsChainGraph k hk` has `valence + numMarkings = 3`. -/
private lemma valence_add_numMarkings_pantsChainGraph (k : ℕ) (hk : 1 ≤ k) (v : Fin (2 * k)) :
    (pantsChainGraph k hk).valence v + (pantsChainGraph k hk).numMarkings v = 3 := by
  have hv := v.2
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hval : (pantsChainGraph k hk).valence v =
      2 * #{m : Fin k | 2 * m.1 = v.1} + 2 * #{m : Fin k | 2 * m.1 + 1 = v.1} +
        #{m : Fin (k - 1) | 2 * m.1 + 1 = v.1} + #{m : Fin (k - 1) | 2 * m.1 + 2 = v.1} := by
    rw [valence_eq_sum]
    change (∑ e : (Fin k × Fin 2) ⊕ Fin (k - 1),
      #{i : Fin 2 | (match e with
        | .inl (m, _) =>
          if i = 0 then (⟨2 * m.1, by omega⟩ : Fin (2 * k)) else ⟨2 * m.1 + 1, by omega⟩
        | .inr m =>
          if i = 0 then (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * k)) else ⟨2 * m.1 + 2, by omega⟩) =
        v}) = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hL : (∑ m : Fin k, ∑ _ : Fin 2, #{i : Fin 2 |
        (if i = 0 then (⟨2 * m.1, by omega⟩ : Fin (2 * k)) else ⟨2 * m.1 + 1, by omega⟩) = v}) =
        2 * #{m : Fin k | 2 * m.1 = v.1} + 2 * #{m : Fin k | 2 * m.1 + 1 = v.1} := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Finset.card_filter, Fin.sum_univ_two, ↓reduceIte, h10]
      simp only [Fin.ext_iff, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hR : (∑ m : Fin (k - 1), #{i : Fin 2 |
        (if i = 0 then (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * k)) else ⟨2 * m.1 + 2, by omega⟩) =
          v}) =
        #{m : Fin (k - 1) | 2 * m.1 + 1 = v.1} + #{m : Fin (k - 1) | 2 * m.1 + 2 = v.1} := by
      simp only [Finset.card_filter, Fin.sum_univ_two, ↓reduceIte, h10]
      simp only [Fin.ext_iff, Finset.sum_add_distrib]
    rw [hL, hR]; omega
  have hmark : (pantsChainGraph k hk).numMarkings v =
      (if v.1 = 0 then 1 else 0) + (if v.1 = 2 * k - 1 then 1 else 0) := by
    rw [numMarkings_def]
    change #{i : Fin 2 |
      (if i = 0 then (⟨0, by omega⟩ : Fin (2 * k)) else ⟨2 * k - 1, by omega⟩) = v} = _
    rw [Finset.card_filter, Fin.sum_univ_two]
    simp only [↓reduceIte, h10, Fin.ext_iff]
    by_cases hv0 : v.1 = 0 <;> by_cases hvk : v.1 = 2 * k - 1 <;> simp [hv0, hvk, eq_comm]
  rw [hval, card_filter_double_eq hv, card_filter_double_add_one_eq hv,
    card_filter_double_add_one_pred_eq hk, card_filter_double_add_two_pred_eq, hmark]
  split_ifs <;> omega

/-- Every vertex of `pantsChainGraph k hk` has component type `(0, 3)`. -/
@[simp] theorem componentType_pantsChainGraph (k : ℕ) (hk : 1 ≤ k) (v : Fin (2 * k)) :
    (pantsChainGraph k hk).componentType v = (0, 3) := by
  rw [componentType_def, valence_add_numMarkings_pantsChainGraph k hk v]

/-- `pantsChainGraph k hk` is stable for every `1 ≤ k`. -/
theorem isStable_pantsChainGraph (k : ℕ) (hk : 1 ≤ k) :
    (pantsChainGraph k hk).IsStable := by
  rw [isStable_iff_forall_componentType]
  intro v; rw [componentType_pantsChainGraph]; omega

/-- Multiset of component types of `pantsChainGraph k hk` is `2 * k` copies of `(0, 3)`. -/
theorem map_componentType_pantsChainGraph (k : ℕ) (hk : 1 ≤ k) :
    Finset.univ.val.map (pantsChainGraph k hk).componentType =
      Multiset.replicate (2 * k) (0, 3) := by
  have hmap : Finset.univ.val.map (pantsChainGraph k hk).componentType =
      Finset.univ.val.map (fun _ : Fin (2 * k) ↦ (0, 3)) :=
    Multiset.map_congr rfl fun v _ ↦ componentType_pantsChainGraph k hk v
  rw [hmap, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- Self-clutching of a `2`-marked dual graph `G` into an unmarked dual graph by gluing marking `0`
to marking `1`. -/
abbrev closeTwoMarked (G : DualGraph.{u} (Fin 2)) : DualGraph.{u} Empty :=
  (G.reindex (Equiv.emptySum Empty (Fin 2))).selfClutch

/-- Edge count of `closeTwoMarked G` is `Fintype.card G.Edge + 1`. -/
theorem card_edge_closeTwoMarked (G : DualGraph.{u} (Fin 2)) :
    Fintype.card (closeTwoMarked G).Edge = Fintype.card G.Edge + 1 :=
  (G.reindex (Equiv.emptySum Empty (Fin 2))).card_edge_selfClutch

/-- Arithmetic genus of `closeTwoMarked G` is `G.arithmeticGenus + 1`. -/
theorem arithmeticGenus_closeTwoMarked (G : DualGraph.{u} (Fin 2)) :
    (closeTwoMarked G).arithmeticGenus = G.arithmeticGenus + 1 := by
  rw [arithmeticGenus_selfClutch, arithmeticGenus_reindex]

/-- `closeTwoMarked G` preserves `componentType` at every vertex. -/
theorem componentType_closeTwoMarked (G : DualGraph.{u} (Fin 2)) (v : G.Vertex) :
    (closeTwoMarked G).componentType v = G.componentType v := by
  rw [componentType_selfClutch, componentType_reindex_equiv]

/-- Multiset of component types is preserved by `closeTwoMarked`. -/
theorem map_componentType_closeTwoMarked (G : DualGraph.{u} (Fin 2)) :
    Finset.univ.val.map (closeTwoMarked G).componentType = Finset.univ.val.map G.componentType :=
  Multiset.map_congr rfl fun v _ ↦ componentType_closeTwoMarked G v

/-- `closeTwoMarked G` is stable if and only if `G` is stable. -/
theorem isStable_closeTwoMarked_iff (G : DualGraph.{u} (Fin 2)) :
    (closeTwoMarked G).IsStable ↔ G.IsStable := by
  rw [isStable_selfClutch_iff, isStable_reindex_equiv_iff]

/-- Chain-gluing of two `2`-marked dual graphs `G₁` and `G₂`: clutches `G₁`'s marking `1` to `G₂`'s
marking `0`, leaving `G₁`'s marking `0` as marking `0` and `G₂`'s marking `1` as marking `1`. -/
abbrev chainJoinTwoMarked (G₁ : DualGraph.{u₁} (Fin 2)) (G₂ : DualGraph.{u₂} (Fin 2)) :
    DualGraph.{max u₁ u₂} (Fin 2) :=
  ((G₁.reindex ⇑({
      toFun := fun | none => 1 | some () => 0
      invFun := fun | 0 => some () | 1 => none
      left_inv := fun x ↦ by rcases x with _ | ⟨⟩ <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl } : Option Unit ≃ Fin 2)).clutch
    (G₂.reindex ⇑({
      toFun := fun | none => 0 | some () => 1
      invFun := fun | 0 => none | 1 => some ()
      left_inv := fun x ↦ by rcases x with _ | ⟨⟩ <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl } : Option Unit ≃ Fin 2))).reindex
    ⇑({
      toFun := fun | 0 => .inl () | 1 => .inr ()
      invFun := fun | .inl () => 0 | .inr () => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> rfl } : Fin 2 ≃ Unit ⊕ Unit)

/-- Edge count of `chainJoinTwoMarked G₁ G₂` is
`Fintype.card G₁.Edge + Fintype.card G₂.Edge + 1`. -/
theorem card_edge_chainJoinTwoMarked (G₁ : DualGraph.{u₁} (Fin 2))
    (G₂ : DualGraph.{u₂} (Fin 2)) :
    Fintype.card (chainJoinTwoMarked G₁ G₂).Edge =
      Fintype.card G₁.Edge + Fintype.card G₂.Edge + 1 :=
  card_edge_clutch _ _

/-- Arithmetic genus of `chainJoinTwoMarked G₁ G₂` is
`G₁.arithmeticGenus + G₂.arithmeticGenus`. -/
theorem arithmeticGenus_chainJoinTwoMarked (G₁ : DualGraph.{u₁} (Fin 2))
    (G₂ : DualGraph.{u₂} (Fin 2)) :
    (chainJoinTwoMarked G₁ G₂).arithmeticGenus = G₁.arithmeticGenus + G₂.arithmeticGenus := by
  rw [arithmeticGenus_reindex, arithmeticGenus_clutch, arithmeticGenus_reindex,
    arithmeticGenus_reindex]

/-- `chainJoinTwoMarked` preserves `componentType` on vertices of `G₁`. -/
theorem componentType_chainJoinTwoMarked_inl (G₁ : DualGraph.{u₁} (Fin 2))
    (G₂ : DualGraph.{u₂} (Fin 2)) (v : G₁.Vertex) :
    (chainJoinTwoMarked G₁ G₂).componentType (.inl v) = G₁.componentType v := by
  rw [componentType_reindex_equiv, componentType_clutch_inl, componentType_reindex_equiv]

/-- `chainJoinTwoMarked` preserves `componentType` on vertices of `G₂`. -/
theorem componentType_chainJoinTwoMarked_inr (G₁ : DualGraph.{u₁} (Fin 2))
    (G₂ : DualGraph.{u₂} (Fin 2)) (v : G₂.Vertex) :
    (chainJoinTwoMarked G₁ G₂).componentType (.inr v) = G₂.componentType v := by
  rw [componentType_reindex_equiv, componentType_clutch_inr, componentType_reindex_equiv]

/-- Multiset of component types of `chainJoinTwoMarked G₁ G₂` is the sum of factor multisets. -/
theorem map_componentType_chainJoinTwoMarked (G₁ : DualGraph.{u₁} (Fin 2))
    (G₂ : DualGraph.{u₂} (Fin 2)) :
    Finset.univ.val.map (chainJoinTwoMarked G₁ G₂).componentType =
      Finset.univ.val.map G₁.componentType + Finset.univ.val.map G₂.componentType := by
  have h1 : Finset.univ.val.map (chainJoinTwoMarked G₁ G₂).componentType =
      Finset.univ.val.map (Sum.elim G₁.componentType G₂.componentType) := by
    refine Multiset.map_congr rfl fun v _ ↦ ?_
    rcases v with v | v
    · exact componentType_chainJoinTwoMarked_inl G₁ G₂ v
    · exact componentType_chainJoinTwoMarked_inr G₁ G₂ v
  have hdisj : Disjoint (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ :
      Finset (G₁.Vertex ⊕ G₂.Vertex)) (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, hb⟩ := hy; cases hb
  have huniv : (Finset.univ : Finset (G₁.Vertex ⊕ G₂.Vertex)) =
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) hdisj := by
    ext x; rcases x with x | x <;> simp
  rw [h1, huniv, Finset.disjUnion_val, Multiset.map_add, Finset.map_val, Finset.map_val,
    Multiset.map_map, Multiset.map_map]
  rfl

/-- `chainJoinTwoMarked G₁ G₂` is stable if and only if both `G₁` and `G₂` are stable. -/
theorem isStable_chainJoinTwoMarked_iff (G₁ : DualGraph.{u₁} (Fin 2))
    (G₂ : DualGraph.{u₂} (Fin 2)) :
    (chainJoinTwoMarked G₁ G₂).IsStable ↔ G₁.IsStable ∧ G₂.IsStable := by
  rw [isStable_reindex_equiv_iff, isStable_clutch_iff, isStable_reindex_equiv_iff,
    isStable_reindex_equiv_iff]

/-- Ring-gluing of two `2`-marked dual graphs `G₁` and `G₂` into an unmarked dual graph: chain-glues
`G₁` and `G₂` and self-clutches the remaining two outer markings. -/
abbrev ringJoinTwoMarked (G₁ : DualGraph.{u₁} (Fin 2)) (G₂ : DualGraph.{u₂} (Fin 2)) :
    DualGraph.{max u₁ u₂} Empty :=
  closeTwoMarked (chainJoinTwoMarked G₁ G₂)

/-- Edge count of `ringJoinTwoMarked G₁ G₂` is
`Fintype.card G₁.Edge + Fintype.card G₂.Edge + 2`. -/
theorem card_edge_ringJoinTwoMarked (G₁ : DualGraph.{u₁} (Fin 2))
    (G₂ : DualGraph.{u₂} (Fin 2)) :
    Fintype.card (ringJoinTwoMarked G₁ G₂).Edge =
      Fintype.card G₁.Edge + Fintype.card G₂.Edge + 2 := by
  rw [card_edge_closeTwoMarked, card_edge_chainJoinTwoMarked]

/-- Arithmetic genus of `ringJoinTwoMarked G₁ G₂` is
`G₁.arithmeticGenus + G₂.arithmeticGenus + 1`. -/
theorem arithmeticGenus_ringJoinTwoMarked (G₁ : DualGraph.{u₁} (Fin 2))
    (G₂ : DualGraph.{u₂} (Fin 2)) :
    (ringJoinTwoMarked G₁ G₂).arithmeticGenus = G₁.arithmeticGenus + G₂.arithmeticGenus + 1 := by
  rw [arithmeticGenus_closeTwoMarked, arithmeticGenus_chainJoinTwoMarked]

/-- `ringJoinTwoMarked` preserves `componentType` on vertices of `G₁`. -/
theorem componentType_ringJoinTwoMarked_inl (G₁ : DualGraph.{u₁} (Fin 2))
    (G₂ : DualGraph.{u₂} (Fin 2)) (v : G₁.Vertex) :
    (ringJoinTwoMarked G₁ G₂).componentType (.inl v) = G₁.componentType v := by
  rw [componentType_closeTwoMarked, componentType_chainJoinTwoMarked_inl]

/-- `ringJoinTwoMarked` preserves `componentType` on vertices of `G₂`. -/
theorem componentType_ringJoinTwoMarked_inr (G₁ : DualGraph.{u₁} (Fin 2))
    (G₂ : DualGraph.{u₂} (Fin 2)) (v : G₂.Vertex) :
    (ringJoinTwoMarked G₁ G₂).componentType (.inr v) = G₂.componentType v := by
  rw [componentType_closeTwoMarked, componentType_chainJoinTwoMarked_inr]

/-- Multiset of component types of `ringJoinTwoMarked G₁ G₂` is the sum of factor multisets. -/
theorem map_componentType_ringJoinTwoMarked (G₁ : DualGraph.{u₁} (Fin 2))
    (G₂ : DualGraph.{u₂} (Fin 2)) :
    Finset.univ.val.map (ringJoinTwoMarked G₁ G₂).componentType =
      Finset.univ.val.map G₁.componentType + Finset.univ.val.map G₂.componentType := by
  rw [map_componentType_closeTwoMarked, map_componentType_chainJoinTwoMarked]

/-- `ringJoinTwoMarked G₁ G₂` is stable if and only if both `G₁` and `G₂` are stable. -/
theorem isStable_ringJoinTwoMarked_iff (G₁ : DualGraph.{u₁} (Fin 2))
    (G₂ : DualGraph.{u₂} (Fin 2)) :
    (ringJoinTwoMarked G₁ G₂).IsStable ↔ G₁.IsStable ∧ G₂.IsStable := by
  rw [isStable_closeTwoMarked_iff, isStable_chainJoinTwoMarked_iff]

/-- Boundary stratum dimension of `closeTwoMarked G` equals `G.stratumDim` when `G` is stable. -/
theorem stratumDim_closeTwoMarked {G : DualGraph.{u} (Fin 2)} (hG : G.IsStable) :
    (closeTwoMarked G).stratumDim = G.stratumDim := by
  rw [stratumDim_selfClutch ((isStable_reindex_equiv_iff G _).mpr hG), stratumDim_reindex_equiv]

/-- Boundary stratum dimension of `chainJoinTwoMarked G₁ G₂` adds the dimensions of stable
factors `G₁` and `G₂`. -/
theorem stratumDim_chainJoinTwoMarked {G₁ : DualGraph.{u₁} (Fin 2)} {G₂ : DualGraph.{u₂} (Fin 2)}
    (h₁ : G₁.IsStable) (h₂ : G₂.IsStable) :
    (chainJoinTwoMarked G₁ G₂).stratumDim = G₁.stratumDim + G₂.stratumDim := by
  rw [stratumDim_reindex_equiv,
    stratumDim_clutch ((isStable_reindex_equiv_iff G₁ _).mpr h₁)
      ((isStable_reindex_equiv_iff G₂ _).mpr h₂),
    stratumDim_reindex_equiv, stratumDim_reindex_equiv]

/-- Boundary stratum dimension of `ringJoinTwoMarked G₁ G₂` adds the dimensions of stable factors
`G₁` and `G₂`. -/
theorem stratumDim_ringJoinTwoMarked {G₁ : DualGraph.{u₁} (Fin 2)} {G₂ : DualGraph.{u₂} (Fin 2)}
    (h₁ : G₁.IsStable) (h₂ : G₂.IsStable) :
    (ringJoinTwoMarked G₁ G₂).stratumDim = G₁.stratumDim + G₂.stratumDim := by
  rw [stratumDim_closeTwoMarked ((isStable_chainJoinTwoMarked_iff G₁ G₂).mpr ⟨h₁, h₂⟩),
    stratumDim_chainJoinTwoMarked h₁ h₂]

/-- `pantsChainGraph k hk` has boundary stratum dimension `0`. -/
@[simp] theorem stratumDim_pantsChainGraph (k : ℕ) (hk : 1 ≤ k) :
    (pantsChainGraph k hk).stratumDim = 0 := by
  have hstab := isStable_pantsChainGraph k hk
  rw [hstab.stratumDim_eq, arithmeticGenus_pantsChainGraph, card_edge_pantsChainGraph k hk,
    Fintype.card_fin]
  omega

/-- `pantsChainGraph k hk` is maximally degenerate (`IsMaximalDegenerate`). -/
theorem isMaximalDegenerate_pantsChainGraph (k : ℕ) (hk : 1 ≤ k) :
    (pantsChainGraph k hk).IsMaximalDegenerate :=
  isMaximalDegenerate_iff.mpr ⟨isStable_pantsChainGraph k hk, stratumDim_pantsChainGraph k hk⟩

/-- `closeTwoMarked (pantsChainGraph k hk)` is an unmarked maximally degenerate genus-`(k + 1)`
dual graph. -/
theorem isMaximalDegenerate_closeTwoMarked_pantsChainGraph (k : ℕ) (hk : 1 ≤ k) :
    (closeTwoMarked (pantsChainGraph k hk)).IsMaximalDegenerate :=
  isMaximalDegenerate_iff.mpr
    ⟨(isStable_closeTwoMarked_iff _).mpr (isStable_pantsChainGraph k hk),
     by rw [stratumDim_closeTwoMarked (isStable_pantsChainGraph k hk),
       stratumDim_pantsChainGraph k hk]⟩

end BuildingBlocks

/-! ### 3. Boundary-stratum realization theorems -/

section Realizations

/-- Realization of any mixed pair-of-pants `(0, 3)` and one-handle `(1, 2)` boundary stratum in
genus `g ≥ 2` whenever `i + 2 * j = 2 * g - 2`. -/
theorem hasBoundaryStratum_pants_and_oneHandles {g i j : ℕ} (hg : 2 ≤ g)
    (hdeg : i + 2 * j = 2 * g - 2) :
    HasBoundaryStratum g (Multiset.replicate i (0, 3) + Multiset.replicate j (1, 2)) := by
  have hi_even : i % 2 = 0 := by omega
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, i = 2 * k := ⟨i / 2, by omega⟩
  subst hk_eq
  by_cases hk0 : k = 0
  · subst hk0
    have hj : 1 ≤ j := by omega
    refine ⟨closeTwoMarked (oneHandleChainGraph j hj), ?_, ?_, ?_, ?_⟩
    · exact (isStable_closeTwoMarked_iff _).mpr (isStable_oneHandleChainGraph j hj)
    · rw [arithmeticGenus_closeTwoMarked, arithmeticGenus_oneHandleChainGraph]; omega
    · rw [card_edge_closeTwoMarked]; omega
    · rw [map_componentType_closeTwoMarked, map_componentType_oneHandleChainGraph]
      simp
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨closeTwoMarked (pantsChainGraph k hk), ?_, ?_, ?_, ?_⟩
      · exact (isStable_closeTwoMarked_iff _).mpr (isStable_pantsChainGraph k hk)
      · rw [arithmeticGenus_closeTwoMarked, arithmeticGenus_pantsChainGraph]; omega
      · rw [card_edge_closeTwoMarked]; omega
      · rw [map_componentType_closeTwoMarked, map_componentType_pantsChainGraph]
        simp
    · have hj : 1 ≤ j := Nat.pos_of_ne_zero hj0
      refine ⟨ringJoinTwoMarked (pantsChainGraph k hk) (oneHandleChainGraph j hj), ?_, ?_, ?_, ?_⟩
      · exact (isStable_ringJoinTwoMarked_iff _ _).mpr
          ⟨isStable_pantsChainGraph k hk, isStable_oneHandleChainGraph j hj⟩
      · rw [arithmeticGenus_ringJoinTwoMarked, arithmeticGenus_pantsChainGraph,
          arithmeticGenus_oneHandleChainGraph]; omega
      · rw [card_edge_ringJoinTwoMarked]; omega
      · rw [map_componentType_ringJoinTwoMarked, map_componentType_pantsChainGraph,
          map_componentType_oneHandleChainGraph]

/-- Realization of a genus-`g` (`2 ≤ g`) boundary stratum consisting of `i` pairs of pants `(0, 3)`,
`j` one-handles `(1, 2)`, and one prescribed component `(g₁, 2)` with `1 ≤ g₁`, `1 ≤ i + j`, and
`i + 2 * j + 2 * g₁ = 2 * g - 2`. -/
theorem hasBoundaryStratum_pants_oneHandles_and_tail {g g₁ i j : ℕ} (hg : 2 ≤ g)
    (hg₁ : 1 ≤ g₁) (hij : 1 ≤ i + j) (hdeg : i + 2 * j + 2 * g₁ = 2 * g - 2) :
    HasBoundaryStratum g
      (Multiset.replicate i (0, 3) + Multiset.replicate j (1, 2) + {(g₁, 2)}) := by
  have hi_even : i % 2 = 0 := by omega
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, i = 2 * k := ⟨i / 2, by omega⟩
  subst hk_eq
  have hTstab : (singleVertexGraph g₁ 2).IsStable :=
    isStable_singleVertexGraph_iff.mpr (by omega)
  have hTmap : Finset.univ.val.map (singleVertexGraph g₁ 2).componentType = {(g₁, 2)} := by
    have h1 : Finset.univ.val.map (singleVertexGraph g₁ 2).componentType =
        Finset.univ.val.map (fun _ : Fin 1 ↦ (g₁, 2)) :=
      Multiset.map_congr rfl fun v _ ↦ componentType_singleVertexGraph g₁ 2 v
    rw [h1, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
    simp
  by_cases hk0 : k = 0
  · subst hk0
    have hj : 1 ≤ j := by omega
    refine ⟨ringJoinTwoMarked (oneHandleChainGraph j hj) (singleVertexGraph g₁ 2),
      ?_, ?_, ?_, ?_⟩
    · exact (isStable_ringJoinTwoMarked_iff _ _).mpr
        ⟨isStable_oneHandleChainGraph j hj, hTstab⟩
    · rw [arithmeticGenus_ringJoinTwoMarked, arithmeticGenus_oneHandleChainGraph,
        arithmeticGenus_singleVertexGraph]; omega
    · rw [card_edge_ringJoinTwoMarked]; omega
    · rw [map_componentType_ringJoinTwoMarked, map_componentType_oneHandleChainGraph, hTmap]
      simp
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨ringJoinTwoMarked (pantsChainGraph k hk) (singleVertexGraph g₁ 2),
        ?_, ?_, ?_, ?_⟩
      · exact (isStable_ringJoinTwoMarked_iff _ _).mpr
          ⟨isStable_pantsChainGraph k hk, hTstab⟩
      · rw [arithmeticGenus_ringJoinTwoMarked, arithmeticGenus_pantsChainGraph,
          arithmeticGenus_singleVertexGraph]; omega
      · rw [card_edge_ringJoinTwoMarked]; omega
      · rw [map_componentType_ringJoinTwoMarked, map_componentType_pantsChainGraph, hTmap]
        simp
    · have hj : 1 ≤ j := Nat.pos_of_ne_zero hj0
      refine ⟨ringJoinTwoMarked (chainJoinTwoMarked (pantsChainGraph k hk)
        (oneHandleChainGraph j hj)) (singleVertexGraph g₁ 2), ?_, ?_, ?_, ?_⟩
      · rw [isStable_ringJoinTwoMarked_iff, isStable_chainJoinTwoMarked_iff]
        exact ⟨⟨isStable_pantsChainGraph k hk, isStable_oneHandleChainGraph j hj⟩, hTstab⟩
      · rw [arithmeticGenus_ringJoinTwoMarked, arithmeticGenus_chainJoinTwoMarked,
          arithmeticGenus_pantsChainGraph, arithmeticGenus_oneHandleChainGraph,
          arithmeticGenus_singleVertexGraph]; omega
      · rw [card_edge_ringJoinTwoMarked]; omega
      · rw [map_componentType_ringJoinTwoMarked, map_componentType_chainJoinTwoMarked,
          map_componentType_pantsChainGraph, map_componentType_oneHandleChainGraph, hTmap]

/-- For every `2 ≤ g` and every component count `η` with `g - 1 ≤ η ≤ 2 * g - 2`, there exist
`i, j : ℕ` with `i + j = η` and `i + 2 * j = 2 * g - 2` realizing a boundary stratum of `i` pairs
of pants `(0, 3)` and `j` one-handles `(1, 2)` in genus `g`. -/
theorem exists_pants_oneHandle_stratum {g η : ℕ} (hg : 2 ≤ g) (hη_lo : g - 1 ≤ η)
    (hη_hi : η ≤ 2 * g - 2) :
    ∃ i j : ℕ, i + j = η ∧ i + 2 * j = 2 * g - 2 ∧
      HasBoundaryStratum g (Multiset.replicate i (0, 3) + Multiset.replicate j (1, 2)) := by
  refine ⟨2 * η - (2 * g - 2), 2 * g - 2 - η, by omega, by omega, ?_⟩
  exact hasBoundaryStratum_pants_and_oneHandles hg (by omega)

/-- For every `3 ≤ g` and every component count `η` with `2 ≤ η ≤ g`, there exist `g₁, i, j : ℕ`
with `g - 2 ≤ 2 * g₁`, `1 ≤ g₁`, `i + j + 1 = η`, and `i + 2 * j + 2 * g₁ = 2 * g - 2` realizing
a boundary stratum of `i` pairs of pants `(0, 3)`, `j` one-handles `(1, 2)`, and one large-genus
component `(g₁, 2)` in genus `g`. -/
theorem exists_pants_oneHandle_largeGenus_stratum {g η : ℕ} (hg : 3 ≤ g) (hη_lo : 2 ≤ η)
    (hη_hi : η ≤ g) :
    ∃ g₁ i j : ℕ, g - 2 ≤ 2 * g₁ ∧ 1 ≤ g₁ ∧ i + j + 1 = η ∧
      i + 2 * j + 2 * g₁ = 2 * g - 2 ∧
      HasBoundaryStratum g
        (Multiset.replicate i (0, 3) + Multiset.replicate j (1, 2) + {(g₁, 2)}) := by
  by_cases hlow : 2 * η ≤ g + 2
  · refine ⟨g - η, 0, η - 1, by omega, by omega, by omega, by omega, ?_⟩
    exact hasBoundaryStratum_pants_oneHandles_and_tail (by omega) (by omega) (by omega) (by omega)
  · by_cases hodd : η % 2 = 1
    · refine ⟨g - (1 + η) / 2, η - 1, 0, by omega, by omega, by omega, by omega, ?_⟩
      exact hasBoundaryStratum_pants_oneHandles_and_tail (by omega) (by omega) (by omega) (by omega)
    · refine ⟨g - 1 - η / 2, η - 2, 1, by omega, by omega, by omega, by omega, ?_⟩
      exact hasBoundaryStratum_pants_oneHandles_and_tail (by omega) (by omega) (by omega) (by omega)

/-- For every `2 ≤ g`, the maximally degenerate pair-of-pants stratum of `2 * g - 2` copies of
`(0, 3)` is realized in genus `g`. -/
theorem hasBoundaryStratum_maximalDegenerate {g : ℕ} (hg : 2 ≤ g) :
    HasBoundaryStratum g (Multiset.replicate (2 * g - 2) (0, 3)) := by
  simpa using hasBoundaryStratum_pants_and_oneHandles (g := g) (i := 2 * g - 2) (j := 0) hg
    (by omega)

/-- For every `2 ≤ g`, the boundary stratum of `2 * g - 4` pairs of pants `(0, 3)` and one
one-handle `(1, 2)` is realized in genus `g` (reducing to `{(1, 2)}` when `g = 2`). -/
theorem hasBoundaryStratum_pants_and_single_oneHandle {g : ℕ} (hg : 2 ≤ g) :
    HasBoundaryStratum g (Multiset.replicate (2 * g - 4) (0, 3) + {(1, 2)}) := by
  simpa using hasBoundaryStratum_pants_and_oneHandles (g := g) (i := 2 * g - 4) (j := 1) hg
    (by omega)

end Realizations

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: in genus `2`, the maximal degeneration into two pairs of pants
`Multiset.replicate 2 (0, 3)` is a realizable boundary stratum (witnessed by the `[Nontrivial]`
two-vertex graph `closeTwoMarked (pantsChainGraph 1 _)`). -/
theorem hasBoundaryStratum_two_pants : HasBoundaryStratum 2 (Multiset.replicate 2 (0, 3)) :=
  hasBoundaryStratum_maximalDegenerate (by omega)

/-- Non-vacuity witness: in genus `2`, the single-component one-handle stratum `{(1, 2)}` is a
realizable boundary stratum. -/
theorem hasBoundaryStratum_two_oneHandle : HasBoundaryStratum 2 {(1, 2)} := by
  simpa using hasBoundaryStratum_pants_and_single_oneHandle (g := 2) (by omega)

/-- Sharpness witness: no boundary stratum exists in genus `1` for `(0, 3)`, matching the lower
bound `2 ≤ g` of `two_le_of_hasBoundaryStratum`. -/
theorem not_hasBoundaryStratum_one_pants : ¬ HasBoundaryStratum 1 {(0, 3)} :=
  fun h ↦ absurd (two_le_of_hasBoundaryStratum h) (by decide)

/-- Sharpness witness: no genus-`2` boundary stratum can contain an unstable component `(0, 2)`,
matching `forall_stable_of_hasBoundaryStratum`. -/
theorem not_hasBoundaryStratum_two_unstable : ¬ HasBoundaryStratum 2 {(0, 2)} := by
  intro h
  have hst := forall_stable_of_hasBoundaryStratum h (0, 2) (Multiset.mem_singleton_self _)
  omega

end Witnesses

end TauCeti.DualGraph
