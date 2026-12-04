/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.OneComplex.Basic

import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.WithTopology

/-!
# Topological Properties of the 1-Complex of a Simple Graph

This module establishes the topological structure of `SimpleGraph.OneComplex G` for an arbitrary
simple graph `G : SimpleGraph V` with zero topological assumptions on `V`:

1. **Quotient topology criteria**: a subset of `G.OneComplex` is open (or closed) iff its preimage
   under every `G.edgeMap e` is open (or closed) in `unitInterval`, and a map out of
   `G.OneComplex` is continuous iff its composition with every `G.edgeMap e` is continuous.
2. **Separation axioms**: `G.OneComplex` is always a $T_4$ (normal Hausdorff) space, proved by
   extending closed-set values across each edge via Urysohn's lemma on `unitInterval`.
3. **Subspace embeddings and open edges**: `Set.range G.vertexMap` is closed and discrete,
   `G.vertexMap` (on `WithTopology V ⊥`) and `G.edgeMap e` are closed embeddings,
   `G.topologicalEdge e ≃ₜ unitInterval`, and `G.innerEdge e ≃ₜ Set.Ioo (0 : unitInterval) 1` is
   open and locally compact.
4. **Open stars and neighborhood bases**: `G.vertexStar v` and `G.halfOpenStar v r` are open,
   `closure (G.vertexStar v)` and `frontier (G.vertexStar v)` are computed explicitly, and
   `G.halfOpenStar v` forms an open neighborhood basis of `G.vertexMap v`.
5. **Subcomplexes and walk subcomplexes**: induced subcomplexes `G.subcomplex W` are closed,
   compact for finite `W`, preserve intersections, and are connected iff `G.induce W` is connected;
   walk subcomplexes `G.walkSubcomplex p` are connected.
6. **Global and local compactness and first-countability**: `CompactSpace G.OneComplex ↔ Finite V`,
   `LocallyCompactSpace G.OneComplex ↔ ∀ v : V, (G.neighborSet v).Finite`, and `G.OneComplex`
   fails to have a countably generated neighborhood filter at any vertex of infinite degree.

## Main declarations

- `SimpleGraph.isOpen_iff_forall_edgeMap`, `SimpleGraph.isClosed_iff_forall_edgeMap`,
  `SimpleGraph.continuous_iff_forall_edgeMap`: weak-topology criteria on `G.OneComplex`.
- `SimpleGraph.instT2SpaceOneComplex`, `SimpleGraph.instNormalSpaceOneComplex`,
  `SimpleGraph.instT4SpaceOneComplex`: Hausdorff, normal, and $T_4$ instances on `G.OneComplex`.
- `SimpleGraph.isClosed_range_vertexMap`, `SimpleGraph.discreteTopology_range_vertexMap`,
  `SimpleGraph.isClosedEmbedding_vertexMap`, `SimpleGraph.isClosedEmbedding_edgeMap`,
  `SimpleGraph.topologicalEdgeHomeomorph`, `SimpleGraph.isOpen_innerEdge`,
  `SimpleGraph.innerEdgeHomeomorph`, `SimpleGraph.weaklyLocallyCompactSpace_innerEdge`,
  `SimpleGraph.isOpen_innerEdges`, `SimpleGraph.isOpen_innerEdgeSet`: vertex and edge embeddings.
- `SimpleGraph.isOpen_vertexStar`, `SimpleGraph.closure_vertexStar`,
  `SimpleGraph.closure_vertexStar_of_nonempty`, `SimpleGraph.frontier_vertexStar`,
  `SimpleGraph.isOpen_halfOpenStar`, `SimpleGraph.nhds_basis_halfOpenStar`: open stars and
  neighborhood basis at vertices.
- `SimpleGraph.isClosed_subcomplex`, `SimpleGraph.isCompact_subcomplex_of_finite`,
  `SimpleGraph.subcomplex_inter`, `SimpleGraph.isConnected_subcomplex`,
  `SimpleGraph.isConnected_subcomplex_of_connected_induce`,
  `SimpleGraph.isConnected_walkSubcomplex`,
  `SimpleGraph.walkSubcomplex_subset_compl_innerEdges_singleton`: subcomplexes and walks.
- `SimpleGraph.compactSpace_oneComplex_iff_finite`,
  `SimpleGraph.locallyCompactSpace_oneComplex_iff_locallyFinite`,
  `SimpleGraph.not_firstCountableTopology_at_vertexMap_of_infinite_neighborSet`: compactness,
  local compactness, and non-first-countability characterizations.
-/

@[expose] public section

namespace SimpleGraph

noncomputable section

universe u

variable {V : Type u} (G : SimpleGraph V)

/-! ### 1. Quotient Topology Criteria -/

/-- A subset `s` of `G.OneComplex` is open if and only if its preimage under `G.edgeMap e` is open
in `unitInterval` for every edge `e`. -/
theorem isOpen_iff_forall_edgeMap {s : Set G.OneComplex} :
    IsOpen s ↔ ∀ e : G.edgeSet, IsOpen (G.edgeMap e ⁻¹' s) := by
  rw [← (G.isQuotientMap_mkWith G.defaultOrientation).isOpen_preimage, isOpen_sum_iff,
    isOpen_sigma_iff]
  exact ⟨fun h e ↦ h.2 e, fun h ↦ ⟨isOpen_discrete _, h⟩⟩

/-- A subset `s` of `G.OneComplex` is closed if and only if its preimage under `G.edgeMap e` is
closed in `unitInterval` for every edge `e`. -/
theorem isClosed_iff_forall_edgeMap {s : Set G.OneComplex} :
    IsClosed s ↔ ∀ e : G.edgeSet, IsClosed (G.edgeMap e ⁻¹' s) := by
  simp only [← isOpen_compl_iff, G.isOpen_iff_forall_edgeMap, Set.preimage_compl]

/-- A map `f : G.OneComplex → α` into a topological space is continuous if and only if `f ∘
G.edgeMap e` is continuous on `unitInterval` for every edge `e`. -/
theorem continuous_iff_forall_edgeMap {α : Type*} [TopologicalSpace α] {f : G.OneComplex → α} :
    Continuous f ↔ ∀ e : G.edgeSet, Continuous (f ∘ G.edgeMap e) := by
  rw [(G.isQuotientMap_mkWith G.defaultOrientation).continuous_iff, continuous_sum_dom,
    continuous_sigma_iff]
  exact ⟨fun h e ↦ h.2 e, fun h ↦ ⟨continuous_of_discreteTopology, h⟩⟩

/-- Alternative edge-wise openness criterion with respect to an arbitrary orientation `orient`. -/
theorem isOpen_iff_forall_orientParam {s : Set G.OneComplex} (orient : G.EdgeOrientation) :
    IsOpen s ↔
      ∀ e : G.edgeSet, IsOpen ((fun t ↦ G.edgeMap e
        (G.orientParam orient G.defaultOrientation e t)) ⁻¹' s) := by
  rw [G.isOpen_iff_forall_edgeMap]
  refine ⟨fun h e ↦ (h e).preimage (G.continuous_orientParam orient G.defaultOrientation e),
    fun h e ↦ ?_⟩
  convert (h e).preimage (G.continuous_orientParam G.defaultOrientation orient e) using 1
  ext t; simp

/-! ### 2. Separation Axioms ($T_1$, $T_2$, Normal, $T_4$) -/

private theorem preimage_edgeMap_singleton (e : G.edgeSet) (x : G.OneComplex) :
    IsClosed (G.edgeMap e ⁻¹' {x}) :=
  have hsub : (G.edgeMap e ⁻¹' {x}).Subsingleton := fun _ ht₁ _ ht₂ ↦
    G.injective_edgeMap e (ht₁.trans ht₂.symm)
  hsub.finite.isClosed

/-- Every singleton in `G.OneComplex` is closed. -/
instance instT1SpaceOneComplex : T1Space G.OneComplex where
  t1 x := G.isClosed_iff_forall_edgeMap.mpr fun e ↦ G.preimage_edgeMap_singleton e x

/-- Given two disjoint closed sets `A, B ⊆ G.OneComplex`, there exists a continuous function
`f : G.OneComplex → unitInterval` equal to `0` on `A` and `1` on `B`. -/
theorem exists_continuous_zero_one_oneComplex {A B : Set G.OneComplex}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ f : G.OneComplex → unitInterval,
      Continuous f ∧ (∀ x ∈ A, f x = 0) ∧ (∀ x ∈ B, f x = 1) := by
  classical
  let fV (v : V) : unitInterval := if G.vertexMap v ∈ B then 1 else 0
  have hfV_A : ∀ v, G.vertexMap v ∈ A → fV v = 0 := fun v hv ↦ by
    have : G.vertexMap v ∉ B := Set.disjoint_left.mp hAB hv
    simp [fV, this]
  have hfV_B : ∀ v, G.vertexMap v ∈ B → fV v = 1 := fun v hv ↦ by simp [fV, hv]
  have hex : ∀ e : G.edgeSet, ∃ g : C(unitInterval, ℝ),
      Set.EqOn g 0 (G.edgeMap e ⁻¹' A ∪
        {t | (t = 0 ∧ fV (G.defaultOrientation.src e) = 0) ∨
             (t = 1 ∧ fV (G.defaultOrientation.dst e) = 0)}) ∧
      Set.EqOn g 1 (G.edgeMap e ⁻¹' B ∪
        {t | (t = 0 ∧ fV (G.defaultOrientation.src e) = 1) ∨
             (t = 1 ∧ fV (G.defaultOrientation.dst e) = 1)}) ∧
      ∀ t, g t ∈ Set.Icc (0 : ℝ) 1 := by
    intro e
    let Z₀ : Set unitInterval := G.edgeMap e ⁻¹' A ∪
      {t | (t = 0 ∧ fV (G.defaultOrientation.src e) = 0) ∨
           (t = 1 ∧ fV (G.defaultOrientation.dst e) = 0)}
    let Z₁ : Set unitInterval := G.edgeMap e ⁻¹' B ∪
      {t | (t = 0 ∧ fV (G.defaultOrientation.src e) = 1) ∨
           (t = 1 ∧ fV (G.defaultOrientation.dst e) = 1)}
    have hfin₀ : ({t : unitInterval | (t = 0 ∧ fV (G.defaultOrientation.src e) = 0) ∨
        (t = 1 ∧ fV (G.defaultOrientation.dst e) = 0)}).Finite :=
      (({0, 1} : Set unitInterval).toFinite).subset (by rintro t (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp)
    have hfin₁ : ({t : unitInterval | (t = 0 ∧ fV (G.defaultOrientation.src e) = 1) ∨
        (t = 1 ∧ fV (G.defaultOrientation.dst e) = 1)}).Finite :=
      (({0, 1} : Set unitInterval).toFinite).subset (by rintro t (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp)
    have hZ₀ : IsClosed Z₀ := (G.isClosed_iff_forall_edgeMap.mp hA e).union hfin₀.isClosed
    have hZ₁ : IsClosed Z₁ := (G.isClosed_iff_forall_edgeMap.mp hB e).union hfin₁.isClosed
    have hdisj : Disjoint Z₀ Z₁ := by
      rw [Set.disjoint_left]
      rintro t (htA | (⟨rfl, h0⟩ | ⟨rfl, h1⟩)) (htB | (⟨ht0, h0'⟩ | ⟨ht1, h1'⟩))
      · exact Set.disjoint_left.mp hAB htA htB
      · subst ht0
        have htA' : G.vertexMap (G.defaultOrientation.src e) ∈ A := G.edgeMap_zero e ▸ htA
        exact zero_ne_one ((hfV_A _ htA').symm.trans h0')
      · subst ht1
        have htA' : G.vertexMap (G.defaultOrientation.dst e) ∈ A := G.edgeMap_one e ▸ htA
        exact zero_ne_one ((hfV_A _ htA').symm.trans h1')
      · have htB' : G.vertexMap (G.defaultOrientation.src e) ∈ B := G.edgeMap_zero e ▸ htB
        exact zero_ne_one (h0.symm.trans (hfV_B _ htB'))
      · exact zero_ne_one (h0.symm.trans h0')
      · exact zero_ne_one ht1
      · have htB' : G.vertexMap (G.defaultOrientation.dst e) ∈ B := G.edgeMap_one e ▸ htB
        exact zero_ne_one (h1.symm.trans (hfV_B _ htB'))
      · exact one_ne_zero ht0
      · exact zero_ne_one (h1.symm.trans h1')
    exact exists_continuous_zero_one_of_isClosed hZ₀ hZ₁ hdisj
  let fE (e : G.edgeSet) (t : unitInterval) : unitInterval :=
    ⟨(hex e).choose t, (hex e).choose_spec.2.2 t⟩
  have hfE_cont : ∀ e, Continuous (fE e) := fun e ↦ ((hex e).choose.continuous).subtype_mk _
  have hfE_zero : ∀ e, fE e 0 = fV (G.defaultOrientation.src e) := by
    intro e; ext
    by_cases hb : G.vertexMap (G.defaultOrientation.src e) ∈ B
    · have h1 : fV (G.defaultOrientation.src e) = 1 := by simp [fV, hb]
      rw [h1]; exact (hex e).choose_spec.2.1 (Or.inr (Or.inl ⟨rfl, h1⟩))
    · have h0 : fV (G.defaultOrientation.src e) = 0 := by simp [fV, hb]
      rw [h0]; exact (hex e).choose_spec.1 (Or.inr (Or.inl ⟨rfl, h0⟩))
  have hfE_one : ∀ e, fE e 1 = fV (G.defaultOrientation.dst e) := by
    intro e; ext
    by_cases hb : G.vertexMap (G.defaultOrientation.dst e) ∈ B
    · have h1 : fV (G.defaultOrientation.dst e) = 1 := by simp [fV, hb]
      rw [h1]; exact (hex e).choose_spec.2.1 (Or.inr (Or.inr ⟨rfl, h1⟩))
    · have h0 : fV (G.defaultOrientation.dst e) = 0 := by simp [fV, hb]
      rw [h0]; exact (hex e).choose_spec.1 (Or.inr (Or.inr ⟨rfl, h0⟩))
  refine ⟨G.descend fV fE hfE_zero hfE_one,
    G.continuous_descend fV fE hfE_zero hfE_one hfE_cont, ?_, ?_⟩
  · intro x hx
    induction x using G.oneComplex_ind with
    | hv v => simp [hfV_A v hx]
    | he e t _ => ext; exact (hex e).choose_spec.1 (Or.inl hx)
  · intro x hx
    induction x using G.oneComplex_ind with
    | hv v => simp [hfV_B v hx]
    | he e t _ => ext; exact (hex e).choose_spec.2.1 (Or.inl hx)

/-- `G.OneComplex` is a normal topological space. -/
instance instNormalSpaceOneComplex : NormalSpace G.OneComplex where
  normal A B hA hB hAB := by
    obtain ⟨f, hf, hA0, hB1⟩ := G.exists_continuous_zero_one_oneComplex hA hB hAB
    let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have half_lt : (0 : unitInterval) < mid := Subtype.coe_lt_coe.mp (by dsimp [mid]; norm_num)
    have lt_half : mid < (1 : unitInterval) := Subtype.coe_lt_coe.mp (by dsimp [mid]; norm_num)
    refine ⟨f ⁻¹' Set.Iio mid, f ⁻¹' Set.Ioi mid, isOpen_Iio.preimage hf, isOpen_Ioi.preimage hf,
      fun x hx ↦ ?_, fun x hx ↦ ?_, Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ lt_asymm hx₁ hx₂⟩
    · simp only [Set.mem_preimage, Set.mem_Iio, hA0 x hx]; exact half_lt
    · simp only [Set.mem_preimage, Set.mem_Ioi, hB1 x hx]; exact lt_half

/-- `G.OneComplex` is a $T_4$ space. -/
instance instT4SpaceOneComplex : T4Space G.OneComplex := inferInstance

/-- `G.OneComplex` is a Hausdorff ($T_2$) space. -/
instance instT2SpaceOneComplex : T2Space G.OneComplex := inferInstance

/-! ### 3. Subspace Embeddings and Open Edges -/

/-- Any subset of `Set.range G.vertexMap` is closed in `G.OneComplex`. -/
theorem isClosed_image_vertexMap (W : Set V) : IsClosed (G.vertexMap '' W) := by
  rw [G.isClosed_iff_forall_edgeMap]
  intro e
  refine (({0, 1} : Set unitInterval).toFinite.subset fun t ht ↦ ?_).isClosed
  rcases ht with ⟨v, _, hv⟩
  simpa using G.edgeMap_mem_iff.mp ⟨v, hv⟩

/-- The vertex set `Set.range G.vertexMap` is closed in `G.OneComplex`. -/
theorem isClosed_range_vertexMap : IsClosed (Set.range G.vertexMap) := by
  simpa using G.isClosed_image_vertexMap Set.univ

/-- The vertex subspace `Set.range G.vertexMap` carries the discrete topology. -/
theorem discreteTopology_range_vertexMap : DiscreteTopology (Set.range G.vertexMap) := by
  rw [discreteTopology_iff_forall_isClosed]
  intro S
  have hclosed : IsClosed ((Subtype.val : Set.range G.vertexMap → G.OneComplex) '' S) := by
    have hsub : (Subtype.val '' S : Set G.OneComplex) =
        G.vertexMap '' (G.vertexMap ⁻¹' (Subtype.val '' S)) := by
      refine (Set.image_preimage_eq_iff.mpr ?_).symm
      rintro _ ⟨⟨_, v, rfl⟩, _, rfl⟩
      exact ⟨v, rfl⟩
    rw [hsub]
    exact G.isClosed_image_vertexMap _
  rw [← Set.preimage_image_eq S Subtype.val_injective]
  exact hclosed.preimage continuous_subtype_val

instance instDiscreteTopologyRangeVertexMap : DiscreteTopology (Set.range G.vertexMap) :=
  G.discreteTopology_range_vertexMap

/-- Viewed on the discrete copy `WithTopology V ⊥`, the vertex inclusion into `G.OneComplex` is a
closed topological embedding. -/
theorem isClosedEmbedding_vertexMap :
    Topology.IsClosedEmbedding (fun v : WithTopology V ⊥ ↦ G.vertexMap v.ofTopology) := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_of_discreteTopology
    (G.injective_vertexMap.comp (WithTopology.ofTopology_injective ⊥)) fun s _ ↦ ?_
  change IsClosed ((G.vertexMap ∘ WithTopology.ofTopology) '' s)
  rw [Set.image_comp]
  exact G.isClosed_image_vertexMap _

/-- For every edge `e`, `G.edgeMap e : unitInterval → G.OneComplex` is a closed embedding. -/
theorem isClosedEmbedding_edgeMap (e : G.edgeSet) :
    Topology.IsClosedEmbedding (G.edgeMap e) :=
  (G.continuous_edgeMap e).isClosedEmbedding (G.injective_edgeMap e)

/-- Canonical homeomorphism `unitInterval ≃ₜ G.topologicalEdge e` onto a topological edge. -/
def topologicalEdgeHomeomorph (e : G.edgeSet) : unitInterval ≃ₜ G.topologicalEdge e :=
  (G.isClosedEmbedding_edgeMap e).isEmbedding.toHomeomorph

@[simp] theorem topologicalEdgeHomeomorph_apply (e : G.edgeSet) (t : unitInterval) :
    ((G.topologicalEdgeHomeomorph e t : G.topologicalEdge e) : G.OneComplex) = G.edgeMap e t := rfl

@[simp] theorem topologicalEdgeHomeomorph_symm_apply (e : G.edgeSet) (t : unitInterval) :
    (G.topologicalEdgeHomeomorph e).symm ⟨G.edgeMap e t, G.edgeMap_mem_topologicalEdge e t⟩ = t :=
  (G.isClosedEmbedding_edgeMap e).isEmbedding.toHomeomorph_symm_apply t

theorem isCompact_topologicalEdge (e : G.edgeSet) : IsCompact (G.topologicalEdge e) :=
  isCompact_range (G.continuous_edgeMap e)

theorem isClosed_topologicalEdge (e : G.edgeSet) : IsClosed (G.topologicalEdge e) :=
  (G.isCompact_topologicalEdge e).isClosed

theorem isConnected_topologicalEdge (e : G.edgeSet) : IsConnected (G.topologicalEdge e) :=
  isConnected_range (G.continuous_edgeMap e)

/-- Every inner edge `G.innerEdge e` is open in `G.OneComplex`. -/
theorem isOpen_innerEdge (e : G.edgeSet) : IsOpen (G.innerEdge e) := by
  rw [G.isOpen_iff_forall_edgeMap]
  intro e'
  by_cases h : e' = e
  · subst h
    have hpre : G.edgeMap e' ⁻¹' G.innerEdge e' = Set.Ioo 0 1 := by ext t; simp
    rw [hpre]; exact isOpen_Ioo
  · have hpre : G.edgeMap e' ⁻¹' G.innerEdge e = ∅ := by ext t; simp [h]
    rw [hpre]; exact isOpen_empty

/-- Canonical homeomorphism `Set.Ioo (0 : unitInterval) 1 ≃ₜ G.innerEdge e`. -/
def innerEdgeHomeomorph (e : G.edgeSet) : Set.Ioo (0 : unitInterval) 1 ≃ₜ G.innerEdge e :=
  (G.isClosedEmbedding_edgeMap e).isEmbedding.homeomorphImage (Set.Ioo 0 1)

@[simp] theorem innerEdgeHomeomorph_apply (e : G.edgeSet) (t : Set.Ioo (0 : unitInterval) 1) :
    ((G.innerEdgeHomeomorph e t : G.innerEdge e) : G.OneComplex) = G.edgeMap e t.1 := rfl

@[simp] theorem innerEdgeHomeomorph_symm_apply (e : G.edgeSet) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    (G.innerEdgeHomeomorph e).symm ⟨G.edgeMap e t, G.edgeMap_mem_innerEdge_iff.mpr ⟨rfl, ht⟩⟩ =
      ⟨t, ht⟩ := by
  apply (G.innerEdgeHomeomorph e).injective
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- Each open inner edge `G.innerEdge e` is weakly locally compact (and locally compact). -/
theorem weaklyLocallyCompactSpace_innerEdge (e : G.edgeSet) :
    WeaklyLocallyCompactSpace (G.innerEdge e) := by
  have : LocallyCompactSpace (Set.Ioo (0 : unitInterval) 1) := isOpen_Ioo.locallyCompactSpace
  have : LocallyCompactSpace (G.innerEdge e) :=
    (G.innerEdgeHomeomorph e).locallyCompactSpace_iff.mp this
  infer_instance

instance instWeaklyLocallyCompactSpaceInnerEdge (e : G.edgeSet) :
    WeaklyLocallyCompactSpace (G.innerEdge e) :=
  G.weaklyLocallyCompactSpace_innerEdge e

/-- For any edge subset `F ⊆ G.edgeSet`, the union `G.innerEdges F` is open in `G.OneComplex`. -/
theorem isOpen_innerEdges (F : Set G.edgeSet) : IsOpen (G.innerEdges F) :=
  isOpen_biUnion fun e _ ↦ G.isOpen_innerEdge e

/-- The set `G.innerEdgeSet` of all inner edge points is open in `G.OneComplex`. -/
theorem isOpen_innerEdgeSet : IsOpen G.innerEdgeSet :=
  G.isOpen_innerEdges Set.univ

/-! ### 4. Open Stars and Neighborhood Basis at Vertices -/

/-- The open star `G.vertexStar v = {v} ∪ E̊(v)` is open in `G.OneComplex`. -/
theorem isOpen_vertexStar (v : V) : IsOpen (G.vertexStar v) := by
  rw [G.isOpen_iff_forall_orientParam (G.orientAt v)]
  intro e
  by_cases hv : v ∈ e.1
  · have hpre : (fun t ↦ G.edgeMap e (G.orientParam (G.orientAt v) G.defaultOrientation e t)) ⁻¹'
        G.vertexStar v = Set.Iio 1 := by
      ext t
      change G.edgeMapFrom v ⟨e, hv⟩ t ∈ G.vertexStar v ↔ t < 1
      by_cases h0 : t = 0
      · subst h0; simp [zero_lt_one]
      · by_cases h1 : t = 1
        · subst h1
          simp only [edgeMapFrom_one, vertexMap_mem_vertexStar_iff, lt_self_iff_false, iff_false]
          intro heq
          have hmem : G.Adj v (Sym2.Mem.other hv) := by
            rw [← G.mem_edgeSet, Sym2.other_spec hv]; exact e.2
          exact hmem.ne heq.symm
        · have htIoo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
            ⟨unitInterval.pos_iff_ne_zero.mpr h0, unitInterval.lt_one_iff_ne_one.mpr h1⟩
          change G.edgeMap e (G.orientParam (G.orientAt v) G.defaultOrientation e t) ∈
            G.vertexStar v ↔ t < 1
          simp only [edgeMap_mem_vertexStar_iff, hv,
            G.orientParam_mem_Ioo (G.orientAt v) G.defaultOrientation e htIoo, and_self, or_true,
            htIoo.2]
    rw [hpre]; exact isOpen_Iio
  · have hpre : (fun t ↦ G.edgeMap e (G.orientParam (G.orientAt v) G.defaultOrientation e t)) ⁻¹'
        G.vertexStar v = ∅ := by
      ext t
      simp only [Set.mem_preimage, edgeMap_mem_vertexStar_iff, hv, false_and, or_false,
        Set.mem_empty_iff_false, iff_false, not_or, not_and]
      exact ⟨fun _ hsrc ↦ hv (hsrc ▸ G.defaultOrientation.src_mem e),
        fun _ hdst ↦ hv (hdst ▸ G.defaultOrientation.dst_mem e)⟩
    rw [hpre]; exact isOpen_empty

theorem closure_innerEdge (e : G.edgeSet) : closure (G.innerEdge e) = G.topologicalEdge e := by
  have hd : Dense (Set.Ioo (0 : unitInterval) 1) := by
    intro t
    rw [mem_closure_iff]
    intro U hU htU
    rcases isOpen_induced_iff.mp hU with ⟨W, hW, rfl⟩
    rcases Metric.isOpen_iff.mp hW t.1 htU with ⟨ε, hε, hball⟩
    let s : ℝ := if (t : ℝ) ≤ 1 / 2 then t.1 + min (ε / 2) (1 / 4) else t.1 - min (ε / 2) (1 / 4)
    have hpos : 0 < min (ε / 2) (1 / 4) := by positivity
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := by
      have := t.2.1; have := t.2.2
      dsimp only [s]; split_ifs <;> constructor <;>
        linarith [min_le_left (ε / 2) (1 / 4), min_le_right (ε / 2) (1 / 4)]
    have hsball : s ∈ W := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have hle : min (ε / 2) (1 / 4) < ε :=
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      dsimp only [s]
      split_ifs
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith)
    exact ⟨⟨s, le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩, hsball,
      ⟨Subtype.coe_lt_coe.mp hsIoo.1, Subtype.coe_lt_coe.mp hsIoo.2⟩⟩
  rw [innerEdge_def, (G.isClosedEmbedding_edgeMap e).closure_image_eq, hd.closure_eq,
    Set.image_univ, topologicalEdge_def]

/-- Explicit formula for the closure of the open star `G.vertexStar v`: `{v}` union all incident
topological edges. -/
theorem closure_vertexStar (v : V) :
    closure (G.vertexStar v) =
      {G.vertexMap v} ∪ ⋃ e ∈ G.incidentEdges v, G.topologicalEdge e := by
  apply Set.Subset.antisymm
  · have hclosed : IsClosed ({G.vertexMap v} ∪ ⋃ e ∈ G.incidentEdges v, G.topologicalEdge e) := by
      rw [G.isClosed_iff_forall_edgeMap]
      intro e
      by_cases hv : v ∈ e.1
      · have hpre : G.edgeMap e ⁻¹'
            ({G.vertexMap v} ∪ ⋃ e' ∈ G.incidentEdges v, G.topologicalEdge e') = Set.univ :=
          Set.eq_univ_of_forall fun t ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨e, hv, ⟨t, rfl⟩⟩)
        rw [hpre]; exact isClosed_univ
      · have hpre : G.edgeMap e ⁻¹'
            ({G.vertexMap v} ∪ ⋃ e' ∈ G.incidentEdges v, G.topologicalEdge e') ⊆ {0, 1} := by
          rintro t (htv | hte)
          · simpa using G.edgeMap_mem_iff.mp ⟨v, htv.symm⟩
          · simp only [Set.mem_iUnion] at hte
            rcases hte with ⟨e', he', ⟨s, hs⟩⟩
            by_cases h0 : t = 0
            · exact Or.inl h0
            · by_cases h1 : t = 1
              · exact Or.inr h1
              · have htIoo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
                  ⟨unitInterval.pos_iff_ne_zero.mpr h0, unitInterval.lt_one_iff_ne_one.mpr h1⟩
                have heq : e' = e := (G.edgeMap_mem_innerEdge_iff.mp ⟨t, htIoo, hs.symm⟩).1
                exact absurd (heq ▸ he') hv
        exact (({0, 1} : Set unitInterval).toFinite.subset hpre).isClosed
    refine closure_minimal ?_ hclosed
    rintro x (rfl | hx)
    · exact Or.inl rfl
    · simp only [innerEdges_def, Set.mem_iUnion] at hx
      rcases hx with ⟨e, he, hx⟩
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, G.innerEdge_subset_topologicalEdge e hx⟩)
  · rintro x (rfl | hx)
    · exact subset_closure (Or.inl rfl)
    · simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨e, he, hx⟩
      rw [← G.closure_innerEdge e] at hx
      exact closure_mono (fun y hy ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, hy⟩)) hx

/-- When `v` has at least one incident edge, `closure (G.vertexStar v)` equals the union of its
incident topological edges. -/
theorem closure_vertexStar_of_nonempty {v : V} (hv : (G.incidentEdges v).Nonempty) :
    closure (G.vertexStar v) = ⋃ e ∈ G.incidentEdges v, G.topologicalEdge e := by
  rw [G.closure_vertexStar]
  rcases hv with ⟨e, he⟩
  exact Set.union_eq_right.mpr
    (Set.singleton_subset_iff.mpr (Set.mem_iUnion₂.mpr ⟨e, he,
      G.vertexMap_mem_topologicalEdge_iff.mpr he⟩))

/-- The topological frontier of `G.vertexStar v` is the image of `G.neighborSet v`. -/
theorem frontier_vertexStar (v : V) :
    frontier (G.vertexStar v) = G.vertexMap '' G.neighborSet v := by
  rw [(G.isOpen_vertexStar v).frontier_eq, G.closure_vertexStar]
  ext x
  induction x using G.oneComplex_ind with
  | hv w =>
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, vertexMap_inj, Set.mem_iUnion,
      vertexMap_mem_topologicalEdge_iff, vertexMap_mem_vertexStar_iff, Set.mem_image,
      mem_neighborSet]
    constructor
    · rintro ⟨rfl | ⟨e, hv, hw⟩, hne⟩
      · exact absurd rfl hne
      · refine ⟨w, ?_, rfl⟩
        rcases G.defaultOrientation.mem_iff.mp hv with rfl | rfl <;>
          rcases G.defaultOrientation.mem_iff.mp hw with rfl | rfl
        · exact absurd rfl hne
        · exact G.defaultOrientation.adj_src_dst e
        · exact (G.defaultOrientation.adj_src_dst e).symm
        · exact absurd rfl hne
    · rintro ⟨u, huv, rfl⟩
      exact ⟨Or.inr ⟨⟨s(v, u), G.mem_edgeSet.mpr huv⟩, Sym2.mem_mk_left v u,
        Sym2.mem_mk_right v u⟩, huv.ne.symm⟩
  | he e t ht =>
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
      edgeMap_mem_vertexStar_iff, Set.mem_image]
    constructor
    · rintro ⟨h1 | ⟨e', he', ⟨s, hs⟩⟩, hnot⟩
      · rcases G.edgeMap_mem_iff.mp ⟨v, h1.symm⟩ with rfl | rfl
        · exact absurd ht.1 (lt_irrefl _)
        · exact absurd ht.2 (lt_irrefl _)
      · have heq : e' = e := (G.edgeMap_mem_innerEdge_iff.mp ⟨t, ht, hs.symm⟩).1
        exact absurd (Or.inr (Or.inr ⟨heq ▸ he', ht⟩)) hnot
    · rintro ⟨u, _, hu⟩
      rcases G.edgeMap_mem_iff.mp ⟨u, hu⟩ with rfl | rfl
      · exact absurd ht.1 (lt_irrefl _)
      · exact absurd ht.2 (lt_irrefl _)

/-- Every half-open star `G.halfOpenStar v r` is open in `G.OneComplex`. -/
theorem isOpen_halfOpenStar (v : V) (r : G.incidentEdges v → Set.Ioo (0 : unitInterval) 1) :
    IsOpen (G.halfOpenStar v r) := by
  rw [G.isOpen_iff_forall_orientParam (G.orientAt v)]
  intro e
  by_cases hv : v ∈ e.1
  · have hpre : (fun t ↦ G.edgeMap e (G.orientParam (G.orientAt v) G.defaultOrientation e t)) ⁻¹'
        G.halfOpenStar v r = Set.Iio (r ⟨e, hv⟩).1 := by
      ext t; exact G.edgeMapFrom_mem_halfOpenStar_iff ⟨e, hv⟩
    rw [hpre]; exact isOpen_Iio
  · have hpre : (fun t ↦ G.edgeMap e (G.orientParam (G.orientAt v) G.defaultOrientation e t)) ⁻¹'
        G.halfOpenStar v r = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro t ht
      rcases G.edgeMap_mem_vertexStar_iff.mp (G.halfOpenStar_subset_vertexStar v r ht) with
        ⟨_, hsrc⟩ | ⟨_, hdst⟩ | ⟨hmem, _⟩
      · exact hv (hsrc ▸ G.defaultOrientation.src_mem e)
      · exact hv (hdst ▸ G.defaultOrientation.dst_mem e)
      · exact hv hmem
    rw [hpre]; exact isOpen_empty

/-- The half-open stars `G.halfOpenStar v r` form an open neighborhood basis of `G.vertexMap v`. -/
theorem nhds_basis_halfOpenStar (v : V) :
    (nhds (G.vertexMap v)).HasBasis
      (fun _ : G.incidentEdges v → Set.Ioo (0 : unitInterval) 1 ↦ True)
      (G.halfOpenStar v) := by
  rw [Filter.hasBasis_iff]
  intro U
  constructor
  · intro hU
    rcases mem_nhds_iff.mp hU with ⟨O, hOU, hOopen, hvO⟩
    have hex : ∀ e : G.incidentEdges v,
        ∃ r : Set.Ioo (0 : unitInterval) 1, G.edgeMapFrom v e '' Set.Iio r.1 ⊆ O := by
      intro e
      have hpre : IsOpen (G.edgeMapFrom v e ⁻¹' O) := hOopen.preimage (G.continuous_edgeMapFrom v e)
      have h0 : (0 : unitInterval) ∈ G.edgeMapFrom v e ⁻¹' O := by simpa using hvO
      rcases isOpen_induced_iff.mp hpre with ⟨W, hW, hWeq⟩
      have h0W : (0 : ℝ) ∈ W := by
        have : (0 : unitInterval) ∈ Subtype.val ⁻¹' W := hWeq ▸ h0
        exact this
      rcases Metric.isOpen_iff.mp hW 0 h0W with ⟨ε, hε, hball⟩
      let δ : unitInterval := ⟨min (ε / 2) (1 / 2), by positivity,
        le_trans (min_le_right _ _) (by norm_num)⟩
      have hδ : δ ∈ Set.Ioo (0 : unitInterval) 1 := by
        refine ⟨?_, ?_⟩
        · rw [← Subtype.coe_lt_coe]; dsimp [δ]; positivity
        · rw [← Subtype.coe_lt_coe]; dsimp [δ]
          exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      refine ⟨⟨δ, hδ⟩, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      change t ∈ G.edgeMapFrom v e ⁻¹' O
      rw [← hWeq]
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
      exact lt_of_lt_of_le (Subtype.coe_lt_coe.mpr ht)
        (le_trans (min_le_left _ _) (le_of_lt (half_lt_self hε)))
    refine ⟨fun e ↦ (hex e).choose, trivial, Set.Subset.trans ?_ hOU⟩
    rintro x (rfl | hx)
    · exact hvO
    · simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨e, hx⟩
      exact (hex e).choose_spec hx
  · rintro ⟨r, -, hrU⟩
    exact Filter.mem_of_superset
      ((G.isOpen_halfOpenStar v r).mem_nhds (G.vertexMap_mem_halfOpenStar_iff.mpr rfl)) hrU

/-! ### 5. Subcomplexes and Walk Subcomplexes -/

/-- Every induced subcomplex `G.subcomplex W` is closed in `G.OneComplex`. -/
theorem isClosed_subcomplex (W : Set V) : IsClosed (G.subcomplex W) := by
  rw [G.isClosed_iff_forall_edgeMap]
  intro e
  by_cases he : ∀ v ∈ e.1, v ∈ W
  · have hpre : G.edgeMap e ⁻¹' G.subcomplex W = Set.univ :=
      Set.eq_univ_of_forall fun t ↦ G.topologicalEdge_subset_subcomplex_iff.mpr he ⟨t, rfl⟩
    rw [hpre]; exact isClosed_univ
  · have hsub : G.edgeMap e ⁻¹' G.subcomplex W ⊆ {0, 1} := by
      intro t ht
      by_cases h0 : t = 0
      · exact Or.inl h0
      · by_cases h1 : t = 1
        · exact Or.inr h1
        · have htIoo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
            ⟨unitInterval.pos_iff_ne_zero.mpr h0, unitInterval.lt_one_iff_ne_one.mpr h1⟩
          exact absurd ((G.edgeMap_mem_subcomplex_of_mem_Ioo_iff htIoo).mp ht) he
    exact (({0, 1} : Set unitInterval).toFinite.subset hsub).isClosed

/-- If `W` is finite, then the induced subcomplex `G.subcomplex W` is compact. -/
theorem isCompact_subcomplex_of_finite {W : Set V} (hW : W.Finite) :
    IsCompact (G.subcomplex W) := by
  have hfinE : {e : G.edgeSet | ∀ v ∈ e.1, v ∈ W}.Finite := by
    let f : {e : G.edgeSet // ∀ v ∈ e.1, v ∈ W} → W × W := fun e ↦
      (⟨G.defaultOrientation.src e.1, e.2 _ (G.defaultOrientation.src_mem e.1)⟩,
       ⟨G.defaultOrientation.dst e.1, e.2 _ (G.defaultOrientation.dst_mem e.1)⟩)
    have hf : Function.Injective f := by
      intro e₁ e₂ h
      have hsrc : G.defaultOrientation.src e₁.1 = G.defaultOrientation.src e₂.1 :=
        congrArg (Subtype.val ∘ Prod.fst) h
      have hdst : G.defaultOrientation.dst e₁.1 = G.defaultOrientation.dst e₂.1 :=
        congrArg (Subtype.val ∘ Prod.snd) h
      ext1; ext1
      rw [← G.defaultOrientation.mk_eq e₁.1, ← G.defaultOrientation.mk_eq e₂.1, hsrc, hdst]
    have : Finite W := hW.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_injective f hf)
  exact (hW.image G.vertexMap).isCompact.union
    (hfinE.isCompact_biUnion fun e _ ↦ G.isCompact_topologicalEdge e)

/-- Subcomplex formation commutes with intersection of vertex sets:
`G[W₁ ∩ W₂] = G[W₁] ∩ G[W₂]`. -/
theorem subcomplex_inter (W₁ W₂ : Set V) :
    G.subcomplex (W₁ ∩ W₂) = G.subcomplex W₁ ∩ G.subcomplex W₂ := by
  ext x
  induction x using G.oneComplex_ind with
  | hv v => simp
  | he e t ht =>
    simp only [Set.mem_inter_iff, G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht]
    exact ⟨fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩,
      fun ⟨h₁, h₂⟩ v hv ↦ ⟨h₁ v hv, h₂ v hv⟩⟩

/-- For every walk `p : G.Walk u v`, the subspace `G.walkSubcomplex p` is connected. -/
theorem isConnected_walkSubcomplex {u v : V} (p : G.Walk u v) :
    IsConnected (G.walkSubcomplex p) := by
  induction p with
  | nil =>
    rw [G.walkSubcomplex_nil]
    exact isConnected_singleton
  | @cons u w v h q ih =>
    rw [G.walkSubcomplex_cons]
    exact IsConnected.union
      ⟨G.vertexMap w, G.vertexMap_mem_topologicalEdge_iff.mpr (Sym2.mem_mk_right u w),
        G.start_mem_walkSubcomplex q⟩
      (G.isConnected_topologicalEdge ⟨s(u, w), G.mem_edgeSet.mpr h⟩) ih

/-- If an edge `e` is not traversed by a walk `p`, then `G.walkSubcomplex p` is disjoint from
`G.innerEdge e` (equivalently, contained in `(G.innerEdges {e})ᶜ`). -/
theorem walkSubcomplex_subset_compl_innerEdges_singleton {u v : V} (p : G.Walk u v)
    {e : G.edgeSet} (he : e.1 ∉ p.edges) :
    G.walkSubcomplex p ⊆ (G.innerEdges {e})ᶜ := by
  intro x hx hex
  induction x using G.oneComplex_ind with
  | hv w => exact G.vertexMap_notMem_innerEdges {e} w hex
  | he e' t ht =>
    rcases G.edgeMap_mem_innerEdges_iff.mp hex with ⟨rfl, _⟩
    exact he ((G.edgeMap_mem_walkSubcomplex_of_mem_Ioo_iff ht).mp hx)

private theorem walkSubcomplex_map_induce_subset {W : Set V} {u v : W}
    (p : (G.induce W).Walk u v) :
    G.walkSubcomplex (p.map (Embedding.induce W).toHom) ⊆ G.subcomplex W := by
  intro w hw
  induction w using G.oneComplex_ind with
  | hv a =>
    have ha := G.vertexMap_mem_walkSubcomplex_iff.mp hw
    rw [Walk.support_map] at ha
    rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
    exact G.vertexMap_mem_subcomplex_iff.mpr b.2
  | he e t ht =>
    have heq := (G.edgeMap_mem_walkSubcomplex_of_mem_Ioo_iff ht).mp hw
    rw [Walk.edges_map] at heq
    rcases List.mem_map.mp heq with ⟨e₀, _, he₀⟩
    refine (G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht).mpr fun a ha ↦ ?_
    rw [← he₀] at ha
    rcases Sym2.mem_map.mp ha with ⟨b, _, rfl⟩
    exact b.2

/-- If the induced subgraph `G.induce W` is connected, then `G.subcomplex W` is connected. -/
theorem isConnected_subcomplex_of_connected_induce {W : Set V} (hW : (G.induce W).Connected) :
    IsConnected (G.subcomplex W) := by
  obtain ⟨⟨v₀, hv₀⟩⟩ := hW.nonempty
  refine ⟨⟨G.vertexMap v₀, G.vertexMap_mem_subcomplex_iff.mpr hv₀⟩,
    isPreconnected_of_forall_pair fun x hx y hy ↦ ?_⟩
  have hconn_to_v₀ : ∀ z ∈ G.subcomplex W, ∃ C ⊆ G.subcomplex W,
      IsConnected C ∧ G.vertexMap v₀ ∈ C ∧ z ∈ C := by
    intro z hz
    induction z using G.oneComplex_ind with
    | hv u =>
      obtain ⟨p⟩ := hW ⟨v₀, hv₀⟩ ⟨u, G.vertexMap_mem_subcomplex_iff.mp hz⟩
      let q := p.map (Embedding.induce W).toHom
      exact ⟨G.walkSubcomplex q, G.walkSubcomplex_map_induce_subset p,
        G.isConnected_walkSubcomplex q, G.start_mem_walkSubcomplex q, G.end_mem_walkSubcomplex q⟩
    | he e t ht =>
      have heW : ∀ u ∈ e.1, u ∈ W := (G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht).mp hz
      let u := G.defaultOrientation.src e
      obtain ⟨p⟩ := hW ⟨v₀, hv₀⟩ ⟨u, heW u (G.defaultOrientation.src_mem e)⟩
      let q := p.map (Embedding.induce W).toHom
      exact ⟨G.walkSubcomplex q ∪ G.topologicalEdge e,
        Set.union_subset (G.walkSubcomplex_map_induce_subset p)
          (G.topologicalEdge_subset_subcomplex_iff.mpr heW),
        IsConnected.union ⟨G.vertexMap u, G.end_mem_walkSubcomplex q,
          G.vertexMap_mem_topologicalEdge_iff.mpr (G.defaultOrientation.src_mem e)⟩
          (G.isConnected_walkSubcomplex q) (G.isConnected_topologicalEdge e),
        Or.inl (G.start_mem_walkSubcomplex q), Or.inr ⟨t, rfl⟩⟩
  obtain ⟨Cx, hCxW, hCx, hvCx, hxCx⟩ := hconn_to_v₀ x hx
  obtain ⟨Cy, hCyW, hCy, hvCy, hyCy⟩ := hconn_to_v₀ y hy
  exact ⟨Cx ∪ Cy, Set.union_subset hCxW hCyW, Or.inl hxCx, Or.inr hyCy,
    (IsConnected.union ⟨G.vertexMap v₀, hvCx, hvCy⟩ hCx hCy).isPreconnected⟩

/-- An induced subcomplex `G.subcomplex W` is connected if and only if `(G.induce W).Connected`. -/
theorem isConnected_subcomplex {W : Set V} :
    IsConnected (G.subcomplex W) ↔ (G.induce W).Connected := by
  refine ⟨fun ⟨⟨x₀, hx₀⟩, hpre⟩ ↦ ?_, G.isConnected_subcomplex_of_connected_induce⟩
  have : Nonempty W := by
    induction x₀ using G.oneComplex_ind with
    | hv v => exact ⟨⟨v, G.vertexMap_mem_subcomplex_iff.mp hx₀⟩⟩
    | he e t ht =>
      exact ⟨⟨G.defaultOrientation.src e,
        (G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht).mp hx₀ _ (G.defaultOrientation.src_mem e)⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_contra hnot
  let R : Set V := {w ∈ W | ∃ hw : w ∈ W, (G.induce W).Reachable u ⟨w, hw⟩}
  let R' : Set V := W \ R
  have hpart : G.subcomplex W ⊆ G.subcomplex R ∪ G.subcomplex R' := by
    intro z hz
    induction z using G.oneComplex_ind with
    | hv w =>
      have hw : w ∈ W := G.vertexMap_mem_subcomplex_iff.mp hz
      by_cases hr : (G.induce W).Reachable u ⟨w, hw⟩
      · exact Or.inl (G.vertexMap_mem_subcomplex_iff.mpr ⟨hw, hw, hr⟩)
      · exact Or.inr (G.vertexMap_mem_subcomplex_iff.mpr ⟨hw, fun ⟨_, _, hr'⟩ ↦ hr hr'⟩)
    | he e t ht =>
      have heW : ∀ w ∈ e.1, w ∈ W := (G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht).mp hz
      let a := G.defaultOrientation.src e
      let b := G.defaultOrientation.dst e
      have ha : a ∈ W := heW a (G.defaultOrientation.src_mem e)
      have hb : b ∈ W := heW b (G.defaultOrientation.dst_mem e)
      have hadj : (G.induce W).Adj ⟨a, ha⟩ ⟨b, hb⟩ := G.defaultOrientation.adj_src_dst e
      by_cases hra : (G.induce W).Reachable u ⟨a, ha⟩
      · refine Or.inl ((G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht).mpr fun w hw ↦ ?_)
        rcases G.defaultOrientation.mem_iff.mp hw with rfl | rfl
        · exact ⟨ha, ha, hra⟩
        · exact ⟨hb, hb, hra.trans hadj.reachable⟩
      · refine Or.inr ((G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht).mpr fun w hw ↦ ?_)
        rcases G.defaultOrientation.mem_iff.mp hw with rfl | rfl
        · exact ⟨ha, fun ⟨_, _, hr'⟩ ↦ hra hr'⟩
        · exact ⟨hb, fun ⟨_, _, hr'⟩ ↦ hra (hr'.trans hadj.symm.reachable)⟩
  have hdisj : Disjoint (G.subcomplex R) (G.subcomplex R') := by
    rw [Set.disjoint_iff_inter_eq_empty, ← G.subcomplex_inter, Set.inter_sdiff_self,
      G.subcomplex_empty]
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed (G.isClosed_subcomplex W)).mp hpre
    (G.subcomplex R) (G.subcomplex R') (G.isClosed_subcomplex R) (G.isClosed_subcomplex R')
    hpart hdisj with hsubR | hsubR'
  · have hvR := G.vertexMap_mem_subcomplex_iff.mp
      (hsubR (G.vertexMap_mem_subcomplex_iff.mpr v.2))
    exact absurd hvR.2.choose_spec hnot
  · have huR' := G.vertexMap_mem_subcomplex_iff.mp
      (hsubR' (G.vertexMap_mem_subcomplex_iff.mpr u.2))
    exact huR'.2 ⟨u.2, u.2, Reachable.refl u⟩

/-! ### 6. Connectedness, Compactness, Local Compactness, and First-Countability -/

/-- `G.OneComplex` is a connected topological space if and only if `G` is connected. -/
theorem connectedSpace_oneComplex_iff : ConnectedSpace G.OneComplex ↔ G.Connected := by
  rw [connectedSpace_iff_univ, ← G.subcomplex_univ, G.isConnected_subcomplex]
  exact G.induceUnivIso.connected_iff

/-- `G.OneComplex` is compact if and only if the vertex type `V` is finite. -/
theorem compactSpace_oneComplex_iff_finite : CompactSpace G.OneComplex ↔ Finite V := by
  constructor
  · intro _
    have hcomp : IsCompact (Set.range G.vertexMap) := G.isClosed_range_vertexMap.isCompact
    have : CompactSpace (Set.range G.vertexMap) := isCompact_iff_compactSpace.mp hcomp
    have : Finite (Set.range G.vertexMap) := finite_of_compact_of_discrete
    exact Finite.of_injective (Set.rangeFactorization G.vertexMap) fun _ _ h ↦
      G.injective_vertexMap (congrArg Subtype.val h)
  · intro _
    rw [← isCompact_univ_iff, ← G.subcomplex_univ]
    exact G.isCompact_subcomplex_of_finite Set.finite_univ

/-- `G.OneComplex` is locally compact if and only if `G` is locally finite (`∀ v, (G.neighborSet
v).Finite`). -/
theorem locallyCompactSpace_oneComplex_iff_locallyFinite :
    LocallyCompactSpace G.OneComplex ↔ ∀ v : V, (G.neighborSet v).Finite := by
  constructor
  · intro _ v
    obtain ⟨K, hKcomp, hvK, _⟩ :=
      exists_compact_subset (G.isOpen_vertexStar v) (G.vertexMap_mem_vertexStar_iff.mpr rfl)
    obtain ⟨r, -, hrK⟩ :=
      (G.nhds_basis_halfOpenStar v).mem_iff.mp (mem_interior_iff_mem_nhds.mp hvK)
    by_contra hinf
    have : Infinite (G.incidentEdges v) := by
      have : Infinite (G.neighborSet v) := Set.Infinite.to_subtype hinf
      exact (G.incidentEdgesEquivNeighborSet v).symm.infinite_iff.mp this
    let midOf (e : G.incidentEdges v) : unitInterval :=
      ⟨(r e).1.1 / 2, by linarith [(r e).1.2.1], by linarith [(r e).1.2.2]⟩
    have hmid_Ioo : ∀ e : G.incidentEdges v, midOf e ∈ Set.Ioo (0 : unitInterval) 1 := fun e ↦ by
      have h0 : (0 : ℝ) < (r e).1 := Subtype.coe_lt_coe.mpr (r e).2.1
      have h1 : ((r e).1 : ℝ) < 1 := Subtype.coe_lt_coe.mpr (r e).2.2
      exact ⟨Subtype.coe_lt_coe.mp (by dsimp [midOf]; linarith),
        Subtype.coe_lt_coe.mp (by dsimp [midOf]; linarith)⟩
    let p : G.incidentEdges v → G.OneComplex := fun e ↦ G.edgeMapFrom v e (midOf e)
    have hpK : Set.range p ⊆ K := by
      rintro _ ⟨e, rfl⟩
      refine hrK ((G.edgeMapFrom_mem_halfOpenStar_iff e).mpr ?_)
      rw [← Subtype.coe_lt_coe]; dsimp [midOf]
      have h0 : (0 : ℝ) < (r e).1 := Subtype.coe_lt_coe.mpr (r e).2.1
      linarith
    have hp_inj : Function.Injective p := by
      intro e₁ e₂ heq
      have hmem : p e₁ ∈ G.innerEdge e₂.1 :=
        ⟨_, G.orientParam_mem_Ioo (G.orientAt v) G.defaultOrientation e₂.1 (hmid_Ioo e₂),
          heq.symm⟩
      exact Subtype.ext (G.edgeMap_mem_innerEdge_iff.mp hmem).1
    have hp_closed : ∀ S : Set (G.incidentEdges v), IsClosed (p '' S) := by
      intro S
      rw [G.isClosed_iff_forall_edgeMap]
      intro e
      classical
      let pt : unitInterval := G.orientParam (G.orientAt v) G.defaultOrientation e
        (if hv : e ∈ G.incidentEdges v then midOf ⟨e, hv⟩ else 0)
      refine (({pt} : Set unitInterval).toFinite.subset ?_).isClosed
      rintro t ⟨e', _, heq⟩
      have hmem : G.edgeMap e t ∈ G.innerEdge e'.1 :=
        ⟨_, G.orientParam_mem_Ioo (G.orientAt v) G.defaultOrientation e'.1 (hmid_Ioo e'), heq⟩
      rcases G.edgeMap_mem_innerEdge_iff.mp hmem with ⟨rfl, _⟩
      have ht := G.injective_edgeMap e'.1 heq.symm
      rw [Set.mem_singleton_iff]
      have hif : (if hv : e'.1 ∈ G.incidentEdges v then midOf ⟨e'.1, hv⟩ else 0) = midOf e' := by
        simp [e'.2]
      exact ht.trans (congrArg _ hif.symm)
    have hKsub_comp : IsCompact (Set.range p) := hKcomp.of_isClosed_subset
      (by simpa using hp_closed Set.univ) hpK
    have hdisc : DiscreteTopology (Set.range p) := by
      rw [discreteTopology_iff_forall_isClosed]
      intro S
      have hclosed : IsClosed ((Subtype.val : Set.range p → G.OneComplex) '' S) := by
        have hsub : (Subtype.val '' S : Set G.OneComplex) = p '' (p ⁻¹' (Subtype.val '' S)) := by
          refine (Set.image_preimage_eq_iff.mpr ?_).symm
          rintro _ ⟨⟨_, e, rfl⟩, _, rfl⟩
          exact ⟨e, rfl⟩
        rw [hsub]; exact hp_closed _
      rw [← Set.preimage_image_eq S Subtype.val_injective]
      exact hclosed.preimage continuous_subtype_val
    have : CompactSpace (Set.range p) := isCompact_iff_compactSpace.mp hKsub_comp
    have : Finite (Set.range p) := finite_of_compact_of_discrete
    have : Finite (G.incidentEdges v) := Finite.of_injective
      (Set.rangeFactorization p) fun _ _ h ↦ hp_inj (congrArg Subtype.val h)
    exact not_finite (G.incidentEdges v)
  · intro hloc
    have : WeaklyLocallyCompactSpace G.OneComplex :=
      ⟨fun x ↦ by
        induction x using G.oneComplex_ind with
        | hv v =>
          have hfinE : (G.incidentEdges v).Finite := by
            have : Finite (G.neighborSet v) := (hloc v).to_subtype
            exact Set.finite_coe_iff.mp ((G.incidentEdgesEquivNeighborSet v).finite_iff.mpr this)
          refine ⟨closure (G.vertexStar v), ?_,
            Filter.mem_of_superset
              ((G.isOpen_vertexStar v).mem_nhds (G.vertexMap_mem_vertexStar_iff.mpr rfl))
              subset_closure⟩
          rw [G.closure_vertexStar]
          exact isCompact_singleton.union
            (hfinE.isCompact_biUnion fun e _ ↦ G.isCompact_topologicalEdge e)
        | he e t ht =>
          exact ⟨G.topologicalEdge e, G.isCompact_topologicalEdge e,
            Filter.mem_of_superset
              ((G.isOpen_innerEdge e).mem_nhds (G.edgeMap_mem_innerEdge_iff.mpr ⟨rfl, ht⟩))
              (G.innerEdge_subset_topologicalEdge e)⟩⟩
    infer_instance

/-- At any vertex `v` of infinite degree (`(G.neighborSet v).Infinite`), the neighborhood filter
`nhds (G.vertexMap v)` in `G.OneComplex` is not countably generated; in particular, `G.OneComplex`
fails to be first-countable at `G.vertexMap v`. -/
theorem not_firstCountableTopology_at_vertexMap_of_infinite_neighborSet {v : V}
    (hv : (G.neighborSet v).Infinite) :
    ¬ (nhds (G.vertexMap v)).IsCountablyGenerated := by
  intro _
  obtain ⟨rSeq, -, hbasis⟩ := (G.nhds_basis_halfOpenStar v).exists_antitone_subbasis
  have : Infinite (G.incidentEdges v) := by
    have : Infinite (G.neighborSet v) := hv.to_subtype
    exact (G.incidentEdgesEquivNeighborSet v).symm.infinite_iff.mp this
  let emb : ℕ ↪ G.incidentEdges v := Infinite.natEmbedding (G.incidentEdges v)
  classical
  let rDiag (e : G.incidentEdges v) : Set.Ioo (0 : unitInterval) 1 :=
    if h : ∃ n : ℕ, emb n = e then
      let n := h.choose
      ⟨⟨(rSeq n e).1.1 / 2, by linarith [(rSeq n e).1.2.1], by linarith [(rSeq n e).1.2.2]⟩,
        by
          have h0 : (0 : ℝ) < (rSeq n e).1 := Subtype.coe_lt_coe.mpr (rSeq n e).2.1
          have h1 : ((rSeq n e).1 : ℝ) < 1 := Subtype.coe_lt_coe.mpr (rSeq n e).2.2
          exact ⟨Subtype.coe_lt_coe.mp (by dsimp; linarith),
            Subtype.coe_lt_coe.mp (by dsimp; linarith)⟩⟩
    else rSeq 0 e
  have hmem : G.halfOpenStar v rDiag ∈ nhds (G.vertexMap v) :=
    (G.nhds_basis_halfOpenStar v).mem_of_mem trivial
  obtain ⟨n, -, hn⟩ := hbasis.toHasBasis.mem_iff.mp hmem
  let e := emb n
  have hex : ∃ m : ℕ, emb m = e := ⟨n, rfl⟩
  have hm_eq : hex.choose = n := emb.injective hex.choose_spec
  have hrad : (rDiag e).1.1 = (rSeq n e).1.1 / 2 := by
    simp only [rDiag, hex, ↓reduceDIte, hm_eq]
  let t : unitInterval := rDiag e
  have ht_lt : t < (rSeq n e).1 := by
    rw [← Subtype.coe_lt_coe]
    have h0 : (0 : ℝ) < (rSeq n e).1 := Subtype.coe_lt_coe.mpr (rSeq n e).2.1
    change (rDiag e).1.1 < (rSeq n e).1.1
    linarith [hrad]
  have hin : G.edgeMapFrom v e t ∈ G.halfOpenStar v (rSeq n) :=
    (G.edgeMapFrom_mem_halfOpenStar_iff e).mpr ht_lt
  have hout : t < (rDiag e).1 := (G.edgeMapFrom_mem_halfOpenStar_iff e).mp (hn hin)
  exact lt_irrefl _ hout

/-- `G.OneComplex` is first-countable if and only if every vertex of `G` has finite degree. -/
theorem firstCountableTopology_oneComplex_iff_locallyFinite :
    FirstCountableTopology G.OneComplex ↔ ∀ v : V, (G.neighborSet v).Finite := by
  constructor
  · intro _ v
    by_contra hinf
    exact G.not_firstCountableTopology_at_vertexMap_of_infinite_neighborSet hinf inferInstance
  · intro hloc
    refine ⟨fun x ↦ ?_⟩
    induction x using G.oneComplex_ind with
    | hv v =>
      have : Finite (G.incidentEdges v) := by
        have : Finite (G.neighborSet v) := (hloc v).to_subtype
        exact (G.incidentEdgesEquivNeighborSet v).finite_iff.mpr this
      let rSeq (n : ℕ) : G.incidentEdges v → Set.Ioo (0 : unitInterval) 1 := fun _ ↦
        ⟨⟨1 / ((n : ℝ) + 2), by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩,
         ⟨Subtype.coe_lt_coe.mp (by dsimp; positivity),
          Subtype.coe_lt_coe.mp (by dsimp; rw [div_lt_iff₀ (by positivity)]; linarith)⟩⟩
      have hbasis : (nhds (G.vertexMap v)).HasBasis (fun _ : ℕ ↦ True)
          (fun n ↦ G.halfOpenStar v (rSeq n)) := by
        refine (G.nhds_basis_halfOpenStar v).to_hasBasis (fun r _ ↦ ?_)
          (fun n _ ↦ ⟨rSeq n, trivial, Set.Subset.rfl⟩)
        cases isEmpty_or_nonempty (G.incidentEdges v) with
        | inl _ =>
          refine ⟨0, trivial, ?_⟩
          rintro y (rfl | hy)
          · exact Or.inl rfl
          · simp only [Set.mem_iUnion] at hy
            exact isEmptyElim hy.choose
        | inr _ =>
          let _ : Fintype (G.incidentEdges v) := Fintype.ofFinite _
          obtain ⟨e₀, _, he₀⟩ := Finset.exists_min_image Finset.univ (fun e ↦ (r e).1.1)
            Finset.univ_nonempty
          have hpos : (0 : ℝ) < (r e₀).1.1 := Subtype.coe_lt_coe.mpr (r e₀).2.1
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (r e₀).1.1)
          refine ⟨n, trivial, ?_⟩
          rintro y (rfl | hy)
          · exact Or.inl rfl
          · simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iio] at hy
            rcases hy with ⟨e, t, ht, rfl⟩
            refine (G.edgeMapFrom_mem_halfOpenStar_iff e).mpr (lt_trans ht ?_)
            rw [← Subtype.coe_lt_coe]
            have hle : (r e₀).1.1 ≤ (r e).1.1 := he₀ e (Finset.mem_univ e)
            have hlt : 1 / ((n : ℝ) + 2) < (r e₀).1.1 := by
              rw [div_lt_iff₀ (by positivity)]
              have : 1 < (n : ℝ) * (r e₀).1.1 := (div_lt_iff₀ hpos).mp hn
              linarith
            exact lt_of_lt_of_le hlt hle
      exact hbasis.isCountablyGenerated
    | he e t ht =>
      have : FirstCountableTopology (G.innerEdge e) :=
        (G.innerEdgeHomeomorph e).symm.isEmbedding.firstCountableTopology
      have hopen : Topology.IsOpenEmbedding (Subtype.val : G.innerEdge e → G.OneComplex) :=
        (G.isOpen_innerEdge e).isOpenEmbedding_subtypeVal
      rw [← hopen.map_nhds_eq ⟨G.edgeMap e t, G.edgeMap_mem_innerEdge_iff.mpr ⟨rfl, ht⟩⟩]
      infer_instance

end

end SimpleGraph
