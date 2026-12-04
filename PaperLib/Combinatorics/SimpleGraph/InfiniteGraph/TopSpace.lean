module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import TauCeti.Topology.JordanCurve.Path

import PaperLib.Topology.Path.ArcConnected

/-!
# The Diestel--Kühn Topological Space $|G|$, Regions, and Topological Spanning Trees

Constructs the Diestel--Kühn topological space $|G|$ (`PaperLib.SimpleGraph.GraphTop G`) with the
standard topology `Top`, proves Hausdorffness and arc properties (T2) and (T3), establishes the
jumping-arc lemma for regions, and defines topological spanning trees.

## Main declarations

* `PaperLib.SimpleGraph.GraphTop`, `PaperLib.SimpleGraph.GraphTop.edgeFst`,
  `PaperLib.SimpleGraph.GraphTop.edgeSnd`, `PaperLib.SimpleGraph.GraphTop.edgeCoord`,
  `PaperLib.SimpleGraph.GraphTop.edgeInterior`, `PaperLib.SimpleGraph.GraphTop.edgeClosed`,
  `PaperLib.SimpleGraph.GraphTop.instNontrivial`.
* `PaperLib.SimpleGraph.GraphTop.instTopologicalSpace`,
  `PaperLib.SimpleGraph.GraphTop.isOpen_iff`, `PaperLib.SimpleGraph.GraphTop.vertexStar`,
  `PaperLib.SimpleGraph.GraphTop.vertexStarUniform`, `PaperLib.SimpleGraph.GraphTop.halfEdge`,
  `PaperLib.SimpleGraph.GraphTop.endNbhd`, `PaperLib.SimpleGraph.GraphTop.isOpen_edgeInterior`,
  `PaperLib.SimpleGraph.GraphTop.isOpen_vertexStar`,
  `PaperLib.SimpleGraph.GraphTop.isOpen_endNbhd`, `PaperLib.SimpleGraph.GraphTop.instT2Space`.
* `PaperLib.SimpleGraph.GraphTop.closure_edgeInterior`, `PaperLib.SimpleGraph.GraphTop.edgePath`,
  `PaperLib.SimpleGraph.GraphTop.injective_edgePath`,
  `PaperLib.SimpleGraph.GraphTop.range_edgePath`,
  `PaperLib.SimpleGraph.GraphTop.arc_edge_traversal`,
  `PaperLib.SimpleGraph.GraphTop.arc_traverse_after_vertex`.
* `PaperLib.SimpleGraph.IsRegion`, `PaperLib.SimpleGraph.regionHat`,
  `PaperLib.SimpleGraph.IsRegion.isOpen_regionHat`,
  `PaperLib.SimpleGraph.IsRegion.closure_regionHat_subset`,
  `PaperLib.SimpleGraph.IsRegion.subset_regionHat_of_isPreconnected`,
  `PaperLib.SimpleGraph.IsRegion.exists_boundary_mem_of_isPreconnected`.
* `PaperLib.SimpleGraph.IsTopologicalSpanningTree`,
  `PaperLib.SimpleGraph.not_isTopologicalSpanningTree_of_forall_exists_circle`,
  `PaperLib.SimpleGraph.isRegion_Ici_one_hasse_nat`,
  `PaperLib.SimpleGraph.not_isRegion_even_completeGraph_nat`,
  `PaperLib.SimpleGraph.isTopologicalSpanningTree_univ_completeGraph_fin2`,
  `PaperLib.SimpleGraph.not_isTopologicalSpanningTree_univ_completeGraph_fin3`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Set Topology
open scoped unitInterval

universe u

/-! ### 1. Carrier, Edge Endpoints, Coordinates, and Edge Sets -/

/-- Underlying point set of the Diestel--Kühn space $|G|$: vertices, edge points, and ends. -/
inductive GraphTop {V : Type u} (G : SimpleGraph V) : Type u
  | vertex (v : V)
  | edgePoint (e : G.edgeSet) (t : Set.Ioo (0 : ℝ) 1)
  | endPt (ω : G.GraphEnd)

namespace GraphTop

section Carrier

variable {V : Type u} {G : SimpleGraph V}

/-- Every graph on a nontrivial vertex type has a nontrivial topological space $|G|$. -/
instance instNontrivial [Nontrivial V] : Nontrivial (GraphTop G) :=
  let ⟨u, v, huv⟩ := exists_pair_ne V
  ⟨⟨.vertex u, .vertex v, fun h ↦ huv (GraphTop.vertex.inj h)⟩⟩

/-- Canonical chosen ordered pair of endpoints representing an undirected edge `e : G.edgeSet`. -/
noncomputable def edgeEndpoints (e : G.edgeSet) : V × V :=
  Classical.choose (Quot.exists_rep e.1)

/-- The first canonical endpoint of an edge `e : G.edgeSet`. -/
noncomputable def edgeFst (e : G.edgeSet) : V := (edgeEndpoints e).1

/-- The second canonical endpoint of an edge `e : G.edgeSet`. -/
noncomputable def edgeSnd (e : G.edgeSet) : V := (edgeEndpoints e).2

/-- The unordered pair `s(edgeFst e, edgeSnd e)` recovers `e.1`. -/
theorem edgeFst_snd_eq (e : G.edgeSet) : s(edgeFst e, edgeSnd e) = e.1 :=
  Classical.choose_spec (Quot.exists_rep e.1)

/-- The two canonical endpoints of an edge are adjacent in $G$. -/
theorem edgeFst_adj_edgeSnd (e : G.edgeSet) : G.Adj (edgeFst e) (edgeSnd e) :=
  G.mem_edgeSet.mp (by rw [edgeFst_snd_eq]; exact e.2)

/-- The two canonical endpoints of an edge are distinct. -/
theorem edgeFst_ne_edgeSnd (e : G.edgeSet) : edgeFst e ≠ edgeSnd e :=
  (edgeFst_adj_edgeSnd e).ne

@[simp] theorem edgeFst_mem (e : G.edgeSet) : edgeFst e ∈ e.1 := by
  rw [← edgeFst_snd_eq e]; exact Sym2.mem_mk_left _ _

@[simp] theorem edgeSnd_mem (e : G.edgeSet) : edgeSnd e ∈ e.1 := by
  rw [← edgeFst_snd_eq e]; exact Sym2.mem_mk_right _ _

/-- Incidence with `e` means coinciding with `edgeFst e` or `edgeSnd e`. -/
theorem mem_edge_iff {e : G.edgeSet} {u : V} : u ∈ e.1 ↔ u = edgeFst e ∨ u = edgeSnd e := by
  rw [← edgeFst_snd_eq e, Sym2.mem_iff]

/-- Equality `e.1 = s(x, y)` in terms of `edgeFst e` and `edgeSnd e`. -/
theorem edge_eq_iff {e : G.edgeSet} {x y : V} :
    e.1 = s(x, y) ↔ (edgeFst e = x ∧ edgeSnd e = y) ∨ (edgeFst e = y ∧ edgeSnd e = x) := by
  rw [← edgeFst_snd_eq e, Sym2.eq_iff]

/-- Distance coordinate along edge `e` measured from endpoint `u`. -/
noncomputable def edgeCoord (e : G.edgeSet) (u : V) (t : Set.Ioo (0 : ℝ) 1) : ℝ := by
  classical exact if u = edgeFst e then (t : ℝ) else 1 - (t : ℝ)

lemma edgeCoord_def (e : G.edgeSet) (u : V) (t : Set.Ioo (0 : ℝ) 1) :
    edgeCoord e u t = by classical exact if u = edgeFst e then (t : ℝ) else 1 - (t : ℝ) := by rfl

@[simp, grind =] lemma edgeCoord_edgeFst (e : G.edgeSet) (t : Set.Ioo (0 : ℝ) 1) :
    edgeCoord e (edgeFst e) t = (t : ℝ) := by classical simp [edgeCoord]

@[simp, grind =] lemma edgeCoord_edgeSnd (e : G.edgeSet) (t : Set.Ioo (0 : ℝ) 1) :
    edgeCoord e (edgeSnd e) t = 1 - (t : ℝ) := by
  classical simp [edgeCoord, (edgeFst_ne_edgeSnd e).symm]

/-- Every edge coordinate of an interior point is strictly positive. -/
theorem edgeCoord_pos (e : G.edgeSet) (u : V) (t : Set.Ioo (0 : ℝ) 1) : 0 < edgeCoord e u t := by
  classical dsimp only [edgeCoord]; split_ifs <;> linarith [t.2.1, t.2.2]

/-- Every edge coordinate of an interior point is strictly less than $1$. -/
theorem edgeCoord_lt_one (e : G.edgeSet) (u : V) (t : Set.Ioo (0 : ℝ) 1) :
    edgeCoord e u t < 1 := by
  classical dsimp only [edgeCoord]; split_ifs <;> linarith [t.2.1, t.2.2]

/-- The edge coordinates from the two distinct endpoints of `e` sum to $1$. -/
theorem edgeCoord_add_eq_one {e : G.edgeSet} {u v : V} (hu : u ∈ e.1) (hv : v ∈ e.1)
    (huv : u ≠ v) (t : Set.Ioo (0 : ℝ) 1) : edgeCoord e u t + edgeCoord e v t = 1 := by
  rcases mem_edge_iff.mp hu with rfl | rfl <;> rcases mem_edge_iff.mp hv with rfl | rfl
  · exact (huv rfl).elim
  · simp
  · simp
  · exact (huv rfl).elim

/-- The coordinate map `edgeCoord e u : (0, 1) → ℝ` is continuous. -/
theorem continuous_edgeCoord (e : G.edgeSet) (u : V) : Continuous (edgeCoord e u) := by
  classical
  by_cases h : u = edgeFst e
  · exact (show edgeCoord e u = fun t : Set.Ioo (0 : ℝ) 1 ↦ (t : ℝ) from
      funext fun t ↦ by rw [h, edgeCoord_edgeFst]) ▸ continuous_subtype_val
  · exact (show edgeCoord e u = fun t : Set.Ioo (0 : ℝ) 1 ↦ 1 - (t : ℝ) from
      funext fun t ↦ by simp [edgeCoord, h]) ▸ continuous_const.sub continuous_subtype_val

/-- The open edge interior $\mathring{e}$ of an edge `e : G.edgeSet` in $|G|$. -/
def edgeInterior (e : G.edgeSet) : Set (GraphTop G) := Set.range (GraphTop.edgePoint e)

lemma edgeInterior_def (e : G.edgeSet) :
    edgeInterior e = Set.range (GraphTop.edgePoint e) := by rfl

lemma mem_edgeInterior_iff {e : G.edgeSet} {x : GraphTop G} :
    x ∈ edgeInterior e ↔ ∃ t : Set.Ioo (0 : ℝ) 1, GraphTop.edgePoint e t = x := Iff.rfl

@[simp] lemma vertex_notMem_edgeInterior (e : G.edgeSet) (v : V) :
    GraphTop.vertex v ∉ edgeInterior e := fun ⟨_, h⟩ ↦ nomatch h

@[simp] lemma endPt_notMem_edgeInterior (e : G.edgeSet) (ω : G.GraphEnd) :
    GraphTop.endPt ω ∉ edgeInterior e := fun ⟨_, h⟩ ↦ nomatch h

@[simp, grind =] lemma edgePoint_mem_edgeInterior_iff {e e' : G.edgeSet}
    {t : Set.Ioo (0 : ℝ) 1} : GraphTop.edgePoint e' t ∈ edgeInterior e ↔ e' = e :=
  ⟨fun ⟨_, h⟩ ↦ by cases h; rfl, fun h ↦ h ▸ ⟨t, rfl⟩⟩

/-- The closed edge $[x, y] = \mathring{e} \cup \{x, y\}$ of an edge `e : G.edgeSet` in $|G|$. -/
noncomputable def edgeClosed (e : G.edgeSet) : Set (GraphTop G) :=
  edgeInterior e ∪ {GraphTop.vertex (edgeFst e), GraphTop.vertex (edgeSnd e)}

lemma edgeClosed_def (e : G.edgeSet) :
    edgeClosed e = edgeInterior e ∪ {GraphTop.vertex (edgeFst e), GraphTop.vertex (edgeSnd e)} := by
  rfl

@[simp, grind =] lemma vertex_mem_edgeClosed_iff {e : G.edgeSet} {v : V} :
    GraphTop.vertex v ∈ edgeClosed e ↔ v ∈ e.1 := by
  simp only [edgeClosed, mem_union, vertex_notMem_edgeInterior, false_or, mem_insert_iff,
    mem_singleton_iff, GraphTop.vertex.injEq, mem_edge_iff]

@[simp, grind =] lemma edgePoint_mem_edgeClosed_iff {e e' : G.edgeSet}
    {t : Set.Ioo (0 : ℝ) 1} : GraphTop.edgePoint e' t ∈ edgeClosed e ↔ e' = e := by
  simp only [edgeClosed, mem_union, edgePoint_mem_edgeInterior_iff, mem_insert_iff,
    mem_singleton_iff, reduceCtorEq, or_self, or_false]

@[simp] lemma endPt_notMem_edgeClosed (e : G.edgeSet) (ω : G.GraphEnd) :
    GraphTop.endPt ω ∉ edgeClosed e := by simp [edgeClosed]

/-- The open edge interior is contained in the closed edge. -/
theorem edgeInterior_subset_edgeClosed (e : G.edgeSet) : edgeInterior e ⊆ edgeClosed e :=
  subset_union_left

end Carrier

/-! ### 2. The Diestel--Kühn `Top` Topology and Basic Open Sets -/

section Topology

variable {V : Type u} {G : SimpleGraph V}

private lemma hom_endComponent_of_subset (ω : G.GraphEnd) {K L : Set V}
    (hK : K.Finite) (hL : L.Finite) (hKL : K ⊆ L) :
    (ω.endComponent hL).hom hKL = ω.endComponent hK := by
  induction ω using GraphEnd.ind with
  | h r =>
    simp only [GraphEnd.endComponent_toEnd]
    rw [ComponentCompl.hom_eq_iff_not_disjoint, Set.not_disjoint_iff]
    obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent hL
    obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hK
    exact ⟨r.1 (max N₁ N₂), hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩

private lemma endComponent_subset_of_subset (ω : G.GraphEnd) {K L : Set V}
    (hK : K.Finite) (hL : L.Finite) (hKL : K ⊆ L) :
    (ω.endComponent hL : Set V) ⊆ (ω.endComponent hK : Set V) :=
  (ComponentCompl.hom_eq_iff_le _ hKL _).mp (hom_endComponent_of_subset ω hK hL hKL)

/-- The Diestel--Kühn `Top` topology on `PaperLib.SimpleGraph.GraphTop G`. -/
instance instTopologicalSpace : TopologicalSpace (GraphTop G) where
  IsOpen U :=
    (∀ e : G.edgeSet, IsOpen {t : Set.Ioo (0 : ℝ) 1 | GraphTop.edgePoint e t ∈ U}) ∧
    (∀ v : V, GraphTop.vertex v ∈ U → ∀ e : G.edgeSet, v ∈ e.1 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : Set.Ioo (0 : ℝ) 1,
        edgeCoord e v t < ε → GraphTop.edgePoint e t ∈ U) ∧
    (∀ ω : G.GraphEnd, GraphTop.endPt ω ∈ U →
      ∃ (X : Set V) (hX : X.Finite),
        (∀ y ∈ (ω.endComponent hX : Set V), GraphTop.vertex y ∈ U) ∧
        (∀ η : G.GraphEnd, η.endComponent hX = ω.endComponent hX → GraphTop.endPt η ∈ U) ∧
        (∀ e : G.edgeSet, edgeFst e ∈ (ω.endComponent hX : Set V) →
          edgeSnd e ∈ (ω.endComponent hX : Set V) → ∀ t, GraphTop.edgePoint e t ∈ U) ∧
        (∀ e : G.edgeSet, ∀ y ∈ (ω.endComponent hX : Set V), ∀ x ∈ X, e.1 = s(x, y) →
          ∃ ε : ℝ, 0 < ε ∧ ∀ t, edgeCoord e y t < ε → GraphTop.edgePoint e t ∈ U))
  isOpen_univ :=
    ⟨fun _ ↦ isOpen_univ, fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ trivial⟩,
      fun _ _ ↦ ⟨∅, Set.finite_empty, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
        fun _ _ _ _ ↦ trivial, fun _ _ _ _ hx _ ↦ hx.elim⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    refine ⟨fun e ↦ (h₁.1 e).inter (h₂.1 e), fun v hv e hve ↦ ?_, fun ω hω ↦ ?_⟩
    · obtain ⟨ε₁, hε₁, he₁⟩ := h₁.2.1 v hv.1 e hve
      obtain ⟨ε₂, hε₂, he₂⟩ := h₂.2.1 v hv.2 e hve
      exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht ↦
        ⟨he₁ t (lt_of_lt_of_le ht (min_le_left _ _)), he₂ t (lt_of_lt_of_le ht (min_le_right _ _))⟩⟩
    · obtain ⟨X₁, hX₁, hv₁, he₁, hfi₁, hbd₁⟩ := h₁.2.2 ω hω.1
      obtain ⟨X₂, hX₂, hv₂, he₂, hfi₂, hbd₂⟩ := h₂.2.2 ω hω.2
      have hX : (X₁ ∪ X₂).Finite := hX₁.union hX₂
      have hs₁ := endComponent_subset_of_subset ω hX₁ hX subset_union_left
      have hs₂ := endComponent_subset_of_subset ω hX₂ hX subset_union_right
      refine ⟨X₁ ∪ X₂, hX, fun y hy ↦ ⟨hv₁ y (hs₁ hy), hv₂ y (hs₂ hy)⟩, fun η hη ↦ ?_,
        fun e h1 h2 t ↦ ⟨hfi₁ e (hs₁ h1) (hs₁ h2) t, hfi₂ e (hs₂ h1) (hs₂ h2) t⟩,
        fun e y hy x _ heq ↦ ?_⟩
      · exact ⟨he₁ η (by rw [← hom_endComponent_of_subset η hX₁ hX subset_union_left, hη,
            hom_endComponent_of_subset ω hX₁ hX subset_union_left]),
          he₂ η (by rw [← hom_endComponent_of_subset η hX₂ hX subset_union_right, hη,
            hom_endComponent_of_subset ω hX₂ hX subset_union_right])⟩
      · have hadj : G.Adj y x := G.mem_edgeSet.mp (by rw [Sym2.eq_swap, ← heq]; exact e.2)
        have hside : ∀ {U : Set (GraphTop G)} {K : Set V} (hK : K.Finite),
            (ω.endComponent hX : Set V) ⊆ (ω.endComponent hK : Set V) →
            (∀ e' : G.edgeSet, edgeFst e' ∈ (ω.endComponent hK : Set V) →
              edgeSnd e' ∈ (ω.endComponent hK : Set V) → ∀ t, GraphTop.edgePoint e' t ∈ U) →
            (∀ e' : G.edgeSet, ∀ y' ∈ (ω.endComponent hK : Set V), ∀ x' ∈ K, e'.1 = s(x', y') →
              ∃ ε : ℝ, 0 < ε ∧ ∀ t, edgeCoord e' y' t < ε → GraphTop.edgePoint e' t ∈ U) →
            ∃ ε : ℝ, 0 < ε ∧ ∀ t, edgeCoord e y t < ε → GraphTop.edgePoint e t ∈ U := by
          intro U K hK hsub hfi hbd
          by_cases hxK : x ∈ K
          · exact hbd e y (hsub hy) x hxK heq
          · have hxC : x ∈ ω.endComponent hK := ComponentCompl.mem_of_adj y x (hsub hy) hxK hadj
            refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
            rcases edge_eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hfi e (h1 ▸ hxC) (h2 ▸ hsub hy) t
            · exact hfi e (h1 ▸ hsub hy) (h2 ▸ hxC) t
        obtain ⟨ε₁, hε₁, hU₁⟩ := hside hX₁ hs₁ hfi₁ hbd₁
        obtain ⟨ε₂, hε₂, hU₂⟩ := hside hX₂ hs₂ hfi₂ hbd₂
        exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht ↦
          ⟨hU₁ t (lt_of_lt_of_le ht (min_le_left _ _)),
            hU₂ t (lt_of_lt_of_le ht (min_le_right _ _))⟩⟩
  isOpen_sUnion s hs := by
    refine ⟨fun e ↦ ?_, fun v ⟨U, hUs, hvU⟩ e hve ↦ ?_, fun ω ⟨U, hUs, hωU⟩ ↦ ?_⟩
    · convert isOpen_biUnion fun U hU ↦ (hs U hU).1 e using 1; ext t; simp
    · obtain ⟨ε, hε, hU⟩ := (hs U hUs).2.1 v hvU e hve
      exact ⟨ε, hε, fun t ht ↦ Set.subset_sUnion_of_mem hUs (hU t ht)⟩
    · obtain ⟨X, hX, hv, he, hfi, hbd⟩ := (hs U hUs).2.2 ω hωU
      refine ⟨X, hX, fun y hy ↦ Set.subset_sUnion_of_mem hUs (hv y hy),
        fun η hη ↦ Set.subset_sUnion_of_mem hUs (he η hη),
        fun e h1 h2 t ↦ Set.subset_sUnion_of_mem hUs (hfi e h1 h2 t),
        fun e y hy x hx heq ↦ let ⟨ε, hε, hU⟩ := hbd e y hy x hx heq
          ⟨ε, hε, fun t ht ↦ Set.subset_sUnion_of_mem hUs (hU t ht)⟩⟩

/-- Explicit open-set characterization of the Diestel--Kühn `Top` topology on $|G|$. -/
theorem isOpen_iff {U : Set (GraphTop G)} :
    IsOpen U ↔
      (∀ e : G.edgeSet, IsOpen {t : Set.Ioo (0 : ℝ) 1 | GraphTop.edgePoint e t ∈ U}) ∧
      (∀ v : V, GraphTop.vertex v ∈ U → ∀ e : G.edgeSet, v ∈ e.1 →
        ∃ ε : ℝ, 0 < ε ∧ ∀ t : Set.Ioo (0 : ℝ) 1,
          edgeCoord e v t < ε → GraphTop.edgePoint e t ∈ U) ∧
      (∀ ω : G.GraphEnd, GraphTop.endPt ω ∈ U →
        ∃ (X : Set V) (hX : X.Finite),
          (∀ y ∈ (ω.endComponent hX : Set V), GraphTop.vertex y ∈ U) ∧
          (∀ η : G.GraphEnd, η.endComponent hX = ω.endComponent hX → GraphTop.endPt η ∈ U) ∧
          (∀ e : G.edgeSet, edgeFst e ∈ (ω.endComponent hX : Set V) →
            edgeSnd e ∈ (ω.endComponent hX : Set V) → ∀ t, GraphTop.edgePoint e t ∈ U) ∧
          (∀ e : G.edgeSet, ∀ y ∈ (ω.endComponent hX : Set V), ∀ x ∈ X, e.1 = s(x, y) →
            ∃ ε : ℝ, 0 < ε ∧ ∀ t, edgeCoord e y t < ε → GraphTop.edgePoint e t ∈ U)) :=
  Iff.rfl

/-- The inclusion of `(0, 1)` into an edge interior is continuous. -/
theorem continuous_edgePoint (e : G.edgeSet) : Continuous (GraphTop.edgePoint e) :=
  continuous_def.mpr fun _ hU ↦ (isOpen_iff.mp hU).1 e

/-- The image of any open subset of `(0, 1)` under `GraphTop.edgePoint e` is open in $|G|$. -/
theorem isOpen_image_edgePoint (e : G.edgeSet) {s : Set (Set.Ioo (0 : ℝ) 1)} (hs : IsOpen s) :
    IsOpen (GraphTop.edgePoint e '' s) := by
  classical
  rw [isOpen_iff]
  refine ⟨fun e' ↦ ?_, ?_, ?_⟩
  · by_cases h : e' = e
    · subst h; convert hs using 1; ext t; simp
    · convert isOpen_empty using 1; ext t; simp [Ne.symm h]
  · rintro _ ⟨_, _, h⟩; cases h
  · rintro _ ⟨_, _, h⟩; cases h

/-- `GraphTop.edgePoint e` is an open topological embedding `(0, 1) → |G|`. -/
theorem isOpenEmbedding_edgePoint (e : G.edgeSet) :
    Topology.IsOpenEmbedding (GraphTop.edgePoint e) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_edgePoint e)
    (fun _ _ h ↦ by cases h; rfl) (fun _ hs ↦ isOpen_image_edgePoint e hs)

/-- Every open edge interior $\mathring{e}$ is open in $|G|$. -/
theorem isOpen_edgeInterior (e : G.edgeSet) : IsOpen (edgeInterior e) := by
  simpa [edgeInterior, Set.image_univ] using isOpen_image_edgePoint e isOpen_univ

/-- Basic open star neighborhood around a vertex `v` of edge-dependent radii `r e`. -/
noncomputable def vertexStar (v : V) (r : G.edgeSet → ℝ) : Set (GraphTop G) :=
  {p | match p with
    | .vertex u => u = v
    | .edgePoint e t => v ∈ e.1 ∧ edgeCoord e v t < r e
    | .endPt _ => False}

lemma vertexStar_def (v : V) (r : G.edgeSet → ℝ) :
    vertexStar v r = {p | match p with
      | .vertex u => u = v
      | .edgePoint e t => v ∈ e.1 ∧ edgeCoord e v t < r e
      | .endPt _ => False} := by rfl

@[simp, grind =] lemma vertex_mem_vertexStar_iff {v u : V} {r : G.edgeSet → ℝ} :
    GraphTop.vertex u ∈ vertexStar v r ↔ u = v := Iff.rfl

@[simp, grind =] lemma edgePoint_mem_vertexStar_iff {v : V} {r : G.edgeSet → ℝ}
    {e : G.edgeSet} {t : Set.Ioo (0 : ℝ) 1} :
    GraphTop.edgePoint e t ∈ vertexStar v r ↔ v ∈ e.1 ∧ edgeCoord e v t < r e := Iff.rfl

@[simp] lemma endPt_notMem_vertexStar (v : V) (r : G.edgeSet → ℝ) (ω : G.GraphEnd) :
    GraphTop.endPt ω ∉ vertexStar v r := id

/-- A vertex star `vertexStar v r` is open whenever all radii `r e` are strictly positive. -/
theorem isOpen_vertexStar (v : V) {r : G.edgeSet → ℝ} (hr : ∀ e, 0 < r e) :
    IsOpen (vertexStar v r) := by
  classical
  rw [isOpen_iff]
  refine ⟨fun e ↦ ?_, fun u hu e hue ↦ ?_, fun _ h ↦ h.elim⟩
  · by_cases hv : v ∈ e.1
    · convert (isOpen_Iio (a := r e)).preimage (continuous_edgeCoord e v) using 1; ext t; simp [hv]
    · convert isOpen_empty using 1; ext t; simp [hv]
  · rw [vertex_mem_vertexStar_iff] at hu; subst hu; exact ⟨r e, hr e, fun t ht ↦ ⟨hue, ht⟩⟩

/-- The uniform half-edge star neighborhood around `v` of radius `1 / 2`. -/
noncomputable def vertexStarUniform (G : SimpleGraph V) (v : V) : Set (GraphTop G) :=
  vertexStar v (fun _ ↦ 1 / 2)

lemma vertexStarUniform_def (G : SimpleGraph V) (v : V) :
    vertexStarUniform G v = vertexStar v (fun _ ↦ 1 / 2) := by rfl

/-- The uniform half-edge star `vertexStarUniform G v` is open. -/
theorem isOpen_vertexStarUniform (G : SimpleGraph V) (v : V) : IsOpen (vertexStarUniform G v) :=
  isOpen_vertexStar v fun _ ↦ by norm_num

/-- The open half-edge segment of edge `e` adjacent to `v` of radius `1 / 2`. -/
noncomputable def halfEdge (v : V) (e : G.edgeSet) : Set (GraphTop G) :=
  {p | ∃ t : Set.Ioo (0 : ℝ) 1, v ∈ e.1 ∧ edgeCoord e v t < 1 / 2 ∧ p = GraphTop.edgePoint e t}

lemma halfEdge_def (v : V) (e : G.edgeSet) :
    halfEdge v e = {p | ∃ t : Set.Ioo (0 : ℝ) 1, v ∈ e.1 ∧ edgeCoord e v t < 1 / 2 ∧
      p = GraphTop.edgePoint e t} := by rfl

/-- Each half-edge `halfEdge v e` is open in $|G|$. -/
theorem isOpen_halfEdge (v : V) (e : G.edgeSet) : IsOpen (halfEdge v e) := by
  classical
  by_cases hv : v ∈ e.1
  · convert isOpen_image_edgePoint e
      ((isOpen_Iio (a := (1 / 2 : ℝ))).preimage (continuous_edgeCoord e v)) using 1
    ext p; simp [halfEdge, hv, eq_comm]
  · convert isOpen_empty using 1; ext p; simp [halfEdge, hv]

/-- Each half-edge `halfEdge v e` lies inside `edgeInterior e`. -/
theorem halfEdge_subset_edgeInterior (v : V) (e : G.edgeSet) : halfEdge v e ⊆ edgeInterior e :=
  fun _ ⟨t, _, _, h⟩ ↦ h ▸ ⟨t, rfl⟩

/-- Distinct edges have disjoint half-edges at `v`. -/
theorem pairwise_disjoint_halfEdge (v : V) :
    Pairwise fun e₁ e₂ : G.edgeSet ↦ Disjoint (halfEdge v e₁) (halfEdge v e₂) := by
  intro e₁ e₂ hne; rw [Set.disjoint_left]
  rintro _ ⟨_, _, _, rfl⟩ ⟨_, _, _, h⟩; cases h; exact hne rfl

/-- Removing `vertex v` from `vertexStarUniform G v` yields the union of the open half-edges. -/
theorem vertexStarUniform_sdiff_singleton (G : SimpleGraph V) (v : V) :
    vertexStarUniform G v \ {GraphTop.vertex v} = ⋃ e : G.edgeSet, halfEdge v e := by
  ext p
  cases p with
  | vertex u => simp [vertexStarUniform, halfEdge]
  | edgePoint e t =>
    simp only [mem_sdiff, mem_singleton_iff, vertexStarUniform, edgePoint_mem_vertexStar_iff,
      reduceCtorEq, not_false_eq_true, and_true, mem_iUnion, halfEdge, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨e, t, h.1, h.2, rfl⟩, fun ⟨_, _, hv, ht, h⟩ ↦ by cases h; exact ⟨hv, ht⟩⟩
  | endPt ω => simp [vertexStarUniform, halfEdge]

/-- Basic open end neighborhood $\hat{C}(X, \omega)$ around an end `ω` outside finite `X`. -/
noncomputable def endNbhd (X : Set V) (hX : X.Finite) (ω : G.GraphEnd) (r : G.edgeSet → ℝ) :
    Set (GraphTop G) :=
  {p | match p with
    | .vertex y => y ∈ (ω.endComponent hX : Set V)
    | .endPt η => η.endComponent hX = ω.endComponent hX
    | .edgePoint e t =>
        (edgeFst e ∈ (ω.endComponent hX : Set V) ∧ edgeSnd e ∈ (ω.endComponent hX : Set V)) ∨
        (∃ y ∈ (ω.endComponent hX : Set V), ∃ x ∈ X, e.1 = s(x, y) ∧ edgeCoord e y t < r e)}

lemma endNbhd_def (X : Set V) (hX : X.Finite) (ω : G.GraphEnd) (r : G.edgeSet → ℝ) :
    endNbhd X hX ω r = {p | match p with
      | .vertex y => y ∈ (ω.endComponent hX : Set V)
      | .endPt η => η.endComponent hX = ω.endComponent hX
      | .edgePoint e t =>
          (edgeFst e ∈ (ω.endComponent hX : Set V) ∧ edgeSnd e ∈ (ω.endComponent hX : Set V)) ∨
          (∃ y ∈ (ω.endComponent hX : Set V), ∃ x ∈ X, e.1 = s(x, y) ∧ edgeCoord e y t < r e)} := by
  rfl

@[simp, grind =] lemma vertex_mem_endNbhd_iff {X : Set V} {hX : X.Finite} {ω : G.GraphEnd}
    {r : G.edgeSet → ℝ} {y : V} :
    GraphTop.vertex y ∈ endNbhd X hX ω r ↔ y ∈ (ω.endComponent hX : Set V) := Iff.rfl

@[simp, grind =] lemma endPt_mem_endNbhd_iff {X : Set V} {hX : X.Finite} {ω η : G.GraphEnd}
    {r : G.edgeSet → ℝ} :
    GraphTop.endPt η ∈ endNbhd X hX ω r ↔ η.endComponent hX = ω.endComponent hX := Iff.rfl

lemma edgePoint_mem_endNbhd_iff {X : Set V} {hX : X.Finite} {ω : G.GraphEnd}
    {r : G.edgeSet → ℝ} {e : G.edgeSet} {t : Set.Ioo (0 : ℝ) 1} :
    GraphTop.edgePoint e t ∈ endNbhd X hX ω r ↔
      (edgeFst e ∈ (ω.endComponent hX : Set V) ∧ edgeSnd e ∈ (ω.endComponent hX : Set V)) ∨
      (∃ y ∈ (ω.endComponent hX : Set V), ∃ x ∈ X, e.1 = s(x, y) ∧ edgeCoord e y t < r e) :=
  Iff.rfl

/-- Every basic end neighborhood `endNbhd X hX ω r` with positive radii `r e > 0` is open. -/
theorem isOpen_endNbhd (X : Set V) (hX : X.Finite) (ω : G.GraphEnd) {r : G.edgeSet → ℝ}
    (hr : ∀ e, 0 < r e) : IsOpen (endNbhd X hX ω r) := by
  classical
  rw [isOpen_iff]
  refine ⟨fun e ↦ ?_, fun y hy e hye ↦ ?_, fun η hη ↦ ?_⟩
  · by_cases h1 : edgeFst e ∈ (ω.endComponent hX : Set V) <;>
      by_cases h2 : edgeSnd e ∈ (ω.endComponent hX : Set V)
    · convert isOpen_univ using 1; ext t; simp [edgePoint_mem_endNbhd_iff, h1, h2]
    · have h2X : edgeSnd e ∈ X := by_contra fun hn ↦
        h2 (ComponentCompl.mem_of_adj _ _ h1 hn (edgeFst_adj_edgeSnd e))
      convert (isOpen_Iio (a := r e)).preimage (continuous_edgeCoord e (edgeFst e)) using 1
      ext t; simp only [mem_ofPred_eq, edgePoint_mem_endNbhd_iff, h2, and_false, false_or,
        mem_preimage, mem_Iio]
      refine ⟨?_, fun hlt ↦ ⟨edgeFst e, h1, edgeSnd e, h2X,
        by rw [Sym2.eq_swap, edgeFst_snd_eq], hlt⟩⟩
      rintro ⟨_, _, _, hxX, heq, hlt⟩
      rcases edge_eq_iff.mp heq with ⟨hx, _⟩ | ⟨hy, _⟩
      · exact (ComponentCompl.notMem_of_mem h1 (hx ▸ hxX)).elim
      · exact hy ▸ hlt
    · have h1X : edgeFst e ∈ X := by_contra fun hn ↦
        h1 (ComponentCompl.mem_of_adj _ _ h2 hn (edgeFst_adj_edgeSnd e).symm)
      convert (isOpen_Iio (a := r e)).preimage (continuous_edgeCoord e (edgeSnd e)) using 1
      ext t; simp only [mem_ofPred_eq, edgePoint_mem_endNbhd_iff, h1, false_and, false_or,
        mem_preimage, mem_Iio]
      refine ⟨?_, fun hlt ↦ ⟨edgeSnd e, h2, edgeFst e, h1X, (edgeFst_snd_eq e).symm, hlt⟩⟩
      rintro ⟨_, _, _, hxX, heq, hlt⟩
      rcases edge_eq_iff.mp heq with ⟨_, hy⟩ | ⟨_, hx⟩
      · exact hy ▸ hlt
      · exact (ComponentCompl.notMem_of_mem h2 (hx ▸ hxX)).elim
    · convert isOpen_empty using 1; ext t
      simp only [mem_ofPred_eq, edgePoint_mem_endNbhd_iff, h1, false_and, false_or,
        mem_empty_iff_false, iff_false]
      rintro ⟨_, hyC, _, _, heq, _⟩
      rcases edge_eq_iff.mp heq with ⟨_, hy⟩ | ⟨hy, _⟩
      · exact h2 (hy ▸ hyC)
      · exact h1 (hy ▸ hyC)
  · rw [vertex_mem_endNbhd_iff] at hy
    rcases mem_edge_iff.mp hye with hye | hye
    · by_cases h2X : edgeSnd e ∈ X
      · exact ⟨r e, hr e, fun t ht ↦
          Or.inr ⟨y, hy, edgeSnd e, h2X, by rw [Sym2.eq_swap, hye, edgeFst_snd_eq], ht⟩⟩
      · exact ⟨1, zero_lt_one, fun _ _ ↦ Or.inl ⟨hye ▸ hy,
          ComponentCompl.mem_of_adj _ _ (hye ▸ hy) h2X (edgeFst_adj_edgeSnd e)⟩⟩
    · by_cases h1X : edgeFst e ∈ X
      · exact ⟨r e, hr e, fun t ht ↦
          Or.inr ⟨y, hy, edgeFst e, h1X, by rw [hye, edgeFst_snd_eq], ht⟩⟩
      · exact ⟨1, zero_lt_one, fun _ _ ↦ Or.inl ⟨ComponentCompl.mem_of_adj _ _
          (hye ▸ hy) h1X (edgeFst_adj_edgeSnd e).symm, hye ▸ hy⟩⟩
  · rw [endPt_mem_endNbhd_iff] at hη
    refine ⟨X, hX, fun y hy ↦ by rw [vertex_mem_endNbhd_iff, ← hη]; exact hy,
      fun ζ hζ ↦ hζ.trans hη, fun e h1 h2 _ ↦ Or.inl ⟨hη ▸ h1, hη ▸ h2⟩,
      fun e y hy x hx heq ↦ ⟨r e, hr e, fun t ht ↦ Or.inr ⟨y, hη ▸ hy, x, hx, heq, ht⟩⟩⟩

/-! ### 3. Hausdorff Separation (`T2Space`) -/

private lemma disjoint_vertexStarUniform_endNbhd (u : V) (ω : G.GraphEnd) :
    Disjoint (vertexStarUniform G u)
      (endNbhd {u} (Set.finite_singleton u) ω (fun _ ↦ 1 / 2)) := by
  rw [Set.disjoint_left]; intro p hp₁ hp₂
  cases p with
  | vertex w =>
    have hu : w = u := vertex_mem_vertexStar_iff.mp hp₁
    subst hu; exact ComponentCompl.notMem_of_mem hp₂ rfl
  | edgePoint e t =>
    rcases hp₂ with ⟨h1, h2⟩ | ⟨y, hyC, _, _, heq, hlt⟩
    · rcases mem_edge_iff.mp hp₁.1 with rfl | rfl
      · exact ComponentCompl.notMem_of_mem h1 rfl
      · exact ComponentCompl.notMem_of_mem h2 rfl
    · linarith [edgeCoord_add_eq_one hp₁.1 (by rw [heq]; exact Sym2.mem_mk_right _ _)
        (fun h ↦ ComponentCompl.notMem_of_mem hyC h.symm) t, hp₁.2, hlt]
  | endPt _ => exact hp₁

private lemma disjoint_edgeInterior_endNbhd (e : G.edgeSet) (ω : G.GraphEnd) :
    Disjoint (edgeInterior e)
      (endNbhd {edgeFst e, edgeSnd e} ((Set.finite_singleton _).insert _) ω (fun _ ↦ 1 / 2)) := by
  rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ (⟨h1, -⟩ | ⟨_, hyC, _, _, heq, -⟩)
  · exact ComponentCompl.notMem_of_mem h1 (Or.inl rfl)
  · rcases edge_eq_iff.mp heq with ⟨-, hy⟩ | ⟨hy, -⟩
    · exact ComponentCompl.notMem_of_mem hyC (Or.inr hy.symm)
    · exact ComponentCompl.notMem_of_mem hyC (Or.inl hy.symm)

private lemma t2_vertex_edgePoint (u : V) (e : G.edgeSet) (t : Set.Ioo (0 : ℝ) 1) :
    ∃ U W : Set (GraphTop G), IsOpen U ∧ IsOpen W ∧ GraphTop.vertex u ∈ U ∧
      GraphTop.edgePoint e t ∈ W ∧ Disjoint U W := by
  let c : ℝ := edgeCoord e u t
  refine ⟨vertexStar u (fun _ ↦ c / 2),
    GraphTop.edgePoint e '' (edgeCoord e u ⁻¹' Set.Ioi (c / 2)),
    isOpen_vertexStar u (fun _ ↦ half_pos (edgeCoord_pos e u t)),
    isOpen_image_edgePoint e (isOpen_Ioi.preimage (continuous_edgeCoord e u)),
    rfl, ⟨t, by change c / 2 < c; linarith [edgeCoord_pos e u t], rfl⟩, ?_⟩
  rw [Set.disjoint_left]; rintro _ hp₁ ⟨_, hs, rfl⟩; exact not_lt.mpr hs.le hp₁.2

/-- The Diestel--Kühn space $|G|$ with topology `Top` is Hausdorff. -/
instance instT2Space : T2Space (GraphTop G) where
  t2 p q hpq := by
    cases p with
    | vertex u =>
      cases q with
      | vertex v =>
        refine ⟨vertexStarUniform G u, vertexStarUniform G v, isOpen_vertexStarUniform G u,
          isOpen_vertexStarUniform G v, rfl, rfl, ?_⟩
        have huv : u ≠ v := fun h ↦ hpq (congrArg GraphTop.vertex h)
        rw [Set.disjoint_left]; rintro (_ | ⟨e, t⟩ | _) hp₁ hp₂
        · exact huv ((vertex_mem_vertexStar_iff.mp hp₁).symm.trans
            (vertex_mem_vertexStar_iff.mp hp₂))
        · linarith [edgeCoord_add_eq_one hp₁.1 hp₂.1 huv t, hp₁.2, hp₂.2]
        · exact hp₁
      | edgePoint e t => exact t2_vertex_edgePoint u e t
      | endPt ω =>
        exact ⟨vertexStarUniform G u, endNbhd {u} (Set.finite_singleton u) ω (fun _ ↦ 1 / 2),
          isOpen_vertexStarUniform G u, isOpen_endNbhd _ _ ω (fun _ ↦ by norm_num),
          rfl, rfl, disjoint_vertexStarUniform_endNbhd u ω⟩
    | edgePoint e t =>
      cases q with
      | vertex u =>
        obtain ⟨U, W, hU, hW, hu, ht, hUW⟩ := t2_vertex_edgePoint u e t
        exact ⟨W, U, hW, hU, ht, hu, hUW.symm⟩
      | edgePoint e' t' =>
        classical
        by_cases he : e = e'
        · subst he
          obtain ⟨U, W, hU, hW, htU, ht'W, hUW⟩ :=
            t2_separation (fun h ↦ hpq (congrArg (GraphTop.edgePoint e) h))
          refine ⟨GraphTop.edgePoint e '' U, GraphTop.edgePoint e '' W,
            isOpen_image_edgePoint e hU, isOpen_image_edgePoint e hW, ⟨t, htU, rfl⟩,
            ⟨t', ht'W, rfl⟩, Set.disjoint_left.mpr ?_⟩
          rintro _ ⟨_, hsU, rfl⟩ ⟨_, hs'W, h⟩; cases h; exact Set.disjoint_left.mp hUW hsU hs'W
        · refine ⟨edgeInterior e, edgeInterior e', isOpen_edgeInterior e, isOpen_edgeInterior e',
            ⟨t, rfl⟩, ⟨t', rfl⟩, Set.disjoint_left.mpr ?_⟩
          rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h; exact he rfl
      | endPt ω =>
        exact ⟨edgeInterior e,
          endNbhd {edgeFst e, edgeSnd e} ((Set.finite_singleton _).insert _) ω (fun _ ↦ 1 / 2),
          isOpen_edgeInterior e, isOpen_endNbhd _ _ ω (fun _ ↦ by norm_num),
          ⟨t, rfl⟩, rfl, disjoint_edgeInterior_endNbhd e ω⟩
    | endPt ω =>
      cases q with
      | vertex u =>
        exact ⟨endNbhd {u} (Set.finite_singleton u) ω (fun _ ↦ 1 / 2), vertexStarUniform G u,
          isOpen_endNbhd _ _ ω (fun _ ↦ by norm_num), isOpen_vertexStarUniform G u,
          rfl, rfl, (disjoint_vertexStarUniform_endNbhd u ω).symm⟩
      | edgePoint e t =>
        exact ⟨endNbhd {edgeFst e, edgeSnd e} ((Set.finite_singleton _).insert _) ω (fun _ ↦ 1 / 2),
          edgeInterior e, isOpen_endNbhd _ _ ω (fun _ ↦ by norm_num), isOpen_edgeInterior e,
          rfl, ⟨t, rfl⟩, (disjoint_edgeInterior_endNbhd e ω).symm⟩
      | endPt η =>
        obtain ⟨X, hX, hcomp⟩ : ∃ (X : Set V) (hX : X.Finite),
            ω.endComponent hX ≠ η.endComponent hX := by
          by_contra h; push Not at h
          exact hpq (congrArg GraphTop.endPt (GraphEnd.eq_iff_endComponent_eq.mpr h))
        have hdisjC : Disjoint (ω.endComponent hX : Set V) (η.endComponent hX : Set V) :=
          ComponentCompl.pairwise_disjoint hcomp
        refine ⟨endNbhd X hX ω (fun _ ↦ 1 / 2), endNbhd X hX η (fun _ ↦ 1 / 2),
          isOpen_endNbhd X hX ω (fun _ ↦ by norm_num),
          isOpen_endNbhd X hX η (fun _ ↦ by norm_num), rfl, rfl, Set.disjoint_left.mpr ?_⟩
        rintro (y | ⟨e, t⟩ | ζ) hp₁ hp₂
        · exact Set.disjoint_left.mp hdisjC hp₁ hp₂
        · obtain ⟨v, hve, hv₂⟩ : ∃ v ∈ e.1, v ∈ (η.endComponent hX : Set V) := by
            rcases hp₂ with ⟨h1, -⟩ | ⟨y, hyC, _, _, heq, -⟩
            · exact ⟨edgeFst e, edgeFst_mem e, h1⟩
            · exact ⟨y, by rw [heq]; exact Sym2.mem_mk_right _ _, hyC⟩
          rcases hp₁ with ⟨h1, h2⟩ | ⟨y, hyC, x, hxX, heq, -⟩
          · rcases mem_edge_iff.mp hve with rfl | rfl
            · exact Set.disjoint_left.mp hdisjC h1 hv₂
            · exact Set.disjoint_left.mp hdisjC h2 hv₂
          · rw [heq, Sym2.mem_iff] at hve
            rcases hve with rfl | rfl
            · exact ComponentCompl.notMem_of_mem hv₂ hxX
            · exact Set.disjoint_left.mp hdisjC hyC hv₂
        · exact hcomp (hp₁.symm.trans hp₂)

end Topology

/-! ### 4. Properties (T2) and (T3): Edge Closures, Edge Paths, and Arc Traversals -/

section EdgeAndArcProperties

variable {V : Type u}

/-- Property (T2), closure part: the closure of $\mathring{e}$ is the closed edge $[x, y]$. -/
theorem closure_edgeInterior {G : SimpleGraph V} (e : G.edgeSet) :
    closure (edgeInterior e) = edgeClosed e := by
  apply Subset.antisymm
  · intro p hp; by_contra hpnot
    cases p with
    | vertex u =>
      obtain ⟨_, hq₁, ⟨_, rfl⟩⟩ :=
        mem_closure_iff.mp hp (vertexStarUniform G u) (isOpen_vertexStarUniform G u) rfl
      exact hpnot (vertex_mem_edgeClosed_iff.mpr hq₁.1)
    | edgePoint e' t =>
      obtain ⟨_, ⟨_, rfl⟩, hq₂⟩ :=
        mem_closure_iff.mp hp (edgeInterior e') (isOpen_edgeInterior e') ⟨t, rfl⟩
      exact hpnot (edgePoint_mem_edgeClosed_iff.mpr (edgePoint_mem_edgeInterior_iff.mp hq₂))
    | endPt ω =>
      obtain ⟨_, hq₁, hq₂⟩ := mem_closure_iff.mp hp
        (endNbhd {edgeFst e, edgeSnd e} ((Set.finite_singleton _).insert _) ω (fun _ ↦ 1 / 2))
        (isOpen_endNbhd _ _ ω (fun _ ↦ by norm_num)) rfl
      exact Set.disjoint_left.mp (disjoint_edgeInterior_endNbhd e ω) hq₂ hq₁
  · rintro p (hp | (rfl | rfl))
    · exact subset_closure hp
    · rw [mem_closure_iff]; intro U hU hmem
      obtain ⟨ε, hε, hUε⟩ := (isOpen_iff.mp hU).2.1 (edgeFst e) hmem e (edgeFst_mem e)
      let t : Set.Ioo (0 : ℝ) 1 := ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num)⟩
      exact ⟨.edgePoint e t, hUε t (by
        rw [edgeCoord_edgeFst]; linarith [min_le_left (ε / 2) (1 / 2)]), ⟨t, rfl⟩⟩
    · rw [mem_closure_iff]; intro U hU hmem
      obtain ⟨ε, hε, hUε⟩ := (isOpen_iff.mp hU).2.1 (edgeSnd e) hmem e (edgeSnd_mem e)
      let δ : ℝ := min (ε / 2) (1 / 2)
      let t : Set.Ioo (0 : ℝ) 1 := ⟨1 - δ, by linarith [min_le_right (ε / 2) (1 / 2)],
        by linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]⟩
      exact ⟨.edgePoint e t, hUε t (by
        rw [edgeCoord_edgeSnd]; change 1 - (1 - δ) < ε; linarith [min_le_left (ε / 2) (1 / 2)]),
        ⟨t, rfl⟩⟩

/-- The canonical injective continuous path tracing $[x, y]$ from `vertex x` to `vertex y`. -/
noncomputable def edgePath (G : SimpleGraph V) {x y : V} (h : G.Adj x y) :
    _root_.Path (GraphTop.vertex (G := G) x) (GraphTop.vertex (G := G) y) where
  toFun s := by
    classical
    let e : G.edgeSet := ⟨s(x, y), h⟩
    exact if h0 : (s : ℝ) = 0 then .vertex x
      else if h1 : (s : ℝ) = 1 then .vertex y
      else if x = edgeFst e then
        .edgePoint e ⟨s, lt_of_le_of_ne s.2.1 (Ne.symm h0), lt_of_le_of_ne s.2.2 h1⟩
      else
        .edgePoint e ⟨1 - s, by linarith [lt_of_le_of_ne s.2.2 h1],
          by linarith [lt_of_le_of_ne s.2.1 (Ne.symm h0)]⟩
  source' := by classical simp
  target' := by classical simp
  continuous_toFun := by
    classical
    let e : G.edgeSet := ⟨s(x, y), h⟩
    let f : I → GraphTop G := fun s ↦
      if h0 : (s : ℝ) = 0 then .vertex x
      else if h1 : (s : ℝ) = 1 then .vertex y
      else if x = edgeFst e then
        .edgePoint e ⟨s, lt_of_le_of_ne s.2.1 (Ne.symm h0), lt_of_le_of_ne s.2.2 h1⟩
      else
        .edgePoint e ⟨1 - s, by linarith [lt_of_le_of_ne s.2.2 h1],
          by linarith [lt_of_le_of_ne s.2.1 (Ne.symm h0)]⟩
    change Continuous f
    have hf0 : f 0 = .vertex x := by simp [f]
    have hf1 : f 1 = .vertex y := by simp [f]
    have hIoo : ∀ {s : I}, (0 : ℝ) < s → (s : ℝ) < 1 →
        ∃ t : Set.Ioo (0 : ℝ) 1, f s = .edgePoint e t ∧
          edgeCoord e x t = s ∧ edgeCoord e y t = 1 - s := fun {s} hs0 hs1 ↦ by
      have hxs_or : x = edgeFst e ∨ x = edgeSnd e :=
        mem_edge_iff.mp (show x ∈ e.1 from Sym2.mem_mk_left x y)
      have hys_or : y = edgeFst e ∨ y = edgeSnd e :=
        mem_edge_iff.mp (show y ∈ e.1 from Sym2.mem_mk_right x y)
      by_cases hxf : x = edgeFst e
      · refine ⟨⟨s, hs0, hs1⟩, by simp only [f, hs0.ne', hs1.ne, ↓reduceDIte, hxf, ↓reduceIte],
          by rw [hxf, edgeCoord_edgeFst],
          by rw [hys_or.resolve_left fun hy ↦ h.ne (hxf.trans hy.symm), edgeCoord_edgeSnd]⟩
      · have hxs : x = edgeSnd e := hxs_or.resolve_left hxf
        refine ⟨⟨1 - s, by linarith, by linarith⟩,
          by simp only [f, hs0.ne', hs1.ne, ↓reduceDIte, hxf, ↓reduceIte],
          by rw [hxs, edgeCoord_edgeSnd]; dsimp; ring,
          by rw [hys_or.resolve_right fun hy ↦ h.ne (hxs.trans hy.symm), edgeCoord_edgeFst]⟩
    rw [continuous_iff_continuousAt]; intro s
    rcases eq_or_lt_of_le s.2.1 with hs0 | hs0
    · rw [show s = 0 from Subtype.ext hs0.symm, ContinuousAt, hf0, tendsto_nhds]
      intro U hU hxU
      obtain ⟨ε, hε, hUε⟩ := (isOpen_iff.mp hU).2.1 x hxU e (Sym2.mem_mk_left x y)
      filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds
        (lt_min hε zero_lt_one : (0 : I) ∈ {u : I | (u : ℝ) < min ε 1})] with u hu
      rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
      · rw [mem_preimage, show u = 0 from Subtype.ext hu0.symm, hf0]; exact hxU
      · obtain ⟨t, ht, hcx, -⟩ := hIoo hu0 (lt_of_lt_of_le hu (min_le_right _ _))
        rw [mem_preimage, ht]; exact hUε t (hcx.symm ▸ lt_of_lt_of_le hu (min_le_left _ _))
    · rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
      · rw [show s = 1 from Subtype.ext hs1, ContinuousAt, hf1, tendsto_nhds]
        intro U hU hyU
        obtain ⟨ε, hε, hUε⟩ := (isOpen_iff.mp hU).2.1 y hyU e (Sym2.mem_mk_right x y)
        filter_upwards [(isOpen_Ioi.preimage continuous_subtype_val).mem_nhds
          (by change 1 - min ε 1 < (1 : ℝ); linarith [lt_min hε zero_lt_one] :
            (1 : I) ∈ {u : I | 1 - min ε 1 < (u : ℝ)})] with u hu
        rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
        · rw [mem_preimage, show u = 1 from Subtype.ext hu1, hf1]; exact hyU
        · obtain ⟨t, ht, -, hcy⟩ := hIoo
            (by linarith [min_le_right ε 1, show 1 - min ε 1 < (u : ℝ) from hu]) hu1
          rw [mem_preimage, ht]
          exact hUε t (hcy.symm ▸ by linarith [min_le_left ε 1, show 1 - min ε 1 < (u : ℝ) from hu])
      · let g : I → ℝ := fun u ↦ if x = edgeFst e then (u : ℝ) else 1 - (u : ℝ)
        have hg_cont : Continuous g := by
          by_cases hxf : x = edgeFst e
          · exact (show g = fun u : I ↦ (u : ℝ) from
              funext fun u ↦ by simp only [g, hxf, ↓reduceIte]) ▸ continuous_subtype_val
          · exact (show g = fun u : I ↦ 1 - (u : ℝ) from
              funext fun u ↦ by simp only [g, hxf, ↓reduceIte]) ▸
              continuous_const.sub continuous_subtype_val
        have hmem_Ioo : ∀ u ∈ Set.Ioo (0 : I) 1, g u ∈ Set.Ioo (0 : ℝ) 1 := fun u hu ↦ by
          dsimp only [g]; split_ifs
          · exact ⟨hu.1, hu.2⟩
          · exact ⟨by linarith [show (u : ℝ) < 1 from hu.2],
              by linarith [show (0 : ℝ) < u from hu.1]⟩
        have heq_on : ∀ (u : I) (hu : u ∈ Set.Ioo (0 : I) 1),
            f u = .edgePoint e ⟨g u, hmem_Ioo u hu⟩ := fun u hu ↦ by
          have hu0 : (u : ℝ) ≠ 0 := (show (0 : ℝ) < u from hu.1).ne'
          have hu1 : (u : ℝ) ≠ 1 := (show (u : ℝ) < 1 from hu.2).ne
          simp only [f, g, hu0, hu1, ↓reduceDIte]; split_ifs <;> rfl
        rw [ContinuousAt, tendsto_nhds]; intro U hU hmem
        obtain ⟨W, hWopen, hWeq⟩ := isOpen_induced_iff.mp ((isOpen_iff.mp hU).1 e)
        have hsI : s ∈ Set.Ioo (0 : I) 1 := ⟨hs0, hs1⟩
        have hgsW : g s ∈ W :=
          (show ⟨g s, hmem_Ioo s hsI⟩ ∈ Subtype.val ⁻¹' W by
            rw [hWeq]; simpa [heq_on s hsI] using hmem)
        filter_upwards [(isOpen_Ioo.inter (hWopen.preimage hg_cont)).mem_nhds ⟨hsI, hgsW⟩] with u
          ⟨huI, huW⟩
        rw [mem_preimage, heq_on u huI]
        have hu' : ⟨g u, hmem_Ioo u huI⟩ ∈ Subtype.val ⁻¹' W := huW
        rw [hWeq] at hu'; exact hu'

/-- Evaluation of `GraphTop.edgePath G h` on the open interval `(0, 1)`. -/
theorem edgePath_mem_Ioo {G : SimpleGraph V} {x y : V} (h : G.Adj x y) {s : I}
    (hs0 : (0 : ℝ) < s) (hs1 : (s : ℝ) < 1) :
    ∃ t : Set.Ioo (0 : ℝ) 1,
      GraphTop.edgePath G h s = GraphTop.edgePoint ⟨s(x, y), h⟩ t ∧
      edgeCoord ⟨s(x, y), h⟩ x t = (s : ℝ) ∧
      edgeCoord ⟨s(x, y), h⟩ y t = 1 - (s : ℝ) := by
  classical
  let e : G.edgeSet := ⟨s(x, y), h⟩
  change ∃ t, GraphTop.edgePath G h s = .edgePoint e t ∧
    edgeCoord e x t = s ∧ edgeCoord e y t = 1 - s
  have hxs_or : x = edgeFst e ∨ x = edgeSnd e :=
    mem_edge_iff.mp (show x ∈ e.1 from Sym2.mem_mk_left x y)
  have hys_or : y = edgeFst e ∨ y = edgeSnd e :=
    mem_edge_iff.mp (show y ∈ e.1 from Sym2.mem_mk_right x y)
  by_cases hxf : x = edgeFst e
  · refine ⟨⟨s, hs0, hs1⟩, ?_, by rw [hxf, edgeCoord_edgeFst],
      by rw [hys_or.resolve_left fun hy ↦ h.ne (hxf.trans hy.symm), edgeCoord_edgeSnd]⟩
    change (if h0 : (s : ℝ) = 0 then _ else if h1 : (s : ℝ) = 1 then _ else
      if x = edgeFst e then _ else _) = _
    simp only [hs0.ne', hs1.ne, ↓reduceDIte]; split_ifs; rfl
  · have hxs : x = edgeSnd e := hxs_or.resolve_left hxf
    refine ⟨⟨1 - s, by linarith, by linarith⟩, ?_,
      by rw [hxs, edgeCoord_edgeSnd]; dsimp; ring,
      by rw [hys_or.resolve_right fun hy ↦ h.ne (hxs.trans hy.symm), edgeCoord_edgeFst]⟩
    change (if h0 : (s : ℝ) = 0 then _ else if h1 : (s : ℝ) = 1 then _ else
      if x = edgeFst e then _ else _) = _
    simp only [hs0.ne', hs1.ne, ↓reduceDIte]; split_ifs; rfl

/-- `GraphTop.edgePath G h` is injective. -/
theorem injective_edgePath {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    Function.Injective (GraphTop.edgePath G h) := by
  intro s₁ s₂ heq
  rcases eq_or_lt_of_le s₁.2.1 with h10 | h10
  · rw [show s₁ = 0 from Subtype.ext h10.symm, (edgePath G h).source] at heq
    rcases eq_or_lt_of_le s₂.2.1 with h20 | h20
    · exact Subtype.ext (h10.symm.trans h20)
    · rcases eq_or_lt_of_le s₂.2.2 with h21 | h21
      · rw [show s₂ = 1 from Subtype.ext h21, (edgePath G h).target] at heq
        exact (h.ne (GraphTop.vertex.inj heq)).elim
      · obtain ⟨_, ht, -⟩ := edgePath_mem_Ioo h h20 h21; rw [ht] at heq; cases heq
  · rcases eq_or_lt_of_le s₁.2.2 with h11 | h11
    · rw [show s₁ = 1 from Subtype.ext h11, (edgePath G h).target] at heq
      rcases eq_or_lt_of_le s₂.2.1 with h20 | h20
      · rw [show s₂ = 0 from Subtype.ext h20.symm, (edgePath G h).source] at heq
        exact (h.ne (GraphTop.vertex.inj heq).symm).elim
      · rcases eq_or_lt_of_le s₂.2.2 with h21 | h21
        · exact Subtype.ext (h11.trans h21.symm)
        · obtain ⟨_, ht, -⟩ := edgePath_mem_Ioo h h20 h21; rw [ht] at heq; cases heq
    · obtain ⟨_, ht₁, hcx₁, -⟩ := edgePath_mem_Ioo h h10 h11; rw [ht₁] at heq
      rcases eq_or_lt_of_le s₂.2.1 with h20 | h20
      · rw [show s₂ = 0 from Subtype.ext h20.symm, (edgePath G h).source] at heq; cases heq
      · rcases eq_or_lt_of_le s₂.2.2 with h21 | h21
        · rw [show s₂ = 1 from Subtype.ext h21, (edgePath G h).target] at heq; cases heq
        · obtain ⟨_, ht₂, hcx₂, -⟩ := edgePath_mem_Ioo h h20 h21
          rw [ht₂] at heq; cases heq; exact Subtype.ext (hcx₁.symm.trans hcx₂)

/-- The range of `GraphTop.edgePath G h` is the closed edge `edgeClosed ⟨s(x, y), h⟩`. -/
theorem range_edgePath {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    Set.range (GraphTop.edgePath G h) = edgeClosed ⟨s(x, y), h⟩ := by
  ext p; constructor
  · rintro ⟨s, rfl⟩
    rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · rw [show s = 0 from Subtype.ext h0.symm, (edgePath G h).source, vertex_mem_edgeClosed_iff]
      exact Sym2.mem_mk_left x y
    · rcases eq_or_lt_of_le s.2.2 with h1 | h1
      · rw [show s = 1 from Subtype.ext h1, (edgePath G h).target, vertex_mem_edgeClosed_iff]
        exact Sym2.mem_mk_right x y
      · obtain ⟨_, ht, -⟩ := edgePath_mem_Ioo h h0 h1; rw [ht, edgePoint_mem_edgeClosed_iff]
  · intro hp
    cases p with
    | vertex v =>
      rw [vertex_mem_edgeClosed_iff, Sym2.mem_iff] at hp
      rcases hp with rfl | rfl
      · exact ⟨(0 : I), (edgePath G h).source⟩
      · exact ⟨(1 : I), (edgePath G h).target⟩
    | edgePoint e' t =>
      rw [edgePoint_mem_edgeClosed_iff] at hp; subst hp
      let s : I := ⟨edgeCoord ⟨s(x, y), h⟩ x t,
        (edgeCoord_pos _ _ _).le, (edgeCoord_lt_one _ _ _).le⟩
      obtain ⟨t', ht', hcx', -⟩ :=
        edgePath_mem_Ioo h (s := s) (edgeCoord_pos _ _ _) (edgeCoord_lt_one _ _ _)
      refine ⟨s, ?_⟩; rw [ht']; congr 1; apply Subtype.ext; classical
      have hc : edgeCoord ⟨s(x, y), h⟩ x t' = edgeCoord ⟨s(x, y), h⟩ x t := hcx'
      dsimp only [edgeCoord] at hc; split_ifs at hc <;> linarith
    | endPt ω => exact (endPt_notMem_edgeClosed _ _ hp).elim

/-- Property (T2), arc traversal: if an injective path `A` in $|G|$ meets $\mathring{e}$ at `t₀`
while its endpoints lie outside $\mathring{e}$, then `A ⁻¹' edgeInterior e` is an open interval
`(a, b)` containing `t₀` whose endpoints map bijectively onto the two endpoints of `e`. -/
theorem arc_edge_traversal {G : SimpleGraph V} {p q : GraphTop G} {A : _root_.Path p q}
    (hA : Function.Injective A) {e : G.edgeSet}
    (h0 : A 0 ∉ edgeInterior e) (h1 : A 1 ∉ edgeInterior e) {t₀ : I} (ht₀ : A t₀ ∈ edgeInterior e) :
    ∃ a b : I, a < t₀ ∧ t₀ < b ∧
      A ⁻¹' edgeInterior e = Set.Ioo a b ∧
      ({A a, A b} : Set (GraphTop G)) =
        {GraphTop.vertex (edgeFst e), GraphTop.vertex (edgeSnd e)} ∧
      A a ≠ A b := by
  classical
  let U : Set I := A ⁻¹' edgeInterior e
  have hU : IsOpen U := (isOpen_edgeInterior e).preimage A.continuous
  obtain ⟨a, ⟨haU, ha_le⟩, ha_max⟩ :=
    (hU.isClosed_compl.inter isClosed_Iic).isCompact.exists_isGreatest ⟨0, h0, t₀.2.1⟩
  obtain ⟨b, ⟨hbU, hb_ge⟩, hb_min⟩ :=
    (hU.isClosed_compl.inter isClosed_Ici).isCompact.exists_isLeast ⟨1, h1, t₀.2.2⟩
  have ha_lt : a < t₀ := lt_of_le_of_ne ha_le fun h ↦ haU (h ▸ ht₀)
  have hb_gt : t₀ < b := lt_of_le_of_ne hb_ge fun h ↦ hbU (h.symm ▸ ht₀)
  have hab : a < b := ha_lt.trans hb_gt
  have hIoo_sub : Set.Ioo a b ⊆ U := fun s ⟨has, hsb⟩ ↦ by_contra fun hsU ↦
    (le_or_gt s t₀).elim (fun hle ↦ has.not_ge (ha_max ⟨hsU, hle⟩))
      (fun hgt ↦ hsb.not_ge (hb_min ⟨hsU, hgt.le⟩))
  have ha_cl : a ∈ closure (Set.Ioo a b) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let m : ℝ := min (((a : ℝ) + b) / 2) ((a : ℝ) + ε / 2)
    have ham : (a : ℝ) < m := lt_min (by linarith [show (a : ℝ) < b from hab]) (by linarith)
    have hmb : m < (b : ℝ) := (min_le_left _ _).trans_lt (by linarith [show (a : ℝ) < b from hab])
    refine ⟨⟨m, a.2.1.trans ham.le, hmb.le.trans b.2.2⟩, ⟨ham, hmb⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith [min_le_right (((a : ℝ) + b) / 2) ((a : ℝ) + ε / 2)]
  have hb_cl : b ∈ closure (Set.Ioo a b) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let m : ℝ := max (((a : ℝ) + b) / 2) ((b : ℝ) - ε / 2)
    have ham : (a : ℝ) < m :=
      lt_of_lt_of_le (by linarith [show (a : ℝ) < b from hab]) (le_max_left _ _)
    have hmb : m < (b : ℝ) := max_lt (by linarith [show (a : ℝ) < b from hab]) (by linarith)
    refine ⟨⟨m, a.2.1.trans ham.le, hmb.le.trans b.2.2⟩, ⟨ham, hmb⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith [le_max_right (((a : ℝ) + b) / 2) ((b : ℝ) - ε / 2)]
  have hAa_cl : A a ∈ closure (A '' Set.Ioo a b) :=
    image_closure_subset_closure_image A.continuous ⟨a, ha_cl, rfl⟩
  have hAb_cl : A b ∈ closure (A '' Set.Ioo a b) :=
    image_closure_subset_closure_image A.continuous ⟨b, hb_cl, rfl⟩
  have hAa_end : A a = .vertex (edgeFst e) ∨ A a = .vertex (edgeSnd e) :=
    (closure_edgeInterior e ▸ closure_mono (image_subset_iff.mpr hIoo_sub) hAa_cl).elim
      (fun h ↦ (haU h).elim) (by simp)
  have hAb_end : A b = .vertex (edgeFst e) ∨ A b = .vertex (edgeSnd e) :=
    (closure_edgeInterior e ▸ closure_mono (image_subset_iff.mpr hIoo_sub) hAb_cl).elim
      (fun h ↦ (hbU h).elim) (by simp)
  have hAab_ne : A a ≠ A b := fun h ↦ hab.ne (hA h)
  have hends : ({A a, A b} : Set (GraphTop G)) = {.vertex (edgeFst e), .vertex (edgeSnd e)} := by
    rcases hAa_end with h1 | h1 <;> rcases hAb_end with h2 | h2
    · exact (hAab_ne (h1.trans h2.symm)).elim
    · rw [h1, h2]
    · rw [h1, h2, pair_comm]
    · exact (hAab_ne (h1.trans h2.symm)).elim
  have hfst_cl : GraphTop.vertex (edgeFst e) ∈ closure (A '' Set.Ioo a b) :=
    ((hends.symm ▸ Or.inl rfl) : GraphTop.vertex (edgeFst e) ∈ ({A a, A b} : Set _)).elim
      (· ▸ hAa_cl) (· ▸ hAb_cl)
  have hsnd_cl : GraphTop.vertex (edgeSnd e) ∈ closure (A '' Set.Ioo a b) :=
    ((hends.symm ▸ Or.inr rfl) : GraphTop.vertex (edgeSnd e) ∈ ({A a, A b} : Set _)).elim
      (· ▸ hAa_cl) (· ▸ hAb_cl)
  have hex : ∀ s : ↥(Set.Ioo a b), ∃ t : Set.Ioo (0 : ℝ) 1, GraphTop.edgePoint e t = A s.1 :=
    fun s ↦ hIoo_sub s.2
  let g : ↥(Set.Ioo a b) → ℝ := fun s ↦ (Classical.choose (hex s)).1
  have hg_spec : ∀ s : ↥(Set.Ioo a b), GraphTop.edgePoint e (Classical.choose (hex s)) = A s.1 :=
    fun s ↦ Classical.choose_spec (hex s)
  have hg_cont : Continuous g := by
    rw [continuous_def]; intro W hW
    have hpre_eq : g ⁻¹' W = Subtype.val ⁻¹'
        (A ⁻¹' (GraphTop.edgePoint e '' (Subtype.val ⁻¹' W))) := by
      ext s; simp only [mem_preimage, mem_image]
      refine ⟨fun hs ↦ ⟨Classical.choose (hex s), hs, hg_spec s⟩, fun ⟨t, htW, htA⟩ ↦ ?_⟩
      have hteq : t = Classical.choose (hex s) := by
        have := htA.trans (hg_spec s).symm; cases this; rfl
      change (Classical.choose (hex s)).1 ∈ W; rw [← hteq]; exact htW
    rw [hpre_eq]
    exact ((isOpen_image_edgePoint e (hW.preimage continuous_subtype_val)).preimage
      A.continuous).preimage continuous_subtype_val
  have hpre_range : IsPreconnected (Set.range g) := by
    have : ConnectedSpace ↥(Set.Ioo a b) := Subtype.connectedSpace (isConnected_Ioo hab)
    exact isPreconnected_range hg_cont
  have himg_eq : edgeInterior e ⊆ A '' Set.Ioo a b := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨_, hq₁, ⟨s₁, hs₁, rfl⟩⟩ := mem_closure_iff.mp hfst_cl
      (vertexStar (edgeFst e) (fun _ ↦ (t : ℝ))) (isOpen_vertexStar _ fun _ ↦ t.2.1) rfl
    obtain ⟨_, hq₂, ⟨s₂, hs₂, rfl⟩⟩ := mem_closure_iff.mp hsnd_cl
      (vertexStar (edgeSnd e) (fun _ ↦ 1 - (t : ℝ)))
      (isOpen_vertexStar _ fun _ ↦ by linarith [t.2.2]) rfl
    have hg₁ : g ⟨s₁, hs₁⟩ < (t : ℝ) := by
      rw [← hg_spec ⟨s₁, hs₁⟩, edgePoint_mem_vertexStar_iff, edgeCoord_edgeFst] at hq₁; exact hq₁.2
    have hg₂ : (t : ℝ) < g ⟨s₂, hs₂⟩ := by
      rw [← hg_spec ⟨s₂, hs₂⟩, edgePoint_mem_vertexStar_iff, edgeCoord_edgeSnd] at hq₂
      linarith [hq₂.2]
    obtain ⟨s, hs⟩ := IsPreconnected.Icc_subset hpre_range (mem_range_self ⟨s₁, hs₁⟩)
      (mem_range_self ⟨s₂, hs₂⟩) ⟨hg₁.le, hg₂.le⟩
    exact ⟨s.1, s.2, by rw [← hg_spec s]; congr 1; exact Subtype.ext hs⟩
  refine ⟨a, b, ha_lt, hb_gt, Subset.antisymm (fun s hs ↦ ?_) hIoo_sub, hends, hAab_ne⟩
  obtain ⟨s', hs', hAs⟩ := himg_eq hs; exact (hA hAs).symm ▸ hs'

/-- Property (T3), arc departure from a vertex: if an injective path `A` in $|G|$ visits
`vertex u` at `τ < 1` and `A 1` does not lie in any open edge interior, then immediately after `τ`
the arc traverses a unique incident edge `uv` to `vertex v` at some `τ' > τ`. -/
theorem arc_traverse_after_vertex {G : SimpleGraph V} {p q : GraphTop G} {A : _root_.Path p q}
    (hA : Function.Injective A) {τ : I} (hτ : τ < 1) {u : V} (hAu : A τ = GraphTop.vertex u)
    (h1 : A 1 ∉ ⋃ e : G.edgeSet, edgeInterior e) :
    ∃ (v : V) (huv : G.Adj u v) (τ' : I), τ < τ' ∧
      A τ' = GraphTop.vertex v ∧
      ∀ s ∈ Set.Ioo τ τ', A s ∈ edgeInterior ⟨s(u, v), huv⟩ := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (((isOpen_vertexStarUniform G u).preimage A.continuous).mem_nhds
      (by rw [mem_preimage, hAu]; rfl))
  let m : ℝ := min (((τ : ℝ) + 1) / 2) ((τ : ℝ) + ε / 2)
  have hτm : (τ : ℝ) < m := lt_min (by linarith [show (τ : ℝ) < 1 from hτ]) (by linarith)
  have hm1 : m < 1 := (min_le_left _ _).trans_lt (by linarith [show (τ : ℝ) < 1 from hτ])
  let δ : I := ⟨m, τ.2.1.trans hτm.le, hm1.le⟩
  have hIoc_star : ∀ s ∈ Set.Ioc τ δ, A s ∈ vertexStarUniform G u \ {.vertex u} := by
    rintro s ⟨hτs, hsδ⟩
    exact ⟨hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (τ : ℝ) ≤ s from hτs.le))]
      linarith [show (s : ℝ) ≤ m from hsδ, min_le_right (((τ : ℝ) + 1) / 2) ((τ : ℝ) + ε / 2)]),
      fun h ↦ hτs.ne' (hA (h.trans hAu.symm))⟩
  obtain ⟨e, heδ⟩ := mem_iUnion.mp
    (vertexStarUniform_sdiff_singleton G u ▸ hIoc_star δ ⟨hτm, le_rfl⟩)
  have hIoc_he : ∀ s ∈ Set.Ioc τ δ, A s ∈ halfEdge u e := fun s hs ↦ by_contra fun hnot ↦ by
    let U₁ : Set (GraphTop G) := halfEdge u e
    let U₂ : Set (GraphTop G) := ⋃ e' ∈ ({e}ᶜ : Set G.edgeSet), halfEdge u e'
    have hcov : A '' Set.Ioc τ δ ⊆ U₁ ∪ U₂ := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨e', he'⟩ := mem_iUnion.mp (vertexStarUniform_sdiff_singleton G u ▸ hIoc_star r hr)
      by_cases h : e' = e
      · exact Or.inl (show A r ∈ halfEdge u e from h ▸ he')
      · exact Or.inr (mem_biUnion h he')
    obtain ⟨_, -, hz₁, hz₂⟩ := (isPreconnected_Ioc.image A A.continuous.continuousOn) U₁ U₂
      (isOpen_halfEdge u e) (isOpen_biUnion fun e' _ ↦ isOpen_halfEdge u e') hcov
      ⟨A δ, ⟨δ, ⟨hτm, le_rfl⟩, rfl⟩, heδ⟩ ⟨A s, ⟨s, hs, rfl⟩, (hcov ⟨s, hs, rfl⟩).resolve_left hnot⟩
    obtain ⟨e', he'ne, hze'⟩ := mem_iUnion₂.mp hz₂
    exact Set.disjoint_left.mp (pairwise_disjoint_halfEdge u (Ne.symm he'ne)) hz₁ hze'
  let A' : _root_.Path (A τ) (A 1) := A.subpath τ 1
  have hden : (0 : ℝ) < 1 - (τ : ℝ) := by linarith [show (τ : ℝ) < 1 from hτ]
  have hcomb_eq : ∀ {x : ℝ} (hx0 : (τ : ℝ) ≤ x) (hx1 : x ≤ 1),
      Icc.convexComb τ 1 ⟨(x - τ) / (1 - τ), div_nonneg (by linarith) hden.le,
        (div_le_one hden).mpr (by linarith)⟩ = ⟨x, τ.2.1.trans hx0, hx1⟩ := by
    intro x _ _
    apply Subtype.ext; simp only [Icc.coe_convexComb, Icc.coe_one]
    have h1 : (1 - (x - τ) / (1 - τ)) * (τ : ℝ) + (x - τ) / (1 - τ) * 1 =
        (τ : ℝ) + ((x - τ) / (1 - τ)) * (1 - τ) := by ring
    rw [h1, div_mul_cancel₀ _ hden.ne']; ring
  let t₀ : I := ⟨(m - (τ : ℝ)) / (1 - (τ : ℝ)),
    div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
  have hcomb_t₀ : Icc.convexComb τ 1 t₀ = δ := hcomb_eq hτm.le hm1.le
  obtain ⟨a, b, hat₀, ht₀b, hpre, hends, hA'ab⟩ := arc_edge_traversal
    ((_root_.Path.injective_subpath_iff hA τ 1).mpr hτ.ne)
    (by rw [A'.source, hAu]; exact vertex_notMem_edgeInterior e u)
    (by rw [A'.target]; exact fun h ↦ h1 (mem_iUnion.mpr ⟨e, h⟩))
    (show A (Icc.convexComb τ 1 t₀) ∈ edgeInterior e by
      rw [hcomb_t₀]; exact halfEdge_subset_edgeInterior u e heδ)
  have ha0 : a = 0 := by_contra fun hane ↦ by
    have ha_pos : (0 : I) < a := lt_of_le_of_ne a.2.1 (Ne.symm hane)
    have hcomb_mem : Icc.convexComb τ 1 a ∈ Set.Ioc τ δ := ⟨by
      rw [← Subtype.coe_lt_coe, Icc.coe_convexComb, Icc.coe_one]
      nlinarith [show (0 : ℝ) < a from ha_pos, hden], by
      rw [← Subtype.coe_le_coe, ← hcomb_t₀, Icc.coe_convexComb, Icc.coe_convexComb, Icc.coe_one]
      nlinarith [show (a : ℝ) < t₀ from hat₀, hden]⟩
    exact lt_irrefl a ((hpre ▸ halfEdge_subset_edgeInterior u e (hIoc_he _ hcomb_mem) :
      a ∈ Set.Ioo a b).1)
  subst ha0
  have hA'0_eq : A' 0 = .vertex u := A'.source.trans hAu
  let τ' : I := Icc.convexComb τ 1 b
  have hA'b_mem : A' b ∈ ({.vertex (edgeFst e), .vertex (edgeSnd e)} : Set (GraphTop G)) := by
    rw [← hends]; exact Or.inr rfl
  have hAu_mem : GraphTop.vertex u ∈ ({.vertex (edgeFst e), .vertex (edgeSnd e)} :
      Set (GraphTop G)) := by rw [← hends, ← hA'0_eq]; exact Or.inl rfl
  obtain ⟨v, hv_adj, hv_eq, he_eq⟩ :
      ∃ (v : V) (hv_adj : G.Adj u v), A' b = .vertex v ∧ e = ⟨s(u, v), hv_adj⟩ := by
    rcases hAu_mem with hu1 | hu2
    · have huf : u = edgeFst e := GraphTop.vertex.inj hu1
      rcases hA'b_mem with hb1 | hb2
      · exact (hA'ab (hA'0_eq.trans (hu1.trans hb1.symm))).elim
      · exact ⟨edgeSnd e, huf ▸ edgeFst_adj_edgeSnd e, hb2,
          Subtype.ext (show e.1 = s(u, edgeSnd e) by rw [huf, edgeFst_snd_eq e])⟩
    · have hus : u = edgeSnd e := GraphTop.vertex.inj hu2
      rcases hA'b_mem with hb1 | hb2
      · exact ⟨edgeFst e, hus ▸ (edgeFst_adj_edgeSnd e).symm, hb1,
          Subtype.ext (show e.1 = s(u, edgeFst e) by rw [hus, Sym2.eq_swap, edgeFst_snd_eq e])⟩
      · exact (hA'ab (hA'0_eq.trans (hu2.trans hb2.symm))).elim
  refine ⟨v, hv_adj, τ', by
      rw [← Subtype.coe_lt_coe, Icc.coe_convexComb, Icc.coe_one]
      nlinarith [show (0 : ℝ) < b from hat₀.trans ht₀b, hden],
    hv_eq, fun s ⟨hτs, hsτ'⟩ ↦ ?_⟩
  let r : I := ⟨((s : ℝ) - τ) / (1 - τ),
    div_nonneg (by linarith [show (τ : ℝ) < s from hτs]) hden.le,
    (div_le_one hden).mpr (by linarith [s.2.2])⟩
  have hrb : r < b := by
    rw [← Subtype.coe_lt_coe]; change ((s : ℝ) - τ) / (1 - τ) < (b : ℝ)
    rw [div_lt_iff₀ hden]; have hlt : (s : ℝ) < (τ' : ℝ) := hsτ'
    simp only [τ', Icc.coe_convexComb, Icc.coe_one] at hlt; linarith
  have hr_mem : r ∈ A' ⁻¹' edgeInterior e := by
    rw [hpre]; exact ⟨div_pos (by linarith [show (τ : ℝ) < s from hτs]) hden, hrb⟩
  change A (Icc.convexComb τ 1 r) ∈ edgeInterior e at hr_mem
  rw [hcomb_eq (show (τ : ℝ) ≤ s from hτs.le) s.2.2, he_eq] at hr_mem
  exact hr_mem

end EdgeAndArcProperties

end GraphTop

/-! ### 5. Regions and the Jumping-Arc Lemma -/

section Regions

variable {V : Type u} {G : SimpleGraph V} {C : Set V}

/-- A *region* of $G$ is a vertex set $C \subseteq V$ inducing a connected subgraph whose
external neighborhood $N(C) = \{u \notin C \mid \exists v \in C, G.\mathrm{Adj}\ u\ v\}$ is
finite. -/
@[expose] def IsRegion (G : SimpleGraph V) (C : Set V) : Prop :=
  (G.induce C).Connected ∧ {u : V | u ∉ C ∧ ∃ v ∈ C, G.Adj u v}.Finite

lemma isRegion_def (G : SimpleGraph V) (C : Set V) :
    IsRegion G C = ((G.induce C).Connected ∧ {u : V | u ∉ C ∧ ∃ v ∈ C, G.Adj u v}.Finite) := rfl

@[grind =] lemma isRegion_iff :
    IsRegion G C ↔ (G.induce C).Connected ∧ {u : V | u ∉ C ∧ ∃ v ∈ C, G.Adj u v}.Finite :=
  Iff.rfl

/-- Every region $C$ is a connected component of $G - N(C)$. -/
theorem IsRegion.exists_componentCompl (hC : IsRegion G C) :
    ∃ D : G.ComponentCompl {u : V | u ∉ C ∧ ∃ v ∈ C, G.Adj u v}, (D : Set V) = C := by
  let X : Set V := {u : V | u ∉ C ∧ ∃ v ∈ C, G.Adj u v}
  obtain ⟨c₀, hc₀⟩ := hC.1.nonempty
  refine ⟨G.componentComplMk (fun h ↦ h.1 hc₀), Subset.antisymm ?_ ?_⟩
  · rintro x ⟨_, hx⟩; obtain ⟨w⟩ := ConnectedComponent.exact hx.symm
    have hstep : ∀ {a b : ↥Xᶜ}, (G.induce Xᶜ).Walk a b → a.1 ∈ C → b.1 ∈ C := by
      intro a b p ha; induction p with
      | nil => exact ha
      | @cons a₁ a₂ _ hadj _ ih =>
        exact ih (by_contra fun hnot ↦ a₂.2 ⟨hnot, a₁.1, ha, hadj.symm⟩)
    exact hstep w hc₀
  · intro c hc; obtain ⟨w⟩ := hC.1 ⟨c₀, hc₀⟩ ⟨c, hc⟩
    exact ⟨fun h ↦ h.1 hc, ConnectedComponent.sound
      (w.map (⟨fun v ↦ ⟨v.1, fun h ↦ h.1 v.2⟩, id⟩ : G.induce C →g G.induce Xᶜ)).reachable.symm⟩

/-- The open region $\hat{C} \subseteq |G|$ associated to $C \subseteq V$. -/
noncomputable def regionHat (G : SimpleGraph V) (C : Set V) : Set (GraphTop G) :=
  {p | match p with
    | .vertex v => v ∈ C
    | .edgePoint e _ => GraphTop.edgeFst e ∈ C ∨ GraphTop.edgeSnd e ∈ C
    | .endPt ω => ∃ r : G.Ray, r.toEnd = ω ∧ ∃ N : ℕ, ∀ n ≥ N, r.1 n ∈ C}

lemma regionHat_def (G : SimpleGraph V) (C : Set V) :
    regionHat G C = {p | match p with
      | .vertex v => v ∈ C
      | .edgePoint e _ => GraphTop.edgeFst e ∈ C ∨ GraphTop.edgeSnd e ∈ C
      | .endPt ω => ∃ r : G.Ray, r.toEnd = ω ∧ ∃ N : ℕ, ∀ n ≥ N, r.1 n ∈ C} := by rfl

@[simp, grind =] lemma vertex_mem_regionHat_iff {v : V} :
    GraphTop.vertex v ∈ regionHat G C ↔ v ∈ C := Iff.rfl

@[simp, grind =] lemma edgePoint_mem_regionHat_iff {e : G.edgeSet} {t : Set.Ioo (0 : ℝ) 1} :
    GraphTop.edgePoint e t ∈ regionHat G C ↔
      GraphTop.edgeFst e ∈ C ∨ GraphTop.edgeSnd e ∈ C := Iff.rfl

@[grind =] lemma endPt_mem_regionHat_iff {ω : G.GraphEnd} :
    GraphTop.endPt ω ∈ regionHat G C ↔
      ∃ r : G.Ray, r.toEnd = ω ∧ ∃ N : ℕ, ∀ n ≥ N, r.1 n ∈ C := Iff.rfl

/-- For a region $C$, an end $\omega$ lies in $\hat{C}$ iff its component outside $N(C)$ is $C$. -/
theorem IsRegion.endPt_mem_regionHat_iff (hC : IsRegion G C) (ω : G.GraphEnd) :
    GraphTop.endPt ω ∈ regionHat G C ↔ (ω.endComponent hC.2 : Set V) = C := by
  obtain ⟨D, hD⟩ := hC.exists_componentCompl
  constructor
  · rintro ⟨r, rfl, N, hN⟩
    have hrD : r.endComponent hC.2 = D :=
      (r.endComponent_eq_iff hC.2).mpr ⟨N, fun n hn ↦ by
        change r.1 n ∈ (D : Set V); rw [hD]; exact hN n hn⟩
    exact (by rw [GraphEnd.endComponent_toEnd, hrD] :
      (r.toEnd.endComponent hC.2 : Set V) = D).trans hD
  · intro heq
    induction ω using GraphEnd.ind with
    | h r => obtain ⟨N, hN⟩ := r.eventually_mem_endComponent hC.2
             exact ⟨r, rfl, N, fun n hn ↦ heq ▸ hN n hn⟩

/-- **Jumping-arc lemma (openness)**: for any region $C$ of $G$, $\hat{C}$ is open in $|G|$. -/
theorem IsRegion.isOpen_regionHat (hC : IsRegion G C) : IsOpen (regionHat G C) := by
  classical
  rw [GraphTop.isOpen_iff]
  refine ⟨fun e ↦ ?_, fun v hv e hve ↦ ?_, fun ω hω ↦ ?_⟩
  · by_cases h : GraphTop.edgeFst e ∈ C ∨ GraphTop.edgeSnd e ∈ C
    · convert isOpen_univ using 1; ext t; simp [h]
    · convert isOpen_empty using 1; ext t; simp [h]
  · rw [vertex_mem_regionHat_iff] at hv
    refine ⟨1, zero_lt_one, fun _ _ ↦ ?_⟩
    rcases GraphTop.mem_edge_iff.mp hve with rfl | rfl
    · exact Or.inl hv
    · exact Or.inr hv
  · have hcomp : (ω.endComponent hC.2 : Set V) = C := (hC.endPt_mem_regionHat_iff ω).mp hω
    refine ⟨{u : V | u ∉ C ∧ ∃ v ∈ C, G.Adj u v}, hC.2, fun y hy ↦ hcomp ▸ hy,
      fun η hη ↦ (hC.endPt_mem_regionHat_iff η).mpr (by rw [hη, hcomp]),
      fun e h1 _ _ ↦ Or.inl (hcomp ▸ h1),
      fun e y hy _ _ heq ↦ ⟨1, zero_lt_one, fun _ _ ↦ ?_⟩⟩
    have hyC : y ∈ C := hcomp ▸ hy
    rcases GraphTop.edge_eq_iff.mp heq with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact Or.inr hyC
    · exact Or.inl hyC

/-- **Jumping-arc lemma (closure bound)**: for any region $C$ of $G$, the closure of $\hat{C}$ in
$|G|$ is contained in $\hat{C} \cup N(C)$. -/
theorem IsRegion.closure_regionHat_subset (hC : IsRegion G C) :
    closure (regionHat G C) ⊆
      regionHat G C ∪ GraphTop.vertex '' {u : V | u ∉ C ∧ ∃ v ∈ C, G.Adj u v} := by
  let X : Set V := {u : V | u ∉ C ∧ ∃ v ∈ C, G.Adj u v}
  obtain ⟨D, hD⟩ := hC.exists_componentCompl
  intro p hp; by_contra hnot
  have hnotC : p ∉ regionHat G C := fun h ↦ hnot (Or.inl h)
  have hnotX : p ∉ GraphTop.vertex '' X := fun h ↦ hnot (Or.inr h)
  cases p with
  | vertex u =>
    have huC : u ∉ C := hnotC
    have huX : u ∉ X := fun h ↦ hnotX ⟨u, h, rfl⟩
    obtain ⟨q, hq₁, hq₂⟩ := mem_closure_iff.mp hp
      (GraphTop.vertexStarUniform G u) (GraphTop.isOpen_vertexStarUniform G u) rfl
    cases q with
    | vertex v =>
      rw [GraphTop.vertexStarUniform, GraphTop.vertex_mem_vertexStar_iff] at hq₁
      subst hq₁; exact huC hq₂
    | edgePoint e t =>
      rcases hq₂ with h1 | h2
      · exact huX ⟨huC, GraphTop.edgeFst e, h1,
          (GraphTop.mem_edge_iff.mp hq₁.1).resolve_left (fun h ↦ huC (h ▸ h1)) ▸
            (GraphTop.edgeFst_adj_edgeSnd e).symm⟩
      · exact huX ⟨huC, GraphTop.edgeSnd e, h2,
          (GraphTop.mem_edge_iff.mp hq₁.1).resolve_right (fun h ↦ huC (h ▸ h2)) ▸
            GraphTop.edgeFst_adj_edgeSnd e⟩
    | endPt _ => exact hq₁
  | edgePoint e t =>
    obtain ⟨_, ⟨_, rfl⟩, hq₂⟩ :=
      mem_closure_iff.mp hp (GraphTop.edgeInterior e) (GraphTop.isOpen_edgeInterior e) ⟨t, rfl⟩
    exact hnotC hq₂
  | endPt ω =>
    have hcomp_ne : ω.endComponent hC.2 ≠ D := fun h ↦
      hnotC ((hC.endPt_mem_regionHat_iff ω).mpr (by rw [h, hD]))
    have hdisjCD : Disjoint (ω.endComponent hC.2 : Set V) C := by
      have hp' : Disjoint (ω.endComponent hC.2 : Set V) (D : Set V) :=
        ComponentCompl.pairwise_disjoint hcomp_ne
      rwa [hD] at hp'
    obtain ⟨q, hq₁, hq₂⟩ := mem_closure_iff.mp hp
      (GraphTop.endNbhd X hC.2 ω (fun _ ↦ 1 / 2))
      (GraphTop.isOpen_endNbhd X hC.2 ω (fun _ ↦ by norm_num)) rfl
    cases q with
    | vertex y => exact Set.disjoint_left.mp hdisjCD hq₁ hq₂
    | endPt η =>
      exact hcomp_ne (ComponentCompl.coe_inj.mp
        (hq₁.symm ▸ ((hC.endPt_mem_regionHat_iff η).mp hq₂).trans hD.symm))
    | edgePoint e t =>
      obtain ⟨v, hve, hvC⟩ : ∃ v ∈ e.1, v ∈ C := by
        rcases hq₂ with h1 | h2
        · exact ⟨GraphTop.edgeFst e, GraphTop.edgeFst_mem e, h1⟩
        · exact ⟨GraphTop.edgeSnd e, GraphTop.edgeSnd_mem e, h2⟩
      rcases hq₁ with ⟨h1, h2⟩ | ⟨y, hyC, x, hxX, heq, -⟩
      · rcases GraphTop.mem_edge_iff.mp hve with rfl | rfl
        · exact Set.disjoint_left.mp hdisjCD h1 hvC
        · exact Set.disjoint_left.mp hdisjCD h2 hvC
      · rw [heq, Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact hxX.1 hvC
        · exact Set.disjoint_left.mp hdisjCD hyC hvC

/-- **Jumping-arc lemma**: every preconnected subset $Y \subseteq |G| \setminus N(C)$ meeting
$\hat{C}$ for a region $C$ is contained in $\hat{C}$. -/
theorem IsRegion.subset_regionHat_of_isPreconnected (hC : IsRegion G C)
    {Y : Set (GraphTop G)} (hY : IsPreconnected Y)
    (hdisj : Disjoint Y (GraphTop.vertex '' {u : V | u ∉ C ∧ ∃ v ∈ C, G.Adj u v}))
    (hmeet : (Y ∩ regionHat G C).Nonempty) : Y ⊆ regionHat G C :=
  fun y hy ↦ by_contra fun hy_not ↦ by
    have hcov : Y ⊆ regionHat G C ∪ (closure (regionHat G C))ᶜ := fun z hz ↦ by
      by_cases hcl : z ∈ closure (regionHat G C)
      · exact Or.inl ((hC.closure_regionHat_subset hcl).resolve_right fun hX ↦
          Set.disjoint_left.mp hdisj hz hX)
      · exact Or.inr hcl
    obtain ⟨_, -, hz₁, hz₂⟩ := hY _ _ hC.isOpen_regionHat isClosed_closure.isOpen_compl hcov
      hmeet ⟨y, hy, (hcov hy).resolve_left hy_not⟩
    exact hz₂ (subset_closure hz₁)

/-- Contrapositive jumping-arc lemma: if a preconnected set $Y \subseteq |G|$ meets $\hat{C}$
without being contained in $\hat{C}$, then $Y$ contains a vertex of $N(C)$. -/
theorem IsRegion.exists_boundary_mem_of_isPreconnected (hC : IsRegion G C)
    {Y : Set (GraphTop G)} (hY : IsPreconnected Y)
    (hmeet : (Y ∩ regionHat G C).Nonempty) (hnot : ¬ Y ⊆ regionHat G C) :
    ∃ u ∈ {u : V | u ∉ C ∧ ∃ v ∈ C, G.Adj u v}, GraphTop.vertex u ∈ Y := by
  by_contra h; push Not at h
  exact hnot (hC.subset_regionHat_of_isPreconnected hY
    (Set.disjoint_left.mpr fun _ hy ⟨u, hu, heq⟩ ↦ h u hu (heq ▸ hy)) hmeet)

end Regions

/-! ### 6. Topological Spanning Trees -/

section TopologicalSpanningTrees

variable {V : Type u} {G : SimpleGraph V}

/-- A *topological spanning tree* of $G$ (Diestel--Kühn) is a path-connected subspace
$Z \subseteq |G|$ containing every vertex and every end of $G$, containing every closed edge
whose interior it meets, and containing no Jordan curve. -/
def IsTopologicalSpanningTree (G : SimpleGraph V) (Z : Set (GraphTop G)) : Prop :=
  IsPathConnected Z ∧
    (∀ v : V, GraphTop.vertex v ∈ Z) ∧
    (∀ ω : G.GraphEnd, GraphTop.endPt ω ∈ Z) ∧
    (∀ e : G.edgeSet, (Z ∩ GraphTop.edgeInterior e).Nonempty → GraphTop.edgeClosed e ⊆ Z) ∧
    (∀ C ⊆ Z, ¬ TauCeti.IsJordanCurve C)

lemma isTopologicalSpanningTree_def (G : SimpleGraph V) (Z : Set (GraphTop G)) :
    IsTopologicalSpanningTree G Z =
      (IsPathConnected Z ∧
        (∀ v : V, GraphTop.vertex v ∈ Z) ∧
        (∀ ω : G.GraphEnd, GraphTop.endPt ω ∈ Z) ∧
        (∀ e : G.edgeSet, (Z ∩ GraphTop.edgeInterior e).Nonempty → GraphTop.edgeClosed e ⊆ Z) ∧
        (∀ C ⊆ Z, ¬ TauCeti.IsJordanCurve C)) := by rfl

@[grind =] lemma isTopologicalSpanningTree_iff {Z : Set (GraphTop G)} :
    IsTopologicalSpanningTree G Z ↔
      IsPathConnected Z ∧
        (∀ v : V, GraphTop.vertex v ∈ Z) ∧
        (∀ ω : G.GraphEnd, GraphTop.endPt ω ∈ Z) ∧
        (∀ e : G.edgeSet, (Z ∩ GraphTop.edgeInterior e).Nonempty → GraphTop.edgeClosed e ⊆ Z) ∧
        (∀ C ⊆ Z, ¬ TauCeti.IsJordanCurve C) := Iff.rfl

/-- If every path-connected subspace of $|G|$ containing all vertices and ends contains a Jordan
curve, then $|G|$ admits no topological spanning tree. -/
theorem not_isTopologicalSpanningTree_of_forall_exists_circle
    (h : ∀ Z : Set (GraphTop G), IsPathConnected Z →
      (∀ v : V, GraphTop.vertex v ∈ Z) → (∀ ω : G.GraphEnd, GraphTop.endPt ω ∈ Z) →
      ∃ C ⊆ Z, TauCeti.IsJordanCurve C) :
    ∀ Z : Set (GraphTop G), ¬ IsTopologicalSpanningTree G Z :=
  fun Z hZ ↦ let ⟨C, hCZ, hC⟩ := h Z hZ.1 hZ.2.1 hZ.2.2.1; hZ.2.2.2.2 C hCZ hC

end TopologicalSpanningTrees

/-! ### 7. Nontrivial Witnesses -/

section Witnesses

private lemma adj_hasse_nat_iff {m n : ℕ} : (hasse ℕ).Adj m n ↔ m + 1 = n ∨ n + 1 = m := by
  simp only [hasse_adj, covBy_iff_lt_and_eq_or_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hc⟩ ↦ .inl (by have := hc (m + 1) (by omega) (by omega); omega))
      (fun ⟨_, hc⟩ ↦ .inr (by have := hc (n + 1) (by omega) (by omega); omega)),
    fun h ↦ h.elim (fun _ ↦ .inl ⟨by omega, fun _ _ _ ↦ by omega⟩)
      (fun _ ↦ .inr ⟨by omega, fun _ _ _ ↦ by omega⟩)⟩

/-- Positive region witness on `hasse ℕ`: `[1, ∞)` is a region with boundary `{0}`. -/
theorem isRegion_Ici_one_hasse_nat : IsRegion (hasse ℕ) (Set.Ici 1) := by
  refine ⟨(connected_iff _).mpr ⟨?_, ⟨⟨1, Set.mem_Ici.mpr le_rfl⟩⟩⟩, ?_⟩
  · have h1 : ∀ k : ℕ, ((hasse ℕ).induce (Set.Ici 1)).Reachable ⟨1, Set.mem_Ici.mpr le_rfl⟩
        ⟨k + 1, Set.mem_Ici.mpr (Nat.le_add_left 1 k)⟩ := fun k ↦ by
      induction k with
      | zero => exact .refl _
      | succ k ih => exact ih.trans (Adj.reachable (adj_hasse_nat_iff.mpr (.inl rfl)))
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨ka, rfl⟩ := Nat.exists_eq_add_of_le' ha
    obtain ⟨kb, rfl⟩ := Nat.exists_eq_add_of_le' hb
    exact (h1 ka).symm.trans (h1 kb)
  · refine (Set.finite_singleton (0 : ℕ)).subset fun u ⟨hu, v, hv, hadj⟩ ↦ ?_
    simp only [Set.mem_Ici, not_le] at hu hv
    rcases adj_hasse_nat_iff.mp hadj with _h | _h <;> rw [Set.mem_singleton_iff] <;> omega

/-- Negative region witness on `completeGraph ℕ`: the even integers have infinite boundary. -/
theorem not_isRegion_even_completeGraph_nat : ¬ IsRegion (completeGraph ℕ) {n : ℕ | Even n} := by
  intro hreg
  have hsub : Set.range (fun k : ℕ ↦ 2 * k + 1) ⊆
      {u : ℕ | u ∉ {n : ℕ | Even n} ∧ ∃ v ∈ {n : ℕ | Even n}, (completeGraph ℕ).Adj u v} := by
    rintro _ ⟨k, rfl⟩; refine ⟨by simp, 0, ⟨0, rfl⟩, by simp⟩
  exact (Set.infinite_range_of_injective fun a b h ↦ by omega) (hreg.2.subset hsub)

/-- Positive topological spanning tree witness: `|completeGraph (Fin 2)|` is a topological
spanning tree. -/
theorem isTopologicalSpanningTree_univ_completeGraph_fin2 :
    IsTopologicalSpanningTree (completeGraph (Fin 2)) Set.univ := by
  let G := completeGraph (Fin 2)
  have h01 : G.Adj (0 : Fin 2) 1 := by decide
  let γ := GraphTop.edgePath G h01
  have hγ_inj : Function.Injective γ := GraphTop.injective_edgePath h01
  have hγ_range : Set.range γ = Set.univ := by
    rw [GraphTop.range_edgePath h01]; ext p; simp only [mem_univ, iff_true]
    cases p with
    | vertex v => rw [GraphTop.vertex_mem_edgeClosed_iff, Sym2.mem_iff]; fin_cases v <;> simp
    | edgePoint e _ =>
      rw [GraphTop.edgePoint_mem_edgeClosed_iff]; apply Subtype.ext
      rcases e with ⟨e1, he⟩
      induction e1 using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := he
        fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | rfl | exact Sym2.eq_swap
    | endPt ω => exact (isEmpty_graphEnd_of_finite G).elim ω
  refine ⟨?_, fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ _ _ ↦ trivial, ?_⟩
  · refine ⟨γ 0, trivial, fun y _ ↦ ?_⟩
    have hy : y ∈ Set.range γ := by rw [hγ_range]; exact trivial
    obtain ⟨t, rfl⟩ := hy
    exact ⟨γ.subpath 0 t, fun _ ↦ trivial⟩
  · intro C _ hC
    let eFull : GraphTop G ≃ₜ I :=
      ((Homeomorph.Set.univ (GraphTop G)).symm.trans (Homeomorph.setCongr hγ_range).symm).trans
        (γ.rangeHomeomorph hγ_inj).symm
    let C' : Set ℝ := Subtype.val '' (eFull '' C)
    have hC'sub : C' ⊆ Set.Icc (0 : ℝ) 1 := fun _ ⟨t, _, h⟩ ↦ h ▸ t.2
    have hC'jc : TauCeti.IsJordanCurve C' := by
      rw [TauCeti.isJordanCurve_iff] at hC ⊢; obtain ⟨hcirc⟩ := hC
      let h2 : ↥(eFull '' C) ≃ₜ ↥C' :=
        { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨⟨y.1, hC'sub y.2⟩, by
            rcases y.2 with ⟨t, ht, hty⟩
            exact (show (⟨y.1, hC'sub y.2⟩ : I) = t from Subtype.ext hty.symm) ▸ ht⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl
          continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := Continuous.subtype_mk
            (continuous_subtype_val.subtype_mk fun y ↦ hC'sub y.2)
            fun y ↦ by
              rcases y.2 with ⟨t, ht, hty⟩
              exact (show (⟨y.1, hC'sub y.2⟩ : I) = t from Subtype.ext hty.symm) ▸ ht }
      exact ⟨(hcirc.symm.trans ((eFull.image C).trans h2)).symm⟩
    exact _root_.Path.no_isJordanCurve_Icc_and_unique_arc_real.1 C' hC'sub hC'jc

/-- Negative topological spanning tree witness: `|completeGraph (Fin 3)|` contains a triangle
Jordan curve. -/
theorem not_isTopologicalSpanningTree_univ_completeGraph_fin3 :
    ¬ IsTopologicalSpanningTree (completeGraph (Fin 3)) Set.univ := by
  intro htst
  let G := completeGraph (Fin 3)
  have h01 : G.Adj (0 : Fin 3) 1 := by decide
  have h02 : G.Adj (0 : Fin 3) 2 := by decide
  have h21 : G.Adj (2 : Fin 3) 1 := by decide
  let α₁ := GraphTop.edgePath G h01
  let β₁ := GraphTop.edgePath G h02
  let β₂ := GraphTop.edgePath G h21
  let α₂ := β₁.trans β₂
  have hβ_meet : ∀ {s₁ s₂ : I}, β₁ s₁ = β₂ s₂ → s₁ = 1 ∧ s₂ = 0 := by
    intro s₁ s₂ heq
    have hm₁ : β₁ s₁ ∈ GraphTop.edgeClosed ⟨s(0, 2), h02⟩ :=
      GraphTop.range_edgePath h02 ▸ mem_range_self s₁
    have hm₂ : β₁ s₁ ∈ GraphTop.edgeClosed ⟨s(2, 1), h21⟩ :=
      heq ▸ GraphTop.range_edgePath h21 ▸ mem_range_self s₂
    cases hval : β₁ s₁ with
    | vertex v =>
      rw [hval, GraphTop.vertex_mem_edgeClosed_iff, Sym2.mem_iff] at hm₁ hm₂
      have hv2 : v = 2 := by
        rcases hm₁ with rfl | rfl <;> rcases hm₂ with h | h <;> first | rfl | cases h
      subst hv2
      exact ⟨GraphTop.injective_edgePath h02 (hval.trans β₁.target.symm),
        GraphTop.injective_edgePath h21 ((heq.symm.trans hval).trans β₂.source.symm)⟩
    | edgePoint e t =>
      rw [hval, GraphTop.edgePoint_mem_edgeClosed_iff] at hm₁ hm₂
      have : s((0 : Fin 3), 2) = s(2, 1) := congrArg Subtype.val (hm₁.symm.trans hm₂)
      simp at this
    | endPt ω => rw [hval] at hm₁; exact (GraphTop.endPt_notMem_edgeClosed _ _ hm₁).elim
  have hα₂_inj : Function.Injective α₂ := by
    intro s t hst
    rw [_root_.Path.trans_apply β₁ β₂ s, _root_.Path.trans_apply β₁ β₂ t] at hst
    by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [hs, ht, ↓reduceDIte] at hst
      have harg := congrArg Subtype.val (GraphTop.injective_edgePath h02 hst)
      exact Subtype.ext (by dsimp at harg; linarith)
    · simp only [hs, ht, ↓reduceDIte] at hst
      obtain ⟨h1, h2⟩ := hβ_meet hst
      have h1' := congrArg Subtype.val h1; have h2' := congrArg Subtype.val h2
      dsimp at h1' h2'; linarith
    · simp only [hs, ht, ↓reduceDIte] at hst
      obtain ⟨h1, h2⟩ := hβ_meet hst.symm
      have h1' := congrArg Subtype.val h1; have h2' := congrArg Subtype.val h2
      dsimp at h1' h2'; linarith
    · simp only [hs, ht, ↓reduceDIte] at hst
      have harg := congrArg Subtype.val (GraphTop.injective_edgePath h21 hst)
      exact Subtype.ext (by dsimp at harg; linarith)
  have hne : Set.range α₁ ≠ Set.range α₂ := by
    intro heq
    have h2 : GraphTop.vertex (2 : Fin 3) ∈ Set.range α₂ := by
      rw [_root_.Path.trans_range]; exact Or.inl ⟨1, β₁.target⟩
    rw [← heq, GraphTop.range_edgePath h01, GraphTop.vertex_mem_edgeClosed_iff, Sym2.mem_iff] at h2
    rcases h2 with h | h <;> cases h
  obtain ⟨C, -, hC⟩ :=
    _root_.Path.exists_isJordanCurve_of_range_ne (GraphTop.injective_edgePath h01) hα₂_inj hne
  exact htst.2.2.2.2 C (subset_univ C) hC

end Witnesses

end PaperLib.SimpleGraph
