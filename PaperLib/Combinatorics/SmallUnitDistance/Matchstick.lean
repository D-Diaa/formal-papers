module

public import PaperLib.Combinatorics.Grid.ArchimedeanGrid.TriangularSubgrids
public import PaperLib.Combinatorics.SmallUnitDistance.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Models
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Combinatorics.SmallUnitDistance.PlanarObstruction
import PaperLib.Combinatorics.SmallUnitDistance.SmallOrder
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Matchstick Graphs, Penny Graphs, and Harborth's Conjecture

This module formalizes planar straight-line unit-distance drawings (matchstick graphs) and
unit-disk contact graphs (penny graphs) in `ℂ`, proves the packing theorem showing that every
unit-disk packing automatically yields a planar matchstick drawing, realizes induced subgraphs of
the triangular lattice as penny graphs, defines `SimpleGraph.maxMatchstickEdges`, evaluates it for
`n ≤ 3` alongside $K_4$ and $K_{3,3}$ obstructions, and states Harborth's (1986) conjecture.

## Main declarations

- `SimpleGraph.IsMatchstickDrawing`, `SimpleGraph.isMatchstickDrawing_iff_segment`,
  `SimpleGraph.IsMatchstickGraph`, `SimpleGraph.IsMatchstickDrawing.map_affineIsometry`,
  `SimpleGraph.IsMatchstickDrawing.comp_isometryEquiv`
- `SimpleGraph.IsPennyDrawing`, `SimpleGraph.isPennyDrawing_iff_packing`,
  `SimpleGraph.IsPennyGraph`, `SimpleGraph.triangularLatticeGraph_induce_isPennyGraph`
- `SimpleGraph.maxMatchstickEdges`, `SimpleGraph.maxMatchstickEdges_le_planarMaxUnitDistances`,
  `SimpleGraph.maxMatchstickEdges_zero`, `SimpleGraph.maxMatchstickEdges_one`,
  `SimpleGraph.maxMatchstickEdges_two`, `SimpleGraph.maxMatchstickEdges_three`,
  `SimpleGraph.not_isMatchstickGraph_completeGraph_fin4`,
  `SimpleGraph.not_isMatchstickGraph_completeBipartiteGraph_three_three`
- `SimpleGraph.HarborthMatchstickConjecture`, `SimpleGraph.harborthMatchstickConjecture_iff_floor`
-/

public section

namespace SimpleGraph

open Complex Function Set

/-! ### 1. Matchstick drawings and matchstick graphs -/

section Matchstick

variable {V W : Type*}

/-- A **matchstick drawing** of `G` in `ℂ` is a planar drawing whose edge arcs are straight-line
segments `_root_.Path.segment (ν u) (ν v)` of Euclidean length `1`. -/
def IsMatchstickDrawing (G : SimpleGraph V) (ν : V → ℂ) : Prop :=
  G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → Dist.dist (ν u) (ν v) = 1

/-- Characterization of `SimpleGraph.IsMatchstickDrawing`. -/
@[simp, grind =] theorem isMatchstickDrawing_iff {G : SimpleGraph V} {ν : V → ℂ} :
    G.IsMatchstickDrawing ν ↔
      G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → Dist.dist (ν u) (ν v) = 1 := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.IsMatchstickDrawing`. -/
theorem isMatchstickDrawing_def (G : SimpleGraph V) (ν : V → ℂ) :
    G.IsMatchstickDrawing ν =
      (G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → Dist.dist (ν u) (ν v) = 1) :=
  propext isMatchstickDrawing_iff

/-- View a matchstick drawing as a topological planar drawing. -/
theorem IsMatchstickDrawing.toIsPlanarDrawing {G : SimpleGraph V} {ν : V → ℂ}
    (h : G.IsMatchstickDrawing ν) :
    G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := h.1

/-- Vertex placements of a matchstick drawing are injective. -/
theorem IsMatchstickDrawing.injective {G : SimpleGraph V} {ν : V → ℂ}
    (h : G.IsMatchstickDrawing ν) : Injective ν := h.1.injective_vertex

/-- Adjacent vertices in a matchstick drawing lie at Euclidean distance `1`. -/
theorem IsMatchstickDrawing.unit_dist {G : SimpleGraph V} {ν : V → ℂ}
    (h : G.IsMatchstickDrawing ν) {u v : V} (hadj : G.Adj u v) :
    Dist.dist (ν u) (ν v) = 1 := h.2 hadj

/-- Every matchstick drawing induces a `SimpleGraph.UnitDistEmbedding ℂ`. -/
def IsMatchstickDrawing.toUnitDistEmbedding {G : SimpleGraph V} {ν : V → ℂ}
    (h : G.IsMatchstickDrawing ν) : G.UnitDistEmbedding ℂ where
  p := ⟨ν, h.injective⟩
  unit_dist hadj := h.unit_dist hadj

/-- Vertex evaluation of `(h : G.IsMatchstickDrawing ν).toUnitDistEmbedding.p`. -/
@[simp, grind =] theorem IsMatchstickDrawing.toUnitDistEmbedding_p {G : SimpleGraph V}
    {ν : V → ℂ} (h : G.IsMatchstickDrawing ν) (v : V) :
    h.toUnitDistEmbedding.p v = ν v := by rw [IsMatchstickDrawing.toUnitDistEmbedding]; rfl

private lemma path_segment_image_Ioo (a b : ℂ) :
    _root_.Path.segment a b '' Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
  rw [openSegment_eq_image_lineMap]; ext z
  simp only [mem_image, _root_.Path.segment_apply, mem_Ioo]
  exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨(t : ℝ), ⟨ht.1, ht.2⟩, hz⟩,
    fun ⟨t, ⟨h0, h1⟩, hz⟩ ↦ ⟨⟨t, h0.le, h1.le⟩, ⟨h0, h1⟩, hz⟩⟩

/-- Segment characterization of `SimpleGraph.IsMatchstickDrawing`: `ν` is injective, edges have
length `1`, closed edge segments avoid other placed vertices, and distinct edges have disjoint open
segments. -/
theorem isMatchstickDrawing_iff_segment {G : SimpleGraph V} {ν : V → ℂ} :
    G.IsMatchstickDrawing ν ↔
      Injective ν ∧ (∀ ⦃u v : V⦄, G.Adj u v → Dist.dist (ν u) (ν v) = 1) ∧
        (∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, ν w ∈ segment ℝ (ν u) (ν v) → w = u ∨ w = v) ∧
        ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
          Disjoint (openSegment ℝ (ν u) (ν v)) (openSegment ℝ (ν u') (ν v')) := by
  rw [isMatchstickDrawing_iff, isPlanarDrawing_iff]
  constructor
  · rintro ⟨⟨hinj, _, _, hav, hdis⟩, hd⟩
    refine ⟨hinj, hd, fun u v ha w hw ↦ ?_, fun u v u' v' h1 h2 hne ↦ by
      rw [← path_segment_image_Ioo, ← path_segment_image_Ioo]; exact hdis h1 h2 hne⟩
    rw [← insert_endpoints_openSegment] at hw
    rcases hw with hwu | hwv | hwo
    exacts [Or.inl (hinj hwu), Or.inr (hinj hwv), (hav ha w (by rwa [path_segment_image_Ioo])).elim]
  · rintro ⟨hinj, hd, hseg, hdis⟩
    refine ⟨⟨hinj, fun _ _ ha ↦ _root_.Path.segment_injective_of_ne (hinj.ne ha.ne),
      fun _ _ _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range],
      fun u v ha w hw ↦ ?_, fun u v u' v' h1 h2 hne ↦ by
        rw [path_segment_image_Ioo, path_segment_image_Ioo]; exact hdis h1 h2 hne⟩, hd⟩
    rw [path_segment_image_Ioo] at hw
    rcases hseg ha w (openSegment_subset_segment ℝ (ν u) (ν v) hw) with rfl | rfl
    exacts [(hinj.ne ha.ne) (left_mem_openSegment_iff.mp hw),
      (hinj.ne ha.ne) (right_mem_openSegment_iff.mp hw)]

/-- Any placed vertex on the closed segment `[ν u, ν v]` of an edge is `u` or `v`. -/
theorem IsMatchstickDrawing.eq_or_eq_of_mem_segment {G : SimpleGraph V} {ν : V → ℂ}
    (h : G.IsMatchstickDrawing ν) {u v : V} (hadj : G.Adj u v) {w : V}
    (hw : ν w ∈ segment ℝ (ν u) (ν v)) : w = u ∨ w = v :=
  (isMatchstickDrawing_iff_segment.mp h).2.2.1 hadj w hw

/-- Distinct unoriented edges in a matchstick drawing have disjoint open segments. -/
theorem IsMatchstickDrawing.disjoint_openSegment {G : SimpleGraph V} {ν : V → ℂ}
    (h : G.IsMatchstickDrawing ν) {u v u' v' : V} (h1 : G.Adj u v) (h2 : G.Adj u' v')
    (hne : s(u, v) ≠ s(u', v')) :
    Disjoint (openSegment ℝ (ν u) (ν v)) (openSegment ℝ (ν u') (ν v')) :=
  (isMatchstickDrawing_iff_segment.mp h).2.2.2 h1 h2 hne

/-- Restrict a matchstick drawing to a spanning subgraph `H ≤ G`. -/
theorem IsMatchstickDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G) {ν : V → ℂ}
    (h : G.IsMatchstickDrawing ν) : H.IsMatchstickDrawing ν :=
  ⟨h.toIsPlanarDrawing.mono hle, fun _ _ hadj ↦ h.unit_dist (hle hadj)⟩

/-- Pull a matchstick drawing back along a graph copy `f : H.Copy G`. -/
theorem IsMatchstickDrawing.comap_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : H.Copy G)
    {ν : V → ℂ} (h : G.IsMatchstickDrawing ν) : H.IsMatchstickDrawing (ν ∘ f) :=
  ⟨h.toIsPlanarDrawing.comap_copy f, fun _ _ hadj ↦ h.unit_dist (f.toHom.map_adj hadj)⟩

/-- Restrict a matchstick drawing to an induced subgraph `G.induce s`. -/
theorem IsMatchstickDrawing.induce {G : SimpleGraph V} {ν : V → ℂ} (h : G.IsMatchstickDrawing ν)
    (s : Set V) : (G.induce s).IsMatchstickDrawing (ν ∘ Subtype.val) :=
  h.comap_copy (Copy.induce G s)

/-- Push a matchstick drawing forward along an affine isometry equivalence `e : ℂ ≃ᵃⁱ[ℝ] ℂ`. -/
theorem IsMatchstickDrawing.map_affineIsometry {G : SimpleGraph V} {ν : V → ℂ}
    (h : G.IsMatchstickDrawing ν) (e : ℂ ≃ᵃⁱ[ℝ] ℂ) : G.IsMatchstickDrawing (e ∘ ν) := by
  rw [isMatchstickDrawing_iff_segment] at h ⊢; rcases h with ⟨hinj, hdist, hseg, hdisj⟩
  let f := e.toAffineEquiv.toAffineMap
  refine ⟨e.injective.comp hinj, fun u v hadj ↦ ?_, fun u v hadj w hw ↦ ?_,
    fun u v u' v' h1 h2 hne ↦ ?_⟩
  · change Dist.dist (e (ν u)) (e (ν v)) = 1; rw [e.isometry.dist_eq]; exact hdist hadj
  · change f (ν w) ∈ segment ℝ (f (ν u)) (f (ν v)) at hw
    rw [← image_segment ℝ f, Set.mem_image] at hw
    rcases hw with ⟨z, hz, hze⟩; exact hseg hadj w ((e.injective hze) ▸ hz)
  · change Disjoint (openSegment ℝ (f (ν u)) (f (ν v))) (openSegment ℝ (f (ν u')) (f (ν v')))
    rw [← image_openSegment ℝ f, ← image_openSegment ℝ f]
    exact Set.disjoint_image_of_injective e.injective (hdisj h1 h2 hne)

/-- Push a matchstick drawing forward along a metric isometry equivalence `e : ℂ ≃ᵢ ℂ`. -/
theorem IsMatchstickDrawing.comp_isometryEquiv {G : SimpleGraph V} {ν : V → ℂ}
    (h : G.IsMatchstickDrawing ν) (e : ℂ ≃ᵢ ℂ) : G.IsMatchstickDrawing (e ∘ ν) :=
  h.map_affineIsometry e.toRealAffineIsometryEquiv

/-- A simple graph `G` is a **matchstick graph** if it admits a matchstick drawing in `ℂ`. -/
def IsMatchstickGraph (G : SimpleGraph V) : Prop := ∃ ν : V → ℂ, G.IsMatchstickDrawing ν

/-- Existential characterization of `SimpleGraph.IsMatchstickGraph`. -/
@[grind =] theorem isMatchstickGraph_iff {G : SimpleGraph V} :
    G.IsMatchstickGraph ↔ ∃ ν : V → ℂ, G.IsMatchstickDrawing ν := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.IsMatchstickGraph`. -/
theorem isMatchstickGraph_def (G : SimpleGraph V) :
    G.IsMatchstickGraph = ∃ ν : V → ℂ, G.IsMatchstickDrawing ν := propext isMatchstickGraph_iff

/-- Every matchstick drawing witnesses `G.IsMatchstickGraph`. -/
theorem IsMatchstickDrawing.isMatchstickGraph {G : SimpleGraph V} {ν : V → ℂ}
    (h : G.IsMatchstickDrawing ν) : G.IsMatchstickGraph := ⟨ν, h⟩

/-- Every matchstick graph is topologically planar. -/
theorem IsMatchstickGraph.isTopologicallyPlanar {G : SimpleGraph V} (h : G.IsMatchstickGraph) :
    G.IsTopologicallyPlanar := let ⟨_, hν⟩ := h; hν.toIsPlanarDrawing.isTopologicallyPlanar

/-- Every matchstick graph is unit-distance realizable in `ℂ`. -/
theorem IsMatchstickGraph.isUnitDistRealizable {G : SimpleGraph V} (h : G.IsMatchstickGraph) :
    G.IsUnitDistRealizable ℂ := let ⟨_, hν⟩ := h; ⟨hν.toUnitDistEmbedding⟩

/-- Matchstick realizability is downward monotone under spanning subgraphs `H ≤ G`. -/
theorem IsMatchstickGraph.mono {H G : SimpleGraph V} (hle : H ≤ G) (h : G.IsMatchstickGraph) :
    H.IsMatchstickGraph := let ⟨ν, hν⟩ := h; ⟨ν, hν.mono hle⟩

/-- Pull `SimpleGraph.IsMatchstickGraph` back along a subgraph copy `f : H.Copy G`. -/
theorem IsMatchstickGraph.of_copy {H : SimpleGraph W} {G : SimpleGraph V}
    (h : G.IsMatchstickGraph) (f : H.Copy G) : H.IsMatchstickGraph :=
  let ⟨ν, hν⟩ := h; ⟨ν ∘ f, hν.comap_copy f⟩

/-- Induced subgraphs of matchstick graphs are matchstick graphs. -/
theorem IsMatchstickGraph.induce {G : SimpleGraph V} (h : G.IsMatchstickGraph) (s : Set V) :
    (G.induce s).IsMatchstickGraph := let ⟨ν, hν⟩ := h; ⟨ν ∘ Subtype.val, hν.induce s⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsMatchstickGraph`. -/
theorem Iso.isMatchstickGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsMatchstickGraph ↔ H.IsMatchstickGraph :=
  ⟨fun h ↦ h.of_copy e.symm.toCopy, fun h ↦ h.of_copy e.toCopy⟩

end Matchstick

/-! ### 2. Penny drawings, packing characterization, and penny graphs -/

section Penny

variable {V W : Type*}

/-- A **penny drawing** of `G` in `ℂ` is a matchstick drawing `ν : V → ℂ` forming a unit-diameter
disk packing whose adjacencies coincide with tangency (`Dist.dist = 1`). -/
def IsPennyDrawing (G : SimpleGraph V) (ν : V → ℂ) : Prop :=
  G.IsMatchstickDrawing ν ∧
    (∀ u v : V, u ≠ v → 1 ≤ Dist.dist (ν u) (ν v)) ∧
    ∀ u v : V, G.Adj u v ↔ Dist.dist (ν u) (ν v) = 1

/-- Characterization of `SimpleGraph.IsPennyDrawing`. -/
@[simp, grind =] theorem isPennyDrawing_iff {G : SimpleGraph V} {ν : V → ℂ} :
    G.IsPennyDrawing ν ↔ G.IsMatchstickDrawing ν ∧
      (∀ u v : V, u ≠ v → 1 ≤ Dist.dist (ν u) (ν v)) ∧
      ∀ u v : V, G.Adj u v ↔ Dist.dist (ν u) (ν v) = 1 := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.IsPennyDrawing`. -/
theorem isPennyDrawing_def (G : SimpleGraph V) (ν : V → ℂ) :
    G.IsPennyDrawing ν = (G.IsMatchstickDrawing ν ∧
      (∀ u v : V, u ≠ v → 1 ≤ Dist.dist (ν u) (ν v)) ∧
      ∀ u v : V, G.Adj u v ↔ Dist.dist (ν u) (ν v) = 1) := propext isPennyDrawing_iff

/-- View a penny drawing as a matchstick drawing. -/
theorem IsPennyDrawing.toIsMatchstickDrawing {G : SimpleGraph V} {ν : V → ℂ}
    (h : G.IsPennyDrawing ν) : G.IsMatchstickDrawing ν := h.1

/-- Distinct vertices in a penny drawing lie at distance at least `1`. -/
theorem IsPennyDrawing.one_le_dist {G : SimpleGraph V} {ν : V → ℂ} (h : G.IsPennyDrawing ν)
    {u v : V} (hne : u ≠ v) : 1 ≤ Dist.dist (ν u) (ν v) := h.2.1 u v hne

/-- Two vertices are adjacent in a penny drawing iff their images have Euclidean distance `1`. -/
theorem IsPennyDrawing.adj_iff {G : SimpleGraph V} {ν : V → ℂ} (h : G.IsPennyDrawing ν)
    {u v : V} : G.Adj u v ↔ Dist.dist (ν u) (ν v) = 1 := h.2.2 u v

/-- Vertex placements of a penny drawing are injective. -/
theorem IsPennyDrawing.injective {G : SimpleGraph V} {ν : V → ℂ} (h : G.IsPennyDrawing ν) :
    Injective ν := h.toIsMatchstickDrawing.injective

/-- Every penny drawing induces a `SimpleGraph.StrictUnitDistEmbedding ℂ`. -/
def IsPennyDrawing.toStrictUnitDistEmbedding {G : SimpleGraph V} {ν : V → ℂ}
    (h : G.IsPennyDrawing ν) : G.StrictUnitDistEmbedding ℂ where
  p := ⟨ν, h.injective⟩
  adj_iff := h.adj_iff

/-- Vertex evaluation of `(h : G.IsPennyDrawing ν).toStrictUnitDistEmbedding.p`. -/
@[simp, grind =] theorem IsPennyDrawing.toStrictUnitDistEmbedding_p {G : SimpleGraph V}
    {ν : V → ℂ} (h : G.IsPennyDrawing ν) (v : V) :
    h.toStrictUnitDistEmbedding.p v = ν v := by rw [IsPennyDrawing.toStrictUnitDistEmbedding]; rfl

/-- Every penny drawing induces a `PaperLib.SimpleGraph.IsFaithfulUnitDistEmbedding`. -/
theorem IsPennyDrawing.toIsFaithfulUnitDistEmbedding {G : SimpleGraph V} {ν : V → ℂ}
    (h : G.IsPennyDrawing ν) :
    PaperLib.SimpleGraph.IsFaithfulUnitDistEmbedding G ⟨ν, h.injective⟩ :=
  fun _ _ _ ↦ h.adj_iff

private lemma dist_add_smul_sub {a b : ℂ} (hab : Dist.dist a b = 1) {s : ℝ} (hs : 0 ≤ s) :
    Dist.dist a (a + s • (b - a)) = s := by
  rw [_root_.dist_eq_norm', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs,
    ← _root_.dist_eq_norm', hab, mul_one]

private lemma eq_of_mem_openSegment_inter_same_left {a b c : ℂ}
    (hab : Dist.dist a b = 1) (hac : Dist.dist a c = 1) {x : ℂ}
    (hx1 : x ∈ openSegment ℝ a b) (hx2 : x ∈ openSegment ℝ a c) : b = c := by
  rw [openSegment_eq_image'] at hx1 hx2
  rcases hx1 with ⟨s, ⟨hs0, _⟩, hsx⟩; rcases hx2 with ⟨t, ⟨ht0, _⟩, htx⟩
  dsimp only at hsx htx
  have hst : s = t := by
    rw [← dist_add_smul_sub hab hs0.le, hsx, ← htx, dist_add_smul_sub hac ht0.le]
  rw [hst] at hsx
  exact sub_left_injective (smul_right_injective ℂ ht0.ne' (add_left_cancel (hsx.trans htx.symm)))

private lemma dist_left_pos_and_lt_one_of_mem_openSegment {a b x : ℂ}
    (hab : Dist.dist a b = 1) (hx : x ∈ openSegment ℝ a b) :
    0 < Dist.dist a x ∧ Dist.dist a x < 1 := by
  rw [openSegment_eq_image'] at hx; rcases hx with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rw [dist_add_smul_sub hab hs0.le]; exact ⟨hs0, hs1⟩

private lemma openSegment_disjoint_of_packing {a b c d : ℂ}
    (hab : Dist.dist a b = 1) (hcd : Dist.dist c d = 1)
    (hac : 1 ≤ Dist.dist a c) (had : 1 ≤ Dist.dist a d)
    (hbc : 1 ≤ Dist.dist b c) (hbd : 1 ≤ Dist.dist b d) (hcd_ne : c ≠ d) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  have h1 := (dist_add_dist_of_mem_segment (openSegment_subset_segment ℝ a b hx1)).trans hab
  have h2 := (dist_add_dist_of_mem_segment (openSegment_subset_segment ℝ c d hx2)).trans hcd
  rw [_root_.dist_comm c x] at h2
  have hax := dist_left_pos_and_lt_one_of_mem_openSegment hab hx1
  have hstep : ∀ {y z : ℂ}, Dist.dist x y + Dist.dist x z = 1 →
      1 ≤ Dist.dist a y → 1 ≤ Dist.dist b z → x ∈ openSegment ℝ a y ∧ Dist.dist a y = 1 := by
    intro y z hyz hay hbz
    have htr1 := _root_.dist_triangle a x y
    have htr2 : Dist.dist b z ≤ Dist.dist x b + Dist.dist x z := by
      rw [_root_.dist_comm x b]; exact _root_.dist_triangle b x z
    have hy1 : Dist.dist a y = 1 := by linarith
    refine ⟨mem_openSegment_of_ne_left_right
      (fun hxa ↦ by rw [← hxa, _root_.dist_self] at hax; linarith)
      (fun hxy ↦ by rw [← hxy, hy1] at hax; linarith)
      (mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp (by linarith))), hy1⟩
  have ⟨hx_ac, hac1⟩ := hstep h2 hac hbd
  rw [add_comm] at h2
  have ⟨hx_ad, had1⟩ := hstep h2 had hbc
  exact hcd_ne (eq_of_mem_openSegment_inter_same_left hac1 had1 hx_ac hx_ad)

/-- **Automatic non-crossing theorem for unit-disk packings**: any vertex placement `ν : V → ℂ`
with pairwise separation `≥ 1` and adjacency characterized by distance `1` is automatically a
planar matchstick (hence penny) drawing. -/
theorem isPennyDrawing_iff_packing {G : SimpleGraph V} {ν : V → ℂ} :
    G.IsPennyDrawing ν ↔
      (∀ u v : V, u ≠ v → 1 ≤ Dist.dist (ν u) (ν v)) ∧
        ∀ u v : V, G.Adj u v ↔ Dist.dist (ν u) (ν v) = 1 := by
  refine ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun ⟨hsep, hadj⟩ ↦ ⟨?_, hsep, hadj⟩⟩
  rw [isMatchstickDrawing_iff_segment]
  have hinj : Injective ν := fun u v heq ↦ by
    by_contra hne; have h1 := hsep u v hne; rw [heq, _root_.dist_self] at h1; linarith
  refine ⟨hinj, fun u v h ↦ (hadj u v).mp h, fun u v h w hw ↦ ?_,
    fun u v u' v' h1 h2 hne ↦ ?_⟩
  · have hsum : Dist.dist (ν u) (ν w) + Dist.dist (ν w) (ν v) = 1 :=
      (dist_add_dist_of_mem_segment hw).trans ((hadj u v).mp h)
    by_contra hnot; rw [not_or] at hnot
    have hwu := hsep w u hnot.1; have hwv := hsep w v hnot.2
    rw [_root_.dist_comm] at hwu; linarith
  · have hd1 : Dist.dist (ν u) (ν v) = 1 := (hadj u v).mp h1
    have hd2 : Dist.dist (ν u') (ν v') = 1 := (hadj u' v').mp h2
    have hsh {a b c : ℂ} (ha : Dist.dist a b = 1) (hb : Dist.dist a c = 1) (hbc : b ≠ c) :
        Disjoint (openSegment ℝ a b) (openSegment ℝ a c) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦
        hbc (eq_of_mem_openSegment_inter_same_left ha hb hx1 hx2)
    by_cases huu' : u = u'
    · subst huu'; exact hsh hd1 hd2 fun h ↦ hne (by rw [hinj h])
    by_cases huv' : u = v'
    · subst huv'; rw [openSegment_symm ℝ (ν u') (ν u)]
      exact hsh hd1 (by rwa [_root_.dist_comm]) fun h ↦ hne (by rw [hinj h, Sym2.eq_swap])
    by_cases hvu' : v = u'
    · subst hvu'; rw [openSegment_symm ℝ (ν u)]
      exact hsh (by rwa [_root_.dist_comm]) hd2 fun h ↦ hne (by rw [hinj h, Sym2.eq_swap])
    by_cases hvv' : v = v'
    · subst hvv'; rw [openSegment_symm ℝ (ν u), openSegment_symm ℝ (ν u')]
      exact hsh (by rwa [_root_.dist_comm]) (by rwa [_root_.dist_comm]) fun h ↦ hne (by rw [hinj h])
    exact openSegment_disjoint_of_packing hd1 hd2 (hsep u u' huu') (hsep u v' huv')
      (hsep v u' hvu') (hsep v v' hvv') (hinj.ne h2.ne)

/-- Restrict a penny drawing to an induced subgraph `G.induce s`. -/
theorem IsPennyDrawing.induce {G : SimpleGraph V} {ν : V → ℂ} (h : G.IsPennyDrawing ν)
    (s : Set V) : (G.induce s).IsPennyDrawing (ν ∘ Subtype.val) :=
  ⟨h.toIsMatchstickDrawing.induce s, fun _ _ hne ↦ h.one_le_dist (Subtype.coe_ne_coe.mpr hne),
    fun _ _ ↦ h.adj_iff⟩

/-- Push a penny drawing forward along an affine isometry equivalence `e : ℂ ≃ᵃⁱ[ℝ] ℂ`. -/
theorem IsPennyDrawing.map_affineIsometry {G : SimpleGraph V} {ν : V → ℂ} (h : G.IsPennyDrawing ν)
    (e : ℂ ≃ᵃⁱ[ℝ] ℂ) : G.IsPennyDrawing (e ∘ ν) := by
  refine ⟨h.toIsMatchstickDrawing.map_affineIsometry e, fun u v hne ↦ ?_, fun u v ↦ ?_⟩
  · change 1 ≤ Dist.dist (e (ν u)) (e (ν v)); rw [e.isometry.dist_eq]; exact h.one_le_dist hne
  · change G.Adj u v ↔ Dist.dist (e (ν u)) (e (ν v)) = 1; rw [e.isometry.dist_eq]; exact h.adj_iff

/-- Push a penny drawing forward along a metric isometry equivalence `e : ℂ ≃ᵢ ℂ`. -/
theorem IsPennyDrawing.comp_isometryEquiv {G : SimpleGraph V} {ν : V → ℂ} (h : G.IsPennyDrawing ν)
    (e : ℂ ≃ᵢ ℂ) : G.IsPennyDrawing (e ∘ ν) :=
  h.map_affineIsometry e.toRealAffineIsometryEquiv

/-- A simple graph `G` is a **penny graph** if it admits a penny drawing in `ℂ`. -/
def IsPennyGraph (G : SimpleGraph V) : Prop := ∃ ν : V → ℂ, G.IsPennyDrawing ν

/-- Existential characterization of `SimpleGraph.IsPennyGraph`. -/
@[grind =] theorem isPennyGraph_iff {G : SimpleGraph V} :
    G.IsPennyGraph ↔ ∃ ν : V → ℂ, G.IsPennyDrawing ν := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.IsPennyGraph`. -/
theorem isPennyGraph_def (G : SimpleGraph V) :
    G.IsPennyGraph = ∃ ν : V → ℂ, G.IsPennyDrawing ν := propext isPennyGraph_iff

/-- Every penny drawing witnesses `G.IsPennyGraph`. -/
theorem IsPennyDrawing.isPennyGraph {G : SimpleGraph V} {ν : V → ℂ} (h : G.IsPennyDrawing ν) :
    G.IsPennyGraph := ⟨ν, h⟩

/-- Every penny graph is a matchstick graph. -/
theorem IsPennyGraph.isMatchstickGraph {G : SimpleGraph V} (h : G.IsPennyGraph) :
    G.IsMatchstickGraph := let ⟨ν, hν⟩ := h; ⟨ν, hν.toIsMatchstickDrawing⟩

/-- Every penny graph is strictly unit-distance realizable in `ℂ`. -/
theorem IsPennyGraph.isStrictUnitDistRealizable {G : SimpleGraph V} (h : G.IsPennyGraph) :
    G.IsStrictUnitDistRealizable ℂ := let ⟨_, hν⟩ := h; ⟨hν.toStrictUnitDistEmbedding⟩

/-- Induced subgraphs of penny graphs are penny graphs. -/
theorem IsPennyGraph.induce {G : SimpleGraph V} (h : G.IsPennyGraph) (s : Set V) :
    (G.induce s).IsPennyGraph := let ⟨ν, hν⟩ := h; ⟨ν ∘ Subtype.val, hν.induce s⟩

private lemma isPennyGraph_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : G.IsPennyGraph) : H.IsPennyGraph := by
  rcases h with ⟨ν, hν⟩
  exact ⟨ν ∘ e.symm, isPennyDrawing_iff_packing.mpr
    ⟨fun _ _ huv ↦ hν.one_le_dist (e.symm.injective.ne huv),
     fun _ _ ↦ by rw [← e.symm.map_rel_iff]; exact hν.adj_iff⟩⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsPennyGraph`. -/
theorem Iso.isPennyGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsPennyGraph ↔ H.IsPennyGraph :=
  ⟨isPennyGraph_of_iso e, isPennyGraph_of_iso e.symm⟩

private lemma one_le_triangularLatticeEmbed_normSq {p : ℤ × ℤ} (hp : p ≠ 0) :
    1 ≤ Complex.normSq (PaperLib.SimpleGraph.triangularLatticeEmbed p) := by
  rw [PaperLib.SimpleGraph.normSq_triangularLatticeEmbed]; norm_cast
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun h2 ↦ hp (Prod.ext h1 h2)
    nlinarith [sq_pos_iff.mpr h2, sq_nonneg p.1, sq_nonneg (p.1 - p.2)]
  · nlinarith [sq_pos_iff.mpr h1, sq_nonneg p.2, sq_nonneg (p.1 - p.2)]

/-- The planar triangular lattice `SimpleGraph.triangularLatticeGraph` is a penny graph. -/
theorem triangularLatticeGraph_isPennyGraph : triangularLatticeGraph.IsPennyGraph := by
  refine ⟨PaperLib.SimpleGraph.triangularLatticeEmbed,
    isPennyDrawing_iff_packing.mpr ⟨fun u v huv ↦ ?_, fun _ _ ↦
      PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_triangularLatticeGraph.adj_iff⟩⟩
  have hns :
      1 ≤ Complex.normSq
        (PaperLib.SimpleGraph.triangularLatticeEmbed u -
          PaperLib.SimpleGraph.triangularLatticeEmbed v) := by
    rw [← PaperLib.SimpleGraph.triangularLatticeEmbed_sub]
    exact one_le_triangularLatticeEmbed_normSq (sub_ne_zero.mpr huv)
  rw [Complex.normSq_eq_norm_sq, ← _root_.dist_eq_norm] at hns
  nlinarith [_root_.dist_nonneg (x := PaperLib.SimpleGraph.triangularLatticeEmbed u)
    (y := PaperLib.SimpleGraph.triangularLatticeEmbed v)]

/-- Every induced subgraph `triangularLatticeGraph.induce S` is a penny graph. -/
theorem triangularLatticeGraph_induce_isPennyGraph (S : Set (ℤ × ℤ)) :
    (triangularLatticeGraph.induce S).IsPennyGraph :=
  triangularLatticeGraph_isPennyGraph.induce S

end Penny

/-! ### 3. Extremal matchstick edge counts, small values, and non-matchstick witnesses -/

section Extremal

variable {V : Type*} {G : SimpleGraph V}

/-- The extremal matchstick edge-count function `m(n)`: the maximum number of edges among all
matchstick graphs on `n` vertices. -/
noncomputable def maxMatchstickEdges (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsMatchstickGraph ∧ Nat.card G.edgeSet = m}

/-- Definitional unfolding of `SimpleGraph.maxMatchstickEdges`. -/
theorem maxMatchstickEdges_def (n : ℕ) :
    maxMatchstickEdges n =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsMatchstickGraph ∧ Nat.card G.edgeSet = m} := by
  rw [maxMatchstickEdges]

private lemma isMatchstickGraph_bot_fin (n : ℕ) : (⊥ : SimpleGraph (Fin n)).IsMatchstickGraph :=
  ⟨fun i : Fin n ↦ ((i : ℕ) : ℂ), isMatchstickDrawing_iff_segment.mpr
    ⟨fun _ _ h ↦ Fin.ext (Nat.cast_injective (R := ℂ) h),
     fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim, fun _ _ _ _ h ↦ h.elim⟩⟩

private lemma bddAbove_matchstickEdgeCounts (n : ℕ) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsMatchstickGraph ∧ Nat.card G.edgeSet = m} := by
  refine ⟨n.choose 2, ?_⟩
  rintro m ⟨G, _, rfl⟩; classical
  rw [Nat.card_eq_fintype_card, G.card_edgeSet]
  simpa using G.card_edgeFinset_le_card_choose_two

/-- Every matchstick graph on `Fin n` has at most `maxMatchstickEdges n` edges. -/
theorem natCard_edgeSet_le_maxMatchstickEdges {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsMatchstickGraph) : Nat.card G.edgeSet ≤ maxMatchstickEdges n :=
  le_csSup (bddAbove_matchstickEdgeCounts n) ⟨G, hG, rfl⟩

/-- Every finite matchstick graph on `n` vertices has at most `maxMatchstickEdges n` edges. -/
theorem card_edgeFinset_le_maxMatchstickEdges [Fintype V] [DecidableRel G.Adj] {n : ℕ}
    (hn : Fintype.card V = n) (hG : G.IsMatchstickGraph) :
    G.edgeFinset.card ≤ maxMatchstickEdges n := by
  let e : G.comap (Fintype.equivFinOfCardEq hn).symm ≃g G :=
    ⟨(Fintype.equivFinOfCardEq hn).symm, Iff.rfl⟩
  rw [← G.card_edgeSet, ← Fintype.card_congr e.mapEdgeSet, ← Nat.card_eq_fintype_card]
  exact natCard_edgeSet_le_maxMatchstickEdges (e.isMatchstickGraph_iff.mpr hG)

private noncomputable def complexEquivEuclideanTwo : ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv _ := Complex.ext rfl rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  isometry_toFun z w := by
    rw [_root_.edist_dist, _root_.edist_dist]; refine congrArg ENNReal.ofReal ?_
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Complex.dist_eq, Complex.norm_def,
      Complex.normSq_apply]
    simp [Real.dist_eq]; ring_nf

/-- Every matchstick edge count is bounded above by `planarMaxUnitDistances n`. -/
theorem maxMatchstickEdges_le_planarMaxUnitDistances (n : ℕ) :
    maxMatchstickEdges n ≤ planarMaxUnitDistances n := by
  refine csSup_le ⟨_, ⊥, isMatchstickGraph_bot_fin n, rfl⟩ ?_
  rintro m ⟨G, hG, rfl⟩; rw [planarMaxUnitDistances_def]
  exact natCard_edgeSet_le_maxUnitDistances
    (hG.isUnitDistRealizable.of_isometry complexEquivEuclideanTwo.isometry)

/-- At `n = 0`, `maxMatchstickEdges 0 = 0`. -/
@[simp, grind =] theorem maxMatchstickEdges_zero : maxMatchstickEdges 0 = 0 :=
  Nat.eq_zero_of_le_zero ((maxMatchstickEdges_le_planarMaxUnitDistances 0).trans (by simp))

/-- At `n = 1`, `maxMatchstickEdges 1 = 0`. -/
@[simp, grind =] theorem maxMatchstickEdges_one : maxMatchstickEdges 1 = 0 :=
  Nat.eq_zero_of_le_zero ((maxMatchstickEdges_le_planarMaxUnitDistances 1).trans (by simp))

private def finTwoTriIso :
    (⊤ : SimpleGraph (Fin 2)) ≃g
      triangularLatticeGraph.induce ({(0, 0), (1, 0)} : Set (ℤ × ℤ)) where
  toFun i := if i = 0 then ⟨(0, 0), Or.inl rfl⟩ else ⟨(1, 0), Or.inr rfl⟩
  invFun p := if p.1 = (0, 0) then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨x, rfl | rfl⟩ <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- At `n = 2`, `maxMatchstickEdges 2 = 1`. -/
@[simp, grind =] theorem maxMatchstickEdges_two : maxMatchstickEdges 2 = 1 := by
  apply le_antisymm ((maxMatchstickEdges_le_planarMaxUnitDistances 2).trans (by simp))
  have hle := card_edgeFinset_le_maxMatchstickEdges (Fintype.card_fin 2)
    (finTwoTriIso.isPennyGraph_iff.mpr
      (triangularLatticeGraph_induce_isPennyGraph _)).isMatchstickGraph
  rwa [show (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 by decide] at hle

private def finThreeTriIso :
    (⊤ : SimpleGraph (Fin 3)) ≃g
      triangularLatticeGraph.induce ({(0, 0), (1, 0), (1, 1)} : Set (ℤ × ℤ)) where
  toFun i := match i with
    | 0 => ⟨(0, 0), Or.inl rfl⟩ | 1 => ⟨(1, 0), Or.inr (Or.inl rfl)⟩
    | 2 => ⟨(1, 1), Or.inr (Or.inr rfl)⟩
  invFun p := if p.1 = (0, 0) then 0 else if p.1 = (1, 0) then 1 else 2
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨x, rfl | rfl | rfl⟩ <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- At `n = 3`, `maxMatchstickEdges 3 = 3` (attained by the unit equilateral triangle $K_3$). -/
@[simp, grind =] theorem maxMatchstickEdges_three : maxMatchstickEdges 3 = 3 := by
  apply le_antisymm ((maxMatchstickEdges_le_planarMaxUnitDistances 3).trans (by simp))
  have hle := card_edgeFinset_le_maxMatchstickEdges (Fintype.card_fin 3)
    (finThreeTriIso.isPennyGraph_iff.mpr
      (triangularLatticeGraph_induce_isPennyGraph _)).isMatchstickGraph
  rwa [show (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 by decide] at hle

/-- The complete graph $K_4$ is not a matchstick graph. -/
theorem not_isMatchstickGraph_completeGraph_fin4 :
    ¬ (completeGraph (Fin 4)).IsMatchstickGraph := fun h ↦
  (h.isUnitDistRealizable.cliqueFree_four Complex.rank_real_complex)
    Finset.univ ⟨fun _ _ _ _ hij ↦ hij, Finset.card_fin 4⟩

/-- The complete bipartite graph $K_{2, 3}$ is not a matchstick graph. -/
theorem not_isMatchstickGraph_completeBipartiteGraph_two_three :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsMatchstickGraph := fun h ↦
  (h.isUnitDistRealizable.completeBipartiteGraph_two_three_free
    Complex.rank_real_complex) IsContained.rfl

/-- The complete bipartite graph $K_{3, 3}$ is not a matchstick graph. -/
theorem not_isMatchstickGraph_completeBipartiteGraph_three_three :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsMatchstickGraph := by
  let emb := Embedding.sumMap (Fin.castLEEmb (by decide : 2 ≤ 3)) (Function.Embedding.refl (Fin 3))
  exact fun h ↦ not_isMatchstickGraph_completeBipartiteGraph_two_three <|
    h.of_copy ⟨⟨emb, fun {a b} hab ↦ by
      rcases a with i | j <;> rcases b with i' | j' <;> simp [emb] at hab ⊢⟩, emb.injective⟩

/-- Separation witness between topological planarity and matchstick realizability: $K_4$ is
topologically planar yet not a matchstick graph. -/
theorem exists_isTopologicallyPlanar_not_isMatchstickGraph :
    ∃ G : SimpleGraph (Fin 4), G.IsTopologicallyPlanar ∧ ¬ G.IsMatchstickGraph :=
  ⟨completeGraph (Fin 4), isTopologicallyPlanar_completeGraph_fin4,
    not_isMatchstickGraph_completeGraph_fin4⟩

end Extremal

/-! ### 4. Harborth's matchstick conjecture (1986) -/

section HarborthConjecture

/-- **Harborth's Matchstick Conjecture (1986)**: for every `n ≥ 1`, the maximum number of edges in
an `n`-vertex matchstick graph in the Euclidean plane is `3 * n - ⌈√(12 * n - 3)⌉₊`. -/
def HarborthMatchstickConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → maxMatchstickEdges n = 3 * n - ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉₊

/-- Characterization of `SimpleGraph.HarborthMatchstickConjecture`. -/
theorem harborthMatchstickConjecture_iff :
    HarborthMatchstickConjecture ↔
      ∀ n : ℕ, 1 ≤ n → maxMatchstickEdges n = 3 * n - ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉₊ := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.HarborthMatchstickConjecture`. -/
theorem harborthMatchstickConjecture_def :
    HarborthMatchstickConjecture =
      ∀ n : ℕ, 1 ≤ n → maxMatchstickEdges n = 3 * n - ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉₊ :=
  propext harborthMatchstickConjecture_iff

private lemma ceil_sqrt_sub_eq_floor {n : ℕ} (hn : 1 ≤ n) :
    3 * n - ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉₊ =
      ⌊(3 : ℝ) * n - Real.sqrt (12 * (n : ℝ) - 3)⌋₊ := by
  set x : ℝ := Real.sqrt (12 * (n : ℝ) - 3); set k : ℕ := ⌈x⌉₊
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hx3n : x ≤ 3 * n :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg ((n : ℝ) - 1)]⟩
  have hk3n : k ≤ 3 * n := Nat.ceil_le.mpr (by exact_mod_cast hx3n)
  have hxk : x ≤ k := Nat.le_ceil x
  have hkx : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  symm; rw [Nat.floor_eq_iff (by linarith), Nat.cast_sub hk3n, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨by linarith, by linarith⟩

/-- Equivalent floor formulation of `SimpleGraph.HarborthMatchstickConjecture`: for `1 ≤ n`,
`3 * n - ⌈√(12 * n - 3)⌉₊ = ⌊3 * n - √(12 * n - 3)⌋₊`. -/
theorem harborthMatchstickConjecture_iff_floor :
    HarborthMatchstickConjecture ↔
      ∀ n : ℕ, 1 ≤ n →
        maxMatchstickEdges n = ⌊(3 : ℝ) * n - Real.sqrt (12 * (n : ℝ) - 3)⌋₊ :=
  forall_congr' fun n ↦ imp_congr_right fun hn ↦ by rw [ceil_sqrt_sub_eq_floor hn]

/-- Verification of Harborth's matchstick edge formula on the base cases `1 ≤ n ≤ 3`. -/
theorem maxMatchstickEdges_eq_harborth_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    maxMatchstickEdges n = 3 * n - ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉₊ := by
  have hceil : ∀ {a : ℝ} {k : ℕ}, (k : ℝ) ^ 2 < a → a ≤ ((k + 1 : ℕ) : ℝ) ^ 2 →
      ⌈Real.sqrt a⌉₊ = k + 1 := fun {a k} hlt hle ↦ le_antisymm
    (Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩))
    (Nat.lt_ceil.mpr ((Real.lt_sqrt (by positivity)).mpr hlt))
  rcases show n = 1 ∨ n = 2 ∨ n = 3 by omega with rfl | rfl | rfl
  · rw [maxMatchstickEdges_one, hceil (k := 2) (by norm_num) (by norm_num)]
  · rw [maxMatchstickEdges_two, hceil (k := 4) (by norm_num) (by norm_num)]
  · rw [maxMatchstickEdges_three, hceil (k := 5) (by norm_num) (by norm_num)]

end HarborthConjecture

end SimpleGraph
