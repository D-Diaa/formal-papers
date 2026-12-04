module

public import PaperLib.Topology.CWComplex.Connectedness
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.EdgeEnds
public import TauCeti.Topology.CWComplex.Classical.AdjunctionModel

import PaperLib.Topology.CWComplex.SubcomplexLattice

/-!
# One-Dimensional CW Geometric Realization of Multigraphs

This module constructs the canonical topological `1`-dimensional classical CW geometric realization
`PaperLib.Graph.Realization G` (`|G|`) of an arbitrary Mathlib multigraph `G : Graph V E`
(retaining both loops and parallel edges as distinct `1`-cells), establishes its universal pushout
property and cell-by-cell eliminators, identifies its `0`-cells, `1`-cells, cell frontiers, and
`1`-skeleton with the combinatorics of `G`, and proves the connectivity equivalence, cellular
finiteness and compactness characterizations, and the Euler characteristic formula
`χ(|G|) = |V(G)| - |E(G)|`.

For each edge `e : ↥E(G)`, `PaperLib.Graph.edgeSrc G e` and `PaperLib.Graph.edgeTgt G e` select
the canonical ordered pair `(G.edgeEnds e).out` representing the unordered endpoint pair
`G.edgeEnds e : Sym2 ↥V(G)`. Equipping the universe-lifted vertex type
`PaperLib.Graph.Vert G = ULift ↥V(G)` with the discrete topology and discrete `0`-dimensional CW
structure, `PaperLib.Graph.Realization G` is formed via `TauCeti.relCWAdjunctionSpace` and
`TauCeti.sigmaDiskAdjunctionCWComplex` by attaching one `1`-disk per edge along its two-point
boundary sphere `S⁰ = {-1, +1}`.

## Main definitions

- `PaperLib.Graph.Vert`, `PaperLib.Graph.edgeSrc`, `PaperLib.Graph.edgeTgt`: discrete
  universe-lifted vertex carrier and canonical source/target endpoints of each multigraph edge.
- `PaperLib.Graph.Realization`, `PaperLib.Graph.instTopologicalSpaceRealization`,
  `PaperLib.Graph.instT2SpaceRealization`, `PaperLib.Graph.instCWComplexRealization`: topological
  `1`-dimensional CW geometric realization `|G|`.
- `PaperLib.Graph.vertexIncl`, `PaperLib.Graph.edgeCharMap`, `PaperLib.Graph.edgePath`,
  `PaperLib.Graph.Realization.lift`, `PaperLib.Graph.Realization.liftUnitInterval`,
  `PaperLib.Graph.Realization.homeomorphOfLift`,
  `PaperLib.Graph.Realization.homeomorphOfLiftUnitInterval`: vertex inclusion, edge characteristic
  and unit-interval maps, universal continuous eliminators, and compact-to-Hausdorff homeomorphism
  upgrades.
- `PaperLib.Graph.realizationCellZeroEquiv`, `PaperLib.Graph.realizationCellOneEquiv`,
  `PaperLib.Graph.oneSkeletonSimpleGraphIso`,
  `PaperLib.Graph.realizationConnectedComponentsEquiv`: cell-index bijections, `1`-skeleton graph
  isomorphism, and connected-component bijection.

## Main results

- `PaperLib.Graph.isLink_edgeSrc_edgeTgt`, `PaperLib.Graph.Realization.hom_ext`: endpoint
  compatibility and uniqueness of continuous maps out of `PaperLib.Graph.Realization G`.
- `PaperLib.Graph.isEmpty_realizationCell_of_two_le`,
  `PaperLib.Graph.cellFrontier_one_eq_of_isLink`,
  `PaperLib.Graph.oneSkeletonGraph_realization_isLink_iff`: vanishing of higher cells, cell
  frontier formulas, and `1`-skeleton link equivalence.
- `PaperLib.Graph.isConnected_realization_univ_iff`,
  `PaperLib.Graph.connectedSpace_realization_iff`,
  `PaperLib.Graph.pathConnectedSpace_realization_iff`: topological-combinatorial connectivity
  equivalences.
- `PaperLib.Graph.instFiniteRealization`, `PaperLib.Graph.instCompactSpaceRealization`,
  `PaperLib.Graph.instFiniteCWTypeRealization`, `PaperLib.Graph.eulerChar_realization`,
  `PaperLib.Graph.bouquet_unit_vs_banana_bool`: cellular finiteness, compactness, `FiniteCWType`,
  Euler characteristic `|V(G)| - |E(G)|`, and separating bouquet and segment benchmarks.

## References

- J. H. C. Whitehead, *Combinatorial homotopy. I*, Bull. Amer. Math. Soc. 55 (1949), 213–245,
  `doi:10.1090/s0002-9904-1949-09175-9`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, `ISBN 0-521-79540-0`.
- A. T. Lundell and S. Weingram, *The Topology of CW Complexes*, Van Nostrand Reinhold, New York,
  1969, `doi:10.1007/978-1-4684-6254-8`.
-/

public section

noncomputable section

open CategoryTheory Limits Function Metric Set Topology Topology.RelCWComplex
open scoped unitInterval ContinuousMap Graph

universe u v w

namespace PaperLib.Graph

/-! ### 1. Chosen Edge Endpoints and Discrete Vertex `0`-Skeleton -/

section Endpoints
variable {V : Type u} {E : Type v} (G : Graph V E)

/-- Chosen source vertex of an actual edge `e : ↥E(G)`, defined as the first coordinate of the
canonical representative `(G.edgeEnds e).out`. -/
def edgeSrc (e : ↥E(G)) : ↥V(G) := (G.edgeEnds e).out.1

/-- Chosen target vertex of an actual edge `e : ↥E(G)`, defined as the second coordinate of the
canonical representative `(G.edgeEnds e).out`. -/
def edgeTgt (e : ↥E(G)) : ↥V(G) := (G.edgeEnds e).out.2

theorem edgeSrc_def (e : ↥E(G)) : edgeSrc G e = (G.edgeEnds e).out.1 := by rfl

theorem edgeTgt_def (e : ↥E(G)) : edgeTgt G e = (G.edgeEnds e).out.2 := by rfl

/-- The unordered endpoint pair `G.edgeEnds e` is represented by
`(edgeSrc G e, edgeTgt G e)`. -/
theorem edgeEnds_eq_mk_edgeSrc_edgeTgt (e : ↥E(G)) :
    G.edgeEnds e = s(edgeSrc G e, edgeTgt G e) :=
  (Sym2.mk_fst_out_snd_out (G.edgeEnds e)).symm

/-- Every edge `e : ↥E(G)` links its chosen source `edgeSrc G e` and target `edgeTgt G e`. -/
@[simp]
theorem isLink_edgeSrc_edgeTgt (e : ↥E(G)) :
    G.IsLink e.1 (edgeSrc G e).1 (edgeTgt G e).1 :=
  (G.edgeEnds_eq_iff_isLink e (edgeSrc G e) (edgeTgt G e)).mp (edgeEnds_eq_mk_edgeSrc_edgeTgt G e)

/-- Every edge `e : ↥E(G)` is incident to `edgeSrc G e`. -/
theorem inc_edgeSrc (e : ↥E(G)) : G.Inc e.1 (edgeSrc G e).1 :=
  (isLink_edgeSrc_edgeTgt G e).inc_left

/-- Every edge `e : ↥E(G)` is incident to `edgeTgt G e`. -/
theorem inc_edgeTgt (e : ↥E(G)) : G.Inc e.1 (edgeTgt G e).1 :=
  (isLink_edgeSrc_edgeTgt G e).inc_right

/-- An edge `e : ↥E(G)` links actual vertices `u, w : ↥V(G)` if and only if `(u, w)` equals
`(edgeSrc G e, edgeTgt G e)` up to transposition. -/
theorem isLink_iff_eq_edgeSrc_edgeTgt (e : ↥E(G)) (u w : ↥V(G)) :
    G.IsLink e.1 u.1 w.1 ↔
      (u = edgeSrc G e ∧ w = edgeTgt G e) ∨ (u = edgeTgt G e ∧ w = edgeSrc G e) := by
  rw [← G.edgeEnds_eq_iff_isLink, edgeEnds_eq_mk_edgeSrc_edgeTgt, Sym2.eq_iff]; tauto

/-- If `e` is a loop at `u`, its chosen source endpoint is `u`. -/
theorem edgeSrc_eq_of_isLoopAt {e : ↥E(G)} {u : ↥V(G)} (h : G.IsLoopAt e.1 u.1) :
    edgeSrc G e = u := by
  rcases (isLink_iff_eq_edgeSrc_edgeTgt G e u u).mp h with ⟨hu, _⟩ | ⟨_, hu⟩ <;> exact hu.symm

/-- If `e` is a loop at `u`, its chosen target endpoint is `u`. -/
theorem edgeTgt_eq_of_isLoopAt {e : ↥E(G)} {u : ↥V(G)} (h : G.IsLoopAt e.1 u.1) :
    edgeTgt G e = u := by
  rcases (isLink_iff_eq_edgeSrc_edgeTgt G e u u).mp h with ⟨_, hu⟩ | ⟨hu, _⟩ <;> exact hu.symm

/-- Universe-lifted vertex type `ULift.{v} ↥V(G)`, equipped with the discrete topology as the
`0`-skeleton of `Realization G`. -/
def Vert (G : Graph V E) : Type (max u v) := ULift.{v} ↥V(G)

/-- Canonical equivalence between `Vert G` and `↥V(G)`. -/
def Vert.equiv (G : Graph V E) : Vert G ≃ ↥V(G) := Equiv.ulift

/-- Discrete topological structure on `Vert G`. -/
instance instTopologicalSpaceVert : TopologicalSpace (Vert G) := ⊥

/-- `Vert G` carries the discrete topology. -/
instance instDiscreteTopologyVert : DiscreteTopology (Vert G) := ⟨rfl⟩

/-- `Vert G` is finite whenever `↥V(G)` is finite. -/
instance instFiniteVert [_root_.Finite ↥V(G)] : _root_.Finite (Vert G) :=
  Finite.of_equiv ↥V(G) (Vert.equiv G).symm

end Endpoints

/-! ### 2. Boundary `S⁰` Helpers and Geometric Realization Construction -/

section BoundaryHelpers

private lemma norm_fin_one (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_) ?_
  · rw [Subsingleton.elim i 0, Real.norm_eq_abs]
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 0

private lemma mem_closedBall_fin_one_iff (x : Fin 1 → ℝ) :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, norm_fin_one]

private lemma mem_ball_fin_one_iff (x : Fin 1 → ℝ) :
    x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, norm_fin_one]

private lemma mem_sphere_fin_one_iff (x : Fin 1 → ℝ) :
    x ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ |x 0| = 1 := by
  rw [mem_sphere_zero_iff_norm, norm_fin_one]

private def diskBoundaryMinus : TopCat.diskBoundary.{w} 1 :=
  (ULift.up ⟨-EuclideanSpace.single 0 1, by simp⟩ :
    ULift.{w} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))

private def diskBoundaryPlus : TopCat.diskBoundary.{w} 1 :=
  (ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩ :
    ULift.{w} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))

private def diskBoundaryCoord (s : TopCat.diskBoundary.{w} 1) : ℝ :=
  ((s : ULift.{w} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
    EuclideanSpace ℝ (Fin 1)) 0

@[simp] private lemma diskBoundaryCoord_minus :
    diskBoundaryCoord (diskBoundaryMinus.{w}) = -1 := by simp [diskBoundaryCoord, diskBoundaryMinus]

@[simp] private lemma diskBoundaryCoord_plus :
    diskBoundaryCoord (diskBoundaryPlus.{w}) = 1 := by simp [diskBoundaryCoord, diskBoundaryPlus]

private lemma eq_diskBoundaryMinus_or_plus (s : TopCat.diskBoundary.{w} 1) :
    s = diskBoundaryMinus.{w} ∨ s = diskBoundaryPlus.{w} := by
  rcases sq_eq_one_iff.mp (TauCeti.sq_diskBoundary_one_eq_one s) with h | h
  · exact Or.inr (TauCeti.diskBoundary_one_ext (h.trans diskBoundaryCoord_plus.{w}.symm))
  · exact Or.inl (TauCeti.diskBoundary_one_ext (h.trans diskBoundaryCoord_minus.{w}.symm))

private lemma discreteTopology_diskBoundary_one :
    DiscreteTopology (TopCat.diskBoundary.{w} 1) := by
  have : _root_.Finite (TopCat.diskBoundary.{w} 1) :=
    Finite.of_surjective (fun b : Bool ↦ if b then diskBoundaryPlus else diskBoundaryMinus)
      fun s ↦ (eq_diskBoundaryMinus_or_plus s).elim (fun h ↦ ⟨false, h.symm⟩)
        (fun h ↦ ⟨true, h.symm⟩)
  exact discreteTopology_iff_forall_isClosed.mpr fun A ↦ A.toFinite.isClosed

private lemma diskHomeomorphClosedBall_symm_boundary (s : TopCat.diskBoundary.{w} 1)
    (x : closedBall (0 : Fin 1 → ℝ) 1) (hsx : diskBoundaryCoord s = (x : Fin 1 → ℝ) 0) :
    (TauCeti.diskHomeomorphClosedBall.{w} 1).symm x = TopCat.diskBoundaryInclusion.{w} 1 s := by
  apply (TauCeti.diskHomeomorphClosedBall.{w} 1).injective
  rw [Homeomorph.apply_symm_apply]
  obtain ⟨r, hr, hu, habs⟩ := TauCeti.diskHomeomorphClosedBall_one_apply_zero_of_mem
    (TopCat.diskBoundaryInclusion.{w} 1 s) ⟨s, rfl⟩
  have hcoord :
      (((TopCat.diskBoundaryInclusion.{w} 1 s) :
        ULift.{w} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
          EuclideanSpace ℝ (Fin 1)) 0 = (x : Fin 1 → ℝ) 0 := by
    rw [TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down]
    exact hsx
  rw [hcoord] at hu
  have hx1 : |(x : Fin 1 → ℝ) 0| = 1 := by
    have hsq : ((x : Fin 1 → ℝ) 0) ^ 2 = 1 := hsx ▸ TauCeti.sq_diskBoundary_one_eq_one s
    exact sq_eq_one_iff.mp hsq |>.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  have hr1 : r = 1 := by
    rw [hu, abs_mul, abs_of_nonneg hr, hx1, mul_one] at habs
    exact habs
  exact Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0, hu, hr1, one_mul])

private lemma diskHomeomorphClosedBall_symm_neg_one :
    (TauCeti.diskHomeomorphClosedBall.{w} 1).symm ⟨-1, by simp⟩ =
      TopCat.diskBoundaryInclusion.{w} 1 diskBoundaryMinus :=
  diskHomeomorphClosedBall_symm_boundary diskBoundaryMinus ⟨-1, by simp⟩ diskBoundaryCoord_minus

private lemma diskHomeomorphClosedBall_symm_one :
    (TauCeti.diskHomeomorphClosedBall.{w} 1).symm ⟨1, by simp⟩ =
      TopCat.diskBoundaryInclusion.{w} 1 diskBoundaryPlus :=
  diskHomeomorphClosedBall_symm_boundary diskBoundaryPlus ⟨1, by simp⟩ diskBoundaryCoord_plus

end BoundaryHelpers

section Construction
variable {V : Type u} {E : Type v} (G : Graph V E)

/-- Edge dimension function assigning dimension `1` to each lifted edge of `G`. -/
abbrev edgeDim (G : Graph V E) : ULift.{u} ↥E(G) → ℕ := fun _ ↦ 1

/-- Boundary attaching map `∂D¹ → Vert G` sending `-1` to `edgeSrc G e.down` and `+1` to
`edgeTgt G e.down`. -/
def edgeAttach (G : Graph V E) (e : ULift.{u} ↥E(G)) :
    C(TopCat.diskBoundary.{max u v} 1, Vert G) where
  toFun s :=
    if diskBoundaryCoord s ≤ 0 then (Vert.equiv G).symm (edgeSrc G e.down)
    else (Vert.equiv G).symm (edgeTgt G e.down)
  continuous_toFun := by
    let _ := discreteTopology_diskBoundary_one.{max u v}
    exact continuous_of_discreteTopology

@[simp] private lemma edgeAttach_minus (e : ULift.{u} ↥E(G)) :
    edgeAttach G e diskBoundaryMinus = (Vert.equiv G).symm (edgeSrc G e.down) := by
  simp [edgeAttach]

@[simp] private lemma edgeAttach_plus (e : ULift.{u} ↥E(G)) :
    edgeAttach G e diskBoundaryPlus = (Vert.equiv G).symm (edgeTgt G e.down) := by
  simp [edgeAttach]

/-- Every attaching map `edgeAttach G e` lands in the `0`-skeleton `skeletonLT _ 1` of
`Vert G`. -/
theorem edgeAttach_mem_skeletonLT (e : ULift.{u} ↥E(G))
    (s : TopCat.diskBoundary.{max u v} 1) :
    edgeAttach G e s ∈ (skeletonLT (Set.univ : Set (Vert G)) (edgeDim G e) : Set (Vert G)) := by
  have hsk : (skeletonLT (Set.univ : Set (Vert G)) 1 : Set (Vert G)) = Set.univ := by
    refine subset_antisymm (subset_univ _) fun y _ ↦ ?_
    obtain ⟨m, j, hy⟩ : ∃ m, ∃ j : cell (Set.univ : Set (Vert G)) m, y ∈ openCell m j := by
      simpa using
        (CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set (Vert G)))).symm.subset
          (mem_univ y)
    exact m.casesOn (fun j hy ↦ CWComplex.mem_skeletonLT_iff.mpr ⟨0, zero_lt_one, j, hy⟩)
      (fun k j _ ↦ (TauCeti.isEmpty_cell_univ_succ k).elim j) j hy
  change edgeAttach G e s ∈ (skeletonLT (Set.univ : Set (Vert G)) 1 : Set (Vert G))
  rw [hsk]; exact mem_univ _

/-- Relative CW base inclusion of the disjoint union of edge boundaries into the disjoint union of
edge `1`-disks. -/
abbrev edgeBaseInclusion (G : Graph V E) :=
  @TauCeti.relCWBaseInclusion _ _
    (Set.univ.sigma fun i ↦ (Set.univ : Set (TopCat.disk.{max u v} (edgeDim G i))))
    (Set.univ.sigma fun i ↦ Set.range (TopCat.diskBoundaryInclusion.{max u v} (edgeDim G i)))
    (TauCeti.sigmaDiskRelCWComplex (edgeDim G))

/-- Canonical `1`-dimensional classical CW geometric realization `|G|` of a multigraph
`G : Graph V E`, obtained by attaching one compact `1`-disk per edge `e : ↥E(G)` to the discrete
vertex space `Vert G` along `edgeSrc G e` and `edgeTgt G e`. -/
@[expose] def Realization : Type (max u v) :=
  (pushout (edgeBaseInclusion G)
    (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (edgeAttach G))) : TopCat.{max u v})

/-- Topological space structure on `Realization G`. -/
instance instTopologicalSpaceRealization : TopologicalSpace (Realization G) :=
  (pushout (edgeBaseInclusion G)
    (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (edgeAttach G))) : TopCat.{max u v}).str

/-- `Realization G` is a Hausdorff (`T2`) space. -/
instance instT2SpaceRealization : T2Space (Realization G) := by
  let _ := TauCeti.sigmaDiskRelCWComplex (edgeDim G)
  exact TauCeti.t2Space_relCWAdjunctionSpace (TauCeti.sigmaDiskAttachingMap (edgeAttach G))

/-- Classical CW complex structure on the whole space `Set.univ : Set (Realization G)`, with
`0`-cells indexed by `↥V(G)`, `1`-cells indexed by `↥E(G)`, and no cells of dimension `≥ 2`. -/
instance instCWComplexRealization : CWComplex (Set.univ : Set (Realization G)) :=
  TauCeti.sigmaDiskAdjunctionCWComplex (edgeDim G) (edgeAttach G) (edgeAttach_mem_skeletonLT G)

/-- Continuous inclusion of the lifted discrete `0`-skeleton `Vert G` into `Realization G`. -/
def vertIncl : C(Vert G, Realization G) :=
  (pushout.inr (edgeBaseInclusion G)
    (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (edgeAttach G)))).hom

/-- Canonical inclusion of actual vertices `↥V(G)` into `Realization G`. -/
def vertexIncl (v : ↥V(G)) : Realization G :=
  vertIncl G ((Vert.equiv G).symm v)

theorem vertexIncl_def (v : ↥V(G)) :
    vertexIncl G v = vertIncl G ((Vert.equiv G).symm v) := by rfl

@[simp, grind =]
theorem vertIncl_apply (w : Vert G) :
    vertIncl G w = vertexIncl G (Vert.equiv G w) := by rfl

theorem vertIncl_symm_equiv (v : ↥V(G)) :
    vertIncl G ((Vert.equiv G).symm v) = vertexIncl G v := by simp

/-- The `0`-skeleton inclusion `vertIncl G : Vert G → Realization G` is a closed embedding. -/
theorem isClosedEmbedding_vertIncl : IsClosedEmbedding (vertIncl G) := by
  let _ := TauCeti.sigmaDiskRelCWComplex (edgeDim G)
  exact TauCeti.isClosedEmbedding_pushout_inr_relCWBaseInclusion
    (C := Set.univ.sigma fun i ↦ (Set.univ : Set (TopCat.disk.{max u v} (edgeDim G i))))
    (TauCeti.sigmaDiskAttachingMap (edgeAttach G))

/-- The vertex inclusion `vertexIncl G : ↥V(G) → Realization G` is injective. -/
theorem vertexIncl_injective : Injective (vertexIncl G) :=
  (isClosedEmbedding_vertIncl G).injective.comp (Vert.equiv G).symm.injective

@[simp, grind =]
theorem vertexIncl_inj {u w : ↥V(G)} : vertexIncl G u = vertexIncl G w ↔ u = w :=
  (vertexIncl_injective G).eq_iff

/-- When the ambient vertex carrier `V` carries the discrete topology, `vertexIncl G` is a closed
embedding. -/
theorem isClosedEmbedding_vertexIncl [TopologicalSpace V] [DiscreteTopology V] :
    IsClosedEmbedding (vertexIncl G) := by
  let hemb : ↥V(G) ≃ₜ Vert G :=
    { toEquiv := (Vert.equiv G).symm
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact (isClosedEmbedding_vertIncl G).comp hemb.isClosedEmbedding

/-- The image of any subset of `↥V(G)` under `vertexIncl G` is closed in `Realization G`. -/
theorem isClosed_image_vertexIncl (s : Set ↥V(G)) : IsClosed (vertexIncl G '' s) := by
  have heq : vertexIncl G '' s = vertIncl G '' ((Vert.equiv G).symm '' s) := by
    rw [← image_comp]; rfl
  exact heq ▸ (isClosedEmbedding_vertIncl G).isClosedMap _ (isClosed_discrete _)

/-- The set of all vertex points `Set.range (vertexIncl G)` is closed in `Realization G`. -/
theorem isClosed_range_vertexIncl : IsClosed (Set.range (vertexIncl G)) :=
  image_univ ▸ isClosed_image_vertexIncl G univ

/-- The set of all vertex points `Set.range (vertexIncl G)` is discrete in `Realization G`. -/
theorem isDiscrete_range_vertexIncl : IsDiscrete (Set.range (vertexIncl G)) := by
  have hr : Set.range (vertexIncl G) = Set.range (vertIncl G) := by
    ext p; simp only [mem_range, vertIncl_apply]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨(Vert.equiv G).symm v, by simpa using hv⟩, fun ⟨w, hw⟩ ↦ ⟨_, hw⟩⟩
  exact hr ▸ isDiscrete_iff_discreteTopology.mpr
    (isClosedEmbedding_vertIncl G).isEmbedding.toHomeomorph.discreteTopology

/-- Characteristic continuous map `C(closedBall (0 : Fin 1 → ℝ) 1, Realization G)` of an edge
`e : ↥E(G)`, sending `-1` to `vertexIncl G (edgeSrc G e)` and `+1` to
`vertexIncl G (edgeTgt G e)`. -/
def edgeCharMap (e : ↥E(G)) : C(closedBall (0 : Fin 1 → ℝ) 1, Realization G) :=
  (pushout.inl (edgeBaseInclusion G)
    (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (edgeAttach G)))).hom.comp
    (ContinuousMap.mk
      (fun x ↦ ⟨⟨ULift.up e, (TauCeti.diskHomeomorphClosedBall.{max u v} 1).symm x⟩,
        mk_mem_sigma (mem_univ _) (mem_univ _)⟩)
      (Continuous.subtype_mk
        ((continuous_sigmaMk :
            Continuous (Sigma.mk
              (β := fun i : ULift.{u} ↥E(G) ↦ TopCat.disk.{max u v} (edgeDim G i))
              (ULift.up e))).comp
          (TauCeti.diskHomeomorphClosedBall.{max u v} 1).symm.continuous)
        fun _ ↦ mk_mem_sigma (mem_univ _) (mem_univ _)))

private lemma edgeCharMap_boundary (e : ↥E(G)) (x : closedBall (0 : Fin 1 → ℝ) 1)
    (s : TopCat.diskBoundary.{max u v} 1)
    (hx : (TauCeti.diskHomeomorphClosedBall.{max u v} 1).symm x =
      TopCat.diskBoundaryInclusion.{max u v} 1 s) :
    edgeCharMap G e x = vertIncl G (edgeAttach G (ULift.up e) s) := by
  let _ := TauCeti.sigmaDiskRelCWComplex (edgeDim G)
  have hcond := ConcreteCategory.congr_hom
    (pushout.condition (f := edgeBaseInclusion G)
      (g := TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (edgeAttach G))))
    ((TauCeti.sigmaDiskBoundaryHomeomorph (edgeDim G)).symm ⟨ULift.up e, s⟩)
  simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom,
    TauCeti.sigmaDiskAttachingMap_apply] at hcond
  refine Eq.trans ?_ hcond
  refine congrArg (pushout.inl (edgeBaseInclusion G)
    (TopCat.ofHom (TauCeti.sigmaDiskAttachingMap (edgeAttach G)))) (Subtype.ext ?_)
  change (⟨ULift.up e, (TauCeti.diskHomeomorphClosedBall.{max u v} 1).symm x⟩ :
      Σ i : ULift.{u} ↥E(G), TopCat.disk.{max u v} (edgeDim G i)) =
    ((TauCeti.sigmaDiskBoundaryHomeomorph (edgeDim G)).symm ⟨ULift.up e, s⟩ :
      Σ i : ULift.{u} ↥E(G), TopCat.disk.{max u v} (edgeDim G i))
  rw [TauCeti.coe_sigmaDiskBoundaryHomeomorph_symm_apply, hx]

/-- At the left endpoint `-1`, `edgeCharMap G e` evaluates to `vertexIncl G (edgeSrc G e)`. -/
@[simp, grind =]
theorem edgeCharMap_neg_one (e : ↥E(G)) :
    edgeCharMap G e ⟨-1, by simp⟩ = vertexIncl G (edgeSrc G e) := by
  rw [edgeCharMap_boundary G e ⟨-1, by simp⟩ diskBoundaryMinus
    diskHomeomorphClosedBall_symm_neg_one, edgeAttach_minus, vertIncl_symm_equiv]

/-- At the right endpoint `+1`, `edgeCharMap G e` evaluates to `vertexIncl G (edgeTgt G e)`. -/
@[simp, grind =]
theorem edgeCharMap_one (e : ↥E(G)) :
    edgeCharMap G e ⟨1, by simp⟩ = vertexIncl G (edgeTgt G e) := by
  rw [edgeCharMap_boundary G e ⟨1, by simp⟩ diskBoundaryPlus
    diskHomeomorphClosedBall_symm_one, edgeAttach_plus, vertIncl_symm_equiv]

/-- Evaluation of `edgeCharMap G e` at any point of `closedBall 0 1` whose coordinate is `-1`. -/
theorem edgeCharMap_of_apply_zero_eq_neg_one (e : ↥E(G))
    {x : closedBall (0 : Fin 1 → ℝ) 1} (hx : (x : Fin 1 → ℝ) 0 = -1) :
    edgeCharMap G e x = vertexIncl G (edgeSrc G e) := by
  rw [show x = ⟨-1, by simp⟩ from Subtype.ext (funext fun i ↦ Subsingleton.elim i 0 ▸ hx),
    edgeCharMap_neg_one]

/-- Evaluation of `edgeCharMap G e` at any point of `closedBall 0 1` whose coordinate is `1`. -/
theorem edgeCharMap_of_apply_zero_eq_one (e : ↥E(G))
    {x : closedBall (0 : Fin 1 → ℝ) 1} (hx : (x : Fin 1 → ℝ) 0 = 1) :
    edgeCharMap G e x = vertexIncl G (edgeTgt G e) := by
  rw [show x = ⟨1, by simp⟩ from Subtype.ext (funext fun i ↦ Subsingleton.elim i 0 ▸ hx),
    edgeCharMap_one]

end Construction

/-! ### 3. Cell Structure, Open/Closed Cells, Frontiers, and `1`-Skeleton Correspondence -/

section CellStructure
variable {V : Type u} {E : Type v} (G : Graph V E)

/-- Canonical bijection between the `0`-cells of `Realization G` and the actual vertices
`↥V(G)`. -/
def realizationCellZeroEquiv : cell (Set.univ : Set (Realization G)) 0 ≃ ↥V(G) :=
  have : IsEmpty {i : ULift.{u} ↥E(G) // edgeDim G i = 0} := ⟨fun h ↦ Nat.one_ne_zero h.2⟩
  (TauCeti.sigmaDiskAdjunctionCWComplexCellEquiv (edgeDim G) (edgeAttach G)
    (edgeAttach_mem_skeletonLT G) 0).trans
    ((Equiv.sumEmpty _ _).trans ((Equiv.Set.univ (Vert G)).trans (Vert.equiv G)))

/-- Canonical bijection between the `1`-cells of `Realization G` and the actual edges
`↥E(G)`. -/
def realizationCellOneEquiv : cell (Set.univ : Set (Realization G)) 1 ≃ ↥E(G) :=
  (TauCeti.sigmaDiskAdjunctionCWComplexCellEquiv (edgeDim G) (edgeAttach G)
    (edgeAttach_mem_skeletonLT G) 1).trans
    ((Equiv.emptySum _ _).trans ((Equiv.subtypeUnivEquiv fun _ ↦ rfl).trans Equiv.ulift))

/-- `Realization G` has no cells of dimension `m ≥ 2`. -/
theorem isEmpty_realizationCell_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    IsEmpty (cell (Set.univ : Set (Realization G)) m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have : IsEmpty (cell (Set.univ : Set (Vert G)) (k + 2)) :=
    TauCeti.isEmpty_cell_univ_succ (k + 1)
  have : IsEmpty {i : ULift.{u} ↥E(G) // edgeDim G i = k + 2} :=
    ⟨fun x ↦ by have : 1 = k + 2 := x.2; omega⟩
  exact (TauCeti.sigmaDiskAdjunctionCWComplexCellEquiv (edgeDim G) (edgeAttach G)
    (edgeAttach_mem_skeletonLT G) (k + 2)).isEmpty

/-- `Realization G` is unconditionally finite-dimensional as a CW complex (of cellular dimension
at most `1`). -/
instance instFiniteDimensionalRealization :
    RelCWComplex.FiniteDimensional (Set.univ : Set (Realization G)) where
  eventually_isEmpty_cell :=
    Filter.eventually_atTop.mpr ⟨2, fun _ hm ↦ isEmpty_realizationCell_of_two_le G hm⟩

/-- The characteristic map of any `0`-cell `c` of `Realization G` is constant at
`vertexIncl G (realizationCellZeroEquiv G c)`. -/
@[simp, grind =]
theorem map_zero_realization (c : cell (Set.univ : Set (Realization G)) 0) (x : Fin 0 → ℝ) :
    map (C := (Set.univ : Set (Realization G))) 0 c x =
      vertexIncl G (realizationCellZeroEquiv G c) := by
  obtain ⟨v, rfl⟩ : ∃ v, (realizationCellZeroEquiv G).symm v = c :=
    ⟨_, (realizationCellZeroEquiv G).symm_apply_apply c⟩
  rw [Equiv.apply_symm_apply, Subsingleton.elim x ![]]
  have hsymm : (realizationCellZeroEquiv G).symm v =
      (TauCeti.sigmaDiskAdjunctionCWComplexCellEquiv (edgeDim G) (edgeAttach G)
        (edgeAttach_mem_skeletonLT G) 0).symm (.inl ⟨(Vert.equiv G).symm v, mem_univ _⟩) := rfl
  exact (congrArg (fun c' ↦ map (C := (Set.univ : Set (Realization G))) 0 c' ![]) hsymm).trans
    (TauCeti.sigmaDiskAdjunctionCWComplex_map_inl (edgeDim G) (edgeAttach G)
      (edgeAttach_mem_skeletonLT G) 0 ⟨(Vert.equiv G).symm v, mem_univ _⟩ ![])

theorem map_zero_realizationCellZeroEquiv_symm (v : ↥V(G)) (x : Fin 0 → ℝ) :
    map (C := (Set.univ : Set (Realization G))) 0 ((realizationCellZeroEquiv G).symm v) x =
      vertexIncl G v := by simp

/-- The open `0`-cell of `c` in `Realization G` is
`{vertexIncl G (realizationCellZeroEquiv G c)}`. -/
@[simp, grind =]
theorem openCell_zero_realization (c : cell (Set.univ : Set (Realization G)) 0) :
    openCell (C := (Set.univ : Set (Realization G))) 0 c =
      {vertexIncl G (realizationCellZeroEquiv G c)} := by
  rw [openCell_zero_eq_singleton, map_zero_realization]

theorem openCell_zero_realizationCellZeroEquiv_symm (v : ↥V(G)) :
    openCell (C := (Set.univ : Set (Realization G))) 0 ((realizationCellZeroEquiv G).symm v) =
      {vertexIncl G v} := by simp

/-- The closed `0`-cell of `c` in `Realization G` is
`{vertexIncl G (realizationCellZeroEquiv G c)}`. -/
@[simp, grind =]
theorem closedCell_zero_realization (c : cell (Set.univ : Set (Realization G)) 0) :
    closedCell (C := (Set.univ : Set (Realization G))) 0 c =
      {vertexIncl G (realizationCellZeroEquiv G c)} := by
  rw [closedCell_zero_eq_singleton, map_zero_realization]

theorem closedCell_zero_realizationCellZeroEquiv_symm (v : ↥V(G)) :
    closedCell (C := (Set.univ : Set (Realization G))) 0 ((realizationCellZeroEquiv G).symm v) =
      {vertexIncl G v} := by simp

/-- On `closedBall 0 1`, the CW characteristic map `map 1` of the `1`-cell associated to
`e : ↥E(G)` agrees with `edgeCharMap G e`. -/
@[simp, grind =]
theorem map_one_realizationCellOneEquiv_symm_apply (e : ↥E(G))
    (x : closedBall (0 : Fin 1 → ℝ) 1) :
    map (C := (Set.univ : Set (Realization G))) 1 ((realizationCellOneEquiv G).symm e) x =
      edgeCharMap G e x := by
  have hsymm : (realizationCellOneEquiv G).symm e =
      (TauCeti.sigmaDiskAdjunctionCWComplexCellEquiv (edgeDim G) (edgeAttach G)
        (edgeAttach_mem_skeletonLT G) 1).symm (.inr ⟨ULift.up e, rfl⟩) := rfl
  exact (congrArg (fun c' ↦ map (C := (Set.univ : Set (Realization G))) 1 c' x) hsymm).trans
    (TauCeti.sigmaDiskAdjunctionCWComplex_map_inr (edgeDim G) (edgeAttach G)
      (edgeAttach_mem_skeletonLT G) (ULift.up e) x)

/-- No vertex point `vertexIncl G v` lies in any open `1`-cell of `Realization G`. -/
@[simp]
theorem vertexIncl_notMem_openCell_one (v : ↥V(G))
    (c : cell (Set.univ : Set (Realization G)) 1) :
    vertexIncl G v ∉ openCell (C := (Set.univ : Set (Realization G))) 1 c :=
  (disjoint_openCell_of_ne (by simp)).notMem_of_mem_left
    (by simp : vertexIncl G v ∈ openCell (C := (Set.univ : Set (Realization G))) 0
      ((realizationCellZeroEquiv G).symm v))

/-- Every open `1`-cell of `Realization G` is disjoint from `Set.range (vertexIncl G)`. -/
theorem disjoint_openCell_one_range_vertexIncl (c : cell (Set.univ : Set (Realization G)) 1) :
    Disjoint (openCell (C := (Set.univ : Set (Realization G))) 1 c)
      (Set.range (vertexIncl G)) :=
  disjoint_right.mpr fun _ ⟨v, hv⟩ ↦ hv ▸ vertexIncl_notMem_openCell_one G v c

/-- The open `1`-cell of `e : ↥E(G)` is the image of `{x | (x : Fin 1 → ℝ) ∈ ball 0 1}` under
`edgeCharMap G e`. -/
theorem openCell_one_eq_image_edgeCharMap (e : ↥E(G)) :
    openCell (C := (Set.univ : Set (Realization G))) 1 ((realizationCellOneEquiv G).symm e) =
      edgeCharMap G e '' {x : closedBall (0 : Fin 1 → ℝ) 1 | (x : Fin 1 → ℝ) ∈ ball 0 1} := by
  ext p; simp only [openCell, mem_image, mem_ofPred_eq, Subtype.exists]
  exact ⟨fun ⟨x, hx, hp⟩ ↦ ⟨x, ball_subset_closedBall hx, hx,
      (map_one_realizationCellOneEquiv_symm_apply G e
        ⟨x, ball_subset_closedBall hx⟩).symm.trans hp⟩,
    fun ⟨x, hxcl, hx, hp⟩ ↦ ⟨x, hx,
      (map_one_realizationCellOneEquiv_symm_apply G e ⟨x, hxcl⟩).trans hp⟩⟩

/-- The closed `1`-cell of `e : ↥E(G)` is `Set.range (edgeCharMap G e)`. -/
theorem closedCell_one_eq_range_edgeCharMap (e : ↥E(G)) :
    closedCell (C := (Set.univ : Set (Realization G))) 1 ((realizationCellOneEquiv G).symm e) =
      Set.range (edgeCharMap G e) := by
  ext p; simp only [closedCell, mem_image, mem_range, Subtype.exists]
  exact ⟨fun ⟨x, hx, hp⟩ ↦ ⟨x, hx,
      (map_one_realizationCellOneEquiv_symm_apply G e ⟨x, hx⟩).symm.trans hp⟩,
    fun ⟨x, hx, hp⟩ ↦ ⟨x, hx,
      (map_one_realizationCellOneEquiv_symm_apply G e ⟨x, hx⟩).trans hp⟩⟩

/-- `edgeCharMap G e` is injective on the interior `{x | (x : Fin 1 → ℝ) ∈ ball 0 1}`. -/
theorem injOn_edgeCharMap_interior (e : ↥E(G)) :
    Set.InjOn (edgeCharMap G e)
      {x : closedBall (0 : Fin 1 → ℝ) 1 | (x : Fin 1 → ℝ) ∈ ball 0 1} := by
  intro x hx y hy hxy
  apply Subtype.ext
  refine (map (C := (Set.univ : Set (Realization G))) 1
    ((realizationCellOneEquiv G).symm e)).injOn (by rwa [source_eq]) (by rwa [source_eq]) ?_
  rwa [map_one_realizationCellOneEquiv_symm_apply, map_one_realizationCellOneEquiv_symm_apply]

/-- The cell frontier of the `1`-cell of `e : ↥E(G)` is
`{vertexIncl G (edgeSrc G e), vertexIncl G (edgeTgt G e)}`. -/
@[simp, grind =]
theorem cellFrontier_one_realizationCellOneEquiv_symm (e : ↥E(G)) :
    cellFrontier (C := (Set.univ : Set (Realization G))) 1
      ((realizationCellOneEquiv G).symm e) =
      {vertexIncl G (edgeSrc G e), vertexIncl G (edgeTgt G e)} := by
  rw [cellFrontier_one_eq, image_pair]
  have h1 := map_one_realizationCellOneEquiv_symm_apply G e ⟨-1, by simp⟩
  have h2 := map_one_realizationCellOneEquiv_symm_apply G e ⟨1, by simp⟩
  simp only [edgeCharMap_neg_one, edgeCharMap_one] at h1 h2
  rw [h1, h2]

/-- Whenever `e : ↥E(G)` links `u` and `w` in `G`, the cell frontier of its `1`-cell in
`Realization G` is `{vertexIncl G u, vertexIncl G w}`. -/
theorem cellFrontier_one_eq_of_isLink {e : ↥E(G)} {u w : ↥V(G)} (h : G.IsLink e.1 u.1 w.1) :
    cellFrontier (C := (Set.univ : Set (Realization G))) 1
      ((realizationCellOneEquiv G).symm e) =
      {vertexIncl G u, vertexIncl G w} := by
  rw [cellFrontier_one_realizationCellOneEquiv_symm]
  rcases (isLink_iff_eq_edgeSrc_edgeTgt G e u w).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Set.pair_comm _ _

/-- The closed `1`-cell of `e : ↥E(G)` is the union of its open `1`-cell with its two endpoint
vertices `{vertexIncl G (edgeSrc G e), vertexIncl G (edgeTgt G e)}`. -/
@[simp, grind =]
theorem closedCell_one_realizationCellOneEquiv_symm (e : ↥E(G)) :
    closedCell (C := (Set.univ : Set (Realization G))) 1
      ((realizationCellOneEquiv G).symm e) =
      openCell (C := (Set.univ : Set (Realization G))) 1 ((realizationCellOneEquiv G).symm e) ∪
        {vertexIncl G (edgeSrc G e), vertexIncl G (edgeTgt G e)} := by
  rw [← cellFrontier_union_openCell_eq_closedCell, union_comm,
    cellFrontier_one_realizationCellOneEquiv_symm]

/-- Closed `1`-cell decomposition in terms of any linked endpoint pair `G.IsLink e.1 u.1 w.1`. -/
theorem closedCell_one_eq_of_isLink {e : ↥E(G)} {u w : ↥V(G)} (h : G.IsLink e.1 u.1 w.1) :
    closedCell (C := (Set.univ : Set (Realization G))) 1
      ((realizationCellOneEquiv G).symm e) =
      openCell (C := (Set.univ : Set (Realization G))) 1 ((realizationCellOneEquiv G).symm e) ∪
        {vertexIncl G u, vertexIncl G w} := by
  rw [← cellFrontier_union_openCell_eq_closedCell, union_comm, cellFrontier_one_eq_of_isLink G h]

/-- A point `edgeCharMap G e x` lies in the open `1`-cell of `e` if and only if `x` lies in the
open ball `ball 0 1`. -/
@[simp, grind =]
theorem edgeCharMap_mem_openCell_iff (e : ↥E(G)) (x : closedBall (0 : Fin 1 → ℝ) 1) :
    edgeCharMap G e x ∈
      openCell (C := (Set.univ : Set (Realization G))) 1 ((realizationCellOneEquiv G).symm e) ↔
      (x : Fin 1 → ℝ) ∈ ball 0 1 := by
  refine ⟨fun h ↦ by_contra fun hnb ↦ ?_, fun hx ↦ ?_⟩
  · have hsp : (x : Fin 1 → ℝ) ∈ sphere 0 1 := by
      rw [← closedBall_sdiff_ball]; exact ⟨x.2, hnb⟩
    rcases abs_eq zero_le_one |>.mp ((mem_sphere_fin_one_iff _).mp hsp) with h1 | h1
    · exact vertexIncl_notMem_openCell_one G (edgeTgt G e) _
        (edgeCharMap_of_apply_zero_eq_one G e h1 ▸ h)
    · exact vertexIncl_notMem_openCell_one G (edgeSrc G e) _
        (edgeCharMap_of_apply_zero_eq_neg_one G e h1 ▸ h)
  · rw [openCell_one_eq_image_edgeCharMap G]; exact ⟨x, hx, rfl⟩

/-- Every point of `Realization G` is either a vertex `vertexIncl G v` or an interior edge point
`edgeCharMap G e x` with `(x : Fin 1 → ℝ) ∈ ball 0 1`. -/
theorem eq_vertexIncl_or_exists_edgeCharMap (p : Realization G) :
    (∃ v : ↥V(G), p = vertexIncl G v) ∨
      ∃ (e : ↥E(G)) (x : closedBall (0 : Fin 1 → ℝ) 1),
        (x : Fin 1 → ℝ) ∈ ball 0 1 ∧ p = edgeCharMap G e x := by
  obtain ⟨m, c, hp⟩ : ∃ m, ∃ c : cell (Set.univ : Set (Realization G)) m,
      p ∈ openCell (C := (Set.univ : Set (Realization G))) m c := by
    simpa using (CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set (Realization G))))
      |>.symm.subset (mem_univ p)
  match m with
  | 0 =>
    rw [openCell_zero_realization, mem_singleton_iff] at hp
    exact Or.inl ⟨realizationCellZeroEquiv G c, hp⟩
  | 1 =>
    obtain ⟨e, rfl⟩ : ∃ e, (realizationCellOneEquiv G).symm e = c :=
      ⟨_, (realizationCellOneEquiv G).symm_apply_apply c⟩
    obtain ⟨x, hx, rfl⟩ := openCell_one_eq_image_edgeCharMap G e ▸ hp
    exact Or.inr ⟨e, x, hx, rfl⟩
  | k + 2 => exact (isEmpty_realizationCell_of_two_le G (Nat.le_add_left 2 k)).elim c

/-- The vertex range and edge characteristic images cover `Realization G`. -/
theorem range_vertexIncl_union_iUnion_range_edgeCharMap :
    Set.range (vertexIncl G) ∪ ⋃ e : ↥E(G), Set.range (edgeCharMap G e) = Set.univ :=
  eq_univ_of_forall fun p ↦ (eq_vertexIncl_or_exists_edgeCharMap G p).elim
    (fun ⟨v, hv⟩ ↦ Or.inl ⟨v, hv.symm⟩)
    (fun ⟨e, x, _, hp⟩ ↦ Or.inr (mem_iUnion.mpr ⟨e, x, hp.symm⟩))

/-- Exact link correspondence between `CWComplex.OneSkeletonGraph (Set.univ : Set (Realization G))`
and the multigraph `G` under `realizationCellZeroEquiv` and `realizationCellOneEquiv`. -/
@[grind =]
theorem oneSkeletonGraph_realization_isLink_iff (e : ↥E(G)) (u w : ↥V(G)) :
    (CWComplex.OneSkeletonGraph (Set.univ : Set (Realization G))).IsLink
      ((realizationCellOneEquiv G).symm e)
      ((realizationCellZeroEquiv G).symm u)
      ((realizationCellZeroEquiv G).symm w) ↔
      G.IsLink e.1 u.1 w.1 := by
  rw [CWComplex.OneSkeletonGraph.isLink_iff_pair, cellFrontier_one_realizationCellOneEquiv_symm,
    map_zero_realizationCellZeroEquiv_symm, map_zero_realizationCellZeroEquiv_symm,
    Set.pair_eq_pair_iff, isLink_iff_eq_edgeSrc_edgeTgt G]
  simp only [vertexIncl_inj G]; tauto

/-- Simple-graph isomorphism between the `1`-skeleton simple graph of `Realization G` and the
underlying simple graph `G.toSimpleGraph`. -/
def oneSkeletonSimpleGraphIso :
    (CWComplex.OneSkeletonGraph (Set.univ : Set (Realization G))).toSimpleGraph ≃g
      G.toSimpleGraph where
  toFun c := realizationCellZeroEquiv G c.1
  invFun v := ⟨(realizationCellZeroEquiv G).symm v, trivial⟩
  left_inv c := Subtype.ext ((realizationCellZeroEquiv G).symm_apply_apply c.1)
  right_inv v := (realizationCellZeroEquiv G).apply_symm_apply v
  map_rel_iff' {c₁ c₂} := by
    simp only [Equiv.coe_fn_mk, _root_.Graph.toSimpleGraph_adj, ne_eq]
    refine and_congr (not_congr ?_) ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · rw [(realizationCellZeroEquiv G).injective.eq_iff, Subtype.ext_iff]
    · refine ⟨(realizationCellOneEquiv G).symm ⟨e, he.edge_mem⟩, ?_⟩
      simpa only [Equiv.symm_apply_apply] using
        (oneSkeletonGraph_realization_isLink_iff G ⟨e, he.edge_mem⟩
          (realizationCellZeroEquiv G c₁.1) (realizationCellZeroEquiv G c₂.1)).mpr he
    · refine ⟨(realizationCellOneEquiv G c).1, (oneSkeletonGraph_realization_isLink_iff G
        (realizationCellOneEquiv G c) _ _).mp ?_⟩
      simpa only [Equiv.symm_apply_apply] using hc

end CellStructure

/-! ### 4. Universal Pushout Eliminators (`lift` and `liftUnitInterval`) -/

section UniversalProperty
variable {V : Type u} {E : Type v}

private lemma two_mul_sub_one_mem_closedBall (t : unitInterval) :
    (fun _ : Fin 1 ↦ 2 * (t : ℝ) - 1) ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  rw [mem_closedBall_fin_one_iff, abs_le]
  exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

private lemma add_one_div_two_mem_unitInterval (x : closedBall (0 : Fin 1 → ℝ) 1) :
    ((x : Fin 1 → ℝ) 0 + 1) / 2 ∈ unitInterval := by
  have hx := abs_le.mp ((mem_closedBall_fin_one_iff _).mp x.2)
  exact ⟨by linarith, by linarith⟩

/-- Affine homeomorphism `unitInterval ≃ₜ closedBall (0 : Fin 1 → ℝ) 1` sending `t ∈ [0, 1]` to
`2t - 1 ∈ [-1, 1]`. -/
def unitIntervalHomeomorphClosedBallOne :
    unitInterval ≃ₜ closedBall (0 : Fin 1 → ℝ) 1 where
  toFun t := ⟨fun _ ↦ 2 * (t : ℝ) - 1, two_mul_sub_one_mem_closedBall t⟩
  invFun x := ⟨((x : Fin 1 → ℝ) 0 + 1) / 2, add_one_div_two_mem_unitInterval x⟩
  left_inv t := Subtype.ext (by ring)
  right_inv x := Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; ring)
  continuous_toFun :=
    Continuous.subtype_mk (continuous_pi fun _ ↦ by fun_prop) two_mul_sub_one_mem_closedBall
  continuous_invFun :=
    Continuous.subtype_mk
      ((((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).add
        continuous_const).div_const 2)
      add_one_div_two_mem_unitInterval

@[simp] theorem unitIntervalHomeomorphClosedBallOne_zero :
    unitIntervalHomeomorphClosedBallOne 0 = ⟨-1, by simp⟩ :=
  Subtype.ext (funext fun _ ↦ by simp [unitIntervalHomeomorphClosedBallOne])

@[simp] theorem unitIntervalHomeomorphClosedBallOne_one :
    unitIntervalHomeomorphClosedBallOne 1 = ⟨1, by simp⟩ :=
  Subtype.ext (funext fun _ ↦ by norm_num [unitIntervalHomeomorphClosedBallOne])

/-- The interior of `[0, 1]` corresponds to the open unit ball `ball 0 1` under
`unitIntervalHomeomorphClosedBallOne`. -/
theorem unitIntervalHomeomorphClosedBallOne_mem_ball_iff (t : unitInterval) :
    (unitIntervalHomeomorphClosedBallOne t : Fin 1 → ℝ) ∈ ball 0 1 ↔
      (t : ℝ) ∈ Set.Ioo 0 1 := by
  rw [mem_ball_fin_one_iff, abs_lt, Set.mem_Ioo]
  change -1 < 2 * (t : ℝ) - 1 ∧ 2 * (t : ℝ) - 1 < 1 ↔ 0 < (t : ℝ) ∧ (t : ℝ) < 1
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Continuous unit-interval edge path `C(unitInterval, Realization G)` of `e : ↥E(G)`, sending
`0` to `vertexIncl G (edgeSrc G e)` and `1` to `vertexIncl G (edgeTgt G e)`. -/
def edgePath (G : Graph V E) (e : ↥E(G)) : C(unitInterval, Realization G) :=
  (edgeCharMap G e).comp ⟨unitIntervalHomeomorphClosedBallOne,
    unitIntervalHomeomorphClosedBallOne.continuous⟩

theorem edgePath_def (G : Graph V E) (e : ↥E(G)) (t : unitInterval) :
    edgePath G e t = edgeCharMap G e (unitIntervalHomeomorphClosedBallOne t) := by rfl

@[simp, grind =] theorem edgePath_zero (G : Graph V E) (e : ↥E(G)) :
    edgePath G e 0 = vertexIncl G (edgeSrc G e) := by simp [edgePath_def]

@[simp, grind =] theorem edgePath_one (G : Graph V E) (e : ↥E(G)) :
    edgePath G e 1 = vertexIncl G (edgeTgt G e) := by simp [edgePath_def]

namespace Realization

/-- A map `f : Realization G → Z` into any topological space `Z` is continuous if and only if its
composition with `edgeCharMap G e` is continuous for every edge `e : ↥E(G)`. -/
theorem continuous_iff {G : Graph V E} {Z : Type w} [TopologicalSpace Z]
    {f : Realization G → Z} :
    Continuous f ↔ ∀ e : ↥E(G), Continuous (f ∘ edgeCharMap G e) := by
  refine ⟨fun hf e ↦ hf.comp (edgeCharMap G e).continuous, fun h ↦ continuous_iff_isClosed.mpr
    fun K hK ↦ (CWComplex.closed (Set.univ : Set (Realization G)) (f ⁻¹' K) (subset_univ _)).mpr
      fun m c ↦ ?_⟩
  match m with
  | 0 =>
    rw [closedCell_zero_realization G]
    exact ((finite_singleton _).subset inter_subset_right).isClosed
  | 1 =>
    obtain ⟨e, rfl⟩ : ∃ e, (realizationCellOneEquiv G).symm e = c :=
      ⟨_, (realizationCellOneEquiv G).symm_apply_apply c⟩
    have himg : f ⁻¹' K ∩ Set.range (edgeCharMap G e) =
        edgeCharMap G e '' ((f ∘ edgeCharMap G e) ⁻¹' K) := by
      ext p; simp only [mem_inter_iff, mem_preimage, mem_range, mem_image, Function.comp_apply]
      exact ⟨fun ⟨hp, x, hx⟩ ↦ ⟨x, hx ▸ hp, hx⟩, fun ⟨x, hxK, hxp⟩ ↦ ⟨hxp ▸ hxK, x, hxp⟩⟩
    rw [closedCell_one_eq_range_edgeCharMap G, himg]
    exact ((hK.preimage (h e)).isCompact.image (edgeCharMap G e).continuous).isClosed
  | k + 2 => exact (isEmpty_realizationCell_of_two_le G (Nat.le_add_left 2 k)).elim c

private def liftFun (G : Graph V E) {Z : Type w} [TopologicalSpace Z] (fv : ↥V(G) → Z)
    (fe : ∀ _ : ↥E(G), C(closedBall (0 : Fin 1 → ℝ) 1, Z)) (p : Realization G) : Z := by
  classical
  exact if hp : ∃ v : ↥V(G), p = vertexIncl G v then fv hp.choose
    else
      let h := (eq_vertexIncl_or_exists_edgeCharMap G p).resolve_left hp
      fe h.choose h.choose_spec.choose

private lemma liftFun_vertexIncl (G : Graph V E) {Z : Type w} [TopologicalSpace Z]
    (fv : ↥V(G) → Z) (fe : ∀ _ : ↥E(G), C(closedBall (0 : Fin 1 → ℝ) 1, Z)) (v : ↥V(G)) :
    liftFun G fv fe (vertexIncl G v) = fv v := by
  classical
  have hp : ∃ u : ↥V(G), vertexIncl G v = vertexIncl G u := ⟨v, rfl⟩
  rw [liftFun, dite_eq_left hp]
  exact congrArg fv (vertexIncl_injective G hp.choose_spec).symm

private lemma liftFun_edgeCharMap (G : Graph V E) {Z : Type w} [TopologicalSpace Z]
    (fv : ↥V(G) → Z) (fe : ∀ _ : ↥E(G), C(closedBall (0 : Fin 1 → ℝ) 1, Z))
    (hsrc : ∀ e : ↥E(G), fe e ⟨-1, by simp⟩ = fv (edgeSrc G e))
    (htgt : ∀ e : ↥E(G), fe e ⟨1, by simp⟩ = fv (edgeTgt G e))
    (e : ↥E(G)) (x : closedBall (0 : Fin 1 → ℝ) 1) :
    liftFun G fv fe (edgeCharMap G e x) = fe e x := by
  classical
  by_cases hball : (x : Fin 1 → ℝ) ∈ ball 0 1
  · have hmem := (edgeCharMap_mem_openCell_iff G e x).mpr hball
    have hnotv : ¬∃ v : ↥V(G), edgeCharMap G e x = vertexIncl G v :=
      fun ⟨v, hv⟩ ↦ vertexIncl_notMem_openCell_one G v _ (hv ▸ hmem)
    rw [liftFun, dite_eq_right hnotv]
    let h := (eq_vertexIncl_or_exists_edgeCharMap G (edgeCharMap G e x)).resolve_left hnotv
    let e' : ↥E(G) := h.choose
    let x' : closedBall (0 : Fin 1 → ℝ) 1 := h.choose_spec.choose
    have hx'ball : (x' : Fin 1 → ℝ) ∈ ball 0 1 := h.choose_spec.choose_spec.1
    have heq : edgeCharMap G e x = edgeCharMap G e' x' := h.choose_spec.choose_spec.2
    have hmem' := heq.symm ▸ (edgeCharMap_mem_openCell_iff G e' x').mpr hx'ball
    have hee' : e = e' := by_contra fun hne ↦
      (disjoint_openCell_of_ne (fun hc ↦ hne ((realizationCellOneEquiv G).symm.injective
        (eq_of_heq (Sigma.mk.inj_iff.mp hc).2)))).notMem_of_mem_left hmem hmem'
    have hxx' : x = x' := injOn_edgeCharMap_interior G e hball hx'ball
      (heq.trans (congrArg (fun a ↦ edgeCharMap G a x') hee'.symm))
    exact (congrArg₂ (fun a b ↦ fe a b) hee' hxx').symm
  · have hsp : (x : Fin 1 → ℝ) ∈ sphere 0 1 := by
      rw [← closedBall_sdiff_ball]; exact ⟨x.2, hball⟩
    rcases abs_eq zero_le_one |>.mp ((mem_sphere_fin_one_iff _).mp hsp) with hx1 | hx1
    · rw [show x = ⟨1, by simp⟩ from Subtype.ext (funext fun i ↦ Subsingleton.elim i 0 ▸ hx1),
        edgeCharMap_one, liftFun_vertexIncl, htgt]
    · rw [show x = ⟨-1, by simp⟩ from Subtype.ext (funext fun i ↦ Subsingleton.elim i 0 ▸ hx1),
        edgeCharMap_neg_one, liftFun_vertexIncl, hsrc]

/-- **Universal pushout eliminator for `Realization G`.** Given vertex values `fv : ↥V(G) → Z` in
any topological space `Z` and continuous maps `fe e : C(closedBall (0 : Fin 1 → ℝ) 1, Z)` matching
`fv (edgeSrc G e)` at `-1` and `fv (edgeTgt G e)` at `+1`, there is a canonical continuous map
`C(Realization G, Z)` extending `fv` and `fe`. -/
def lift (G : Graph V E) {Z : Type w} [TopologicalSpace Z] (fv : ↥V(G) → Z)
    (fe : ∀ _ : ↥E(G), C(closedBall (0 : Fin 1 → ℝ) 1, Z))
    (hsrc : ∀ e : ↥E(G), fe e ⟨-1, by simp⟩ = fv (edgeSrc G e))
    (htgt : ∀ e : ↥E(G), fe e ⟨1, by simp⟩ = fv (edgeTgt G e)) :
    C(Realization G, Z) where
  toFun := liftFun G fv fe
  continuous_toFun := continuous_iff.mpr fun e ↦ by
    rw [show liftFun G fv fe ∘ edgeCharMap G e = fe e from
      funext (liftFun_edgeCharMap G fv fe hsrc htgt e)]
    exact (fe e).continuous

@[simp, grind =]
theorem lift_vertexIncl (G : Graph V E) {Z : Type w} [TopologicalSpace Z] (fv : ↥V(G) → Z)
    (fe : ∀ _ : ↥E(G), C(closedBall (0 : Fin 1 → ℝ) 1, Z))
    (hsrc : ∀ e : ↥E(G), fe e ⟨-1, by simp⟩ = fv (edgeSrc G e))
    (htgt : ∀ e : ↥E(G), fe e ⟨1, by simp⟩ = fv (edgeTgt G e)) (v : ↥V(G)) :
    lift G fv fe hsrc htgt (vertexIncl G v) = fv v :=
  liftFun_vertexIncl G fv fe v

@[simp, grind =]
theorem lift_edgeCharMap (G : Graph V E) {Z : Type w} [TopologicalSpace Z] (fv : ↥V(G) → Z)
    (fe : ∀ _ : ↥E(G), C(closedBall (0 : Fin 1 → ℝ) 1, Z))
    (hsrc : ∀ e : ↥E(G), fe e ⟨-1, by simp⟩ = fv (edgeSrc G e))
    (htgt : ∀ e : ↥E(G), fe e ⟨1, by simp⟩ = fv (edgeTgt G e))
    (e : ↥E(G)) (x : closedBall (0 : Fin 1 → ℝ) 1) :
    lift G fv fe hsrc htgt (edgeCharMap G e x) = fe e x :=
  liftFun_edgeCharMap G fv fe hsrc htgt e x

/-- Uniqueness part of the universal property of `Realization G`: two continuous maps out of
`Realization G` are equal as soon as they agree on every vertex and every edge characteristic
map. -/
@[ext]
theorem hom_ext {G : Graph V E} {Z : Type w} [TopologicalSpace Z] {f g : C(Realization G, Z)}
    (hv : ∀ v : ↥V(G), f (vertexIncl G v) = g (vertexIncl G v))
    (he : ∀ (e : ↥E(G)) (x : closedBall (0 : Fin 1 → ℝ) 1),
      f (edgeCharMap G e x) = g (edgeCharMap G e x)) : f = g := by
  ext p
  exact (eq_vertexIncl_or_exists_edgeCharMap G p).elim
    (fun ⟨v, hp⟩ ↦ hp ▸ hv v) (fun ⟨e, x, _, hp⟩ ↦ hp ▸ he e x)

/-- Unit-interval form of the universal eliminator on `Realization G`: given vertex values
`fv : ↥V(G) → Z` and continuous unit-interval paths `fe e : C(unitInterval, Z)` sending `0` to
`fv (edgeSrc G e)` and `1` to `fv (edgeTgt G e)`, assembles `C(Realization G, Z)`. -/
def liftUnitInterval (G : Graph V E) {Z : Type w} [TopologicalSpace Z] (fv : ↥V(G) → Z)
    (fe : ∀ _ : ↥E(G), C(unitInterval, Z))
    (hsrc : ∀ e : ↥E(G), fe e 0 = fv (edgeSrc G e))
    (htgt : ∀ e : ↥E(G), fe e 1 = fv (edgeTgt G e)) :
    C(Realization G, Z) :=
  lift G fv
    (fun e ↦ (fe e).comp ⟨unitIntervalHomeomorphClosedBallOne.symm,
      unitIntervalHomeomorphClosedBallOne.symm.continuous⟩)
    (fun e ↦ by
      rw [← unitIntervalHomeomorphClosedBallOne_zero]
      exact (congrArg (fe e) (unitIntervalHomeomorphClosedBallOne.symm_apply_apply 0)).trans
        (hsrc e))
    (fun e ↦ by
      rw [← unitIntervalHomeomorphClosedBallOne_one]
      exact (congrArg (fe e) (unitIntervalHomeomorphClosedBallOne.symm_apply_apply 1)).trans
        (htgt e))

@[simp, grind =]
theorem liftUnitInterval_vertexIncl (G : Graph V E) {Z : Type w} [TopologicalSpace Z]
    (fv : ↥V(G) → Z) (fe : ∀ _ : ↥E(G), C(unitInterval, Z))
    (hsrc : ∀ e : ↥E(G), fe e 0 = fv (edgeSrc G e))
    (htgt : ∀ e : ↥E(G), fe e 1 = fv (edgeTgt G e)) (v : ↥V(G)) :
    liftUnitInterval G fv fe hsrc htgt (vertexIncl G v) = fv v := by
  rw [liftUnitInterval, lift_vertexIncl]

@[simp, grind =]
theorem liftUnitInterval_edgePath (G : Graph V E) {Z : Type w} [TopologicalSpace Z]
    (fv : ↥V(G) → Z) (fe : ∀ _ : ↥E(G), C(unitInterval, Z))
    (hsrc : ∀ e : ↥E(G), fe e 0 = fv (edgeSrc G e))
    (htgt : ∀ e : ↥E(G), fe e 1 = fv (edgeTgt G e)) (e : ↥E(G)) (t : unitInterval) :
    liftUnitInterval G fv fe hsrc htgt (edgePath G e t) = fe e t := by
  rw [liftUnitInterval, edgePath_def, lift_edgeCharMap]
  exact congrArg (fe e) (unitIntervalHomeomorphClosedBallOne.symm_apply_apply t)

/-- Uniqueness of continuous maps out of `Realization G` in unit-interval form. -/
theorem hom_ext_unitInterval {G : Graph V E} {Z : Type w} [TopologicalSpace Z]
    {f g : C(Realization G, Z)}
    (hv : ∀ v : ↥V(G), f (vertexIncl G v) = g (vertexIncl G v))
    (he : ∀ (e : ↥E(G)) (t : unitInterval), f (edgePath G e t) = g (edgePath G e t)) :
    f = g :=
  hom_ext hv fun e x ↦ by
    simpa [edgePath_def] using he e (unitIntervalHomeomorphClosedBallOne.symm x)

/-- Cellwise bijectivity criterion for a map `f : Realization G → Z` in unit-interval form: if
`f` is injective on vertices, injective on each open edge `(0, 1)`, sends open edges disjointly
from vertices and pairwise disjointly from one another, and covers `Z`, then `f` is bijective. -/
theorem bijective_of_unitInterval_cells {G : Graph V E} {Z : Type w} {f : Realization G → Z}
    (hvinj : Injective (f ∘ vertexIncl G))
    (heinj : ∀ e : ↥E(G), Set.InjOn (f ∘ edgePath G e) {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1})
    (hdisj_ve : ∀ e : ↥E(G),
      Disjoint ((f ∘ edgePath G e) '' {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1})
        (Set.range (f ∘ vertexIncl G)))
    (hdisj_ee : Pairwise fun e₁ e₂ : ↥E(G) ↦
      Disjoint ((f ∘ edgePath G e₁) '' {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1})
        ((f ∘ edgePath G e₂) '' {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1}))
    (hcover : Set.range (f ∘ vertexIncl G) ∪
      ⋃ e : ↥E(G), (f ∘ edgePath G e) '' {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1} = Set.univ) :
    Bijective f := by
  have hdecomp (p : Realization G) :
      (∃ v : ↥V(G), p = vertexIncl G v) ∨
        ∃ (e : ↥E(G)) (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 ∧ p = edgePath G e t := by
    rcases eq_vertexIncl_or_exists_edgeCharMap G p with ⟨v, rfl⟩ | ⟨e, x, hx, rfl⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨e, unitIntervalHomeomorphClosedBallOne.symm x, by
        rwa [← unitIntervalHomeomorphClosedBallOne_mem_ball_iff, Homeomorph.apply_symm_apply],
        by simp [edgePath_def]⟩
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun z ↦ ?_⟩
  · rcases hdecomp p₁ with ⟨v₁, rfl⟩ | ⟨e₁, t₁, ht₁, rfl⟩ <;>
      rcases hdecomp p₂ with ⟨v₂, rfl⟩ | ⟨e₂, t₂, ht₂, rfl⟩
    · exact congrArg (vertexIncl G) (hvinj hp)
    · exact False.elim ((hdisj_ve e₂).notMem_of_mem_left ⟨t₂, ht₂, hp.symm⟩ ⟨v₁, rfl⟩)
    · exact False.elim ((hdisj_ve e₁).notMem_of_mem_left ⟨t₁, ht₁, rfl⟩ ⟨v₂, hp.symm⟩)
    · by_cases hee : e₁ = e₂
      · subst hee; exact congrArg (edgePath G e₁) (heinj e₁ ht₁ ht₂ hp)
      · exact False.elim ((hdisj_ee hee).notMem_of_mem_left ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hp.symm⟩)
  · rcases hcover ▸ mem_univ z with ⟨v, rfl⟩ | hz
    · exact ⟨vertexIncl G v, rfl⟩
    · obtain ⟨e, t, _, rfl⟩ := mem_iUnion.mp hz; exact ⟨edgePath G e t, rfl⟩

end Realization

end UniversalProperty

/-! ### 5. Connectivity, Cellular Dimension, Finiteness, Compactness, and Euler Characteristic -/

section ConnectivityAndEulerChar

private def connectedComponentsMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) : ConnectedComponents X → ConnectedComponents Y :=
  Quotient.lift (ConnectedComponents.mk ∘ f) fun x y hxy ↦ by
    have hx : x ∈ connectedComponent y :=
      ConnectedComponents.coe_eq_coe'.mp (Quotient.sound hxy)
    exact ConnectedComponents.coe_eq_coe'.mpr
      ((isPreconnected_connectedComponent.image f hf.continuousOn).subset_connectedComponent
        ⟨y, mem_connectedComponent, rfl⟩ ⟨x, hx, rfl⟩)

private def homeomorphConnectedComponentsEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := connectedComponentsMap e.continuous
  invFun := connectedComponentsMap e.symm.continuous
  left_inv := Quotient.ind fun x ↦ congrArg ConnectedComponents.mk (e.left_inv x)
  right_inv := Quotient.ind fun y ↦ congrArg ConnectedComponents.mk (e.right_inv y)

variable {V : Type u} {E : Type v} (G : Graph V E)

/-- `Realization G` is nonempty if and only if `V(G)` is nonempty. -/
theorem nonempty_realization_iff : Nonempty (Realization G) ↔ V(G).Nonempty := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨vertexIncl G ⟨v, hv⟩⟩⟩
  exact (eq_vertexIncl_or_exists_edgeCharMap G p).elim
    (fun ⟨v, _⟩ ↦ ⟨v.1, v.2⟩) (fun ⟨e, _, _, _⟩ ↦ ⟨(edgeSrc G e).1, (edgeSrc G e).2⟩)

/-- `Realization G` is empty if and only if `V(G) = ∅`. -/
theorem isEmpty_realization_iff : IsEmpty (Realization G) ↔ V(G) = ∅ := by
  rw [← not_nonempty_iff, nonempty_realization_iff G, Set.not_nonempty_iff_eq_empty]

/-- Canonical bijection between topological connected components
`ConnectedComponents (Realization G)` and multigraph connected-component subgraphs
`G.ConnectedComponent`. -/
def realizationConnectedComponentsEquiv :
    ConnectedComponents (Realization G) ≃ G.ConnectedComponent :=
  (homeomorphConnectedComponentsEquiv (Homeomorph.Set.univ (Realization G)).symm).trans
    ((CWComplex.connectedComponentsEquivGraph (Set.univ : Set (Realization G))).trans
      ((oneSkeletonSimpleGraphIso G).connectedComponentEquiv.trans G.connectedComponentEquiv.symm))

/-- The number of topological connected components of `Realization G` equals
`G.componentCount`. -/
theorem card_connectedComponents_realization :
    Nat.card (ConnectedComponents (Realization G)) = G.componentCount := by
  rw [_root_.Graph.componentCount_def]
  exact Nat.card_congr (realizationConnectedComponentsEquiv G)

/-- `Set.univ : Set (Realization G)` is connected if and only if the multigraph `G` is
connected. -/
theorem isConnected_realization_univ_iff :
    IsConnected (Set.univ : Set (Realization G)) ↔ G.Connected := by
  rw [CWComplex.isConnected_iff_oneSkeletonGraph_connected,
    (oneSkeletonSimpleGraphIso G).connected_iff,
    ← _root_.Graph.connected_iff_toSimpleGraph_connected]

/-- `Realization G` is a connected topological space if and only if the multigraph `G` is
connected. -/
theorem connectedSpace_realization_iff : ConnectedSpace (Realization G) ↔ G.Connected := by
  rw [connectedSpace_iff_univ, isConnected_realization_univ_iff G]

/-- `Realization G` is path-connected if and only if the multigraph `G` is connected. -/
theorem pathConnectedSpace_realization_iff :
    PathConnectedSpace (Realization G) ↔ G.Connected := by
  rw [pathConnectedSpace_iff_univ, ← CWComplex.isConnected_iff_isPathConnected,
    isConnected_realization_univ_iff G]

/-- The cellular dimension of `Realization G` is at most `1`. -/
theorem cellDim_realization_le_one :
    CWComplex.cellDim (Set.univ : Set (Realization G)) ≤ 1 := by
  rw [RelCWComplex.cellDim_le_iff]
  intro m ⟨c⟩
  match m with
  | 0 => exact_mod_cast zero_le_one
  | 1 => exact le_rfl
  | k + 2 => exact (isEmpty_realizationCell_of_two_le G (Nat.le_add_left 2 k)).elim c

/-- Whenever `G` has at least one edge, `Realization G` has exact cellular dimension `1`. -/
theorem cellDim_realization_eq_one_of_nonempty_edgeSet (hE : E(G).Nonempty) :
    CWComplex.cellDim (Set.univ : Set (Realization G)) = 1 :=
  let ⟨e, he⟩ := hE
  le_antisymm (cellDim_realization_le_one G)
    (RelCWComplex.le_cellDim_of_nonempty_cell ⟨(realizationCellOneEquiv G).symm ⟨e, he⟩⟩)

/-- When `V(G)` and `E(G)` are finite, `Set.univ : Set (Realization G)` is a finite CW
complex. -/
instance instFiniteRealization [_root_.Finite ↥V(G)] [_root_.Finite ↥E(G)] :
    RelCWComplex.Finite (Set.univ : Set (Realization G)) := by
  have : _root_.Finite (ULift.{u} ↥E(G)) := Finite.of_equiv ↥E(G) Equiv.ulift.symm
  exact TauCeti.finite_sigmaDiskAdjunctionCWComplex (edgeDim G) (edgeAttach G)
    (edgeAttach_mem_skeletonLT G)

/-- `Set.univ : Set (Realization G)` is a finite CW complex if and only if both `↥V(G)` and
`↥E(G)` are finite. -/
theorem finite_realization_iff :
    RelCWComplex.Finite (Set.univ : Set (Realization G)) ↔
      _root_.Finite ↥V(G) ∧ _root_.Finite ↥E(G) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have := h.finite_cell 0; have := h.finite_cell 1
  exact ⟨Finite.of_equiv _ (realizationCellZeroEquiv G),
    Finite.of_equiv _ (realizationCellOneEquiv G)⟩

/-- When `V(G)` and `E(G)` are finite, `Realization G` is compact. -/
instance instCompactSpaceRealization [_root_.Finite ↥V(G)] [_root_.Finite ↥E(G)] :
    CompactSpace (Realization G) :=
  isCompact_univ_iff.mp CWComplex.isCompact_of_finite

/-- `Realization G` is compact if and only if both `↥V(G)` and `↥E(G)` are finite. -/
theorem compactSpace_realization_iff :
    CompactSpace (Realization G) ↔ _root_.Finite ↥V(G) ∧ _root_.Finite ↥E(G) := by
  rw [← isCompact_univ_iff, CWComplex.isCompact_iff_finite, finite_realization_iff G]

/-- When `V(G)` and `E(G)` are finite, `Realization G` has finite CW type. -/
instance instFiniteCWTypeRealization [_root_.Finite ↥V(G)] [_root_.Finite ↥E(G)] :
    TauCeti.FiniteCWType (Realization G) :=
  (Homeomorph.Set.univ (Realization G)).symm.finiteCWType

/-- Continuous bijections from `Realization G` (constructed via `Realization.lift`) into a
Hausdorff space `Z` upgrade automatically to homeomorphisms `Realization G ≃ₜ Z` when `G` is
finite. -/
def Realization.homeomorphOfLift [_root_.Finite ↥V(G)] [_root_.Finite ↥E(G)]
    {Z : Type w} [TopologicalSpace Z] [T2Space Z]
    (fv : ↥V(G) → Z) (fe : ∀ _ : ↥E(G), C(closedBall (0 : Fin 1 → ℝ) 1, Z))
    (hsrc : ∀ e : ↥E(G), fe e ⟨-1, by simp⟩ = fv (edgeSrc G e))
    (htgt : ∀ e : ↥E(G), fe e ⟨1, by simp⟩ = fv (edgeTgt G e))
    (hbij : Bijective (Realization.lift G fv fe hsrc htgt)) :
    Realization G ≃ₜ Z :=
  (Realization.lift G fv fe hsrc htgt).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hbij)

/-- Continuous bijections from the realization of a finite multigraph into a Hausdorff space `Z`
upgrade automatically to homeomorphisms `Realization G ≃ₜ Z`. -/
def Realization.homeomorphOfLiftUnitInterval [_root_.Finite ↥V(G)] [_root_.Finite ↥E(G)]
    {Z : Type w} [TopologicalSpace Z] [T2Space Z]
    (fv : ↥V(G) → Z) (fe : ∀ _ : ↥E(G), C(unitInterval, Z))
    (hsrc : ∀ e : ↥E(G), fe e 0 = fv (edgeSrc G e))
    (htgt : ∀ e : ↥E(G), fe e 1 = fv (edgeTgt G e))
    (hbij : Bijective (Realization.liftUnitInterval G fv fe hsrc htgt)) :
    Realization G ≃ₜ Z :=
  (Realization.liftUnitInterval G fv fe hsrc htgt).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hbij)

/-- Alternating cell count `TauCeti.cwEulerChar` of `(Set.univ : Set (Realization G))` for any
multigraph `G`: `χ(|G|) = |V(G)| - |E(G)|` (with `Nat.card = 0` on infinite sets). -/
theorem cwEulerChar_realization_univ :
    TauCeti.cwEulerChar (Set.univ : Set (Realization G)) =
      (Nat.card ↥V(G) : ℤ) - (Nat.card ↥E(G) : ℤ) := by
  rw [TauCeti.cwEulerChar_eq_sum_range (Set.univ : Set (Realization G))
    (fun m hm ↦ isEmpty_realizationCell_of_two_le G hm), Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, one_mul, neg_one_mul,
    Nat.card_congr (realizationCellZeroEquiv G), Nat.card_congr (realizationCellOneEquiv G),
    sub_eq_add_neg]

/-- **Euler characteristic of a finite multigraph realization**: for any multigraph `G` with finite
vertex set `↥V(G)` and finite edge set `↥E(G)`, `χ(|G|) = |V(G)| - |E(G)|`. -/
theorem eulerChar_realization [_root_.Finite ↥V(G)] [_root_.Finite ↥E(G)] :
    TauCeti.eulerChar (Realization G) = (Nat.card ↥V(G) : ℤ) - (Nat.card ↥E(G) : ℤ) := by
  rw [TauCeti.eulerChar_eq_cwEulerChar (Homeomorph.Set.univ (Realization G)).symm.toHomotopyEquiv,
    cwEulerChar_realization_univ G]

end ConnectivityAndEulerChar

/-! ### 6. Bouquet, Banana, and Segment Separation Witnesses -/

section Witnesses

/-- Every `Graph.banana u w F` has at most two actual vertices, hence a finite vertex set. -/
theorem finite_vertexSet_banana {V : Type u} {E : Type v} (u w : V) (F : Set E) :
    _root_.Finite ↥V(_root_.Graph.banana u w F) :=
  _root_.Graph.vertexSet_banana u w F ▸ ((Set.finite_singleton w).insert u).to_subtype

/-- When `F` is finite, `Graph.banana u w F` has a finite edge set. -/
theorem finite_edgeSet_banana {V : Type u} {E : Type v} (u w : V) (F : Set E)
    [_root_.Finite ↥F] : _root_.Finite ↥E(_root_.Graph.banana u w F) := by
  rwa [_root_.Graph.edgeSet_banana]

attribute [local instance] finite_vertexSet_banana finite_edgeSet_banana

/-- Euler characteristic of the realization of a bouquet `Graph.bouquet v F` with `1` vertex and a
finite loop set `F`: `χ(|bouquet v F|) = 1 - |F|`. -/
theorem eulerChar_realization_bouquet {V : Type u} {E : Type v} (v : V) (F : Set E)
    [_root_.Finite ↥F] :
    TauCeti.eulerChar (Realization (_root_.Graph.bouquet v F)) = 1 - (Nat.card ↥F : ℤ) := by
  rw [eulerChar_realization, show Nat.card ↥V(_root_.Graph.bouquet v F) = 1 from
    _root_.Graph.vertexSet_bouquet v F ▸ Nat.card_unique,
    show Nat.card ↥E(_root_.Graph.bouquet v F) = Nat.card ↥F by
      rw [_root_.Graph.bouquet, _root_.Graph.edgeSet_banana],
    Nat.cast_one]

/-- Euler characteristic of the realization of `Graph.banana u w F` on two distinct vertices `u ≠ w`
with a finite parallel-edge set `F`: `χ(|banana u w F|) = 2 - |F|`. -/
theorem eulerChar_realization_banana_of_ne {V : Type u} {E : Type v} {u w : V} (huw : u ≠ w)
    (F : Set E) [_root_.Finite ↥F] :
    TauCeti.eulerChar (Realization (_root_.Graph.banana u w F)) = 2 - (Nat.card ↥F : ℤ) := by
  classical
  rw [eulerChar_realization, show Nat.card ↥V(_root_.Graph.banana u w F) = 2 by
    rw [_root_.Graph.vertexSet_banana, Nat.card_coe_set_eq, Set.ncard_pair huw],
    show Nat.card ↥E(_root_.Graph.banana u w F) = Nat.card ↥F by rw [_root_.Graph.edgeSet_banana]]
  norm_num

/-- Domain-authentic separating witness comparing the `1`-vertex `1`-loop bouquet
`bouquet () ({()} : Set Unit)` and the `2`-vertex `1`-edge segment
`banana false true ({()} : Set Unit)`: both realizations are compact, connected, Hausdorff
`1`-dimensional CW complexes, whereas their Euler characteristics are `0` and `1`, so they are not
homotopy equivalent. -/
theorem bouquet_unit_vs_banana_bool :
    let B₁ := _root_.Graph.bouquet () ({()} : Set Unit)
    let I₁ := _root_.Graph.banana false true ({()} : Set Unit)
    CompactSpace (Realization B₁) ∧ ConnectedSpace (Realization B₁) ∧
      CompactSpace (Realization I₁) ∧ ConnectedSpace (Realization I₁) ∧
      TauCeti.eulerChar (Realization B₁) = 0 ∧
      TauCeti.eulerChar (Realization I₁) = 1 ∧
      IsEmpty (Realization B₁ ≃ₕ Realization I₁) := by
  dsimp only
  set B₁ := _root_.Graph.bouquet () ({()} : Set Unit)
  set I₁ := _root_.Graph.banana false true ({()} : Set Unit)
  have hBconn : ConnectedSpace (Realization B₁) := (connectedSpace_realization_iff B₁).mpr
    (_root_.Graph.connected_of_vertexSet_eq_singleton (_root_.Graph.vertexSet_bouquet () _))
  have hIconn : ConnectedSpace (Realization I₁) := (connectedSpace_realization_iff I₁).mpr
    (_root_.Graph.componentCount_eq_one_iff.mp
      (_root_.Graph.componentCount_banana (singleton_nonempty ())))
  have hBchi : TauCeti.eulerChar (Realization B₁) = 0 := by
    rw [eulerChar_realization_bouquet, Nat.card_unique]; norm_num
  have hIchi : TauCeti.eulerChar (Realization I₁) = 1 := by
    rw [eulerChar_realization_banana_of_ne Bool.false_ne_true, Nat.card_unique]; norm_num
  refine ⟨inferInstance, hBconn, inferInstance, hIconn, hBchi, hIchi, ⟨fun e ↦ ?_⟩⟩
  have heq := e.eulerChar_eq
  rw [hBchi, hIchi] at heq
  exact zero_ne_one heq

end Witnesses

end PaperLib.Graph
