module

public import PaperLib.Topology.SurfaceMappingClass.PantsGeodesic
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistCollar

import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.SurfaceMappingClass.PantsHyperbolic
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.CurveChain
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceHomology
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceProjections
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceSeams
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.MultigraphSpanningTree
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.MultiCurveStraightening
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Topology.JordanCurve.Separation

/-!
# Connectivity of the Cut-System Graph on Closed Hyperbolic Surfaces

Pure-proof under standard Lean axioms that the cut-system graph on
`TopologicalSpace.HyperbolicSurface g hg` (`2 ≤ g`) is
connected: any two cut systems `C₁, C₂` (sets of `g` pairwise-disjoint essential curve classes with
connected complement) are connected by a finite sequence of single-curve swaps preserving the
cut-system property.

The proof combines Hatcher–Thurston connectivity of the pants graph
(`connected_pantsGraph_hyperbolicSurface`) with the dual multigraph of a disjoint curve system:

1. **Finite multigraph spanning-tree basis exchange** (`MultigraphSpanningTree`): for any connected
   finite multigraph `(V, S)`, minimal connected edge sets (spanning trees) all have cardinality
   `|V| - 1` and are mutually reachable by single-edge swaps; taking complements in `S` gives
   single-curve swap connectivity among maximal connected-complement subsets of any pants
   decomposition.
2. **Dual multigraph of a disjoint curve system**: for any disjoint curve system `S` on
   `HyperbolicSurface g hg`, embedded geodesic collars assign two component endpoints to each
   `E ∈ S`, and a subset `A ⊆ S` has connected complement `U(A)` if and only if the dual multigraph
   with edge set `S \ A` is connected.
3. **Invariance and transfer along pants-graph edges**: along an elementary $S$-move, the swapped
   curves are self-loops in their dual multigraphs (by transverse hyperbolic geodesic crossing), so
   `cutRank` is preserved and maximal cut systems transfer across the move by a single-curve swap;
   along an elementary $A$-move, the swapped curves are non-loop edges (otherwise an open collar
   crossing loop would yield a dual curve of intersection number `1`), so `cutRank` is preserved
   and a shared maximal cut system lies inside both decompositions.
4. **Evaluation of `cutRank = g` via `HandleSurface g`**: straightening the `g` seam curves of
   `HandleSurface g` onto canonical geodesics yields a connected-complement system `A` of size `g`
   which is maximal in any extending pants decomposition `P₀` (by inversion via `OnePoint.invChart`
   and the planar Jordan Curve Theorem), forcing `cutRank P = g` for every pants decomposition `P`.

## Main declarations

- `TopologicalSpace.IsCutSystem`, `TopologicalSpace.isCutSystem_def`,
  `TopologicalSpace.isCutSystem_iff`
- `TopologicalSpace.CutSystemAdj`, `TopologicalSpace.cutSystemAdj_def`,
  `TopologicalSpace.cutSystemAdj_iff`
- `TopologicalSpace.cutSystem_reachable`
- `TopologicalSpace.exists_cutSystem_mem_of_isNonSeparatingCurve`
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

open MultiGraph

/-! ### Section 1: Cut Systems and Single-Curve Swap Adjacency -/

section PublicDefs

/-- A *cut system* on the closed hyperbolic surface `HyperbolicSurface g hg` (`2 ≤ g`) is a finite
set `C` of `g` essential curve classes whose canonical geodesic representatives are pairwise
disjoint and whose union has connected complement. -/
def IsCutSystem {g : ℕ} (hg : 2 ≤ g)
    (C : Finset (EssentialCurveClass (HyperbolicSurface g hg))) : Prop :=
  C.card = g ∧
    (∀ α ∈ C, ∀ β ∈ C, α ≠ β → Disjoint (geodesicSet hg α) (geodesicSet hg β)) ∧
    IsConnected ((⋃ E ∈ C, geodesicSet hg E)ᶜ)

/-- Definitional unfolding of `IsCutSystem`. -/
theorem isCutSystem_def {g : ℕ} (hg : 2 ≤ g)
    (C : Finset (EssentialCurveClass (HyperbolicSurface g hg))) :
    IsCutSystem hg C =
      (C.card = g ∧
        (∀ α ∈ C, ∀ β ∈ C, α ≠ β → Disjoint (geodesicSet hg α) (geodesicSet hg β)) ∧
        IsConnected ((⋃ E ∈ C, geodesicSet hg E)ᶜ)) := rfl

/-- Characterization of `IsCutSystem`. -/
@[grind =] theorem isCutSystem_iff {g : ℕ} (hg : 2 ≤ g)
    {C : Finset (EssentialCurveClass (HyperbolicSurface g hg))} :
    IsCutSystem hg C ↔
      C.card = g ∧
        (∀ α ∈ C, ∀ β ∈ C, α ≠ β → Disjoint (geodesicSet hg α) (geodesicSet hg β)) ∧
        IsConnected ((⋃ E ∈ C, geodesicSet hg E)ᶜ) := Iff.rfl

/-- Two cut systems `C₁` and `C₂` on `HyperbolicSurface g hg` are *adjacent* if they differ by
replacing a single curve `α ∈ C₁` with a single curve `β ∈ C₂` (`C₁.erase α = C₂.erase β`). -/
def CutSystemAdj {g : ℕ} (hg : 2 ≤ g)
    (C₁ C₂ : Finset (EssentialCurveClass (HyperbolicSurface g hg))) : Prop :=
  let _ := Classical.decEq (EssentialCurveClass (HyperbolicSurface g hg))
  IsCutSystem hg C₁ ∧ IsCutSystem hg C₂ ∧ ∃ α ∈ C₁, ∃ β ∈ C₂, C₁.erase α = C₂.erase β

/-- Definitional unfolding of `CutSystemAdj`. -/
theorem cutSystemAdj_def {g : ℕ} (hg : 2 ≤ g)
    (C₁ C₂ : Finset (EssentialCurveClass (HyperbolicSurface g hg))) :
    CutSystemAdj hg C₁ C₂ =
      (let _ := Classical.decEq (EssentialCurveClass (HyperbolicSurface g hg));
        IsCutSystem hg C₁ ∧ IsCutSystem hg C₂ ∧ ∃ α ∈ C₁, ∃ β ∈ C₂, C₁.erase α = C₂.erase β) :=
  rfl

/-- Characterization of `CutSystemAdj`. -/
@[grind =] theorem cutSystemAdj_iff {g : ℕ} (hg : 2 ≤ g)
    {C₁ C₂ : Finset (EssentialCurveClass (HyperbolicSurface g hg))} :
    CutSystemAdj hg C₁ C₂ ↔
      let _ := Classical.decEq (EssentialCurveClass (HyperbolicSurface g hg))
      IsCutSystem hg C₁ ∧ IsCutSystem hg C₂ ∧ ∃ α ∈ C₁, ∃ β ∈ C₂, C₁.erase α = C₂.erase β :=
  Iff.rfl

end PublicDefs

/-! ### Section 2: Dual Multigraph of a Disjoint Curve System on a Hyperbolic Surface -/

section DualMultigraph

private def complUnion {g : ℕ} (hg : 2 ≤ g)
    (S : Finset (EssentialCurveClass (HyperbolicSurface g hg))) :
    Set (HyperbolicSurface g hg) :=
  (⋃ E ∈ S, geodesicSet hg E)ᶜ

private lemma complUnion_def {g : ℕ} (hg : 2 ≤ g)
    (S : Finset (EssentialCurveClass (HyperbolicSurface g hg))) :
    complUnion hg S = (⋃ E ∈ S, geodesicSet hg E)ᶜ := rfl

private lemma isOpen_complUnion {g : ℕ} (hg : 2 ≤ g)
    (S : Finset (EssentialCurveClass (HyperbolicSurface g hg))) :
    IsOpen (complUnion hg S) :=
  (S.finite_toSet.isClosed_biUnion fun E _ ↦ isClosed_geodesicSet hg E).isOpen_compl

private lemma nonempty_complUnion {g : ℕ} (hg : 2 ≤ g)
    (S : Finset (EssentialCurveClass (HyperbolicSurface g hg))) :
    (complUnion hg S).Nonempty := by
  obtain ⟨x, hx⟩ := (dense_compl_biUnion_geodesicSet hg S).inter_open_nonempty Set.univ
    isOpen_univ ⟨hyperbolicSurfaceProj g hg ⟨Complex.I, by simp⟩, trivial⟩
  exact ⟨x, hx.2⟩

private abbrev CompType {g : ℕ} (hg : 2 ≤ g)
    (S : Finset (EssentialCurveClass (HyperbolicSurface g hg))) : Type :=
  ConnectedComponents ↥(complUnion hg S)

private lemma nonempty_compType {g : ℕ} (hg : 2 ≤ g)
    (S : Finset (EssentialCurveClass (HyperbolicSurface g hg))) :
    Nonempty (CompType hg S) :=
  let ⟨x, hx⟩ := nonempty_complUnion hg S
  ⟨ConnectedComponents.mk ⟨x, hx⟩⟩

private def compUnion {g : ℕ} (hg : 2 ≤ g)
    (S : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    (B : Set (CompType hg S)) : Set (HyperbolicSurface g hg) :=
  {x | ∃ hx : x ∈ complUnion hg S, ConnectedComponents.mk ⟨x, hx⟩ ∈ B}

private lemma isOpen_compUnion {g : ℕ} (hg : 2 ≤ g)
    (S : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    (B : Set (CompType hg S)) :
    IsOpen (compUnion hg S B) := by
  have : LocallyPathConnectedSpace (HyperbolicSurface g hg) :=
    locallyPathConnectedSpace_hyperbolicSurface hg
  have : LocallyConnectedSpace ↥(complUnion hg S) :=
    (isOpen_complUnion hg S).locallyConnectedSpace
  have hpre : IsOpen ((ConnectedComponents.mk : ↥(complUnion hg S) → CompType hg S) ⁻¹' B) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    refine Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) ?_
    intro z hz
    change ConnectedComponents.mk z ∈ B
    rwa [ConnectedComponents.coe_eq_coe'.mpr hz]
  have himg : Subtype.val '' ((ConnectedComponents.mk : ↥(complUnion hg S) → CompType hg S) ⁻¹' B) =
      compUnion hg S B := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, compUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, hy⟩, hB, h⟩ ↦ h ▸ ⟨hy, hB⟩, fun ⟨hx, hB⟩ ↦ ⟨⟨x, hx⟩, hB, rfl⟩⟩
  rw [← himg]
  exact (isOpen_complUnion hg S).isOpenMap_subtype_val _ hpre

private lemma isConnected_compFiber {g : ℕ} (hg : 2 ≤ g)
    (S : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    (c : CompType hg S) :
    IsConnected (compUnion hg S {c}) := by
  obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe c
  have himg : Subtype.val '' connectedComponent x₀ =
      compUnion hg S {ConnectedComponents.mk x₀} := by
    ext y
    simp only [Set.mem_image, compUnion, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, hz⟩, hzc, h⟩ ↦ h ▸ ⟨hz, ConnectedComponents.coe_eq_coe'.mpr hzc⟩,
      fun ⟨hy, hmk⟩ ↦ ⟨⟨y, hy⟩, ConnectedComponents.coe_eq_coe'.mp hmk, rfl⟩⟩
  rw [← himg]
  exact isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn

private def canonCollar {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) (d : ℝ) :
    Circle × Set.Ioo (-d) d → HyperbolicSurface g hg :=
  let r := geodesicRep hg α
  fun q ↦ annularCoverProj hg r.γ r.mem r.ne_one
    ((annularCoverHomeo hg r.γ r.mem r.ne_one).symm (q.1, q.2.1))

private lemma isConnected_collarSide {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) {d : ℝ} (hd : 0 < d) (pos : Bool)
    (hoe : Topology.IsOpenEmbedding (canonCollar hg α d)) :
    IsConnected (canonCollar hg α d ''
      (Set.univ ×ˢ {r : Set.Ioo (-d) d | if pos then 0 < r.1 else r.1 < 0})) := by
  cases pos
  · have h1 : IsConnected ({r : Set.Ioo (-d) d | r.1 < 0}) := by
      refine ⟨⟨⟨-(d / 2), by linarith, by linarith⟩, neg_lt_zero.mpr (half_pos hd)⟩, ?_⟩
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have heq : Subtype.val '' {r : Set.Ioo (-d) d | r.1 < 0} = Set.Ioo (-d) (0 : ℝ) := by
        ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ioo]
        exact ⟨fun ⟨⟨_, hx⟩, hneg, h⟩ ↦ h ▸ ⟨hx.1, hneg⟩,
          fun ⟨hgt, hneg⟩ ↦ ⟨⟨r, hgt, by linarith⟩, hneg, rfl⟩⟩
      rw [heq]; exact (isConnected_Ioo (neg_lt_zero.mpr hd)).isPreconnected
    simpa using (isConnected_univ.prod h1).image _ hoe.continuous.continuousOn
  · have h1 : IsConnected ({r : Set.Ioo (-d) d | 0 < r.1}) := by
      refine ⟨⟨⟨d / 2, by linarith, by linarith⟩, half_pos hd⟩, ?_⟩
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have heq : Subtype.val '' {r : Set.Ioo (-d) d | 0 < r.1} = Set.Ioo (0 : ℝ) d := by
        ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ioo]
        exact ⟨fun ⟨⟨_, hx⟩, hpos, h⟩ ↦ h ▸ ⟨hpos, hx.2⟩,
          fun ⟨hpos, hlt⟩ ↦ ⟨⟨r, by linarith, hlt⟩, hpos, rfl⟩⟩
      rw [heq]; exact (isConnected_Ioo hd).isPreconnected
    simpa using (isConnected_univ.prod h1).image _ hoe.continuous.continuousOn

private lemma isConnected_range_canonCollar {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) {d : ℝ} (hd : 0 < d)
    (hoe : Topology.IsOpenEmbedding (canonCollar hg α d)) :
    IsConnected (Set.range (canonCollar hg α d)) := by
  have hIoo : IsConnected (Set.univ : Set (Set.Ioo (-d) d)) := by
    refine ⟨⟨⟨0, neg_lt_zero.mpr hd, hd⟩, trivial⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Set.image_univ, Subtype.range_coe]
    exact (isConnected_Ioo (by linarith)).isPreconnected
  rw [← Set.image_univ, ← Set.univ_prod_univ]
  exact (isConnected_univ.prod hIoo).image _ hoe.continuous.continuousOn

private lemma exists_collar_for_mem {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    (hS : IsDisjointCurveSystem S) {E : EssentialCurveClass (HyperbolicSurface g hg)}
    (hES : E ∈ S) :
    ∃ (d : ℝ) (_ : 0 < d),
      Topology.IsOpenEmbedding (canonCollar hg E d) ∧
      Disjoint (Set.range (canonCollar hg E d)) (⋃ E' ∈ S.erase E, geodesicSet hg E') ∧
      canonCollar hg E d '' (Set.univ ×ˢ {⟨(0 : ℝ), by linarith, by linarith⟩}) =
        geodesicSet hg E := by
  have hpair := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg S).mp hS
  have hK_closed : IsClosed (⋃ E' ∈ S.erase E, geodesicSet hg E') :=
    (S.erase E).finite_toSet.isClosed_biUnion fun E' _ ↦ isClosed_geodesicSet hg E'
  have hdisj : Disjoint (geodesicSet hg E) (⋃ E' ∈ S.erase E, geodesicSet hg E') := by
    rw [Set.disjoint_iUnion₂_right]
    intro E' hE'
    obtain ⟨hne, hE'S⟩ := Finset.mem_erase.mp hE'
    exact hpair E hES E' hE'S hne.symm
  exact exists_geodesicCollar_disjoint_openEmbedding hg E hK_closed hdisj

private lemma canonCollar_mem_complUnion_of_ne_zero {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    {E : EssentialCurveClass (HyperbolicSurface g hg)} {d : ℝ} (hd : 0 < d)
    (hoe : Topology.IsOpenEmbedding (canonCollar hg E d))
    (hdisj : Disjoint (Set.range (canonCollar hg E d)) (⋃ E' ∈ S.erase E, geodesicSet hg E'))
    (hcore : canonCollar hg E d '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hd, hd⟩}) =
      geodesicSet hg E)
    (w : Circle) (r : Set.Ioo (-d) d) (hr : r.1 ≠ 0) :
    canonCollar hg E d (w, r) ∈ complUnion hg S := by
  intro hmem
  obtain ⟨E', hE'S, hxE'⟩ := Set.mem_iUnion₂.mp hmem
  by_cases hEq : E' = E
  · subst hEq; rw [← hcore] at hxE'
    obtain ⟨⟨_, r'⟩, ⟨-, hr'⟩, heq⟩ := hxE'
    have hrr := congrArg (fun p : Circle × Set.Ioo (-d) d ↦ p.2.1) (hoe.injective heq)
    exact hr (hrr.symm.trans (congrArg Subtype.val hr'))
  · exact Set.disjoint_left.mp hdisj ⟨(w, r), rfl⟩
      (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hEq, hE'S⟩) hxE')

private def collarEnd {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S)
    (pos : Bool) (E : EssentialCurveClass (HyperbolicSurface g hg)) : CompType hg S :=
  if hES : E ∈ S then
    let spec := exists_collar_for_mem hg hS hES
    let d := spec.choose
    let hd := spec.choose_spec.choose
    let hspec := spec.choose_spec.choose_spec
    let r : Set.Ioo (-d) d :=
      if pos then ⟨d / 2, by linarith, by linarith⟩ else ⟨-(d / 2), by linarith, by linarith⟩
    have hr : r.1 ≠ 0 := by
      cases pos
      · exact (neg_lt_zero.mpr (half_pos hd)).ne
      · exact (half_pos hd).ne'
    ConnectedComponents.mk ⟨canonCollar hg E d (1, r),
      canonCollar_mem_complUnion_of_ne_zero hg hd hspec.1 hspec.2.1 hspec.2.2 1 r hr⟩
  else (nonempty_compType hg S).some

private lemma mk_eq_collarSide_same {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    {E : EssentialCurveClass (HyperbolicSurface g hg)} {d : ℝ} (hd : 0 < d)
    (hoe : Topology.IsOpenEmbedding (canonCollar hg E d))
    (hdisj : Disjoint (Set.range (canonCollar hg E d)) (⋃ E' ∈ S.erase E, geodesicSet hg E'))
    (hcore : canonCollar hg E d '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hd, hd⟩}) =
      geodesicSet hg E)
    (pos : Bool) (w₁ w₂ : Circle) (r₁ r₂ : Set.Ioo (-d) d)
    (hr₁ : if pos then 0 < r₁.1 else r₁.1 < 0) (hr₂ : if pos then 0 < r₂.1 else r₂.1 < 0)
    (h₁ : canonCollar hg E d (w₁, r₁) ∈ complUnion hg S)
    (h₂ : canonCollar hg E d (w₂, r₂) ∈ complUnion hg S) :
    ConnectedComponents.mk (⟨canonCollar hg E d (w₁, r₁), h₁⟩ : ↥(complUnion hg S)) =
      ConnectedComponents.mk (⟨canonCollar hg E d (w₂, r₂), h₂⟩ : ↥(complUnion hg S)) := by
  set P := canonCollar hg E d ''
    (Set.univ ×ˢ {s : Set.Ioo (-d) d | if pos then 0 < s.1 else s.1 < 0})
  have hP_sub : P ⊆ complUnion hg S := by
    rintro _ ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
    have hs0 : s.1 ≠ 0 := by cases pos <;> simp at hs <;> linarith
    exact canonCollar_mem_complUnion_of_ne_zero hg hd hoe hdisj hcore u s hs0
  have hpre_conn : IsPreconnected ((Subtype.val : ↥(complUnion hg S) → _) ⁻¹' P) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      Subtype.image_preimage_coe, Set.inter_eq_right.mpr hP_sub]
    exact (isConnected_collarSide hg E hd pos hoe).isPreconnected
  have h1_mem : (⟨canonCollar hg E d (w₁, r₁), h₁⟩ : ↥(complUnion hg S)) ∈ Subtype.val ⁻¹' P :=
    ⟨(w₁, r₁), ⟨trivial, hr₁⟩, rfl⟩
  have h2_mem : (⟨canonCollar hg E d (w₂, r₂), h₂⟩ : ↥(complUnion hg S)) ∈ Subtype.val ⁻¹' P :=
    ⟨(w₂, r₂), ⟨trivial, hr₂⟩, rfl⟩
  exact (ConnectedComponents.coe_eq_coe'.mpr
    (hpre_conn.subset_connectedComponent h1_mem h2_mem)).symm

private lemma mk_eq_collarEnd {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S)
    {E : EssentialCurveClass (HyperbolicSurface g hg)} (hES : E ∈ S)
    {d : ℝ} (hd : 0 < d) (hoe : Topology.IsOpenEmbedding (canonCollar hg E d))
    (hdisj : Disjoint (Set.range (canonCollar hg E d)) (⋃ E' ∈ S.erase E, geodesicSet hg E'))
    (hcore : canonCollar hg E d '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hd, hd⟩}) =
      geodesicSet hg E)
    (pos : Bool) (w : Circle) (r : Set.Ioo (-d) d)
    (hr : if pos then 0 < r.1 else r.1 < 0)
    (hx : canonCollar hg E d (w, r) ∈ complUnion hg S) :
    ConnectedComponents.mk (⟨canonCollar hg E d (w, r), hx⟩ : ↥(complUnion hg S)) =
      collarEnd hg hS pos E := by
  simp only [collarEnd, hES, ↓reduceDIte]
  set d₀ := (exists_collar_for_mem hg hS hES).choose
  have hd₀ : 0 < d₀ := (exists_collar_for_mem hg hS hES).choose_spec.choose
  have hspec₀ := (exists_collar_for_mem hg hS hES).choose_spec.choose_spec
  set h := min d d₀ / 2
  have hh_pos : 0 < h := half_pos (lt_min hd hd₀)
  have hh_lt_d : h < d := (half_lt_self (lt_min hd hd₀)).trans_le (min_le_left d d₀)
  have hh_lt_d₀ : h < d₀ := (half_lt_self (lt_min hd hd₀)).trans_le (min_le_right d d₀)
  let m : ℝ := if pos then h else -h
  have hm_sign : if pos then 0 < m else m < 0 := by cases pos <;> simp [m, hh_pos]
  have hm_ne : m ≠ 0 := by cases pos <;> simp [m, hh_pos.ne']
  have hm_d : m ∈ Set.Ioo (-d) d := by
    cases pos <;> simp only [m, ↓reduceIte, Bool.false_eq_true, Set.mem_Ioo] <;> constructor <;>
      linarith
  have hm_d₀ : m ∈ Set.Ioo (-d₀) d₀ := by
    cases pos <;> simp only [m, ↓reduceIte, Bool.false_eq_true, Set.mem_Ioo] <;> constructor <;>
      linarith
  have hm_mem : canonCollar hg E d (1, ⟨m, hm_d⟩) ∈ complUnion hg S :=
    canonCollar_mem_complUnion_of_ne_zero hg hd hoe hdisj hcore 1 ⟨m, hm_d⟩ hm_ne
  have hm_eq : canonCollar hg E d (1, ⟨m, hm_d⟩) = canonCollar hg E d₀ (1, ⟨m, hm_d₀⟩) := rfl
  have hm_mem₀ : canonCollar hg E d₀ (1, ⟨m, hm_d₀⟩) ∈ complUnion hg S :=
    hm_eq ▸ hm_mem
  let r₀ : Set.Ioo (-d₀) d₀ :=
    if pos then ⟨d₀ / 2, by linarith, by linarith⟩ else ⟨-(d₀ / 2), by linarith, by linarith⟩
  have hr₀ : if pos then 0 < r₀.1 else r₀.1 < 0 := by cases pos <;> simp [r₀, half_pos hd₀]
  have hr₀_ne : r₀.1 ≠ 0 := by
    cases pos
    · simp [r₀, (neg_lt_zero.mpr (half_pos hd₀)).ne]
    · simp [r₀, (half_pos hd₀).ne']
  have hr₀_mem : canonCollar hg E d₀ (1, r₀) ∈ complUnion hg S :=
    canonCollar_mem_complUnion_of_ne_zero hg hd₀ hspec₀.1 hspec₀.2.1 hspec₀.2.2 1 r₀ hr₀_ne
  have h1 := mk_eq_collarSide_same hg hd hoe hdisj hcore pos w 1 r ⟨m, hm_d⟩ hr hm_sign hx hm_mem
  have h2 := mk_eq_collarSide_same hg hd₀ hspec₀.1 hspec₀.2.1 hspec₀.2.2 pos 1 1
    ⟨m, hm_d₀⟩ r₀ hm_sign hr₀ hm_mem₀ hr₀_mem
  have h_eq : (⟨canonCollar hg E d (1, ⟨m, hm_d⟩), hm_mem⟩ : ↥(complUnion hg S)) =
      ⟨canonCollar hg E d₀ (1, ⟨m, hm_d₀⟩), hm_mem₀⟩ := Subtype.ext hm_eq
  exact h1.trans ((congrArg ConnectedComponents.mk h_eq).trans h2)

private lemma exists_open_sep_of_graph_closed {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S T : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    (hS : IsDisjointCurveSystem S) (hTS : T ⊆ S) (B : Set (CompType hg S))
    (hclosed : ∀ E ∈ T, collarEnd hg hS true E ∈ B ↔ collarEnd hg hS false E ∈ B) :
    let O₁ := compUnion hg S B ∪ ⋃ (E ∈ T) (_ : collarEnd hg hS true E ∈ B), geodesicSet hg E
    let O₂ := compUnion hg S Bᶜ ∪ ⋃ (E ∈ T) (_ : collarEnd hg hS true E ∈ Bᶜ), geodesicSet hg E
    IsOpen O₁ ∧ IsOpen O₂ ∧ Disjoint O₁ O₂ ∧ complUnion hg (S \ T) ⊆ O₁ ∪ O₂ := by
  set u := collarEnd hg hS true
  set v := collarEnd hg hS false
  have hpair := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg S).mp hS
  have hopen : ∀ (D : Set (CompType hg S)), (∀ E ∈ T, u E ∈ D ↔ v E ∈ D) →
      IsOpen (compUnion hg S D ∪ ⋃ (E ∈ T) (_ : u E ∈ D), geodesicSet hg E) := by
    intro D hD
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hx with hxD | hxG
    · exact Filter.mem_of_superset ((isOpen_compUnion hg S D).mem_nhds hxD) Set.subset_union_left
    · obtain ⟨E, huD, hET, hxE⟩ := by simpa [Set.mem_iUnion] using hxG
      have hES : E ∈ S := hTS hET
      obtain ⟨d, hd, hoe, hdisj, hcore⟩ := exists_collar_for_mem hg hS hES
      have hvD : v E ∈ D := (hD E hET).mp huD
      have hx_rg : x ∈ Set.range (canonCollar hg E d) := by
        rw [← hcore] at hxE; obtain ⟨q, _, rfl⟩ := hxE; exact ⟨q, rfl⟩
      refine Filter.mem_of_superset (hoe.isOpen_range.mem_nhds hx_rg) ?_
      rintro _ ⟨⟨w, r⟩, rfl⟩
      rcases lt_trichotomy r.1 0 with hneg | hzero | hpos
      · have hmem := canonCollar_mem_complUnion_of_ne_zero hg hd hoe hdisj hcore w r hneg.ne
        refine Or.inl ⟨hmem, ?_⟩
        rw [mk_eq_collarEnd hg hS hES hd hoe hdisj hcore false w r hneg hmem]; exact hvD
      · refine Or.inr (Set.mem_biUnion hET (Set.mem_iUnion.mpr ⟨huD, ?_⟩))
        rw [← hcore]; exact ⟨(w, r), ⟨trivial, Subtype.ext hzero⟩, rfl⟩
      · have hmem := canonCollar_mem_complUnion_of_ne_zero hg hd hoe hdisj hcore w r hpos.ne'
        refine Or.inl ⟨hmem, ?_⟩
        rw [mk_eq_collarEnd hg hS hES hd hoe hdisj hcore true w r hpos hmem]; exact huD
  refine ⟨hopen B hclosed, hopen Bᶜ (fun E hET ↦ not_congr (hclosed E hET)), ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hx₁ with ⟨hxS, hxB⟩ | hxG₁
    · rcases hx₂ with ⟨_, hxBc⟩ | hxG₂
      · exact hxBc hxB
      · obtain ⟨E, _, hET, hxE⟩ := by simpa [Set.mem_iUnion] using hxG₂
        exact hxS (Set.mem_biUnion (hTS hET) hxE)
    · obtain ⟨E₁, hu₁, hE₁T, hxE₁⟩ := by simpa [Set.mem_iUnion] using hxG₁
      rcases hx₂ with ⟨hxS, _⟩ | hxG₂
      · exact hxS (Set.mem_biUnion (hTS hE₁T) hxE₁)
      · obtain ⟨E₂, hu₂, hE₂T, hxE₂⟩ := by simpa [Set.mem_iUnion] using hxG₂
        exact Set.disjoint_left.mp
          (hpair E₁ (hTS hE₁T) E₂ (hTS hE₂T) (fun h ↦ hu₂ (h ▸ hu₁))) hxE₁ hxE₂
  · intro x hxA
    by_cases hxS : x ∈ complUnion hg S
    · by_cases hB : ConnectedComponents.mk ⟨x, hxS⟩ ∈ B
      · exact Or.inl (Or.inl ⟨hxS, hB⟩)
      · exact Or.inr (Or.inl ⟨hxS, hB⟩)
    · rw [complUnion, Set.mem_compl_iff, not_not] at hxS
      obtain ⟨E, hES, hxE⟩ := Set.mem_iUnion₂.mp hxS
      have hET : E ∈ T := by
        by_contra hnot
        exact hxA (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hES, hnot⟩) hxE)
      by_cases huB : u E ∈ B
      · exact Or.inl (Or.inr (Set.mem_biUnion hET (Set.mem_iUnion.mpr ⟨huB, hxE⟩)))
      · exact Or.inr (Or.inr (Set.mem_biUnion hET (Set.mem_iUnion.mpr ⟨huB, hxE⟩)))

private lemma preconnected_subset_left_or_right {X : Type*} [TopologicalSpace X]
    {A U O₁ O₂ : Set X} (hA : IsPreconnected A) (hAU : A ⊆ U)
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hcov : U ⊆ O₁ ∪ O₂)
    (hdisj : U ∩ (O₁ ∩ O₂) = ∅) :
    A ⊆ O₁ ∨ A ⊆ O₂ := by
  by_contra hneither
  rw [not_or, Set.not_subset, Set.not_subset] at hneither
  obtain ⟨⟨x₁, hx₁A, hx₁n1⟩, ⟨x₂, hx₂A, hx₂n2⟩⟩ := hneither
  have hx₁2 : x₁ ∈ O₂ := (hcov (hAU hx₁A)).resolve_left hx₁n1
  have hx₂1 : x₂ ∈ O₁ := (hcov (hAU hx₂A)).resolve_right hx₂n2
  obtain ⟨y, hyA, hy1, hy2⟩ := hA O₁ O₂ hO₁ hO₂ (hAU.trans hcov) ⟨x₂, hx₂A, hx₂1⟩ ⟨x₁, hx₁A, hx₁2⟩
  have : y ∈ U ∩ (O₁ ∩ O₂) := ⟨hAU hyA, hy1, hy2⟩
  rw [hdisj] at this; exact this

private lemma isConnected_complUnion_iff_graphConn {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S)
    {A : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hAS : A ⊆ S) :
    IsConnected (complUnion hg A) ↔
      GraphConn (collarEnd hg hS true) (collarEnd hg hS false) (S \ A) := by
  set u := collarEnd hg hS true
  set v := collarEnd hg hS false
  set T := S \ A
  have hTS : T ⊆ S := Finset.sdiff_subset
  have hsub_SA : complUnion hg S ⊆ complUnion hg A :=
    Set.compl_subset_compl.mpr (Set.biUnion_subset_biUnion_left hAS)
  constructor
  · intro hconn
    refine ⟨nonempty_compType hg S, fun c₀ c ↦ ?_⟩
    let B : Set (CompType hg S) := {x | Relation.ReflTransGen (edgeRel u v T) c₀ x}
    have hB_closed : ∀ E ∈ T, u E ∈ B ↔ v E ∈ B := fun E hET ↦
      ⟨fun h ↦ h.tail ⟨E, hET, Or.inl ⟨rfl, rfl⟩⟩, fun h ↦ h.tail ⟨E, hET, Or.inr ⟨rfl, rfl⟩⟩⟩
    obtain ⟨hO₁, hO₂, hdisj, hcov⟩ := exists_open_sep_of_graph_closed hg hS hTS B hB_closed
    rw [Finset.sdiff_sdiff_eq_self hAS] at hcov
    obtain ⟨x₀, hx₀S, hmk₀⟩ := (isConnected_compFiber hg S c₀).nonempty
    have hx₀_O₁ : x₀ ∈ compUnion hg S B ∪ ⋃ (E ∈ T) (_ : u E ∈ B), geodesicSet hg E :=
      Or.inl ⟨hx₀S, by rw [Set.mem_singleton_iff.mp hmk₀]; exact .refl⟩
    have hsub₁ : complUnion hg A ⊆ compUnion hg S B ∪ ⋃ (E ∈ T) (_ : u E ∈ B), geodesicSet hg E :=
      (hconn.isPreconnected.subset_or_subset hO₁ hO₂ hdisj hcov).resolve_right fun h2 ↦
        Set.disjoint_left.mp hdisj hx₀_O₁ (h2 (hsub_SA hx₀S))
    obtain ⟨x, hxS, hmk⟩ := (isConnected_compFiber hg S c).nonempty
    rcases hsub₁ (hsub_SA hxS) with ⟨_, hxB⟩ | hxG
    · rwa [Set.mem_singleton_iff.mp hmk] at hxB
    · obtain ⟨E, _, hET, hxE⟩ := by simpa [Set.mem_iUnion] using hxG
      exact absurd (Set.mem_biUnion (hTS hET) hxE) hxS
  · intro hgc
    refine ⟨nonempty_complUnion hg A, fun O₁ O₂ hO₁ hO₂ hcov hne₁ hne₂ ↦ ?_⟩
    by_contra hdisj_on
    rw [Set.not_nonempty_iff_eq_empty] at hdisj_on
    have hcomp_dich : ∀ c : CompType hg S,
        compUnion hg S {c} ⊆ O₁ ∨ compUnion hg S {c} ⊆ O₂ := fun c ↦
      preconnected_subset_left_or_right (isConnected_compFiber hg S c).isPreconnected
        (fun _ h ↦ hsub_SA h.1) hO₁ hO₂ hcov hdisj_on
    have hcollar_dich : ∀ E ∈ T, ∀ (d : ℝ) (hd : 0 < d)
        (hoe : Topology.IsOpenEmbedding (canonCollar hg E d)),
        Disjoint (Set.range (canonCollar hg E d)) (⋃ E' ∈ S.erase E, geodesicSet hg E') →
        Set.range (canonCollar hg E d) ⊆ O₁ ∨ Set.range (canonCollar hg E d) ⊆ O₂ := by
      intro E hET d hd hoe hdisj_c
      have hrc_sub : Set.range (canonCollar hg E d) ⊆ complUnion hg A := by
        intro x hx hmemA
        obtain ⟨E', hE'A, hxE'⟩ := Set.mem_iUnion₂.mp hmemA
        have hne : E' ≠ E := fun hEq ↦ (Finset.mem_sdiff.mp hET).2 (hEq ▸ hE'A)
        exact Set.disjoint_left.mp hdisj_c hx
          (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, hAS hE'A⟩) hxE')
      exact preconnected_subset_left_or_right
        (isConnected_range_canonCollar hg E hd hoe).isPreconnected hrc_sub hO₁ hO₂ hcov hdisj_on
    have hside_all : ∀ (W₁ W₂ : Set (HyperbolicSurface g hg)),
        (∀ c : CompType hg S, compUnion hg S {c} ⊆ W₁ ∨ compUnion hg S {c} ⊆ W₂) →
        (∀ E ∈ T, ∀ (d : ℝ) (hd : 0 < d) (hoe : Topology.IsOpenEmbedding (canonCollar hg E d)),
          Disjoint (Set.range (canonCollar hg E d)) (⋃ E' ∈ S.erase E, geodesicSet hg E') →
          Set.range (canonCollar hg E d) ⊆ W₁ ∨ Set.range (canonCollar hg E d) ⊆ W₂) →
        complUnion hg A ∩ (W₁ ∩ W₂) = ∅ →
        (∃ c₀ : CompType hg S, compUnion hg S {c₀} ⊆ W₁) → complUnion hg A ⊆ W₁ := by
      intro W₁ W₂ hcd hrd hdisjW ⟨c₀, hc₀W₁⟩
      have hedge : ∀ c₁ c₂ : CompType hg S, edgeRel u v T c₁ c₂ →
          (compUnion hg S {c₁} ⊆ W₁ ↔ compUnion hg S {c₂} ⊆ W₁) := by
        have hstep : ∀ E ∈ T, compUnion hg S {u E} ⊆ W₁ ↔ compUnion hg S {v E} ⊆ W₁ := by
          intro E hET
          obtain ⟨d, hd, hoe, hdisj_c, hcore⟩ := exists_collar_for_mem hg hS (hTS hET)
          let rp : Set.Ioo (-d) d := ⟨d / 2, by linarith, by linarith⟩
          let rn : Set.Ioo (-d) d := ⟨-(d / 2), by linarith, by linarith⟩
          set xp := canonCollar hg E d (1, rp)
          set xn := canonCollar hg E d (1, rn)
          have hxpS := canonCollar_mem_complUnion_of_ne_zero hg hd hoe hdisj_c hcore 1 rp
            (half_pos hd).ne'
          have hxnS := canonCollar_mem_complUnion_of_ne_zero hg hd hoe hdisj_c hcore 1 rn
            (neg_lt_zero.mpr (half_pos hd)).ne
          have hxp_u : xp ∈ compUnion hg S {u E} := ⟨hxpS, Set.mem_singleton_iff.mpr
            (mk_eq_collarEnd hg hS (hTS hET) hd hoe hdisj_c hcore true 1 rp (half_pos hd) hxpS)⟩
          have hxn_v : xn ∈ compUnion hg S {v E} := ⟨hxnS, Set.mem_singleton_iff.mpr
            (mk_eq_collarEnd hg hS (hTS hET) hd hoe hdisj_c hcore false 1 rn
              (neg_lt_zero.mpr (half_pos hd)) hxnS)⟩
          have hdisj_pt : ∀ x ∈ complUnion hg A, x ∈ W₁ → x ∈ W₂ → False := fun x hx h1 h2 ↦ by
            have : x ∈ complUnion hg A ∩ (W₁ ∩ W₂) := ⟨hx, h1, h2⟩
            rw [hdisjW] at this; exact this
          refine ⟨fun hu1 ↦ ?_, fun hv1 ↦ ?_⟩
          · have hrg1 : Set.range (canonCollar hg E d) ⊆ W₁ :=
              (hrd E hET d hd hoe hdisj_c).resolve_right fun h2 ↦
                hdisj_pt xp (hsub_SA hxpS) (hu1 hxp_u) (h2 ⟨_, rfl⟩)
            exact (hcd (v E)).resolve_right fun hv2 ↦
              hdisj_pt xn (hsub_SA hxnS) (hrg1 ⟨_, rfl⟩) (hv2 hxn_v)
          · have hrg1 : Set.range (canonCollar hg E d) ⊆ W₁ :=
              (hrd E hET d hd hoe hdisj_c).resolve_right fun h2 ↦
                hdisj_pt xn (hsub_SA hxnS) (hv1 hxn_v) (h2 ⟨_, rfl⟩)
            exact (hcd (u E)).resolve_right fun hu2 ↦
              hdisj_pt xp (hsub_SA hxpS) (hrg1 ⟨_, rfl⟩) (hu2 hxp_u)
        rintro c₁ c₂ ⟨E, hET, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hstep E hET
        · exact (hstep E hET).symm
      have hall : ∀ c : CompType hg S, compUnion hg S {c} ⊆ W₁ := by
        intro c
        have hr := hgc.2 c₀ c
        induction hr with
        | refl => exact hc₀W₁
        | tail _ hstep ih => exact (hedge _ _ hstep).mp ih
      intro x hxA
      by_cases hxS : x ∈ complUnion hg S
      · exact hall (ConnectedComponents.mk ⟨x, hxS⟩) ⟨hxS, rfl⟩
      · rw [complUnion, Set.mem_compl_iff, not_not] at hxS
        obtain ⟨E, hES, hxE⟩ := Set.mem_iUnion₂.mp hxS
        have hET : E ∈ T := Finset.mem_sdiff.mpr ⟨hES, fun hEA ↦ hxA (Set.mem_biUnion hEA hxE)⟩
        obtain ⟨d, hd, hoe, hdisj_c, hcore⟩ := exists_collar_for_mem hg hS hES
        set xp := canonCollar hg E d (1, ⟨d / 2, by linarith, by linarith⟩)
        have hxpS := canonCollar_mem_complUnion_of_ne_zero hg hd hoe hdisj_c hcore 1
          ⟨d / 2, by linarith, by linarith⟩ (half_pos hd).ne'
        have hrg1 : Set.range (canonCollar hg E d) ⊆ W₁ :=
          (hrd E hET d hd hoe hdisj_c).resolve_right fun h2 ↦ by
            have : xp ∈ complUnion hg A ∩ (W₁ ∩ W₂) :=
              ⟨hsub_SA hxpS, hall _ ⟨hxpS, rfl⟩, h2 ⟨_, rfl⟩⟩
            rw [hdisjW] at this; exact this
        rw [← hcore] at hxE; obtain ⟨q, _, rfl⟩ := hxE; exact hrg1 ⟨q, rfl⟩
    obtain ⟨c₀⟩ := hgc.1
    rcases hcomp_dich c₀ with hc₀1 | hc₀2
    · obtain ⟨y, hyA, hy2⟩ := hne₂
      have : y ∈ complUnion hg A ∩ (O₁ ∩ O₂) :=
        ⟨hyA, hside_all O₁ O₂ hcomp_dich hcollar_dich hdisj_on ⟨c₀, hc₀1⟩ hyA, hy2⟩
      rw [hdisj_on] at this; exact this
    · obtain ⟨y, hyA, hy1⟩ := hne₁
      have hdisj_sym : complUnion hg A ∩ (O₂ ∩ O₁) = ∅ := by
        rw [Set.inter_comm O₂ O₁]; exact hdisj_on
      have : y ∈ complUnion hg A ∩ (O₁ ∩ O₂) :=
        ⟨hyA, hy1, hside_all O₂ O₁ (fun c ↦ (hcomp_dich c).symm)
          (fun E hET d hd hoe hd' ↦ (hcollar_dich E hET d hd hoe hd').symm)
          hdisj_sym ⟨c₀, hc₀2⟩ hyA⟩
      rw [hdisj_on] at this; exact this

private lemma graphConn_self {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S) :
    GraphConn (collarEnd hg hS true) (collarEnd hg hS false) S := by
  have hiff := isConnected_complUnion_iff_graphConn hg hS (Finset.empty_subset S)
  rw [Finset.sdiff_empty] at hiff
  exact hiff.mp (by simpa [complUnion] using (isConnected_univ : IsConnected (Set.univ :
    Set (HyperbolicSurface g hg))))

private lemma finite_compType {g : ℕ} (hg : 2 ≤ g)
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S) :
    Finite (CompType hg S) := by
  classical
  exact finite_of_graphConn (graphConn_self hg hS)

private def cutRank {g : ℕ} (hg : 2 ≤ g)
    (S : Finset (EssentialCurveClass (HyperbolicSurface g hg))) : ℕ :=
  S.card - (Nat.card (CompType hg S) - 1)

private lemma cutRank_def {g : ℕ} (hg : 2 ≤ g)
    (S : Finset (EssentialCurveClass (HyperbolicSurface g hg))) :
    cutRank hg S = S.card - (Nat.card (CompType hg S) - 1) := rfl

private lemma natCard_compType_le_add_one {g : ℕ} (hg : 2 ≤ g)
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S) :
    Nat.card (CompType hg S) - 1 ≤ S.card := by
  classical
  have : Finite (CompType hg S) := finite_compType hg hS
  have h1 := (graphConn_iff_numComp_eq_one.mp (graphConn_self hg hS)).2
  have h2 := card_le_numComp_add_card (u := collarEnd hg hS true) (v := collarEnd hg hS false) S
  omega

private lemma natCard_compType_erase {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S)
    {α : EssentialCurveClass (HyperbolicSurface g hg)} (hαS : α ∈ S) :
    Nat.card (CompType hg (S.erase α)) =
      numComp (collarEnd hg hS true) (collarEnd hg hS false) {α} := by
  set R := S.erase α
  set u := collarEnd hg hS true
  set v := collarEnd hg hS false
  have hsub_SR : complUnion hg S ⊆ complUnion hg R :=
    Set.compl_subset_compl.mpr (Set.biUnion_subset_biUnion_left (Finset.erase_subset α S))
  let incl : ↥(complUnion hg S) → ↥(complUnion hg R) := fun x ↦ ⟨x.1, hsub_SR x.2⟩
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  let f : CompType hg S → CompType hg R :=
    Quotient.lift (fun x ↦ ConnectedComponents.mk (incl x)) fun x y hxy ↦
      ConnectedComponents.coe_eq_coe'.mpr
        (hincl_cont.mapsTo_connectedComponent y
          (ConnectedComponents.coe_eq_coe'.mp (Quotient.sound hxy)))
  have hf_mk : ∀ x : ↥(complUnion hg S), f (ConnectedComponents.mk x) =
      ConnectedComponents.mk (incl x) := fun _ ↦ rfl
  obtain ⟨d, hd, hoe, hdisj_c, hcore⟩ := exists_collar_for_mem hg hS hαS
  have hrg_sub : Set.range (canonCollar hg α d) ⊆ complUnion hg R := fun x hx hmem ↦
    Set.disjoint_left.mp hdisj_c hx hmem
  have hpre_collar : IsPreconnected
      ((Subtype.val : ↥(complUnion hg R) → _) ⁻¹' Set.range (canonCollar hg α d)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      Subtype.image_preimage_coe, Set.inter_eq_right.mpr hrg_sub]
    exact (isConnected_range_canonCollar hg α hd hoe).isPreconnected
  let rp : Set.Ioo (-d) d := ⟨d / 2, by linarith, by linarith⟩
  let rn : Set.Ioo (-d) d := ⟨-(d / 2), by linarith, by linarith⟩
  have hxpS := canonCollar_mem_complUnion_of_ne_zero hg hd hoe hdisj_c hcore 1 rp (half_pos hd).ne'
  have hxnS := canonCollar_mem_complUnion_of_ne_zero hg hd hoe hdisj_c hcore 1 rn
    (neg_lt_zero.mpr (half_pos hd)).ne
  have hcc_collar : ∀ y : ↥(complUnion hg R), y.1 ∈ Set.range (canonCollar hg α d) →
      f (ConnectedComponents.mk ⟨canonCollar hg α d (1, rp), hxpS⟩) =
        ConnectedComponents.mk y := fun y hy ↦
    (ConnectedComponents.coe_eq_coe'.mpr
      (hpre_collar.subset_connectedComponent
        (show (⟨canonCollar hg α d (1, rp), hsub_SR hxpS⟩ : ↥(complUnion hg R)) ∈ _ from ⟨_, rfl⟩)
        hy)).symm
  have hf_eq : ∀ c₁ c₂ : CompType hg S,
      f c₁ = f c₂ ↔ Relation.ReflTransGen (edgeRel u v {α}) c₁ c₂ := by
    intro c₁ c₂
    constructor
    · intro hfeq
      let B : Set (CompType hg S) := {c | Relation.ReflTransGen (edgeRel u v {α}) c₁ c}
      have hB_closed : ∀ E ∈ ({α} : Finset _), u E ∈ B ↔ v E ∈ B := by
        intro E hE; rw [Finset.mem_singleton.mp hE]
        exact ⟨fun h ↦ h.tail ⟨α, Finset.mem_singleton_self α, Or.inl ⟨rfl, rfl⟩⟩,
          fun h ↦ h.tail ⟨α, Finset.mem_singleton_self α, Or.inr ⟨rfl, rfl⟩⟩⟩
      have hsub1 : ({α} : Finset _) ⊆ S := Finset.singleton_subset_iff.mpr hαS
      obtain ⟨hO₁, hO₂, hdisj, hcov⟩ := exists_open_sep_of_graph_closed hg hS hsub1 B hB_closed
      have hsdiff_eq : S \ {α} = R := by
        ext x; simp [R, Finset.mem_erase, Finset.mem_sdiff, and_comm]
      rw [hsdiff_eq] at hcov
      obtain ⟨x₁, hx₁S, hmk₁⟩ := (isConnected_compFiber hg S c₁).nonempty
      obtain ⟨x₂, hx₂S, hmk₂⟩ := (isConnected_compFiber hg S c₂).nonempty
      have hmk₁' : ConnectedComponents.mk ⟨x₁, hx₁S⟩ = c₁ := Set.mem_singleton_iff.mp hmk₁
      have hmk₂' : ConnectedComponents.mk ⟨x₂, hx₂S⟩ = c₂ := Set.mem_singleton_iff.mp hmk₂
      have hx₁_in : x₁ ∈ compUnion hg R {f c₁} := ⟨hsub_SR hx₁S, by
        rw [Set.mem_singleton_iff, ← hmk₁', hf_mk]⟩
      have hx₂_in : x₂ ∈ compUnion hg R {f c₁} := ⟨hsub_SR hx₂S, by
        rw [Set.mem_singleton_iff, hfeq, ← hmk₂', hf_mk]⟩
      have hx₁_O₁ : x₁ ∈ compUnion hg S B ∪
          ⋃ (E ∈ ({α} : Finset _)) (_ : u E ∈ B), geodesicSet hg E :=
        Or.inl ⟨hx₁S, by rw [hmk₁']; exact .refl⟩
      have hdisj_on : complUnion hg R ∩
          ((compUnion hg S B ∪
              ⋃ (E ∈ ({α} : Finset _)) (_ : collarEnd hg hS true E ∈ B), geodesicSet hg E) ∩
            (compUnion hg S Bᶜ ∪
              ⋃ (E ∈ ({α} : Finset _)) (_ : collarEnd hg hS true E ∈ Bᶜ), geodesicSet hg E)) =
          ∅ := by
        rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.inter_empty]
      have hsub₁ := (preconnected_subset_left_or_right
        (isConnected_compFiber hg R (f c₁)).isPreconnected
        (fun _ h ↦ h.1) hO₁ hO₂ hcov hdisj_on).resolve_right fun h2 ↦
          Set.disjoint_left.mp hdisj hx₁_O₁ (h2 hx₁_in)
      rcases hsub₁ hx₂_in with ⟨_, hx₂B⟩ | hx₂G
      · rwa [hmk₂'] at hx₂B
      · obtain ⟨E, hET, _, hxE⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hx₂G
        exact absurd (Set.mem_biUnion (hsub1 hET) hxE) hx₂S
    · intro hr
      have huv_eq : f (u α) = f (v α) := by
        change f (collarEnd hg hS true α) = f (collarEnd hg hS false α)
        rw [← mk_eq_collarEnd hg hS hαS hd hoe hdisj_c hcore true 1 rp (half_pos hd) hxpS,
          ← mk_eq_collarEnd hg hS hαS hd hoe hdisj_c hcore false 1 rn
            (neg_lt_zero.mpr (half_pos hd)) hxnS]
        exact hcc_collar ⟨canonCollar hg α d (1, rn), hsub_SR hxnS⟩ ⟨_, rfl⟩
      induction hr with
      | refl => rfl
      | tail _ hstep ih =>
        obtain ⟨E, hE, hxy⟩ := hstep
        rw [Finset.mem_singleton.mp hE] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ih.trans huv_eq
        · exact ih.trans huv_eq.symm
  have hf_surj : Function.Surjective f := by
    intro d_comp
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d_comp
    by_cases hyS : y.1 ∈ complUnion hg S
    · exact ⟨ConnectedComponents.mk ⟨y.1, hyS⟩, rfl⟩
    · rw [complUnion, Set.mem_compl_iff, not_not] at hyS
      obtain ⟨E, hES, hyE⟩ := Set.mem_iUnion₂.mp hyS
      have hEα : E = α := by
        by_contra hne; exact y.2 (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, hES⟩) hyE)
      subst hEα
      have hy_rg : y.1 ∈ Set.range (canonCollar hg E d) := by
        rw [← hcore] at hyE; obtain ⟨q, _, hq⟩ := hyE; exact ⟨q, hq⟩
      exact ⟨ConnectedComponents.mk ⟨canonCollar hg E d (1, rp), hxpS⟩, hcc_collar y hy_rg⟩
  let gmap : Quotient (reachSetoid u v {α}) → CompType hg R :=
    Quotient.lift f fun _ _ h ↦ (hf_eq _ _).mpr h
  have hbij : Function.Bijective gmap := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun y ↦ ?_⟩
    · induction q₁ using Quotient.inductionOn with
      | h c₁ =>
        induction q₂ using Quotient.inductionOn with
        | h c₂ => exact Quotient.sound ((hf_eq c₁ c₂).mp h)
    · obtain ⟨c, rfl⟩ := hf_surj y; exact ⟨Quotient.mk _ c, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective gmap hbij)).symm

private lemma natCard_compType_erase_of_ends_eq {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S)
    {α : EssentialCurveClass (HyperbolicSurface g hg)} (hαS : α ∈ S)
    (heq : collarEnd hg hS true α = collarEnd hg hS false α) :
    Nat.card (CompType hg (S.erase α)) = Nat.card (CompType hg S) := by
  rw [natCard_compType_erase hg hS hαS]
  have h1 := numComp_insert_of_reach (u := collarEnd hg hS true) (v := collarEnd hg hS false)
    (T := ∅) (e := α) (by rw [heq])
  simpa [numComp_empty] using h1

private lemma natCard_compType_erase_of_ends_ne {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S)
    {α : EssentialCurveClass (HyperbolicSurface g hg)} (hαS : α ∈ S)
    (hne : collarEnd hg hS true α ≠ collarEnd hg hS false α) :
    Nat.card (CompType hg (S.erase α)) + 1 = Nat.card (CompType hg S) := by
  have : Finite (CompType hg S) := finite_compType hg hS
  rw [natCard_compType_erase hg hS hαS]
  have h1 := numComp_insert_of_not_reach (u := collarEnd hg hS true) (v := collarEnd hg hS false)
    (T := ∅) (e := α) (fun h ↦ hne (reach_empty_iff.mp h))
  simpa [numComp_empty] using h1

end DualMultigraph

/-! ### Section 4: `cutRank` Invariance and 1-Step Transfer Along Pants-Graph Edges -/

section PantsEdgeTransfer

private lemma collarEnds_eq_of_inter_eq_one {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)} (hαS : α ∈ S) (hαβ : α ≠ β)
    (hβ_disj : ∀ E ∈ S.erase α, Disjoint (geodesicSet hg β) (geodesicSet hg E))
    (hinter : geomIntersectionNum α β = 1) :
    collarEnd hg hS true α = collarEnd hg hS false α := by
  obtain ⟨d, hd, hoe, hdisj_c, hcore⟩ := exists_collar_for_mem hg hS hαS
  set rA := geodesicRep hg α
  set rB := geodesicRep hg β
  set eA := annularCoverHomeo hg rA.γ rA.mem rA.ne_one
  set pA := annularCoverProj hg rA.γ rA.mem rA.ne_one
  have hA_ne_B : geodesicSet hg α ≠ geodesicSet hg β := fun h ↦ hαβ ((geodesicSet_eq_iff hg).mp h)
  have hcard : (geodesicSet hg α ∩ geodesicSet hg β).ncard = 1 := by
    have henc : (geodesicSet hg α ∩ geodesicSet hg β).encard = 1 :=
      (geomIntersectionNum_eq_encard_geodesicSet hg hαβ).symm.trans hinter
    rw [Set.ncard_def, henc]; rfl
  obtain ⟨δ₀, hδ₀, hne₀, hint₀, hcover⟩ :=
    exists_crossing_lift_of_inter_eq_one hg rA.mem rA.ne_one rB.mem rB.ne_one hA_ne_B hcard
  set hA := hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one
  set hB := hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one
  set Φ := crossCoordsHomeo hA (δ₀ * hB) hne₀ hint₀
  set x₀ := hyperbolicSurfaceProj g hg (Φ (0, 0))
  have hx₀_A : x₀ ∈ geodesicSet hg α := by
    rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis]
    exact ⟨Φ (0, 0), (crossCoordsHomeo_zero_mem hne₀ hint₀).1, rfl⟩
  have hB_sdiff_sub : geodesicSet hg β \ {x₀} ⊆ complUnion hg S := by
    intro y ⟨hyB, hyx⟩ hmemS
    obtain ⟨E, hES, hyE⟩ := Set.mem_iUnion₂.mp hmemS
    by_cases hEα : E = α
    · subst hEα; exact hyx (hcover ⟨hyE, hyB⟩)
    · exact Set.disjoint_left.mp (hβ_disj E (Finset.mem_erase.mpr ⟨hEα, hES⟩)) hyB hyE
  have hB_jordan : TauCeti.IsJordanCurve (geodesicSet hg β) :=
    let ⟨eB⟩ := (geodesicSet_isEssential hg β).1; TauCeti.isJordanCurve_iff.mpr ⟨eB.symm⟩
  have hpt : ∀ r : ℝ, |r| < d → r ≠ 0 →
      let y := hyperbolicSurfaceProj g hg (Φ (r, 0))
      y ∈ geodesicSet hg β \ {x₀} ∧
        ∃ (w : Circle) (hrI : r ∈ Set.Ioo (-d) d), canonCollar hg α d (w, ⟨r, hrI⟩) = y := by
    intro r hr hne0
    have hrI : r ∈ Set.Ioo (-d) d := abs_lt.mp hr
    have hmemB : hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ geodesicSet hg β := by
      rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis]
      refine ⟨δ₀⁻¹ • Φ (r, 0), ?_,
        hyperbolicSurfaceProj_smul g hg ⟨δ₀⁻¹, Subgroup.inv_mem _ hδ₀⟩ (Φ (r, 0))⟩
      rw [hyperbolicAxis_def, mem_range_geodesicLine_iff, ← geodesicCoordR_mul_smul δ₀,
        smul_inv_smul, geodesicCoordR_crossCoordsHomeo_right]
    set w : Circle := (eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).1
    have hφ_eq : canonCollar hg α d (w, ⟨r, hrI⟩) = hyperbolicSurfaceProj g hg (Φ (r, 0)) := by
      have h2 : (eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).2 = r := by
        change (annularCoverHomeo hg rA.γ rA.mem rA.ne_one _).2 = r
        rw [annularCoverHomeo_apply_geodesicCoord, geodesicCoordR_crossCoordsHomeo_left]
      have hpair : (w, r) = eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0))) :=
        Prod.ext rfl h2.symm
      change pA (eA.symm (w, r)) = _
      rw [hpair, eA.symm_apply_apply]
      exact annularCoverProj_quot hg rA.mem rA.ne_one (Φ (r, 0))
    have hnotA : hyperbolicSurfaceProj g hg (Φ (r, 0)) ∉ geodesicSet hg α := by
      have hmemU := canonCollar_mem_complUnion_of_ne_zero hg hd hoe hdisj_c hcore w ⟨r, hrI⟩ hne0
      rw [hφ_eq] at hmemU
      exact fun hmemA ↦ hmemU (Set.mem_biUnion hαS hmemA)
    exact ⟨⟨hmemB, fun heq ↦ hnotA (heq ▸ hx₀_A)⟩, w, hrI, hφ_eq⟩
  obtain ⟨hp_mem, wp, hpI, hφp⟩ := hpt (d / 2)
    (by rw [abs_of_pos (half_pos hd)]; exact half_lt_self hd) (half_pos hd).ne'
  obtain ⟨hn_mem, wn, hnI, hφn⟩ := hpt (-(d / 2))
    (by rw [abs_neg, abs_of_pos (half_pos hd)]; exact half_lt_self hd)
    (neg_ne_zero.mpr (half_pos hd).ne')
  have hpre_conn : IsPreconnected
      ((Subtype.val : ↥(complUnion hg S) → _) ⁻¹' (geodesicSet hg β \ {x₀})) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      Subtype.image_preimage_coe, Set.inter_eq_right.mpr hB_sdiff_sub]
    exact (hB_jordan.isPathConnected_sdiff_singleton x₀).isConnected.isPreconnected
  let yp : ↥(complUnion hg S) := ⟨hyperbolicSurfaceProj g hg (Φ (d / 2, 0)), hB_sdiff_sub hp_mem⟩
  let yn : ↥(complUnion hg S) :=
    ⟨hyperbolicSurfaceProj g hg (Φ (-(d / 2), 0)), hB_sdiff_sub hn_mem⟩
  have hsame : ConnectedComponents.mk yp = ConnectedComponents.mk yn :=
    (ConnectedComponents.coe_eq_coe'.mpr (hpre_conn.subset_connectedComponent hp_mem hn_mem)).symm
  have hpos_eq : ConnectedComponents.mk yp = collarEnd hg hS true α := by
    have h1 := mk_eq_collarEnd hg hS hαS hd hoe hdisj_c hcore true wp ⟨d / 2, hpI⟩
      (half_pos hd) (hφp.symm ▸ yp.2)
    convert h1 using 2; exact Subtype.ext hφp.symm
  have hneg_eq : ConnectedComponents.mk yn = collarEnd hg hS false α := by
    have h1 := mk_eq_collarEnd hg hS hαS hd hoe hdisj_c hcore false wn ⟨-(d / 2), hnI⟩
      (neg_lt_zero.mpr (half_pos hd)) (hφn.symm ▸ yn.2)
    convert h1 using 2; exact Subtype.ext hφn.symm
  exact hpos_eq.symm.trans (hsame.trans hneg_eq)

private lemma collarEnds_ne_of_no_dual {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S)
    {α : EssentialCurveClass (HyperbolicSurface g hg)} (hαS : α ∈ S)
    (hno : ∀ δ, IsDisjointCurveSystem (insert δ (S.erase α)) → geomIntersectionNum α δ ≠ 1) :
    collarEnd hg hS true α ≠ collarEnd hg hS false α := by
  intro heq
  obtain ⟨d, hd, hoe, hdisj_c, hcore⟩ := exists_collar_for_mem hg hS hαS
  set c := collarEnd hg hS true α
  set W : Set (HyperbolicSurface g hg) := compUnion hg S {c}
  have hW_sub_U : W ⊆ complUnion hg S := fun _ hx ↦ hx.1
  have hW_union_eq : W ∪ geodesicSet hg α = W ∪ Set.range (canonCollar hg α d) := by
    ext x; simp only [Set.mem_union]
    refine ⟨fun hx ↦ hx.imp id fun hxA ↦ ?_, fun hx ↦ ?_⟩
    · rw [← hcore] at hxA; obtain ⟨q, _, rfl⟩ := hxA; exact ⟨q, rfl⟩
    · rcases hx with hxW | ⟨⟨w, r⟩, rfl⟩
      · exact Or.inl hxW
      · rcases lt_trichotomy r.1 0 with hneg | hzero | hpos
        · have hmem := canonCollar_mem_complUnion_of_ne_zero hg hd hoe hdisj_c hcore w r hneg.ne
          refine Or.inl ⟨hmem, Set.mem_singleton_iff.mpr ?_⟩
          rw [mk_eq_collarEnd hg hS hαS hd hoe hdisj_c hcore false w r hneg hmem, ← heq]
        · refine Or.inr ?_; rw [← hcore]; exact ⟨(w, r), ⟨trivial, Subtype.ext hzero⟩, rfl⟩
        · have hmem := canonCollar_mem_complUnion_of_ne_zero hg hd hoe hdisj_c hcore w r hpos.ne'
          refine Or.inl ⟨hmem, Set.mem_singleton_iff.mpr ?_⟩
          rw [mk_eq_collarEnd hg hS hαS hd hoe hdisj_c hcore true w r hpos hmem]
  set K' : Set (HyperbolicSurface g hg) := (W ∪ geodesicSet hg α)ᶜ
  have hK'_closed : IsClosed K' := by
    change IsClosed (W ∪ geodesicSet hg α)ᶜ
    rw [hW_union_eq]
    exact ((isOpen_compUnion hg S {c}).union hoe.isOpen_range).isClosed_compl
  have hdisj_K' : Disjoint (Set.range (canonCollar hg α d)) K' :=
    Set.disjoint_left.mpr fun _ hxr hxK' ↦ hxK' (hW_union_eq ▸ Or.inr hxr)
  have hcompl_eq : (geodesicSet hg α ∪ K')ᶜ = W := by
    ext x
    simp only [K', Set.mem_compl_iff, Set.mem_union, not_or]
    exact ⟨fun ⟨hxA, hnn⟩ ↦ by by_contra hxW; exact hnn ⟨hxW, hxA⟩,
      fun hxW ↦ ⟨fun hxA ↦ hW_sub_U hxW (Set.mem_biUnion hαS hxA), fun h ↦ h.1 hxW⟩⟩
  have hC_conn : IsConnected
      ((canonCollar hg α d '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hd, hd⟩}) ∪ K')ᶜ) := by
    rw [hcore, hcompl_eq]; exact isConnected_compFiber hg S c
  obtain ⟨f, η, hη_pos, hη_lt, hf_inj, hf_disjK', hf_inter, hf_pos, hf_neg⟩ :=
    exists_crossing_loop_of_openCollar_connected hg hK'_closed hd hoe hdisj_K' hC_conn
  rw [hcore] at hf_inter
  obtain ⟨hf_ess, hδ_ne_α, hcard⟩ :=
    exists_essential_and_inter_eq_one_of_collar_crossing hg α hd hη_pos hη_lt hoe hf_inj
      (posSide := true) hf_inter
      (fun t ht ↦ by simp only [one_mul, ↓reduceIte]; exact hf_pos t ht)
      (fun t ht ↦ by simp only [one_mul, ↓reduceIte]; exact hf_neg t ht)
  set δ := EssentialCurveClass.mk (Set.range f) hf_ess
  have hpair := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg S).mp hS
  have hδ_disj : ∀ E ∈ S.erase α, Disjoint (geodesicSet hg δ) (geodesicSet hg E) := by
    intro E hER
    obtain ⟨hE_ne_α, hES⟩ := Finset.mem_erase.mp hER
    have hE_sub_K' : geodesicSet hg E ⊆ K' := fun x hxE hxWK ↦
      hxWK.elim (fun hxW ↦ hW_sub_U hxW (Set.mem_biUnion hES hxE))
        (fun hxA ↦ Set.disjoint_left.mp (hpair α hαS E hES hE_ne_α.symm) hxA hxE)
    have hδ_ne_E : δ ≠ E := by
      rintro rfl
      have h0 : (geodesicSet hg δ ∩ geodesicSet hg α).ncard = 0 := by
        rw [Set.inter_comm, Set.disjoint_iff_inter_eq_empty.mp (hpair α hαS δ hES hE_ne_α.symm),
          Set.ncard_empty]
      omega
    have hgi0 : geomIntersectionNum δ E = 0 := le_antisymm
      ((geomIntersectionNum_le_encard rfl (mk_geodesicSet hg E)).trans_eq
        (by rw [Set.disjoint_iff_inter_eq_empty.mp (hf_disjK'.mono_right hE_sub_K'),
          Set.encard_empty])) zero_le
    rw [geomIntersectionNum_eq_encard_geodesicSet hg hδ_ne_E] at hgi0
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.encard_eq_zero.mp hgi0)
  have hD_ins : IsDisjointCurveSystem (insert δ (S.erase α)) := by
    rw [isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet]
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hxR
    · rcases Finset.mem_insert.mp hy with rfl | hyR
      · exact absurd rfl hne
      · exact hδ_disj y hyR
    · rcases Finset.mem_insert.mp hy with rfl | hyR
      · exact (hδ_disj x hxR).symm
      · exact hpair x (Finset.mem_erase.mp hxR).2 y (Finset.mem_erase.mp hyR).2 hne
  have hgi1 : geomIntersectionNum α δ = 1 := by
    rw [geomIntersectionNum_eq_encard_geodesicSet hg hδ_ne_α.symm, Set.inter_comm,
      ← (finite_inter_geodesicSet hg hδ_ne_α).cast_ncard_eq, hcard]; rfl
  exact hno δ hD_ins hgi1

private lemma pantsGraph_adj_collar_dichotomy {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {P Q : PantsDecomposition (HyperbolicSurface g hg)}
    (hadj : (pantsGraph (HyperbolicSurface g hg)).Adj P Q) :
    ∃ α ∈ P.1, ∃ β ∈ Q.1, P.1.erase α = Q.1.erase β ∧
      ((collarEnd hg P.2.1 true α = collarEnd hg P.2.1 false α ∧
          collarEnd hg Q.2.1 true β = collarEnd hg Q.2.1 false β) ∨
        (collarEnd hg P.2.1 true α ≠ collarEnd hg P.2.1 false α ∧
          collarEnd hg Q.2.1 true β ≠ collarEnd hg Q.2.1 false β)) := by
  have hpairP := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg P.1).mp P.2.1
  have hpairQ := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg Q.1).mp Q.2.1
  rcases hadj with hs | ha
  · obtain ⟨α, hα, β, hβ, hne, hall, hinter⟩ := isPantsSMove_iff.mp hs
    have her : P.1.erase α = Q.1.erase β :=
      Finset.ext fun γ ↦ by simpa [Finset.mem_erase, and_comm] using hall γ
    refine ⟨α, hα, β, hβ, her, Or.inl ⟨?_, ?_⟩⟩
    · exact collarEnds_eq_of_inter_eq_one hg P.2.1 hα hne
        (fun E hE ↦ let ⟨hEne, hEQ⟩ := Finset.mem_erase.mp (her ▸ hE); hpairQ β hβ E hEQ hEne.symm)
        hinter
    · exact collarEnds_eq_of_inter_eq_one hg Q.2.1 hβ hne.symm
        (fun E hE ↦
          let ⟨hEne, hEP⟩ := Finset.mem_erase.mp (her.symm ▸ hE); hpairP α hα E hEP hEne.symm)
        ((geomIntersectionNum_symm _ _).trans hinter)
  · obtain ⟨α, hα, β, hβ, -, her, -, hnoα, hnoβ⟩ := isPantsAMove_iff.mp ha
    have her' : P.1.erase α = Q.1.erase β := by convert her
    refine ⟨α, hα, β, hβ, her', Or.inr
      ⟨collarEnds_ne_of_no_dual hg P.2.1 hα (fun δ hδ ↦ hnoα δ (by convert hδ)),
       collarEnds_ne_of_no_dual hg Q.2.1 hβ (fun δ hδ ↦ hnoβ δ (by convert hδ))⟩⟩

private lemma cutRank_eq_of_pantsGraph_adj {g : ℕ} (hg : 2 ≤ g)
    {P Q : PantsDecomposition (HyperbolicSurface g hg)}
    (hadj : (pantsGraph (HyperbolicSurface g hg)).Adj P Q) :
    cutRank hg P.1 = cutRank hg Q.1 := by
  classical
  obtain ⟨α, hα, β, hβ, her, ⟨heqP, heqQ⟩ | ⟨hneP, hneQ⟩⟩ := pantsGraph_adj_collar_dichotomy hg hadj
  · have hvP := natCard_compType_erase_of_ends_eq hg P.2.1 hα heqP
    have hvQ := natCard_compType_erase_of_ends_eq hg Q.2.1 hβ heqQ
    have hcardP := Finset.card_erase_add_one hα
    have hcardQ := Finset.card_erase_add_one hβ
    rw [her] at hvP hcardP; simp only [cutRank]; omega
  · have hvP := natCard_compType_erase_of_ends_ne hg P.2.1 hα hneP
    have hvQ := natCard_compType_erase_of_ends_ne hg Q.2.1 hβ hneQ
    have hcardP := Finset.card_erase_add_one hα
    have hcardQ := Finset.card_erase_add_one hβ
    rw [her] at hvP hcardP; simp only [cutRank]; omega

private lemma exists_maximal_cut_of_disjoint {g : ℕ} (hg : 2 ≤ g)
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S) :
    ∃ C ⊆ S, C.card = cutRank hg S ∧ IsConnected (complUnion hg C) := by
  classical
  have : Finite (CompType hg S) := finite_compType hg hS
  obtain ⟨T, hTS, hTconn, hTcard⟩ := exists_spanning_tree_subset (graphConn_self hg hS)
  refine ⟨S \ T, Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hTS, hTcard]; rfl, ?_⟩
  rw [isConnected_complUnion_iff_graphConn hg hS Finset.sdiff_subset,
    Finset.sdiff_sdiff_eq_self hTS]
  exact hTconn

private lemma isConnected_complUnion_insert_of_ends_eq {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {S : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hS : IsDisjointCurveSystem S)
    {α : EssentialCurveClass (HyperbolicSurface g hg)} (hαS : α ∈ S)
    (heq : collarEnd hg hS true α = collarEnd hg hS false α)
    {C : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hCR : C ⊆ S.erase α)
    (hconn : IsConnected (complUnion hg C)) :
    IsConnected (complUnion hg (insert α C)) := by
  have hCS : C ⊆ S := hCR.trans (Finset.erase_subset α S)
  have hinsS : insert α C ⊆ S := Finset.insert_subset_iff.mpr ⟨hαS, hCS⟩
  have hgc := (isConnected_complUnion_iff_graphConn hg hS hCS).mp hconn
  rw [isConnected_complUnion_iff_graphConn hg hS hinsS]
  have hsdiff : S \ C = insert α (S \ insert α C) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨hxS, hxC⟩ ↦ if h : x = α then Or.inl h else Or.inr ⟨hxS, fun h' ↦ h'.elim h hxC⟩,
      fun h ↦ h.elim (fun h' ↦ h' ▸ ⟨hαS, fun hαC ↦ (Finset.mem_erase.mp (hCR hαC)).1 rfl⟩)
        fun ⟨hxS, hx⟩ ↦ ⟨hxS, fun hxC ↦ hx (Or.inr hxC)⟩⟩
  rw [hsdiff] at hgc
  exact ⟨hgc.1, fun x y ↦
    (reach_insert_iff_of_reach (T := S \ insert α C) (e := α) (by rw [heq])).mp (hgc.2 x y)⟩

private lemma exists_cut_transfer_of_pantsGraph_adj {g : ℕ} (hg : 2 ≤ g)
    {P Q : PantsDecomposition (HyperbolicSurface g hg)}
    (hadj : (pantsGraph (HyperbolicSurface g hg)).Adj P Q)
    (hrank : cutRank hg P.1 = g) :
    (∃ C_P ⊆ P.1, ∃ C_Q ⊆ Q.1, CutSystemAdj hg C_P C_Q) ∨
      (∃ C ⊆ P.1, C ⊆ Q.1 ∧ IsCutSystem hg C) := by
  classical
  have hpairP := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg P.1).mp P.2.1
  have hpairQ := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg Q.1).mp Q.2.1
  obtain ⟨α, hα, β, hβ, her, ⟨heqP, heqQ⟩ | ⟨hneP, _⟩⟩ := pantsGraph_adj_collar_dichotomy hg hadj
  · left
    set R := P.1.erase α
    have hR : IsDisjointCurveSystem R := P.2.1.subset (Finset.erase_subset α P.1)
    have hvP : Nat.card (CompType hg R) = Nat.card (CompType hg P.1) :=
      natCard_compType_erase_of_ends_eq hg P.2.1 hα heqP
    have hcardP : R.card + 1 = P.1.card := Finset.card_erase_add_one hα
    have hboundR := natCard_compType_le_add_one hg hR
    have hrankR : cutRank hg R + 1 = g := by simp only [cutRank] at hrank ⊢; omega
    obtain ⟨C_R, hCR_sub, hCR_card, hCR_conn⟩ := exists_maximal_cut_of_disjoint hg hR
    have hCR_Q : C_R ⊆ Q.1.erase β := her ▸ hCR_sub
    have hα_not : α ∉ C_R := fun h ↦ (Finset.mem_erase.mp (hCR_sub h)).1 rfl
    have hβ_not : β ∉ C_R := fun h ↦ (Finset.mem_erase.mp (hCR_Q h)).1 rfl
    have hCP_sub : insert α C_R ⊆ P.1 :=
      Finset.insert_subset_iff.mpr ⟨hα, hCR_sub.trans (Finset.erase_subset α P.1)⟩
    have hCQ_sub : insert β C_R ⊆ Q.1 :=
      Finset.insert_subset_iff.mpr ⟨hβ, hCR_Q.trans (Finset.erase_subset β Q.1)⟩
    exact ⟨insert α C_R, hCP_sub, insert β C_R, hCQ_sub,
      ⟨by rw [Finset.card_insert_of_notMem hα_not, hCR_card]; omega,
        fun x hx y hy hxy ↦ hpairP x (hCP_sub hx) y (hCP_sub hy) hxy,
        isConnected_complUnion_insert_of_ends_eq hg P.2.1 hα heqP hCR_sub hCR_conn⟩,
      ⟨by rw [Finset.card_insert_of_notMem hβ_not, hCR_card]; omega,
        fun x hx y hy hxy ↦ hpairQ x (hCQ_sub hx) y (hCQ_sub hy) hxy,
        isConnected_complUnion_insert_of_ends_eq hg Q.2.1 hβ heqQ hCR_Q hCR_conn⟩,
      α, Finset.mem_insert_self α C_R, β, Finset.mem_insert_self β C_R,
      by rw [Finset.erase_insert hα_not, Finset.erase_insert hβ_not]⟩
  · right
    set R := P.1.erase α
    have hR : IsDisjointCurveSystem R := P.2.1.subset (Finset.erase_subset α P.1)
    have hvP : Nat.card (CompType hg R) + 1 = Nat.card (CompType hg P.1) :=
      natCard_compType_erase_of_ends_ne hg P.2.1 hα hneP
    have hcardP : R.card + 1 = P.1.card := Finset.card_erase_add_one hα
    have hposR : 0 < Nat.card (CompType hg R) := by
      have : Finite (CompType hg R) := finite_compType hg hR
      exact Nat.card_pos_iff.mpr ⟨nonempty_compType hg R, inferInstance⟩
    have hrankR : cutRank hg R = g := by simp only [cutRank] at hrank ⊢; omega
    obtain ⟨C_R, hCR_sub, hCR_card, hCR_conn⟩ := exists_maximal_cut_of_disjoint hg hR
    have hCP : C_R ⊆ P.1 := hCR_sub.trans (Finset.erase_subset α P.1)
    have hCQ : C_R ⊆ Q.1 := (her ▸ hCR_sub).trans (Finset.erase_subset β Q.1)
    exact ⟨C_R, hCP, hCQ, hCR_card.trans hrankR,
      fun x hx y hy hxy ↦ hpairP x (hCP hx) y (hCP hy) hxy, hCR_conn⟩

end PantsEdgeTransfer

/-! ### Section 5: Evaluation `cutRank = g` via `HandleSurface g` and Global Connectivity -/

section GlobalConnectivity

private lemma not_isConnected_sdiff_jordanCurve_of_isOpen {Ω J : Set ℂ}
    (hΩ : IsOpen Ω) (hJ : TauCeti.IsJordanCurve J) (hJΩ : J ⊆ Ω) :
    ¬ IsConnected (Ω \ J) := by
  intro hconn
  obtain ⟨z₀, hz₀J⟩ := hJ.nonempty
  have hΩ_nhds : Ω ∈ 𝓝 z₀ := hΩ.mem_nhds (hJΩ hz₀J)
  have hmem_in : (Ω ∩ jordanInside J).Nonempty :=
    mem_closure_iff_nhds.mp (hJ.frontier_jordanInside ▸ hz₀J).1 Ω hΩ_nhds
  have hmem_out : (Ω ∩ jordanOutside J).Nonempty :=
    mem_closure_iff_nhds.mp (hJ.frontier_jordanOutside ▸ hz₀J).1 Ω hΩ_nhds
  have hsub : Ω \ J ⊆ jordanInside J ∪ jordanOutside J := by
    rw [jordanInside_union_jordanOutside]; exact fun _ hz ↦ hz.2
  rcases hconn.isPreconnected.subset_or_subset hJ.isOpen_jordanInside hJ.isOpen_jordanOutside
      (disjoint_jordanInside_jordanOutside J) hsub with hin | hout
  · obtain ⟨w, hwΩ, hwO⟩ := hmem_out
    exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J)
      (hin ⟨hwΩ, Set.disjoint_right.mp (disjoint_self_jordanOutside J) hwO⟩) hwO
  · obtain ⟨w, hwΩ, hwI⟩ := hmem_in
    exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J) hwI
      (hout ⟨hwΩ, Set.disjoint_left.mp (disjoint_jordanInside_self J) hwI⟩)

private lemma exists_pantsDecomposition_cutRank_eq {g : ℕ} (hg : 2 ≤ g) :
    ∃ P₀ : PantsDecomposition (HyperbolicSurface g hg), cutRank hg P₀.1 = g := by
  classical
  obtain ⟨e₀⟩ := exists_hyperbolicSurface_homeomorph_handleSurface hg
  let C_raw : Fin g → Set (HyperbolicSurface g hg) := fun i ↦ e₀ '' handleSeamCurve g i
  have hC_ess : ∀ i : Fin g, IsEssentialSimpleClosedCurve (C_raw i) := fun i ↦
    (isEssentialSimpleClosedCurve_handleSeamCurve g i).image e₀
  have hC_disj : Pairwise fun i j ↦ Disjoint (C_raw i) (C_raw j) := fun i j hij ↦
    Set.disjoint_image_of_injective e₀.injective (pairwise_disjoint_handleSeamCurve g hij)
  let a : Fin g → EssentialCurveClass (HyperbolicSurface g hg) :=
    fun i ↦ EssentialCurveClass.mk (C_raw i) (hC_ess i)
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    by_contra hne
    have hiso : IsAmbientlyIsotopicSet (e₀.symm '' (e₀ '' handleSeamCurve g i))
        (e₀.symm '' (e₀ '' handleSeamCurve g j)) :=
      (EssentialCurveClass.mk_eq_mk_iff.mp hij).image e₀.symm
    have hsimp : ∀ k : Fin g, e₀.symm '' (e₀ '' handleSeamCurve g k) = handleSeamCurve g k :=
      fun k ↦ by rw [← Set.image_comp, show e₀.symm ∘ e₀ = id from funext e₀.symm_apply_apply,
        Set.image_id]
    rw [hsimp i, hsimp j] at hiso
    exact not_isAmbientlyIsotopicSet_handleSeam_ne hne hiso
  obtain ⟨Φ, hΦ⟩ :=
    exists_ambientIsotopy_straighten_disjoint_curves hg g C_raw hC_ess hC_disj ha_inj
  let e' : HandleSurface g ≃ₜ HyperbolicSurface g hg := e₀.trans Φ.finalHomeomorph
  have he'_seam : ∀ i : Fin g, e' '' handleSeamCurve g i = geodesicSet hg (a i) := fun i ↦ by
    change (Φ.finalHomeomorph ∘ e₀) '' handleSeamCurve g i = geodesicSet hg (a i)
    rw [Set.image_comp]; exact hΦ i
  let A : Finset (EssentialCurveClass (HyperbolicSurface g hg)) := Finset.univ.image a
  have hA_card : A.card = g := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
  have hA_disj : IsDisjointCurveSystem A := by
    rw [isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet]
    intro α hα β hβ hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hβ
    rw [← he'_seam i, ← he'_seam j]
    exact Set.disjoint_image_of_injective e'.injective
      (pairwise_disjoint_handleSeamCurve g fun h ↦ hne (congrArg a h))
  have hUA_eq : complUnion hg A = e' '' (⋃ i : Fin g, handleSeamCurve g i)ᶜ := by
    have hU : (⋃ E ∈ A, geodesicSet hg E) = e' '' (⋃ i : Fin g, handleSeamCurve g i) := by
      ext x
      simp only [A, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_image]
      refine ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ?_, fun ⟨y, ⟨i, hy⟩, hyx⟩ ↦
        ⟨a i, ⟨i, rfl⟩, he'_seam i ▸ ⟨y, hy, hyx⟩⟩⟩
      rw [← he'_seam i] at hx; obtain ⟨y, hy, hyx⟩ := hx; exact ⟨y, ⟨i, hy⟩, hyx⟩
    rw [complUnion, hU, Set.image_compl_eq e'.bijective]
  have hUA_conn : IsConnected (complUnion hg A) := by
    rw [hUA_eq]
    exact (isConnected_compl_iUnion_handleSeamCurve g).image e' e'.continuous.continuousOn
  obtain ⟨P₀, hAP₀⟩ := exists_pantsDecomposition_superset hg hA_disj
  have hP₀_pair := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg P₀.1).mp P₀.2.1
  have hmax : ∀ E ∈ P₀.1 \ A, ¬ IsConnected (complUnion hg (insert E A)) := by
    intro E hE hconn_ins
    obtain ⟨hEP₀, hEA⟩ := Finset.mem_sdiff.mp hE
    have hE_sub_UA : geodesicSet hg E ⊆ complUnion hg A := fun x hxE hmemA ↦ by
      obtain ⟨F, hFA, hxF⟩ := Set.mem_iUnion₂.mp hmemA
      exact Set.disjoint_left.mp (hP₀_pair E hEP₀ F (hAP₀ hFA) fun h ↦ hEA (h ▸ hFA)) hxE hxF
    have hdom_sub : handleComplDisks g ⊆
        (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rw [OnePoint.invChart_source]
      intro x hx hx0
      rw [Set.mem_singleton_iff.mp hx0, coe_mem_handleComplDisks_iff] at hx
      have h0 := hx ⟨0, by omega⟩; simp at h0; linarith
    set Ω : Set ℂ := (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ''
      handleComplDisks g
    let invH : ↥(handleComplDisks g) ≃ₜ ↥Ω :=
      { toFun := fun x ↦ ⟨OnePoint.invChart x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨OnePoint.invChart.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2; rwa [← hxy, OnePoint.invChart.left_inv (hdom_sub hx)]⟩
        left_inv := fun x ↦ Subtype.ext (OnePoint.invChart.left_inv (hdom_sub x.2))
        right_inv := fun y ↦ Subtype.ext (OnePoint.invChart.right_inv (by simp))
        continuous_toFun := Continuous.subtype_mk
          (OnePoint.invChart.continuousOn.comp_continuous continuous_subtype_val
            fun x ↦ hdom_sub x.2) _
        continuous_invFun := Continuous.subtype_mk
          (OnePoint.invChart.symm.continuousOn.comp_continuous continuous_subtype_val
            fun _ ↦ by simp)
          fun y ↦ by
            obtain ⟨x, hx, hxy⟩ := y.2
            change OnePoint.invChart.symm y.1 ∈ handleComplDisks g
            rwa [← hxy, OnePoint.invChart.left_inv (hdom_sub hx)] }
    have hsymm_img : e'.symm '' complUnion hg A = (⋃ i : Fin g, handleSeamCurve g i)ᶜ := by
      rw [hUA_eq, ← Set.image_comp]
      have : (e'.symm ∘ e' : HandleSurface g → HandleSurface g) = id := funext e'.symm_apply_apply
      rw [this, Set.image_id]
    let ψ : ↥(complUnion hg A) ≃ₜ ↥Ω :=
      ((e'.symm.image (complUnion hg A)).trans (Homeomorph.setCongr hsymm_img)).trans
        ((handleComplSeamsHomeomorph g).trans invH)
    let J_sub : Set ↥Ω := ψ '' ((Subtype.val : ↥(complUnion hg A) → _) ⁻¹' geodesicSet hg E)
    let J : Set ℂ := Subtype.val '' J_sub
    have hJΩ : J ⊆ Ω := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
    have hJ_jordan : TauCeti.IsJordanCurve J := by
      obtain ⟨eE⟩ := (geodesicSet_isEssential hg E).1
      let e₁ : ↥(geodesicSet hg E) ≃ₜ
          ↥((Subtype.val : ↥(complUnion hg A) → _) ⁻¹' geodesicSet hg E) :=
        ⟨⟨fun x ↦ ⟨⟨x.1, hE_sub_UA x.2⟩, x.2⟩, fun y ↦ ⟨y.1.1, y.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, by fun_prop, by fun_prop⟩
      let e₂ : ↥J_sub ≃ₜ ↥J :=
        ⟨⟨fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩, fun y ↦ ⟨⟨y.1, hJΩ y.2⟩, by
            obtain ⟨z, hz, hzy⟩ := y.2
            have : (⟨y.1, hJΩ y.2⟩ : ↥Ω) = z := Subtype.ext hzy.symm
            rwa [this]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, by fun_prop, by fun_prop⟩
      exact TauCeti.isJordanCurve_iff.mpr ⟨(((eE.trans e₁).trans (ψ.image _)).trans e₂).symm⟩
    have hcompl_img : Subtype.val '' (ψ '' ((Subtype.val : ↥(complUnion hg A) → _) ⁻¹'
        complUnion hg (insert E A))) = Ω \ J := by
      ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_sdiff, J, J_sub]
      constructor
      · rintro ⟨w, ⟨⟨x, hxA⟩, hxins, rfl⟩, rfl⟩
        refine ⟨(ψ ⟨x, hxA⟩).2, fun ⟨w', ⟨⟨x', hxA'⟩, hxE', hw'⟩, hz'⟩ ↦ ?_⟩
        have hw_sub : w' = ψ ⟨x, hxA⟩ := Subtype.ext hz'
        have hEq2 : x' = x := congrArg Subtype.val (ψ.injective (hw'.trans hw_sub))
        exact hxins (Set.mem_biUnion (Finset.mem_insert_self E A) (hEq2 ▸ hxE'))
      · rintro ⟨hzΩ, hzJ⟩
        set x := ψ.symm ⟨z, hzΩ⟩
        have hx_ins : x.1 ∈ complUnion hg (insert E A) := by
          intro hmem
          obtain ⟨F, hFins, hxF⟩ := Set.mem_iUnion₂.mp hmem
          rcases Finset.mem_insert.mp hFins with rfl | hFA
          · exact hzJ ⟨⟨z, hzΩ⟩, ⟨x, hxF, ψ.apply_symm_apply ⟨z, hzΩ⟩⟩, rfl⟩
          · exact x.2 (Set.mem_biUnion hFA hxF)
        exact ⟨⟨z, hzΩ⟩, ⟨x, hx_ins, ψ.apply_symm_apply ⟨z, hzΩ⟩⟩, rfl⟩
    have hsub_ins : complUnion hg (insert E A) ⊆ complUnion hg A :=
      Set.compl_subset_compl.mpr (Set.biUnion_subset_biUnion_left (Finset.subset_insert E A))
    have hpre_conn : IsConnected ((Subtype.val : ↥(complUnion hg A) → _) ⁻¹'
        complUnion hg (insert E A)) :=
      ⟨let ⟨x, hx⟩ := hconn_ins.nonempty; ⟨⟨x, hsub_ins hx⟩, hx⟩, by
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
          Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsub_ins]
        exact hconn_ins.isPreconnected⟩
    exact not_isConnected_sdiff_jordanCurve_of_isOpen
      (OnePoint.invChart.isOpen_image_of_subset_source (isOpen_handleComplDisks g) hdom_sub)
      hJ_jordan hJΩ (hcompl_img ▸ (hpre_conn.image ψ ψ.continuous.continuousOn).image
        Subtype.val continuous_subtype_val.continuousOn)
  have : Finite (CompType hg P₀.1) := finite_compType hg P₀.2.1
  have hT₀_conn := (isConnected_complUnion_iff_graphConn hg P₀.2.1 hAP₀).mp hUA_conn
  have hT₀_min : ∀ E ∈ P₀.1 \ A,
      ¬ GraphConn (collarEnd hg P₀.2.1 true) (collarEnd hg P₀.2.1 false) ((P₀.1 \ A).erase E) := by
    intro E hE hgc
    have hsdiff : (P₀.1 \ A).erase E = P₀.1 \ insert E A := by
      ext x; simp [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
    rw [hsdiff] at hgc
    exact hmax E hE ((isConnected_complUnion_iff_graphConn hg P₀.2.1
      (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hE).1, hAP₀⟩)).mpr hgc)
  have hT₀_card := spanning_tree_card_of_minimal hT₀_conn hT₀_min
  refine ⟨P₀, ?_⟩
  simp only [cutRank]
  have h1 := Finset.card_sdiff_of_subset hAP₀
  have h2 := Finset.card_le_card hAP₀
  omega

private lemma cutRank_eq_genus {g : ℕ} (hg : 2 ≤ g)
    (P : PantsDecomposition (HyperbolicSurface g hg)) :
    cutRank hg P.1 = g := by
  obtain ⟨P₀, hP₀⟩ := exists_pantsDecomposition_cutRank_eq hg
  obtain ⟨w⟩ := (connected_pantsGraph_hyperbolicSurface hg).preconnected P P₀
  have hwalk : ∀ {A B : PantsDecomposition (HyperbolicSurface g hg)},
      (pantsGraph (HyperbolicSurface g hg)).Walk A B → cutRank hg A.1 = cutRank hg B.1 := by
    intro A B w'
    induction w' with
    | nil => rfl
    | cons hadj _ ih => exact (cutRank_eq_of_pantsGraph_adj hg hadj).trans ih
  exact (hwalk w).trans hP₀

private lemma cutSystem_reachable_of_subset_pants {g : ℕ} (hg : 2 ≤ g)
    (P : PantsDecomposition (HyperbolicSurface g hg))
    {C₁ C₂ : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    (hC₁P : C₁ ⊆ P.1) (hC₂P : C₂ ⊆ P.1)
    (h₁ : IsCutSystem hg C₁) (h₂ : IsCutSystem hg C₂) :
    Relation.ReflTransGen (CutSystemAdj hg) C₁ C₂ := by
  classical
  have : Finite (CompType hg P.1) := finite_compType hg P.2.1
  have hrank : cutRank hg P.1 = g := cutRank_eq_genus hg P
  have hpairP := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg P.1).mp P.2.1
  have hpath := compl_spanning_tree_swap_reachable (graphConn_self hg P.2.1)
    hC₁P hC₂P ((isConnected_complUnion_iff_graphConn hg P.2.1 hC₁P).mp h₁.2.2)
    (h₁.1.trans hrank.symm) ((isConnected_complUnion_iff_graphConn hg P.2.1 hC₂P).mp h₂.2.2)
    (h₂.1.trans hrank.symm)
  clear hC₁P hC₂P h₁ h₂
  induction hpath with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨hAP, hBP, hAgc, hAc, hBgc, hBc, α, hαA, β, hβB, her⟩ := hstep
    exact ih.tail ⟨⟨hAc.trans hrank, fun x hx y hy hxy ↦ hpairP x (hAP hx) y (hAP hy) hxy,
        (isConnected_complUnion_iff_graphConn hg P.2.1 hAP).mpr hAgc⟩,
      ⟨hBc.trans hrank, fun x hx y hy hxy ↦ hpairP x (hBP hx) y (hBP hy) hxy,
        (isConnected_complUnion_iff_graphConn hg P.2.1 hBP).mpr hBgc⟩,
      α, hαA, β, hβB, her⟩

/-- **Connectivity of the cut-system graph**: on any closed hyperbolic surface
`HyperbolicSurface g hg` (`2 ≤ g`), any two cut systems `C₁, C₂` are connected by a finite
sequence of single-curve swaps (`CutSystemAdj hg`). -/
theorem cutSystem_reachable {g : ℕ} (hg : 2 ≤ g)
    {C₁ C₂ : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    (h₁ : IsCutSystem hg C₁) (h₂ : IsCutSystem hg C₂) :
    Relation.ReflTransGen (CutSystemAdj hg) C₁ C₂ := by
  obtain ⟨P₁, hC₁P₁⟩ := exists_pantsDecomposition_superset hg
    ((isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg C₁).mpr h₁.2.1)
  obtain ⟨P₂, hC₂P₂⟩ := exists_pantsDecomposition_superset hg
    ((isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg C₂).mpr h₂.2.1)
  obtain ⟨w⟩ := (connected_pantsGraph_hyperbolicSurface hg).preconnected P₁ P₂
  suffices ∀ {P Q : PantsDecomposition (HyperbolicSurface g hg)},
      (pantsGraph (HyperbolicSurface g hg)).Walk P Q →
      ∀ {A B : Finset (EssentialCurveClass (HyperbolicSurface g hg))},
        A ⊆ P.1 → B ⊆ Q.1 → IsCutSystem hg A → IsCutSystem hg B →
        Relation.ReflTransGen (CutSystemAdj hg) A B from
    this w hC₁P₁ hC₂P₂ h₁ h₂
  intro P Q w
  induction w with
  | nil => intro A B hAP hBP hA hB; exact cutSystem_reachable_of_subset_pants hg _ hAP hBP hA hB
  | @cons P R Q hadj _ ih =>
    intro A B hAP hBQ hA hB
    rcases exists_cut_transfer_of_pantsGraph_adj hg hadj (cutRank_eq_genus hg P) with
        ⟨C_P, hCP, C_R, hCR, hadjC⟩ | ⟨C, hCP, hCR, hC⟩
    · exact (cutSystem_reachable_of_subset_pants hg P hAP hCP hA hadjC.1).trans
        (Relation.ReflTransGen.head hadjC (ih hCR hBQ hadjC.2.1 hB))
    · exact (cutSystem_reachable_of_subset_pants hg P hAP hCP hA hC).trans (ih hCR hBQ hC hB)

/-- Every non-separating essential curve class on `HyperbolicSurface g hg` (`2 ≤ g`) belongs to
some cut system. -/
theorem exists_cutSystem_mem_of_isNonSeparatingCurve {g : ℕ} (hg : 2 ≤ g)
    {γ : EssentialCurveClass (HyperbolicSurface g hg)} (hγ : IsNonSeparatingCurve hg γ) :
    ∃ C : Finset (EssentialCurveClass (HyperbolicSurface g hg)), IsCutSystem hg C ∧ γ ∈ C := by
  classical
  have hγ_disj : IsDisjointCurveSystem ({γ} : Finset _) := by
    rw [isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet]
    intro α hα β hβ hne
    rw [Finset.mem_singleton.mp hα, Finset.mem_singleton.mp hβ] at hne
    exact absurd rfl hne
  obtain ⟨P, hγP_sub⟩ := exists_pantsDecomposition_superset hg hγ_disj
  have hγP : γ ∈ P.1 := hγP_sub (Finset.mem_singleton_self γ)
  have hconn_sing : IsConnected (complUnion hg ({γ} : Finset _)) := by
    change IsConnected (⋃ E ∈ ({γ} : Finset _), geodesicSet hg E)ᶜ
    simpa only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left] using
      (isNonSeparatingCurve_def hg γ).mp hγ
  have hgc : GraphConn (collarEnd hg P.2.1 true) (collarEnd hg P.2.1 false) (P.1 \ {γ}) :=
    (isConnected_complUnion_iff_graphConn hg P.2.1 hγP_sub).mp hconn_sing
  have : Finite (CompType hg P.1) := finite_compType hg P.2.1
  obtain ⟨T, hTsub, hTconn, hTcard⟩ := exists_spanning_tree_subset hgc
  have hTP : T ⊆ P.1 := hTsub.trans Finset.sdiff_subset
  have hγ_not_T : γ ∉ T := fun h ↦
    (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_singleton_self γ)
  have hpairP := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg P.1).mp P.2.1
  refine ⟨P.1 \ T, ⟨?_, ?_, ?_⟩, Finset.mem_sdiff.mpr ⟨hγP, hγ_not_T⟩⟩
  · rw [Finset.card_sdiff_of_subset hTP, hTcard]
    exact (cutRank_def hg P.1).symm.trans (cutRank_eq_genus hg P)
  · exact fun α hα β hβ hne ↦
      hpairP α (Finset.sdiff_subset hα) β (Finset.sdiff_subset hβ) hne
  · change IsConnected (complUnion hg (P.1 \ T))
    rw [isConnected_complUnion_iff_graphConn hg P.2.1 Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self hTP]
    exact hTconn

end GlobalConnectivity

end TopologicalSpace
