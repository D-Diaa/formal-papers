/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceBlowup
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.StrongSubsurfaceHierarchy
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceHierarchy

/-!
# Masur–Minsky–Bowditch Curve Graph Tight Geodesics and Tree-Product Embeddings

This module bridges the canonical topological curve graph `TopologicalSpace.curveGraph`
($\mathcal{C}(X)$ on ambient-isotopy classes of essential simple closed curves) with the
tight-geodesic subsurface curve graph and Bestvina–Bromberg–Fujiwara blowup hierarchy:

1. **Curve-graph and blowup utilities (under standard Lean axioms)**:
   - Homeomorphism invariance `PaperLib.Homeomorph.isSubsurfaceCurveGraph_curveGraph_iff`.
   - Countable combinatorial trees are subsurface curve graphs
     (`PaperLib.SimpleGraph.IsTree.isSubsurfaceCurveGraph`).
   - Hyperbolic model extraction from any BBF subsurface blowup
     (`PaperLib.Group.AdmitsBBFSubsurfaceBlowup.exists_isHyperbolic_models`).
2. **Masur–Minsky–Bowditch curve-graph tight-geodesic theorem (derived corollary)**:
   - `PaperLib.TopologicalSpace.isSubsurfaceCurveGraph_curveGraph`: for every closed orientable
     surface `X` of genus `g ≥ 2`, `curveGraph X` is a countable tight-geodesic subsurface curve
     graph, derived via
     `PaperLib.TopologicalSpace.nonempty_nonperipheralCurveGraphIsoCurveGraph_of_closed` and
     `PaperLib.TopologicalSpace.isSubsurfaceCurveGraph_nonperipheralCurveGraph` from the unified
     strong BBF–Masur–Minsky–Bowditch subsurface blowup `megatheorem`
     `PaperLib.Group.exists_strongBBFSubsurfaceBlowup_of_highComplexityOrBoundary`.
3. **Masur–Minsky–Bowditch & Bell–Fujiwara–Buyalo curve-graph corollaries**:
   - Countability of `EssentialCurveClass X`, connectivity, Bowditch tight geodesics, Rips
     hyperbolicity, Gromov hyperbolicity, positive-rank qualitative and quantitative
     metric-tree-product embeddings, ambient-distance transfer, uniform finite-family
     embeddings, and specialization to `frontier (TauCeti.handlebody g)`.
4. **Mapping class group BBF blowup corollaries**:
   - Countability of `RelMappingClassGroup`, generator-independent simultaneous tree-product
     embeddings, and closed genus `g ≥ 2` and `frontier (TauCeti.handlebody g)` specializations.
5. **Base-case witnesses and hypothesis-sharpness counterexamples (under standard Lean axioms)**:
   - Countable star graph `starGraph (0 : ℕ)` and integer threshold graph
     `thresholdGraph (fun a b : ℤ ↦ (a - b).natAbs) 1` as unconditional subsurface curve graphs.
   - Sharpness counterexamples showing `curveGraph X` fails `IsSubsurfaceCurveGraph` for any
     simply connected space, the two-sphere $S^2$ ($g = 0$), and the discrete space `Fin 2`, and
     that the meridian and longitude on the two-torus $T^2$ ($g = 1$) are not adjacent in
     `curveGraph (Circle × Circle)`.

## Main results

- `PaperLib.Homeomorph.isSubsurfaceCurveGraph_curveGraph_iff`,
  `PaperLib.SimpleGraph.IsTree.isSubsurfaceCurveGraph`,
  `PaperLib.Group.AdmitsBBFSubsurfaceBlowup.exists_isHyperbolic_models`
- `PaperLib.TopologicalSpace.isSubsurfaceCurveGraph_curveGraph`
- `PaperLib.TopologicalSpace.countable_essentialCurveClass_of_two_le_genus`,
  `PaperLib.TopologicalSpace.connected_curveGraph_of_two_le_genus`,
  `PaperLib.TopologicalSpace.hasTightGeodesics_curveGraph_of_two_le_genus`,
  `PaperLib.TopologicalSpace.isRipsHyperbolic_curveGraph_of_two_le_genus`,
  `PaperLib.TopologicalSpace.isGromovHyperbolic_curveGraph_of_two_le_genus`,
  `PaperLib.TopologicalSpace.exists_admitsTreeProductEmbedding_curveGraph_of_two_le_genus`,
  `PaperLib.TopologicalSpace.exists_admitsTreeProductEmbeddingWith_curveGraph_of_two_le_genus`,
  `PaperLib.TopologicalSpace.exists_admitsTreeProductEmbedding_curveGraph_of_dist_eq`,
  `PaperLib.TopologicalSpace.exists_uniform_curveGraph_treeProduct_of_finite`,
  `PaperLib.TopologicalSpace.isSubsurfaceCurveGraph_curveGraph_frontier_handlebody`,
  `PaperLib.TopologicalSpace.exists_admitsTreeProductEmbedding_curveGraph_frontier_handlebody`
- `PaperLib.Group.countable_relMappingClassGroup_of_isOrientableSurfaceOfType`,
  `PaperLib.Group.exists_simultaneous_treeProduct_relMappingClassGroup_of_finite_gen`,
  `PaperLib.Group.fg_relMappingClassGroup_closed_of_two_le_genus`,
  `PaperLib.Group.exists_admitsBBFSubsurfaceBlowup_closed_of_two_le_genus`,
  `PaperLib.Group.exists_simultaneous_treeProduct_closed_of_two_le_genus`,
  `PaperLib.Group.fg_relMappingClassGroup_frontier_handlebody_of_two_le_genus`,
  `PaperLib.Group.exists_admitsBBFSubsurfaceBlowup_frontier_handlebody_of_two_le_genus`
- `PaperLib.SimpleGraph.isSubsurfaceCurveGraph_starGraph_nat`,
  `PaperLib.SimpleGraph.isSubsurfaceCurveGraph_thresholdGraph_int_natAbs_one`,
  `PaperLib.TopologicalSpace.not_isSubsurfaceCurveGraph_curveGraph_of_simplyConnectedSpace`,
  `PaperLib.TopologicalSpace.not_isSubsurfaceCurveGraph_curveGraph_sphere_two`,
  `PaperLib.TopologicalSpace.not_isSubsurfaceCurveGraph_curveGraph_fin_two`,
  `PaperLib.TopologicalSpace.not_adj_curveGraph_torusMeridian_torusLongitude`

## References

- H. A. Masur and Y. N. Minsky, *Geometry of the complex of curves. I. Hyperbolicity*,
  *Invent. Math.* 138(1) (1999), 103–149, Theorem 1.1, doi:10.1007/s002220050343.
- H. A. Masur and Y. N. Minsky, *Geometry of the complex of curves. II. Hierarchical structure*,
  *Geom. Funct. Anal.* 10(4) (2000), 902–974, Section 4, doi:10.1007/PL00001643.
- B. H. Bowditch, *Tight geodesics in the curve complex*, *Invent. Math.* 171(2) (2008),
  281–300, Theorem 1.2, doi:10.1007/s00222-007-0081-y.
- M. Bestvina, K. Bromberg, and K. Fujiwara, *Constructing group actions on quasi-trees and
  applications to mapping class groups*, *Publ. Math. Inst. Hautes Études Sci.* 122 (2015),
  1–64, doi:10.1007/s10240-014-0067-4.
-/

public section

open _root_.TopologicalSpace _root_.SimpleGraph _root_.Group

namespace PaperLib

/-! ### 1. Curve Graph & BBF Blowup Utilities (Standard Lean Axioms) -/

namespace Homeomorph

/-- Homeomorphisms preserve `SimpleGraph.IsSubsurfaceCurveGraph` on curve graphs. -/
theorem isSubsurfaceCurveGraph_curveGraph_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (curveGraph X).IsSubsurfaceCurveGraph ↔ (curveGraph Y).IsSubsurfaceCurveGraph :=
  (curveGraphCongrIso e).isSubsurfaceCurveGraph_iff

end Homeomorph

namespace SimpleGraph

/-- Every combinatorial tree on a countable vertex type is a tight-geodesic subsurface curve
graph. -/
theorem IsTree.isSubsurfaceCurveGraph {V : Type*} [Countable V] {Γ : SimpleGraph V}
    (hT : Γ.IsTree) : Γ.IsSubsurfaceCurveGraph :=
  ⟨inferInstance, hT.hasTightGeodesics⟩

end SimpleGraph

namespace Group

/-- Unpacking any Bestvina–Bromberg–Fujiwara subsurface blowup yields a finite family of
countable, Rips-hyperbolic, and Gromov-hyperbolic model graphs. -/
theorem AdmitsBBFSubsurfaceBlowup.exists_isHyperbolic_models.{u} {G : Type u} [Group G]
    {S : Set G} (hAdmits : AdmitsBBFSubsurfaceBlowup.{u} S) :
    ∃ (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
      (instFinA : Fintype A) (I : A → Type u) (X : ∀ a, I a → Type u)
      (instX : ∀ a i, MetricSpace (X a i)) (π : ∀ a (i : I a), I a → Set (X a i))
      (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
      (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
      (Φ : G → ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
      (hBlowup : @IsBBFSubsurfaceBlowup.{u} G _ M V A instFinA I X instX S Γ π θ K L L₀ C₀ μ
        pieceEmb Φ),
      Finite M ∧
        (∀ m : M, Countable (V m)) ∧
        (∀ m : M, (Γ m).IsRipsHyperbolic) ∧
        (∀ m : M, @Metric.IsGromovHyperbolic (V m)
          (hBlowup.isSubsurfaceCurveGraph m).connected.metricSpace.toPseudoMetricSpace) := by
  obtain ⟨M, V, Γ, A, instFinA, I, X, instX, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ,
    hBlowup⟩ := hAdmits
  exact ⟨M, V, Γ, A, instFinA, I, X, instX, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ, hBlowup,
    hBlowup.finite_model,
    fun m ↦ (hBlowup.isSubsurfaceCurveGraph m).countable,
    fun m ↦ (hBlowup.isSubsurfaceCurveGraph m).isRipsHyperbolic,
    fun m ↦ (hBlowup.isSubsurfaceCurveGraph m).isGromovHyperbolic⟩

end Group

/-! ### 2. Masur–Minsky–Bowditch Curve Graph Tight Geodesics (Derived Corollary) -/

namespace TopologicalSpace

/-- **Masur–Minsky–Bowditch Curve Graph Tight-Geodesic Theorem** (Masur–Minsky 1999, *Invent.
Math.* 138(1), 103–149, Theorem 1.1; Masur–Minsky 2000, *Geom. Funct. Anal.* 10(4), 902–974,
Section 4; Bowditch 2008, *Invent. Math.* 171(2) (2008), 281–300, Theorem 1.2): for every closed
orientable surface `X` of genus `g ≥ 2`, the curve graph `curveGraph X` on ambient-isotopy classes
of essential simple closed curves is a countable tight-geodesic subsurface curve graph
(`SimpleGraph.IsSubsurfaceCurveGraph`), derived from the unified strong BBF–Masur–Minsky–Bowditch
subsurface blowup theorem
(`PaperLib.Group.exists_strongBBFSubsurfaceBlowup_of_highComplexityOrBoundary`) via the
closed-surface isomorphism `nonperipheralCurveGraph X ≃g curveGraph X`. -/
@[megatheorem_corollary]
theorem isSubsurfaceCurveGraph_curveGraph.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    (curveGraph X).IsSubsurfaceCurveGraph := by
  obtain ⟨e⟩ := nonempty_nonperipheralCurveGraphIsoCurveGraph_of_closed hX
  exact e.isSubsurfaceCurveGraph_iff.mp
    (isSubsurfaceCurveGraph_nonperipheralCurveGraph.{u}
      (by rw [surfaceComplexity_def]; omega) hX)

/-! ### 3. Masur–Minsky–Bowditch & Bell–Fujiwara–Buyalo Curve Graph Corollaries -/

/-- For every closed orientable surface `X` of genus `g ≥ 2`, the set `EssentialCurveClass X` of
ambient-isotopy classes of essential simple closed curves is countable. -/
@[megatheorem_corollary]
theorem countable_essentialCurveClass_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    Countable (EssentialCurveClass X) :=
  (isSubsurfaceCurveGraph_curveGraph.{u} hg hX).countable

/-- For every closed orientable surface `X` of genus `g ≥ 2`, the curve graph `curveGraph X` is
connected. -/
@[megatheorem_corollary]
theorem connected_curveGraph_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    (curveGraph X).Connected :=
  (isSubsurfaceCurveGraph_curveGraph.{u} hg hX).connected

/-- For every closed orientable surface `X` of genus `g ≥ 2`, `curveGraph X` admits a Bowditch
tight-geodesic family. -/
@[megatheorem_corollary]
theorem hasTightGeodesics_curveGraph_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    (curveGraph X).HasTightGeodesics :=
  (isSubsurfaceCurveGraph_curveGraph.{u} hg hX).hasTightGeodesics

/-- **Masur–Minsky Hyperbolicity (Rips form)**: for every closed orientable surface `X` of genus
`g ≥ 2`, the curve graph `curveGraph X` is Rips hyperbolic. -/
@[megatheorem_corollary]
theorem isRipsHyperbolic_curveGraph_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    (curveGraph X).IsRipsHyperbolic :=
  (isSubsurfaceCurveGraph_curveGraph.{u} hg hX).isRipsHyperbolic

/-- **Masur–Minsky Hyperbolicity (Gromov form)**: for every closed orientable surface `X` of genus
`g ≥ 2`, the shortest-walk metric space on `curveGraph X` is Gromov hyperbolic. -/
@[megatheorem_corollary]
theorem isGromovHyperbolic_curveGraph_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    @Metric.IsGromovHyperbolic (EssentialCurveClass X)
      (connected_curveGraph_of_two_le_genus.{u} hg hX).metricSpace.toPseudoMetricSpace :=
  (isSubsurfaceCurveGraph_curveGraph.{u} hg hX).isGromovHyperbolic

/-- **Bell–Fujiwara–Buyalo Curve-Graph Embedding**: for every closed orientable surface `X` of
genus `g ≥ 2`, the curve graph `curveGraph X` quasi-isometrically embeds into a positive-rank
finite $\ell^\infty$ product of metric trees. -/
@[megatheorem_corollary]
theorem exists_admitsTreeProductEmbedding_curveGraph_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{u} m (EssentialCurveClass X)
        (connected_curveGraph_of_two_le_genus.{u} hg hX).metricSpace.toPseudoMetricSpace :=
  (isSubsurfaceCurveGraph_curveGraph.{u} hg hX).exists_admitsTreeProductEmbedding

/-- Quantitative Bell–Fujiwara–Buyalo curve-graph embedding: for every closed orientable surface
`X` of genus `g ≥ 2`, there exist `m > 0`, `L ≥ 1`, and `C ≥ 0` such that `curveGraph X`
`(L, C)`-quasi-isometrically embeds into a rank-`m` product of metric trees. -/
@[megatheorem_corollary]
theorem exists_admitsTreeProductEmbeddingWith_curveGraph_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    ∃ (m : ℕ) (L C : ℝ), 0 < m ∧ 1 ≤ L ∧ 0 ≤ C ∧
      @Metric.AdmitsTreeProductEmbeddingWith.{u} m L C (EssentialCurveClass X)
        (connected_curveGraph_of_two_le_genus.{u} hg hX).metricSpace.toPseudoMetricSpace := by
  have : Countable (EssentialCurveClass X) :=
    countable_essentialCurveClass_of_two_le_genus.{u} hg hX
  exact (hasTightGeodesics_curveGraph_of_two_le_genus.{u} hg hX
    ).exists_admitsTreeProductEmbeddingWith

/-- Ambient-pseudometric Bell–Fujiwara–Buyalo curve-graph embedding: if `EssentialCurveClass X`
carries any `PseudoMetricSpace` whose distance agrees with `(curveGraph X).dist` on a closed
orientable surface `X` of genus `g ≥ 2`, then it quasi-isometrically embeds into a positive-rank
finite product of metric trees. -/
@[megatheorem_corollary]
theorem exists_admitsTreeProductEmbedding_curveGraph_of_dist_eq.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X)
    [PseudoMetricSpace (EssentialCurveClass X)]
    (hdist : ∀ α β : EssentialCurveClass X, dist α β = ((curveGraph X).dist α β : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ Metric.AdmitsTreeProductEmbedding.{u} m (EssentialCurveClass X) := by
  have hconn := connected_curveGraph_of_two_le_genus.{u} hg hX
  have hqi : @Metric.IsQuasiIsometricEmbedding (EssentialCurveClass X) (EssentialCurveClass X)
      inferInstance hconn.metricSpace.toPseudoMetricSpace 1 0 id :=
    @Isometry.isQuasiIsometricEmbedding (EssentialCurveClass X) (EssentialCurveClass X)
      inferInstance hconn.metricSpace.toPseudoMetricSpace id
      (@Isometry.of_dist_eq (EssentialCurveClass X) (EssentialCurveClass X)
        inferInstance hconn.metricSpace.toPseudoMetricSpace id fun α β ↦ by
        rw [_root_.SimpleGraph.Connected.metricSpace_dist_eq, hdist]; rfl)
  have : Countable (EssentialCurveClass X) :=
    countable_essentialCurveClass_of_two_le_genus.{u} hg hX
  exact (hasTightGeodesics_curveGraph_of_two_le_genus.{u} hg hX
    ).exists_admitsTreeProductEmbedding_of_isQuasiIsometricEmbedding hqi

/-- Uniform finite-family curve-graph embedding: for any finite family `(X i)_{i : ι}` of closed
orientable surfaces of genera `g i ≥ 2`, there exist a single positive rank `l` and uniform
constants `L ≥ 1`, `C ≥ 0` such that every `curveGraph (X i)` `(L, C)`-quasi-isometrically embeds
into a rank-`l` product of metric trees. -/
@[megatheorem_corollary]
theorem exists_uniform_curveGraph_treeProduct_of_finite.{u, v}
    {ι : Type v} [Finite ι] {g : ι → ℕ} (hg : ∀ i, 2 ≤ g i)
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, IsOrientableSurfaceOfType (g i) 0 0 (X i)) :
    ∃ (l : ℕ) (L C : ℝ), 0 < l ∧ 1 ≤ L ∧ 0 ≤ C ∧
      ∀ i, @Metric.AdmitsTreeProductEmbeddingWith.{u} l L C (EssentialCurveClass (X i))
        (connected_curveGraph_of_two_le_genus.{u} (hg i) (hX i)
          ).metricSpace.toPseudoMetricSpace := by
  have : ∀ i, Countable (EssentialCurveClass (X i)) := fun i ↦
    countable_essentialCurveClass_of_two_le_genus.{u} (hg i) (hX i)
  exact _root_.SimpleGraph.exists_uniform_treeProduct_of_finite_hasTightGeodesics.{u, v}
    (fun i ↦ hasTightGeodesics_curveGraph_of_two_le_genus.{u} (hg i) (hX i))

/-- Concrete closed-surface specialization: for `g ≥ 2`, the curve graph of the standard genus-`g`
handlebody boundary `frontier (TauCeti.handlebody g)` is a subsurface curve graph. -/
@[megatheorem_corollary]
theorem isSubsurfaceCurveGraph_curveGraph_frontier_handlebody {g : ℕ} (hg : 2 ≤ g) :
    (curveGraph (frontier (TauCeti.handlebody g))).IsSubsurfaceCurveGraph :=
  isSubsurfaceCurveGraph_curveGraph.{0} hg (isOrientableSurfaceOfType_frontier_handlebody g)

/-- Concrete closed-surface specialization: for `g ≥ 2`, the curve graph of
`frontier (TauCeti.handlebody g)` quasi-isometrically embeds into a positive-rank finite product of
metric trees. -/
@[megatheorem_corollary]
theorem exists_admitsTreeProductEmbedding_curveGraph_frontier_handlebody {g : ℕ} (hg : 2 ≤ g) :
    ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{0} m
        (EssentialCurveClass (frontier (TauCeti.handlebody g)))
        (isSubsurfaceCurveGraph_curveGraph_frontier_handlebody hg
          ).connected.metricSpace.toPseudoMetricSpace :=
  (isSubsurfaceCurveGraph_curveGraph_frontier_handlebody hg).exists_admitsTreeProductEmbedding

end TopologicalSpace

/-! ### 4. Additional BBF Mapping Class Group Corollaries -/

namespace Group

private lemma two_le_surfaceComplexity_closed {g : ℕ} (hg : 2 ≤ g) :
    2 ≤ _root_.TopologicalSpace.surfaceComplexity g 0 0 :=
  (_root_.TopologicalSpace.two_le_surfaceComplexity_iff g 0 0).mpr (by omega)

/-- Countability of the relative mapping class group
`Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` for every connected
orientable surface `X` of type `(g, b, n)` with `ξ(g, b, n) ≥ 2`. -/
@[megatheorem_corollary]
theorem countable_relMappingClassGroup_of_isOrientableSurfaceOfType.{u}
    {g b n : ℕ} (hξ : 2 ≤ _root_.TopologicalSpace.surfaceComplexity g b n)
    {X : Type u} [TopologicalSpace X]
    (hX : _root_.TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    Countable (_root_.Homeomorph.RelMappingClassGroup X
      (_root_.TopologicalSpace.manifoldBoundary2 X)) :=
  have := fg_relMappingClassGroup_of_isOrientableSurfaceOfType.{u} hξ hX
  countable_of_fg

/-- Generator-independent simultaneous metric-tree-product embeddings: for every connected
orientable surface `X` of type `(g, b, n)` with `ξ(g, b, n) ≥ 2` and any finite generating set `S`
of `Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)`, `(Mod(X, ∂X), S)`
admits a BBF subsurface blowup whose model curve graphs and piece spaces simultaneously
`(L', C')`-embed into rank-`ℓ` metric-tree products. -/
@[megatheorem_corollary]
theorem exists_simultaneous_treeProduct_relMappingClassGroup_of_finite_gen.{u}
    {g b n : ℕ} (hξ : 2 ≤ _root_.TopologicalSpace.surfaceComplexity g b n)
    {X : Type u} [TopologicalSpace X]
    (hX : _root_.TopologicalSpace.IsOrientableSurfaceOfType g b n X)
    {S : Set (_root_.Homeomorph.RelMappingClassGroup X
      (_root_.TopologicalSpace.manifoldBoundary2 X))}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    ∃ (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
      (instFinA : Fintype A) (I : A → Type u) (Y : ∀ a, I a → Type u)
      (instY : ∀ a i, MetricSpace (Y a i)) (π : ∀ a (i : I a), I a → Set (Y a i))
      (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
      (pieceEmb : ∀ a (i : I a), Y a i → V (μ a i))
      (Φ : _root_.Homeomorph.RelMappingClassGroup X
        (_root_.TopologicalSpace.manifoldBoundary2 X) →
        ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
      (hBlowup : @IsBBFSubsurfaceBlowup.{u} _ _ M V A instFinA I Y instY S Γ π θ K L L₀ C₀ μ
        pieceEmb Φ) (ℓ : ℕ) (L' C' : ℝ),
      0 < ℓ ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
        (∀ m : M, @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (V m)
          (hBlowup.isSubsurfaceCurveGraph m).connected.metricSpace.toPseudoMetricSpace) ∧
        (∀ (a : A) (i : I a), @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (Y a i)
          (instY a i).toPseudoMetricSpace) :=
  (admitsBBFSubsurfaceBlowup_relMappingClassGroup_of_finite_gen.{u} hξ hX hS_fin hS
    ).exists_simultaneous_treeProduct

/-- Finite generation of `Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)`
for every closed orientable surface `X` of genus `g ≥ 2`. -/
@[megatheorem_corollary]
theorem fg_relMappingClassGroup_closed_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X]
    (hX : _root_.TopologicalSpace.IsOrientableSurfaceOfType g 0 0 X) :
    _root_.Group.FG (_root_.Homeomorph.RelMappingClassGroup X
      (_root_.TopologicalSpace.manifoldBoundary2 X)) :=
  fg_relMappingClassGroup_of_isOrientableSurfaceOfType.{u} (two_le_surfaceComplexity_closed hg) hX

/-- Existence of a finite generating set admitting a BBF subsurface blowup for the relative mapping
class group of every closed orientable surface `X` of genus `g ≥ 2`. -/
@[megatheorem_corollary]
theorem exists_admitsBBFSubsurfaceBlowup_closed_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X]
    (hX : _root_.TopologicalSpace.IsOrientableSurfaceOfType g 0 0 X) :
    ∃ S : Set (_root_.Homeomorph.RelMappingClassGroup X
      (_root_.TopologicalSpace.manifoldBoundary2 X)),
      AdmitsBBFSubsurfaceBlowup.{u} S :=
  exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup.{u} (two_le_surfaceComplexity_closed hg) hX

/-- Simultaneous metric-tree-product blowup for the relative mapping class group of every closed
orientable surface `X` of genus `g ≥ 2`. -/
@[megatheorem_corollary]
theorem exists_simultaneous_treeProduct_closed_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X]
    (hX : _root_.TopologicalSpace.IsOrientableSurfaceOfType g 0 0 X) :
    ∃ (S : Set (_root_.Homeomorph.RelMappingClassGroup X
      (_root_.TopologicalSpace.manifoldBoundary2 X)))
      (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
      (instFinA : Fintype A) (I : A → Type u) (Y : ∀ a, I a → Type u)
      (instY : ∀ a i, MetricSpace (Y a i)) (π : ∀ a (i : I a), I a → Set (Y a i))
      (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
      (pieceEmb : ∀ a (i : I a), Y a i → V (μ a i))
      (Φ : _root_.Homeomorph.RelMappingClassGroup X
        (_root_.TopologicalSpace.manifoldBoundary2 X) →
        ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
      (hBlowup : @IsBBFSubsurfaceBlowup.{u} _ _ M V A instFinA I Y instY S Γ π θ K L L₀ C₀ μ
        pieceEmb Φ) (ℓ : ℕ) (L' C' : ℝ),
      0 < ℓ ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
        (∀ m : M, @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (V m)
          (hBlowup.isSubsurfaceCurveGraph m).connected.metricSpace.toPseudoMetricSpace) ∧
        (∀ (a : A) (i : I a), @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (Y a i)
          (instY a i).toPseudoMetricSpace) :=
  exists_simultaneous_treeProduct_relMappingClassGroup.{u} (two_le_surfaceComplexity_closed hg) hX

/-- Concrete specialization: for `g ≥ 2`, the relative mapping class group of the standard
genus-`g` handlebody boundary `frontier (TauCeti.handlebody g)` is finitely generated. -/
@[megatheorem_corollary]
theorem fg_relMappingClassGroup_frontier_handlebody_of_two_le_genus {g : ℕ} (hg : 2 ≤ g) :
    _root_.Group.FG (_root_.Homeomorph.RelMappingClassGroup (frontier (TauCeti.handlebody g))
      (_root_.TopologicalSpace.manifoldBoundary2 (frontier (TauCeti.handlebody g)))) :=
  fg_relMappingClassGroup_closed_of_two_le_genus.{0} hg
    (_root_.TopologicalSpace.isOrientableSurfaceOfType_frontier_handlebody g)

/-- Concrete specialization: for `g ≥ 2`, the relative mapping class group of
`frontier (TauCeti.handlebody g)` admits a finite generating set with a BBF subsurface blowup. -/
@[megatheorem_corollary]
theorem exists_admitsBBFSubsurfaceBlowup_frontier_handlebody_of_two_le_genus {g : ℕ}
    (hg : 2 ≤ g) :
    ∃ S : Set (_root_.Homeomorph.RelMappingClassGroup (frontier (TauCeti.handlebody g))
      (_root_.TopologicalSpace.manifoldBoundary2 (frontier (TauCeti.handlebody g)))),
      AdmitsBBFSubsurfaceBlowup.{0} S :=
  exists_admitsBBFSubsurfaceBlowup_closed_of_two_le_genus.{0} hg
    (_root_.TopologicalSpace.isOrientableSurfaceOfType_frontier_handlebody g)

end Group

/-! ### 5. Base-Case Witnesses and Hypothesis-Sharpness Counterexamples (Standard Lean Axioms) -/

namespace SimpleGraph

/-- Base-case (under standard Lean axioms) witness: the locally infinite countable star graph
`starGraph (0 : ℕ)` is a tight-geodesic subsurface curve graph. -/
theorem isSubsurfaceCurveGraph_starGraph_nat :
    (starGraph (0 : ℕ)).IsSubsurfaceCurveGraph :=
  IsTree.isSubsurfaceCurveGraph (isTree_starGraph (0 : ℕ))

/-- Base-case (under standard Lean axioms) witness: the unit-threshold integer graph
`thresholdGraph (fun a b : ℤ ↦ (a - b).natAbs) 1` is a tight-geodesic subsurface curve graph. -/
theorem isSubsurfaceCurveGraph_thresholdGraph_int_natAbs_one :
    (thresholdGraph (fun a b : ℤ ↦ (a - b).natAbs) 1).IsSubsurfaceCurveGraph :=
  IsTree.isSubsurfaceCurveGraph isTree_thresholdGraph_int_natAbs_one

end SimpleGraph

namespace TopologicalSpace

/-- Non-degenerate joint-hypothesis witness (under standard Lean axioms): for every universe `u`,
`ULift.{u} (frontier (TauCeti.handlebody 2))` is an infinite closed connected orientable surface of
topological type `(2, 0, 0)`, witnessing that all hypotheses of `isSubsurfaceCurveGraph_curveGraph`
are jointly satisfiable on a non-degenerate carrier. -/
private theorem exists_closedOrientableSurface_two_le_genus_witness.{u} :
    ∃ (g : ℕ) (X : Type u) (_ : TopologicalSpace X),
      2 ≤ g ∧ IsOrientableSurfaceOfType g 0 0 X ∧ Infinite X :=
  ⟨2, ULift.{u} (frontier (TauCeti.handlebody 2)), inferInstance, le_rfl,
    isOrientableSurfaceOfType_ulift_frontier_handlebody.{u} 2,
    have : Infinite (frontier (TauCeti.handlebody 2)) := infinite_frontier_handlebody 2
    inferInstance⟩

example : ∃ (g : ℕ) (X : Type 0) (_ : TopologicalSpace X),
    2 ≤ g ∧ IsOrientableSurfaceOfType g 0 0 X ∧ Infinite X ∧
      (curveGraph X).IsSubsurfaceCurveGraph :=
  let ⟨g, X, inst, hg, hX, hInf⟩ := exists_closedOrientableSurface_two_le_genus_witness.{0}
  ⟨g, X, inst, hg, hX, hInf, isSubsurfaceCurveGraph_curveGraph.{0} hg hX⟩

/-- Hypothesis-sharpness counterexample: on any simply connected space `X`, `EssentialCurveClass X`
is empty, so `curveGraph X` fails connectivity and hence is not a subsurface curve graph. -/
theorem not_isSubsurfaceCurveGraph_curveGraph_of_simplyConnectedSpace {X : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace X] :
    ¬ (curveGraph X).IsSubsurfaceCurveGraph := fun h ↦
  isEmpty_essentialCurveClass_of_simplyConnectedSpace.false h.connected.nonempty.some

/-- Genus-$0$ sharpness counterexample: on the unit two-sphere $S^2$, `curveGraph S²` is empty and
therefore not a subsurface curve graph, demonstrating sharpness of `2 ≤ g`. -/
theorem not_isSubsurfaceCurveGraph_curveGraph_sphere_two :
    ¬ (curveGraph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).IsSubsurfaceCurveGraph :=
  fun h ↦ isEmpty_essentialCurveClass_sphere_two.false h.connected.nonempty.some

/-- Surface-type sharpness counterexample: the discrete `[Nontrivial]` space `Fin 2` contains no
simple closed curve (every subset has cardinality at most `2` whereas `Circle` contains at least
three distinct points `1`, `-1`, `I`), so `curveGraph (Fin 2)` is empty and not a subsurface curve
graph. -/
theorem not_isSubsurfaceCurveGraph_curveGraph_fin_two :
    ¬ (curveGraph (Fin 2)).IsSubsurfaceCurveGraph := by
  intro h
  obtain ⟨C, ⟨⟨φ⟩, -⟩, -⟩ := EssentialCurveClass.mk_surjective h.connected.nonempty.some
  let f : Fin 3 → Circle := fun i ↦ match i with
    | 0 => 1
    | 1 => -1
    | 2 => ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hval := congrArg (fun z : Circle ↦ (z : ℂ)) hij
    fin_cases i <;> fin_cases j <;> simp [f, Complex.ext_iff] at hval ⊢ <;> norm_num at hval
  have hle := Fintype.card_le_of_injective (fun i ↦ (φ (f i)).1)
    (Subtype.val_injective.comp (φ.injective.comp hf))
  simp at hle

/-- Genus-$1$ sharpness counterexample: on the two-torus `Circle × Circle`, the meridian and
longitude have geometric intersection number `1 ≠ 0` and are therefore not adjacent in
`curveGraph (Circle × Circle)`, reflecting why the disjointness curve graph degenerates at
`g = 1`. -/
theorem not_adj_curveGraph_torusMeridian_torusLongitude :
    ¬ (curveGraph (Circle × Circle)).Adj torusMeridianClass torusLongitudeClass := by
  rw [curveGraph_adj, geomIntersectionNum_torusMeridian_torusLongitude]
  exact fun h ↦ one_ne_zero h.2

end TopologicalSpace

end PaperLib
