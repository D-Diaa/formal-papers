/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Hyperbolic.CurveGraph

/-!
# Legacy Compatibility Shim for `PaperLib.GroupTheory.Hyperbolic.CurveGraph`

This legacy module preserves the pre-migration declaration names from
`PaperLib.GroupTheory.HyperbolicProjectionHierarchy.CurveGraph` by forwarding directly to the
canonical module `PaperLib.GroupTheory.Hyperbolic.CurveGraph` (paired 1-to-1).

## Main declarations

- `Homeomorph.isSubsurfaceCurveGraph_curveGraph_iff`,
  `SimpleGraph.IsTree.isSubsurfaceCurveGraph`,
  `Group.AdmitsBBFSubsurfaceBlowup.exists_isHyperbolic_models`
- `TopologicalSpace.isSubsurfaceCurveGraph_curveGraph`
- All Masur–Minsky–Bowditch, Bell–Fujiwara–Buyalo, mapping class group blowup, base-case witness,
  and sharpness declarations forwarded from `PaperLib.GroupTheory.Hyperbolic.CurveGraph`.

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

namespace Homeomorph

/-- Homeomorphisms preserve `SimpleGraph.IsSubsurfaceCurveGraph` on curve graphs. -/
theorem isSubsurfaceCurveGraph_curveGraph_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (TopologicalSpace.curveGraph X).IsSubsurfaceCurveGraph ↔
      (TopologicalSpace.curveGraph Y).IsSubsurfaceCurveGraph :=
  PaperLib.Homeomorph.isSubsurfaceCurveGraph_curveGraph_iff e

end Homeomorph

namespace SimpleGraph

/-- Every combinatorial tree on a countable vertex type is a tight-geodesic subsurface curve
graph. -/
theorem IsTree.isSubsurfaceCurveGraph {V : Type*} [Countable V] {Γ : SimpleGraph V}
    (hT : Γ.IsTree) : Γ.IsSubsurfaceCurveGraph :=
  PaperLib.SimpleGraph.IsTree.isSubsurfaceCurveGraph hT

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
          (hBlowup.isSubsurfaceCurveGraph m).connected.metricSpace.toPseudoMetricSpace) :=
  PaperLib.Group.AdmitsBBFSubsurfaceBlowup.exists_isHyperbolic_models.{u} hAdmits

end Group

namespace TopologicalSpace

/-- Forwarder to `PaperLib.TopologicalSpace.isSubsurfaceCurveGraph_curveGraph`. -/
@[megatheorem_corollary]
theorem isSubsurfaceCurveGraph_curveGraph.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    (curveGraph X).IsSubsurfaceCurveGraph :=
  PaperLib.TopologicalSpace.isSubsurfaceCurveGraph_curveGraph.{u} hg hX

/-- For every closed orientable surface `X` of genus `g ≥ 2`, the set `EssentialCurveClass X` of
ambient-isotopy classes of essential simple closed curves is countable. -/
@[megatheorem_corollary]
theorem countable_essentialCurveClass_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    Countable (EssentialCurveClass X) :=
  PaperLib.TopologicalSpace.countable_essentialCurveClass_of_two_le_genus.{u} hg hX

/-- For every closed orientable surface `X` of genus `g ≥ 2`, the curve graph `curveGraph X` is
connected. -/
@[megatheorem_corollary]
theorem connected_curveGraph_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    (curveGraph X).Connected :=
  PaperLib.TopologicalSpace.connected_curveGraph_of_two_le_genus.{u} hg hX

/-- For every closed orientable surface `X` of genus `g ≥ 2`, `curveGraph X` admits a Bowditch
tight-geodesic family. -/
@[megatheorem_corollary]
theorem hasTightGeodesics_curveGraph_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    (curveGraph X).HasTightGeodesics :=
  PaperLib.TopologicalSpace.hasTightGeodesics_curveGraph_of_two_le_genus.{u} hg hX

/-- **Masur–Minsky Hyperbolicity (Rips form)**: for every closed orientable surface `X` of genus
`g ≥ 2`, the curve graph `curveGraph X` is Rips hyperbolic. -/
@[megatheorem_corollary]
theorem isRipsHyperbolic_curveGraph_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    (curveGraph X).IsRipsHyperbolic :=
  PaperLib.TopologicalSpace.isRipsHyperbolic_curveGraph_of_two_le_genus.{u} hg hX

/-- **Masur–Minsky Hyperbolicity (Gromov form)**: for every closed orientable surface `X` of genus
`g ≥ 2`, the shortest-walk metric space on `curveGraph X` is Gromov hyperbolic. -/
@[megatheorem_corollary]
theorem isGromovHyperbolic_curveGraph_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    @Metric.IsGromovHyperbolic (EssentialCurveClass X)
      (connected_curveGraph_of_two_le_genus.{u} hg hX).metricSpace.toPseudoMetricSpace :=
  PaperLib.TopologicalSpace.isGromovHyperbolic_curveGraph_of_two_le_genus.{u} hg hX

/-- **Bell–Fujiwara–Buyalo Curve-Graph Embedding**: for every closed orientable surface `X` of
genus `g ≥ 2`, the curve graph `curveGraph X` quasi-isometrically embeds into a positive-rank
finite $\ell^\infty$ product of metric trees. -/
@[megatheorem_corollary]
theorem exists_admitsTreeProductEmbedding_curveGraph_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{u} m (EssentialCurveClass X)
        (connected_curveGraph_of_two_le_genus.{u} hg hX).metricSpace.toPseudoMetricSpace :=
  PaperLib.TopologicalSpace.exists_admitsTreeProductEmbedding_curveGraph_of_two_le_genus.{u} hg hX

/-- Quantitative Bell–Fujiwara–Buyalo curve-graph embedding: for every closed orientable surface
`X` of genus `g ≥ 2`, there exist `m > 0`, `L ≥ 1`, and `C ≥ 0` such that `curveGraph X`
`(L, C)`-quasi-isometrically embeds into a rank-`m` product of metric trees. -/
@[megatheorem_corollary]
theorem exists_admitsTreeProductEmbeddingWith_curveGraph_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    ∃ (m : ℕ) (L C : ℝ), 0 < m ∧ 1 ≤ L ∧ 0 ≤ C ∧
      @Metric.AdmitsTreeProductEmbeddingWith.{u} m L C (EssentialCurveClass X)
        (connected_curveGraph_of_two_le_genus.{u} hg hX).metricSpace.toPseudoMetricSpace :=
  PaperLib.TopologicalSpace.exists_admitsTreeProductEmbeddingWith_curveGraph_of_two_le_genus.{u}
    hg hX

/-- Ambient-pseudometric Bell–Fujiwara–Buyalo curve-graph embedding: if `EssentialCurveClass X`
carries any `PseudoMetricSpace` whose distance agrees with `(curveGraph X).dist` on a closed
orientable surface `X` of genus `g ≥ 2`, then it quasi-isometrically embeds into a positive-rank
finite product of metric trees. -/
@[megatheorem_corollary]
theorem exists_admitsTreeProductEmbedding_curveGraph_of_dist_eq.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X)
    [PseudoMetricSpace (EssentialCurveClass X)]
    (hdist : ∀ α β : EssentialCurveClass X, dist α β = ((curveGraph X).dist α β : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ Metric.AdmitsTreeProductEmbedding.{u} m (EssentialCurveClass X) :=
  PaperLib.TopologicalSpace.exists_admitsTreeProductEmbedding_curveGraph_of_dist_eq.{u}
    hg hX hdist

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
          ).metricSpace.toPseudoMetricSpace :=
  PaperLib.TopologicalSpace.exists_uniform_curveGraph_treeProduct_of_finite.{u, v} hg hX

/-- Concrete closed-surface specialization: for `g ≥ 2`, the curve graph of the standard genus-`g`
handlebody boundary `frontier (TauCeti.handlebody g)` is a subsurface curve graph. -/
@[megatheorem_corollary]
theorem isSubsurfaceCurveGraph_curveGraph_frontier_handlebody {g : ℕ} (hg : 2 ≤ g) :
    (curveGraph (frontier (TauCeti.handlebody g))).IsSubsurfaceCurveGraph :=
  PaperLib.TopologicalSpace.isSubsurfaceCurveGraph_curveGraph_frontier_handlebody hg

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
  PaperLib.TopologicalSpace.exists_admitsTreeProductEmbedding_curveGraph_frontier_handlebody hg

end TopologicalSpace

namespace Group

/-- Countability of the relative mapping class group
`Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` for every connected
orientable surface `X` of type `(g, b, n)` with `ξ(g, b, n) ≥ 2`. -/
@[megatheorem_corollary]
theorem countable_relMappingClassGroup_of_isOrientableSurfaceOfType.{u}
    {g b n : ℕ} (hξ : 2 ≤ TopologicalSpace.surfaceComplexity g b n)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    Countable (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) :=
  PaperLib.Group.countable_relMappingClassGroup_of_isOrientableSurfaceOfType.{u} hξ hX

/-- Generator-independent simultaneous metric-tree-product embeddings for `Mod(X, ∂X)`. -/
@[megatheorem_corollary]
theorem exists_simultaneous_treeProduct_relMappingClassGroup_of_finite_gen.{u}
    {g b n : ℕ} (hξ : 2 ≤ TopologicalSpace.surfaceComplexity g b n)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X)
    {S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X))}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    ∃ (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
      (instFinA : Fintype A) (I : A → Type u) (Y : ∀ a, I a → Type u)
      (instY : ∀ a i, MetricSpace (Y a i)) (π : ∀ a (i : I a), I a → Set (Y a i))
      (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
      (pieceEmb : ∀ a (i : I a), Y a i → V (μ a i))
      (Φ : Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X) →
        ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
      (hBlowup : @IsBBFSubsurfaceBlowup.{u} _ _ M V A instFinA I Y instY S Γ π θ K L L₀ C₀ μ
        pieceEmb Φ) (ℓ : ℕ) (L' C' : ℝ),
      0 < ℓ ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
        (∀ m : M, @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (V m)
          (hBlowup.isSubsurfaceCurveGraph m).connected.metricSpace.toPseudoMetricSpace) ∧
        (∀ (a : A) (i : I a), @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (Y a i)
          (instY a i).toPseudoMetricSpace) :=
  PaperLib.Group.exists_simultaneous_treeProduct_relMappingClassGroup_of_finite_gen.{u}
    hξ hX hS_fin hS

/-- Finite generation of `Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)`
for every closed orientable surface `X` of genus `g ≥ 2`. -/
@[megatheorem_corollary]
theorem fg_relMappingClassGroup_closed_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 0 X) :
    Group.FG (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) :=
  PaperLib.Group.fg_relMappingClassGroup_closed_of_two_le_genus.{u} hg hX

/-- Existence of a finite generating set admitting a BBF subsurface blowup for the relative mapping
class group of every closed orientable surface `X` of genus `g ≥ 2`. -/
@[megatheorem_corollary]
theorem exists_admitsBBFSubsurfaceBlowup_closed_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 0 X) :
    ∃ S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)),
      AdmitsBBFSubsurfaceBlowup.{u} S :=
  PaperLib.Group.exists_admitsBBFSubsurfaceBlowup_closed_of_two_le_genus.{u} hg hX

/-- Simultaneous metric-tree-product blowup for the relative mapping class group of every closed
orientable surface `X` of genus `g ≥ 2`. -/
@[megatheorem_corollary]
theorem exists_simultaneous_treeProduct_closed_of_two_le_genus.{u} {g : ℕ} (hg : 2 ≤ g)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 0 X) :
    ∃ (S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)))
      (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
      (instFinA : Fintype A) (I : A → Type u) (Y : ∀ a, I a → Type u)
      (instY : ∀ a i, MetricSpace (Y a i)) (π : ∀ a (i : I a), I a → Set (Y a i))
      (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
      (pieceEmb : ∀ a (i : I a), Y a i → V (μ a i))
      (Φ : Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X) →
        ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
      (hBlowup : @IsBBFSubsurfaceBlowup.{u} _ _ M V A instFinA I Y instY S Γ π θ K L L₀ C₀ μ
        pieceEmb Φ) (ℓ : ℕ) (L' C' : ℝ),
      0 < ℓ ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
        (∀ m : M, @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (V m)
          (hBlowup.isSubsurfaceCurveGraph m).connected.metricSpace.toPseudoMetricSpace) ∧
        (∀ (a : A) (i : I a), @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (Y a i)
          (instY a i).toPseudoMetricSpace) :=
  PaperLib.Group.exists_simultaneous_treeProduct_closed_of_two_le_genus.{u} hg hX

/-- Concrete specialization: for `g ≥ 2`, the relative mapping class group of the standard
genus-`g` handlebody boundary `frontier (TauCeti.handlebody g)` is finitely generated. -/
@[megatheorem_corollary]
theorem fg_relMappingClassGroup_frontier_handlebody_of_two_le_genus {g : ℕ} (hg : 2 ≤ g) :
    Group.FG (Homeomorph.RelMappingClassGroup (frontier (TauCeti.handlebody g))
      (TopologicalSpace.manifoldBoundary2 (frontier (TauCeti.handlebody g)))) :=
  PaperLib.Group.fg_relMappingClassGroup_frontier_handlebody_of_two_le_genus hg

/-- Concrete specialization: for `g ≥ 2`, the relative mapping class group of
`frontier (TauCeti.handlebody g)` admits a finite generating set with a BBF subsurface blowup. -/
@[megatheorem_corollary]
theorem exists_admitsBBFSubsurfaceBlowup_frontier_handlebody_of_two_le_genus {g : ℕ}
    (hg : 2 ≤ g) :
    ∃ S : Set (Homeomorph.RelMappingClassGroup (frontier (TauCeti.handlebody g))
      (TopologicalSpace.manifoldBoundary2 (frontier (TauCeti.handlebody g)))),
      AdmitsBBFSubsurfaceBlowup.{0} S :=
  PaperLib.Group.exists_admitsBBFSubsurfaceBlowup_frontier_handlebody_of_two_le_genus hg

end Group

namespace SimpleGraph

/-- Base-case witness (under standard Lean axioms): the locally infinite countable star graph
`starGraph (0 : ℕ)` is a tight-geodesic subsurface curve graph. -/
theorem isSubsurfaceCurveGraph_starGraph_nat :
    (starGraph (0 : ℕ)).IsSubsurfaceCurveGraph :=
  PaperLib.SimpleGraph.isSubsurfaceCurveGraph_starGraph_nat

/-- Base-case witness (under standard Lean axioms): the unit-threshold integer graph
`thresholdGraph (fun a b : ℤ ↦ (a - b).natAbs) 1` is a tight-geodesic subsurface curve graph. -/
theorem isSubsurfaceCurveGraph_thresholdGraph_int_natAbs_one :
    (thresholdGraph (fun a b : ℤ ↦ (a - b).natAbs) 1).IsSubsurfaceCurveGraph :=
  PaperLib.SimpleGraph.isSubsurfaceCurveGraph_thresholdGraph_int_natAbs_one

end SimpleGraph

namespace TopologicalSpace

/-- Hypothesis-sharpness counterexample: on any simply connected space `X`, `EssentialCurveClass X`
is empty, so `curveGraph X` fails connectivity and hence is not a subsurface curve graph. -/
theorem not_isSubsurfaceCurveGraph_curveGraph_of_simplyConnectedSpace {X : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace X] :
    ¬ (curveGraph X).IsSubsurfaceCurveGraph :=
  PaperLib.TopologicalSpace.not_isSubsurfaceCurveGraph_curveGraph_of_simplyConnectedSpace

/-- Genus-$0$ sharpness counterexample: on the unit two-sphere $S^2$, `curveGraph S²` is empty and
therefore not a subsurface curve graph, demonstrating sharpness of `2 ≤ g`. -/
theorem not_isSubsurfaceCurveGraph_curveGraph_sphere_two :
    ¬ (curveGraph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).IsSubsurfaceCurveGraph :=
  PaperLib.TopologicalSpace.not_isSubsurfaceCurveGraph_curveGraph_sphere_two

/-- Surface-type sharpness counterexample: the discrete `[Nontrivial]` space `Fin 2` contains no
simple closed curve, so `curveGraph (Fin 2)` is empty and not a subsurface curve graph. -/
theorem not_isSubsurfaceCurveGraph_curveGraph_fin_two :
    ¬ (curveGraph (Fin 2)).IsSubsurfaceCurveGraph :=
  PaperLib.TopologicalSpace.not_isSubsurfaceCurveGraph_curveGraph_fin_two

/-- Genus-$1$ sharpness counterexample: on the two-torus `Circle × Circle`, the meridian and
longitude have geometric intersection number `1 ≠ 0` and are therefore not adjacent in
`curveGraph (Circle × Circle)`. -/
theorem not_adj_curveGraph_torusMeridian_torusLongitude :
    ¬ (curveGraph (Circle × Circle)).Adj torusMeridianClass torusLongitudeClass :=
  PaperLib.TopologicalSpace.not_adj_curveGraph_torusMeridian_torusLongitude

end TopologicalSpace
