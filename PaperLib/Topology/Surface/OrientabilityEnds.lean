module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Metrizable.Basic
public import PaperLib.Topology.Compactification.EndSpace
public import PaperLib.Topology.Surface.Basic
public import PaperLib.Topology.Surface.NoncompactClassification
public import PaperLib.Topology.SurfaceMappingClass.MoebiusObstruction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Metrizable.Urysohn
import PaperLib.AlgebraicTopology.Singular.SimplicialVolume
import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
import PaperLib.Topology.SurfaceMappingClass.PolygonModels
import PaperLib.Topology.SurfaceMappingClass.PolygonMoebius
import PaperLib.Topology.SurfaceMappingClass.PolygonNormalization
import PaperLib.Topology.SurfaceMappingClass.PolygonQuotientModel
import PaperLib.Topology.SurfaceMappingClass.RadoTriangulation
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleDescentDegree
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import TauCeti.Topology.Circle.AddCircle

/-!
# Orientability, Planarity, and Nested End Spaces of Topological Surfaces

This module develops intrinsic topological orientability (absence of embedded open Möbius bands),
planarity (topological embeddability into the unit $2$-sphere), and the nested closed end subspaces
$E''(S) \subseteq E'(S) \subseteq E(S)$ of non-orientable and non-planar Freudenthal ends on
topological $2$-manifolds without boundary, together with their invariance under arbitrary
homeomorphisms. All proofs compile under standard Lean axioms.

## Main declarations

* `PaperLib.IsTopologicalSurface.metrizableSpace`, `PaperLib.IsTopologicalSurface.separableSpace`,
  `PaperLib.IsTopologicalSurface.sigmaCompactSpace`,
  `PaperLib.IsTopologicalSurface.chartedSpacePlane`,
  `PaperLib.IsTopologicalSurface.isTopologicalSurface_connectedComponent`: point-set metrizability,
  separability, $\sigma$-compactness, canonical `ChartedSpace (ℝ × ℝ)` atlas, and connected
  component permanence for topological surfaces.
* `PaperLib.IsOrientableSurface`, `PaperLib.IsPlanarSurface`, `PaperLib.isOrientableSurface_def`,
  `PaperLib.isOrientableSurface_iff`, `PaperLib.isPlanarSurface_def`,
  `PaperLib.isPlanarSurface_iff`: intrinsic orientability (no topological embedding of the open
  Möbius strip) and planarity (topological embeddability into the $2$-sphere).
* `PaperLib.IsOrientableSurface.homeomorph_iff`, `PaperLib.IsOrientableSurface.of_embedding`,
  `PaperLib.IsOrientableSurface.of_homologicalOrientation`,
  `PaperLib.IsOrientableSurface.iff_homologicalOrientation_of_compact`,
  `PaperLib.IsOrientableSurface.compl_finite_iff`,
  `PaperLib.IsPlanarSurface.homeomorph_iff`, `PaperLib.IsPlanarSurface.of_embedding`,
  `PaperLib.IsPlanarSurface.isOrientableSurface`: homeomorphism invariance, embedding heredity,
  invariance-of-domain implication from homological orientation, equivalence with homological
  orientation on closed connected surfaces, invariance under removing a finite subset, and
  planarity implies orientability.
* `PaperLib.IsPlanarEnd`, `PaperLib.IsOrientableEnd`, `PaperLib.planarEndSet`,
  `PaperLib.nonPlanarEndSet`, `PaperLib.orientableEndSet`, `PaperLib.nonOrientableEndSet`,
  `PaperLib.isOpen_planarEndSet`, `PaperLib.isClosed_nonPlanarEndSet`,
  `PaperLib.isCompact_nonPlanarEndSet`, `PaperLib.isOpen_orientableEndSet`,
  `PaperLib.isClosed_nonOrientableEndSet`, `PaperLib.isCompact_nonOrientableEndSet`,
  `PaperLib.nonOrientableEndSet_subset_nonPlanarEndSet`,
  `PaperLib.Homeomorph.image_nonPlanarEndSet_eq`,
  `PaperLib.Homeomorph.image_nonOrientableEndSet_eq`: nested Freudenthal end subspaces
  $E''(S) \subseteq E'(S) \subseteq E(S)$, their openness/closedness/compactness, and
  homeomorphism invariance.
* `PaperLib.isPlanarSurface_onePoint_complex`, `PaperLib.isPlanarSurface_real_prod_real`,
  `PaperLib.not_isOrientableSurface_openMoebius`, `PaperLib.not_isPlanarSurface_openMoebius`:
  concrete planar and non-orientable surface witnesses.

## References

* Béla von Kerékjártó, *Vorlesungen über Topologie*, Springer, Berlin, 1923.
* John M. Lee, *Introduction to Topological Manifolds*, 2nd ed., Springer, New York, 2011.
* Ian Richards, *On the Classification of Noncompact Surfaces*, Trans. Amer. Math. Soc. 106
  (1963), 259–269.
-/

public section

open CategoryTheory Metric Set Topology TopologicalSpace

universe u v

namespace PaperLib

/-! ### 1. Point-Set Consequences and Canonical Plane Atlas -/

section SurfaceBasics

variable (S : Type*) [TopologicalSpace S] [_root_.IsTopologicalSurface S]

/-- Every topological surface is metrizable (by Urysohn's metrization theorem, since it is
regular, Hausdorff, and second-countable). -/
theorem IsTopologicalSurface.metrizableSpace : TopologicalSpace.MetrizableSpace S := by
  have : RegularSpace S := _root_.IsTopologicalSurface.regularSpace S
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable S

/-- Every topological surface is separable (as a second-countable space). -/
theorem IsTopologicalSurface.separableSpace : TopologicalSpace.SeparableSpace S :=
  inferInstance

/-- Every topological surface is $\sigma$-compact (as a locally compact second-countable space). -/
theorem IsTopologicalSurface.sigmaCompactSpace : SigmaCompactSpace S :=
  inferInstance

/-- Canonical `ChartedSpace (ℝ × ℝ)` atlas on a topological surface, obtained by selecting one
plane chart around every point. -/
@[instance_reducible]
noncomputable def IsTopologicalSurface.chartedSpacePlane : ChartedSpace (ℝ × ℝ) S where
  atlas := Set.range fun x : S ↦
    (_root_.IsTopologicalSurface.exists_openPartialHomeomorph x).choose
  chartAt x := (_root_.IsTopologicalSurface.exists_openPartialHomeomorph x).choose
  mem_chart_source x := (_root_.IsTopologicalSurface.exists_openPartialHomeomorph x).choose_spec
  chart_mem_atlas x := ⟨x, rfl⟩

variable {S}

/-- Every connected component of a topological surface is itself a topological surface. -/
theorem IsTopologicalSurface.isTopologicalSurface_connectedComponent (x : S) :
    _root_.IsTopologicalSurface (connectedComponent x) :=
  (_root_.IsTopologicalSurface.isOpen_connectedComponent x).isTopologicalSurface

end SurfaceBasics

/-! ### 2. Intrinsic Orientability and Planarity -/

section IntrinsicOrientabilityPlanarity

/-- A topological space `U` is *orientable* if there exists no topological embedding of the open
Möbius strip `Homeomorph.MappingClassGroup.OpenMoebius` into `U`. -/
def IsOrientableSurface (U : Type*) [TopologicalSpace U] : Prop :=
  ¬ ∃ j : Homeomorph.MappingClassGroup.OpenMoebius → U, Topology.IsEmbedding j

/-- Definitional unfolding of `IsOrientableSurface`. -/
theorem isOrientableSurface_def (U : Type*) [TopologicalSpace U] :
    IsOrientableSurface U =
      (¬ ∃ j : Homeomorph.MappingClassGroup.OpenMoebius → U, Topology.IsEmbedding j) := by
  rfl

/-- Equivalent universal characterization of `IsOrientableSurface`. -/
@[grind =]
theorem isOrientableSurface_iff (U : Type*) [TopologicalSpace U] :
    IsOrientableSurface U ↔
      ∀ j : Homeomorph.MappingClassGroup.OpenMoebius → U, ¬ Topology.IsEmbedding j := by
  rw [isOrientableSurface_def]
  push Not
  rfl

/-- A topological space `U` is *planar* if there exists a topological embedding of `U` into the unit
$2$-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
def IsPlanarSurface (U : Type*) [TopologicalSpace U] : Prop :=
  ∃ f : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Topology.IsEmbedding f

/-- Definitional unfolding of `IsPlanarSurface`. -/
theorem isPlanarSurface_def (U : Type*) [TopologicalSpace U] :
    IsPlanarSurface U =
      (∃ f : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Topology.IsEmbedding f) := by
  rfl

/-- Characterization of `IsPlanarSurface`. -/
@[grind =]
theorem isPlanarSurface_iff (U : Type*) [TopologicalSpace U] :
    IsPlanarSurface U ↔
      ∃ f : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Topology.IsEmbedding f :=
  Iff.rfl

/-- Intrinsic orientability is hereditary under topological embeddings `W ↪ U`. -/
theorem IsOrientableSurface.of_embedding {W U : Type*} [TopologicalSpace W] [TopologicalSpace U]
    (hU : IsOrientableSurface U) {f : W → U} (hf : Topology.IsEmbedding f) :
    IsOrientableSurface W :=
  fun ⟨j, hj⟩ ↦ hU ⟨f ∘ j, hf.comp hj⟩

/-- Intrinsic orientability is invariant under homeomorphisms. -/
theorem IsOrientableSurface.homeomorph_iff {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (e : U ≃ₜ V) : IsOrientableSurface U ↔ IsOrientableSurface V :=
  ⟨fun hU ↦ hU.of_embedding e.symm.isEmbedding, fun hV ↦ hV.of_embedding e.isEmbedding⟩

/-- Intrinsic planarity is hereditary under topological embeddings `W ↪ U`. -/
theorem IsPlanarSurface.of_embedding {W U : Type*} [TopologicalSpace W] [TopologicalSpace U]
    (hU : IsPlanarSurface U) {f : W → U} (hf : Topology.IsEmbedding f) :
    IsPlanarSurface W := by
  obtain ⟨g, hg⟩ := hU
  exact ⟨g ∘ f, hg.comp hf⟩

/-- Intrinsic planarity is invariant under homeomorphisms. -/
theorem IsPlanarSurface.homeomorph_iff {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (e : U ≃ₜ V) : IsPlanarSurface U ↔ IsPlanarSurface V :=
  ⟨fun hU ↦ hU.of_embedding e.symm.isEmbedding, fun hV ↦ hV.of_embedding e.isEmbedding⟩

/-- Every Hausdorff $2$-manifold without boundary carrying a homological orientation over a
$2$-dimensional real normed space `E` is intrinsically orientable. -/
theorem IsOrientableSurface.of_homologicalOrientation {U E : Type} [TopologicalSpace U] [T2Space U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E U]
    (hE : Module.finrank ℝ E = 2) (o : TauCeti.HomologicalOrientation U E 2) :
    IsOrientableSurface U := by
  rintro ⟨j, hj⟩
  let _ : ChartedSpace (ℝ × ℝ) Homeomorph.MappingClassGroup.OpenMoebius :=
    Homeomorph.MappingClassGroup.chartedSpaceOpenMoebius
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
    simp [hE]
  have hj_open : Topology.IsOpenEmbedding j :=
    hj.continuous.isOpenEmbedding_of_injective hj.injective hdim
  exact
    Homeomorph.MappingClassGroup.not_nonempty_homologicalOrientation_of_isOpenEmbedding_openMoebius
      hE hj_open ⟨o⟩

/-- Congruence of `TauCeti.localHomologyRestriction` along an equality of ambient subsets. -/
private theorem localHomologyRestriction_congr {A : Type*} [Category A]
    [Limits.HasCoproducts.{0} A] [Abelian A] (R : A) {M : Type} [TopologicalSpace M]
    {S₁ S₂ : Set M} (hS : S₁ = S₂)
    {a b : M} (h1a : ({a} : Set M) ⊆ S₁) (h1b : ({b} : Set M) ⊆ S₁)
    (h2a : ({a} : Set M) ⊆ S₂) (h2b : ({b} : Set M) ⊆ S₂)
    (k : ℕ)
    (f : TauCeti.localHomology R ({a} : Set M) k ⟶ TauCeti.localHomology R ({b} : Set M) k)
    (h : TauCeti.localHomologyRestriction R h1a k ≫ f =
      TauCeti.localHomologyRestriction R h1b k) :
    TauCeti.localHomologyRestriction R h2a k ≫ f =
      TauCeti.localHomologyRestriction R h2b k := by
  subst hS
  exact h

/-- Local homology transport along paths in a manifold is independent of the choice of
equidimensional normed model space and charted-space atlas. -/
private theorem localHomologyTransport_eq_of_finrank_eq
    {A : Type*} [Category A] [Limits.HasCoproducts.{0} A] [Abelian A] (R : A)
    {M E F : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (csE : ChartedSpace E M) (csF : ChartedSpace F M)
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) (k : ℕ)
    {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    @TauCeti.localHomologyTransport _ _ _ _ R M _ F _ _ _ _ csF k x y f =
      @TauCeti.localHomologyTransport _ _ _ _ R M _ E _ _ _ _ csE k x y f := by
  obtain ⟨L⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hEF
  refine @TauCeti.eq_localHomologyTransport _ _ _ _ R M _ E _ _ _ _ csE k
    (fun {a b} g ↦ @TauCeti.localHomologyTransport _ _ _ _ R M _ F _ _ _ _ csF k a b g)
    (fun {a b c} g₁ g₂ ↦
      @TauCeti.localHomologyTransport_comp _ _ _ _ R M _ F _ _ _ _ csF k a b c g₁ g₂)
    (fun φ K hKconv hKcomp hKsub a b γ hγ ↦ ?_) x y f
  let ψ : OpenPartialHomeomorph M F := φ.transHomeomorph L.toHomeomorph
  have hK'conv : Convex ℝ (L '' K) := hKconv.linear_image L.toLinearMap
  have hK'comp : IsCompact (L '' K) := hKcomp.image L.continuous
  have hK'sub : L '' K ⊆ ψ.target := by
    rintro _ ⟨v, hv, rfl⟩
    change L.symm (L v) ∈ φ.target
    rw [L.symm_apply_apply]
    exact hKsub hv
  have hImg : ψ.symm '' (L '' K) = φ.symm '' K := by
    ext p
    simp only [mem_image, ψ, OpenPartialHomeomorph.transHomeomorph_symm_apply,
      Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, congrArg φ.symm (L.toHomeomorph.symm_apply_apply v).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨L v, ⟨v, hv, rfl⟩, congrArg φ.symm (L.toHomeomorph.symm_apply_apply v)⟩
  have hγ' : ∀ s : unitInterval, γ s ∈ ψ.symm '' (L '' K) := fun s ↦ hImg ▸ hγ s
  have htr := @TauCeti.localHomologyRestriction_comp_localHomologyTransport _ _ _ _
    R M _ F _ _ _ _ csF ψ (L '' K) hK'conv hK'comp hK'sub a b γ hγ' k
  exact localHomologyRestriction_congr R hImg _ _ _ _ k _ htr

/-- Change of normed model space and charted-space atlas for a homological orientation. -/
private noncomputable def homologicalOrientationChangeModel
    {M E F : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (csE : ChartedSpace E M) (csF : ChartedSpace F M)
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {d : ℕ}
    (o : @TauCeti.HomologicalOrientation M F _ _ _ _ _ csF d) :
    @TauCeti.HomologicalOrientation M E _ _ _ _ _ csE d where
  toFun := o.toFun
  localOrientationTransport_toFun' {x y} f := by
    have h1 := o.localOrientationTransport_toFun' f
    apply Subtype.ext
    rw [@TauCeti.coe_localOrientationTransport M E _ _ _ _ _ csE d x y f (o.toFun x.as)]
    rw [← localHomologyTransport_eq_of_finrank_eq _ csE csF hEF d f]
    rw [← @TauCeti.coe_localOrientationTransport M F _ _ _ _ _ csF d x y f (o.toFun x.as)]
    exact congrArg Subtype.val h1

/-- Transfer a homological orientation backwards along a homeomorphism between equidimensional
manifolds with arbitrary normed models and atlases. -/
private theorem nonempty_homologicalOrientation_of_homeomorph
    {U V E F : Type} [TopologicalSpace U] [T2Space U] [TopologicalSpace V] [T2Space V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [csE : ChartedSpace E U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [csF : ChartedSpace F V]
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) (e : U ≃ₜ V)
    (hV : Nonempty (TauCeti.HomologicalOrientation V F 2)) :
    Nonempty (TauCeti.HomologicalOrientation U E 2) := by
  obtain ⟨o⟩ := hV
  let csFU : ChartedSpace F U := e.symm.chartedSpace
  let oU : @TauCeti.HomologicalOrientation U F _ _ _ _ _ csFU 2 :=
    @TauCeti.HomologicalOrientation.comap U V F _ _ _ _ _ _ _ csFU csF 2 e o e.isOpenEmbedding
  exact ⟨homologicalOrientationChangeModel csE csFU hEF oU⟩

/-- Every manifold modeled on a real normed space is locally path-connected. -/
private theorem locallyPathConnectedSpace_of_chartedSpace
    {U E : Type*} [TopologicalSpace U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E U] :
    LocallyPathConnectedSpace U := by
  have hbasis : ∀ x : U, (𝓝 x).HasBasis
      (fun s : Set E ↦ s ∈ 𝓝 (chartAt E x x) ∧ IsPathConnected s ∧ s ⊆ (chartAt E x).target)
      (fun s ↦ (chartAt E x).symm '' s) := fun x ↦ by
    have hx : x ∈ (chartAt E x).source := mem_chart_source E x
    rw [← (chartAt E x).symm_map_nhds_eq hx]
    exact (pathConnected_subset_basis (chartAt E x).open_target ((chartAt E x).map_source hx)).map
      (chartAt E x).symm
  refine .of_bases hbasis ?_
  rintro x s ⟨-, hspc, hst⟩
  exact hspc.image' ((chartAt E x).continuousOn_symm.mono hst)

/-- On any compact connected Hausdorff $2$-manifold without boundary, intrinsic orientability is
equivalent to the existence of a homological orientation. -/
theorem IsOrientableSurface.iff_homologicalOrientation_of_compact
    {U E : Type} [TopologicalSpace U] [T2Space U] [CompactSpace U] [ConnectedSpace U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E U]
    (hE : Module.finrank ℝ E = 2) :
    IsOrientableSurface U ↔ Nonempty (TauCeti.HomologicalOrientation U E 2) := by
  refine ⟨fun hO ↦ ?_, fun ⟨o⟩ ↦ IsOrientableSurface.of_homologicalOrientation hE o⟩
  have : LocallyPathConnectedSpace U := locallyPathConnectedSpace_of_chartedSpace (E := E)
  have : PathConnectedSpace U := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨w, hw, ⟨ew⟩⟩ :=
    Homeomorph.MappingClassGroup.exists_surfaceWord_homeomorph_of_closed_surface (S := U) hE
  rcases Homeomorph.MappingClassGroup.polygonQuotient_normalForm hw with
    hS | ⟨g, hg, hG⟩ | ⟨k, hk, hK⟩
  · obtain ⟨hS⟩ := hS
    obtain ⟨hSph⟩ := Homeomorph.MappingClassGroup.polygonQuotient_sphereWord_homeomorph
    exact nonempty_homologicalOrientation_of_homeomorph (F := ℂ)
      (by rw [hE, Complex.finrank_real_complex]) ((ew.trans hS).trans hSph)
      ⟨TopologicalSpace.onePointOrientation⟩
  · obtain ⟨hG⟩ := hG
    by_cases hg1 : g = 1
    · subst hg1
      obtain ⟨hT⟩ := Homeomorph.MappingClassGroup.polygonQuotient_orientableWord_one_homeomorph
      let eT : U ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) :=
        ((ew.trans hG).trans hT).trans TauCeti.circleProdHomeomorphUnitAddTorus
      have : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
      open TauCeti in
      obtain ⟨csU, hOU⟩ :=
        HomologicalOrientation.exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos
          1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
      let _ : ChartedSpace (Fin 2 → ℝ) (Fin 2 → AddCircle (1 : ℝ)) := csU
      exact nonempty_homologicalOrientation_of_homeomorph (F := Fin 2 → ℝ)
        (by rw [hE, Module.finrank_fin_fun]) eT hOU
    · have hg2 : 2 ≤ g := by omega
      have : NeZero g := ⟨by omega⟩
      let eH := (ew.trans hG).trans
        (TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface hg2)
      exact nonempty_homologicalOrientation_of_homeomorph (F := ℂ)
        (by rw [hE, Complex.finrank_real_complex]) eH
        (TauCeti.UpperHalfPlane.nonempty_homologicalOrientation_hyperbolicSurface hg2)
  · exfalso
    obtain ⟨hK⟩ := hK
    obtain ⟨j, hj⟩ :=
      Homeomorph.MappingClassGroup.exists_isOpenEmbedding_openMoebius_crosscapWord hk
    exact hO ⟨(ew.trans hK).symm ∘ j, (ew.trans hK).symm.isEmbedding.comp hj.isEmbedding⟩

/-- Every planar topological space is intrinsically orientable. -/
theorem IsPlanarSurface.isOrientableSurface {U : Type*} [TopologicalSpace U]
    (hU : IsPlanarSurface U) : IsOrientableSurface U := by
  obtain ⟨f, hf⟩ := hU
  let e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  have hO : IsOrientableSurface (OnePoint ℂ) :=
    IsOrientableSurface.of_homologicalOrientation Complex.finrank_real_complex
      TopologicalSpace.onePointOrientation
  exact hO.of_embedding (e.symm.isEmbedding.comp hf)

private noncomputable def moebiusSquash (x : ℝ) : ℝ :=
  x / (1 + |x|)

private theorem continuous_moebiusSquash : Continuous moebiusSquash :=
  continuous_id.div (continuous_const.add continuous_abs) fun x ↦ by
    have : 0 ≤ |x| := abs_nonneg x
    linarith

private theorem abs_moebiusSquash_lt_one (x : ℝ) : |moebiusSquash x| < 1 := by
  have hpos : 0 < 1 + |x| := by linarith [abs_nonneg x]
  rw [moebiusSquash, abs_div, abs_of_pos hpos, div_lt_one hpos]
  linarith

private theorem moebiusSquash_zpow_neg_one (n : ℤ) (x : ℝ) :
    moebiusSquash ((-1 : ℝ) ^ n * x) = (-1 : ℝ) ^ n * moebiusSquash x := by
  simp only [moebiusSquash, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  ring

private noncomputable def moebiusUnsquash (u : ℝ) : ℝ :=
  u / (1 - |u|)

private theorem moebiusUnsquash_moebiusSquash (x : ℝ) :
    moebiusUnsquash (moebiusSquash x) = x := by
  have hpos : 0 < 1 + |x| := by linarith [abs_nonneg x]
  have habs : |moebiusSquash x| = |x| / (1 + |x|) := by
    rw [moebiusSquash, abs_div, abs_of_pos hpos]
  rw [moebiusUnsquash, habs, moebiusSquash]
  field_simp [hpos.ne']
  ring

private theorem moebiusSquash_moebiusUnsquash {u : ℝ} (hu : |u| < 1) :
    moebiusSquash (moebiusUnsquash u) = u := by
  have hpos : 0 < 1 - |u| := sub_pos.mpr hu
  have habs : |moebiusUnsquash u| = |u| / (1 - |u|) := by
    rw [moebiusUnsquash, abs_div, abs_of_pos hpos]
  rw [moebiusSquash, habs, moebiusUnsquash]
  field_simp [hpos.ne']
  ring

private theorem moebiusUnsquash_zpow_neg_one (n : ℤ) (u : ℝ) :
    moebiusUnsquash ((-1 : ℝ) ^ n * u) = (-1 : ℝ) ^ n * moebiusUnsquash u := by
  simp only [moebiusUnsquash, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  ring

private theorem zpow_homeomorphNeg_apply (n : ℤ) (x : ℝ) :
    ((Homeomorph.neg ℝ ^ n) x) = (-1 : ℝ) ^ n * x := by
  refine Int.induction_on
    (motive := fun k ↦ ∀ y, ((Homeomorph.neg ℝ ^ k) y) = (-1 : ℝ) ^ k * y)
    n (fun y ↦ by simp) (fun k ih y ↦ ?_) (fun k ih y ↦ ?_) x
  · rw [zpow_add_one, Homeomorph.mul_apply]
    change (Homeomorph.neg ℝ ^ (k : ℤ)) (-y) = _
    rw [ih (-y), zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
    ring
  · have hinv : ((Homeomorph.neg ℝ)⁻¹ : ℝ ≃ₜ ℝ) y = -y := by
      change (Homeomorph.neg ℝ).symm y = -y
      simp
    rw [zpow_sub_one, Homeomorph.mul_apply, hinv, ih (-y),
      zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
    norm_num
    ring

private theorem sin_pi_add_int_sub (t₀ : ℝ) (n : ℤ) (t : ℝ) :
    Real.sin (Real.pi * (t + (n : ℝ) - t₀)) = (-1 : ℝ) ^ n * Real.sin (Real.pi * (t - t₀)) := by
  have h : Real.pi * (t + (n : ℝ) - t₀) = Real.pi * (t - t₀) + (n : ℝ) * Real.pi := by ring
  rw [h, Real.sin_add_int_mul_pi]

private theorem moebiusDistCore_inv (t₀ δ : ℝ) (n : ℤ) (x t : ℝ) :
    |((Homeomorph.neg ℝ ^ n) x) - δ * Real.sin (Real.pi * (t + (n : ℝ) - t₀))| =
      |x - δ * Real.sin (Real.pi * (t - t₀))| := by
  rw [zpow_homeomorphNeg_apply, sin_pi_add_int_sub]
  have hfact : (-1 : ℝ) ^ n * x - δ * ((-1 : ℝ) ^ n * Real.sin (Real.pi * (t - t₀))) =
      (-1 : ℝ) ^ n * (x - δ * Real.sin (Real.pi * (t - t₀))) := by ring
  rw [hfact, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private noncomputable def moebiusDistCore (t₀ δ : ℝ) :
    Homeomorph.MappingClassGroup.OpenMoebius → ℝ :=
  TauCeti.MappingTorus.lift (Homeomorph.neg ℝ)
    (fun p ↦ |p.1 - δ * Real.sin (Real.pi * (p.2 - t₀))|) (moebiusDistCore_inv t₀ δ)

private theorem continuous_moebiusDistCore (t₀ δ : ℝ) : Continuous (moebiusDistCore t₀ δ) :=
  TauCeti.MappingTorus.continuous_lift (Homeomorph.neg ℝ) (moebiusDistCore_inv t₀ δ)
    (continuous_abs.comp (continuous_fst.sub
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul (continuous_snd.sub continuous_const))))))

private theorem moebiusDistCore_mk (t₀ δ x t : ℝ) :
    moebiusDistCore t₀ δ (TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) x t) =
      |x - δ * Real.sin (Real.pi * (t - t₀))| :=
  TauCeti.MappingTorus.lift_mk (Homeomorph.neg ℝ) _ _ x t

private theorem moebiusThinStrip_inv (t₀ δ ε : ℝ) (n : ℤ) (x t : ℝ) :
    TauCeti.MappingTorus.mk (Homeomorph.neg ℝ)
      (ε * moebiusSquash ((Homeomorph.neg ℝ ^ n) x) +
        δ * Real.sin (Real.pi * (t + (n : ℝ) - t₀))) (t + (n : ℝ)) =
    TauCeti.MappingTorus.mk (Homeomorph.neg ℝ)
      (ε * moebiusSquash x + δ * Real.sin (Real.pi * (t - t₀))) t := by
  rw [zpow_homeomorphNeg_apply, moebiusSquash_zpow_neg_one, sin_pi_add_int_sub]
  have hfact : ε * ((-1 : ℝ) ^ n * moebiusSquash x) +
      δ * ((-1 : ℝ) ^ n * Real.sin (Real.pi * (t - t₀))) =
      (Homeomorph.neg ℝ ^ n) (ε * moebiusSquash x + δ * Real.sin (Real.pi * (t - t₀))) := by
    rw [zpow_homeomorphNeg_apply]
    ring
  rw [hfact, TauCeti.MappingTorus.mk_vadd]

private noncomputable def moebiusThinStrip (t₀ δ ε : ℝ) :
    Homeomorph.MappingClassGroup.OpenMoebius → Homeomorph.MappingClassGroup.OpenMoebius :=
  TauCeti.MappingTorus.lift (Homeomorph.neg ℝ)
    (fun p ↦ TauCeti.MappingTorus.mk (Homeomorph.neg ℝ)
      (ε * moebiusSquash p.1 + δ * Real.sin (Real.pi * (p.2 - t₀))) p.2)
    (moebiusThinStrip_inv t₀ δ ε)

private theorem continuous_moebiusThinStrip (t₀ δ ε : ℝ) :
    Continuous (moebiusThinStrip t₀ δ ε) :=
  TauCeti.MappingTorus.continuous_lift (Homeomorph.neg ℝ) (moebiusThinStrip_inv t₀ δ ε)
    ((TauCeti.MappingTorus.continuous_mk (Homeomorph.neg ℝ)).comp
      (((continuous_const.mul (continuous_moebiusSquash.comp continuous_fst)).add
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul (continuous_snd.sub continuous_const))))).prodMk
        continuous_snd))

private theorem moebiusThinStrip_mk (t₀ δ ε x t : ℝ) :
    moebiusThinStrip t₀ δ ε (TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) x t) =
      TauCeti.MappingTorus.mk (Homeomorph.neg ℝ)
        (ε * moebiusSquash x + δ * Real.sin (Real.pi * (t - t₀))) t :=
  TauCeti.MappingTorus.lift_mk (Homeomorph.neg ℝ) _ _ x t

private theorem moebiusDistCore_thinStrip_lt (t₀ δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (z : Homeomorph.MappingClassGroup.OpenMoebius) :
    moebiusDistCore t₀ δ (moebiusThinStrip t₀ δ ε z) < ε := by
  obtain ⟨⟨x, t⟩, rfl⟩ := TauCeti.MappingTorus.mk_surjective (Homeomorph.neg ℝ) z
  rw [moebiusThinStrip_mk, moebiusDistCore_mk]
  have hsub : ε * moebiusSquash x + δ * Real.sin (Real.pi * (t - t₀)) -
      δ * Real.sin (Real.pi * (t - t₀)) = ε * moebiusSquash x := by ring
  rw [hsub, abs_mul, abs_of_pos hε]
  calc
    ε * |moebiusSquash x| < ε * 1 := mul_lt_mul_of_pos_left (abs_moebiusSquash_lt_one x) hε
    _ = ε := mul_one ε

private theorem moebiusThinStripInv_inv (t₀ δ ε : ℝ) (n : ℤ) (x t : ℝ) :
    TauCeti.MappingTorus.mk (Homeomorph.neg ℝ)
      (moebiusUnsquash (((Homeomorph.neg ℝ ^ n) x -
        δ * Real.sin (Real.pi * (t + (n : ℝ) - t₀))) / ε)) (t + (n : ℝ)) =
    TauCeti.MappingTorus.mk (Homeomorph.neg ℝ)
      (moebiusUnsquash ((x - δ * Real.sin (Real.pi * (t - t₀))) / ε)) t := by
  rw [zpow_homeomorphNeg_apply, sin_pi_add_int_sub]
  have hfact : ((-1 : ℝ) ^ n * x - δ * ((-1 : ℝ) ^ n * Real.sin (Real.pi * (t - t₀)))) / ε =
      (-1 : ℝ) ^ n * ((x - δ * Real.sin (Real.pi * (t - t₀))) / ε) := by ring
  rw [hfact, moebiusUnsquash_zpow_neg_one, ← zpow_homeomorphNeg_apply,
    TauCeti.MappingTorus.mk_vadd]

private noncomputable def moebiusThinStripInv (t₀ δ ε : ℝ) :
    Homeomorph.MappingClassGroup.OpenMoebius → Homeomorph.MappingClassGroup.OpenMoebius :=
  TauCeti.MappingTorus.lift (Homeomorph.neg ℝ)
    (fun p ↦ TauCeti.MappingTorus.mk (Homeomorph.neg ℝ)
      (moebiusUnsquash ((p.1 - δ * Real.sin (Real.pi * (p.2 - t₀))) / ε)) p.2)
    (moebiusThinStripInv_inv t₀ δ ε)

private theorem moebiusThinStripInv_mk (t₀ δ ε x t : ℝ) :
    moebiusThinStripInv t₀ δ ε (TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) x t) =
      TauCeti.MappingTorus.mk (Homeomorph.neg ℝ)
        (moebiusUnsquash ((x - δ * Real.sin (Real.pi * (t - t₀))) / ε)) t :=
  TauCeti.MappingTorus.lift_mk (Homeomorph.neg ℝ) _ _ x t

private theorem isEmbedding_moebiusThinStrip (t₀ δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Topology.IsEmbedding (moebiusThinStrip t₀ δ ε) := by
  let W : Set Homeomorph.MappingClassGroup.OpenMoebius := {z | moebiusDistCore t₀ δ z < ε}
  have hW : IsOpen W := isOpen_Iio.preimage (continuous_moebiusDistCore t₀ δ)
  have hq : IsQuotientMap (TauCeti.MappingTorus.coverMap (Homeomorph.neg ℝ)) :=
    Homeomorph.MappingClassGroup.isLocalHomeomorph_openMoebiusCover.isOpenMap.isQuotientMap
      Homeomorph.MappingClassGroup.isLocalHomeomorph_openMoebiusCover.continuous
      Homeomorph.MappingClassGroup.surjective_openMoebiusCover
  have hqW : IsQuotientMap
      (W.restrictPreimage (TauCeti.MappingTorus.coverMap (Homeomorph.neg ℝ))) :=
    hq.restrictPreimage_isOpen hW
  let e : Homeomorph.MappingClassGroup.OpenMoebius ≃ₜ ↥W :=
    { toFun := fun z ↦ ⟨moebiusThinStrip t₀ δ ε z, moebiusDistCore_thinStrip_lt t₀ δ hε z⟩
      invFun := fun w ↦ moebiusThinStripInv t₀ δ ε w.1
      left_inv := fun z ↦ by
        obtain ⟨⟨x, t⟩, rfl⟩ := TauCeti.MappingTorus.mk_surjective (Homeomorph.neg ℝ) z
        dsimp only
        rw [moebiusThinStrip_mk, moebiusThinStripInv_mk]
        have harg : (ε * moebiusSquash x + δ * Real.sin (Real.pi * (t - t₀)) -
            δ * Real.sin (Real.pi * (t - t₀))) / ε = moebiusSquash x := by
          field_simp [hε.ne']
          ring
        rw [harg, moebiusUnsquash_moebiusSquash]
      right_inv := fun w ↦ by
        rcases w with ⟨z, hz⟩
        obtain ⟨⟨x, t⟩, rfl⟩ := TauCeti.MappingTorus.mk_surjective (Homeomorph.neg ℝ) z
        apply Subtype.ext
        dsimp only
        rw [moebiusThinStripInv_mk, moebiusThinStrip_mk]
        have hlt : |(x - δ * Real.sin (Real.pi * (t - t₀))) / ε| < 1 := by
          have hz' : |x - δ * Real.sin (Real.pi * (t - t₀))| < ε := by
            simpa [W, moebiusDistCore_mk] using hz
          rwa [abs_div, abs_of_pos hε, div_lt_one hε]
        rw [moebiusSquash_moebiusUnsquash hlt]
        have hval : ε * ((x - δ * Real.sin (Real.pi * (t - t₀))) / ε) +
            δ * Real.sin (Real.pi * (t - t₀)) = x := by
          field_simp [hε.ne']
          ring
        rw [hval]
      continuous_toFun := (continuous_moebiusThinStrip t₀ δ ε).subtype_mk _
      continuous_invFun := by
        refine (hqW.continuous_iff (g := fun w : ↥W ↦ moebiusThinStripInv t₀ δ ε w.1)).mpr ?_
        have hcomp : ((fun w : ↥W ↦ moebiusThinStripInv t₀ δ ε w.1) ∘
            W.restrictPreimage (TauCeti.MappingTorus.coverMap (Homeomorph.neg ℝ))) =
            fun p ↦ TauCeti.MappingTorus.mk (Homeomorph.neg ℝ)
              (moebiusUnsquash ((p.1.1 - δ * Real.sin (Real.pi * (p.1.2 - t₀))) / ε)) p.1.2 := by
          ext p
          simp only [Function.comp_apply, Set.restrictPreimage_coe,
            TauCeti.MappingTorus.coverMap_apply, moebiusThinStripInv_mk]
        rw [hcomp]
        have hnum : Continuous fun p :
            ↥(TauCeti.MappingTorus.coverMap (Homeomorph.neg ℝ) ⁻¹' W) ↦
            (p.1.1 - δ * Real.sin (Real.pi * (p.1.2 - t₀))) / ε :=
          ((continuous_fst.comp continuous_subtype_val).sub
            (continuous_const.mul (Real.continuous_sin.comp
              (continuous_const.mul ((continuous_snd.comp continuous_subtype_val).sub
                continuous_const))))).div_const ε
        have hden : Continuous fun p :
            ↥(TauCeti.MappingTorus.coverMap (Homeomorph.neg ℝ) ⁻¹' W) ↦
            1 - |(p.1.1 - δ * Real.sin (Real.pi * (p.1.2 - t₀))) / ε| :=
          continuous_const.sub hnum.abs
        have hne : ∀ p :
            ↥(TauCeti.MappingTorus.coverMap (Homeomorph.neg ℝ) ⁻¹' W),
            1 - |(p.1.1 - δ * Real.sin (Real.pi * (p.1.2 - t₀))) / ε| ≠ 0 := fun p ↦ by
          have hp : moebiusDistCore t₀ δ
              (TauCeti.MappingTorus.coverMap (Homeomorph.neg ℝ) p.1) < ε := p.2
          rw [TauCeti.MappingTorus.coverMap_apply, moebiusDistCore_mk] at hp
          have hlt : |(p.1.1 - δ * Real.sin (Real.pi * (p.1.2 - t₀))) / ε| < 1 := by
            rwa [abs_div, abs_of_pos hε, div_lt_one hε]
          exact (sub_pos.mpr hlt).ne'
        exact (TauCeti.MappingTorus.continuous_mk (Homeomorph.neg ℝ)).comp
          ((hnum.div hden hne).prodMk (continuous_snd.comp continuous_subtype_val)) }
  exact Topology.IsEmbedding.subtypeVal.comp e.isEmbedding

/-- Removing a finite subset does not change intrinsic orientability of a topological space. -/
theorem IsOrientableSurface.compl_finite_iff {U : Type*} [TopologicalSpace U]
    {F : Set U} (hF : F.Finite) :
    IsOrientableSurface ↥Fᶜ ↔ IsOrientableSurface U := by
  refine ⟨fun hFc ⟨j, hj⟩ ↦ ?_, fun hU ↦ hU.of_embedding Topology.IsEmbedding.subtypeVal⟩
  have hA : (j ⁻¹' F).Finite := hF.preimage hj.injective.injOn
  let rep : Homeomorph.MappingClassGroup.OpenMoebius → ℝ × ℝ := fun a ↦
    (TauCeti.MappingTorus.mk_surjective (Homeomorph.neg ℝ) a).choose
  have hrep : ∀ a, TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) (rep a).1 (rep a).2 = a :=
    fun a ↦ (TauCeti.MappingTorus.mk_surjective (Homeomorph.neg ℝ) a).choose_spec
  obtain ⟨t₀, ht₀, ht₀_mem⟩ :=
    (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset
      (hA.toFinset.image fun a ↦ Int.fract (rep a).2)
  have hsin_ne : ∀ a ∈ j ⁻¹' F, Real.sin (Real.pi * ((rep a).2 - t₀)) ≠ 0 := by
    intro a ha hsin
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hdiff : (rep a).2 = t₀ + (n : ℝ) := by
      have h1 : (n : ℝ) = (rep a).2 - t₀ := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      linarith
    have hfract : Int.fract (rep a).2 = t₀ := by
      rw [hdiff, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨ht₀.1.le, ht₀.2⟩]
    exact ht₀_mem (Finset.mem_image.mpr ⟨a, hA.mem_toFinset.mpr ha, hfract⟩)
  obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset
    (hA.toFinset.image fun a ↦ (rep a).1 / Real.sin (Real.pi * ((rep a).2 - t₀)))
  let dists : Finset ℝ :=
    insert 1 (hA.toFinset.image fun a ↦
      |(rep a).1 - δ * Real.sin (Real.pi * ((rep a).2 - t₀))|)
  have hdists_pos : ∀ r ∈ dists, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
      refine abs_pos.mpr fun hzero ↦ hδ (Finset.mem_image.mpr ⟨a, ha, ?_⟩)
      have ha' : a ∈ j ⁻¹' F := hA.mem_toFinset.mp ha
      exact ((eq_div_iff (hsin_ne a ha')).mpr (by linarith)).symm
  let m : ℝ := dists.min' (Finset.insert_nonempty _ _)
  have hm_pos : 0 < m := (Finset.lt_min'_iff dists _).mpr hdists_pos
  let ε : ℝ := m / 2
  have hε : 0 < ε := half_pos hm_pos
  have hε_lt : ε < m := half_lt_self hm_pos
  have havoid : ∀ z : Homeomorph.MappingClassGroup.OpenMoebius,
      j (moebiusThinStrip t₀ δ ε z) ∈ Fᶜ := by
    intro z hz
    let a : Homeomorph.MappingClassGroup.OpenMoebius := moebiusThinStrip t₀ δ ε z
    have ha : a ∈ j ⁻¹' F := hz
    have hmem : |(rep a).1 - δ * Real.sin (Real.pi * ((rep a).2 - t₀))| ∈ dists :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, hA.mem_toFinset.mpr ha, rfl⟩)
    have hle : m ≤ |(rep a).1 - δ * Real.sin (Real.pi * ((rep a).2 - t₀))| :=
      Finset.min'_le dists _ hmem
    have hcore : moebiusDistCore t₀ δ a =
        |(rep a).1 - δ * Real.sin (Real.pi * ((rep a).2 - t₀))| := by
      conv_lhs => rw [← hrep a]
      rw [moebiusDistCore_mk]
    have hlt : moebiusDistCore t₀ δ a < ε := moebiusDistCore_thinStrip_lt t₀ δ hε z
    linarith
  exact hFc ⟨Set.codRestrict (j ∘ moebiusThinStrip t₀ δ ε) Fᶜ havoid,
    (hj.comp (isEmbedding_moebiusThinStrip t₀ δ hε)).codRestrict Fᶜ havoid⟩

end IntrinsicOrientabilityPlanarity

/-! ### 3. Nested End Subspaces `E''(S) ⊆ E'(S) ⊆ E(S)` -/

section NestedEnds

/-- A Freudenthal end `e : TauCeti.EndComponents S` is *planar* if it admits a compact subset
`K ⊆ S` whose complementary component `e.componentSet hK` is planar (`IsPlanarSurface`). -/
def IsPlanarEnd {S : Type*} [TopologicalSpace S] (e : TauCeti.EndComponents S) : Prop :=
  ∃ (K : Set S) (hK : IsCompact K), IsPlanarSurface (e.componentSet hK)

/-- Definitional unfolding of `IsPlanarEnd`. -/
theorem isPlanarEnd_def {S : Type*} [TopologicalSpace S] (e : TauCeti.EndComponents S) :
    IsPlanarEnd e = (∃ (K : Set S) (hK : IsCompact K), IsPlanarSurface (e.componentSet hK)) := by
  rfl

/-- A Freudenthal end `e : TauCeti.EndComponents S` is *orientable* if it admits a compact subset
`K ⊆ S` whose complementary component `e.componentSet hK` is orientable
(`IsOrientableSurface`). -/
def IsOrientableEnd {S : Type*} [TopologicalSpace S] (e : TauCeti.EndComponents S) : Prop :=
  ∃ (K : Set S) (hK : IsCompact K), IsOrientableSurface (e.componentSet hK)

/-- Definitional unfolding of `IsOrientableEnd`. -/
theorem isOrientableEnd_def {S : Type*} [TopologicalSpace S] (e : TauCeti.EndComponents S) :
    IsOrientableEnd e =
      (∃ (K : Set S) (hK : IsCompact K), IsOrientableSurface (e.componentSet hK)) := by
  rfl

/-- Every planar Freudenthal end is orientable. -/
theorem IsPlanarEnd.isOrientableEnd {S : Type*} [TopologicalSpace S]
    {e : TauCeti.EndComponents S} (he : IsPlanarEnd e) : IsOrientableEnd e := by
  obtain ⟨K, hK, hpl⟩ := he
  exact ⟨K, hK, hpl.isOrientableSurface⟩

/-- The subset of planar Freudenthal ends of `S`. -/
def planarEndSet (S : Type*) [TopologicalSpace S] : Set (TauCeti.EndComponents S) :=
  {e | IsPlanarEnd e}

/-- Definitional unfolding of `planarEndSet`. -/
theorem planarEndSet_def (S : Type*) [TopologicalSpace S] :
    planarEndSet S = {e | IsPlanarEnd e} := by
  rfl

/-- The subset `E'(S)` of non-planar Freudenthal ends of `S`. -/
def nonPlanarEndSet (S : Type*) [TopologicalSpace S] : Set (TauCeti.EndComponents S) :=
  (planarEndSet S)ᶜ

/-- Definitional unfolding of `nonPlanarEndSet`. -/
theorem nonPlanarEndSet_def (S : Type*) [TopologicalSpace S] :
    nonPlanarEndSet S = (planarEndSet S)ᶜ := by
  rfl

/-- The subset of orientable Freudenthal ends of `S`. -/
def orientableEndSet (S : Type*) [TopologicalSpace S] : Set (TauCeti.EndComponents S) :=
  {e | IsOrientableEnd e}

/-- Definitional unfolding of `orientableEndSet`. -/
theorem orientableEndSet_def (S : Type*) [TopologicalSpace S] :
    orientableEndSet S = {e | IsOrientableEnd e} := by
  rfl

/-- The subset `E''(S)` of non-orientable Freudenthal ends of `S`. -/
def nonOrientableEndSet (S : Type*) [TopologicalSpace S] : Set (TauCeti.EndComponents S) :=
  (orientableEndSet S)ᶜ

/-- Definitional unfolding of `nonOrientableEndSet`. -/
theorem nonOrientableEndSet_def (S : Type*) [TopologicalSpace S] :
    nonOrientableEndSet S = (orientableEndSet S)ᶜ := by
  rfl

@[simp, grind =]
theorem mem_planarEndSet_iff {S : Type*} [TopologicalSpace S] {e : TauCeti.EndComponents S} :
    e ∈ planarEndSet S ↔ IsPlanarEnd e :=
  Iff.rfl

@[simp, grind =]
theorem mem_nonPlanarEndSet_iff {S : Type*} [TopologicalSpace S] {e : TauCeti.EndComponents S} :
    e ∈ nonPlanarEndSet S ↔ ¬ IsPlanarEnd e :=
  Iff.rfl

@[simp, grind =]
theorem mem_orientableEndSet_iff {S : Type*} [TopologicalSpace S] {e : TauCeti.EndComponents S} :
    e ∈ orientableEndSet S ↔ IsOrientableEnd e :=
  Iff.rfl

@[simp, grind =]
theorem mem_nonOrientableEndSet_iff {S : Type*} [TopologicalSpace S]
    {e : TauCeti.EndComponents S} :
    e ∈ nonOrientableEndSet S ↔ ¬ IsOrientableEnd e :=
  Iff.rfl

/-- `planarEndSet S` is open in the end-space topology on `TauCeti.EndComponents S`. -/
theorem isOpen_planarEndSet (S : Type*) [TopologicalSpace S] : IsOpen (planarEndSet S) := by
  rw [isOpen_iff_forall_mem_open]
  rintro e ⟨K, hK, hpl⟩
  refine ⟨TauCeti.EndComponents.cylinder hK (e.component hK), ?_,
    TauCeti.EndComponents.isOpen_cylinder hK _, rfl⟩
  intro e' he'
  have hset : e'.componentSet hK = e.componentSet hK := by
    simp only [TauCeti.EndComponents.componentSet_def,
      TauCeti.EndComponents.mem_cylinder_iff.mp he']
  exact ⟨K, hK, (IsPlanarSurface.homeomorph_iff (_root_.Homeomorph.setCongr hset)).mpr hpl⟩

/-- `nonPlanarEndSet S` (`E'(S)`) is closed in `TauCeti.EndComponents S`. -/
theorem isClosed_nonPlanarEndSet (S : Type*) [TopologicalSpace S] : IsClosed (nonPlanarEndSet S) :=
  (isOpen_planarEndSet S).isClosed_compl

/-- On any Hausdorff, preconnected, locally connected, weakly locally compact, $\sigma$-compact
space `S`, `nonPlanarEndSet S` is compact. -/
theorem isCompact_nonPlanarEndSet (S : Type*) [TopologicalSpace S] [T2Space S] [PreconnectedSpace S]
    [LocallyConnectedSpace S] [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S] :
    IsCompact (nonPlanarEndSet S) :=
  (isClosed_nonPlanarEndSet S).isCompact

/-- `orientableEndSet S` is open in the end-space topology on `TauCeti.EndComponents S`. -/
theorem isOpen_orientableEndSet (S : Type*) [TopologicalSpace S] : IsOpen (orientableEndSet S) := by
  rw [isOpen_iff_forall_mem_open]
  rintro e ⟨K, hK, hor⟩
  refine ⟨TauCeti.EndComponents.cylinder hK (e.component hK), ?_,
    TauCeti.EndComponents.isOpen_cylinder hK _, rfl⟩
  intro e' he'
  have hset : e'.componentSet hK = e.componentSet hK := by
    simp only [TauCeti.EndComponents.componentSet_def,
      TauCeti.EndComponents.mem_cylinder_iff.mp he']
  exact ⟨K, hK, (IsOrientableSurface.homeomorph_iff (_root_.Homeomorph.setCongr hset)).mpr hor⟩

/-- `nonOrientableEndSet S` (`E''(S)`) is closed in `TauCeti.EndComponents S`. -/
theorem isClosed_nonOrientableEndSet (S : Type*) [TopologicalSpace S] :
    IsClosed (nonOrientableEndSet S) :=
  (isOpen_orientableEndSet S).isClosed_compl

/-- On any Hausdorff, preconnected, locally connected, weakly locally compact, $\sigma$-compact
space `S`, `nonOrientableEndSet S` is compact. -/
theorem isCompact_nonOrientableEndSet (S : Type*) [TopologicalSpace S] [T2Space S]
    [PreconnectedSpace S] [LocallyConnectedSpace S] [WeaklyLocallyCompactSpace S]
    [SigmaCompactSpace S] :
    IsCompact (nonOrientableEndSet S) :=
  (isClosed_nonOrientableEndSet S).isCompact

/-- Every non-orientable end is non-planar: $E''(S) \subseteq E'(S)$. -/
theorem nonOrientableEndSet_subset_nonPlanarEndSet (S : Type*) [TopologicalSpace S] :
    nonOrientableEndSet S ⊆ nonPlanarEndSet S :=
  fun _ he hpl ↦ he hpl.isOrientableEnd

private theorem componentSet_congr {S : Type*} [TopologicalSpace S] (e : TauCeti.EndComponents S)
    {K₁ K₂ : Set S} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) (hEq : K₁ = K₂) :
    e.componentSet h₁ = e.componentSet h₂ := by
  subst hEq
  rfl

private theorem endComponentsHomeomorph_componentSet_image {S : Type u} {S' : Type v}
    [TopologicalSpace S] [TopologicalSpace S']
    [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
    [WeaklyLocallyCompactSpace S'] [SigmaCompactSpace S']
    (h : S ≃ₜ S') (e : TauCeti.EndComponents S) {K : Set S} (hK : IsCompact K) :
    (h.endComponentsHomeomorph e).componentSet (hK.image h.continuous) =
      h '' e.componentSet hK := by
  let L : Set S' := h '' K
  have hL : IsCompact L := hK.image h.continuous
  have hpre : (h : C(S, S')) ⁻¹' L = K := h.injective.preimage_image K
  have hsub1 : h '' e.componentSet hK ⊆ (h.endComponentsHomeomorph e).componentSet hL := by
    have hs := e.image_componentSet_subset_componentSet_map (h : C(S, S')) h.isProperMap hL
    rwa [componentSet_congr e _ hK hpre, ← _root_.Homeomorph.endComponentsHomeomorph_apply] at hs
  have hsub2 : h.symm '' (h.endComponentsHomeomorph e).componentSet hL ⊆ e.componentSet hK := by
    have hpre2 : (h.symm : C(S', S)) ⁻¹' K = L := by
      ext y
      refine ⟨fun hy ↦ ⟨h.symm y, hy, h.apply_symm_apply y⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      change h.symm (h x) ∈ K
      rwa [h.symm_apply_apply]
    have hs := (h.endComponentsHomeomorph e).image_componentSet_subset_componentSet_map
      (h.symm : C(S', S)) h.symm.isProperMap hK
    rw [componentSet_congr _ _ hL hpre2, ← _root_.Homeomorph.endComponentsHomeomorph_apply,
      ← _root_.Homeomorph.endComponentsHomeomorph_symm, _root_.Homeomorph.symm_apply_apply] at hs
    exact hs
  refine Set.Subset.antisymm (fun y hy ↦ ?_) hsub1
  exact ⟨h.symm y, hsub2 ⟨y, hy, rfl⟩, h.apply_symm_apply y⟩

private theorem isPlanarEnd_endComponentsHomeomorph {S : Type u} {S' : Type v}
    [TopologicalSpace S] [TopologicalSpace S']
    [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
    [WeaklyLocallyCompactSpace S'] [SigmaCompactSpace S']
    (h : S ≃ₜ S') {e : TauCeti.EndComponents S} (he : IsPlanarEnd e) :
    IsPlanarEnd (h.endComponentsHomeomorph e) := by
  obtain ⟨K, hK, hpl⟩ := he
  refine ⟨h '' K, hK.image h.continuous, ?_⟩
  have heq := endComponentsHomeomorph_componentSet_image h e hK
  exact (IsPlanarSurface.homeomorph_iff
    ((h.image (e.componentSet hK)).trans (_root_.Homeomorph.setCongr heq).symm)).mp hpl

private theorem isOrientableEnd_endComponentsHomeomorph {S : Type u} {S' : Type v}
    [TopologicalSpace S] [TopologicalSpace S']
    [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
    [WeaklyLocallyCompactSpace S'] [SigmaCompactSpace S']
    (h : S ≃ₜ S') {e : TauCeti.EndComponents S} (he : IsOrientableEnd e) :
    IsOrientableEnd (h.endComponentsHomeomorph e) := by
  obtain ⟨K, hK, hor⟩ := he
  refine ⟨h '' K, hK.image h.continuous, ?_⟩
  have heq := endComponentsHomeomorph_componentSet_image h e hK
  exact (IsOrientableSurface.homeomorph_iff
    ((h.image (e.componentSet hK)).trans (_root_.Homeomorph.setCongr heq).symm)).mp hor

namespace Homeomorph

/-- Any homeomorphism `h : S ≃ₜ S'` between weakly locally compact $\sigma$-compact spaces sends
`nonPlanarEndSet S` onto `nonPlanarEndSet S'`. -/
theorem image_nonPlanarEndSet_eq {S : Type u} {S' : Type v}
    [TopologicalSpace S] [TopologicalSpace S']
    [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
    [WeaklyLocallyCompactSpace S'] [SigmaCompactSpace S']
    (h : S ≃ₜ S') :
    h.endComponentsHomeomorph '' nonPlanarEndSet S = nonPlanarEndSet S' := by
  ext e'
  simp only [Set.mem_image, mem_nonPlanarEndSet_iff]
  constructor
  · rintro ⟨e, he, rfl⟩ hpl
    apply he
    have h1 := isPlanarEnd_endComponentsHomeomorph h.symm hpl
    rwa [← _root_.Homeomorph.endComponentsHomeomorph_symm,
      _root_.Homeomorph.symm_apply_apply] at h1
  · intro he'
    refine ⟨h.endComponentsHomeomorph.symm e', fun hpl ↦ he' ?_,
      h.endComponentsHomeomorph.apply_symm_apply e'⟩
    have h1 := isPlanarEnd_endComponentsHomeomorph h hpl
    rwa [_root_.Homeomorph.apply_symm_apply] at h1

/-- Any homeomorphism `h : S ≃ₜ S'` between weakly locally compact $\sigma$-compact spaces sends
`nonOrientableEndSet S` onto `nonOrientableEndSet S'`. -/
theorem image_nonOrientableEndSet_eq {S : Type u} {S' : Type v}
    [TopologicalSpace S] [TopologicalSpace S']
    [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
    [WeaklyLocallyCompactSpace S'] [SigmaCompactSpace S']
    (h : S ≃ₜ S') :
    h.endComponentsHomeomorph '' nonOrientableEndSet S = nonOrientableEndSet S' := by
  ext e'
  simp only [Set.mem_image, mem_nonOrientableEndSet_iff]
  constructor
  · rintro ⟨e, he, rfl⟩ hor
    apply he
    have h1 := isOrientableEnd_endComponentsHomeomorph h.symm hor
    rwa [← _root_.Homeomorph.endComponentsHomeomorph_symm,
      _root_.Homeomorph.symm_apply_apply] at h1
  · intro he'
    refine ⟨h.endComponentsHomeomorph.symm e', fun hor ↦ he' ?_,
      h.endComponentsHomeomorph.apply_symm_apply e'⟩
    have h1 := isOrientableEnd_endComponentsHomeomorph h hor
    rwa [_root_.Homeomorph.apply_symm_apply] at h1

end Homeomorph

end NestedEnds

/-! ### 4. Concrete Planar and Non-Orientable Surface Witnesses -/

section ConcreteExamples

/-- The Riemann sphere `OnePoint ℂ` is planar. -/
theorem isPlanarSurface_onePoint_complex : IsPlanarSurface (OnePoint ℂ) :=
  ⟨onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex]),
    (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])).isEmbedding⟩

/-- The Riemann sphere `OnePoint ℂ` is orientable. -/
theorem isOrientableSurface_onePoint_complex : IsOrientableSurface (OnePoint ℂ) :=
  isPlanarSurface_onePoint_complex.isOrientableSurface

/-- The Cartesian plane `ℝ × ℝ` is planar. -/
theorem isPlanarSurface_real_prod_real : IsPlanarSurface (ℝ × ℝ) := by
  have hC : IsPlanarSurface ℂ :=
    isPlanarSurface_onePoint_complex.of_embedding OnePoint.isOpenEmbedding_coe.isEmbedding
  exact hC.of_embedding Complex.equivRealProdCLM.symm.toHomeomorph.isEmbedding

/-- The Cartesian plane `ℝ × ℝ` is orientable. -/
theorem isOrientableSurface_real_prod_real : IsOrientableSurface (ℝ × ℝ) :=
  isPlanarSurface_real_prod_real.isOrientableSurface

/-- The open Möbius strip `Homeomorph.MappingClassGroup.OpenMoebius` is not orientable. -/
theorem not_isOrientableSurface_openMoebius :
    ¬ IsOrientableSurface Homeomorph.MappingClassGroup.OpenMoebius :=
  fun h ↦ h ⟨id, Topology.IsEmbedding.id⟩

/-- The open Möbius strip `Homeomorph.MappingClassGroup.OpenMoebius` is not planar. -/
theorem not_isPlanarSurface_openMoebius :
    ¬ IsPlanarSurface Homeomorph.MappingClassGroup.OpenMoebius :=
  fun h ↦ not_isOrientableSurface_openMoebius h.isOrientableSurface

example : IsOrientableSurface (OnePoint ℂ) ↔
    Nonempty (TauCeti.HomologicalOrientation (OnePoint ℂ) ℂ 2) :=
  IsOrientableSurface.iff_homologicalOrientation_of_compact Complex.finrank_real_complex

example : IsCompact (nonPlanarEndSet (ℝ × ℝ)) ∧ IsCompact (nonOrientableEndSet (ℝ × ℝ)) :=
  ⟨isCompact_nonPlanarEndSet (ℝ × ℝ), isCompact_nonOrientableEndSet (ℝ × ℝ)⟩

example : IsOrientableSurface ↥({(0, 0)} : Set (ℝ × ℝ))ᶜ :=
  (IsOrientableSurface.compl_finite_iff (Set.finite_singleton (0, 0))).mpr
    isOrientableSurface_real_prod_real

example : ¬ IsOrientableSurface
    ↥({TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) 0 0} :
      Set Homeomorph.MappingClassGroup.OpenMoebius)ᶜ :=
  fun h ↦ not_isOrientableSurface_openMoebius
    ((IsOrientableSurface.compl_finite_iff (Set.finite_singleton _)).mp h)

end ConcreteExamples

end PaperLib
