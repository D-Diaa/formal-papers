module

public import PaperLib.CategoryTheory.Sites.ColimCoequalizer
public import PaperLib.Topology.Convenient.WeakHausdorff
public import PaperLib.Topology.Maps.DayKelly
public import Mathlib.Topology.WithTopology

import PaperLib.Topology.Maps.LocalAtTarget

/-!
# Universal Quotient Maps, Strickland's Theorem, and the Canonical Basis on `CGWHCat`

This module develops sieve colimits, disjoint universal coproducts, closed-subspace $k$-product
pullbacks, Strickland's pullback stability theorem for quotient maps, the characterization of
effective and universal effective epimorphisms, and the canonical Grothendieck topology and basis
on the category `CGWHCat.{u, u}` of compactly generated weak Hausdorff spaces:

1. **Coinduced compactly generated topologies**: `Topology.uCompactlyGeneratedSpace_coinduced`,
   `Topology.uCompactlyGeneratedSpace_iSup`, `Topology.uCompactlyGeneratedSpace_iSup_coinduced`,
   and `Topology.IsQuotientMap.uCompactlyGeneratedSpace`.
2. **Sieve colimits in `CGWHCat.{u, u}`**: `CGWHCat.sieveColimit`,
   `CGWHCat.sieveColimitInclusion`, `CGWHCat.sieveColimitIsColimit`,
   `CGWHCat.instHasColimitSieveDiagram`, `CGWHCat.mono_colimitDesc_sieveArrows`, and
   `CGWHCat.sieveColimit_effectiveEpimorphic_iff`.
3. **Coproducts and closed-subspace pullbacks in `CGWHCat.{u, u}`**: `CGWHCat.hasCoproducts`,
   `CGWHCat.instCoproductsOfShapeDisjoint`, `CGWHCat.instHasUniversalCoproducts`, and
   `CGWHCat.pullbackIsoWithGeneratedByProdSubtype`.
4. **Strickland's theorem and effective epimorphisms**: `CGWHCat.isQuotientMap_pullback_fst`,
   `CGWHCat.isQuotientMap_pullback_snd`, `CGWHCat.effectiveEpi_iff_isQuotientMap`,
   `CGWHCat.universalEffectiveEpi_iff_isQuotientMap`, and
   `CGWHCat.universalEffectiveEpi_iff_effectiveEpi`.
5. **Canonical topology and basis on `CGWHCat.{u, u}`**:
   `CGWHCat.sieve_effectiveEpimorphic_iff_exists_sigma`,
   `CGWHCat.effectiveEpimorphic_iff_mem_canonicalTopology`,
   `CGWHCat.mem_canonicalTopology_iff_exists_sigma`,
   `CGWHCat.ofArrows_mem_canonicalTopology_iff`, `CGWHCat.singleton_mem_canonicalTopology_iff`,
   `CGWHCat.canonicalBasis`, and `CGWHCat.canonicalBasis_toGrothendieck_eq_canonicalTopology`.
6. **Concrete witnesses**: separation between `CGWHCat.{0, 0}` and `TopCat.{0}` via
   `SubspaceCollapse SubspaceCollapse.intRange`, and a continuous bijective epimorphism
   `WithTopology ℝ ⊥ ⟶ ℝ` in `CGWHCat.{0, 0}` that is neither a quotient map nor an effective
   epimorphism.

## Main declarations

- `Topology.uCompactlyGeneratedSpace_coinduced`, `Topology.uCompactlyGeneratedSpace_iSup`,
  `Topology.uCompactlyGeneratedSpace_iSup_coinduced`,
  `Topology.IsQuotientMap.uCompactlyGeneratedSpace`.
- `CGWHCat.ext`, `CGWHCat.const`, `CGWHCat.const_def`, `CGWHCat.const_apply`,
  `CGWHCat.continuous_hom`, `CGWHCat.isIso_iff_isHomeomorph`, `CGWHCat.mono_iff_injective`,
  `CGWHCat.isInitialPEmpty`.
- `CGWHCat.sieveColimitLegFun`, `CGWHCat.sieveColimitLegFun_def`,
  `CGWHCat.sieveColimitLegFun_coe`, `CGWHCat.sieveColimit_topology_eq`,
  `CGWHCat.uCompactlyGeneratedSpace_sieveColimit`, `CGWHCat.uWeakHausdorffSpace_sieveColimit`,
  `CGWHCat.sieveColimit`, `CGWHCat.sieveColimit_def`, `CGWHCat.sieveColimitInclusion`,
  `CGWHCat.sieveColimitInclusion_apply`, `CGWHCat.sieveColimitInclusion_injective`,
  `CGWHCat.sieveColimitCocone`, `CGWHCat.sieveColimitCocone_pt`, `CGWHCat.sieveColimit_const_mem`,
  `CGWHCat.sieveColimit_const_fac`, `CGWHCat.sieveColimitIsColimit`,
  `CGWHCat.instHasColimitSieveDiagram`, `CGWHCat.mono_colimitDesc_sieveArrows`,
  `CGWHCat.sieveColimit_isOpen_iff`, `CGWHCat.sieveColimit_effectiveEpimorphic_iff`,
  `CGWHCat.sieveColimit_effectiveEpimorphic_iff_isHomeomorph`.
- `CGWHCat.sigmaι`, `CGWHCat.sigmaι_apply`, `CGWHCat.sigmaCofan`, `CGWHCat.sigmaCofanIsColimit`,
  `CGWHCat.sigmaIsoSigma`, `CGWHCat.sigmaIsoSigma_hom_ι`, `CGWHCat.sigmaIsoSigma_hom_ι_apply`,
  `CGWHCat.sigmaIsoSigma_inv_apply`, `CGWHCat.hasCoproducts`,
  `CGWHCat.instCoproductsOfShapeDisjoint`, `CGWHCat.instHasUniversalCoproductsOfShape`,
  `CGWHCat.instHasUniversalCoproducts`.
- `CGWHCat.isClosed_withGeneratedByTopology_prod_eq`, `CGWHCat.pullbackFst`,
  `CGWHCat.pullbackSnd`, `CGWHCat.pullbackCone`, `CGWHCat.pullbackConeIsLimit`,
  `CGWHCat.pullbackIsoWithGeneratedByProdSubtype`,
  `CGWHCat.pullbackIsoWithGeneratedByProdSubtype_inv_fst`,
  `CGWHCat.pullbackIsoWithGeneratedByProdSubtype_inv_snd`,
  `CGWHCat.pullbackIsoWithGeneratedByProdSubtype_hom_fst`,
  `CGWHCat.pullbackIsoWithGeneratedByProdSubtype_hom_snd`,
  `CGWHCat.pullbackIsoWithGeneratedByProdSubtype_hom_apply`.
- `CGWHCat.isQuotientMap_pullback_fst`, `CGWHCat.isQuotientMap_pullback_snd`,
  `CGWHCat.instUCGWHSpaceQuotientKer`, `CGWHCat.isColimitCoforkQuotientKer`,
  `CGWHCat.effectiveEpi_iff_isQuotientMap`, `CGWHCat.universalEffectiveEpi_iff_isQuotientMap`,
  `CGWHCat.universalEffectiveEpi_iff_effectiveEpi`.
- `CGWHCat.sieve_effectiveEpimorphic_iff_exists_sigma`,
  `CGWHCat.effectiveEpimorphic_iff_mem_canonicalTopology`,
  `CGWHCat.mem_canonicalTopology_iff_exists_sigma`,
  `CGWHCat.ofArrows_effectiveEpimorphic_iff`, `CGWHCat.ofArrows_mem_canonicalTopology_iff`,
  `CGWHCat.singleton_mem_canonicalTopology_iff`, `CGWHCat.canonicalBasis`,
  `CGWHCat.canonicalBasis_def`, `CGWHCat.mem_canonicalBasis_iff`,
  `CGWHCat.ofArrows_mem_canonicalBasis_iff`,
  `CGWHCat.canonicalBasis_toGrothendieck_eq_canonicalTopology`.
- `SubspaceCollapse.instUCGWHSpaceIntRange`,
  `CGWHCat.exists_nontrivial_cgwh_canonical_not_topCat_canonical`,
  `CGWHCat.discreteReal`, `CGWHCat.discreteReal_def`, `CGWHCat.discreteRealToReal`,
  `CGWHCat.discreteRealToReal_apply`, `CGWHCat.discreteRealToReal_epi_not_effectiveEpi`,
  `CGWHCat.exists_nontrivial_epi_not_effectiveEpi`.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits Set Topology TopologicalSpace
open PaperLib.CategoryTheory (UniversalEffectiveEpi universalEffectiveEpi_iff_forall_pullback_fst)
open scoped PaperLib.CategoryTheory

/-! ### 1. Coinduced and supremum compactly generated topologies -/

namespace Topology

/-- Any topology coinduced from a `u`-compactly generated space is `u`-compactly generated. -/
theorem uCompactlyGeneratedSpace_coinduced {Y : Type v} {Z : Type w}
    [tY : TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} Y] (f : Y → Z) :
    @UCompactlyGeneratedSpace.{u} Z (tY.coinduced f) :=
  @uCompactlyGeneratedSpace_of_coinduced.{u, v, w} Y Z tY (tY.coinduced f) _ f
    (@continuous_coinduced_rng Y Z f tY) rfl

/-- An arbitrary supremum of `u`-compactly generated topologies on `Z` is `u`-compactly generated.
-/
theorem uCompactlyGeneratedSpace_iSup {ι : Sort*} {Z : Type w} {t : ι → TopologicalSpace Z}
    (h : ∀ i, @UCompactlyGeneratedSpace.{u} Z (t i)) :
    @UCompactlyGeneratedSpace.{u} Z (⨆ i, t i) :=
  (@isGeneratedBy_compHaus_iff.{u, w} Z (⨆ i, t i)).mp
    (IsGeneratedBy.iSup fun i ↦ (@isGeneratedBy_compHaus_iff.{u, w} Z (t i)).mpr (h i))

/-- Any topology `⨆ d, coinduced (f d) _` coinduced by maps from `u`-compactly generated spaces
is `u`-compactly generated. -/
theorem uCompactlyGeneratedSpace_iSup_coinduced {ι : Sort*} {Y : ι → Type v}
    [tY : ∀ i, TopologicalSpace (Y i)] [∀ i, UCompactlyGeneratedSpace.{u} (Y i)]
    {Z : Type w} (f : ∀ i, Y i → Z) :
    @UCompactlyGeneratedSpace.{u} Z (⨆ i, (tY i).coinduced (f i)) :=
  uCompactlyGeneratedSpace_iSup fun i ↦ uCompactlyGeneratedSpace_coinduced (f i)

/-- The codomain of a topological quotient map from a `u`-compactly generated space is
`u`-compactly generated. -/
theorem IsQuotientMap.uCompactlyGeneratedSpace {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} X]
    {f : X → Y} (hf : IsQuotientMap f) :
    UCompactlyGeneratedSpace.{u} Y :=
  (isGeneratedBy_compHaus_iff Y).mp (hf.isGeneratedBy (X := fun K : CompHaus.{u} ↦ K))

end Topology

/-! ### 2. `CGWHCat` morphism utilities and sieve colimits -/

namespace CGWHCat

/-- Extensionality for morphisms in `CGWHCat.{u, w}` via underlying continuous functions. -/
@[ext]
lemma ext {X Y : CGWHCat.{u, w}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- Constant morphism `X ⟶ Y` in `CGWHCat.{u, w}` with value `y : Y`. -/
def const {X Y : CGWHCat.{u, w}} (y : Y) : X ⟶ Y :=
  ConcreteCategory.ofHom ⟨fun _ ↦ y, continuous_const⟩

/-- Definitional formula for `CGWHCat.const`. -/
lemma const_def {X Y : CGWHCat.{u, w}} (y : Y) :
    (const y : X ⟶ Y) = ConcreteCategory.ofHom ⟨fun _ ↦ y, continuous_const⟩ := rfl

/-- Evaluation of `CGWHCat.const y` at any point returns `y`. -/
@[simp, grind =]
lemma const_apply {X Y : CGWHCat.{u, w}} (y : Y) (x : X) : const y x = y := rfl

/-- Underlying continuous map continuity helper for morphisms in `CGWHCat.{u, w}`. -/
theorem continuous_hom {X Y : CGWHCat.{u, w}} (f : X ⟶ Y) : Continuous f :=
  (ConcreteCategory.hom f).continuous

/-- Isomorphisms in `CGWHCat.{u, w}` are precisely homeomorphisms. -/
theorem isIso_iff_isHomeomorph {X Y : CGWHCat.{u, w}} (f : X ⟶ Y) :
    IsIso f ↔ IsHomeomorph f := by
  refine ⟨fun _ ↦ (CGWHCat.homeoOfIso (asIso f)).isHomeomorph, fun hf ↦ ?_⟩
  let e : X ≃ₜ Y :=
    (Equiv.ofBijective f hf.bijective).toHomeomorphOfContinuousOpen
      (continuous_hom f) hf.isOpenMap
  have he : (CGWHCat.isoOfHomeo e).hom = f := by ext; rfl
  exact he ▸ inferInstanceAs (IsIso (CGWHCat.isoOfHomeo e).hom)

/-- Monomorphisms in `CGWHCat.{u, w}` are precisely injective continuous maps. -/
theorem mono_iff_injective {X Y : CGWHCat.{u, w}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun h x₁ x₂ hx ↦ ?_, fun h ↦ ?_⟩
  · have hconst : (const x₁ : CGWHCat.of.{u, w} PUnit.{w + 1} ⟶ X) ≫ f =
        (const x₂ : CGWHCat.of.{u, w} PUnit.{w + 1} ⟶ X) ≫ f := by
      ext; exact hx
    exact congrArg (fun k : CGWHCat.of.{u, w} PUnit.{w + 1} ⟶ X ↦ k PUnit.unit)
      ((cancel_mono f).mp hconst)
  · exact cgwhToTop.mono_of_mono_map ((TopCat.mono_iff_injective (cgwhToTop.map f)).mpr h)

/-- `CGWHCat.of.{u, w} PEmpty.{w + 1}` is initial in `CGWHCat.{u, w}`. -/
def isInitialPEmpty : IsInitial (CGWHCat.of.{u, w} PEmpty.{w + 1}) :=
  IsInitial.ofUniqueHom
    (fun X ↦ ConcreteCategory.ofHom ⟨PEmpty.elim, continuous_of_discreteTopology⟩)
    (fun _ _ ↦ by ext ⟨⟩)

private lemma pullback_ext {X Y Z : CGWHCat.{u, w}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {p q : ↥(pullback f g)} (h₁ : pullback.fst f g p = pullback.fst f g q)
    (h₂ : pullback.snd f g p = pullback.snd f g q) : p = q := by
  have hm : (const p : CGWHCat.of.{u, w} PUnit.{w + 1} ⟶ pullback f g) = const q := by
    apply pullback.hom_ext <;> ext <;> assumption
  exact congrArg (fun k : CGWHCat.of.{u, w} PUnit.{w + 1} ⟶ pullback f g ↦ k PUnit.unit) hm

section SieveColimits

/-- Corestriction map from the domain of an arrow `d : S.arrows.category` in `CGWHCat.{u, u}`
into the `TopCat` sieve colimit of `S.functorPushforward cgwhToTop`. -/
def sieveColimitLegFun {X : CGWHCat.{u, u}} (S : Sieve X) (d : S.arrows.category) :
    d.obj.left → TopCat.sieveColimit (S.functorPushforward cgwhToTop) :=
  fun y ↦ ⟨d.obj.hom y,
    ⟨cgwhToTop.obj d.obj.left, cgwhToTop.map d.obj.hom,
      Sieve.image_mem_functorPushforward cgwhToTop S d.property, y, rfl⟩⟩

/-- Definitional formula for `CGWHCat.sieveColimitLegFun`. -/
lemma sieveColimitLegFun_def {X : CGWHCat.{u, u}} (S : Sieve X) (d : S.arrows.category) :
    sieveColimitLegFun S d = fun y ↦
      ⟨d.obj.hom y, ⟨cgwhToTop.obj d.obj.left, cgwhToTop.map d.obj.hom,
        Sieve.image_mem_functorPushforward cgwhToTop S d.property, y, rfl⟩⟩ :=
  rfl

/-- Coercion of `CGWHCat.sieveColimitLegFun S d y` to `X` equals `d.obj.hom y`. -/
@[simp, grind =]
lemma sieveColimitLegFun_coe {X : CGWHCat.{u, u}} (S : Sieve X) (d : S.arrows.category)
    (y : d.obj.left) :
    (sieveColimitLegFun S d y).1 = d.obj.hom y :=
  rfl

/-- The topology of `TopCat.sieveColimit (S.functorPushforward cgwhToTop)` coincides with the
supremum of coinduced topologies along `CGWHCat.sieveColimitLegFun S d` over `S.arrows.category`.
-/
theorem sieveColimit_topology_eq {X : CGWHCat.{u, u}} (S : Sieve X) :
    (TopCat.sieveColimit (S.functorPushforward cgwhToTop)).str =
      ⨆ d : S.arrows.category,
        TopologicalSpace.coinduced (sieveColimitLegFun S d)
          (inferInstanceAs (TopologicalSpace d.obj.left)) := by
  let STop := S.functorPushforward cgwhToTop
  ext U
  have h1 := TopCat.sieveColimit_isOpen_iff STop U
  have h2 :
      IsOpen[⨆ d : S.arrows.category,
        TopologicalSpace.coinduced (sieveColimitLegFun S d)
          (inferInstanceAs (TopologicalSpace d.obj.left))] U ↔
        ∀ d : S.arrows.category, IsOpen (sieveColimitLegFun S d ⁻¹' U) := by
    simp_rw [isOpen_iSup_iff, isOpen_coinduced]
  rw [h1, h2]
  refine ⟨fun hU d ↦ ?_, fun hU W h hh ↦ ?_⟩
  · exact hU (cgwhToTop.obj d.obj.left) (cgwhToTop.map d.obj.hom)
      (Sieve.image_mem_functorPushforward cgwhToTop S d.property)
  · have hh' := hh
    obtain ⟨Y, f, g, hf, hfac⟩ := hh'
    let d : S.arrows.category := ⟨Over.mk f, hf⟩
    have hpre : (TopCat.sieveColimitCocone STop).ι.app ⟨Over.mk h, hh⟩ ⁻¹' U =
        g ⁻¹' (sieveColimitLegFun S d ⁻¹' U) := by
      ext w
      have hinc : TopCat.sieveColimitInclusion STop
            ((TopCat.sieveColimitCocone STop).ι.app ⟨Over.mk h, hh⟩ w) = f (g w) := by
        change h w = f (g w)
        rw [hfac]; rfl
      have hleg : (sieveColimitLegFun S d (g w)).1 = f (g w) := rfl
      have heq : (TopCat.sieveColimitCocone STop).ι.app ⟨Over.mk h, hh⟩ w =
          sieveColimitLegFun S d (g w) :=
        TopCat.sieveColimitInclusion_injective STop (hinc.trans hleg.symm)
      exact iff_of_eq (congrArg (· ∈ U) heq)
    rw [hpre]
    exact (hU d).preimage g.hom.continuous

/-- The `TopCat` sieve colimit of the image sieve `S.functorPushforward cgwhToTop` is
`u`-compactly generated. -/
theorem uCompactlyGeneratedSpace_sieveColimit {X : CGWHCat.{u, u}} (S : Sieve X) :
    UCompactlyGeneratedSpace.{u} (TopCat.sieveColimit (S.functorPushforward cgwhToTop)) := by
  rw [sieveColimit_topology_eq S]
  exact Topology.uCompactlyGeneratedSpace_iSup_coinduced (sieveColimitLegFun S)

/-- The `TopCat` sieve colimit of the image sieve `S.functorPushforward cgwhToTop` is `u`-weak
Hausdorff. -/
theorem uWeakHausdorffSpace_sieveColimit {X : CGWHCat.{u, u}} (S : Sieve X) :
    UWeakHausdorffSpace.{u} (TopCat.sieveColimit (S.functorPushforward cgwhToTop)) :=
  @UWeakHausdorffSpace.of_continuous_injective.{u, u, u} X
    (TopCat.sieveColimit (S.functorPushforward cgwhToTop))
    (inferInstanceAs (TopologicalSpace X))
    (TopCat.sieveColimit (S.functorPushforward cgwhToTop)).str
    (inferInstanceAs (UWeakHausdorffSpace.{u} X))
    (TopCat.sieveColimitInclusion (S.functorPushforward cgwhToTop))
    (TopCat.sieveColimitInclusion (S.functorPushforward cgwhToTop)).hom.continuous
    (TopCat.sieveColimitInclusion_injective (S.functorPushforward cgwhToTop))

/-- Explicit sieve colimit object in `CGWHCat.{u, u}`, whose underlying space and topology agree
with `TopCat.sieveColimit (S.functorPushforward cgwhToTop)`. -/
def sieveColimit {X : CGWHCat.{u, u}} (S : Sieve X) : CGWHCat.{u, u} where
  toCompactlyGenerated :=
    { toTop := TopCat.sieveColimit (S.functorPushforward cgwhToTop)
      is_compactly_generated := uCompactlyGeneratedSpace_sieveColimit S }
  is_weak_hausdorff := uWeakHausdorffSpace_sieveColimit S

/-- Definitional formula for `CGWHCat.sieveColimit`. -/
lemma sieveColimit_def {X : CGWHCat.{u, u}} (S : Sieve X) :
    cgwhToTop.obj (sieveColimit S) = TopCat.sieveColimit (S.functorPushforward cgwhToTop) :=
  rfl

/-- Canonical inclusion `CGWHCat.sieveColimit S ⟶ X` in `CGWHCat.{u, u}`. -/
def sieveColimitInclusion {X : CGWHCat.{u, u}} (S : Sieve X) : sieveColimit S ⟶ X :=
  fullyFaithfulCgwhToTop.preimage (TopCat.sieveColimitInclusion (S.functorPushforward cgwhToTop))

/-- Evaluation of `CGWHCat.sieveColimitInclusion S` unwraps `Subtype.val`. -/
@[simp, grind =]
lemma sieveColimitInclusion_apply {X : CGWHCat.{u, u}} (S : Sieve X) (x : sieveColimit S) :
    (sieveColimitInclusion S) x = x.1 :=
  rfl

/-- `CGWHCat.sieveColimitInclusion S` is injective. -/
theorem sieveColimitInclusion_injective {X : CGWHCat.{u, u}} (S : Sieve X) :
    Function.Injective (sieveColimitInclusion S) :=
  Subtype.val_injective

/-- Explicit cocone over `S.arrows.diagram` with vertex `CGWHCat.sieveColimit S`. -/
def sieveColimitCocone {X : CGWHCat.{u, u}} (S : Sieve X) : Cocone S.arrows.diagram where
  pt := sieveColimit S
  ι :=
    { app := fun d ↦ fullyFaithfulCgwhToTop.preimage
        ((TopCat.sieveColimitCocone (S.functorPushforward cgwhToTop)).ι.app
          ⟨Over.mk (cgwhToTop.map d.obj.hom),
            Sieve.image_mem_functorPushforward cgwhToTop S d.property⟩)
      naturality := fun {d₁ d₂} u ↦ by
        apply fullyFaithfulCgwhToTop.map_injective
        ext y
        apply Subtype.ext
        exact congrArg (fun k : d₁.obj.left ⟶ X ↦ k y) (Over.w u.hom) }

/-- The vertex of `CGWHCat.sieveColimitCocone S` is `CGWHCat.sieveColimit S`. -/
@[simp]
lemma sieveColimitCocone_pt {X : CGWHCat.{u, u}} (S : Sieve X) :
    (sieveColimitCocone S).pt = sieveColimit S :=
  rfl

/-- Constant maps into the joint image of a sieve `S` in `CGWHCat.{u, u}` belong to `S`. -/
theorem sieveColimit_const_mem {X : CGWHCat.{u, u}} (S : Sieve X) {x : X}
    (hx : ∃ (Y : TopCat.{u}) (f : Y ⟶ cgwhToTop.obj X),
      (S.functorPushforward cgwhToTop) f ∧ ∃ y : Y, f y = x) :
    S (const (X := CGWHCat.of.{u, u} PUnit.{u + 1}) x) := by
  obtain ⟨W, h, ⟨Y, f, g, hf, rfl⟩, w, rfl⟩ := hx
  have heq : (const (g w) : CGWHCat.of.{u, u} PUnit.{u + 1} ⟶ Y) ≫ f = const (f (g w)) := by
    ext; rfl
  exact heq ▸ S.downward_closed hf _

/-- Cocone legs at any point of an arrow in `S` factor through the corresponding constant arrow. -/
theorem sieveColimit_const_fac {X : CGWHCat.{u, u}} (S : Sieve X)
    (s : Cocone S.arrows.diagram) (d : S.arrows.category) (y : d.obj.left) :
    s.ι.app ⟨Over.mk (const (d.obj.hom y)),
      sieveColimit_const_mem S (sieveColimitLegFun S d y).2⟩ PUnit.unit = s.ι.app d y := by
  let d₀ : S.arrows.category :=
    ⟨Over.mk (const (d.obj.hom y)), sieveColimit_const_mem S (sieveColimitLegFun S d y).2⟩
  let u : d₀ ⟶ d := ObjectProperty.homMk (Over.homMk (const y) (by ext; rfl))
  exact (congrArg (fun k : d₀.obj.left ⟶ s.pt ↦ k PUnit.unit) (s.w u)).symm

/-- `CGWHCat.sieveColimitCocone S` is a colimit cocone over `S.arrows.diagram` in
`CGWHCat.{u, u}`. -/
def sieveColimitIsColimit {X : CGWHCat.{u, u}} (S : Sieve X) :
    IsColimit (sieveColimitCocone S) where
  desc s :=
    let f : sieveColimit S → s.pt := fun x ↦
      s.ι.app ⟨Over.mk (const x.1), sieveColimit_const_mem S x.2⟩ PUnit.unit
    have hfac : ∀ d : S.arrows.category, f ∘ sieveColimitLegFun S d = ⇑(s.ι.app d) := fun d ↦
      funext fun y ↦ sieveColimit_const_fac S s d y
    have hcont : Continuous f := by
      rw [continuous_def]
      intro V hV
      let preV : Set (TopCat.sieveColimit (S.functorPushforward cgwhToTop)) := f ⁻¹' V
      change IsOpen preV
      rw [show (TopCat.sieveColimit (S.functorPushforward cgwhToTop)).str = _ from
        sieveColimit_topology_eq S]
      rw [isOpen_iSup_iff]
      intro d
      rw [isOpen_coinduced]
      have hpre : sieveColimitLegFun S d ⁻¹' preV = (s.ι.app d) ⁻¹' V := by
        ext y
        simp only [mem_preimage, preV]
        exact iff_of_eq (congrArg (· ∈ V) (congrFun (hfac d) y))
      rw [hpre]
      exact hV.preimage (continuous_hom (s.ι.app d))
    ConcreteCategory.ofHom ⟨f, hcont⟩
  fac s d := by ext y; exact sieveColimit_const_fac S s d y
  uniq s m hm := by
    ext x
    let d₀ : S.arrows.category := ⟨Over.mk (const x.1), sieveColimit_const_mem S x.2⟩
    have h0 : (sieveColimitCocone S).ι.app d₀ PUnit.unit = x := Subtype.ext rfl
    calc
      m x = m ((sieveColimitCocone S).ι.app d₀ PUnit.unit) := congrArg m h0.symm
      _ = s.ι.app d₀ PUnit.unit := by
        rw [← ConcreteCategory.comp_apply, hm d₀]

/-- `CGWHCat.{u, u}` admits a colimit for every sieve diagram `S.arrows.diagram`. -/
instance instHasColimitSieveDiagram {X : CGWHCat.{u, u}} (S : Sieve X) :
    HasColimit S.arrows.diagram :=
  ⟨⟨⟨sieveColimitCocone S, sieveColimitIsColimit S⟩⟩⟩

/-- The canonical comparison morphism `colimit.desc S.arrows.diagram S.arrows.cocone` from the
sieve colimit to `X` is a monomorphism in `CGWHCat.{u, u}`. -/
theorem mono_colimitDesc_sieveArrows {X : CGWHCat.{u, u}} (S : Sieve X) :
    Mono (colimit.desc S.arrows.diagram S.arrows.cocone) := by
  let e : colimit S.arrows.diagram ≅ sieveColimit S :=
    colimit.isoColimitCocone ⟨sieveColimitCocone S, sieveColimitIsColimit S⟩
  have hcomp : colimit.desc S.arrows.diagram S.arrows.cocone =
      e.hom ≫ sieveColimitInclusion S := by
    apply colimit.hom_ext
    intro d
    rw [colimit.ι_desc]
    ext y
    have hi : colimit.ι S.arrows.diagram d ≫ e.hom = (sieveColimitCocone S).ι.app d :=
      colimit.isoColimitCocone_ι_hom ⟨sieveColimitCocone S, sieveColimitIsColimit S⟩ d
    have hiy := congrArg (fun k : S.arrows.diagram.obj d ⟶ sieveColimit S ↦ k y) hi
    change d.obj.hom y = (sieveColimitInclusion S) ((colimit.ι S.arrows.diagram d ≫ e.hom) y)
    rw [hiy]
    rfl
  have : Mono (sieveColimitInclusion S) :=
    (mono_iff_injective (sieveColimitInclusion S)).mpr (sieveColimitInclusion_injective S)
  rw [hcomp]
  exact mono_comp e.hom (sieveColimitInclusion S)

/-- Open sets in `CGWHCat.sieveColimit S` are precisely sets whose preimage under every cocone
leg `(sieveColimitCocone S).ι.app d` is open. -/
theorem sieveColimit_isOpen_iff {X : CGWHCat.{u, u}} (S : Sieve X) (U : Set (sieveColimit S)) :
    IsOpen U ↔ ∀ (Y : CGWHCat.{u, u}) (f : Y ⟶ X) (hf : S f),
      IsOpen ((sieveColimitCocone S).ι.app ⟨Over.mk f, hf⟩ ⁻¹' U) := by
  let U' : Set (TopCat.sieveColimit (S.functorPushforward cgwhToTop)) := U
  change IsOpen U' ↔ _
  rw [show (TopCat.sieveColimit (S.functorPushforward cgwhToTop)).str = _ from
    sieveColimit_topology_eq S]
  have hsup :
      IsOpen[⨆ d : S.arrows.category,
        TopologicalSpace.coinduced (sieveColimitLegFun S d)
          (inferInstanceAs (TopologicalSpace d.obj.left))] U' ↔
        ∀ d : S.arrows.category, IsOpen (sieveColimitLegFun S d ⁻¹' U') := by
    simp_rw [isOpen_iSup_iff, isOpen_coinduced]
  rw [hsup]
  exact ⟨fun h Y f hf ↦ h ⟨Over.mk f, hf⟩, fun h d ↦ h d.obj.left d.obj.hom d.property⟩

/-- A sieve `S` on `X : CGWHCat.{u, u}` is effective epimorphic iff
`CGWHCat.sieveColimitInclusion S` is an isomorphism. -/
theorem sieveColimit_effectiveEpimorphic_iff {X : CGWHCat.{u, u}} (S : Sieve X) :
    S.EffectiveEpimorphic ↔ IsIso (sieveColimitInclusion S) := by
  have hfac : (sieveColimitIsColimit S).desc S.arrows.cocone = sieveColimitInclusion S :=
    ((sieveColimitIsColimit S).uniq S.arrows.cocone (sieveColimitInclusion S)
      fun _ ↦ by ext; rfl).symm
  refine ⟨fun ⟨hc⟩ ↦ ?_, fun hiso ↦ ?_⟩
  · let e : sieveColimit S ≅ S.arrows.cocone.pt :=
      (sieveColimitIsColimit S).coconePointUniqueUpToIso hc
    have heq : e.hom = sieveColimitInclusion S := by
      rw [← hfac]
      exact (sieveColimitIsColimit S).uniq S.arrows.cocone e.hom fun d ↦
        (sieveColimitIsColimit S).comp_coconePointUniqueUpToIso_hom hc d
    exact heq ▸ inferInstanceAs (IsIso e.hom)
  · have hiso_desc : IsIso ((sieveColimitIsColimit S).desc S.arrows.cocone) := by
      rw [hfac]; exact hiso
    exact ⟨IsColimit.ofIsoColimit (sieveColimitIsColimit S)
      (Cocone.ext (asIso ((sieveColimitIsColimit S).desc S.arrows.cocone))
        fun d ↦ (sieveColimitIsColimit S).fac S.arrows.cocone d)⟩

/-- A sieve `S` on `X : CGWHCat.{u, u}` is effective epimorphic iff
`CGWHCat.sieveColimitInclusion S` is a homeomorphism. -/
theorem sieveColimit_effectiveEpimorphic_iff_isHomeomorph {X : CGWHCat.{u, u}} (S : Sieve X) :
    S.EffectiveEpimorphic ↔ IsHomeomorph (sieveColimitInclusion S) :=
  (sieveColimit_effectiveEpimorphic_iff S).trans (isIso_iff_isHomeomorph _)

private lemma sieve_effectiveEpimorphic_mono {X : CGWHCat.{u, u}} {S₁ S₂ : Sieve X}
    (hle : S₁ ≤ S₂) (h₁ : S₁.EffectiveEpimorphic) : S₂.EffectiveEpimorphic := by
  rw [sieveColimit_effectiveEpimorphic_iff] at h₁ ⊢
  let e : sieveColimit S₁ ≃ₜ X := homeoOfIso (asIso (sieveColimitInclusion S₁))
  have hinj₂ : Function.Injective (sieveColimitInclusion S₂) := sieveColimitInclusion_injective S₂
  have hbij : Function.Bijective (sieveColimitInclusion S₂) := by
    refine ⟨hinj₂, fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := e.surjective x
    obtain ⟨W, h, ⟨Y, f, g, hf, rfl⟩, w, hw⟩ := y.2
    exact ⟨⟨x, ⟨cgwhToTop.obj Y, cgwhToTop.map f,
      Sieve.image_mem_functorPushforward cgwhToTop S₂ (hle _ hf), g w, hw.trans hy⟩⟩, rfl⟩
  rw [isIso_iff_isHomeomorph]
  have hopen : IsOpenMap (sieveColimitInclusion S₂) := fun U hU ↦ by
    rw [sieveColimit_isOpen_iff] at hU
    have hpre : IsOpen (sieveColimitInclusion S₁ ⁻¹' (sieveColimitInclusion S₂ '' U)) := by
      rw [sieveColimit_isOpen_iff]
      intro Y f hf
      have heq : (sieveColimitCocone S₁).ι.app ⟨Over.mk f, hf⟩ ⁻¹'
          (sieveColimitInclusion S₁ ⁻¹' (sieveColimitInclusion S₂ '' U)) =
          (sieveColimitCocone S₂).ι.app ⟨Over.mk f, hle _ hf⟩ ⁻¹' U := by
        ext y; constructor
        · rintro ⟨w, hwU, hwy⟩
          have h0 : sieveColimitInclusion S₁ ((sieveColimitCocone S₁).ι.app ⟨Over.mk f, hf⟩ y) =
              f y := rfl
          have h1 : sieveColimitInclusion S₂ w = f y := hwy.trans h0
          have h2 : sieveColimitInclusion S₂
              ((sieveColimitCocone S₂).ι.app ⟨Over.mk f, hle _ hf⟩ y) = f y := rfl
          have hw_eq : w = (sieveColimitCocone S₂).ι.app ⟨Over.mk f, hle _ hf⟩ y :=
            hinj₂ (h1.trans h2.symm)
          exact show (sieveColimitCocone S₂).ι.app ⟨Over.mk f, hle _ hf⟩ y ∈ U from hw_eq ▸ hwU
        · intro hy; exact ⟨_, hy, rfl⟩
      exact heq ▸ hU Y f (hle _ hf)
    have himg : sieveColimitInclusion S₂ '' U =
        e '' (sieveColimitInclusion S₁ ⁻¹' (sieveColimitInclusion S₂ '' U)) := by
      ext x; constructor
      · rintro ⟨w, hwU, rfl⟩
        obtain ⟨y, hy⟩ := e.surjective (sieveColimitInclusion S₂ w)
        exact ⟨y, ⟨w, hwU, hy.symm⟩, hy⟩
      · rintro ⟨y, ⟨w, hwU, hwy⟩, rfl⟩; exact ⟨w, hwU, hwy⟩
    exact himg ▸ e.isOpenMap _ hpre
  exact ((Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
    (continuous_hom (sieveColimitInclusion S₂)) hopen).isHomeomorph

end SieveColimits

/-! ### 3. Disjoint universal coproducts and closed-subspace pullbacks in `CGWHCat.{u, u}` -/

section CoproductsAndPullbacks

/-- Canonical coproduct injection `B a ⟶ CGWHCat.of (Σ a, B a)` in `CGWHCat.{u, u}`. -/
def sigmaι {α : Type u} (B : α → CGWHCat.{u, u}) (a : α) :
    B a ⟶ CGWHCat.of (Σ a, B a) :=
  fullyFaithfulCgwhToTop.preimage (TopCat.sigmaι (fun i ↦ cgwhToTop.obj (B i)) a)

/-- Pointwise evaluation of `CGWHCat.sigmaι B a`. -/
@[simp, grind =]
lemma sigmaι_apply {α : Type u} (B : α → CGWHCat.{u, u}) (a : α) (x : B a) :
    sigmaι B a x = ⟨a, x⟩ :=
  rfl

/-- Explicit coproduct cofan over `B : α → CGWHCat.{u, u}` with vertex `CGWHCat.of (Σ a, B a)`.
-/
@[simps! pt ι_app]
def sigmaCofan {α : Type u} (B : α → CGWHCat.{u, u}) : Cofan B :=
  Cofan.mk (CGWHCat.of (Σ a, B a)) (sigmaι B)

/-- `CGWHCat.sigmaCofan B` is a colimit cofan in `CGWHCat.{u, u}`. -/
def sigmaCofanIsColimit {α : Type u} (B : α → CGWHCat.{u, u}) : IsColimit (sigmaCofan B) where
  desc s := ConcreteCategory.ofHom
    ⟨fun x ↦ s.ι.app ⟨x.1⟩ x.2, continuous_sigma fun a ↦ continuous_hom (s.ι.app ⟨a⟩)⟩
  fac s j := by cases j; dsimp [sigmaCofan]; ext; rfl
  uniq s m hm := by
    ext ⟨a, x⟩
    have h := ConcreteCategory.congr_hom (hm ⟨a⟩) x
    rw [ConcreteCategory.comp_apply] at h
    exact h

/-- Canonical isomorphism `(∐ B) ≅ CGWHCat.of (Σ a, B a)` in `CGWHCat.{u, u}`. -/
noncomputable def sigmaIsoSigma {α : Type u} (B : α → CGWHCat.{u, u}) :
    (∐ B) ≅ CGWHCat.of (Σ a, B a) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (sigmaCofanIsColimit B)

/-- Precomposing `CGWHCat.sigmaIsoSigma B` with `Sigma.ι B a` gives `sigmaι B a`. -/
@[reassoc (attr := simp)]
theorem sigmaIsoSigma_hom_ι {α : Type u} (B : α → CGWHCat.{u, u}) (a : α) :
    Sigma.ι B a ≫ (sigmaIsoSigma B).hom = sigmaι B a :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (sigmaCofanIsColimit B) ⟨a⟩

/-- Pointwise evaluation of `(sigmaIsoSigma B).hom` on `Sigma.ι B a x`. -/
theorem sigmaIsoSigma_hom_ι_apply {α : Type u} (B : α → CGWHCat.{u, u}) (a : α) (x : B a) :
    (sigmaIsoSigma B).hom ((Sigma.ι B a :) x) = Sigma.mk a x := by
  have h := ConcreteCategory.congr_hom (sigmaIsoSigma_hom_ι B a) x
  rw [ConcreteCategory.comp_apply] at h
  exact h

/-- Pointwise evaluation of `(sigmaIsoSigma B).inv` on `⟨a, x⟩`. -/
theorem sigmaIsoSigma_inv_apply {α : Type u} (B : α → CGWHCat.{u, u}) (a : α) (x : B a) :
    (sigmaIsoSigma B).inv ⟨a, x⟩ = (Sigma.ι B a :) x := by
  rw [← sigmaIsoSigma_hom_ι_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, Iso.hom_inv_id, Category.comp_id]

/-- `CGWHCat.{u, u}` admits all `u`-indexed coproducts, explicitly realized by
`CGWHCat.of (Σ a, B a)`. -/
theorem hasCoproducts : HasCoproducts.{u} CGWHCat.{u, u} := fun _ ↦
  ⟨fun F ↦
    have hcol : HasColimit (Discrete.functor fun a ↦ F.obj ⟨a⟩) :=
      HasColimit.mk ⟨_, sigmaCofanIsColimit fun a ↦ F.obj ⟨a⟩⟩
    @hasColimit_of_iso _ _ _ _ _ _ hcol Discrete.natIsoFunctor⟩

/-- Every `Type u`-indexed coproduct in `CGWHCat.{u, u}` is disjoint. -/
instance instCoproductsOfShapeDisjoint (α : Type u) :
    CoproductsOfShapeDisjoint CGWHCat.{u, u} α where
  coproductDisjoint B := by
    have hmono (i : α) : Mono ((sigmaCofan B).inj i) :=
      (mono_iff_injective _).mpr fun x y h ↦ by
        change (⟨i, x⟩ : Σ a, (B a : Type u)) = ⟨i, y⟩ at h
        exact @sigma_mk_injective α (fun a ↦ (B a : Type u)) i x y h
    have hempty_of : ∀ {i j : α} (_ : i ≠ j)
        (s : PullbackCone ((sigmaCofan B).inj i) ((sigmaCofan B).inj j)) (_ : s.pt), False :=
      fun {i j} hij s x ↦ hij (by
        have h := ConcreteCategory.congr_hom s.condition x
        change (⟨i, s.fst x⟩ : Σ a, B a) = ⟨j, s.snd x⟩ at h
        exact congrArg Sigma.fst h)
    refine CoproductDisjoint.of_cofan (sigmaCofanIsColimit B)
      (fun {i j} _ ↦ PullbackCone.mk
        (isInitialPEmpty.to (B i)) (isInitialPEmpty.to (B j)) (by ext ⟨⟩))
      (fun {i j} hij ↦ PullbackCone.IsLimit.mk _
        (fun s ↦
          have : IsEmpty s.pt := ⟨hempty_of hij s⟩
          ConcreteCategory.ofHom
            ⟨fun x ↦ (hempty_of hij s x).elim,
              continuous_def.mpr fun U _ ↦ by
                rw [Set.eq_empty_of_isEmpty (_ ⁻¹' U)]
                exact isOpen_empty⟩)
        (fun s ↦ by ext x; exact (hempty_of hij s x).elim)
        (fun s ↦ by ext x; exact (hempty_of hij s x).elim)
        (fun s m _ _ ↦ by ext x; exact (hempty_of hij s x).elim))
      (fun _ ↦ isInitialPEmpty)

/-- `Type u`-indexed coproducts in `CGWHCat.{u, u}` are universal (pullback-stable). -/
instance instHasUniversalCoproductsOfShape (α : Type u) :
    HasUniversalCoproductsOfShape CGWHCat.{u, u} α := by
  rw [hasUniversalCoproductsOfShape_iff_forall_isIso_sigmaDesc]
  intro B D g _
  let eB : (∐ B) ≅ CGWHCat.of (Σ a, B a) := sigmaIsoSigma B
  let P : α → CGWHCat.{u, u} := fun a ↦ pullback g (Sigma.ι B a)
  let eP : (∐ P) ≅ CGWHCat.of (Σ a, P a) := sigmaIsoSigma P
  let Da : α → Set D :=
    fun a ↦ (eB.hom ∘ g) ⁻¹' Set.range (@Sigma.mk α (fun i ↦ (B i : Type u)) a)
  have hDa_open : ∀ a, IsOpen (Da a) := fun a ↦
    IsOpenEmbedding.sigmaMk.isOpen_range.preimage
      ((continuous_hom eB.hom).comp (continuous_hom g))
  have hDa_cgwh : ∀ a, UCGWHSpace.{u} (Da a) := fun a ↦ (hDa_open a).uCGWHSpace
  let emb (a : α) : B a ≃ₜ Set.range (@Sigma.mk α (fun i ↦ (B i : Type u)) a) :=
    (@IsOpenEmbedding.sigmaMk α (fun i ↦ (B i : Type u)) _ a).toIsEmbedding.toHomeomorph
  let bFun (a : α) : Da a → B a := fun d ↦ (emb a).symm ⟨eB.hom (g d.1), d.2⟩
  have hbFun_cont : ∀ a, Continuous (bFun a) := fun a ↦
    (emb a).symm.continuous.comp
      ((((continuous_hom eB.hom).comp (continuous_hom g)).comp
        continuous_subtype_val).subtype_mk _)
  have hmk_bFun : ∀ (a : α) (d : Da a), Sigma.mk a (bFun a d) = eB.hom (g d.1) := fun a d ↦
    Subtype.ext_iff.mp ((emb a).apply_symm_apply ⟨eB.hom (g d.1), d.2⟩)
  let ιA (a : α) : @CGWHCat.of (Da a) _ (hDa_cgwh a) ⟶ D :=
    InducedCategory.homMk (InducedCategory.homMk
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩))
  let bHom (a : α) : @CGWHCat.of (Da a) _ (hDa_cgwh a) ⟶ B a :=
    InducedCategory.homMk (InducedCategory.homMk
      (TopCat.ofHom ⟨bFun a, hbFun_cont a⟩))
  have hsq : ∀ (a : α), ιA a ≫ g = bHom a ≫ Sigma.ι B a := by
    intro a; ext d
    change g d.1 = (Sigma.ι B a) (bFun a d)
    have h1 : (Sigma.ι B a) (bFun a d) = eB.inv (Sigma.mk a (bFun a d)) :=
      (sigmaIsoSigma_inv_apply B a (bFun a d)).symm
    rw [h1, hmk_bFun a d]
    exact (eB.hom_inv_id_apply (g d.1)).symm
  let liftA (a : α) : @CGWHCat.of (Da a) _ (hDa_cgwh a) ⟶ P a :=
    pullback.lift (ιA a) (bHom a) (hsq a)
  let toSigma (d : D) : ∀ p : Σ a, B a, p = eB.hom (g d) → Σ a, P a
    | ⟨a, b⟩, h => ⟨a, liftA a ⟨d, ⟨b, h⟩⟩⟩
  have htoSigma : ∀ (d : D) {p₁ p₂ : Σ a, B a}
      (h₁ : p₁ = eB.hom (g d)) (h₂ : p₂ = eB.hom (g d)),
      p₁ = p₂ → toSigma d p₁ h₁ = toSigma d p₂ h₂ := by
    rintro d p₁ p₂ h₁ h₂ rfl
    rfl
  let ψFun : D → Σ a, P a := fun d ↦ toSigma d (eB.hom (g d)) rfl
  have hψFun_cont : Continuous ψFun := by
    rw [continuous_iff_continuousAt]
    intro d₀
    let a₀ : α := (eB.hom (g d₀)).1
    have hDa₀_nhds : Da a₀ ∈ nhds d₀ := (hDa_open a₀).mem_nhds ⟨(eB.hom (g d₀)).2, rfl⟩
    let loc : Da a₀ → Σ a, P a := fun d ↦ ⟨a₀, liftA a₀ d⟩
    have hloc_cont : Continuous loc :=
      (continuous_sigmaMk (i := a₀)).comp (continuous_hom (liftA a₀))
    have heq_on : ∀ d : Da a₀, ψFun d.1 = loc d := fun d ↦ by
      obtain ⟨b, hb⟩ := d.2
      exact htoSigma d.1 rfl hb hb.symm
    have hψ_on : ContinuousOn ψFun (Da a₀) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : (Da a₀).domRestrict ψFun = loc := funext heq_on
      rw [hres]
      exact hloc_cont
    exact hψ_on.continuousAt hDa₀_nhds
  let ψ : D ⟶ ∐ P := ConcreteCategory.ofHom ⟨ψFun, hψFun_cont⟩ ≫ eP.inv
  let φ : (∐ P) ⟶ D := Sigma.desc fun a ↦ pullback.fst g (Sigma.ι B a)
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · apply Sigma.hom_ext
    intro a
    ext x
    have hfst : φ ((Sigma.ι P a :) x) = pullback.fst g (Sigma.ι B a) x := by
      change (Sigma.ι P a ≫ φ) x = _; rw [Sigma.ι_comp_desc]
    change ψ (φ ((Sigma.ι P a :) x)) = (Sigma.ι P a :) x
    rw [hfst]
    let d := pullback.fst g (Sigma.ι B a) x
    have heq_pb : eB.hom (g d) = Sigma.mk a (pullback.snd g (Sigma.ι B a) x) := by
      have hc : g d = (Sigma.ι B a) (pullback.snd g (Sigma.ι B a) x) :=
        ConcreteCategory.congr_hom (pullback.condition (f := g) (g := Sigma.ι B a)) x
      rw [hc]
      exact sigmaIsoSigma_hom_ι_apply B a _
    have hmem : d ∈ Da a := ⟨pullback.snd g (Sigma.ι B a) x, heq_pb.symm⟩
    have hl : liftA a ⟨d, hmem⟩ = x := by
      apply pullback_ext
      · change pullback.fst g (Sigma.ι B a) (liftA a ⟨d, hmem⟩) = d
        rw [← ConcreteCategory.comp_apply, pullback.lift_fst]; rfl
      · apply sigma_mk_injective (i := a)
        rw [← sigmaIsoSigma_hom_ι_apply B a, ← sigmaIsoSigma_hom_ι_apply B a]
        have hsnd : pullback.snd g (Sigma.ι B a) (liftA a ⟨d, hmem⟩) = bFun a ⟨d, hmem⟩ := by
          change (liftA a ≫ pullback.snd g (Sigma.ι B a)) ⟨d, hmem⟩ = _
          rw [pullback.lift_snd]
          rfl
        have h1 : (Sigma.ι B a) (pullback.snd g (Sigma.ι B a) (liftA a ⟨d, hmem⟩)) = g d := by
          rw [hsnd]
          exact (ConcreteCategory.congr_hom (hsq a) ⟨d, hmem⟩).symm
        have h2 : (Sigma.ι B a) (pullback.snd g (Sigma.ι B a) x) = g d :=
          (ConcreteCategory.congr_hom (pullback.condition (f := g) (g := Sigma.ι B a)) x).symm
        rw [h1, h2]
    have hψ_eq : ψFun d = ⟨a, liftA a ⟨d, hmem⟩⟩ :=
      htoSigma d rfl heq_pb.symm heq_pb
    change eP.inv (ψFun d) = (Sigma.ι P a :) x
    rw [hψ_eq, hl]
    exact sigmaIsoSigma_inv_apply P a x
  · ext d
    let a := (eB.hom (g d)).1
    let b := (eB.hom (g d)).2
    have hab : eB.hom (g d) = ⟨a, b⟩ := rfl
    change φ (eP.inv (toSigma d (eB.hom (g d)) rfl)) = d
    rw [htoSigma d rfl hab.symm hab]
    change φ (eP.inv ⟨a, liftA a ⟨d, ⟨b, hab.symm⟩⟩⟩) = d
    rw [sigmaIsoSigma_inv_apply]
    change (Sigma.ι P a ≫ φ) (liftA a ⟨d, ⟨b, hab.symm⟩⟩) = d
    rw [Sigma.ι_comp_desc]
    change (liftA a ≫ pullback.fst g (Sigma.ι B a)) ⟨d, ⟨b, hab.symm⟩⟩ = d
    rw [pullback.lift_fst]
    rfl

/-- `CGWHCat.{u, u}` has `u`-small universal coproducts. -/
instance instHasUniversalCoproducts : HasUniversalCoproducts.{u} CGWHCat.{u, u} :=
  fun α ↦ instHasUniversalCoproductsOfShape α

/-- The equalizer locus `{ q : WithGeneratedByTopology (CompHaus.{u}) (X × Z) | ... }` is
closed in the $k$-product `WithGeneratedByTopology (CompHaus.{u}) (X × Z)`. -/
theorem isClosed_withGeneratedByTopology_prod_eq {X Y Z : CGWHCat.{u, w}}
    (p : X ⟶ Y) (g : Z ⟶ Y) :
    IsClosed { q : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (X × Z) |
      p (WithGeneratedByTopology.equiv q).1 = g (WithGeneratedByTopology.equiv q).2 } := by
  let φ : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (X × Z) → Y × Y := fun q ↦
    (p (WithGeneratedByTopology.equiv q).1, g (WithGeneratedByTopology.equiv q).2)
  have hφ : Continuous φ :=
    ((continuous_hom p).comp (continuous_fst.comp WithGeneratedByTopology.continuous_equiv)).prodMk
      ((continuous_hom g).comp (continuous_snd.comp WithGeneratedByTopology.continuous_equiv))
  have hdiag : IsKClosed.{u} (Set.diagonal Y) :=
    uWeakHausdorffSpace_iff_isKClosed_diagonal.mp inferInstance
  have heq : { q : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (X × Z) |
      p (WithGeneratedByTopology.equiv q).1 = g (WithGeneratedByTopology.equiv q).2 } =
      φ ⁻¹' Set.diagonal Y := by
    ext q
    simp [φ, Set.diagonal]
  rw [heq]
  exact isKClosed_iff_isClosed.mp (hdiag.preimage hφ)

/-- The closed subspace of `WithGeneratedByTopology (CompHaus.{u}) (X × Z)` cut out by
`p q.1 = g q.2` is `u`-CGWH. -/
instance instUCGWHSpacePullbackSubtype {X Y Z : CGWHCat.{u, w}} (p : X ⟶ Y) (g : Z ⟶ Y) :
    UCGWHSpace.{u} { q : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (X × Z) //
      p (WithGeneratedByTopology.equiv q).1 = g (WithGeneratedByTopology.equiv q).2 } :=
  (isClosed_withGeneratedByTopology_prod_eq p g).uCGWHSpace

/-- First projection from the explicit $k$-product pullback subspace in `CGWHCat.{u, w}`. -/
def pullbackFst {X Y Z : CGWHCat.{u, w}} (p : X ⟶ Y) (g : Z ⟶ Y) :
    CGWHCat.of { q : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (X × Z) //
      p (WithGeneratedByTopology.equiv q).1 = g (WithGeneratedByTopology.equiv q).2 } ⟶ X :=
  ConcreteCategory.ofHom ⟨fun q ↦ (WithGeneratedByTopology.equiv q.1).1,
    continuous_fst.comp (WithGeneratedByTopology.continuous_equiv.comp continuous_subtype_val)⟩

/-- Second projection from the explicit $k$-product pullback subspace in `CGWHCat.{u, w}`. -/
def pullbackSnd {X Y Z : CGWHCat.{u, w}} (p : X ⟶ Y) (g : Z ⟶ Y) :
    CGWHCat.of { q : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (X × Z) //
      p (WithGeneratedByTopology.equiv q).1 = g (WithGeneratedByTopology.equiv q).2 } ⟶ Z :=
  ConcreteCategory.ofHom ⟨fun q ↦ (WithGeneratedByTopology.equiv q.1).2,
    continuous_snd.comp (WithGeneratedByTopology.continuous_equiv.comp continuous_subtype_val)⟩

/-- Explicit pullback cone over `p : X ⟶ Y` and `g : Z ⟶ Y` in `CGWHCat.{u, w}`. -/
def pullbackCone {X Y Z : CGWHCat.{u, w}} (p : X ⟶ Y) (g : Z ⟶ Y) : PullbackCone p g :=
  PullbackCone.mk (pullbackFst p g) (pullbackSnd p g) (by ext q; exact q.2)

/-- `CGWHCat.pullbackCone p g` is a limit pullback cone in `CGWHCat.{u, w}`. -/
def pullbackConeIsLimit {X Y Z : CGWHCat.{u, w}} (p : X ⟶ Y) (g : Z ⟶ Y) :
    IsLimit (pullbackCone p g) :=
  PullbackCone.IsLimit.mk _
    (fun s ↦ ConcreteCategory.ofHom
      ⟨fun t ↦ ⟨WithGeneratedByTopology.equiv.symm (s.fst t, s.snd t),
        ConcreteCategory.congr_hom s.condition t⟩,
       ((IsGeneratedBy.equiv_symm_comp_continuous_iff (X := fun K : CompHaus.{u} ↦ K)
         (fun t ↦ (s.fst t, s.snd t))).mpr
           ((continuous_hom s.fst).prodMk (continuous_hom s.snd))).subtype_mk _⟩)
    (fun _ ↦ by ext; rfl) (fun _ ↦ by ext; rfl) (fun _ _ hm₁ hm₂ ↦ by
      ext t
      apply (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)).injective
      apply Prod.ext
      · exact ConcreteCategory.congr_hom hm₁ t
      · exact ConcreteCategory.congr_hom hm₂ t)

/-- Canonical isomorphism identifying `pullback p g` in `CGWHCat.{u, w}` with the closed subspace
`{ q : WithGeneratedByTopology (CompHaus.{u}) (X × Z) // p q.1 = g q.2 }` of the $k$-product. -/
noncomputable def pullbackIsoWithGeneratedByProdSubtype {X Y Z : CGWHCat.{u, w}}
    (p : X ⟶ Y) (g : Z ⟶ Y) :
    pullback p g ≅
      CGWHCat.of { q : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (X × Z) //
        p (WithGeneratedByTopology.equiv q).1 = g (WithGeneratedByTopology.equiv q).2 } :=
  (pullback.isLimit p g).conePointUniqueUpToIso (pullbackConeIsLimit p g)

/-- Compatibility of `(pullbackIsoWithGeneratedByProdSubtype p g).inv` with `pullback.fst`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoWithGeneratedByProdSubtype_inv_fst {X Y Z : CGWHCat.{u, w}}
    (p : X ⟶ Y) (g : Z ⟶ Y) :
    (pullbackIsoWithGeneratedByProdSubtype p g).inv ≫ pullback.fst p g = pullbackFst p g :=
  (pullback.isLimit p g).conePointUniqueUpToIso_inv_comp (pullbackConeIsLimit p g)
    WalkingCospan.left

/-- Compatibility of `(pullbackIsoWithGeneratedByProdSubtype p g).inv` with `pullback.snd`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoWithGeneratedByProdSubtype_inv_snd {X Y Z : CGWHCat.{u, w}}
    (p : X ⟶ Y) (g : Z ⟶ Y) :
    (pullbackIsoWithGeneratedByProdSubtype p g).inv ≫ pullback.snd p g = pullbackSnd p g :=
  (pullback.isLimit p g).conePointUniqueUpToIso_inv_comp (pullbackConeIsLimit p g)
    WalkingCospan.right

/-- Compatibility of `(pullbackIsoWithGeneratedByProdSubtype p g).hom` with `pullback.fst`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoWithGeneratedByProdSubtype_hom_fst {X Y Z : CGWHCat.{u, w}}
    (p : X ⟶ Y) (g : Z ⟶ Y) :
    (pullbackIsoWithGeneratedByProdSubtype p g).hom ≫ pullbackFst p g = pullback.fst p g := by
  rw [← Iso.eq_inv_comp, pullbackIsoWithGeneratedByProdSubtype_inv_fst]

/-- Compatibility of `(pullbackIsoWithGeneratedByProdSubtype p g).hom` with `pullback.snd`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoWithGeneratedByProdSubtype_hom_snd {X Y Z : CGWHCat.{u, w}}
    (p : X ⟶ Y) (g : Z ⟶ Y) :
    (pullbackIsoWithGeneratedByProdSubtype p g).hom ≫ pullbackSnd p g = pullback.snd p g := by
  rw [← Iso.eq_inv_comp, pullbackIsoWithGeneratedByProdSubtype_inv_snd]

/-- Pointwise evaluation of `(pullbackIsoWithGeneratedByProdSubtype p g).hom`. -/
theorem pullbackIsoWithGeneratedByProdSubtype_hom_apply {X Y Z : CGWHCat.{u, w}}
    {p : X ⟶ Y} {g : Z ⟶ Y} (q : ↥(pullback p g)) :
    (pullbackIsoWithGeneratedByProdSubtype p g).hom q =
      ⟨WithGeneratedByTopology.equiv.symm (pullback.fst p g q, pullback.snd p g q),
        ConcreteCategory.congr_hom (pullback.condition (f := p) (g := g)) q⟩ := by
  apply Subtype.ext
  apply (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)).injective
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (pullbackIsoWithGeneratedByProdSubtype_hom_fst p g) q
  · exact ConcreteCategory.congr_hom (pullbackIsoWithGeneratedByProdSubtype_hom_snd p g) q

end CoproductsAndPullbacks

/-! ### 4. Strickland's pullback theorem and effective epimorphisms in `CGWHCat.{u, u}` -/

section Strickland

/-- **Strickland's theorem (left projection)**: if `p : X ⟶ Y` in `CGWHCat.{u, u}` is a
topological quotient map, then for every `g : Z ⟶ Y` in `CGWHCat.{u, u}`, `pullback.fst g p` is
a topological quotient map. -/
theorem isQuotientMap_pullback_fst {X Y Z : CGWHCat.{u, u}} {p : X ⟶ Y} (hp : IsQuotientMap p)
    (g : Z ⟶ Y) :
    IsQuotientMap (pullback.fst g p) := by
  let KFam : CompHaus.{u} → Type u := fun K ↦ K
  let prodMap := WithGeneratedByTopology.prodMap KFam (id : Z → Z) p
    continuous_id hp.continuous
  have hprod : IsQuotientMap prodMap :=
    IsQuotientMap.id.withGeneratedByTopology_prodMap hp
  let Γ : Set (WithGeneratedByTopology KFam (Z × Y)) :=
    { q | g (WithGeneratedByTopology.equiv q).1 = (WithGeneratedByTopology.equiv q).2 }
  have hΓ_closed : IsClosed Γ := by
    have heq : Γ = { q : WithGeneratedByTopology KFam (Z × Y) |
        g (WithGeneratedByTopology.equiv q).1 =
          (𝟙 Y) (WithGeneratedByTopology.equiv q).2 } := rfl
    rw [heq]
    exact isClosed_withGeneratedByTopology_prod_eq g (𝟙 Y)
  have hres : IsQuotientMap (Γ.restrictPreimage prodMap) :=
    hprod.restrictPreimage_isClosed hΓ_closed
  have hpre_eq : prodMap ⁻¹' Γ =
      { q : WithGeneratedByTopology KFam (Z × X) |
        g (WithGeneratedByTopology.equiv q).1 = p (WithGeneratedByTopology.equiv q).2 } := by
    ext q; rfl
  let eDom : { q : WithGeneratedByTopology KFam (Z × X) //
        g (WithGeneratedByTopology.equiv q).1 = p (WithGeneratedByTopology.equiv q).2 } ≃ₜ
      (prodMap ⁻¹' Γ) :=
    Homeomorph.setCongr hpre_eq.symm
  let eCod : Γ ≃ₜ Z :=
    { toFun := fun q ↦ (WithGeneratedByTopology.equiv q.1).1
      invFun := fun z ↦ ⟨WithGeneratedByTopology.equiv.symm (z, g z), rfl⟩
      left_inv := fun ⟨q, hq⟩ ↦ by
        apply Subtype.ext
        apply (WithGeneratedByTopology.equiv (X := KFam)).injective
        exact Prod.ext rfl hq
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.comp
        (WithGeneratedByTopology.continuous_equiv.comp continuous_subtype_val)
      continuous_invFun := ((IsGeneratedBy.equiv_symm_comp_continuous_iff (X := KFam)
        (fun z ↦ (z, g z))).mpr (continuous_id.prodMk (continuous_hom g))).subtype_mk _ }
  let ePb := homeoOfIso (pullbackIsoWithGeneratedByProdSubtype g p)
  have hfac : ⇑(pullback.fst g p) =
      ⇑eCod ∘ Γ.restrictPreimage prodMap ∘ ⇑eDom ∘ ⇑ePb := by
    ext x
    exact (ConcreteCategory.congr_hom
      (pullbackIsoWithGeneratedByProdSubtype_hom_fst g p) x).symm
  rw [hfac]
  exact eCod.isQuotientMap.comp (hres.comp (eDom.isQuotientMap.comp ePb.isQuotientMap))

/-- **Strickland's theorem (right projection)**: if `p : X ⟶ Y` in `CGWHCat.{u, u}` is a
topological quotient map, then for every `g : Z ⟶ Y` in `CGWHCat.{u, u}`, `pullback.snd p g` is
a topological quotient map. -/
theorem isQuotientMap_pullback_snd {X Y Z : CGWHCat.{u, u}} {p : X ⟶ Y} (hp : IsQuotientMap p)
    (g : Z ⟶ Y) :
    IsQuotientMap (pullback.snd p g) := by
  let e := homeoOfIso (pullbackSymmetry p g)
  have hfac : ⇑(pullback.snd p g) = ⇑(pullback.fst g p) ∘ ⇑e := by
    ext x
    exact congrArg (fun k : pullback p g ⟶ Z ↦ k x)
      (pullbackSymmetry_hom_comp_fst p g).symm
  rw [hfac]
  exact (isQuotientMap_pullback_fst hp g).comp e.isQuotientMap

/-- For any morphism `p : X ⟶ Y` in `CGWHCat.{u, u}`, the topological quotient
`Quotient (Setoid.ker p)` is `u`-CGWH. -/
instance instUCGWHSpaceQuotientKer {X Y : CGWHCat.{u, u}} (p : X ⟶ Y) :
    UCGWHSpace.{u} (Quotient (Setoid.ker p)) := by
  have hcg : UCompactlyGeneratedSpace.{u} (Quotient (Setoid.ker p)) :=
    (isQuotientMap_quotient_mk' (s := Setoid.ker p)).uCompactlyGeneratedSpace
  have hdiag : IsKClosed.{u} (Set.diagonal Y) :=
    uWeakHausdorffSpace_iff_isKClosed_diagonal.mp inferInstance
  let p₂ : C(X × X, Y × Y) := ⟨fun q ↦ (p q.1, p q.2),
    ((continuous_hom p).comp continuous_fst).prodMk ((continuous_hom p).comp continuous_snd)⟩
  have hrel : IsKClosed.{u} { q : X × X | (Setoid.ker p).r q.1 q.2 } := by
    have heq : { q : X × X | (Setoid.ker p).r q.1 q.2 } = p₂ ⁻¹' Set.diagonal Y := by
      ext ⟨x₁, x₂⟩; rfl
    rw [heq]
    exact hdiag.preimage p₂.continuous
  have hwh : UWeakHausdorffSpace.{u} (Quotient (Setoid.ker p)) :=
    uWeakHausdorffSpace_quotient_of_isKClosed_rel (Setoid.ker p) hrel
  exact ⟨⟩

/-- The topological quotient `CGWHCat.of (Quotient (Setoid.ker p))` computes the coequalizer of
the kernel pair `pullback p p ⇉ X` in `CGWHCat.{u, u}`. -/
noncomputable def isColimitCoforkQuotientKer {X Y : CGWHCat.{u, u}} (p : X ⟶ Y) :
    IsColimit (Cofork.ofπ
      (ConcreteCategory.ofHom ⟨Quotient.mk (Setoid.ker p), continuous_quotient_mk'⟩ :
        X ⟶ CGWHCat.of (Quotient (Setoid.ker p)))
      (by
        ext x
        exact Quotient.sound
          (ConcreteCategory.congr_hom (pullback.condition (f := p) (g := p)) x)) :
      Cofork (pullback.fst p p) (pullback.snd p p)) :=
  Cofork.IsColimit.mk _
    (fun s ↦ ConcreteCategory.ofHom
      ⟨Quotient.lift s.π (fun a b hab ↦ by
        let l : CGWHCat.of.{u, u} PUnit.{u + 1} ⟶ pullback p p :=
          pullback.lift (const a) (const b) (by ext; exact hab)
        have h1 : (l ≫ pullback.fst p p ≫ s.π) PUnit.unit = s.π a := by
          rw [← Category.assoc, pullback.lift_fst]; rfl
        have h2 : (l ≫ pullback.snd p p ≫ s.π) PUnit.unit = s.π b := by
          rw [← Category.assoc, pullback.lift_snd]; rfl
        exact h1.symm.trans ((ConcreteCategory.congr_hom (l ≫= s.condition) PUnit.unit).trans h2)),
      (isQuotientMap_quotient_mk' (s := Setoid.ker p)).continuous_iff.mpr
        (continuous_hom s.π)⟩)
    (fun s ↦ by ext; rfl)
    (fun s m hm ↦ by
      ext q
      induction q using Quotient.inductionOn with
      | _ x => exact ConcreteCategory.congr_hom hm x)

private lemma factorsThrough_of_ker {X Y W : CGWHCat.{u, u}} (p : X ⟶ Y) (e : X ⟶ W)
    (h : ∀ {Z : CGWHCat.{u, u}} (g₁ g₂ : Z ⟶ X), g₁ ≫ p = g₂ ≫ p → g₁ ≫ e = g₂ ≫ e) :
    Function.FactorsThrough e p := fun a b hab ↦
  congrArg (fun k : CGWHCat.of.{u, u} PUnit.{u + 1} ⟶ W ↦ k PUnit.unit)
    (h (const a) (const b) (by ext; exact hab))

private noncomputable def effectiveEpiStructOfQuotientMap {X Y : CGWHCat.{u, u}} (p : X ⟶ Y)
    (hp : IsQuotientMap p) : EffectiveEpiStruct p where
  desc e h := ConcreteCategory.ofHom <|
    hp.lift (ConcreteCategory.hom (C := CGWHCat.{u, u}) e) (factorsThrough_of_ker p e h)
  fac e h := ConcreteCategory.hom_ext _ _ fun x ↦ by
    change (hp.lift (ConcreteCategory.hom (C := CGWHCat.{u, u}) e)
      (factorsThrough_of_ker p e h) ∘ p) x = e x
    rw [← ContinuousMap.coe_comp, hp.lift_comp]
  uniq e h g hm := by
    ext y
    obtain ⟨x, rfl⟩ := hp.surjective y
    have h1 : g (p x) = e x := ConcreteCategory.congr_hom hm x
    have h2 : (ConcreteCategory.ofHom (hp.lift (ConcreteCategory.hom (C := CGWHCat.{u, u}) e)
        (factorsThrough_of_ker p e h)) : Y ⟶ _) (p x) = e x := by
      change (hp.lift (ConcreteCategory.hom (C := CGWHCat.{u, u}) e)
        (factorsThrough_of_ker p e h) ∘ p) x = e x
      rw [← ContinuousMap.coe_comp, hp.lift_comp]
    exact h1.trans h2.symm

/-- In `CGWHCat.{u, u}`, effective epimorphisms are precisely topological quotient maps. -/
theorem effectiveEpi_iff_isQuotientMap {X Y : CGWHCat.{u, u}} (p : X ⟶ Y) :
    EffectiveEpi p ↔ IsQuotientMap p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ⟨⟨effectiveEpiStructOfQuotientMap p hp⟩⟩⟩
  let q : X ⟶ CGWHCat.of (Quotient (Setoid.ker p)) :=
    ConcreteCategory.ofHom ⟨Quotient.mk (Setoid.ker p), continuous_quotient_mk'⟩
  let hk : IsColimit (Cofork.ofπ p pullback.condition) := (regularEpiOfEffectiveEpi p).isColimit
  let hq : IsColimit (Cofork.ofπ q _) := isColimitCoforkQuotientKer p
  let e : CGWHCat.of (Quotient (Setoid.ker p)) ≅ Y := hq.coconePointUniqueUpToIso hk
  have heq : ⇑p = ⇑(homeoOfIso e) ∘ ⇑q := by
    ext x
    have hcomp : q ≫ e.hom = p := hq.comp_coconePointUniqueUpToIso_hom hk WalkingParallelPair.one
    exact (congrArg (fun k : X ⟶ Y ↦ k x) hcomp).symm
  rw [heq]
  exact (homeoOfIso e).isQuotientMap.comp (isQuotientMap_quotient_mk' (s := Setoid.ker p))

/-- In `CGWHCat.{u, u}`, universal effective epimorphisms are precisely topological quotient maps.
-/
theorem universalEffectiveEpi_iff_isQuotientMap {X Y : CGWHCat.{u, u}} (p : X ⟶ Y) :
    UniversalEffectiveEpi p ↔ IsQuotientMap p := by
  refine ⟨fun hp ↦ (effectiveEpi_iff_isQuotientMap p).mp inferInstance, fun hp ↦ ?_⟩
  rw [universalEffectiveEpi_iff_forall_pullback_fst]
  intro Z g
  exact (effectiveEpi_iff_isQuotientMap (pullback.fst g p)).mpr (isQuotientMap_pullback_fst hp g)

/-- In `CGWHCat.{u, u}`, universal effective epimorphisms coincide with effective epimorphisms. -/
theorem universalEffectiveEpi_iff_effectiveEpi {X Y : CGWHCat.{u, u}} (p : X ⟶ Y) :
    UniversalEffectiveEpi p ↔ EffectiveEpi p :=
  (universalEffectiveEpi_iff_isQuotientMap p).trans (effectiveEpi_iff_isQuotientMap p).symm

end Strickland

/-! ### 5. Canonical topology and Grothendieck pretopology on `CGWHCat.{u, u}` -/

section CanonicalBasis

/-- A sieve `S` on `X : CGWHCat.{u, u}` is effective epimorphic iff `S` contains a `Type u`-indexed
family `(f i : A i ⟶ X)` whose coproduct map `Sigma.desc f` is a topological quotient map. -/
theorem sieve_effectiveEpimorphic_iff_exists_sigma {X : CGWHCat.{u, u}} (S : Sieve X) :
    S.EffectiveEpimorphic ↔
      ∃ (ι : Type u) (A : ι → CGWHCat.{u, u}) (f : ∀ i, A i ⟶ X),
        (∀ i, S (f i)) ∧ IsQuotientMap (Sigma.desc f) := by
  refine ⟨fun hS ↦ ?_, fun ⟨ι, A, f, hfS, hq⟩ ↦ ?_⟩
  · have hiso : IsIso (sieveColimitInclusion S) :=
      (sieveColimit_effectiveEpimorphic_iff S).mp hS
    let e : sieveColimit S ≃ₜ X := homeoOfIso (asIso (sieveColimitInclusion S))
    have hsurj : ∀ x : X, ∃ (Y : CGWHCat.{u, u}) (f : Y ⟶ X), S f ∧ ∃ y : Y, f y = x := fun x ↦ by
      obtain ⟨W, h, ⟨Y, f, g, hf, rfl⟩, w, hw⟩ := (e.symm x).2
      exact ⟨Y, f, hf, g w, hw.trans (e.apply_symm_apply x)⟩
    choose Yx fx hfx yx hyx using hsurj
    have hnonopen : ∀ V : {V : Set X // ¬ IsOpen V},
        ∃ (Y : CGWHCat.{u, u}) (f : Y ⟶ X), S f ∧ ¬ IsOpen (f ⁻¹' V.1) := fun ⟨V, hV⟩ ↦ by
      have hnot : ¬ IsOpen (sieveColimitInclusion S ⁻¹' V) :=
        fun hpre ↦ hV (e.isQuotientMap.isOpen_preimage.mp hpre)
      rw [sieveColimit_isOpen_iff] at hnot
      push Not at hnot
      obtain ⟨Y, f, hf, hnf⟩ := hnot
      exact ⟨Y, f, hf, hnf⟩
    choose YV fV hfV hnfV using hnonopen
    let ι : Type u := X ⊕ {V : Set X // ¬ IsOpen V}
    let A : ι → CGWHCat.{u, u} := fun i ↦ Sum.casesOn i Yx YV
    let f : ∀ i, A i ⟶ X := fun i ↦ Sum.casesOn i fx fV
    refine ⟨ι, A, f, fun i ↦ by cases i with | inl x => exact hfx x | inr V => exact hfV V,
      (isQuotientMap_iff _).mpr ⟨⟨?_⟩, fun x ↦ ?_⟩⟩
    · ext V
      refine ⟨fun hV ↦ hV.preimage (continuous_hom (Sigma.desc f)), fun hpre ↦ ?_⟩
      by_contra hnot
      have hi : f (Sum.inr ⟨V, hnot⟩) ⁻¹' V =
          Sigma.ι A (Sum.inr ⟨V, hnot⟩) ⁻¹' (Sigma.desc f ⁻¹' V) := by
        ext z; simp
      exact hnfV ⟨V, hnot⟩
        (hi ▸ hpre.preimage (continuous_hom (Sigma.ι A (Sum.inr ⟨V, hnot⟩))))
    · refine ⟨Sigma.ι A (Sum.inl x) (yx x), ?_⟩
      change (Sigma.ι A (Sum.inl x) ≫ Sigma.desc f) (yx x) = x
      rw [colimit.ι_desc]
      exact hyx x
  · have hof : (Sieve.ofArrows A f).EffectiveEpimorphic :=
      (Sieve.ofArrows_effectiveEpimorphic_iff_sigmaDesc A f).mpr
        ((effectiveEpi_iff_isQuotientMap _).mpr hq)
    refine sieve_effectiveEpimorphic_mono ?_ hof
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact hfS i

/-- In `CGWHCat.{u, u}`, every colimit sieve is universal: `S.EffectiveEpimorphic` holds iff `S`
belongs to the canonical Grothendieck topology `Sheaf.canonicalTopology CGWHCat.{u, u} X`. -/
theorem effectiveEpimorphic_iff_mem_canonicalTopology {X : CGWHCat.{u, u}} (S : Sieve X) :
    S.EffectiveEpimorphic ↔ S ∈ Sheaf.canonicalTopology CGWHCat.{u, u} X := by
  refine ⟨fun hS ↦ ?_,
    fun hS ↦ PaperLib.CategoryTheory.Sheaf.effectiveEpimorphic_of_mem_canonicalTopology hS⟩
  obtain ⟨ι, A, f, hfS, hq⟩ := (sieve_effectiveEpimorphic_iff_exists_sigma S).mp hS
  have hcov : Sieve.ofArrows A f ∈ Sheaf.canonicalTopology CGWHCat.{u, u} X :=
    (Sheaf.ofArrows_mem_canonicalTopology_iff_universalEffectiveEpi_sigmaDesc A f).mpr
      ((universalEffectiveEpi_iff_isQuotientMap _).mpr hq)
  have hle : Sieve.ofArrows A f ≤ S := by
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact hfS i
  exact (Sheaf.canonicalTopology CGWHCat.{u, u}).superset_covering hle hcov

/-- A sieve `S` on `X : CGWHCat.{u, u}` belongs to `Sheaf.canonicalTopology CGWHCat.{u, u} X` iff
`S` contains a `Type u`-indexed family `(f i : A i ⟶ X)` whose coproduct map `Sigma.desc f` is a
topological quotient map. -/
theorem mem_canonicalTopology_iff_exists_sigma {X : CGWHCat.{u, u}} (S : Sieve X) :
    S ∈ Sheaf.canonicalTopology CGWHCat.{u, u} X ↔
      ∃ (ι : Type u) (A : ι → CGWHCat.{u, u}) (f : ∀ i, A i ⟶ X),
        (∀ i, S (f i)) ∧ IsQuotientMap (Sigma.desc f) :=
  (effectiveEpimorphic_iff_mem_canonicalTopology S).symm.trans
    (sieve_effectiveEpimorphic_iff_exists_sigma S)

/-- `Sieve.ofArrows A f` in `CGWHCat.{u, u}` is effective epimorphic iff `Sigma.desc f` is a
topological quotient map. -/
theorem ofArrows_effectiveEpimorphic_iff {X : CGWHCat.{u, u}} {ι : Type u}
    (A : ι → CGWHCat.{u, u}) (f : ∀ i, A i ⟶ X) :
    (Sieve.ofArrows A f).EffectiveEpimorphic ↔ IsQuotientMap (Sigma.desc f) :=
  (Sieve.ofArrows_effectiveEpimorphic_iff_sigmaDesc A f).trans
    (effectiveEpi_iff_isQuotientMap (Sigma.desc f))

/-- `Sieve.ofArrows A f` in `CGWHCat.{u, u}` belongs to `Sheaf.canonicalTopology CGWHCat.{u, u} X`
iff `Sigma.desc f` is a topological quotient map. -/
theorem ofArrows_mem_canonicalTopology_iff {X : CGWHCat.{u, u}} {ι : Type u}
    (A : ι → CGWHCat.{u, u}) (f : ∀ i, A i ⟶ X) :
    Sieve.ofArrows A f ∈ Sheaf.canonicalTopology CGWHCat.{u, u} X ↔
      IsQuotientMap (Sigma.desc f) := by
  rw [Sheaf.ofArrows_mem_canonicalTopology_iff_universalEffectiveEpi_sigmaDesc,
    universalEffectiveEpi_iff_isQuotientMap]

/-- A principal sieve `Sieve.generate (Presieve.singleton f)` in `CGWHCat.{u, u}` belongs to
`Sheaf.canonicalTopology CGWHCat.{u, u} Y` iff `f` is a topological quotient map. -/
theorem singleton_mem_canonicalTopology_iff {X Y : CGWHCat.{u, u}} (f : X ⟶ Y) :
    Sieve.generate (Presieve.singleton f) ∈ Sheaf.canonicalTopology CGWHCat.{u, u} Y ↔
      IsQuotientMap f :=
  (PaperLib.CategoryTheory.Sheaf.singleton_mem_canonicalTopology_iff f).trans
    (universalEffectiveEpi_iff_isQuotientMap f)

/-- The canonical Grothendieck pretopology on `CGWHCat.{u, u}` consisting of `Type u`-indexed
families `(f i : A i ⟶ X)` whose coproduct map `Sigma.desc f` is a topological quotient map. -/
noncomputable def canonicalBasis : Pretopology CGWHCat.{u, u} :=
  Pretopology.universalEffectiveEpiCoproduct.{u} CGWHCat.{u, u}

/-- Definitional formula for `CGWHCat.canonicalBasis`. -/
lemma canonicalBasis_def :
    canonicalBasis.{u} = Pretopology.universalEffectiveEpiCoproduct.{u} CGWHCat.{u, u} :=
  rfl

/-- Membership characterization for `CGWHCat.canonicalBasis`. -/
@[grind =]
lemma mem_canonicalBasis_iff {X : CGWHCat.{u, u}} (R : Presieve X) :
    R ∈ canonicalBasis.{u} X ↔ ∃ (ι : Type u) (A : ι → CGWHCat.{u, u}) (f : ∀ i, A i ⟶ X),
      R = Presieve.ofArrows A f ∧ IsQuotientMap (Sigma.desc f) := by
  change R ∈ Pretopology.universalEffectiveEpiCoproduct.{u} CGWHCat.{u, u} X ↔ _
  rw [Pretopology.mem_universalEffectiveEpiCoproduct_iff]
  simp_rw [universalEffectiveEpi_iff_isQuotientMap]

/-- Membership of `Presieve.ofArrows A f` in `CGWHCat.canonicalBasis`. -/
@[simp, grind =]
lemma ofArrows_mem_canonicalBasis_iff {X : CGWHCat.{u, u}} {ι : Type u}
    (A : ι → CGWHCat.{u, u}) (f : ∀ i, A i ⟶ X) :
    Presieve.ofArrows A f ∈ canonicalBasis.{u} X ↔ IsQuotientMap (Sigma.desc f) := by
  change Presieve.ofArrows A f ∈
    Pretopology.universalEffectiveEpiCoproduct.{u} CGWHCat.{u, u} X ↔ _
  rw [Pretopology.ofArrows_mem_universalEffectiveEpiCoproduct_iff,
    universalEffectiveEpi_iff_isQuotientMap]

/-- `CGWHCat.canonicalBasis.{u}` generates `Sheaf.canonicalTopology CGWHCat.{u, u}`. -/
theorem canonicalBasis_toGrothendieck_eq_canonicalTopology :
    canonicalBasis.{u}.toGrothendieck = Sheaf.canonicalTopology CGWHCat.{u, u} := by
  rw [canonicalBasis_def]
  refine
    Pretopology.universalEffectiveEpiCoproduct_toGrothendieck_eq_canonicalTopology_of_refinement
      fun X S hS ↦ ?_
  obtain ⟨ι, A, f, hfS, hq⟩ := (mem_canonicalTopology_iff_exists_sigma S).mp hS
  exact ⟨ι, A, f, hfS, (ofArrows_mem_canonicalTopology_iff A f).mpr hq⟩

end CanonicalBasis

end CGWHCat

/-! ### 6. Concrete separation witnesses -/

section ConcreteWitnesses

namespace SubspaceCollapse

/-- The collapse quotient `ℝ / ℤ` (`SubspaceCollapse SubspaceCollapse.intRange`) is `u`-CGWH
for every probe universe `u`. -/
instance instUCGWHSpaceIntRange :
    UCGWHSpace.{u} (PaperLib.SubspaceCollapse PaperLib.SubspaceCollapse.intRange) := by
  have hcg : UCompactlyGeneratedSpace.{u}
      (PaperLib.SubspaceCollapse PaperLib.SubspaceCollapse.intRange) :=
    (PaperLib.SubspaceCollapse.isQuotientMap_mk
      PaperLib.SubspaceCollapse.intRange).uCompactlyGeneratedSpace.{u}
  have hrel_closed : IsClosed
      { p : ℝ × ℝ | (PaperLib.Setoid.collapse PaperLib.SubspaceCollapse.intRange) p.1 p.2 } := by
    have heq :
        { p : ℝ × ℝ | (PaperLib.Setoid.collapse PaperLib.SubspaceCollapse.intRange) p.1 p.2 } =
        Set.diagonal ℝ ∪
          PaperLib.SubspaceCollapse.intRange ×ˢ PaperLib.SubspaceCollapse.intRange := by
      ext ⟨x, y⟩
      simp [PaperLib.Setoid.collapse_r_iff, Set.diagonal, Set.mem_prod]
    rw [heq]
    exact isClosed_diagonal.union
      (PaperLib.SubspaceCollapse.isClosed_intRange.prod
        PaperLib.SubspaceCollapse.isClosed_intRange)
  have hwh : UWeakHausdorffSpace.{u}
      (PaperLib.SubspaceCollapse PaperLib.SubspaceCollapse.intRange) :=
    uWeakHausdorffSpace_quotient_of_isKClosed_rel.{u}
      (PaperLib.Setoid.collapse PaperLib.SubspaceCollapse.intRange)
      hrel_closed.isKClosed.{u}
  exact ⟨⟩

end SubspaceCollapse

namespace CGWHCat

/-- **Positive separation witness between `CGWHCat` and `TopCat`**: the collapse quotient map
`ℝ ⟶ ℝ / ℤ` is a universal effective epimorphism generating a covering sieve in
`Sheaf.canonicalTopology CGWHCat.{0, 0}`, whereas in `TopCat.{0}` it is not a universal effective
epimorphism and does not generate a covering sieve of `Sheaf.canonicalTopology TopCat.{0}`. -/
theorem exists_nontrivial_cgwh_canonical_not_topCat_canonical :
    ∃ (X Y : CGWHCat.{0, 0}) (q : X ⟶ Y),
      Nontrivial Y ∧
      UniversalEffectiveEpi q ∧
      Sieve.generate (Presieve.singleton q) ∈ Sheaf.canonicalTopology CGWHCat.{0, 0} Y ∧
      ¬ UniversalEffectiveEpi (cgwhToTop.map q) ∧
      Sieve.generate (Presieve.singleton (cgwhToTop.map q)) ∉
        Sheaf.canonicalTopology TopCat.{0} (cgwhToTop.obj Y) := by
  let A : Set ℝ := PaperLib.SubspaceCollapse.intRange
  let X : CGWHCat.{0, 0} := CGWHCat.of ℝ
  let Y : CGWHCat.{0, 0} := CGWHCat.of (PaperLib.SubspaceCollapse A)
  let q : X ⟶ Y := ConcreteCategory.ofHom
    ⟨PaperLib.SubspaceCollapse.mk A, PaperLib.SubspaceCollapse.continuous_mk A⟩
  have hq_quot : IsQuotientMap q := PaperLib.SubspaceCollapse.isQuotientMap_mk A
  have hq_not_bi : ¬ IsBiquotientMap (cgwhToTop.map q) :=
    SubspaceCollapse.not_isBiquotientMap_collapse_range_intCast_real
  refine ⟨X, Y, q, inferInstance,
    (universalEffectiveEpi_iff_isQuotientMap q).mpr hq_quot,
    (singleton_mem_canonicalTopology_iff q).mpr hq_quot,
    fun h ↦ hq_not_bi ((TopCat.universalEffectiveEpi_iff_isBiquotientMap _).mp h),
    fun h ↦ hq_not_bi ((TopCat.singleton_mem_canonicalTopology_iff _).mp h)⟩

/-- `WithTopology ℝ ⊥` (the reals with discrete topology) bundled as an object of
`CGWHCat.{0, 0}`. -/
def discreteReal : CGWHCat.{0, 0} where
  toCompactlyGenerated :=
    { toTop := TopCat.of (WithTopology ℝ ⊥)
      is_compactly_generated :=
        let _ : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
        inferInstance }
  is_weak_hausdorff :=
    let _ : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
    inferInstance

/-- Definitional formula for `CGWHCat.discreteReal`. -/
lemma discreteReal_def : (discreteReal : Type) = WithTopology ℝ ⊥ := rfl

/-- The identity continuous bijection `CGWHCat.discreteReal ⟶ CGWHCat.of ℝ` in `CGWHCat.{0, 0}`.
-/
def discreteRealToReal : discreteReal ⟶ CGWHCat.of ℝ :=
  InducedCategory.homMk (InducedCategory.homMk (TopCat.ofHom
    ⟨(WithTopology.ofTopology : WithTopology ℝ ⊥ → ℝ), by
      let _ : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
      exact continuous_of_discreteTopology⟩))

/-- Pointwise evaluation of `CGWHCat.discreteRealToReal` unwraps `WithTopology.ofTopology`. -/
@[simp, grind =]
lemma discreteRealToReal_apply (x : WithTopology ℝ ⊥) :
    discreteRealToReal x = x.ofTopology := rfl

/-- `CGWHCat.discreteRealToReal` is a continuous bijective epimorphism in `CGWHCat.{0, 0}` that
is not a quotient map, hence neither an effective epimorphism nor in
`Sheaf.canonicalTopology CGWHCat.{0, 0}`. -/
theorem discreteRealToReal_epi_not_effectiveEpi :
    Function.Bijective discreteRealToReal ∧ Epi discreteRealToReal ∧
      ¬ IsQuotientMap discreteRealToReal ∧ ¬ EffectiveEpi discreteRealToReal ∧
      ¬ UniversalEffectiveEpi discreteRealToReal ∧
      Sieve.generate (Presieve.singleton discreteRealToReal) ∉
        Sheaf.canonicalTopology CGWHCat.{0, 0} (CGWHCat.of ℝ) := by
  have hbij : Function.Bijective discreteRealToReal := WithTopology.ofTopology_bijective ⊥
  have hepi : Epi discreteRealToReal := (forget CGWHCat.{0, 0}).epi_of_epi_map
    ((CategoryTheory.ofHom_epi_iff_surjective _).mpr hbij.2)
  have hnot_quot : ¬ IsQuotientMap discreteRealToReal := by
    intro hq
    have hpre : IsOpen (discreteRealToReal ⁻¹' ({0} : Set ℝ)) :=
      @isOpen_discrete (WithTopology ℝ ⊥) ⊥ ⟨rfl⟩ _
    have h0 : IsOpen ({0} : Set ℝ) := hq.isOpen_preimage.mp hpre
    have hnhds : ({0} : Set ℝ) ∈ nhds (0 : ℝ) := h0.mem_nhds rfl
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
    let δ : ℝ := u / 2
    have hδ_pos : 0 < δ := half_pos hu
    have hδ_gt : l < δ := hl.trans hδ_pos
    have hδ_lt : δ < u := half_lt_self hu
    exact hδ_pos.ne' (hlu ⟨hδ_gt, hδ_lt⟩)
  exact ⟨hbij, hepi, hnot_quot,
    fun h ↦ hnot_quot ((effectiveEpi_iff_isQuotientMap discreteRealToReal).mp h),
    fun h ↦ hnot_quot ((universalEffectiveEpi_iff_isQuotientMap discreteRealToReal).mp h),
    fun h ↦ hnot_quot ((singleton_mem_canonicalTopology_iff discreteRealToReal).mp h)⟩

/-- Negative `[Nontrivial]` witness in `CGWHCat.{0, 0}`: there exists a continuous bijective
epimorphism between nontrivial CGWH spaces that is not a quotient map, hence not an effective
epimorphism and not in `Sheaf.canonicalTopology CGWHCat.{0, 0}`. -/
theorem exists_nontrivial_epi_not_effectiveEpi :
    ∃ (X Y : CGWHCat.{0, 0}) (f : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ Function.Bijective f ∧ Epi f ∧
      ¬ IsQuotientMap f ∧ ¬ EffectiveEpi f ∧ ¬ UniversalEffectiveEpi f ∧
      Sieve.generate (Presieve.singleton f) ∉ Sheaf.canonicalTopology CGWHCat.{0, 0} Y := by
  have ⟨hbij, hepi, hnot_quot, hnot_eff, hnot_uni, hnot_can⟩ :=
    discreteRealToReal_epi_not_effectiveEpi
  exact ⟨discreteReal, CGWHCat.of ℝ, discreteRealToReal,
    inferInstanceAs (Nontrivial (WithTopology ℝ ⊥)), inferInstance,
    hbij, hepi, hnot_quot, hnot_eff, hnot_uni, hnot_can⟩

end CGWHCat

end ConcreteWitnesses
