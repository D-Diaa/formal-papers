module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Sites.LeftExact

import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Sites.Closed

/-!
# Geometric Embeddings, Subtoposes, and the Grothendieck–Tierney Bijection

This module develops geometric embeddings between categories, the poset of subtoposes of a
category, essentiality and presheaf-topos predicates, permanence across chains, equivalences, and
slice categories, and the Grothendieck–Tierney order anti-isomorphism between subtoposes of a
presheaf category `Cᵒᵖ ⥤ Type u` and Grothendieck topologies on a small category `C`, proved under
standard Lean axioms:

1. **Geometric embeddings and essentiality**: `GeometricEmbedding T E` packages a
   finite-limit-preserving inverse image functor `E ⥤ T` left adjoint to a fully faithful direct
   image functor `T ⥤ E`, with equivalence, identity, and composition constructors
   (`GeometricEmbedding.ofEquivalence`, `GeometricEmbedding.id`, `GeometricEmbedding.comp`) and
   essentiality (`GeometricEmbedding.IsEssential`, i.e.\ `f.inverseImage.IsRightAdjoint`).
2. **Subtoposes and presheaf toposes**: `ObjectProperty.IsSubtopos` and `Subtopos E` organize
   replete full reflective subcategories with left-exact reflectors under objectwise inclusion,
   together with `Subtopos.IsEssential`, `IsPresheafTopos`, and `Subtopos.IsEssentialPresheaf`.
3. **Chain descent, essential image correspondence, equivalence transport, and slices**:
   `GeometricEmbedding.IsEssential.of_comp` descends essentiality along composite embeddings,
   yielding `Subtopos.isEssential_restrict_of_le` and `Subtopos.isEssentialPresheaf_restrict_of_le`
   on restricted subtoposes `Subtopos.restrict`; `GeometricEmbedding.essImageSubtopos` and
   `GeometricEmbedding.mapSubtopos` identify and push forward essential-image subtoposes;
   `Equivalence.subtoposOrderIso` transports subtoposes across equivalences; and
   `GeometricEmbedding.over` lifts geometric embeddings to slice categories `Over A`.
4. **Grothendieck–Tierney bijection on presheaf categories**: for a small category `C`,
   `GeometricEmbedding.inducedTopology` defines the Grothendieck topology inverting sieve
   inclusions `S.functorInclusion` under `f.inverseImage`,
   `GeometricEmbedding.essImage_iff_isSheaf_inducedTopology` identifies `f.directImage.essImage`
   with `f.inducedTopology`-sheaves, and `Subtopos.orderIsoGrothendieckTopologyOp C` establishes
   `Subtopos (Cᵒᵖ ⥤ Type u) ≃o (GrothendieckTopology C)ᵒᵈ`.

## Main definitions

* `CategoryTheory.GeometricEmbedding`, `CategoryTheory.GeometricEmbedding.ofEquivalence`,
  `CategoryTheory.GeometricEmbedding.id`, `CategoryTheory.GeometricEmbedding.comp`,
  `CategoryTheory.GeometricEmbedding.IsEssential`: geometric embeddings, basic constructors, and
  essentiality (`f.inverseImage.IsRightAdjoint`).
* `CategoryTheory.ObjectProperty.IsSubtopos`, `CategoryTheory.Subtopos`,
  `CategoryTheory.Subtopos.reflector`, `CategoryTheory.Subtopos.adj`,
  `CategoryTheory.Subtopos.toGeometricEmbedding`, `CategoryTheory.Subtopos.IsEssential`:
  subtoposes of a category, chosen left-exact reflectors, canonical embeddings, and essentiality.
* `CategoryTheory.IsPresheafTopos`, `CategoryTheory.Subtopos.IsEssentialPresheaf`: presheaf topos
  and essential presheaf subtopos predicates.
* `CategoryTheory.Subtopos.restrict`, `CategoryTheory.Subtopos.equivRestrict`,
  `CategoryTheory.GeometricEmbedding.essImageSubtopos`,
  `CategoryTheory.GeometricEmbedding.equivEssImageSubtopos`,
  `CategoryTheory.GeometricEmbedding.mapSubtopos`, `CategoryTheory.Equivalence.subtoposOrderIso`,
  `CategoryTheory.GeometricEmbedding.over`: subtopos restriction, essential-image subtoposes,
  pushforwards, equivalence transport, and slice geometric embeddings.
* `CategoryTheory.GeometricEmbedding.inducedTopology`,
  `CategoryTheory.GeometricEmbedding.equivSheafInducedTopology`,
  `CategoryTheory.GrothendieckTopology.toSubtopos`,
  `CategoryTheory.GrothendieckTopology.toGeometricEmbedding`,
  `CategoryTheory.Subtopos.orderIsoGrothendieckTopologyOp`: induced Grothendieck topologies,
  sheaf subtoposes, and the Grothendieck–Tierney order isomorphism.

## Main results

* `CategoryTheory.Subtopos.isEssential_iff_forall_adj`,
  `CategoryTheory.Subtopos.IsEssential.of_adj`,
  `CategoryTheory.Subtopos.IsEssential.top`: reflector-independence of `Subtopos.IsEssential` and
  essentiality of the maximal subtopos `⊤`.
* `CategoryTheory.GeometricEmbedding.IsEssential.of_comp`,
  `CategoryTheory.Subtopos.equivRestrict`, `CategoryTheory.Subtopos.isEssential_restrict_of_le`,
  `CategoryTheory.Subtopos.isEssentialPresheaf_restrict_of_le`: essentiality descent along
  composite geometric embeddings and preservation under subtopos restriction.
* `CategoryTheory.GeometricEmbedding.isSubtopos_essImage`,
  `CategoryTheory.GeometricEmbedding.equivEssImageSubtopos`,
  `CategoryTheory.GeometricEmbedding.isEssential_essImageSubtopos_iff`,
  `CategoryTheory.GeometricEmbedding.isPresheafTopos_essImageSubtopos_iff`,
  `CategoryTheory.GeometricEmbedding.isEssentialPresheaf_essImageSubtopos_iff`,
  `CategoryTheory.GeometricEmbedding.mapSubtopos_mono`,
  `CategoryTheory.GeometricEmbedding.isEssential_of_mapSubtopos`,
  `CategoryTheory.GeometricEmbedding.isEssentialPresheaf_of_mapSubtopos`: essential-image subtopos
  correspondence and reflection of essentiality along pushforwards.
* `CategoryTheory.Equivalence.isEssential_subtoposOrderIso_iff`,
  `CategoryTheory.Equivalence.isPresheafTopos_subtoposOrderIso_iff`,
  `CategoryTheory.Equivalence.isEssentialPresheaf_subtoposOrderIso_iff`: invariance of
  essentiality and presheaf-topos status under equivalence transport.
* `CategoryTheory.GeometricEmbedding.isIso_map_functorInclusion_iff`,
  `CategoryTheory.GeometricEmbedding.essImage_iff_isSheaf_inducedTopology`,
  `CategoryTheory.GeometricEmbedding.equivSheafInducedTopology`,
  `CategoryTheory.GrothendieckTopology.isClosedUnderIsomorphisms_isSheaf`,
  `CategoryTheory.GrothendieckTopology.instIsClosedUnderIsomorphismsIsSheaf`,
  `CategoryTheory.GrothendieckTopology.inducedTopology_toGeometricEmbedding`,
  `CategoryTheory.GrothendieckTopology.inducedTopology_toSubtopos`,
  `CategoryTheory.GrothendieckTopology.le_iff_toSubtopos_le`,
  `CategoryTheory.Subtopos.toSubtopos_inducedTopology`,
  `CategoryTheory.Subtopos.instNontrivialPresheaf`, `CategoryTheory.Subtopos.nontrivial_finTwo`,
  `CategoryTheory.Subtopos.instNontrivialFinTwo`: replete closure of `J`-sheaves, sheaf
  characterization of the essential image, round-trip identities, order reversal, and nontriviality
  of `Subtopos (Cᵒᵖ ⥤ Type u)`.

## Notation

This module introduces no custom notation and uses Mathlib's standard category-theory, order, and
site notation (`T ⥤ E`, `F ⋙ G`, `𝟭 E`, `L ⊣ R`, `T ≌ E`, `Over A`, `Cᵒᵖ ⥤ Type u`,
`S.pullback g`, `⊤`, and `(GrothendieckTopology C)ᵒᵈ`).

## Implementation notes

* **Universe polymorphism**: `GeometricEmbedding T E`, `IsEssential.of_comp`,
  `Equivalence.subtoposOrderIso`, and `Equivalence.isEssential_subtoposOrderIso_iff` are
  universe-polymorphic across independent object and morphism universes
  (`u₁, u₂, u₃, v₁, v₂, v₃`); `IsPresheafTopos T` quantifies over `v₁`-small index categories
  `D : Type v₁` matching the morphism universe of `T`, so presheaf-topos equivalence-transport
  lemmas equate the morphism universes `v` of the two sides.
* **Choice-based reflectors and reflector-independence**: `ObjectProperty.IsSubtopos P` is a `Prop`
  class asserting the existence of a finite-limit-preserving reflector `L ⊣ P.ι`, from which
  `Subtopos.reflector` and `Subtopos.adj` extract a chosen reflector via `Classical.choice`;
  `Subtopos.isEssential_iff_forall_adj` and `Subtopos.IsEssential.of_adj` establish via
  `Adjunction.leftAdjointUniq` that essentiality is independent of this choice.
* **Grothendieck–Tierney bijection via sieve-inclusion inversion**:
  `GeometricEmbedding.inducedTopology` defines `f.inducedTopology X` directly as the set of sieves
  `S : Sieve X` for which `f.inverseImage.map S.functorInclusion` is an isomorphism in `T`,
  avoiding universe-lifting issues when `T` lives in an arbitrary universe `(u₁, v₁)` and proving
  the sheaf characterization of `f.directImage.essImage` via equalizer and preimage sieves on the
  unit `f.adj.unit.app P`.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4)*, Exposés II and IV.
* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 1, Sections A4.1,
  A4.3–A4.4, and C2.2.18.
* S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*, Chapters III and VII.
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

namespace CategoryTheory

open Category Limits Opposite

/-! ### 1. Geometric embeddings and essentiality -/

/-- A geometric embedding `f : T ↪ E` between categories consists of an inverse image functor
`f.inverseImage : E ⥤ T`, a fully faithful direct image functor `f.directImage : T ⥤ E`, and an
adjunction `f.adj : f.inverseImage ⊣ f.directImage` such that `f.inverseImage` preserves finite
limits. -/
structure GeometricEmbedding (T : Type u₁) [Category.{v₁} T] (E : Type u₂) [Category.{v₂} E] where
  /-- The finite-limit-preserving inverse image functor `f^* : E ⥤ T`. -/
  inverseImage : E ⥤ T
  /-- The fully faithful direct image functor `f_* : T ⥤ E`. -/
  directImage : T ⥤ E
  /-- The defining adjunction `f^* ⊣ f_*`. -/
  adj : inverseImage ⊣ directImage
  /-- Full faithfulness of `f_* : T ⥤ E`. -/
  fullyFaithful : directImage.FullyFaithful
  /-- Finite-limit preservation of `f^* : E ⥤ T`. -/
  preservesFiniteLimits : Limits.PreservesFiniteLimits inverseImage

namespace GeometricEmbedding

section Basic

variable {T : Type u₁} [Category.{v₁} T] {E : Type u₂} [Category.{v₂} E]

/-- The direct image functor of a geometric embedding is full. -/
instance instFullDirectImage (f : GeometricEmbedding T E) : f.directImage.Full :=
  f.fullyFaithful.full

/-- The direct image functor of a geometric embedding is faithful. -/
instance instFaithfulDirectImage (f : GeometricEmbedding T E) : f.directImage.Faithful :=
  f.fullyFaithful.faithful

/-- The inverse image functor of a geometric embedding preserves finite limits. -/
instance instPreservesFiniteLimitsInverseImage (f : GeometricEmbedding T E) :
    Limits.PreservesFiniteLimits f.inverseImage :=
  f.preservesFiniteLimits

/-- The inverse image functor of a geometric embedding is a left adjoint (`f^* ⊣ f_*`). -/
instance instIsLeftAdjointInverseImage (f : GeometricEmbedding T E) :
    f.inverseImage.IsLeftAdjoint :=
  f.adj.isLeftAdjoint

/-- The direct image functor of a geometric embedding is a right adjoint (`f^* ⊣ f_*`). -/
instance instIsRightAdjointDirectImage (f : GeometricEmbedding T E) :
    f.directImage.IsRightAdjoint :=
  f.adj.isRightAdjoint

/-- The direct image functor of a geometric embedding preserves finite limits as a right adjoint. -/
instance instPreservesFiniteLimitsDirectImage (f : GeometricEmbedding T E) :
    Limits.PreservesFiniteLimits f.directImage :=
  Limits.preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} f.directImage fun _ _ _ ↦
    (f.adj.rightAdjoint_preservesLimits.{0, 0}).preservesLimitsOfShape

/-- Every component `f.adj.counit.app X` of a geometric embedding's counit is an isomorphism. -/
instance instIsIsoCounitApp (f : GeometricEmbedding T E) (X : T) : IsIso (f.adj.counit.app X) :=
  inferInstance

/-- The counit natural transformation `f.adj.counit` of a geometric embedding is an isomorphism. -/
instance instIsIsoCounit (f : GeometricEmbedding T E) : IsIso f.adj.counit :=
  inferInstance

/-- A categorical equivalence `e : T ≌ E` induces a geometric embedding `T ↪ E` with direct image
`e.functor` and inverse image `e.inverse`. -/
def ofEquivalence (e : T ≌ E) : GeometricEmbedding T E where
  inverseImage := e.inverse
  directImage := e.functor
  adj := e.symm.toAdjunction
  fullyFaithful := e.fullyFaithfulFunctor
  preservesFiniteLimits := inferInstance

@[simp] theorem ofEquivalence_inverseImage (e : T ≌ E) :
    (ofEquivalence e).inverseImage = e.inverse := rfl

@[simp] theorem ofEquivalence_directImage (e : T ≌ E) :
    (ofEquivalence e).directImage = e.functor := rfl

@[simp] theorem ofEquivalence_adj (e : T ≌ E) :
    (ofEquivalence e).adj = e.symm.toAdjunction := rfl

/-- A geometric embedding `f : T ↪ E` is *essential* if its inverse image functor
`f.inverseImage : E ⥤ T` admits a left adjoint `f_! ⊣ f^*` (expressed in Mathlib as
`f.inverseImage.IsRightAdjoint`). -/
def IsEssential (f : GeometricEmbedding T E) : Prop :=
  f.inverseImage.IsRightAdjoint

/-- Definitional expansion of `GeometricEmbedding.IsEssential`. -/
theorem isEssential_def (f : GeometricEmbedding T E) :
    f.IsEssential = f.inverseImage.IsRightAdjoint := rfl

@[simp, grind =] theorem isEssential_iff (f : GeometricEmbedding T E) :
    f.IsEssential ↔ f.inverseImage.IsRightAdjoint := Iff.rfl

/-- Any geometric embedding arising from a categorical equivalence is essential. -/
theorem IsEssential.ofEquivalence (e : T ≌ E) : (GeometricEmbedding.ofEquivalence e).IsEssential :=
  e.isRightAdjoint_inverse

end Basic

section Id

variable (E : Type u) [Category.{v} E]

/-- The identity geometric embedding on a category `E`. -/
def id : GeometricEmbedding E E where
  inverseImage := 𝟭 E
  directImage := 𝟭 E
  adj := Adjunction.id
  fullyFaithful := Functor.FullyFaithful.id E
  preservesFiniteLimits := inferInstance

/-- Default geometric embedding on `E`, given by `GeometricEmbedding.id E`. -/
instance instInhabited : Inhabited (GeometricEmbedding E E) := ⟨GeometricEmbedding.id E⟩

@[simp] theorem id_inverseImage : (GeometricEmbedding.id E).inverseImage = 𝟭 E := rfl

@[simp] theorem id_directImage : (GeometricEmbedding.id E).directImage = 𝟭 E := rfl

@[simp] theorem id_adj : (GeometricEmbedding.id E).adj = Adjunction.id := rfl

/-- The identity geometric embedding is essential. -/
theorem IsEssential.id : (GeometricEmbedding.id E).IsEssential :=
  inferInstanceAs (𝟭 E).IsRightAdjoint

end Id

section Comp

variable {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']
  {E'' : Type u₃} [Category.{v₃} E'']

/-- Composition of geometric embeddings `f : E ↪ E'` and `g : E' ↪ E''`, with inverse image
`g.inverseImage ⋙ f.inverseImage` and direct image `f.directImage ⋙ g.directImage`. -/
def comp (f : GeometricEmbedding E E') (g : GeometricEmbedding E' E'') :
    GeometricEmbedding E E'' where
  inverseImage := g.inverseImage ⋙ f.inverseImage
  directImage := f.directImage ⋙ g.directImage
  adj := g.adj.comp f.adj
  fullyFaithful := f.fullyFaithful.comp g.fullyFaithful
  preservesFiniteLimits := Limits.comp_preservesFiniteLimits _ _

@[simp] theorem comp_inverseImage (f : GeometricEmbedding E E') (g : GeometricEmbedding E' E'') :
    (f.comp g).inverseImage = g.inverseImage ⋙ f.inverseImage := rfl

@[simp] theorem comp_directImage (f : GeometricEmbedding E E') (g : GeometricEmbedding E' E'') :
    (f.comp g).directImage = f.directImage ⋙ g.directImage := rfl

@[simp] theorem comp_adj (f : GeometricEmbedding E E') (g : GeometricEmbedding E' E'') :
    (f.comp g).adj = g.adj.comp f.adj := rfl

/-- Essentiality is closed under composition of geometric embeddings. -/
theorem IsEssential.comp {f : GeometricEmbedding E E'} {g : GeometricEmbedding E' E''}
    (hf : f.IsEssential) (hg : g.IsEssential) : (f.comp g).IsEssential :=
  @Functor.isRightAdjoint_comp _ _ _ _ _ _ g.inverseImage f.inverseImage hg hf

end Comp

end GeometricEmbedding

/-! ### 2. Subtoposes and presheaf toposes -/

/-- An object property `P : ObjectProperty E` is a *subtopos* of `E` if it is replete (closed
under isomorphisms) and its full subcategory inclusion `P.ι : P.FullSubcategory ⥤ E` admits a left
adjoint reflector `L : E ⥤ P.FullSubcategory` preserving finite limits. -/
class ObjectProperty.IsSubtopos {E : Type u} [Category.{v} E] (P : ObjectProperty E) : Prop
    extends P.IsClosedUnderIsomorphisms where
  /-- Existence of a finite-limit-preserving reflector `L ⊣ P.ι`. -/
  exists_leftExactReflector :
    ∃ L : E ⥤ P.FullSubcategory, Exists (α := L ⊣ P.ι) fun _ ↦ Limits.PreservesFiniteLimits L

/-- The maximal object predicate `⊤ : ObjectProperty E` forms a subtopos of `E`. -/
instance ObjectProperty.instIsSubtoposTop (E : Type u) [Category.{v} E] :
    (⊤ : ObjectProperty E).IsSubtopos where
  exists_leftExactReflector :=
    ⟨(ObjectProperty.topEquivalence E).inverse,
      (ObjectProperty.topEquivalence E).symm.toAdjunction, inferInstance⟩

/-- The type of subtoposes of a category `E`, defined as object predicates satisfying
`ObjectProperty.IsSubtopos`. -/
def Subtopos (E : Type u) [Category.{v} E] : Type u :=
  Subtype (ObjectProperty.IsSubtopos (E := E))

/-- Definitional expansion of `Subtopos`. -/
theorem Subtopos_def (E : Type u) [Category.{v} E] :
    Subtopos E = Subtype (ObjectProperty.IsSubtopos (E := E)) := rfl

namespace Subtopos

section Basic

variable {E : Type u} [Category.{v} E]

/-- Object membership `X ∈ S` in a subtopos `S : Subtopos E`. -/
instance instMembership : Membership E (Subtopos E) := ⟨fun S X ↦ S.1 X⟩

@[simp, grind =] theorem mem_iff {S : Subtopos E} {X : E} : X ∈ S ↔ S.1 X := Iff.rfl

@[simp] theorem mk_val (P : ObjectProperty E) (hP : P.IsSubtopos) :
    (⟨P, hP⟩ : Subtopos E).1 = P := rfl

/-- The underlying object property of a subtopos satisfies `ObjectProperty.IsSubtopos`. -/
instance instIsSubtoposVal (S : Subtopos E) : S.1.IsSubtopos := S.2

/-- The underlying object property of a subtopos is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsVal (S : Subtopos E) : S.1.IsClosedUnderIsomorphisms :=
  S.2.toIsClosedUnderIsomorphisms

/-- Extensionality for subtoposes via objectwise membership. -/
@[ext] theorem ext {S₁ S₂ : Subtopos E} (h : ∀ X : E, S₁.1 X ↔ S₂.1 X) : S₁ = S₂ :=
  Subtype.ext (funext fun X ↦ propext (h X))

/-- Partial order on `Subtopos E` given by objectwise inclusion
(`S₁ ≤ S₂ ↔ ∀ X, S₁.1 X → S₂.1 X`). -/
instance instPartialOrder : PartialOrder (Subtopos E) :=
  PartialOrder.lift Subtype.val fun _ _ ↦ Subtype.ext

/-- Characterization of `S₁ ≤ S₂` in `Subtopos E` by objectwise implication. -/
@[simp, grind =] theorem le_iff {S₁ S₂ : Subtopos E} : S₁ ≤ S₂ ↔ ∀ X : E, S₁.1 X → S₂.1 X :=
  Iff.rfl

/-- Greatest element `⊤` of `Subtopos E`, whose underlying predicate is `⊤ : ObjectProperty E`. -/
instance instOrderTop : OrderTop (Subtopos E) where
  top := ⟨⊤, inferInstance⟩
  le_top _ _ _ := trivial

/-- Default subtopos of `E`, given by `⊤`. -/
instance instInhabited : Inhabited (Subtopos E) := ⟨⊤⟩

@[simp] theorem top_val : (⊤ : Subtopos E).1 = ⊤ := rfl

/-- Chosen finite-limit-preserving reflector `E ⥤ S.1.FullSubcategory` of a subtopos `S`. -/
noncomputable def reflector (S : Subtopos E) : E ⥤ S.1.FullSubcategory :=
  S.2.exists_leftExactReflector.choose

/-- Chosen reflection adjunction `S.reflector ⊣ S.1.ι` of a subtopos `S`. -/
noncomputable def adj (S : Subtopos E) : S.reflector ⊣ S.1.ι :=
  S.2.exists_leftExactReflector.choose_spec.choose

/-- The reflector `S.reflector` of any subtopos preserves finite limits. -/
instance instPreservesFiniteLimitsReflector (S : Subtopos E) :
    Limits.PreservesFiniteLimits S.reflector :=
  S.2.exists_leftExactReflector.choose_spec.choose_spec

/-- Canonical geometric embedding `S.1.FullSubcategory ↪ E` associated to a subtopos `S`. -/
noncomputable def toGeometricEmbedding (S : Subtopos E) :
    GeometricEmbedding S.1.FullSubcategory E where
  inverseImage := S.reflector
  directImage := S.1.ι
  adj := S.adj
  fullyFaithful := S.1.fullyFaithfulι
  preservesFiniteLimits := inferInstance

@[simp] theorem toGeometricEmbedding_inverseImage (S : Subtopos E) :
    S.toGeometricEmbedding.inverseImage = S.reflector := rfl

@[simp] theorem toGeometricEmbedding_directImage (S : Subtopos E) :
    S.toGeometricEmbedding.directImage = S.1.ι := rfl

@[simp] theorem toGeometricEmbedding_adj (S : Subtopos E) :
    S.toGeometricEmbedding.adj = S.adj := rfl

/-- A subtopos `S : Subtopos E` is *essential* if its reflector
`S.reflector : E ⥤ S.1.FullSubcategory` admits a left adjoint (`S.reflector.IsRightAdjoint`). -/
def IsEssential (S : Subtopos E) : Prop := S.reflector.IsRightAdjoint

/-- Definitional expansion of `Subtopos.IsEssential`. -/
theorem isEssential_def (S : Subtopos E) : S.IsEssential = S.reflector.IsRightAdjoint := rfl

@[grind =] theorem isEssential_iff (S : Subtopos E) :
    S.IsEssential ↔ S.reflector.IsRightAdjoint := Iff.rfl

@[grind =] theorem isEssential_toGeometricEmbedding_iff (S : Subtopos E) :
    S.toGeometricEmbedding.IsEssential ↔ S.IsEssential := Iff.rfl

/-- Reflector-independence of `Subtopos.IsEssential`: any left adjoint `L ⊣ S.1.ι` witnesses
essentiality if and only if every left adjoint to `S.1.ι` admits a further left adjoint. -/
theorem isEssential_iff_forall_adj (S : Subtopos E) :
    S.IsEssential ↔ ∀ (L : E ⥤ S.1.FullSubcategory), (L ⊣ S.1.ι) → L.IsRightAdjoint :=
  ⟨fun h L adjL ↦
    @Functor.isRightAdjoint_of_iso _ _ _ _ S.reflector L (S.adj.leftAdjointUniq adjL) h,
    fun h ↦ h S.reflector S.adj⟩

/-- Criterion for `Subtopos.IsEssential` from any chosen reflector `L ⊣ S.1.ι`. -/
theorem IsEssential.of_adj {S : Subtopos E} {L : E ⥤ S.1.FullSubcategory} (adjL : L ⊣ S.1.ι)
    (hL : L.IsRightAdjoint) : S.IsEssential :=
  @Functor.isRightAdjoint_of_iso _ _ _ _ L S.reflector (adjL.leftAdjointUniq S.adj) hL

/-- The maximal subtopos `⊤ : Subtopos E` is essential. -/
theorem IsEssential.top (E : Type u) [Category.{v} E] : (⊤ : Subtopos E).IsEssential :=
  IsEssential.of_adj (ObjectProperty.topEquivalence E).symm.toAdjunction
    (ObjectProperty.topEquivalence E).isRightAdjoint_inverse

end Basic

end Subtopos

/-- A category `T` with morphisms in universe `v₁` is a *presheaf topos* if it is equivalent to
`Dᵒᵖ ⥤ Type v₁` for some `v₁`-small category `D`. -/
def IsPresheafTopos (T : Type u₁) [Category.{v₁} T] : Prop :=
  ∃ (D : Type v₁) (_ : SmallCategory D), Nonempty (T ≌ (Dᵒᵖ ⥤ Type v₁))

/-- Definitional expansion of `IsPresheafTopos`. -/
theorem isPresheafTopos_def (T : Type u₁) [Category.{v₁} T] :
    IsPresheafTopos T = ∃ (D : Type v₁) (_ : SmallCategory D), Nonempty (T ≌ (Dᵒᵖ ⥤ Type v₁)) :=
  rfl

/-- Every presheaf category `Cᵒᵖ ⥤ Type u` over a small category `C : Type u` is a presheaf
topos. -/
theorem isPresheafTopos_presheaf (C : Type u) [SmallCategory C] :
    IsPresheafTopos (Cᵒᵖ ⥤ Type u) :=
  ⟨C, inferInstance, ⟨Equivalence.refl⟩⟩

/-- Equivalence invariance of `IsPresheafTopos` between categories sharing morphism universe `v`. -/
theorem Equivalence.isPresheafTopos_iff {T₁ : Type u₁} [Category.{v} T₁]
    {T₂ : Type u₂} [Category.{v} T₂] (e : T₁ ≌ T₂) :
    IsPresheafTopos T₁ ↔ IsPresheafTopos T₂ :=
  ⟨fun ⟨D, hD, ⟨eD⟩⟩ ↦ ⟨D, hD, ⟨e.symm.trans eD⟩⟩,
    fun ⟨D, hD, ⟨eD⟩⟩ ↦ ⟨D, hD, ⟨e.trans eD⟩⟩⟩

namespace Subtopos

/-- A subtopos `S : Subtopos E` is an *essential presheaf subtopos* if `S` is essential in `E` and
its underlying category `S.1.FullSubcategory` is a presheaf topos. -/
def IsEssentialPresheaf {E : Type u} [Category.{v} E] (S : Subtopos E) : Prop :=
  S.IsEssential ∧ IsPresheafTopos S.1.FullSubcategory

/-- Definitional expansion of `Subtopos.IsEssentialPresheaf`. -/
theorem isEssentialPresheaf_def {E : Type u} [Category.{v} E] (S : Subtopos E) :
    S.IsEssentialPresheaf = (S.IsEssential ∧ IsPresheafTopos S.1.FullSubcategory) := rfl

@[grind =] theorem isEssentialPresheaf_iff {E : Type u} [Category.{v} E] (S : Subtopos E) :
    S.IsEssentialPresheaf ↔ S.IsEssential ∧ IsPresheafTopos S.1.FullSubcategory := Iff.rfl

end Subtopos

/-! ### 3. Chain descent, essential image correspondence, equivalence transport, and slices -/

namespace GeometricEmbedding

/-- **Essentiality descent along chains**: if `f : E ↪ E'` and `g : E' ↪ E''` are geometric
embeddings whose composite `f.comp g` is essential, then `f` is essential, with left adjoint
`(f.comp g).inverseImage.leftAdjoint ⋙ g.inverseImage ⊣ f.inverseImage`. -/
theorem IsEssential.of_comp {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']
    {E'' : Type u₃} [Category.{v₃} E''] {f : GeometricEmbedding E E'}
    {g : GeometricEmbedding E' E''} (h : (f.comp g).IsEssential) : f.IsEssential := by
  have hR : (g.inverseImage ⋙ f.inverseImage).IsRightAdjoint := h
  let adjH := Adjunction.ofIsRightAdjoint (g.inverseImage ⋙ f.inverseImage)
  let iso : g.directImage ⋙ (g.inverseImage ⋙ f.inverseImage) ≅ f.inverseImage :=
    (Functor.associator g.directImage g.inverseImage f.inverseImage).symm ≪≫
      Functor.isoWhiskerRight (asIso g.adj.counit) f.inverseImage ≪≫ f.inverseImage.leftUnitor
  exact ⟨_, ⟨(adjH.comp g.adj).ofNatIsoRight iso⟩⟩

end GeometricEmbedding

namespace Subtopos

section Restrict

variable {E : Type u} [Category.{v} E]

/-- If `S₁ ≤ S₂` are subtoposes of `E`, `S₁.1.inverseImage S₂.1.ι` is a subtopos of
`S₂.1.FullSubcategory`. -/
theorem isSubtopos_inverseImage_ι {S₁ S₂ : Subtopos E} (h : S₁ ≤ S₂) :
    (S₁.1.inverseImage S₂.1.ι).IsSubtopos where
  exists_leftExactReflector := by
    let Q : ObjectProperty S₂.1.FullSubcategory := S₁.1.inverseImage S₂.1.ι
    let e : Q.FullSubcategory ≌ S₁.1.FullSubcategory :=
      { functor := { obj X := ⟨X.obj.obj, X.property⟩, map φ := ObjectProperty.homMk φ.hom.hom }
        inverse :=
          { obj X := ⟨⟨X.obj, h X.obj X.property⟩, X.property⟩
            map φ := ObjectProperty.homMk (ObjectProperty.homMk φ.hom) }
        unitIso := Iso.refl _
        counitIso := Iso.refl _ }
    let L : S₂.1.FullSubcategory ⥤ Q.FullSubcategory := S₂.1.ι ⋙ S₁.reflector ⋙ e.inverse
    have hS₂_lim := S₂.toGeometricEmbedding.instPreservesFiniteLimitsDirectImage
    have he_lim : Limits.PreservesFiniteLimits e.inverse :=
      Limits.preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} e.inverse fun _ _ _ ↦
        (e.toAdjunction.rightAdjoint_preservesLimits.{0, 0}).preservesLimitsOfShape
    have hSe_lim :=
      @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ S₁.reflector e.inverse inferInstance he_lim
    have hL_lim :=
      @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ S₂.1.ι (S₁.reflector ⋙ e.inverse)
        hS₂_lim hSe_lim
    exact ⟨L, S₁.adj.restrictFullyFaithful S₂.1.fullyFaithfulι e.fullyFaithfulFunctor
      (L := L) (R := Q.ι) (Iso.refl _) (Iso.refl _), hL_lim⟩

/-- If `S₁ ≤ S₂` are subtoposes of `E`, restricting `S₁` to `S₂.1.FullSubcategory` defines a
subtopos of `S₂.1.FullSubcategory`. -/
noncomputable def restrict {S₁ S₂ : Subtopos E} (h : S₁ ≤ S₂) : Subtopos S₂.1.FullSubcategory :=
  ⟨S₁.1.inverseImage S₂.1.ι, isSubtopos_inverseImage_ι h⟩

@[simp] theorem restrict_val {S₁ S₂ : Subtopos E} (h : S₁ ≤ S₂) :
    (Subtopos.restrict h).1 = S₁.1.inverseImage S₂.1.ι := rfl

@[grind =] theorem mem_restrict_iff {S₁ S₂ : Subtopos E} (h : S₁ ≤ S₂)
    (X : S₂.1.FullSubcategory) : X ∈ Subtopos.restrict h ↔ S₁.1 X.obj := Iff.rfl

/-- Canonical categorical equivalence
`(Subtopos.restrict h).1.FullSubcategory ≌ S₁.1.FullSubcategory` when `S₁ ≤ S₂`. -/
def equivRestrict {S₁ S₂ : Subtopos E} (h : S₁ ≤ S₂) :
    (Subtopos.restrict h).1.FullSubcategory ≌ S₁.1.FullSubcategory where
  functor := { obj X := ⟨X.obj.obj, X.property⟩, map φ := ObjectProperty.homMk φ.hom.hom }
  inverse :=
    { obj X := ⟨⟨X.obj, h X.obj X.property⟩, X.property⟩
      map φ := ObjectProperty.homMk (ObjectProperty.homMk φ.hom) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by ext; exact Category.id_comp _

/-- If `S₁ ≤ S₂` in `Subtopos E` and `S₁` is essential in `E`, then `Subtopos.restrict h` is
essential in `S₂.1.FullSubcategory`. -/
theorem isEssential_restrict_of_le {S₁ S₂ : Subtopos E} (h : S₁ ≤ S₂) (hE : S₁.IsEssential) :
    (Subtopos.restrict h).IsEssential := by
  let f := (Subtopos.restrict h).toGeometricEmbedding
  let g := S₂.toGeometricEmbedding
  refine GeometricEmbedding.IsEssential.of_comp (f := f) (g := g) ?_
  have hadj : S₁.reflector ⋙ (equivRestrict h).inverse ⊣ (f.comp g).directImage :=
    S₁.adj.comp (equivRestrict h).symm.toAdjunction
  have hiso : S₁.reflector ⋙ (equivRestrict h).inverse ≅ (f.comp g).inverseImage :=
    hadj.leftAdjointUniq (f.comp g).adj
  have hcomp : (S₁.reflector ⋙ (equivRestrict h).inverse).IsRightAdjoint :=
    @Functor.isRightAdjoint_comp _ _ _ _ _ _ S₁.reflector (equivRestrict h).inverse hE
      (equivRestrict h).isRightAdjoint_inverse
  exact @Functor.isRightAdjoint_of_iso _ _ _ _ _ _ hiso hcomp

/-- If `S₁ ≤ S₂` in `Subtopos E` and `S₁` is an essential presheaf subtopos of `E`, then
`Subtopos.restrict h` is an essential presheaf subtopos of `S₂.1.FullSubcategory`. -/
theorem isEssentialPresheaf_restrict_of_le {S₁ S₂ : Subtopos E} (h : S₁ ≤ S₂)
    (hEP : S₁.IsEssentialPresheaf) : (Subtopos.restrict h).IsEssentialPresheaf :=
  ⟨isEssential_restrict_of_le h hEP.1, (equivRestrict h).isPresheafTopos_iff.2 hEP.2⟩

end Restrict

end Subtopos

namespace GeometricEmbedding

section EssImage

variable {T : Type u₁} [Category.{v₁} T] {E : Type u₂} [Category.{v₂} E]

/-- For any geometric embedding `f : GeometricEmbedding T E`, `f.directImage.essImage` forms a
subtopos of `E`. -/
theorem isSubtopos_essImage (f : GeometricEmbedding T E) : f.directImage.essImage.IsSubtopos where
  exists_leftExactReflector := by
    let inst : Reflective f.directImage := { L := f.inverseImage, adj := f.adj }
    let e : T ≌ f.directImage.essImage.FullSubcategory :=
      @equivEssImageOfReflective _ _ _ _ f.directImage inst
    let comm : e.functor ⋙ f.directImage.essImage.ι ≅ f.directImage :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun φ ↦ by
        dsimp [e, equivEssImageOfReflective]; rw [Category.comp_id, Category.id_comp]
    let isoR : e.inverse ⋙ f.directImage ≅ f.directImage.essImage.ι :=
      Functor.isoWhiskerLeft e.inverse comm.symm ≪≫
        (Functor.associator e.inverse e.functor f.directImage.essImage.ι).symm ≪≫
        Functor.isoWhiskerRight e.counitIso f.directImage.essImage.ι ≪≫
        f.directImage.essImage.ι.leftUnitor
    exact ⟨f.inverseImage ⋙ e.functor, (f.adj.comp e.toAdjunction).ofNatIsoRight isoR,
      Limits.comp_preservesFiniteLimits _ _⟩

/-- Every geometric embedding `f : GeometricEmbedding T E` cuts out a subtopos
`f.essImageSubtopos : Subtopos E` whose underlying predicate is `f.directImage.essImage`. -/
noncomputable def essImageSubtopos (f : GeometricEmbedding T E) : Subtopos E :=
  ⟨f.directImage.essImage, f.isSubtopos_essImage⟩

@[simp] theorem essImageSubtopos_val (f : GeometricEmbedding T E) :
    f.essImageSubtopos.1 = f.directImage.essImage := rfl

@[grind =] theorem mem_essImageSubtopos_iff (f : GeometricEmbedding T E) (X : E) :
    X ∈ f.essImageSubtopos ↔ f.directImage.essImage X := Iff.rfl

/-- Explicit membership characterization `(f.essImageSubtopos).1 X ↔ f.directImage.essImage X`. -/
theorem essImageSubtopos_val_iff (f : GeometricEmbedding T E) (X : E) :
    f.essImageSubtopos.1 X ↔ f.directImage.essImage X := Iff.rfl

/-- Canonical categorical equivalence `T ≌ f.essImageSubtopos.1.FullSubcategory` induced by
corestricting `f.directImage` to its essential image. -/
noncomputable def equivEssImageSubtopos (f : GeometricEmbedding T E) :
    T ≌ f.essImageSubtopos.1.FullSubcategory :=
  let inst : Reflective f.directImage := { L := f.inverseImage, adj := f.adj }
  @equivEssImageOfReflective _ _ _ _ f.directImage inst

/-- The essential-image subtopos `f.essImageSubtopos` is essential if and only if `f` is
essential. -/
@[simp] theorem isEssential_essImageSubtopos_iff (f : GeometricEmbedding T E) :
    f.essImageSubtopos.IsEssential ↔ f.IsEssential := by
  let e := f.equivEssImageSubtopos
  let comm : e.functor ⋙ f.essImageSubtopos.1.ι ≅ f.directImage :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun φ ↦ by
      dsimp [e, equivEssImageSubtopos, equivEssImageOfReflective]
      rw [Category.comp_id, Category.id_comp]; rfl
  let isoR : e.inverse ⋙ f.directImage ≅ f.essImageSubtopos.1.ι :=
    Functor.isoWhiskerLeft e.inverse comm.symm ≪≫
      (Functor.associator e.inverse e.functor f.essImageSubtopos.1.ι).symm ≪≫
      Functor.isoWhiskerRight e.counitIso f.essImageSubtopos.1.ι ≪≫
      f.essImageSubtopos.1.ι.leftUnitor
  let adjL : f.inverseImage ⋙ e.functor ⊣ f.essImageSubtopos.1.ι :=
    (f.adj.comp e.toAdjunction).ofNatIsoRight isoR
  have hiso : f.essImageSubtopos.reflector ≅ f.inverseImage ⋙ e.functor :=
    f.essImageSubtopos.adj.leftAdjointUniq adjL
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomp := @Functor.isRightAdjoint_of_iso _ _ _ _ _ _ hiso h
    have hcomp' := @Functor.isRightAdjoint_comp _ _ _ _ _ _ _ _ hcomp e.isRightAdjoint_inverse
    let cancelIso : (f.inverseImage ⋙ e.functor) ⋙ e.inverse ≅ f.inverseImage :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e.unitIso.symm ≪≫
        f.inverseImage.rightUnitor
    exact @Functor.isRightAdjoint_of_iso _ _ _ _ _ _ cancelIso hcomp'
  · have hcomp := @Functor.isRightAdjoint_comp _ _ _ _ _ _ f.inverseImage e.functor h
      e.symm.isRightAdjoint_inverse
    exact @Functor.isRightAdjoint_of_iso _ _ _ _ _ _ hiso.symm hcomp

/-- Pushforward of a subtopos `S : Subtopos T` along a geometric embedding
`g : GeometricEmbedding T E`, given by `(S.toGeometricEmbedding.comp g).essImageSubtopos`. -/
noncomputable def mapSubtopos (g : GeometricEmbedding T E) (S : Subtopos T) : Subtopos E :=
  (S.toGeometricEmbedding.comp g).essImageSubtopos

/-- Definitional expansion of `GeometricEmbedding.mapSubtopos`. -/
theorem mapSubtopos_def (g : GeometricEmbedding T E) (S : Subtopos T) :
    g.mapSubtopos S = (S.toGeometricEmbedding.comp g).essImageSubtopos := rfl

/-- Pushing subtoposes forward along a geometric embedding is monotone. -/
theorem mapSubtopos_mono (g : GeometricEmbedding T E) : Monotone g.mapSubtopos :=
  fun _ _ h _ ⟨Y, ⟨e⟩⟩ ↦ ⟨⟨Y.obj, h Y.obj Y.property⟩, ⟨e⟩⟩

/-- If the pushforward `g.mapSubtopos S` along `g : GeometricEmbedding T E` is essential in `E`,
then `S` is essential in `T`. -/
theorem isEssential_of_mapSubtopos {g : GeometricEmbedding T E} {S : Subtopos T}
    (h : (g.mapSubtopos S).IsEssential) : S.IsEssential :=
  IsEssential.of_comp ((isEssential_essImageSubtopos_iff _).1 h)

end EssImage

section EssImagePresheaf

variable {T : Type u₁} [Category.{v} T] {E : Type u₂} [Category.{v} E]

/-- When `T` and `E` share morphism universe `v`, `f.essImageSubtopos.1.FullSubcategory` is a
presheaf topos if and only if `T` is a presheaf topos. -/
theorem isPresheafTopos_essImageSubtopos_iff (f : GeometricEmbedding T E) :
    IsPresheafTopos f.essImageSubtopos.1.FullSubcategory ↔ IsPresheafTopos T :=
  f.equivEssImageSubtopos.symm.isPresheafTopos_iff

/-- When `T` and `E` share morphism universe `v`, `f.essImageSubtopos` is an essential presheaf
subtopos if and only if `f` is essential and `T` is a presheaf topos. -/
@[simp] theorem isEssentialPresheaf_essImageSubtopos_iff (f : GeometricEmbedding T E) :
    f.essImageSubtopos.IsEssentialPresheaf ↔ f.IsEssential ∧ IsPresheafTopos T := by
  rw [Subtopos.isEssentialPresheaf_iff, isEssential_essImageSubtopos_iff,
    isPresheafTopos_essImageSubtopos_iff]

/-- When `T` and `E` share morphism universe `v`, if `g.mapSubtopos S` is an essential presheaf
subtopos of `E`, then `S` is an essential presheaf subtopos of `T`. -/
theorem isEssentialPresheaf_of_mapSubtopos {g : GeometricEmbedding T E} {S : Subtopos T}
    (h : (g.mapSubtopos S).IsEssentialPresheaf) : S.IsEssentialPresheaf := by
  rw [mapSubtopos_def, isEssentialPresheaf_essImageSubtopos_iff] at h
  exact ⟨IsEssential.of_comp h.1, h.2⟩

end EssImagePresheaf

end GeometricEmbedding

section EquivalenceTransport

variable {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']

/-- Auxiliary membership characterization for `mapSubtopos` along an equivalence. -/
private lemma mem_mapSubtopos_ofEquivalence_iff (e : E ≌ E') (S : Subtopos E) (Y : E') :
    ((GeometricEmbedding.ofEquivalence e).mapSubtopos S).1 Y ↔ S.1 (e.inverse.obj Y) := by
  change (S.1.ι ⋙ e.functor).essImage Y ↔ S.1 (e.inverse.obj Y)
  refine ⟨fun ⟨X, ⟨iso⟩⟩ ↦ ?_, fun hY ↦ ⟨⟨e.inverse.obj Y, hY⟩, ⟨e.counitIso.app Y⟩⟩⟩
  exact S.1.prop_of_iso (e.unitIso.app X.obj ≪≫ e.inverse.mapIso iso) X.property

/-- Any categorical equivalence `e : E ≌ E'` induces an order isomorphism
`Subtopos E ≃o Subtopos E'` preserving and reflecting essentiality and presheaf-topos status. -/
noncomputable def Equivalence.subtoposOrderIso (e : E ≌ E') : Subtopos E ≃o Subtopos E' where
  toFun := (GeometricEmbedding.ofEquivalence e).mapSubtopos
  invFun := (GeometricEmbedding.ofEquivalence e.symm).mapSubtopos
  left_inv S := Subtopos.ext fun X ↦ by
    rw [mem_mapSubtopos_ofEquivalence_iff, mem_mapSubtopos_ofEquivalence_iff]
    exact S.1.prop_iff_of_iso (e.unitIso.app X).symm
  right_inv S' := Subtopos.ext fun Y ↦ by
    rw [mem_mapSubtopos_ofEquivalence_iff, mem_mapSubtopos_ofEquivalence_iff]
    exact S'.1.prop_iff_of_iso (e.counitIso.app Y)
  map_rel_iff' {S₁ S₂} := by
    change ((GeometricEmbedding.ofEquivalence e).mapSubtopos S₁ ≤
      (GeometricEmbedding.ofEquivalence e).mapSubtopos S₂) ↔ S₁ ≤ S₂
    simp only [Subtopos.le_iff, mem_mapSubtopos_ofEquivalence_iff]
    refine ⟨fun h X hX ↦ ?_, fun h Y hY ↦ h _ hY⟩
    exact S₂.1.prop_of_iso (e.unitIso.app X).symm
      (h (e.functor.obj X) (S₁.1.prop_of_iso (e.unitIso.app X) hX))

@[simp] theorem Equivalence.subtoposOrderIso_val_iff (e : E ≌ E') (S : Subtopos E) (Y : E') :
    (e.subtoposOrderIso S).1 Y ↔ S.1 (e.inverse.obj Y) :=
  mem_mapSubtopos_ofEquivalence_iff e S Y

@[simp] theorem Equivalence.subtoposOrderIso_symm (e : E ≌ E') :
    (e.subtoposOrderIso).symm = e.symm.subtoposOrderIso := rfl

@[simp] theorem Equivalence.isEssential_subtoposOrderIso_iff (e : E ≌ E') (S : Subtopos E) :
    (e.subtoposOrderIso S).IsEssential ↔ S.IsEssential := by
  change ((GeometricEmbedding.ofEquivalence e).mapSubtopos S).IsEssential ↔ S.IsEssential
  refine ⟨GeometricEmbedding.isEssential_of_mapSubtopos, fun hS ↦ ?_⟩
  rw [GeometricEmbedding.mapSubtopos_def, GeometricEmbedding.isEssential_essImageSubtopos_iff]
  exact (S.isEssential_toGeometricEmbedding_iff.2 hS).comp
    (GeometricEmbedding.IsEssential.ofEquivalence e)

section

variable {E : Type u₁} [Category.{v} E] {E' : Type u₂} [Category.{v} E']

/-- Transporting a subtopos across `e : E ≌ E'` preserves and reflects presheaf-topos status. -/
theorem Equivalence.isPresheafTopos_subtoposOrderIso_iff (e : E ≌ E') (S : Subtopos E) :
    IsPresheafTopos (e.subtoposOrderIso S).1.FullSubcategory ↔
      IsPresheafTopos S.1.FullSubcategory :=
  GeometricEmbedding.isPresheafTopos_essImageSubtopos_iff _

@[simp] theorem Equivalence.isEssentialPresheaf_subtoposOrderIso_iff (e : E ≌ E')
    (S : Subtopos E) :
    (e.subtoposOrderIso S).IsEssentialPresheaf ↔ S.IsEssentialPresheaf := by
  rw [Subtopos.isEssentialPresheaf_iff, Subtopos.isEssentialPresheaf_iff,
    e.isEssential_subtoposOrderIso_iff, e.isPresheafTopos_subtoposOrderIso_iff]

end

end EquivalenceTransport

namespace GeometricEmbedding

section Over

variable {T : Type u₁} [Category.{v₁} T] {E : Type u₂} [Category.{v₂} E]

/-- **Slice stability of geometric embeddings**: for any geometric embedding
`f : GeometricEmbedding T E` and any object `A : T`, postcomposition
`Over.post f.directImage : Over A ⥤ Over (f.directImage.obj A)` underlies a geometric embedding
whose inverse image sends `u : X ⟶ f.directImage.obj A` to `(f.adj.homEquiv X A).symm u`. -/
noncomputable def over (f : GeometricEmbedding T E) (A : T) :
    GeometricEmbedding (Over A) (Over (f.directImage.obj A)) where
  inverseImage := Over.post f.inverseImage ⋙ Over.map (f.adj.counit.app A)
  directImage := Over.post f.directImage
  adj := Over.postAdjunctionRight f.adj
  fullyFaithful := f.fullyFaithful.over _
  preservesFiniteLimits := Limits.comp_preservesFiniteLimits _ _

@[simp] theorem over_directImage (f : GeometricEmbedding T E) (A : T) :
    (f.over A).directImage = Over.post f.directImage := rfl

@[simp] theorem over_inverseImage_obj_left (f : GeometricEmbedding T E) (A : T)
    (u : Over (f.directImage.obj A)) :
    ((f.over A).inverseImage.obj u).left = f.inverseImage.obj u.left := rfl

@[simp] theorem over_inverseImage_obj_hom (f : GeometricEmbedding T E) (A : T)
    (u : Over (f.directImage.obj A)) :
    ((f.over A).inverseImage.obj u).hom = (f.adj.homEquiv u.left A).symm u.hom := rfl

@[simp] theorem over_inverseImage_map_left (f : GeometricEmbedding T E) (A : T)
    {u v : Over (f.directImage.obj A)} (φ : u ⟶ v) :
    ((f.over A).inverseImage.map φ).left = f.inverseImage.map φ.left := rfl

end Over

end GeometricEmbedding

/-! ### 4. Grothendieck–Tierney bijection between subtoposes and Grothendieck topologies -/

section GrothendieckTierney

variable {C : Type u} [SmallCategory C]

namespace GeometricEmbedding

section InducedTopology

variable {T : Type u₁} [Category.{v₁} T]

/-- Morphism `(S.pullback g).functor ⟶ S.functor` given by postcomposition with `g : Y ⟶ X`. -/
private def pullbackSieveFunctorMap {X Y : C} (S : Sieve X) (g : Y ⟶ X) :
    (S.pullback g).functor ⟶ S.functor where
  app _ := TypeCat.ofHom fun h ↦ ⟨h.1 ≫ g, h.2⟩
  naturality _ _ _ := by ext ⟨h, _⟩; exact Subtype.ext (Category.assoc _ _ _)

/-- The sieve pullback inclusion `(S.pullback g).functorInclusion` is the pullback in
`Cᵒᵖ ⥤ Type u` of `S.functorInclusion` along `yoneda.map g`. -/
private lemma isPullback_pullback_functorInclusion {X Y : C} (S : Sieve X) (g : Y ⟶ X) :
    IsPullback (S.pullback g).functorInclusion (pullbackSieveFunctorMap S g)
      (yoneda.map g) S.functorInclusion := by
  refine IsPullback.of_forall_isPullback_app fun Z ↦ ?_
  rw [Types.isPullback_iff]
  refine ⟨by ext ⟨h, _⟩; rfl, fun a₁ a₂ h ↦ Subtype.ext h.1, fun b c hbc ↦ ?_⟩
  have hmem : (S.pullback g) b := by
    change S (b ≫ g)
    have hbc' : b ≫ g = c.1 := hbc
    exact hbc' ▸ c.2
  exact ⟨⟨b, hmem⟩, rfl, Subtype.ext hbc⟩

/-- A morphism in `T` is an isomorphism if and only if precomposition with it is bijective on
every target object `Z : T`. -/
private lemma isIso_iff_forall_bijective_comp {A B : T} (u : A ⟶ B) :
    IsIso u ↔ ∀ Z : T, Function.Bijective (fun v : B ⟶ Z ↦ u ≫ v) := by
  refine ⟨fun _ Z ↦ ⟨fun v₁ v₂ hv ↦ (cancel_epi u).1 hv,
    fun w ↦ ⟨inv u ≫ w, IsIso.hom_inv_id_assoc u w⟩⟩, fun h ↦ ?_⟩
  obtain ⟨r, hr⟩ := (h A).2 (𝟙 A)
  dsimp at hr
  refine ⟨r, hr, (h B).1 ?_⟩
  dsimp; rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

/-- For a geometric embedding `f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u)`, `f.inverseImage` inverts
`S.functorInclusion` if and only if `f.directImage.obj Z` satisfies the sheaf condition for `S`
for every `Z : T`. -/
theorem isIso_map_functorInclusion_iff (f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u))
    {X : C} (S : Sieve X) :
    IsIso (f.inverseImage.map S.functorInclusion) ↔
      ∀ Z : T, Presieve.IsSheafFor (f.directImage.obj Z) (S : Presieve X) := by
  rw [isIso_iff_forall_bijective_comp]
  refine forall_congr' fun Z ↦ ?_
  rw [f.adj.map_comp_bijective_iff, Presieve.isSheafFor_iff_yonedaSheafCondition,
    Presieve.YonedaSheafCondition, Function.bijective_iff_existsUnique]

/-- Pullback stability of sieve inclusions inverted by `f.inverseImage`. -/
theorem isIso_map_pullback_functorInclusion (f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u))
    {X Y : C} {S : Sieve X} (g : Y ⟶ X)
    (hS : IsIso (f.inverseImage.map S.functorInclusion)) :
    IsIso (f.inverseImage.map (S.pullback g).functorInclusion) :=
  ((isPullback_pullback_functorInclusion S g).map f.inverseImage).isIso_fst_of_isIso

/-- Transitivity of sieve inclusions inverted by `f.inverseImage`. -/
theorem isIso_map_functorInclusion_trans (f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u))
    {X : C} {S R : Sieve X} (hS : IsIso (f.inverseImage.map S.functorInclusion))
    (hR : ∀ ⦃Y : C⦄ ⦃g : Y ⟶ X⦄, S g →
      IsIso (f.inverseImage.map (R.pullback g).functorInclusion)) :
    IsIso (f.inverseImage.map R.functorInclusion) := by
  rw [isIso_map_functorInclusion_iff]
  intro W
  have hSW : ∀ {Z : C} (g : Z ⟶ X),
      Presieve.IsSheafFor (f.directImage.obj W) (S.pullback g : Presieve Z) := fun g ↦
    (isIso_map_functorInclusion_iff f (S.pullback g)).1
      (isIso_map_pullback_functorInclusion f g hS) W
  refine Presieve.isSheafFor_trans (f.directImage.obj W) S R
    (by simpa using hSW (𝟙 X)) (fun _ g _ ↦ (hSW g).isSeparatedFor) fun _ g hg ↦ ?_
  exact (isIso_map_functorInclusion_iff f (R.pullback g)).1 (hR hg) W

/-- **Grothendieck topology induced by a geometric embedding**: for any geometric embedding
`f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u)`, a sieve `S : Sieve X` belongs to `f.inducedTopology X`
if and only if `f.inverseImage.map S.functorInclusion` is an isomorphism in `T`. -/
def inducedTopology (f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u)) : GrothendieckTopology C where
  sieves _ := { S | IsIso (f.inverseImage.map S.functorInclusion) }
  top_mem' X := inferInstanceAs (IsIso (f.inverseImage.map (⊤ : Sieve X).functorInclusion))
  pullback_stable' _ _ _ g hS := isIso_map_pullback_functorInclusion f g hS
  transitive' _ _ hS _ hR := isIso_map_functorInclusion_trans f hS hR

@[simp, grind =] theorem mem_inducedTopology_iff (f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u))
    {X : C} {S : Sieve X} :
    S ∈ f.inducedTopology X ↔ IsIso (f.inverseImage.map S.functorInclusion) := Iff.rfl

/-- Every object in the image of `f.directImage` is a sheaf for `f.inducedTopology`. -/
private lemma isSheaf_inducedTopology_directImage_obj (f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u))
    (Z : T) : Presheaf.IsSheaf f.inducedTopology (f.directImage.obj Z) := by
  rw [isSheaf_iff_isSheaf_of_type]
  exact fun _ S hS ↦ (isIso_map_functorInclusion_iff f S).1 hS Z

/-- Equalizer sieve `{g : Y ⟶ X | P.map g.op x = P.map g.op y}` of two sections
`x, y : P.obj (op X)`. -/
private def equalizerSieve (P : Cᵒᵖ ⥤ Type u) {X : C} (x y : P.obj (op X)) : Sieve X where
  arrows Y g := P.map g.op x = P.map g.op y
  downward_closed {Y Z g} hg h := by rw [op_comp, Functor.map_comp]; exact congrArg (P.map h.op) hg

/-- `(equalizerSieve P x y).functorInclusion` forms a limit equalizer fork for
`yonedaEquiv.symm x` and `yonedaEquiv.symm y` in `Cᵒᵖ ⥤ Type u`. -/
private noncomputable def isLimitEqualizerSieveFork (P : Cᵒᵖ ⥤ Type u) {X : C}
    (x y : P.obj (op X)) :
    IsLimit (Fork.ofι (equalizerSieve P x y).functorInclusion (by
      ext Z g
      have hg' : P.map g.1.op x = P.map g.1.op y := g.2
      change (yonedaEquiv.symm x).app Z g.1 = (yonedaEquiv.symm y).app Z g.1
      simpa [yonedaEquiv_symm_app_apply] using hg') :
        Fork (yonedaEquiv.symm x) (yonedaEquiv.symm y)) :=
  Fork.IsLimit.mk _
    (fun s ↦
      { app Z := TypeCat.ofHom fun u ↦ ⟨s.ι.app Z u, by
          change P.map (s.ι.app Z u).op x = P.map (s.ι.app Z u).op y
          have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Z) u
          simpa [yonedaEquiv_symm_app_apply] using hcond⟩
        naturality _ _ φ := by
          ext u; dsimp; exact Subtype.ext (ConcreteCategory.congr_hom (s.ι.naturality φ) u) })
    (fun _ ↦ rfl)
    (fun s m hm ↦ by
      ext Z u
      refine Subtype.ext ?_
      change (m.app Z u).1 = s.ι.app Z u
      simpa using ConcreteCategory.congr_hom (NatTrans.congr_app hm Z) u)

/-- Preimage sieve `{g : Y ⟶ X | ∃ p, η.app (op Y) p = Q.map g.op q}` along a natural
transformation `η : P ⟶ Q`. -/
private def preimageSieve {P Q : Cᵒᵖ ⥤ Type u} (η : P ⟶ Q) {X : C} (q : Q.obj (op X)) :
    Sieve X where
  arrows Y g := ∃ p : P.obj (op Y), η.app (op Y) p = Q.map g.op q
  downward_closed {Y Z g} := by
    rintro ⟨p, hp⟩ h
    refine ⟨P.map h.op p, ?_⟩
    have hnat := ConcreteCategory.congr_hom (η.naturality h.op) p
    dsimp at hnat
    rw [hnat, hp, op_comp, Functor.map_comp]; rfl

/-- **Characterization of the essential image via `inducedTopology`-sheaves**: for any geometric
embedding `f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u)` and presheaf `P : Cᵒᵖ ⥤ Type u`, `P` belongs to
`f.directImage.essImage` if and only if `P` is a sheaf for `f.inducedTopology`. -/
theorem essImage_iff_isSheaf_inducedTopology (f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u))
    (P : Cᵒᵖ ⥤ Type u) :
    f.directImage.essImage P ↔ Presheaf.IsSheaf f.inducedTopology P := by
  refine ⟨fun ⟨Z, ⟨e⟩⟩ ↦ ?_, fun hP ↦ ?_⟩
  · rw [isSheaf_iff_isSheaf_of_type]
    exact Presieve.isSheaf_iso f.inducedTopology e
      ((isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_inducedTopology_directImage_obj f Z))
  · let Q := f.directImage.obj (f.inverseImage.obj P)
    let η : P ⟶ Q := f.adj.unit.app P
    have hQ : Presheaf.IsSheaf f.inducedTopology Q :=
      isSheaf_inducedTopology_directImage_obj f (f.inverseImage.obj P)
    have hIsoMapη : IsIso (f.inverseImage.map η) := inferInstance
    have hinj : ∀ X : C, Function.Injective (η.app (op X)) := by
      intro X x y hxy
      have hxy_hom : yonedaEquiv.symm x ≫ η = yonedaEquiv.symm y ≫ η :=
        yonedaEquiv.injective (by simpa [yonedaEquiv_comp] using hxy)
      have hmap_eq : f.inverseImage.map (yonedaEquiv.symm x) =
          f.inverseImage.map (yonedaEquiv.symm y) := by
        rw [← cancel_mono (f.inverseImage.map η), ← f.inverseImage.map_comp, hxy_hom,
          f.inverseImage.map_comp]
      let E := equalizerSieve P x y
      have hlim := isLimitForkMapOfIsLimit f.inverseImage _ (isLimitEqualizerSieveFork P x y)
      have hE : E ∈ f.inducedTopology X := by
        rw [mem_inducedTopology_iff]
        let c : Fork (f.inverseImage.map (yonedaEquiv.symm x))
            (f.inverseImage.map (yonedaEquiv.symm y)) := Fork.ofι (𝟙 _) (by simp [hmap_eq])
        have hfac : hlim.lift c ≫ f.inverseImage.map E.functorInclusion =
            𝟙 (f.inverseImage.obj (yoneda.obj X)) :=
          hlim.fac c WalkingParallelPair.zero
        refine ⟨hlim.lift c, ?_, hfac⟩
        apply Fork.IsLimit.hom_ext hlim
        change (f.inverseImage.map E.functorInclusion ≫ hlim.lift c) ≫
          f.inverseImage.map E.functorInclusion =
          𝟙 _ ≫ f.inverseImage.map E.functorInclusion
        rw [Category.assoc, hfac, Category.comp_id, Category.id_comp]
      exact (hP.isSheafFor E hE).isSeparatedFor.ext fun _ _ hg ↦ hg
    have hsurj : ∀ X : C, Function.Surjective (η.app (op X)) := by
      intro X q
      let R := preimageSieve η q
      let top : R.functor ⟶ P :=
        { app Z := TypeCat.ofHom fun g ↦ g.2.choose
          naturality Y Z φ := by
            ext g
            apply hinj Z.unop
            have hnat := ConcreteCategory.congr_hom (η.naturality φ) g.2.choose
            have hspec₁ : η.app (op Y.unop) g.2.choose = Q.map g.1.op q := g.2.choose_spec
            have hspec₂ : η.app (op Z.unop) (R.downward_closed g.2 φ.unop).choose =
                Q.map (φ.unop ≫ g.1).op q := (R.downward_closed g.2 φ.unop).choose_spec
            change η.app (op Z.unop) (R.downward_closed g.2 φ.unop).choose =
              (η.app Z) (P.map φ g.2.choose)
            dsimp at hnat ⊢
            rw [hspec₂, hnat, hspec₁, op_comp, Functor.map_comp]; rfl }
      have hpb : IsPullback R.functorInclusion top (yonedaEquiv.symm q) η := by
        refine IsPullback.of_forall_isPullback_app fun Z ↦ ?_
        rw [Types.isPullback_iff]
        refine ⟨?_, fun _ _ h ↦ Subtype.ext h.1, fun b c hbc ↦ ?_⟩
        · ext ⟨g, hg⟩
          change (yonedaEquiv.symm q).app Z g = η.app Z hg.choose
          have hspec : η.app (op Z.unop) hg.choose = Q.map g.op q := hg.choose_spec
          simpa [yonedaEquiv_symm_app_apply] using hspec.symm
        · have hbc' : Q.map b.op q = η.app Z c := by
            simpa [yonedaEquiv_symm_app_apply] using hbc
          have hmem : R b := ⟨c, hbc'.symm⟩
          refine ⟨⟨b, hmem⟩, rfl, hinj Z.unop ?_⟩
          have hspec : η.app (op Z.unop) hmem.choose = Q.map b.op q := hmem.choose_spec
          exact hspec.trans hbc'
      have hR : R ∈ f.inducedTopology X :=
        ((hpb.map f.inverseImage).isIso_fst_of_isIso :
          IsIso (f.inverseImage.map R.functorInclusion))
      let pHat : yoneda.obj X ⟶ P := (hP.isSheafFor R hR).extend top
      have hpHat : pHat ≫ η = yonedaEquiv.symm q :=
        (hQ.isSheafFor R hR).hom_ext _ _ <| by
          rw [← Category.assoc, (hP.isSheafFor R hR).functorInclusion_comp_extend, hpb.w]
      refine ⟨pHat.app (op X) (𝟙 X), ?_⟩
      simpa [yonedaEquiv_symm_app_apply] using
        ConcreteCategory.congr_hom (NatTrans.congr_app hpHat (op X)) (𝟙 X)
    have hIsoApp : ∀ Z : Cᵒᵖ, IsIso (η.app Z) := fun Z ↦
      (ConcreteCategory.isIso_iff_bijective (η.app Z)).2 ⟨hinj Z.unop, hsurj Z.unop⟩
    have : IsIso η := NatIso.isIso_of_isIso_app η
    exact f.adj.mem_essImage_of_unit_isIso P

/-- Canonical equivalence `T ≌ Sheaf f.inducedTopology (Type u)` for any geometric embedding
`f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u)`. -/
noncomputable def equivSheafInducedTopology (f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u)) :
    T ≌ Sheaf f.inducedTopology (Type u) :=
  f.equivEssImageSubtopos.trans
    { functor :=
        { obj X := ⟨X.obj, (f.essImage_iff_isSheaf_inducedTopology X.obj).1 X.property⟩
          map φ := ObjectProperty.homMk φ.hom }
      inverse :=
        { obj X := ⟨X.obj, (f.essImage_iff_isSheaf_inducedTopology X.obj).2 X.property⟩
          map φ := ObjectProperty.homMk φ.hom }
      unitIso := Iso.refl _
      counitIso := Iso.refl _ }

@[simp] theorem equivSheafInducedTopology_functor_obj_obj
    (f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u)) (X : T) :
    (f.equivSheafInducedTopology.functor.obj X).obj = f.directImage.obj X := rfl

end InducedTopology

end GeometricEmbedding

namespace GrothendieckTopology

/-- Replete closure under isomorphisms for `Presheaf.IsSheaf J` on `Cᵒᵖ ⥤ Type u`. -/
theorem isClosedUnderIsomorphisms_isSheaf (J : GrothendieckTopology C) :
    ObjectProperty.IsClosedUnderIsomorphisms (Presheaf.IsSheaf J (A := Type u)) where
  of_iso e hP := by
    rw [isSheaf_iff_isSheaf_of_type] at hP ⊢
    exact Presieve.isSheaf_iso J e hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`CategoryTheory.GrothendieckTopology.isClosedUnderIsomorphisms_isSheaf`. -/
abbrev instIsClosedUnderIsomorphismsIsSheaf := @isClosedUnderIsomorphisms_isSheaf

/-- Every Grothendieck topology `J` on a small category `C` defines a subtopos
`J.toSubtopos : Subtopos (Cᵒᵖ ⥤ Type u)` whose objects are the `J`-sheaves. -/
noncomputable def toSubtopos (J : GrothendieckTopology C) : Subtopos (Cᵒᵖ ⥤ Type u) :=
  have := isClosedUnderIsomorphisms_isSheaf J
  ⟨Presheaf.IsSheaf J,
    { exists_leftExactReflector :=
        ⟨presheafToSheaf J (Type u), sheafificationAdjunction J (Type u), inferInstance⟩ }⟩

@[simp] theorem toSubtopos_val (J : GrothendieckTopology C) :
    J.toSubtopos.1 = Presheaf.IsSheaf J := rfl

@[grind =] theorem mem_toSubtopos_iff (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type u) :
    P ∈ J.toSubtopos ↔ Presheaf.IsSheaf J P := Iff.rfl

/-- Canonical geometric embedding `Sheaf J (Type u) ↪ (Cᵒᵖ ⥤ Type u)` of `J`-sheaves via
`presheafToSheaf J (Type u) ⊣ sheafToPresheaf J (Type u)`. -/
noncomputable def toGeometricEmbedding (J : GrothendieckTopology C) :
    GeometricEmbedding (Sheaf J (Type u)) (Cᵒᵖ ⥤ Type u) where
  inverseImage := presheafToSheaf J (Type u)
  directImage := sheafToPresheaf J (Type u)
  adj := sheafificationAdjunction J (Type u)
  fullyFaithful := fullyFaithfulSheafToPresheaf J (Type u)
  preservesFiniteLimits := inferInstance

@[simp] theorem toGeometricEmbedding_inverseImage (J : GrothendieckTopology C) :
    J.toGeometricEmbedding.inverseImage = presheafToSheaf J (Type u) := rfl

@[simp] theorem toGeometricEmbedding_directImage (J : GrothendieckTopology C) :
    J.toGeometricEmbedding.directImage = sheafToPresheaf J (Type u) := rfl

@[simp] theorem toGeometricEmbedding_adj (J : GrothendieckTopology C) :
    J.toGeometricEmbedding.adj = sheafificationAdjunction J (Type u) := rfl

/-- The topology induced by `J.toGeometricEmbedding` recovers `J`. -/
@[simp] theorem inducedTopology_toGeometricEmbedding (J : GrothendieckTopology C) :
    J.toGeometricEmbedding.inducedTopology = J := by
  ext X S
  rw [GeometricEmbedding.mem_inducedTopology_iff,
    GeometricEmbedding.isIso_map_functorInclusion_iff]
  refine ⟨fun h ↦ ?_, fun hS Z ↦ Z.property.isSheafFor S hS⟩
  rw [J.mem_iff_isSheafFor_closedSieves]
  exact h ⟨(Functor.closedSieves J).toFunctor,
    (isSheaf_iff_isSheaf_of_type J _).2 (classifier_isSheaf J)⟩

/-- The topology induced by `J.toSubtopos.toGeometricEmbedding` recovers `J`. -/
@[simp] theorem inducedTopology_toSubtopos (J : GrothendieckTopology C) :
    J.toSubtopos.toGeometricEmbedding.inducedTopology = J := by
  ext X S
  have hiso : J.toSubtopos.toGeometricEmbedding.inverseImage ≅
      J.toGeometricEmbedding.inverseImage :=
    J.toSubtopos.adj.leftAdjointUniq (sheafificationAdjunction J (Type u))
  have hiff : S ∈ J.toSubtopos.toGeometricEmbedding.inducedTopology X ↔
      S ∈ J.toGeometricEmbedding.inducedTopology X := by
    simp only [GeometricEmbedding.mem_inducedTopology_iff]
    exact NatIso.isIso_map_iff hiso S.functorInclusion
  rw [hiff, inducedTopology_toGeometricEmbedding]

/-- Order reversal between Grothendieck topologies on `C` and their sheaf subtoposes:
`J₁ ≤ J₂ ↔ J₂.toSubtopos ≤ J₁.toSubtopos`. -/
theorem le_iff_toSubtopos_le {J₁ J₂ : GrothendieckTopology C} :
    J₁ ≤ J₂ ↔ J₂.toSubtopos ≤ J₁.toSubtopos := by
  refine ⟨fun h P hP ↦ Presheaf.IsSheaf.of_le h hP, fun h X S hS ↦ ?_⟩
  rw [← J₂.inducedTopology_toGeometricEmbedding, GeometricEmbedding.mem_inducedTopology_iff,
    GeometricEmbedding.isIso_map_functorInclusion_iff]
  exact fun Z ↦ (h Z.obj Z.property).isSheafFor S hS

end GrothendieckTopology

namespace Subtopos

/-- Every subtopos `S : Subtopos (Cᵒᵖ ⥤ Type u)` is recovered as the sheaf subtopos of its induced
Grothendieck topology. -/
@[simp] theorem toSubtopos_inducedTopology (S : Subtopos (Cᵒᵖ ⥤ Type u)) :
    S.toGeometricEmbedding.inducedTopology.toSubtopos = S := by
  ext P
  rw [GrothendieckTopology.toSubtopos_val,
    ← S.toGeometricEmbedding.essImage_iff_isSheaf_inducedTopology,
    toGeometricEmbedding_directImage]
  exact ⟨fun ⟨X, ⟨e⟩⟩ ↦ S.1.prop_of_iso e X.property, fun hP ↦ ⟨⟨P, hP⟩, ⟨Iso.refl P⟩⟩⟩

variable (C) in
/-- **Grothendieck–Tierney order anti-isomorphism**: subtoposes of `Cᵒᵖ ⥤ Type u` stand in
canonical order isomorphism with the dual lattice `(GrothendieckTopology C)ᵒᵈ` of Grothendieck
topologies on `C`. -/
noncomputable def orderIsoGrothendieckTopologyOp :
    Subtopos (Cᵒᵖ ⥤ Type u) ≃o (GrothendieckTopology C)ᵒᵈ where
  toFun S := OrderDual.toDual S.toGeometricEmbedding.inducedTopology
  invFun J := (OrderDual.ofDual J).toSubtopos
  left_inv := toSubtopos_inducedTopology
  right_inv J := OrderDual.toDual.injective (OrderDual.ofDual J).inducedTopology_toSubtopos
  map_rel_iff' {S₁ S₂} := by
    change S₂.toGeometricEmbedding.inducedTopology ≤ S₁.toGeometricEmbedding.inducedTopology ↔
      S₁ ≤ S₂
    rw [GrothendieckTopology.le_iff_toSubtopos_le, toSubtopos_inducedTopology,
      toSubtopos_inducedTopology]

@[simp] theorem orderIsoGrothendieckTopologyOp_apply (S : Subtopos (Cᵒᵖ ⥤ Type u)) :
    orderIsoGrothendieckTopologyOp C S =
      OrderDual.toDual S.toGeometricEmbedding.inducedTopology := rfl

@[simp] theorem orderIsoGrothendieckTopologyOp_symm_apply (J : (GrothendieckTopology C)ᵒᵈ) :
    (orderIsoGrothendieckTopologyOp C).symm J = (OrderDual.ofDual J).toSubtopos := rfl

/-- Over any nonempty small category `C`, the poset of subtoposes of `Cᵒᵖ ⥤ Type u` is nontrivial
(`(⊥ : GrothendieckTopology C).toSubtopos ≠ (⊤ : GrothendieckTopology C).toSubtopos`). -/
instance instNontrivialPresheaf [Nonempty C] : Nontrivial (Subtopos (Cᵒᵖ ⥤ Type u)) := by
  obtain ⟨X⟩ := ‹Nonempty C›
  refine ⟨(⊥ : GrothendieckTopology C).toSubtopos, (⊤ : GrothendieckTopology C).toSubtopos,
    fun h ↦ ?_⟩
  have htop : (⊥ : GrothendieckTopology C) = ⊤ := by
    calc (⊥ : GrothendieckTopology C)
      _ = (⊥ : GrothendieckTopology C).toSubtopos.toGeometricEmbedding.inducedTopology :=
        (GrothendieckTopology.inducedTopology_toSubtopos ⊥).symm
      _ = (⊤ : GrothendieckTopology C).toSubtopos.toGeometricEmbedding.inducedTopology := by rw [h]
      _ = ⊤ := GrothendieckTopology.inducedTopology_toSubtopos ⊤
  have hmem : (⊥ : Sieve X) ∈ (⊥ : GrothendieckTopology C) X := by
    rw [htop]; exact GrothendieckTopology.top_mem ⊤ X
  rw [GrothendieckTopology.bot_covering, ← Sieve.id_mem_iff_eq_top] at hmem
  exact hmem

/-- Concrete non-vacuity theorem witnessing distinct subtoposes on
`(ULift.{u} (Fin 2))ᵒᵖ ⥤ Type u`. -/
theorem nontrivial_finTwo : Nontrivial (Subtopos ((ULift.{u} (Fin 2))ᵒᵖ ⥤ Type u)) :=
  inferInstance

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `CategoryTheory.Subtopos.nontrivial_finTwo` in universe `0`. -/
abbrev instNontrivialFinTwo : Nontrivial (Subtopos ((Fin 2)ᵒᵖ ⥤ Type)) := inferInstance

end Subtopos

end GrothendieckTierney

end CategoryTheory
