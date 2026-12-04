/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Sites.RigidTopology.Irreducible
public import PaperLib.CategoryTheory.Sites.RigidTopology.Subtopos
public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.CategoryTheory.SingleObj

/-!
# Johnstone's Essential Presheaf Characterization of Rigid Grothendieck Topologies

This PaperLib module bridges rigid Grothendieck topologies and Grothendieck--Tierney subtoposes
to establish Johnstone's characterization of rigid topologies on idempotent-complete
(Cauchy-complete) small sites, proved under standard Lean axioms, together with a sharpness
counterexample on the two-element monoid with zero `SingleObj (WithZero Unit)`:

1. **Essential presheaf geometric embeddings from full embeddings**:
   for any fully faithful functor `φ : D ⥤ C` between small categories in the same universe,
   `CategoryTheory.Functor.FullyFaithful.presheafGeometricEmbedding` packages precomposition along
   `φ.op` and right Kan extension `φ.op.ran` into an essential geometric embedding
   `(Dᵒᵖ ⥤ Type u) ↪ (Cᵒᵖ ⥤ Type u)` whose essential-image subtopos is an essential presheaf
   subtopos and whose induced Grothendieck topology consists of the sieves containing all morphisms
   out of objects in the image of `φ` (`mem_inducedTopology_presheafGeometricEmbedding_iff`), making
   the induced topology rigid with every `φ.obj d` irreducible.
2. **Necessity on arbitrary small sites**:
   when `J` is a rigid Grothendieck topology on a small category `C`,
   `CategoryTheory.GrothendieckTopology.IsRigid.isEssential_toGeometricEmbedding`,
   `CategoryTheory.GrothendieckTopology.IsRigid.isEssential_toSubtopos`, and
   `CategoryTheory.GrothendieckTopology.IsRigid.isEssentialPresheaf_toSubtopos` show that
   `J.toSubtopos` is an essential presheaf subtopos of `Cᵒᵖ ⥤ Type u`.
3. **Johnstone's characterization on Cauchy-complete sites**:
   when `C` is idempotent-complete (`[IsIdempotentComplete C]`), any essential geometric embedding
   `(Dᵒᵖ ⥤ Type u) ↪ (Cᵒᵖ ⥤ Type u)` has inverse image naturally isomorphic to precomposition along
   `φ.op` for a fully faithful functor `φ : D ⥤ C`
   (`CategoryTheory.GeometricEmbedding.IsEssential.exists_fullyFaithful_iso_whiskeringLeft`),
   yielding `CategoryTheory.GrothendieckTopology.isRigid_of_isEssentialPresheaf_toSubtopos` and the
   full equivalence
   `CategoryTheory.GrothendieckTopology.isRigid_iff_isEssentialPresheaf_toSubtopos`.
4. **Sharpness of `[IsIdempotentComplete C]`**:
   `SingleObj (WithZero Unit)` is not idempotent-complete
   (`CategoryTheory.not_isIdempotentComplete_singleObj_withZero_unit`), and the Grothendieck
   topology `CategoryTheory.GrothendieckTopology.withZeroUnitTopology` corresponding to fixed
   points of the non-split zero idempotent cuts out an essential presheaf subtopos equivalent to
   `(Discrete Unit)ᵒᵖ ⥤ Type 0` (`isEssentialPresheaf_withZeroUnitTopology`) while failing to be
   rigid (`not_isRigid_withZeroUnitTopology`).

## Main definitions

* `CategoryTheory.Functor.FullyFaithful.presheafGeometricEmbedding`: the essential geometric
  embedding `(Dᵒᵖ ⥤ Type u) ↪ (Cᵒᵖ ⥤ Type u)` induced by a fully faithful functor `φ : D ⥤ C`, with
  inverse image `(Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (Type u)).obj φ.op` and direct image `φ.op.ran`.
* `CategoryTheory.GrothendieckTopology.withZeroUnitTopology`: the Grothendieck topology on the
  one-object category `SingleObj (WithZero Unit)` whose covering sieves are those containing the
  zero endomorphism `0`.

## Main results

* `CategoryTheory.GeometricEmbedding.inducedTopology_eq_of_iso_inverseImage`,
  `CategoryTheory.GeometricEmbedding.inducedTopology_ofEquivalence_comp`,
  `CategoryTheory.GeometricEmbedding.toSubtopos_inducedTopology_eq_essImageSubtopos`: invariance
  of `inducedTopology` under natural isomorphism of inverse images and precomposition with
  categorical equivalences, and identification of `f.inducedTopology.toSubtopos` with
  `f.essImageSubtopos`.
* `CategoryTheory.Functor.FullyFaithful.presheafGeometricEmbedding_inverseImage`,
  `CategoryTheory.Functor.FullyFaithful.presheafGeometricEmbedding_directImage`,
  `CategoryTheory.Functor.FullyFaithful.presheafGeometricEmbedding_adj`,
  `CategoryTheory.Functor.FullyFaithful.isEssential_presheafGeometricEmbedding`,
  `CategoryTheory.Functor.FullyFaithful.isEssentialPresheaf_essImageSubtopos`,
  `CategoryTheory.Functor.FullyFaithful.mem_inducedTopology_presheafGeometricEmbedding_iff`,
  `CategoryTheory.Functor.FullyFaithful.isIrreducible_inducedTopology_obj`,
  `CategoryTheory.Functor.FullyFaithful.isRigid_inducedTopology_presheafGeometricEmbedding`: the
  geometric embedding induced by a fully faithful functor `φ : D ⥤ C` is essential, cuts out an
  essential presheaf subtopos, and induces a rigid topology in which every `φ.obj d` is
  irreducible.
* `CategoryTheory.GrothendieckTopology.IsRigid.isEssential_toGeometricEmbedding`,
  `CategoryTheory.GrothendieckTopology.IsRigid.isEssential_toSubtopos`,
  `CategoryTheory.GrothendieckTopology.IsRigid.isEssentialPresheaf_toSubtopos`: every rigid
  Grothendieck topology on a small category defines an essential presheaf subtopos.
* `CategoryTheory.GeometricEmbedding.IsEssential.exists_fullyFaithful_iso_whiskeringLeft`: on a
  Cauchy-complete small category `C`, every essential geometric embedding
  `(Dᵒᵖ ⥤ Type u) ↪ (Cᵒᵖ ⥤ Type u)` has inverse image naturally isomorphic to precomposition
  along `φ.op` for a fully faithful functor `φ : D ⥤ C`.
* `CategoryTheory.GrothendieckTopology.isRigid_of_isEssentialPresheaf_toSubtopos`,
  `CategoryTheory.GrothendieckTopology.isRigid_iff_isEssentialPresheaf_toSubtopos`: Johnstone's
  characterization that on a Cauchy-complete small category `C`, `J.IsRigid` holds if and only if
  `J.toSubtopos.IsEssentialPresheaf`.
* `CategoryTheory.not_isIdempotentComplete_singleObj_withZero_unit`,
  `CategoryTheory.GrothendieckTopology.withZeroUnitTopology_def`,
  `CategoryTheory.GrothendieckTopology.mem_withZeroUnitTopology_iff`,
  `CategoryTheory.GrothendieckTopology.isEssentialPresheaf_withZeroUnitTopology`,
  `CategoryTheory.GrothendieckTopology.not_isRigid_withZeroUnitTopology`,
  `CategoryTheory.GrothendieckTopology.exists_isEssentialPresheaf_not_isRigid_withZero_unit`:
  sharpness counterexample showing `[IsIdempotentComplete C]` cannot be dropped.

## Notation

This module introduces no custom notation and uses Mathlib's standard category-theory, presheaf,
and site notation (`C ⥤ D`, `Cᵒᵖ`, `F ⋙ G`, `𝟭 C`, `𝟙 X`, `f ≫ g`, `f ≅ g`, `T' ≌ T`, `L ⊣ R`,
`Sieve X`, `GrothendieckTopology C`, `⊤`, `⊥`).

## Implementation notes

* Parts 1--3 are universe-polymorphic across small categories `C D : Type u` in any shared universe
  `u`.
* In `GrothendieckTopology.isRigid_of_isEssentialPresheaf_toSubtopos`,
  `GeometricEmbedding.IsEssential.exists_fullyFaithful_iso_whiskeringLeft` applies directly to any
  small presenting category `D` for `J.toSubtopos`, without requiring `[IsIdempotentComplete D]`.
* The sharpness counterexample in Part 4 is constructed explicitly on `SingleObj (WithZero Unit)`
  in `Type 0` via the two-sided adjunction `constSingleObjPresheafFunctor ⊣
  zeroFixedPresheafFunctor ⊣ constSingleObjPresheafFunctor` into `(Discrete Unit)ᵒᵖ ⥤ Type 0`.

## References

* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 1*][sga-4-tome-1], Lecture Notes in Math. **269**, Springer, 1972,
  Exposé II, §4.3, and Exposé IV, §4, doi:10.1007/BFb0081551, Zbl 0234.00007.
* [P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*][Elephant], Vol. 1,
  Oxford Logic Guides **43**, Oxford University Press, 2002, Sections A4.1, A4.3--A4.4, and
  C2.2.18.

## Tags

Grothendieck topology, rigid topology, irreducible object, geometric embedding, subtopos,
presheaf topos
-/

public section

universe u

namespace CategoryTheory

open Category Limits Opposite

/-! ### 1. Essential presheaf geometric embeddings from full embeddings -/

namespace GeometricEmbedding

section InducedTopologyHelpers

variable {C : Type u} [SmallCategory C]

/-- Geometric embeddings into `Cᵒᵖ ⥤ Type u` with naturally isomorphic inverse image functors
induce the same Grothendieck topology on `C`. -/
theorem inducedTopology_eq_of_iso_inverseImage {T : Type*} [Category* T]
    (f₁ f₂ : GeometricEmbedding T (Cᵒᵖ ⥤ Type u)) (e : f₁.inverseImage ≅ f₂.inverseImage) :
    f₁.inducedTopology = f₂.inducedTopology := by
  ext X S
  simp only [mem_inducedTopology_iff]
  exact NatIso.isIso_map_iff e S.functorInclusion

/-- Precomposing a geometric embedding `f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u)` with a categorical
equivalence `e : T' ≌ T` leaves `inducedTopology` unchanged. -/
@[simp]
theorem inducedTopology_ofEquivalence_comp {T : Type*} [Category* T] {T' : Type*} [Category* T']
    (e : T' ≌ T) (f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u)) :
    ((GeometricEmbedding.ofEquivalence e).comp f).inducedTopology = f.inducedTopology := by
  ext X S
  simp only [mem_inducedTopology_iff, comp_inverseImage, ofEquivalence_inverseImage,
    Functor.comp_map]
  exact ⟨fun h ↦ isIso_of_fully_faithful e.inverse _, fun _ ↦ inferInstance⟩

/-- For any geometric embedding `f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u)`, the sheaf subtopos of
`f.inducedTopology` coincides with `f.essImageSubtopos`. -/
theorem toSubtopos_inducedTopology_eq_essImageSubtopos {T : Type*} [Category* T]
    (f : GeometricEmbedding T (Cᵒᵖ ⥤ Type u)) :
    f.inducedTopology.toSubtopos = f.essImageSubtopos :=
  Subtopos.ext fun P ↦ (f.essImage_iff_isSheaf_inducedTopology P).symm

end InducedTopologyHelpers

end GeometricEmbedding

namespace Functor.FullyFaithful

section PresheafGeometricEmbedding

variable {D C : Type u} [SmallCategory D] [SmallCategory C] {φ : D ⥤ C}

/-- Every fully faithful functor `φ : D ⥤ C` between small categories induces a geometric embedding
`(Dᵒᵖ ⥤ Type u) ↪ (Cᵒᵖ ⥤ Type u)` whose inverse image is precomposition along `φ.op` and whose
direct image is right Kan extension `φ.op.ran`. -/
@[expose]
noncomputable def presheafGeometricEmbedding (hφ : φ.FullyFaithful) :
    GeometricEmbedding (Dᵒᵖ ⥤ Type u) (Cᵒᵖ ⥤ Type u) where
  inverseImage := (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (Type u)).obj φ.op
  directImage := φ.op.ran
  adj := φ.op.ranAdjunction (Type u)
  fullyFaithful := by
    have := hφ.op.full
    have := hφ.op.faithful
    exact (φ.op.ranAdjunction (Type u)).fullyFaithfulROfIsIsoCounit
  preservesFiniteLimits :=
    Limits.preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} _ fun _ _ _ ↦
      ((φ.op.lanAdjunction (Type u)).rightAdjoint_preservesLimits.{0, 0}).preservesLimitsOfShape

/-- The inverse image functor of `hφ.presheafGeometricEmbedding` is precomposition along
`φ.op`. -/
@[simp]
theorem presheafGeometricEmbedding_inverseImage (hφ : φ.FullyFaithful) :
    hφ.presheafGeometricEmbedding.inverseImage =
      (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (Type u)).obj φ.op := rfl

/-- The direct image functor of `hφ.presheafGeometricEmbedding` is right Kan extension
`φ.op.ran`. -/
@[simp]
theorem presheafGeometricEmbedding_directImage (hφ : φ.FullyFaithful) :
    hφ.presheafGeometricEmbedding.directImage = φ.op.ran := rfl

/-- The defining adjunction of `hφ.presheafGeometricEmbedding` is
`φ.op.ranAdjunction (Type u)`. -/
@[simp]
theorem presheafGeometricEmbedding_adj (hφ : φ.FullyFaithful) :
    hφ.presheafGeometricEmbedding.adj = φ.op.ranAdjunction (Type u) := rfl

/-- The presheaf geometric embedding induced by a fully faithful functor `φ : D ⥤ C` is essential,
with left adjoint given by left Kan extension `φ.op.lan`. -/
theorem isEssential_presheafGeometricEmbedding (hφ : φ.FullyFaithful) :
    hφ.presheafGeometricEmbedding.IsEssential :=
  (φ.op.lanAdjunction (Type u)).isRightAdjoint

/-- For any fully faithful functor `φ : D ⥤ C` between small categories, the essential image of
`hφ.presheafGeometricEmbedding` is an essential presheaf subtopos of `Cᵒᵖ ⥤ Type u`. -/
theorem isEssentialPresheaf_essImageSubtopos (hφ : φ.FullyFaithful) :
    hφ.presheafGeometricEmbedding.essImageSubtopos.IsEssentialPresheaf :=
  hφ.presheafGeometricEmbedding.isEssentialPresheaf_essImageSubtopos_iff.2
    ⟨hφ.isEssential_presheafGeometricEmbedding, isPresheafTopos_presheaf D⟩

/-- A sieve `S : Sieve X` belongs to the Grothendieck topology on `C` induced by
`hφ.presheafGeometricEmbedding` if and only if `S` contains every morphism `g : φ.obj d ⟶ X` from
objects in the image of `φ`. -/
theorem mem_inducedTopology_presheafGeometricEmbedding_iff (hφ : φ.FullyFaithful)
    {X : C} {S : Sieve X} :
    S ∈ hφ.presheafGeometricEmbedding.inducedTopology X ↔
      ∀ (d : D) (g : φ.obj d ⟶ X), S g := by
  rw [GeometricEmbedding.mem_inducedTopology_iff, presheafGeometricEmbedding_inverseImage]
  refine ⟨fun h d g ↦ ?_, fun h ↦ ?_⟩
  · have hd : IsIso ((((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (Type u)).obj φ.op).map
        S.functorInclusion).app (op d)) := inferInstance
    have hbij := (ConcreteCategory.isIso_iff_bijective _).1 hd
    obtain ⟨⟨_, hg'⟩, rfl⟩ := hbij.2 g
    exact hg'
  · have : ∀ d, IsIso ((((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (Type u)).obj φ.op).map
        S.functorInclusion).app d) := fun d ↦ by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨fun _ _ ha ↦ Subtype.ext ha, fun g ↦ ⟨⟨g, h d.unop g⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _

/-- Every object `φ.obj d` in the image of a fully faithful functor `φ : D ⥤ C` is irreducible for
`hφ.presheafGeometricEmbedding.inducedTopology`. -/
theorem isIrreducible_inducedTopology_obj (hφ : φ.FullyFaithful) (d : D) :
    hφ.presheafGeometricEmbedding.inducedTopology.IsIrreducible (φ.obj d) := by
  rw [GrothendieckTopology.isIrreducible_iff_forall_id_mem]
  exact fun _ hS ↦ (hφ.mem_inducedTopology_presheafGeometricEmbedding_iff.1 hS) d (𝟙 (φ.obj d))

/-- For any fully faithful functor `φ : D ⥤ C` between small categories, the induced Grothendieck
topology `hφ.presheafGeometricEmbedding.inducedTopology` on `C` is rigid. -/
theorem isRigid_inducedTopology_presheafGeometricEmbedding (hφ : φ.FullyFaithful) :
    hφ.presheafGeometricEmbedding.inducedTopology.IsRigid := by
  intro X
  rw [hφ.mem_inducedTopology_presheafGeometricEmbedding_iff]
  exact fun d g ↦ ⟨φ.obj d, 𝟙 (φ.obj d), g,
    hφ.isIrreducible_inducedTopology_obj d, Category.id_comp g⟩

end PresheafGeometricEmbedding

end Functor.FullyFaithful

/-! ### 2. Rigid topologies induce essential presheaf subtoposes -/

namespace GrothendieckTopology

section RigidImpliesEssentialPresheaf

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

/-- If `J` is a rigid Grothendieck topology on a small category `C`, its canonical geometric
embedding `J.toGeometricEmbedding : Sheaf J (Type u) ↪ (Cᵒᵖ ⥤ Type u)` is essential. -/
theorem IsRigid.isEssential_toGeometricEmbedding (hJ : J.IsRigid) :
    J.toGeometricEmbedding.IsEssential :=
  hJ.isRightAdjoint_presheafToSheaf

/-- If `J` is a rigid Grothendieck topology on a small category `C`, the sheaf subtopos
`J.toSubtopos : Subtopos (Cᵒᵖ ⥤ Type u)` is essential. -/
theorem IsRigid.isEssential_toSubtopos (hJ : J.IsRigid) :
    J.toSubtopos.IsEssential :=
  Subtopos.IsEssential.of_adj (sheafificationAdjunction J (Type u))
    hJ.isRightAdjoint_presheafToSheaf

/-- **Rigid Topologies Define Essential Presheaf Subtoposes**: if `J` is a rigid Grothendieck
topology on a small category `C`, then `J.toSubtopos` is an essential presheaf subtopos of
`Cᵒᵖ ⥤ Type u`. -/
theorem IsRigid.isEssentialPresheaf_toSubtopos (hJ : J.IsRigid) :
    J.toSubtopos.IsEssentialPresheaf :=
  ⟨hJ.isEssential_toSubtopos,
    ⟨J.irreducibleProp.FullSubcategory, inferInstance, ⟨hJ.sheafEquivPresheafIrreducible⟩⟩⟩

end RigidImpliesEssentialPresheaf

end GrothendieckTopology

/-! ### 3. Johnstone's characterization on Cauchy-complete sites -/

section JohnstoneCharacterization

/-- In any adjoint triple `L ⊣ M ⊣ R` where the right adjoint `R` is fully faithful, the unit of
`L ⊣ M` is an isomorphism and hence the left adjoint `L` is also fully faithful. -/
private noncomputable def fullyFaithfulLeftOfAdjointTriple
    {A : Type*} [Category* A] {B : Type*} [Category* B]
    {L : A ⥤ B} {M : B ⥤ A} {R : A ⥤ B}
    (adjLM : L ⊣ M) (adjMR : M ⊣ R) [R.Full] [R.Faithful] :
    L.FullyFaithful := by
  have hUnitApp : ∀ X : A, IsIso (adjLM.unit.app X) := fun X ↦ by
    apply isIso_of_coyoneda_map_bijective
    intro Y
    let e : (M.obj (L.obj X) ⟶ Y) ≃ (X ⟶ Y) :=
      ((adjMR.homEquiv (L.obj X) Y).trans (adjLM.homEquiv X (R.obj Y))).trans
        ((Iso.refl X).homCongr (asIso (adjMR.counit.app Y)))
    dsimp only [Functor.comp_obj, Functor.id_obj]
    convert e.bijective using 1
    funext u
    dsimp [e, Iso.homCongr]
    rw [Category.id_comp, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
      Functor.map_comp, Category.assoc, adjMR.counit_naturality u,
      ← Category.assoc (M.map _), adjMR.left_triangle_components (L.obj X), Category.id_comp]
  have : IsIso adjLM.unit := NatIso.isIso_of_isIso_app _
  exact adjLM.fullyFaithfulLOfIsIsoUnit

/-- Given `L ⊣ M` between `Dᵒᵖ ⥤ Type u` and `Cᵒᵖ ⥤ Type u` where `M` is a left adjoint (`M ⊣ R`),
every `L.obj (yoneda.obj d)` is a retract of a representable presheaf `yoneda.obj c` (`c : C`). -/
private lemma exists_retract_yoneda_of_adjointTriple
    {D C : Type u} [SmallCategory D] [SmallCategory C]
    {L : (Dᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u)} {M : (Cᵒᵖ ⥤ Type u) ⥤ (Dᵒᵖ ⥤ Type u)}
    {R : (Dᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u)}
    (adjLM : L ⊣ M) (adjMR : M ⊣ R) (d : D) :
    ∃ (c : C) (u : L.obj (yoneda.obj d) ⟶ yoneda.obj c)
      (v : yoneda.obj c ⟶ L.obj (yoneda.obj d)), u ≫ v = 𝟙 (L.obj (yoneda.obj d)) := by
  let P : Cᵒᵖ ⥤ Type u := L.obj (yoneda.obj d)
  let evIso : coyoneda.obj (op P) ≅ M ⋙ (evaluation Dᵒᵖ (Type u)).obj (op d) :=
    NatIso.ofComponents
      (fun Q ↦ ((adjLM.homEquiv (yoneda.obj d) Q).trans yonedaEquiv).toIso)
      (fun {Q₁ Q₂} β ↦ by
        ext f
        dsimp [Equiv.toIso]
        rw [adjLM.homEquiv_naturality_right, yonedaEquiv_comp])
  have : PreservesColimitsOfSize.{u, u} M := adjMR.leftAdjoint_preservesColimits
  have : PreservesColimitsOfShape P.Elementsᵒᵖ
      (M ⋙ (evaluation Dᵒᵖ (Type u)).obj (op d)) :=
    Limits.comp_preservesColimitsOfShape M ((evaluation Dᵒᵖ (Type u)).obj (op d))
  have : PreservesColimitsOfShape P.Elementsᵒᵖ (coyoneda.obj (op P)) :=
    Limits.preservesColimitsOfShape_of_natIso evIso.symm
  let kc := Functor.Elements.yonedaCocone P
  let hkc := isColimitOfPreserves (coyoneda.obj (op P)) (Functor.Elements.isColimitYonedaCocone P)
  obtain ⟨j, u, hu⟩ := Types.jointly_surjective_of_isColimit hkc (𝟙 P)
  exact ⟨j.unop.1.unop, u, kc.ι.app j, hu⟩

/-- On an idempotent-complete category `C`, any retract of `yoneda.obj c` in `Cᵒᵖ ⥤ Type u` belongs
to the essential image of `yoneda : C ⥤ (Cᵒᵖ ⥤ Type u)`. -/
private lemma mem_essImage_yoneda_of_retract
    {C : Type u} [SmallCategory C] [IsIdempotentComplete C]
    {P : Cᵒᵖ ⥤ Type u} {c : C} (u : P ⟶ yoneda.obj c) (v : yoneda.obj c ⟶ P)
    (huv : u ≫ v = 𝟙 P) :
    yoneda.essImage P := by
  let p : c ⟶ c := yoneda.preimage (v ≫ u)
  have hp_map : yoneda.map p = v ≫ u := yoneda.map_preimage (v ≫ u)
  have hp : p ≫ p = p := yoneda.map_injective <| by
    rw [yoneda.map_comp, hp_map, Category.assoc, ← Category.assoc u v u, huv, Category.id_comp]
  obtain ⟨c', i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split c p hp
  refine ⟨c', ⟨{
    hom := yoneda.map i ≫ v
    inv := u ≫ yoneda.map e
    hom_inv_id := by
      rw [Category.assoc, ← Category.assoc v u, ← hp_map, ← yoneda.map_comp, ← yoneda.map_comp,
        ← hei, ← Category.assoc i (e ≫ i) e, ← Category.assoc i e i, hie, Category.id_comp,
        hie, yoneda.map_id]
    inv_hom_id := by
      rw [Category.assoc, ← Category.assoc (yoneda.map e), ← yoneda.map_comp, hei, hp_map,
        Category.assoc, ← Category.assoc u v (u ≫ v), huv, Category.id_comp] }⟩⟩

/-- Given `L ⊣ M` and `φ : D ⥤ C` satisfying `φ ⋙ yoneda ≅ yoneda ⋙ L`, `M` is naturally
isomorphic to precomposition `(Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (Type u)).obj φ.op`. -/
private noncomputable def isoWhiskeringLeftOfCompYonedaIso
    {D C : Type u} [SmallCategory D] [SmallCategory C]
    {L : (Dᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u)} {M : (Cᵒᵖ ⥤ Type u) ⥤ (Dᵒᵖ ⥤ Type u)}
    (adjLM : L ⊣ M) (φ : D ⥤ C) (isoYL : φ ⋙ yoneda ≅ yoneda ⋙ L) :
    M ≅ (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (Type u)).obj φ.op :=
  NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents
      (fun d ↦
        (yonedaEquiv.symm.trans <|
          (adjLM.homEquiv (yoneda.obj d.unop) F).symm.trans <|
            ((isoYL.app d.unop).homCongr (Iso.refl F)).symm.trans yonedaEquiv).toIso)
      (fun {d₁ d₂} f ↦ by
        ext x
        dsimp [Equiv.toIso, Iso.homCongr]
        rw [Category.comp_id, Category.comp_id, yonedaEquiv_symm_map,
          adjLM.homEquiv_naturality_left_symm, yonedaEquiv_naturality]
        congr 1
        have hnat := isoYL.hom.naturality f.unop
        dsimp at hnat
        rw [← Category.assoc, ← hnat, Category.assoc]))
    (fun {F₁ F₂} β ↦ by
      ext d x
      dsimp [NatIso.ofComponents, Equiv.toIso, Iso.homCongr]
      rw [Category.comp_id, Category.comp_id, ← yonedaEquiv_symm_naturality_right,
        adjLM.homEquiv_naturality_right_symm, ← Category.assoc, yonedaEquiv_comp])

/-- **Essential Presheaf Geometric Embeddings into Cauchy-Complete Presheaf Categories**: if `C` is
an idempotent-complete small category, every essential geometric embedding
`g : GeometricEmbedding (Dᵒᵖ ⥤ Type u) (Cᵒᵖ ⥤ Type u)` from a small presheaf category arises up to
natural isomorphism of inverse images from a fully faithful functor `φ : D ⥤ C`. -/
theorem GeometricEmbedding.IsEssential.exists_fullyFaithful_iso_whiskeringLeft
    {D C : Type u} [SmallCategory D] [SmallCategory C] [IsIdempotentComplete C]
    {g : GeometricEmbedding (Dᵒᵖ ⥤ Type u) (Cᵒᵖ ⥤ Type u)} (hg : g.IsEssential) :
    ∃ (φ : D ⥤ C) (hφ : φ.FullyFaithful),
      Nonempty (g.inverseImage ≅ hφ.presheafGeometricEmbedding.inverseImage) := by
  have : g.inverseImage.IsRightAdjoint := hg
  let L := g.inverseImage.leftAdjoint
  let adjLM : L ⊣ g.inverseImage := Adjunction.ofIsRightAdjoint g.inverseImage
  -- Step 1: `L` is fully faithful and sends representables to retracts of representables.
  let hL : L.FullyFaithful := fullyFaithfulLeftOfAdjointTriple adjLM g.adj
  have hEss : ∀ d : D, yoneda.essImage ((yoneda ⋙ L).obj d) := fun d ↦ by
    obtain ⟨c, u, v, huv⟩ := exists_retract_yoneda_of_adjointTriple adjLM g.adj d
    exact mem_essImage_yoneda_of_retract u v huv
  -- Step 2: Lift `yoneda ⋙ L` along `yoneda` to a fully faithful functor `φ : D ⥤ C`.
  let φ : D ⥤ C := Functor.essImage.liftFunctor (yoneda ⋙ L) yoneda hEss
  let isoYL : φ ⋙ yoneda ≅ yoneda ⋙ L :=
    Functor.essImage.liftFunctorCompIso (yoneda ⋙ L) yoneda hEss
  let hYL : (yoneda ⋙ L).FullyFaithful := (Functor.FullyFaithful.ofFullyFaithful yoneda).comp hL
  let hφ : φ.FullyFaithful := Functor.FullyFaithful.ofCompFaithful (hYL.ofIso isoYL.symm)
  -- Step 3: Recover `g.inverseImage ≅ (whiskeringLeft _ _ _).obj φ.op` via Yoneda and `L ⊣ g^*`.
  exact ⟨φ, hφ, ⟨isoWhiskeringLeftOfCompYonedaIso adjLM φ isoYL⟩⟩

namespace GrothendieckTopology

section CauchyComplete

variable {C : Type u} [SmallCategory C] [IsIdempotentComplete C]

/-- **Johnstone's Sufficiency Theorem on Cauchy-Complete Sites**: on an idempotent-complete small
category `C`, any Grothendieck topology `J` whose sheaf subtopos `J.toSubtopos` is an essential
presheaf subtopos of `Cᵒᵖ ⥤ Type u` is rigid. -/
theorem isRigid_of_isEssentialPresheaf_toSubtopos {J : GrothendieckTopology C}
    (h : J.toSubtopos.IsEssentialPresheaf) : J.IsRigid := by
  obtain ⟨hEss, ⟨D, hD, ⟨e₀⟩⟩⟩ := h
  let g : GeometricEmbedding (Dᵒᵖ ⥤ Type u) (Cᵒᵖ ⥤ Type u) :=
    (GeometricEmbedding.ofEquivalence e₀.symm).comp J.toSubtopos.toGeometricEmbedding
  have hgEss : g.IsEssential :=
    (GeometricEmbedding.IsEssential.ofEquivalence e₀.symm).comp
      (J.toSubtopos.isEssential_toGeometricEmbedding_iff.2 hEss)
  obtain ⟨φ, hφ, ⟨isoM⟩⟩ := hgEss.exists_fullyFaithful_iso_whiskeringLeft
  have hJ_eq : J = hφ.presheafGeometricEmbedding.inducedTopology := by
    calc J
      _ = J.toSubtopos.toGeometricEmbedding.inducedTopology :=
        (J.inducedTopology_toSubtopos).symm
      _ = g.inducedTopology :=
        (GeometricEmbedding.inducedTopology_ofEquivalence_comp e₀.symm _).symm
      _ = hφ.presheafGeometricEmbedding.inducedTopology :=
        GeometricEmbedding.inducedTopology_eq_of_iso_inverseImage g
          hφ.presheafGeometricEmbedding isoM
  exact hJ_eq ▸ hφ.isRigid_inducedTopology_presheafGeometricEmbedding

/-- **Johnstone's Characterization of Rigid Topologies on Cauchy-Complete Sites**: on an
idempotent-complete small category `C`, a Grothendieck topology `J` is rigid if and only if
`J.toSubtopos` is an essential presheaf subtopos of `Cᵒᵖ ⥤ Type u`. -/
theorem isRigid_iff_isEssentialPresheaf_toSubtopos (J : GrothendieckTopology C) :
    J.IsRigid ↔ J.toSubtopos.IsEssentialPresheaf :=
  ⟨IsRigid.isEssentialPresheaf_toSubtopos, isRigid_of_isEssentialPresheaf_toSubtopos⟩

end CauchyComplete

end GrothendieckTopology

end JohnstoneCharacterization

/-! ### 4. Sharpness of `[IsIdempotentComplete C]` on `SingleObj (WithZero Unit)` -/

section SharpnessCounterexample

/-- The unique object of `SingleObj (WithZero Unit)`. -/
private abbrev star₀ : SingleObj (WithZero Unit) := SingleObj.star (WithZero Unit)

/-- The unique object of `(Discrete Unit)ᵒᵖ`. -/
private abbrev pt₀ : (Discrete Unit)ᵒᵖ := op (Discrete.mk ())

/-- View a morphism in `SingleObj (WithZero Unit)` as an element of `WithZero Unit`. -/
private def toWZ {X Y : SingleObj (WithZero Unit)} (f : X ⟶ Y) : WithZero Unit := f

/-- Zero morphism `X ⟶ Y` in `SingleObj (WithZero Unit)`. -/
private def zeroHom (X Y : SingleObj (WithZero Unit)) : X ⟶ Y :=
  (0 : WithZero Unit)

/-- The zero endomorphism `0 : star₀ ⟶ star₀`. -/
private abbrev zeroEndo : star₀ ⟶ star₀ := zeroHom star₀ star₀

/-- The one-object category `SingleObj (WithZero Unit)` associated to the two-element monoid with
zero `{1, 0}` is not idempotent-complete: the zero endomorphism `0` is idempotent (`0 * 0 = 0`)
and distinct from `1`, whereas any splitting `i ≫ e = 1` and `e ≫ i = 0` contradicts
commutativity of `WithZero Unit`. -/
theorem not_isIdempotentComplete_singleObj_withZero_unit :
    ¬ IsIdempotentComplete (SingleObj (WithZero Unit)) := by
  intro _
  have hp : zeroEndo ≫ zeroEndo = zeroEndo := zero_mul (0 : WithZero Unit)
  obtain ⟨_, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split star₀ zeroEndo hp
  have h1 : toWZ e * toWZ i = 1 := hie
  have h0 : toWZ i * toWZ e = 0 := hei
  exact zero_ne_one (h0.symm.trans ((mul_comm (toWZ i) (toWZ e)).trans h1))

namespace GrothendieckTopology

/-- Every element of `WithZero Unit` is either `0` or `1`. -/
private lemma eq_zero_or_eq_one_withZero_unit (x : WithZero Unit) : x = 0 ∨ x = 1 := by
  induction x using WithZero.recZeroCoe with
  | zero => exact Or.inl rfl
  | coe u => exact Or.inr (by rw [Subsingleton.elim u 1, WithZero.coe_one])

/-- Evaluation of a presheaf `F : (SingleObj (WithZero Unit))ᵒᵖ ⥤ Type 0` at the non-split
idempotent `(star, 0)`, realized as a functor into `(Discrete Unit)ᵒᵖ ⥤ Type 0` sending `F` to its
`0`-fixed sections `{x : F.obj (op star) // F.map 0.op x = x}`. -/
private noncomputable def zeroFixedPresheafFunctor :
    ((SingleObj (WithZero Unit))ᵒᵖ ⥤ Type 0) ⥤ ((Discrete Unit)ᵒᵖ ⥤ Type 0) where
  obj F :=
    { obj _ := { x : F.obj (op star₀) // F.map zeroEndo.op x = x }
      map _ := 𝟙 _ }
  map {F₁ F₂} α :=
    { app _ := TypeCat.ofHom fun x ↦
        ⟨α.app (op star₀) x.1, by
          have hnat := α.naturality_apply zeroEndo.op x.1
          rw [← hnat, x.2]⟩ }

/-- Constant presheaf embedding `((Discrete Unit)ᵒᵖ ⥤ Type 0) ⥤ ((SingleObj (WithZero Unit))ᵒᵖ ⥤
Type 0)` evaluating at `op (Discrete.mk ())`. -/
private noncomputable def constSingleObjPresheafFunctor :
    ((Discrete Unit)ᵒᵖ ⥤ Type 0) ⥤ ((SingleObj (WithZero Unit))ᵒᵖ ⥤ Type 0) where
  obj G := { obj _ := G.obj pt₀, map _ := 𝟙 _ }
  map β := { app _ := β.app pt₀ }

/-- Construct a natural transformation on `(Discrete Unit)ᵒᵖ ⥤ Type 0` from its unique component. -/
private def mkNatTransDiscreteUnitOp {G₁ G₂ : (Discrete Unit)ᵒᵖ ⥤ Type 0}
    (u : G₁.obj pt₀ ⟶ G₂.obj pt₀) : G₁ ⟶ G₂ where
  app _ := u
  naturality {d₁ d₂} f := by
    have hd₁ : d₁ = pt₀ := rfl
    have hd₂ : d₂ = pt₀ := rfl
    subst hd₁ hd₂
    rw [Subsingleton.elim f (𝟙 pt₀), Functor.map_id, Functor.map_id,
      Category.id_comp, Category.comp_id]

/-- Full faithfulness of `constSingleObjPresheafFunctor`. -/
private noncomputable def fullyFaithfulConstSingleObjPresheafFunctor :
    constSingleObjPresheafFunctor.FullyFaithful where
  preimage α := mkNatTransDiscreteUnitOp (α.app (op star₀))
  map_preimage _ := by ext _ _; rfl
  preimage_map _ := by ext _ _; rfl

/-- Right adjunction `zeroFixedPresheafFunctor ⊣ constSingleObjPresheafFunctor`. -/
private noncomputable def zeroFixedAdjConst :
    zeroFixedPresheafFunctor ⊣ constSingleObjPresheafFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv F G :=
        { toFun u :=
            { app X := TypeCat.ofHom fun x ↦
                u.app pt₀ ⟨F.map (zeroHom star₀ X.unop).op x, by
                  dsimp only
                  rw [← Functor.map_comp_apply, ← op_comp]
                  have hz : zeroEndo ≫ zeroHom star₀ X.unop = zeroHom star₀ X.unop :=
                    zero_mul (0 : WithZero Unit)
                  rw [hz]⟩
              naturality {X Y} g := by
                ext x
                refine congrArg (u.app pt₀) (Subtype.ext ?_)
                change F.map (zeroHom star₀ Y.unop).op (F.map g x) =
                  F.map (zeroHom star₀ X.unop).op x
                rw [← Functor.map_comp_apply]
                have hz : g ≫ (zeroHom star₀ Y.unop).op = (zeroHom star₀ X.unop).op :=
                  Quiver.Hom.unop_inj (mul_zero (toWZ g.unop))
                rw [hz] }
          invFun v := mkNatTransDiscreteUnitOp (TypeCat.ofHom fun x ↦ v.app (op star₀) x.1)
          left_inv u := by
            ext _ ⟨x, hx⟩
            exact congrArg (u.app pt₀) (Subtype.ext hx)
          right_inv v := by
            ext X x
            have hX : X = op star₀ := rfl
            subst hX
            exact v.naturality_apply zeroEndo.op x }
      homEquiv_naturality_left_symm _ _ := by ext _ _; rfl
      homEquiv_naturality_right _ _ := by ext _ _; rfl }

/-- Left adjunction `constSingleObjPresheafFunctor ⊣ zeroFixedPresheafFunctor`. -/
private noncomputable def constAdjZeroFixed :
    constSingleObjPresheafFunctor ⊣ zeroFixedPresheafFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv G F :=
        { toFun v :=
            mkNatTransDiscreteUnitOp
              (TypeCat.ofHom fun y ↦
                ⟨v.app (op star₀) y, (v.naturality_apply zeroEndo.op y).symm⟩)
          invFun u :=
            { app _ := TypeCat.ofHom fun y ↦ (u.app pt₀ y).1
              naturality {X Y} g := by
                have hX : X = op star₀ := rfl
                have hY : Y = op star₀ := rfl
                subst hX hY
                ext y
                change (u.app pt₀ y).1 = F.map g ((u.app pt₀ y).1)
                rcases eq_zero_or_eq_one_withZero_unit (toWZ g.unop) with hg | hg
                · have hg' : g = zeroEndo.op := congrArg Quiver.Hom.op hg
                  rw [hg']
                  exact ((u.app pt₀ y).2).symm
                · have hg' : g = 𝟙 (op star₀) := congrArg Quiver.Hom.op hg
                  rw [hg', Functor.map_id_apply] }
          left_inv _ := by ext _ _; rfl
          right_inv _ := by ext _ _; rfl }
      homEquiv_naturality_left_symm _ _ := by ext _ _; rfl
      homEquiv_naturality_right _ _ := by ext _ _; rfl }

/-- Essential geometric embedding `((Discrete Unit)ᵒᵖ ⥤ Type 0) ↪ ((SingleObj (WithZero Unit))ᵒᵖ ⥤
Type 0)` cut out by fixed points of the zero endomorphism. -/
private noncomputable def zeroFixedGeometricEmbedding :
    GeometricEmbedding ((Discrete Unit)ᵒᵖ ⥤ Type 0) ((SingleObj (WithZero Unit))ᵒᵖ ⥤ Type 0) where
  inverseImage := zeroFixedPresheafFunctor
  directImage := constSingleObjPresheafFunctor
  adj := zeroFixedAdjConst
  fullyFaithful := fullyFaithfulConstSingleObjPresheafFunctor
  preservesFiniteLimits :=
    Limits.preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} _ fun _ _ _ ↦
      (constAdjZeroFixed.rightAdjoint_preservesLimits.{0, 0}).preservesLimitsOfShape

/-- Grothendieck topology on `SingleObj (WithZero Unit)` in which a sieve `S : Sieve X` is covering
if and only if it contains the zero endomorphism `0 : X ⟶ X`. -/
@[expose]
def withZeroUnitTopology : GrothendieckTopology (SingleObj (WithZero Unit)) where
  sieves X := { S | @Sieve.arrows _ _ X S X (0 : WithZero Unit) }
  top_mem' _ := True.intro
  pullback_stable' {X Y S} g hS := by
    have hX : X = Y := rfl
    subst hX
    change @Sieve.arrows _ _ X S X (toWZ g * (0 : WithZero Unit))
    rwa [mul_zero]
  transitive' {X S} hS R hR := by
    have h0 : @Sieve.arrows _ _ X R X ((0 : WithZero Unit) * (0 : WithZero Unit)) := hR hS
    rwa [zero_mul] at h0

/-- Definitional expansion of `GrothendieckTopology.withZeroUnitTopology` on sieves. -/
theorem withZeroUnitTopology_def (X : SingleObj (WithZero Unit)) :
    withZeroUnitTopology X =
      { S : Sieve X | @Sieve.arrows _ _ X S X (0 : WithZero Unit) } := rfl

/-- Characterization of membership in `GrothendieckTopology.withZeroUnitTopology`: a sieve `S`
on `X` is covering if and only if it contains `0 : X ⟶ X`. -/
@[simp, grind =]
theorem mem_withZeroUnitTopology_iff {X : SingleObj (WithZero Unit)} {S : Sieve X} :
    S ∈ withZeroUnitTopology X ↔ @Sieve.arrows _ _ X S X (0 : WithZero Unit) := Iff.rfl

/-- `zeroFixedGeometricEmbedding` induces `withZeroUnitTopology` on `SingleObj (WithZero Unit)`. -/
private lemma inducedTopology_zeroFixedGeometricEmbedding :
    zeroFixedGeometricEmbedding.inducedTopology = withZeroUnitTopology := by
  ext X S
  have hX : X = star₀ := rfl
  subst hX
  rw [GeometricEmbedding.mem_inducedTopology_iff, mem_withZeroUnitTopology_iff]
  refine ⟨fun h ↦ ?_, fun hS ↦ ?_⟩
  · have hd : IsIso
        ((zeroFixedGeometricEmbedding.inverseImage.map S.functorInclusion).app pt₀) :=
      inferInstance
    have hbij := (ConcreteCategory.isIso_iff_bijective _).1 hd
    have hfix : (CategoryTheory.yoneda.obj star₀).map zeroEndo.op zeroEndo = zeroEndo :=
      zero_mul (0 : WithZero Unit)
    obtain ⟨⟨⟨_, hg⟩, _⟩, hgg⟩ := hbij.2 ⟨zeroEndo, hfix⟩
    have heq : _ = (0 : WithZero Unit) := congrArg Subtype.val hgg
    exact heq ▸ hg
  · have : ∀ d, IsIso
        ((zeroFixedGeometricEmbedding.inverseImage.map S.functorInclusion).app d) := fun d ↦ by
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨fun a₁ a₂ ha ↦ ?_, fun b ↦ ?_⟩
      · have ha' :
            ((zeroFixedGeometricEmbedding.inverseImage.map S.functorInclusion).app d a₁).1 =
            ((zeroFixedGeometricEmbedding.inverseImage.map S.functorInclusion).app d a₂).1 :=
          congrArg Subtype.val ha
        exact Subtype.ext (Subtype.ext (ha' : a₁.1.1 = a₂.1.1))
      · have hb : b.1 = zeroEndo := by
          have hb' : toWZ b.1 * (0 : WithZero Unit) = toWZ b.1 := b.2
          rw [mul_zero] at hb'
          exact hb'.symm
        refine ⟨⟨⟨zeroEndo, hS⟩, Subtype.ext (zero_mul (0 : WithZero Unit))⟩,
          Subtype.ext hb.symm⟩
    exact NatIso.isIso_of_isIso_app _

/-- On `SingleObj (WithZero Unit)`, `withZeroUnitTopology.toSubtopos` is an essential presheaf
subtopos of `(SingleObj (WithZero Unit))ᵒᵖ ⥤ Type 0`. -/
theorem isEssentialPresheaf_withZeroUnitTopology :
    withZeroUnitTopology.toSubtopos.IsEssentialPresheaf := by
  have hSub : withZeroUnitTopology.toSubtopos = zeroFixedGeometricEmbedding.essImageSubtopos := by
    rw [← inducedTopology_zeroFixedGeometricEmbedding,
      GeometricEmbedding.toSubtopos_inducedTopology_eq_essImageSubtopos]
  rw [hSub, GeometricEmbedding.isEssentialPresheaf_essImageSubtopos_iff]
  exact ⟨constAdjZeroFixed.isRightAdjoint, isPresheafTopos_presheaf (Discrete Unit)⟩

/-- On `SingleObj (WithZero Unit)`, `withZeroUnitTopology` has no irreducible objects and is
therefore not rigid. -/
theorem not_isRigid_withZeroUnitTopology :
    ¬ withZeroUnitTopology.IsRigid := by
  have hnoIrr : ∀ Z : SingleObj (WithZero Unit), ¬ withZeroUnitTopology.IsIrreducible Z := by
    intro Z hZ
    let S₀ : Sieve Z :=
      { arrows := fun _ g ↦ toWZ g = 0
        downward_closed := fun {_ _ g} hg k ↦ by
          change toWZ g * toWZ k = 0
          rw [hg, zero_mul] }
    exact one_ne_zero (hZ.id_mem (S := S₀) rfl)
  intro hRigid
  have hcov := hRigid star₀
  rw [irreducibleSieve_eq_bot_of_forall_not_isIrreducible hnoIrr star₀,
    mem_withZeroUnitTopology_iff] at hcov
  exact hcov

/-- **Sharpness of `[IsIdempotentComplete C]` in Johnstone's Characterization**: on the
non-idempotent-complete small category `SingleObj (WithZero Unit)`, there exists a Grothendieck
topology whose sheaf subtopos is an essential presheaf subtopos but which is not rigid. -/
theorem exists_isEssentialPresheaf_not_isRigid_withZero_unit :
    ∃ J : GrothendieckTopology (SingleObj (WithZero Unit)),
      J.toSubtopos.IsEssentialPresheaf ∧ ¬ J.IsRigid :=
  ⟨withZeroUnitTopology, isEssentialPresheaf_withZeroUnitTopology,
    not_isRigid_withZeroUnitTopology⟩

end GrothendieckTopology

end SharpnessCounterexample

end CategoryTheory

end
