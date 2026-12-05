module

public import PaperLib.CategoryTheory.Sites.CoveringFlat.Basic
public import PaperLib.CategoryTheory.Sites.RigidTopology.Subtopos
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback

import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Sites.Localization
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Geometric Morphisms, Geometric Transformations, and Site Functors

This module develops geometric morphisms between categories, geometric transformations (2-cells),
local and totally connected geometric morphisms, and the geometric morphisms on sheaf topoi
induced by morphisms of sites and comorphisms of sites, proved under standard Lean axioms:

1. **Geometric morphisms and geometric transformations**: `GeometricMorphism ℰ ℱ` packages a
   finite-limit-preserving inverse image functor `f.inverseImage : ℱ ⥤ ℰ` left adjoint to a
   direct image functor `f.directImage : ℰ ⥤ ℱ`, together with identity, composition, conversion
   from `GeometricEmbedding`, and `GeometricTrans f g` (natural transformations
   `f.inverseImage ⟶ g.inverseImage`, forming a category structure on `GeometricMorphism ℰ ℱ` and
   admitting mates `GeometricTrans.conjugate : g.directImage ⟶ f.directImage`).
2. **Local and totally connected geometric morphisms**: `GeometricMorphism.IsLocal` characterizes
   geometric morphisms whose direct image has a right adjoint and whose inverse image is fully
   faithful; `GeometricMorphism.IsTotallyConnected` characterizes geometric morphisms whose inverse
   image has a finite-limit-preserving left adjoint and is fully faithful (equivalently having
   isomorphic counit `f^* ⋙ f_! ⟶ 𝟙 ℱ`, via `isTotallyConnected_iff_exists_counit_iso`).
3. **Morphisms of sites**: for a morphism of sites `f : C ⥤ D` (`[f.IsSiteMorphism J K]`),
   `Functor.sheafPullback_preservesFiniteLimits_of_isCoveringFlat` proves that `f.sheafPullback`
   preserves finite limits by showing the comparison morphism
   `f.op.lan (lim Q₀) ⟶ lim (f.op.lan Q₀)` is locally bijective for `K` using
   `Functor.coneStructuredSieve_mem`, yielding `Functor.IsSiteMorphism.toGeometricMorphism`.
4. **Comorphisms of sites**: for a cocontinuous functor `G : C ⥤ D` (`[G.IsCocontinuous J K]`),
   `Functor.sheafPullbackCocontinuous` defines the pullback `Sheaf K A ⥤ Sheaf J A` left adjoint
   to `G.sheafPushforwardCocontinuous A J K`, preserves finite limits, yields
   `Functor.IsCocontinuous.toGeometricMorphism`, and is canonically isomorphic to
   `G.sheafPushforwardContinuous` when `G` is both continuous and cocontinuous.

## Main definitions

* `CategoryTheory.GeometricMorphism`, `CategoryTheory.GeometricMorphism.id`,
  `CategoryTheory.GeometricMorphism.comp`, `CategoryTheory.GeometricEmbedding.toGeometricMorphism`:
  geometric morphisms and their basic constructors.
* `CategoryTheory.GeometricTrans`, `CategoryTheory.GeometricTrans.conjugate`,
  `CategoryTheory.GeometricMorphism.instCategory`: 2-cells between geometric morphisms.
* `CategoryTheory.GeometricMorphism.IsLocal`, `CategoryTheory.GeometricMorphism.IsTotallyConnected`:
  local and totally connected geometric morphisms.
* `CategoryTheory.Functor.IsSiteMorphism.toGeometricMorphism`,
  `CategoryTheory.Functor.IsSiteMorphism.sheafPullbackCompPresheafToSheafIso`: geometric
  morphism induced by a morphism of sites.
* `CategoryTheory.Functor.sheafPullbackCocontinuous`,
  `CategoryTheory.Functor.sheafAdjunctionPullbackCocontinuous`,
  `CategoryTheory.Functor.IsCocontinuous.toGeometricMorphism`,
  `CategoryTheory.Functor.sheafPullbackCocontinuousIsoPushforwardContinuous`: geometric morphism
  induced by a cocontinuous functor (comorphism of sites).

## Main results

* `CategoryTheory.GeometricMorphism.isLocal_iff_full_faithful`: characterization of local
  geometric morphisms via full faithfulness of `inverseImage`.
* `CategoryTheory.Adjunction.Triple.isIso_counit_iff_isIso_unit`: equivalence between counit
  isomorphism of `G ⊣ H` and unit isomorphism of `F ⊣ G` in an adjoint triple `F ⊣ G ⊣ H`.
* `CategoryTheory.GeometricMorphism.isTotallyConnected_iff_exists_counit_iso`: equivalence between
  unit isomorphism of `f^* ⊣ f_*` and counit isomorphism of `f_! ⊣ f^*` for totally connected
  geometric morphisms.
* `CategoryTheory.Functor.sheafPullback_preservesFiniteLimits_of_isCoveringFlat`: finite-limit
  preservation of sheaf pullback along a morphism of sites between small categories.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4)*, Exposé III (§2) and Exposé IV (§4.9).
* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 1, Sections A4.1,
  C2.3, and C3.6.
* S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*, Chapter VII.
-/

public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃ w w'

namespace CategoryTheory

open Category Limits Opposite

/-! ### 1. Geometric morphisms and geometric transformations -/

/-- A geometric morphism `f : ℰ ⟶ ℱ` between categories consists of a finite-limit-preserving
inverse image functor `f.inverseImage : ℱ ⥤ ℰ` left adjoint to a direct image functor
`f.directImage : ℰ ⥤ ℱ`. -/
structure GeometricMorphism (ℰ : Type u₁) [Category.{v₁} ℰ]
    (ℱ : Type u₂) [Category.{v₂} ℱ] where
  /-- The finite-limit-preserving inverse image functor `f^* : ℱ ⥤ ℰ`. -/
  inverseImage : ℱ ⥤ ℰ
  /-- The direct image functor `f_* : ℰ ⥤ ℱ`. -/
  directImage : ℰ ⥤ ℱ
  /-- The defining adjunction `f^* ⊣ f_*`. -/
  adj : inverseImage ⊣ directImage
  /-- Finite-limit preservation of `f^* : ℱ ⥤ ℰ`. -/
  preservesFiniteLimits : Limits.PreservesFiniteLimits inverseImage

namespace GeometricMorphism

section Basic

variable {ℰ : Type u₁} [Category.{v₁} ℰ] {ℱ : Type u₂} [Category.{v₂} ℱ]

/-- The inverse image functor of a geometric morphism preserves finite limits. -/
instance instPreservesFiniteLimitsInverseImage (f : GeometricMorphism ℰ ℱ) :
    Limits.PreservesFiniteLimits f.inverseImage :=
  f.preservesFiniteLimits

/-- The inverse image functor of a geometric morphism is a left adjoint (`f^* ⊣ f_*`). -/
instance instIsLeftAdjointInverseImage (f : GeometricMorphism ℰ ℱ) :
    f.inverseImage.IsLeftAdjoint :=
  f.adj.isLeftAdjoint

/-- The direct image functor of a geometric morphism is a right adjoint (`f^* ⊣ f_*`). -/
instance instIsRightAdjointDirectImage (f : GeometricMorphism ℰ ℱ) :
    f.directImage.IsRightAdjoint :=
  f.adj.isRightAdjoint

/-- The direct image functor of a geometric morphism preserves finite limits as a right adjoint. -/
instance instPreservesFiniteLimitsDirectImage (f : GeometricMorphism ℰ ℱ) :
    Limits.PreservesFiniteLimits f.directImage :=
  Limits.preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} f.directImage fun _ _ _ ↦
    (f.adj.rightAdjoint_preservesLimits.{0, 0}).preservesLimitsOfShape

end Basic

section Id

variable (ℰ : Type u) [Category.{v} ℰ]

/-- The identity geometric morphism on a category `ℰ`. -/
@[expose]
def id : GeometricMorphism ℰ ℰ where
  inverseImage := 𝟭 ℰ
  directImage := 𝟭 ℰ
  adj := Adjunction.id
  preservesFiniteLimits := inferInstance

/-- Default geometric morphism on `ℰ`, given by `GeometricMorphism.id ℰ`. -/
instance instInhabited : Inhabited (GeometricMorphism ℰ ℰ) := ⟨GeometricMorphism.id ℰ⟩

@[simp] theorem id_inverseImage : (GeometricMorphism.id ℰ).inverseImage = 𝟭 ℰ := rfl

@[simp] theorem id_directImage : (GeometricMorphism.id ℰ).directImage = 𝟭 ℰ := rfl

@[simp] theorem id_adj : (GeometricMorphism.id ℰ).adj = Adjunction.id := rfl

end Id

section Comp

variable {ℰ : Type u₁} [Category.{v₁} ℰ] {ℱ : Type u₂} [Category.{v₂} ℱ]
  {𝒢 : Type u₃} [Category.{v₃} 𝒢]

/-- Composition of geometric morphisms `f : ℰ ⟶ ℱ` and `g : ℱ ⟶ 𝒢`, with inverse image
`g.inverseImage ⋙ f.inverseImage` and direct image `f.directImage ⋙ g.directImage`. -/
@[expose]
def comp (f : GeometricMorphism ℰ ℱ) (g : GeometricMorphism ℱ 𝒢) :
    GeometricMorphism ℰ 𝒢 where
  inverseImage := g.inverseImage ⋙ f.inverseImage
  directImage := f.directImage ⋙ g.directImage
  adj := g.adj.comp f.adj
  preservesFiniteLimits := Limits.comp_preservesFiniteLimits _ _

@[simp] theorem comp_inverseImage (f : GeometricMorphism ℰ ℱ) (g : GeometricMorphism ℱ 𝒢) :
    (f.comp g).inverseImage = g.inverseImage ⋙ f.inverseImage := rfl

@[simp] theorem comp_directImage (f : GeometricMorphism ℰ ℱ) (g : GeometricMorphism ℱ 𝒢) :
    (f.comp g).directImage = f.directImage ⋙ g.directImage := rfl

@[simp] theorem comp_adj (f : GeometricMorphism ℰ ℱ) (g : GeometricMorphism ℱ 𝒢) :
    (f.comp g).adj = g.adj.comp f.adj := rfl

end Comp

end GeometricMorphism

/-- Every geometric embedding `f : T ↪ E` is in particular a geometric morphism `T ⟶ E`. -/
@[expose]
def GeometricEmbedding.toGeometricMorphism {T : Type u₁} [Category.{v₁} T]
    {E : Type u₂} [Category.{v₂} E] (f : GeometricEmbedding T E) :
    GeometricMorphism T E where
  inverseImage := f.inverseImage
  directImage := f.directImage
  adj := f.adj
  preservesFiniteLimits := f.preservesFiniteLimits

@[simp] theorem GeometricEmbedding.toGeometricMorphism_inverseImage
    {T : Type u₁} [Category.{v₁} T] {E : Type u₂} [Category.{v₂} E]
    (f : GeometricEmbedding T E) :
    f.toGeometricMorphism.inverseImage = f.inverseImage := rfl

@[simp] theorem GeometricEmbedding.toGeometricMorphism_directImage
    {T : Type u₁} [Category.{v₁} T] {E : Type u₂} [Category.{v₂} E]
    (f : GeometricEmbedding T E) :
    f.toGeometricMorphism.directImage = f.directImage := rfl

@[simp] theorem GeometricEmbedding.toGeometricMorphism_adj
    {T : Type u₁} [Category.{v₁} T] {E : Type u₂} [Category.{v₂} E]
    (f : GeometricEmbedding T E) :
    f.toGeometricMorphism.adj = f.adj := rfl

/-- A geometric transformation `α : GeometricTrans f g` between geometric morphisms
`f g : GeometricMorphism ℰ ℱ` is a natural transformation `f.inverseImage ⟶ g.inverseImage`
between their inverse image functors. -/
@[ext]
structure GeometricTrans {ℰ : Type u₁} [Category.{v₁} ℰ] {ℱ : Type u₂} [Category.{v₂} ℱ]
    (f g : GeometricMorphism ℰ ℱ) where
  /-- The underlying natural transformation `f^* ⟶ g^*` on inverse image functors. -/
  app : f.inverseImage ⟶ g.inverseImage

namespace GeometricTrans

section Vertical

variable {ℰ : Type u₁} [Category.{v₁} ℰ] {ℱ : Type u₂} [Category.{v₂} ℱ]
  {f g h : GeometricMorphism ℰ ℱ}

/-- The identity geometric transformation on a geometric morphism `f`. -/
@[expose]
def id (f : GeometricMorphism ℰ ℱ) : GeometricTrans f f where
  app := 𝟙 f.inverseImage

/-- Vertical composition of geometric transformations `α : f ⇒ g` and `β : g ⇒ h`. -/
@[expose]
def vcomp (α : GeometricTrans f g) (β : GeometricTrans g h) : GeometricTrans f h where
  app := α.app ≫ β.app

@[simp] theorem id_app (f : GeometricMorphism ℰ ℱ) :
    (GeometricTrans.id f).app = 𝟙 f.inverseImage := rfl

@[simp] theorem vcomp_app (α : GeometricTrans f g) (β : GeometricTrans g h) :
    (α.vcomp β).app = α.app ≫ β.app := rfl

/-- The mate natural transformation `g.directImage ⟶ f.directImage` corresponding to a geometric
transformation `α : f ⇒ g` under `f.adj` and `g.adj`. -/
noncomputable def conjugate (α : GeometricTrans f g) : g.directImage ⟶ f.directImage :=
  conjugateEquiv g.adj f.adj α.app

@[simp] theorem conjugate_id (f : GeometricMorphism ℰ ℱ) :
    (GeometricTrans.id f).conjugate = 𝟙 f.directImage :=
  conjugateEquiv_id f.adj

@[simp] theorem conjugate_vcomp (α : GeometricTrans f g) (β : GeometricTrans g h) :
    (α.vcomp β).conjugate = β.conjugate ≫ α.conjugate :=
  (conjugateEquiv_comp h.adj g.adj f.adj β.app α.app).symm

end Vertical

section Horizontal

variable {ℰ : Type u₁} [Category.{v₁} ℰ] {ℱ : Type u₂} [Category.{v₂} ℱ]
  {𝒢 : Type u₃} [Category.{v₃} 𝒢]

/-- Horizontal composition of geometric transformations `α : f₁ ⇒ f₂` and `β : g₁ ⇒ g₂`. -/
@[expose]
def comp {f₁ f₂ : GeometricMorphism ℰ ℱ} {g₁ g₂ : GeometricMorphism ℱ 𝒢}
    (α : GeometricTrans f₁ f₂) (β : GeometricTrans g₁ g₂) :
    GeometricTrans (f₁.comp g₁) (f₂.comp g₂) where
  app := Functor.whiskerRight β.app f₁.inverseImage ≫ Functor.whiskerLeft g₂.inverseImage α.app

/-- Left whiskering of a geometric transformation `β : g₁ ⇒ g₂` by `f : ℰ ⟶ ℱ`. -/
@[expose]
def whiskerLeft (f : GeometricMorphism ℰ ℱ) {g₁ g₂ : GeometricMorphism ℱ 𝒢}
    (β : GeometricTrans g₁ g₂) : GeometricTrans (f.comp g₁) (f.comp g₂) where
  app := Functor.whiskerRight β.app f.inverseImage

/-- Right whiskering of a geometric transformation `α : f₁ ⇒ f₂` by `g : ℱ ⟶ 𝒢`. -/
@[expose]
def whiskerRight {f₁ f₂ : GeometricMorphism ℰ ℱ} (α : GeometricTrans f₁ f₂)
    (g : GeometricMorphism ℱ 𝒢) : GeometricTrans (f₁.comp g) (f₂.comp g) where
  app := Functor.whiskerLeft g.inverseImage α.app

@[simp] theorem comp_app {f₁ f₂ : GeometricMorphism ℰ ℱ} {g₁ g₂ : GeometricMorphism ℱ 𝒢}
    (α : GeometricTrans f₁ f₂) (β : GeometricTrans g₁ g₂) :
    (α.comp β).app =
      Functor.whiskerRight β.app f₁.inverseImage ≫ Functor.whiskerLeft g₂.inverseImage α.app := rfl

@[simp] theorem whiskerLeft_app (f : GeometricMorphism ℰ ℱ) {g₁ g₂ : GeometricMorphism ℱ 𝒢}
    (β : GeometricTrans g₁ g₂) :
    (whiskerLeft f β).app = Functor.whiskerRight β.app f.inverseImage := rfl

@[simp] theorem whiskerRight_app {f₁ f₂ : GeometricMorphism ℰ ℱ} (α : GeometricTrans f₁ f₂)
    (g : GeometricMorphism ℱ 𝒢) :
    (whiskerRight α g).app = Functor.whiskerLeft g.inverseImage α.app := rfl

end Horizontal

end GeometricTrans

namespace GeometricMorphism

section Category

variable {ℰ : Type u₁} [Category.{v₁} ℰ] {ℱ : Type u₂} [Category.{v₂} ℱ]

/-- Category structure on `GeometricMorphism ℰ ℱ` with geometric transformations as morphisms. -/
instance instCategory : Category (GeometricMorphism ℰ ℱ) where
  Hom f g := GeometricTrans f g
  id f := GeometricTrans.id f
  comp α β := α.vcomp β
  id_comp α := by ext1; exact Category.id_comp α.app
  comp_id α := by ext1; exact Category.comp_id α.app
  assoc α β γ := by ext1; exact Category.assoc α.app β.app γ.app

@[ext]
theorem hom_ext {f g : GeometricMorphism ℰ ℱ} {α β : f ⟶ g} (h : α.app = β.app) : α = β :=
  GeometricTrans.ext h

@[simp] theorem hom_id_app (f : GeometricMorphism ℰ ℱ) :
    (𝟙 f : f ⟶ f).app = 𝟙 f.inverseImage := rfl

@[simp] theorem hom_comp_app {f g h : GeometricMorphism ℰ ℱ} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).app = α.app ≫ β.app := rfl

/-- Construct an isomorphism `f ≅ g` of geometric morphisms from a natural isomorphism between
their inverse image functors. -/
@[expose]
def mkIso {f g : GeometricMorphism ℰ ℱ} (e : f.inverseImage ≅ g.inverseImage) : f ≅ g where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := by ext1; exact e.hom_inv_id
  inv_hom_id := by ext1; exact e.inv_hom_id

@[simp] theorem mkIso_hom_app {f g : GeometricMorphism ℰ ℱ}
    (e : f.inverseImage ≅ g.inverseImage) :
    (mkIso e).hom.app = e.hom := rfl

@[simp] theorem mkIso_inv_app {f g : GeometricMorphism ℰ ℱ}
    (e : f.inverseImage ≅ g.inverseImage) :
    (mkIso e).inv.app = e.inv := rfl

/-- A geometric transformation `α : f ⟶ g` is an isomorphism in `GeometricMorphism ℰ ℱ` if and
only if its underlying natural transformation `α.app : f.inverseImage ⟶ g.inverseImage` is an
isomorphism. -/
theorem isIso_iff_isIso_app {f g : GeometricMorphism ℰ ℱ} (α : f ⟶ g) :
    IsIso α ↔ IsIso α.app := by
  refine ⟨fun h ↦ ⟨⟨(inv α).app, ?_, ?_⟩⟩, fun h ↦ ?_⟩
  · simpa only [hom_comp_app, hom_id_app] using congrArg GeometricTrans.app (IsIso.hom_inv_id α)
  · simpa only [hom_comp_app, hom_id_app] using congrArg GeometricTrans.app (IsIso.inv_hom_id α)
  · refine ⟨⟨⟨inv α.app⟩, ?_, ?_⟩⟩
    · ext1; exact IsIso.hom_inv_id α.app
    · ext1; exact IsIso.inv_hom_id α.app

@[simp] theorem inv_app {f g : GeometricMorphism ℰ ℱ} (α : f ⟶ g) [IsIso α] :
    have : IsIso α.app := (isIso_iff_isIso_app α).mp inferInstance
    (inv α).app = inv α.app := by
  have : IsIso α.app := (isIso_iff_isIso_app α).mp inferInstance
  apply IsIso.eq_inv_of_hom_inv_id
  simpa only [hom_comp_app, hom_id_app] using congrArg GeometricTrans.app (IsIso.hom_inv_id α)

end Category

/-! ### 2. Local and totally connected geometric morphisms -/

section Local

variable {ℰ : Type u₁} [Category.{v₁} ℰ] {ℱ : Type u₂} [Category.{v₂} ℱ]
  {𝒢 : Type u₃} [Category.{v₃} 𝒢]

/-- A geometric morphism `f : ℰ ⟶ ℱ` is *local* if its direct image functor `f_*` admits a right
adjoint `f^!` (`f.directImage.IsLeftAdjoint`) and its inverse image functor `f^*` is fully
faithful (equivalently `IsIso f.adj.unit`). -/
@[expose]
def IsLocal (f : GeometricMorphism ℰ ℱ) : Prop :=
  f.directImage.IsLeftAdjoint ∧ IsIso f.adj.unit

/-- Definitional expansion of `GeometricMorphism.IsLocal`. -/
theorem isLocal_def (f : GeometricMorphism ℰ ℱ) :
    f.IsLocal = (f.directImage.IsLeftAdjoint ∧ IsIso f.adj.unit) := rfl

@[simp, grind =]
theorem isLocal_iff (f : GeometricMorphism ℰ ℱ) :
    f.IsLocal ↔ f.directImage.IsLeftAdjoint ∧ IsIso f.adj.unit := Iff.rfl

/-- Characterization of local geometric morphisms in terms of full faithfulness of `inverseImage`.
-/
theorem isLocal_iff_full_faithful (f : GeometricMorphism ℰ ℱ) :
    f.IsLocal ↔ f.directImage.IsLeftAdjoint ∧ f.inverseImage.Full ∧ f.inverseImage.Faithful := by
  refine ⟨fun ⟨hL, hIso⟩ ↦ ?_, fun ⟨hL, hFull, hFaith⟩ ↦ ?_⟩
  · have hFF := f.adj.fullyFaithfulLOfIsIsoUnit
    exact ⟨hL, hFF.full, hFF.faithful⟩
  · exact ⟨hL, f.adj.unit_isIso_of_L_fully_faithful⟩

/-- The right adjoint `f^! : ℱ ⥤ ℰ` to the direct image of a local geometric morphism. -/
noncomputable def IsLocal.rightAdjoint {f : GeometricMorphism ℰ ℱ} (hf : f.IsLocal) : ℱ ⥤ ℰ :=
  have : f.directImage.IsLeftAdjoint := hf.1
  f.directImage.rightAdjoint

/-- The adjunction `f_* ⊣ f^!` for a local geometric morphism. -/
noncomputable def IsLocal.adj {f : GeometricMorphism ℰ ℱ} (hf : f.IsLocal) :
    f.directImage ⊣ hf.rightAdjoint :=
  have : f.directImage.IsLeftAdjoint := hf.1
  Adjunction.ofIsLeftAdjoint f.directImage

/-- The identity geometric morphism is local. -/
theorem IsLocal.id (ℰ : Type u) [Category.{v} ℰ] : (GeometricMorphism.id ℰ).IsLocal :=
  ⟨inferInstanceAs (𝟭 ℰ).IsLeftAdjoint, inferInstanceAs (IsIso (𝟙 (𝟭 ℰ)))⟩

/-- Local geometric morphisms are closed under composition. -/
theorem IsLocal.comp {f : GeometricMorphism ℰ ℱ} {g : GeometricMorphism ℱ 𝒢}
    (hf : f.IsLocal) (hg : g.IsLocal) : (f.comp g).IsLocal := by
  have : f.directImage.IsLeftAdjoint := hf.1
  have : g.directImage.IsLeftAdjoint := hg.1
  have : IsIso f.adj.unit := hf.2
  have : IsIso g.adj.unit := hg.2
  refine ⟨@Functor.isLeftAdjoint_comp _ _ _ _ _ _ f.directImage g.directImage hf.1 hg.1, ?_⟩
  have hFF : (f.comp g).inverseImage.FullyFaithful :=
    g.adj.fullyFaithfulLOfIsIsoUnit.comp f.adj.fullyFaithfulLOfIsIsoUnit
  have := hFF.full
  have := hFF.faithful
  exact Adjunction.unit_isIso_of_L_fully_faithful (f.comp g).adj

end Local

end GeometricMorphism

/-! ### 3. Totally connected geometric morphisms -/

namespace Adjunction.Triple

/-- In an adjoint triple `F ⊣ G ⊣ H`, the counit of `G ⊣ H` is an isomorphism if and only if the
unit of `F ⊣ G` is an isomorphism. -/
theorem isIso_counit_iff_isIso_unit {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {G : D ⥤ C} {H : C ⥤ D}
    (t : Triple F G H) : IsIso t.adj₂.counit ↔ IsIso t.adj₁.unit :=
  t.isIso_unit_iff_isIso_counit.symm

end Adjunction.Triple

namespace GeometricMorphism

section TotallyConnected

variable {ℰ : Type u₁} [Category.{v₁} ℰ] {ℱ : Type u₂} [Category.{v₂} ℱ]
  {𝒢 : Type u₃} [Category.{v₃} 𝒢]

/-- A geometric morphism `f : ℰ ⟶ ℱ` is *totally connected* if its inverse image functor `f^*`
admits a finite-limit-preserving left adjoint `f_! ⊣ f^*` and `f^*` is fully faithful
(`IsIso f.adj.unit`). -/
@[expose]
def IsTotallyConnected (f : GeometricMorphism ℰ ℱ) : Prop :=
  ∃ (L : ℰ ⥤ ℱ), Nonempty (L ⊣ f.inverseImage) ∧ Limits.PreservesFiniteLimits L ∧
    IsIso f.adj.unit

/-- Definitional expansion of `GeometricMorphism.IsTotallyConnected`. -/
theorem isTotallyConnected_def (f : GeometricMorphism ℰ ℱ) :
    f.IsTotallyConnected =
      (∃ (L : ℰ ⥤ ℱ), Nonempty (L ⊣ f.inverseImage) ∧ Limits.PreservesFiniteLimits L ∧
        IsIso f.adj.unit) := rfl

@[simp, grind =]
theorem isTotallyConnected_iff (f : GeometricMorphism ℰ ℱ) :
    f.IsTotallyConnected ↔
      ∃ (L : ℰ ⥤ ℱ), Nonempty (L ⊣ f.inverseImage) ∧ Limits.PreservesFiniteLimits L ∧
        IsIso f.adj.unit := Iff.rfl

/-- Characterization of totally connected geometric morphisms via isomorphism of the counit
`f^* ⋙ f_! ⟶ 𝟙 ℱ` of `f_! ⊣ f^*` (which holds iff `f^*` is fully faithful, equivalently
`IsIso f.adj.unit`). -/
theorem isTotallyConnected_iff_exists_counit_iso (f : GeometricMorphism ℰ ℱ) :
    f.IsTotallyConnected ↔
      ∃ (L : ℰ ⥤ ℱ) (adjL : L ⊣ f.inverseImage),
        Limits.PreservesFiniteLimits L ∧ IsIso adjL.counit := by
  constructor
  · rintro ⟨L, ⟨adjL⟩, hLex, hUnit⟩
    have := hUnit
    have hFF := f.adj.fullyFaithfulLOfIsIsoUnit
    have := hFF.full
    have := hFF.faithful
    exact ⟨L, adjL, hLex, adjL.counit_isIso_of_R_fully_faithful⟩
  · rintro ⟨L, adjL, hLex, hCounit⟩
    have := hCounit
    have hFF := adjL.fullyFaithfulROfIsIsoCounit
    have := hFF.full
    have := hFF.faithful
    exact ⟨L, ⟨adjL⟩, hLex, f.adj.unit_isIso_of_L_fully_faithful⟩

/-- The identity geometric morphism is totally connected. -/
theorem IsTotallyConnected.id (ℰ : Type u) [Category.{v} ℰ] :
    (GeometricMorphism.id ℰ).IsTotallyConnected :=
  ⟨𝟭 ℰ, ⟨Adjunction.id⟩, inferInstance, inferInstanceAs (IsIso (𝟙 (𝟭 ℰ)))⟩

/-- Totally connected geometric morphisms are closed under composition. -/
theorem IsTotallyConnected.comp {f : GeometricMorphism ℰ ℱ} {g : GeometricMorphism ℱ 𝒢}
    (hf : f.IsTotallyConnected) (hg : g.IsTotallyConnected) :
    (f.comp g).IsTotallyConnected := by
  rcases hf with ⟨Lf, ⟨adjLf⟩, hLexf, hUnitf⟩
  rcases hg with ⟨Lg, ⟨adjLg⟩, hLexg, hUnitg⟩
  have := hLexf
  have := hLexg
  have := hUnitf
  have := hUnitg
  refine ⟨Lf ⋙ Lg, ⟨adjLf.comp adjLg⟩, Limits.comp_preservesFiniteLimits Lf Lg, ?_⟩
  have hFF : (f.comp g).inverseImage.FullyFaithful :=
    g.adj.fullyFaithfulLOfIsIsoUnit.comp f.adj.fullyFaithfulLOfIsIsoUnit
  have := hFF.full
  have := hFF.faithful
  exact Adjunction.unit_isIso_of_L_fully_faithful (f.comp g).adj

end TotallyConnected

end GeometricMorphism

/-! ### 4. Morphisms of sites induce geometric morphisms -/

namespace Functor

section SiteMorphism

/-- Canonical element in `(f.op.lan.obj P).obj (op X)` represented by `g : X ⟶ f.obj U` and
`sec : P.obj (op U)`. -/
private noncomputable def lanRep {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (P : Cᵒᵖ ⥤ Type u) {X : D} {U : C}
    (g : X ⟶ f.obj U) (sec : P.obj (op U)) : (f.op.lan.obj P).obj (op X) :=
  (f.op.leftKanExtensionObjIsoColimit P (op X)).inv
    (colimit.ι (CostructuredArrow.proj f.op (op X) ⋙ P) (CostructuredArrow.mk g.op) sec)

/-- Every element of `(f.op.lan.obj P).obj (op X)` has the form `lanRep f P g sec`. -/
private lemma exists_lanRep {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (P : Cᵒᵖ ⥤ Type u) (X : D)
    (x : (f.op.lan.obj P).obj (op X)) :
    ∃ (U : C) (g : X ⟶ f.obj U) (sec : P.obj (op U)), lanRep f P g sec = x := by
  obtain ⟨c, sec, hc⟩ :=
    Types.jointly_surjective' ((f.op.leftKanExtensionObjIsoColimit P (op X)).hom x)
  obtain ⟨⟨U⟩, g, rfl⟩ := CostructuredArrow.mk_surjective c
  refine ⟨U, g.unop, sec, ?_⟩
  dsimp [lanRep]
  rw [Quiver.Hom.op_unop, hc]
  exact (f.op.leftKanExtensionObjIsoColimit P (op X)).hom_inv_id_apply x

private lemma lanRep_map {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (P : Cᵒᵖ ⥤ Type u) {X Y : D} {U : C}
    (p : Y ⟶ X) (g : X ⟶ f.obj U) (sec : P.obj (op U)) :
    (f.op.lan.obj P).map p.op (lanRep f P g sec) = lanRep f P (p ≫ g) sec := by
  dsimp [lanRep]
  have hL : (f.op.leftKanExtensionObjIsoColimit P (op X)).inv
      (colimit.ι (CostructuredArrow.proj f.op (op X) ⋙ P) (CostructuredArrow.mk g.op) sec) =
      ((f.op.leftKanExtensionUnit P).app (op U) ≫
        (f.op.leftKanExtension P).map g.op) sec :=
    ConcreteCategory.congr_hom
      (f.op.ι_leftKanExtensionObjIsoColimit_inv P (op X) (CostructuredArrow.mk g.op)) sec
  have hR : (f.op.leftKanExtensionObjIsoColimit P (op Y)).inv
      (colimit.ι (CostructuredArrow.proj f.op (op Y) ⋙ P) (CostructuredArrow.mk (p ≫ g).op) sec) =
      ((f.op.leftKanExtensionUnit P).app (op U) ≫
        (f.op.leftKanExtension P).map (p ≫ g).op) sec :=
    ConcreteCategory.congr_hom
      (f.op.ι_leftKanExtensionObjIsoColimit_inv P (op Y) (CostructuredArrow.mk (p ≫ g).op)) sec
  change ((f.op.leftKanExtension P).map p.op)
    ((f.op.leftKanExtensionObjIsoColimit P (op X)).inv
      (colimit.ι (CostructuredArrow.proj f.op (op X) ⋙ P) (CostructuredArrow.mk g.op) sec)) =
    (f.op.leftKanExtensionObjIsoColimit P (op Y)).inv
      (colimit.ι (CostructuredArrow.proj f.op (op Y) ⋙ P) (CostructuredArrow.mk (p ≫ g).op) sec)
  rw [hL, hR]
  simp only [ConcreteCategory.comp_apply, op_comp, Functor.map_comp]

private lemma lanRep_w {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (P : Cᵒᵖ ⥤ Type u) {X : D} {U V : C}
    {g₁ : X ⟶ f.obj U} {g₂ : X ⟶ f.obj V} (u : V ⟶ U) (hu : g₂ ≫ f.map u = g₁)
    (sec : P.obj (op U)) :
    lanRep f P g₁ sec = lanRep f P g₂ (P.map u.op sec) := by
  dsimp [lanRep]
  congr 1
  let φ : CostructuredArrow.mk g₁.op ⟶ CostructuredArrow.mk g₂.op :=
    CostructuredArrow.homMk u.op (by
      dsimp
      change f.op.map u.op ≫ g₂.op = g₁.op
      exact congrArg Quiver.Hom.op hu)
  have hw := ConcreteCategory.congr_hom
    (colimit.w (CostructuredArrow.proj f.op (op X) ⋙ P) φ) sec
  simpa [φ] using hw.symm

private lemma lan_map_lanRep {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) {P Q : Cᵒᵖ ⥤ Type u} (η : P ⟶ Q)
    {X : D} {U : C} (g : X ⟶ f.obj U) (sec : P.obj (op U)) :
    ((f.op.lan.map η).app (op X)) (lanRep f P g sec) = lanRep f Q g (η.app (op U) sec) := by
  dsimp [lanRep, Functor.lan]
  have hL : (f.op.leftKanExtensionObjIsoColimit P (op X)).inv
      (colimit.ι (CostructuredArrow.proj f.op (op X) ⋙ P) (CostructuredArrow.mk g.op) sec) =
      ((f.op.leftKanExtensionUnit P).app (op U) ≫
        (f.op.leftKanExtension P).map g.op) sec :=
    ConcreteCategory.congr_hom
      (f.op.ι_leftKanExtensionObjIsoColimit_inv P (op X) (CostructuredArrow.mk g.op)) sec
  have hR : (f.op.leftKanExtensionObjIsoColimit Q (op X)).inv
      (colimit.ι (CostructuredArrow.proj f.op (op X) ⋙ Q) (CostructuredArrow.mk g.op)
        (η.app (op U) sec)) =
      ((f.op.leftKanExtensionUnit Q).app (op U) ≫
        (f.op.leftKanExtension Q).map g.op) (η.app (op U) sec) :=
    ConcreteCategory.congr_hom
      (f.op.ι_leftKanExtensionObjIsoColimit_inv Q (op X) (CostructuredArrow.mk g.op))
      (η.app (op U) sec)
  rw [hL, hR]
  let φ : f.op.leftKanExtension P ⟶ f.op.leftKanExtension Q :=
    (f.op.leftKanExtension P).descOfIsLeftKanExtension (f.op.leftKanExtensionUnit P)
      (f.op.leftKanExtension Q) (η ≫ f.op.leftKanExtensionUnit Q)
  have hfac := congr_app ((f.op.leftKanExtension P).descOfIsLeftKanExtension_fac
      (f.op.leftKanExtensionUnit P) (f.op.leftKanExtension Q)
      (η ≫ f.op.leftKanExtensionUnit Q)) (op U)
  dsimp at hfac
  have hmorph : ((f.op.leftKanExtensionUnit P).app (op U) ≫
        (f.op.leftKanExtension P).map g.op) ≫ φ.app (op X) =
      (η.app (op U) ≫ (f.op.leftKanExtensionUnit Q).app (op U)) ≫
        (f.op.leftKanExtension Q).map g.op := by
    have hnat : (f.op.leftKanExtension P).map g.op ≫ φ.app (op X) =
        φ.app (f.op.obj (op U)) ≫ (f.op.leftKanExtension Q).map g.op := by
      simp
    rw [Category.assoc, hnat, ← Category.assoc]
    exact congrArg (· ≫ (f.op.leftKanExtension Q).map g.op) hfac
  exact ConcreteCategory.congr_hom hmorph sec

private lemma lanRep_eq_iff {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (P : Cᵒᵖ ⥤ Type u) {X : D} {U₁ U₂ : C}
    (g₁ : X ⟶ f.obj U₁) (g₂ : X ⟶ f.obj U₂)
    (s₁ : P.obj (op U₁)) (s₂ : P.obj (op U₂)) :
    lanRep f P g₁ s₁ = lanRep f P g₂ s₂ ↔
      Relation.EqvGen (CostructuredArrow.proj f.op (op X) ⋙ P).ColimitTypeRel
        ⟨CostructuredArrow.mk g₁.op, s₁⟩ ⟨CostructuredArrow.mk g₂.op, s₂⟩ := by
  constructor
  · intro h
    dsimp [lanRep] at h
    exact Types.colimit_eq ((ConcreteCategory.bijective_of_isIso
      (f.op.leftKanExtensionObjIsoColimit P (op X)).inv).1 h)
  · intro h
    dsimp [lanRep]
    congr 1
    apply (Types.colimitEquivColimitType (CostructuredArrow.proj f.op (op X) ⋙ P)).injective
    rw [Types.colimitEquivColimitType_apply, Types.colimitEquivColimitType_apply]
    have hq : ∀ a b : Σ c : CostructuredArrow f.op (op X),
        (CostructuredArrow.proj f.op (op X) ⋙ P).obj c,
        Relation.EqvGen (CostructuredArrow.proj f.op (op X) ⋙ P).ColimitTypeRel a b →
          Quot.mk (CostructuredArrow.proj f.op (op X) ⋙ P).ColimitTypeRel a =
            Quot.mk (CostructuredArrow.proj f.op (op X) ⋙ P).ColimitTypeRel b := by
      intro a b hab
      induction hab with
      | rel _ _ hr => exact Quot.sound hr
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact hq _ _ h

private def equalizingRefinementSieve {C : Type u} [SmallCategory C]
    {D : Type u} [SmallCategory D] (f : C ⥤ D) (P : Cᵒᵖ ⥤ Type u) {X : D}
    {U₁ U₂ : C} (g₁ : X ⟶ f.obj U₁) (g₂ : X ⟶ f.obj U₂)
    (s₁ : P.obj (op U₁)) (s₂ : P.obj (op U₂)) : Sieve X where
  arrows Y q := ∃ (W : C) (h : Y ⟶ f.obj W) (u₁ : W ⟶ U₁) (u₂ : W ⟶ U₂),
    h ≫ f.map u₁ = q ≫ g₁ ∧ h ≫ f.map u₂ = q ≫ g₂ ∧ P.map u₁.op s₁ = P.map u₂.op s₂
  downward_closed := fun ⟨W, h, u₁, u₂, hw₁, hw₂, hs⟩ p ↦
    ⟨W, p ≫ h, u₁, u₂, by rw [Category.assoc, hw₁, Category.assoc],
      by rw [Category.assoc, hw₂, Category.assoc], hs⟩

private lemma equalizingRefinementSieve_mem_of_eqvGen
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (K : GrothendieckTopology D)
    [f.IsCoveringFlat K] (P : Cᵒᵖ ⥤ Type u) {X : D}
    {p₁ p₂ : Σ (c : CostructuredArrow f.op (op X)), (CostructuredArrow.proj f.op (op X) ⋙ P).obj c}
    (hrel : Relation.EqvGen (CostructuredArrow.proj f.op (op X) ⋙ P).ColimitTypeRel p₁ p₂) :
    equalizingRefinementSieve f P p₁.1.hom.unop p₂.1.hom.unop p₁.2 p₂.2 ∈ K X := by
  induction hrel with
  | rel x y hxy =>
    rcases hxy with ⟨φ, hφ⟩
    have hwφ : y.1.hom.unop ≫ f.map φ.left.unop = x.1.hom.unop := by
      have w := congrArg Quiver.Hom.unop (CostructuredArrow.w φ)
      simpa using w
    refine K.superset_covering ?_ (K.top_mem X)
    intro Y q _
    refine ⟨y.1.left.unop, q ≫ y.1.hom.unop, φ.left.unop, 𝟙 _, ?_, ?_, ?_⟩
    · rw [Category.assoc, hwφ]
    · simp
    · dsimp at hφ ⊢
      have hmap : P.map (𝟙 _ : y.1.left ⟶ y.1.left) y.2 = y.2 := by simp
      rw [hmap, hφ]
  | refl x =>
    refine K.superset_covering ?_ (K.top_mem X)
    intro Y q _
    exact ⟨x.1.left.unop, q ≫ x.1.hom.unop, 𝟙 _, 𝟙 _, by simp, by simp, by simp⟩
  | symm x y _ ih =>
    refine K.superset_covering ?_ ih
    intro Y q ⟨W, h, u₁, u₂, hw₁, hw₂, hs⟩
    exact ⟨W, h, u₂, u₁, hw₂, hw₁, hs.symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    refine K.transitive ih₁ _ fun Y q ⟨W₁, h₁, u₁, u₂, hw₁, hw₂, hs₁₂⟩ ↦ ?_
    refine K.transitive (K.pullback_stable q ih₂) _ fun Z p ⟨W₂, h₂, v₂, v₃, hv₂, hv₃, hs₂₃⟩ ↦ ?_
    refine K.transitive (Functor.IsCoveringFlat.cone_objs_mem (G := f) (p ≫ h₁) h₂) _
      fun T r ⟨W₃, a₁, a₂, k, hk₁, hk₂⟩ ↦ ?_
    have heq : k ≫ f.map (a₁ ≫ u₂) = k ≫ f.map (a₂ ≫ v₂) := by
      calc
        k ≫ f.map (a₁ ≫ u₂) = (k ≫ f.map a₁) ≫ f.map u₂ := by rw [f.map_comp, Category.assoc]
        _ = (r ≫ p) ≫ h₁ ≫ f.map u₂ := by rw [hk₁]; simp only [Category.assoc]
        _ = ((r ≫ p) ≫ q) ≫ y.1.hom.unop := by rw [hw₂]; simp only [Category.assoc]
        _ = r ≫ h₂ ≫ f.map v₂ := by rw [hv₂]; simp only [Category.assoc]
        _ = (k ≫ f.map a₂) ≫ f.map v₂ := by rw [hk₂]; simp only [Category.assoc]
        _ = k ≫ f.map (a₂ ≫ v₂) := by rw [f.map_comp, Category.assoc]
    refine K.superset_covering ?_
      (Functor.IsCoveringFlat.cone_maps_mem (G := f) k heq)
    intro S t ⟨W, b, m, hbm, hm⟩
    refine ⟨W, m, b ≫ a₁ ≫ u₁, b ≫ a₂ ≫ v₃, ?_, ?_, ?_⟩
    · simp only [f.map_comp, reassoc_of% hm, reassoc_of% hk₁, hw₁, Category.assoc]
    · simp only [f.map_comp, reassoc_of% hm, reassoc_of% hk₂, hv₃, Category.assoc]
    · calc
        (P.map (b ≫ a₁ ≫ u₁).op) x.2 =
            (P.map (b ≫ a₁).op) ((P.map u₁.op) x.2) := by simp [op_comp]
        _ = (P.map b.op) ((P.map a₁.op) ((P.map u₂.op) y.2)) := by rw [hs₁₂]; simp [op_comp]
        _ = (P.map (b ≫ a₁ ≫ u₂).op) y.2 := by simp [op_comp]
        _ = (P.map (b ≫ a₂ ≫ v₂).op) y.2 := by rw [hbm]
        _ = (P.map (b ≫ a₂).op) ((P.map v₂.op) y.2) := by simp [op_comp]
        _ = (P.map (b ≫ a₂ ≫ v₃).op) z.2 := by rw [hs₂₃]; simp [op_comp]

private lemma equalizingRefinementSieve_mem_of_lanRep_eq
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (K : GrothendieckTopology D)
    [f.IsCoveringFlat K] (P : Cᵒᵖ ⥤ Type u) {X : D} {U₁ U₂ : C}
    {g₁ : X ⟶ f.obj U₁} {g₂ : X ⟶ f.obj U₂} {s₁ : P.obj (op U₁)} {s₂ : P.obj (op U₂)}
    (h : lanRep f P g₁ s₁ = lanRep f P g₂ s₂) :
    equalizingRefinementSieve f P g₁ g₂ s₁ s₂ ∈ K X := by
  have hrel := (lanRep_eq_iff f P g₁ g₂ s₁ s₂).mp h
  simpa using equalizingRefinementSieve_mem_of_eqvGen f K P hrel

private lemma exists_common_equalizer_list_mem
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (K : GrothendieckTopology D)
    [f.IsCoveringFlat K] {ι : Type*} (L : List ι) (P : ι → Cᵒᵖ ⥤ Type u)
    {Y : D} {W₀ : C} (h₀ : Y ⟶ f.obj W₀)
    (s₁ s₂ : ∀ i, (P i).obj (op W₀))
    (hs : ∀ i ∈ L, equalizingRefinementSieve f (P i) h₀ h₀ (s₁ i) (s₂ i) ∈ K Y) :
    ({ arrows := fun Z q ↦ ∃ (W : C) (h : Z ⟶ f.obj W) (a₁ a₂ : W ⟶ W₀),
        h ≫ f.map a₁ = q ≫ h₀ ∧ h ≫ f.map a₂ = q ≫ h₀ ∧
        ∀ i ∈ L, (P i).map a₁.op (s₁ i) = (P i).map a₂.op (s₂ i)
       downward_closed := fun ⟨W, h, a₁, a₂, hw₁, hw₂, heq⟩ p ↦
        ⟨W, p ≫ h, a₁, a₂, by rw [Category.assoc, hw₁, Category.assoc],
          by rw [Category.assoc, hw₂, Category.assoc], heq⟩ } : Sieve Y) ∈ K Y := by
  induction L generalizing Y W₀ with
  | nil =>
    refine K.superset_covering ?_ (K.top_mem Y)
    intro Z q _
    exact ⟨W₀, q ≫ h₀, 𝟙 _, 𝟙 _, by simp, by simp, fun _ hi ↦ by cases hi⟩
  | cons i₀ L ih =>
    have hL := ih h₀ s₁ s₂ (fun i hi ↦ hs i (List.mem_cons_of_mem _ hi))
    refine K.transitive hL _ fun Z q ⟨W₁, h₁, a₁, a₂, hw₁, hw₂, heqL⟩ ↦ ?_
    refine K.transitive (K.pullback_stable q (hs i₀ List.mem_cons_self)) _
      fun T p ⟨W₂, h₂, b₁, b₂, hb₁, hb₂, heq₀⟩ ↦ ?_
    refine K.transitive (Functor.IsCoveringFlat.cone_objs_mem (G := f) (p ≫ h₁) h₂) _
      fun R r ⟨W₃, c₁, c₂, k, hk₁, hk₂⟩ ↦ ?_
    have heq₁ : k ≫ f.map (c₁ ≫ a₁) = k ≫ f.map (c₂ ≫ b₁) := by
      simp only [f.map_comp, reassoc_of% hk₁, reassoc_of% hk₂, hw₁, hb₁, Category.assoc]
    refine K.transitive (Functor.IsCoveringFlat.cone_maps_mem (G := f) k heq₁) _
      fun S t ⟨W₄, d, m, hdm, hm⟩ ↦ ?_
    have heq₂ : m ≫ f.map (d ≫ c₁ ≫ a₂) = m ≫ f.map (d ≫ c₂ ≫ b₂) := by
      simp only [f.map_comp, reassoc_of% hm, reassoc_of% hk₁, reassoc_of% hk₂, hw₂, hb₂,
        Category.assoc]
    refine K.superset_covering ?_ (Functor.IsCoveringFlat.cone_maps_mem (G := f) m heq₂)
    intro U u ⟨W, e, n, hen, hn⟩
    refine ⟨W, n, e ≫ d ≫ c₁ ≫ a₁, e ≫ d ≫ c₁ ≫ a₂, ?_, ?_, fun i hi ↦ ?_⟩
    · simp only [f.map_comp, reassoc_of% hn, reassoc_of% hm, reassoc_of% hk₁, hw₁, Category.assoc]
    · simp only [f.map_comp, reassoc_of% hn, reassoc_of% hm, reassoc_of% hk₁, hw₂, Category.assoc]
    · rcases List.mem_cons.mp hi with hi0 | hi'
      · subst hi0
        calc
          ((P i).map (e ≫ d ≫ c₁ ≫ a₁).op) (s₁ i) =
              ((P i).map e.op) (((P i).map (d ≫ c₁ ≫ a₁).op) (s₁ i)) := by simp [op_comp]
          _ = ((P i).map e.op) (((P i).map (d ≫ c₂ ≫ b₁).op) (s₁ i)) := by rw [hdm]
          _ = ((P i).map (e ≫ d ≫ c₂).op) (((P i).map b₁.op) (s₁ i)) := by simp [op_comp]
          _ = ((P i).map (e ≫ d ≫ c₂).op) (((P i).map b₂.op) (s₂ i)) := by rw [heq₀]
          _ = ((P i).map (e ≫ d ≫ c₂ ≫ b₂).op) (s₂ i) := by simp [op_comp]
          _ = ((P i).map (e ≫ d ≫ c₁ ≫ a₂).op) (s₂ i) := by rw [hen]
      · calc
          ((P i).map (e ≫ d ≫ c₁ ≫ a₁).op) (s₁ i) =
              ((P i).map (e ≫ d ≫ c₁).op) (((P i).map a₁.op) (s₁ i)) := by simp [op_comp]
          _ = ((P i).map (e ≫ d ≫ c₁).op) (((P i).map a₂.op) (s₂ i)) := by rw [heqL i hi']
          _ = ((P i).map (e ≫ d ≫ c₁ ≫ a₂).op) (s₂ i) := by simp [op_comp]

private lemma lan_limitPost_isLocallyInjective
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (K : GrothendieckTopology D)
    [f.IsCoveringFlat K] {I : Type} [SmallCategory I] [FinCategory I]
    (Q₀ : I ⥤ Cᵒᵖ ⥤ Type u) :
    Presheaf.IsLocallyInjective K (limit.post Q₀ f.op.lan) := by
  classical
  refine ⟨fun {X'} x y hxy ↦ ?_⟩
  rcases X' with ⟨X⟩
  obtain ⟨U₁, g₁, s₁, rfl⟩ := exists_lanRep f (limit Q₀) X x
  obtain ⟨U₂, g₂, s₂, rfl⟩ := exists_lanRep f (limit Q₀) X y
  refine K.transitive (Functor.IsCoveringFlat.cone_objs_mem (G := f) g₁ g₂) _
    fun Y p ⟨W₀, u₁, u₂, h₀, hw₁, hw₂⟩ ↦ ?_
  let t₁ : (limit Q₀).obj (op W₀) := (limit Q₀).map u₁.op s₁
  let t₂ : (limit Q₀).obj (op W₀) := (limit Q₀).map u₂.op s₂
  have hpi : ∀ i : I,
      lanRep f (Q₀.obj i) h₀ ((limit.π Q₀ i).app (op W₀) t₁) =
        lanRep f (Q₀.obj i) h₀ ((limit.π Q₀ i).app (op W₀) t₂) := by
    intro i
    have hx₁ : lanRep f (Q₀.obj i) h₀ ((limit.π Q₀ i).app (op W₀) t₁) =
        ((limit.π (Q₀ ⋙ f.op.lan) i).app (op Y))
          (((limit.post Q₀ f.op.lan).app (op Y))
            ((f.op.lan.obj (limit Q₀)).map p.op (lanRep f (limit Q₀) g₁ s₁))) := by
      rw [lanRep_map, lanRep_w f (limit Q₀) u₁ hw₁ s₁,
        ← ConcreteCategory.comp_apply ((limit.post Q₀ f.op.lan).app (op Y)),
        ← NatTrans.comp_app, limit.post_π]
      dsimp
      rw [lan_map_lanRep]
    have hy₂ : lanRep f (Q₀.obj i) h₀ ((limit.π Q₀ i).app (op W₀) t₂) =
        ((limit.π (Q₀ ⋙ f.op.lan) i).app (op Y))
          (((limit.post Q₀ f.op.lan).app (op Y))
            ((f.op.lan.obj (limit Q₀)).map p.op (lanRep f (limit Q₀) g₂ s₂))) := by
      rw [lanRep_map, lanRep_w f (limit Q₀) u₂ hw₂ s₂,
        ← ConcreteCategory.comp_apply ((limit.post Q₀ f.op.lan).app (op Y)),
        ← NatTrans.comp_app, limit.post_π]
      dsimp
      rw [lan_map_lanRep]
    rw [hx₁, hy₂]
    have hp := ConcreteCategory.congr_hom ((limit.post Q₀ f.op.lan).naturality p.op)
      (lanRep f (limit Q₀) g₁ s₁)
    have hq := ConcreteCategory.congr_hom ((limit.post Q₀ f.op.lan).naturality p.op)
      (lanRep f (limit Q₀) g₂ s₂)
    dsimp at hp hq
    rw [hp, hq, hxy]
  let L : List I := (Finset.univ : Finset I).toList
  have hmem : ∀ i ∈ L,
      equalizingRefinementSieve f (Q₀.obj i) h₀ h₀
        ((limit.π Q₀ i).app (op W₀) t₁) ((limit.π Q₀ i).app (op W₀) t₂) ∈ K Y :=
    fun i _ ↦ equalizingRefinementSieve_mem_of_lanRep_eq f K (Q₀.obj i) (hpi i)
  refine K.transitive
    (exists_common_equalizer_list_mem f K L Q₀.obj h₀ _ _ hmem) _
    fun Z q ⟨W₁, h₁, a₁, a₂, ha₁, ha₂, heq⟩ ↦ ?_
  have hcone : h₁ ≫ f.map a₁ = h₁ ≫ f.map a₂ := ha₁.trans ha₂.symm
  refine K.superset_covering ?_ (Functor.IsCoveringFlat.cone_maps_mem (G := f) h₁ hcone)
  intro S r ⟨W, b, h₂, _hb, hh₂⟩
  change (f.op.lan.obj (limit Q₀)).map ((r ≫ q) ≫ p).op (lanRep f (limit Q₀) g₁ s₁) =
    (f.op.lan.obj (limit Q₀)).map ((r ≫ q) ≫ p).op (lanRep f (limit Q₀) g₂ s₂)
  rw [lanRep_map, lanRep_map,
    lanRep_w f (limit Q₀) (b ≫ a₁ ≫ u₁) (by
      calc
        h₂ ≫ f.map (b ≫ a₁ ≫ u₁) = (h₂ ≫ f.map b) ≫ f.map a₁ ≫ f.map u₁ := by
          simp only [f.map_comp, Category.assoc]
        _ = (r ≫ h₁ ≫ f.map a₁) ≫ f.map u₁ := by rw [hh₂]; simp only [Category.assoc]
        _ = (r ≫ q) ≫ h₀ ≫ f.map u₁ := by rw [ha₁]; simp only [Category.assoc]
        _ = ((r ≫ q) ≫ p) ≫ g₁ := by rw [hw₁]; simp only [Category.assoc]) s₁,
    lanRep_w f (limit Q₀) (b ≫ a₂ ≫ u₂) (by
      calc
        h₂ ≫ f.map (b ≫ a₂ ≫ u₂) = (h₂ ≫ f.map b) ≫ f.map a₂ ≫ f.map u₂ := by
          simp only [f.map_comp, Category.assoc]
        _ = (r ≫ h₁ ≫ f.map a₂) ≫ f.map u₂ := by rw [hh₂]; simp only [Category.assoc]
        _ = (r ≫ q) ≫ h₀ ≫ f.map u₂ := by rw [ha₂]; simp only [Category.assoc]
        _ = ((r ≫ q) ≫ p) ≫ g₂ := by rw [hw₂]; simp only [Category.assoc]) s₂]
  congr 1
  apply (ConcreteCategory.bijective_of_isIso
    (limitObjIsoLimitCompEvaluation Q₀ (op W)).hom).1
  apply Types.limit_ext
  intro i
  rw [← ConcreteCategory.comp_apply (limitObjIsoLimitCompEvaluation Q₀ (op W)).hom,
    limitObjIsoLimitCompEvaluation_hom_π,
    ← ConcreteCategory.comp_apply (limitObjIsoLimitCompEvaluation Q₀ (op W)).hom,
    limitObjIsoLimitCompEvaluation_hom_π]
  have hn₁ := ConcreteCategory.congr_hom ((limit.π Q₀ i).naturality (b ≫ a₁).op) t₁
  have hn₂ := ConcreteCategory.congr_hom ((limit.π Q₀ i).naturality (b ≫ a₂).op) t₂
  dsimp at hn₁ hn₂
  have hL : (limit.π Q₀ i).app (op W) (((limit Q₀).map (b ≫ a₁ ≫ u₁).op) s₁) =
      (Q₀.obj i).map b.op ((Q₀.obj i).map a₁.op ((limit.π Q₀ i).app (op W₀) t₁)) := by
    calc
      (limit.π Q₀ i).app (op W) (((limit Q₀).map (b ≫ a₁ ≫ u₁).op) s₁) =
          (limit.π Q₀ i).app (op W) (((limit Q₀).map (u₁.op ≫ (b ≫ a₁).op)) s₁) := by
        simp [op_comp]
      _ = (limit.π Q₀ i).app (op W) (((limit Q₀).map (b ≫ a₁).op) t₁) := by
        rw [Functor.map_comp_apply]
      _ = (Q₀.obj i).map (b ≫ a₁).op ((limit.π Q₀ i).app (op W₀) t₁) := by
        exact hn₁
      _ = (Q₀.obj i).map b.op ((Q₀.obj i).map a₁.op ((limit.π Q₀ i).app (op W₀) t₁)) := by
        simp [op_comp]
  have hR : (limit.π Q₀ i).app (op W) (((limit Q₀).map (b ≫ a₂ ≫ u₂).op) s₂) =
      (Q₀.obj i).map b.op ((Q₀.obj i).map a₂.op ((limit.π Q₀ i).app (op W₀) t₂)) := by
    calc
      (limit.π Q₀ i).app (op W) (((limit Q₀).map (b ≫ a₂ ≫ u₂).op) s₂) =
          (limit.π Q₀ i).app (op W) (((limit Q₀).map (u₂.op ≫ (b ≫ a₂).op)) s₂) := by
        simp [op_comp]
      _ = (limit.π Q₀ i).app (op W) (((limit Q₀).map (b ≫ a₂).op) t₂) := by
        rw [Functor.map_comp_apply]
      _ = (Q₀.obj i).map (b ≫ a₂).op ((limit.π Q₀ i).app (op W₀) t₂) := by
        exact hn₂
      _ = (Q₀.obj i).map b.op ((Q₀.obj i).map a₂.op ((limit.π Q₀ i).app (op W₀) t₂)) := by
        simp [op_comp]
  change (limit.π Q₀ i).app (op W) (((limit Q₀).map (b ≫ a₁ ≫ u₁).op) s₁) =
    (limit.π Q₀ i).app (op W) (((limit Q₀).map (b ≫ a₂ ≫ u₂).op) s₂)
  rw [hL, hR]
  have hiL := heq i (Finset.mem_toList.mpr (Finset.mem_univ i))
  dsimp at hiL
  rw [hiL]

private lemma exists_compatible_section_list_mem
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (K : GrothendieckTopology D)
    [f.IsCoveringFlat K] {I : Type} [SmallCategory I]
    (Q₀ : I ⥤ Cᵒᵖ ⥤ Type u) (L : List (Σ (i j : I), i ⟶ j))
    {Y : D} {W₀ : C} (h₀ : Y ⟶ f.obj W₀)
    (y : ∀ i : I, (Q₀.obj i).obj (op W₀))
    (hy : ∀ (i j : I) (α : i ⟶ j),
      lanRep f (Q₀.obj j) h₀ ((Q₀.map α).app (op W₀) (y i)) =
        lanRep f (Q₀.obj j) h₀ (y j)) :
    ({ arrows := fun Z q ↦ ∃ (W : C) (h : Z ⟶ f.obj W) (a : W ⟶ W₀),
        h ≫ f.map a = q ≫ h₀ ∧
        ∀ e ∈ L, (Q₀.map e.2.2).app (op W) ((Q₀.obj e.1).map a.op (y e.1)) =
          (Q₀.obj e.2.1).map a.op (y e.2.1)
       downward_closed := fun ⟨W, h, a, hw, he⟩ p ↦
        ⟨W, p ≫ h, a, by rw [Category.assoc, hw, Category.assoc], he⟩ } : Sieve Y) ∈ K Y := by
  induction L generalizing Y W₀ with
  | nil =>
    refine K.superset_covering ?_ (K.top_mem Y)
    intro Z q _
    exact ⟨W₀, q ≫ h₀, 𝟙 _, by simp, fun _ he ↦ by cases he⟩
  | cons e₀ L ih =>
    have hL := ih h₀ y hy
    refine K.transitive hL _ fun Z q ⟨W₁, h₁, a₁, ha₁, heL⟩ ↦ ?_
    have hrep : lanRep f (Q₀.obj e₀.2.1) h₁
          ((Q₀.map e₀.2.2).app (op W₁) ((Q₀.obj e₀.1).map a₁.op (y e₀.1))) =
        lanRep f (Q₀.obj e₀.2.1) h₁ ((Q₀.obj e₀.2.1).map a₁.op (y e₀.2.1)) := by
      have hnat := ConcreteCategory.congr_hom ((Q₀.map e₀.2.2).naturality a₁.op) (y e₀.1)
      dsimp at hnat
      rw [hnat, ← lanRep_w f (Q₀.obj e₀.2.1) a₁ ha₁ ((Q₀.map e₀.2.2).app (op W₀) (y e₀.1)),
        ← lanRep_w f (Q₀.obj e₀.2.1) a₁ ha₁ (y e₀.2.1),
        ← lanRep_map, ← lanRep_map, hy e₀.1 e₀.2.1 e₀.2.2]
    refine K.transitive (equalizingRefinementSieve_mem_of_lanRep_eq f K (Q₀.obj e₀.2.1) hrep) _
      fun T p ⟨W₂, h₂, b₁, b₂, hb₁, hb₂, heq⟩ ↦ ?_
    have hcone : h₂ ≫ f.map b₁ = h₂ ≫ f.map b₂ := hb₁.trans hb₂.symm
    refine K.superset_covering ?_ (Functor.IsCoveringFlat.cone_maps_mem (G := f) h₂ hcone)
    intro R r ⟨W, c, m, hc, hm⟩
    refine ⟨W, m, c ≫ b₁ ≫ a₁, ?_, fun e he ↦ ?_⟩
    · calc
        m ≫ f.map (c ≫ b₁ ≫ a₁) = (m ≫ f.map c) ≫ f.map b₁ ≫ f.map a₁ := by
          simp only [f.map_comp, Category.assoc]
        _ = (r ≫ h₂) ≫ f.map b₁ ≫ f.map a₁ := by rw [hm]
        _ = r ≫ (h₂ ≫ f.map b₁) ≫ f.map a₁ := by simp only [Category.assoc]
        _ = (r ≫ p) ≫ h₁ ≫ f.map a₁ := by rw [hb₁]; simp only [Category.assoc]
        _ = ((r ≫ p) ≫ q) ≫ h₀ := by rw [ha₁]; simp only [Category.assoc]
    · rcases List.mem_cons.mp he with h_eq | he'
      · subst h_eq
        have hnat₁ := ConcreteCategory.congr_hom
          ((Q₀.map e.2.2).naturality (c ≫ b₁).op) ((Q₀.obj e.1).map a₁.op (y e.1))
        dsimp at hnat₁ heq
        simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hnat₁ ⊢
        rw [hnat₁, heq, ← ConcreteCategory.comp_apply ((Q₀.obj e.2.1).map b₂.op),
          ← Functor.map_comp, ← op_comp, ← hc, op_comp, Functor.map_comp,
          ConcreteCategory.comp_apply]
      · have hnat' := ConcreteCategory.congr_hom
          ((Q₀.map e.2.2).naturality (c ≫ b₁).op) ((Q₀.obj e.1).map a₁.op (y e.1))
        dsimp at hnat' ⊢
        have hl := heL e he'
        change ((Q₀.map e.2.2).app (op W))
            ((Q₀.obj e.1).map ((c ≫ b₁ ≫ a₁).op) (y e.1)) =
          ((Q₀.obj e.2.1).map ((c ≫ b₁ ≫ a₁).op)) (y e.2.1)
        calc
          ((Q₀.map e.2.2).app (op W)) ((Q₀.obj e.1).map ((c ≫ b₁ ≫ a₁).op) (y e.1))
            = ((Q₀.map e.2.2).app (op W))
                ((Q₀.obj e.1).map (c ≫ b₁).op ((Q₀.obj e.1).map a₁.op (y e.1))) := by
                  simp [op_comp]
          _ = (Q₀.obj e.2.1).map (c ≫ b₁).op
                ((Q₀.map e.2.2).app (op W₁) ((Q₀.obj e.1).map a₁.op (y e.1))) := hnat'
          _ = (Q₀.obj e.2.1).map (c ≫ b₁).op ((Q₀.obj e.2.1).map a₁.op (y e.2.1)) := by
                  rw [hl]
          _ = (Q₀.obj e.2.1).map ((c ≫ b₁ ≫ a₁).op) (y e.2.1) := by simp [op_comp]

private lemma lan_limitPost_isLocallySurjective
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (K : GrothendieckTopology D)
    [f.IsCoveringFlat K] {I : Type} [SmallCategory I] [FinCategory I]
    (Q₀ : I ⥤ Cᵒᵖ ⥤ Type u) :
    Presheaf.IsLocallySurjective K (limit.post Q₀ f.op.lan) := by
  classical
  refine ⟨fun {X} s ↦ ?_⟩
  have hrep : ∀ i : I, ∃ (U : C) (g : X ⟶ f.obj U) (x : (Q₀.obj i).obj (op U)),
      lanRep f (Q₀.obj i) g x = ((limit.π (Q₀ ⋙ f.op.lan) i).app (op X)) s :=
    fun i ↦ exists_lanRep f (Q₀.obj i) X (((limit.π (Q₀ ⋙ f.op.lan) i).app (op X)) s)
  choose U g x hx using hrep
  let D₀ : Discrete I ⥤ StructuredArrow X f := Discrete.functor fun i ↦ StructuredArrow.mk (g i)
  refine K.transitive (f.coneStructuredSieve_mem K D₀) _ fun Y p hp ↦ ?_
  rw [Functor.coneStructuredSieve_apply] at hp
  rcases hp with ⟨c⟩
  let W₀ : C := c.pt.right
  let h₀ : Y ⟶ f.obj W₀ := c.pt.hom
  let u : ∀ i : I, W₀ ⟶ U i := fun i ↦ (c.π.app ⟨i⟩).right
  have hu : ∀ i : I, h₀ ≫ f.map (u i) = p ≫ g i := fun i ↦ by
    have hw := (c.π.app ⟨i⟩).w
    dsimp [D₀, h₀, u] at hw ⊢
    simpa only [Category.id_comp] using hw
  let y : ∀ i : I, (Q₀.obj i).obj (op W₀) := fun i ↦ (Q₀.obj i).map (u i).op (x i)
  have hy : ∀ (i j : I) (α : i ⟶ j),
      lanRep f (Q₀.obj j) h₀ ((Q₀.map α).app (op W₀) (y i)) =
        lanRep f (Q₀.obj j) h₀ (y j) := by
    intro i j α
    have hnat := ConcreteCategory.congr_hom ((Q₀.map α).naturality (u i).op) (x i)
    dsimp [y] at hnat ⊢
    rw [hnat, ← lanRep_w f (Q₀.obj j) (u i) (hu i) ((Q₀.map α).app (op (U i)) (x i)),
      ← lan_map_lanRep, ← lanRep_map, hx i,
      ← lanRep_w f (Q₀.obj j) (u j) (hu j) (x j), ← lanRep_map, hx j]
    have hlw := ConcreteCategory.congr_hom (congr_app (limit.w (Q₀ ⋙ f.op.lan) α) (op Y))
      ((limit (Q₀ ⋙ f.op.lan)).map p.op s)
    have hs₁ := ConcreteCategory.congr_hom
      ((limit.π (Q₀ ⋙ f.op.lan) j).naturality p.op) s
    have hs₂ := ConcreteCategory.congr_hom
      ((limit.π (Q₀ ⋙ f.op.lan) i).naturality p.op) s
    dsimp at hlw hs₁ hs₂ ⊢
    calc
      ((f.op.lan.map (Q₀.map α)).app (op Y))
          (((f.op.lan.obj (Q₀.obj i)).map p.op)
            (((limit.π (Q₀ ⋙ f.op.lan) i).app (op X)) s))
        = ((f.op.lan.map (Q₀.map α)).app (op Y))
            (((limit.π (Q₀ ⋙ f.op.lan) i).app (op Y))
              ((limit (Q₀ ⋙ f.op.lan)).map p.op s)) := by rw [hs₂]
      _ = ((limit.π (Q₀ ⋙ f.op.lan) j).app (op Y)) ((limit (Q₀ ⋙ f.op.lan)).map p.op s) := hlw
      _ = ((f.op.lan.obj (Q₀.obj j)).map p.op)
            (((limit.π (Q₀ ⋙ f.op.lan) j).app (op X)) s) := hs₁
  let L : List (Σ (i j : I), i ⟶ j) := (Finset.univ : Finset (Σ (i j : I), i ⟶ j)).toList
  refine K.superset_covering ?_
    (exists_compatible_section_list_mem f K Q₀ L h₀ y hy)
  intro Z q ⟨W, h, a, ha, hcompat⟩
  dsimp [Presheaf.imageSieve]
  let secFam : (Q₀ ⋙ (evaluation Cᵒᵖ (Type u)).obj (op W)).sections :=
    ⟨fun i ↦ (Q₀.obj i).map a.op (y i), by
      intro i j α
      have hmem : (⟨i, j, α⟩ : Σ (i j : I), i ⟶ j) ∈ L :=
        Finset.mem_toList.mpr (Finset.mem_univ _)
      exact hcompat ⟨i, j, α⟩ hmem⟩
  let z : (limit Q₀).obj (op W) :=
    (limitObjIsoLimitCompEvaluation Q₀ (op W)).inv
      ((Types.isLimitEquivSections (limit.isLimit _)).symm secFam)
  refine ⟨lanRep f (limit Q₀) h z, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso
    (limitObjIsoLimitCompEvaluation (Q₀ ⋙ f.op.lan) (op Z)).hom).1
  apply Types.limit_ext
  intro i
  rw [← ConcreteCategory.comp_apply (limitObjIsoLimitCompEvaluation _ (op Z)).hom,
    limitObjIsoLimitCompEvaluation_hom_π,
    ← ConcreteCategory.comp_apply (limitObjIsoLimitCompEvaluation _ (op Z)).hom,
    limitObjIsoLimitCompEvaluation_hom_π]
  rw [← ConcreteCategory.comp_apply ((limit.post Q₀ f.op.lan).app (op Z)),
    ← NatTrans.comp_app, limit.post_π]
  dsimp
  rw [lan_map_lanRep]
  have hz : (limit.π Q₀ i).app (op W) z = (Q₀.obj i).map a.op (y i) := by
    dsimp [z]
    rw [← ConcreteCategory.comp_apply (limitObjIsoLimitCompEvaluation Q₀ (op W)).inv,
      limitObjIsoLimitCompEvaluation_inv_π_app]
    exact Types.isLimitEquivSections_symm_apply (limit.isLimit _) secFam i
  rw [hz]
  dsimp [y]
  rw [← Functor.map_comp_apply, ← op_comp, ← lanRep_w f (Q₀.obj i) (a ≫ u i) (by
    rw [f.map_comp, ← Category.assoc, ha, Category.assoc, hu i]) (x i),
    ← lanRep_map, ← lanRep_map, hx i]
  have hs := ConcreteCategory.congr_hom ((limit.π (Q₀ ⋙ f.op.lan) i).naturality (q ≫ p).op) s
  dsimp at hs ⊢
  rw [← ConcreteCategory.comp_apply ((f.op.lan.obj (Q₀.obj i)).map p.op), ← Functor.map_comp,
    ← op_comp]
  exact hs.symm

/-- If `f : C ⥤ D` is a morphism of sites `(D, K) ⟶ (C, J)` (opposite to the underlying functor
`f : C ⥤ D`) between small categories (`[f.IsSiteMorphism J K]`), then its sheaf pullback functor
`f.sheafPullback (Type u) J K : Sheaf J (Type u) ⥤ Sheaf K (Type u)` preserves finite limits. -/
theorem sheafPullback_preservesFiniteLimits_of_isCoveringFlat
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [f.IsSiteMorphism J K] :
    Limits.PreservesFiniteLimits (f.sheafPullback (Type u) J K) := by
  have hiso : f.sheafPullback (Type u) J K ≅
      Functor.sheafPullbackConstruction.sheafPullback f (Type u) J K :=
    Functor.sheafPullbackConstruction.sheafPullbackIso f (Type u) J K
  have hpres : Limits.PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback f (Type u) J K) := by
    refine ⟨fun I _ _ ↦ ⟨fun {Q} ↦ ?_⟩⟩
    let Q₀ : I ⥤ Cᵒᵖ ⥤ Type u := Q ⋙ sheafToPresheaf J (Type u)
    have : PreservesLimit Q (sheafToPresheaf J (Type u)) :=
      inferInstance
    have : PreservesLimit (Q₀ ⋙ f.op.lan) (presheafToSheaf K (Type u)) :=
      inferInstance
    have : PreservesLimit Q₀ (f.op.lan ⋙ presheafToSheaf K (Type u)) := by
      have hW : K.W (limit.post Q₀ f.op.lan) := by
        have := lan_limitPost_isLocallyInjective f K Q₀
        have := lan_limitPost_isLocallySurjective f K Q₀
        exact K.W_of_isLocallyBijective (limit.post Q₀ f.op.lan)
      have : IsIso ((presheafToSheaf K (Type u)).map (limit.post Q₀ f.op.lan)) :=
        (K.W_iff (A := Type u) (limit.post Q₀ f.op.lan)).mp hW
      have : IsIso (limit.post Q₀ (f.op.lan ⋙ presheafToSheaf K (Type u))) := by
        rw [← Limits.limit.post_post]
        infer_instance
      exact preservesLimit_of_isIso_post (F := Q₀) (G := f.op.lan ⋙ presheafToSheaf K (Type u))
    exact Limits.comp_preservesLimit (F := sheafToPresheaf J (Type u))
      (G := f.op.lan ⋙ presheafToSheaf K (Type u))
  exact Limits.preservesFiniteLimits_of_natIso hiso.symm

namespace IsSiteMorphism

/-- A morphism of sites `f : C ⥤ D` (`[f.IsSiteMorphism J K]`) between small categories induces a
geometric morphism `Sh(D, K) ⟶ Sh(C, J)` with inverse image `f.sheafPullback (Type u) J K` and
direct image `f.sheafPushforwardContinuous (Type u) J K`. -/
@[expose]
noncomputable def toGeometricMorphism {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [f.IsSiteMorphism J K] :
    GeometricMorphism (Sheaf K (Type u)) (Sheaf J (Type u)) where
  inverseImage := f.sheafPullback (Type u) J K
  directImage := f.sheafPushforwardContinuous (Type u) J K
  adj := f.sheafAdjunctionContinuous (Type u) J K
  preservesFiniteLimits := f.sheafPullback_preservesFiniteLimits_of_isCoveringFlat J K

@[simp] theorem toGeometricMorphism_inverseImage
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [f.IsSiteMorphism J K] :
    (toGeometricMorphism f J K).inverseImage = f.sheafPullback (Type u) J K := rfl

@[simp] theorem toGeometricMorphism_directImage
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [f.IsSiteMorphism J K] :
    (toGeometricMorphism f J K).directImage = f.sheafPushforwardContinuous (Type u) J K := rfl

theorem toGeometricMorphism_adj
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [f.IsSiteMorphism J K] :
    (toGeometricMorphism f J K).adj = f.sheafAdjunctionContinuous (Type u) J K := rfl

/-- Compatibility of `f.sheafPullback` with sheafification for a morphism of sites
`f : C ⥤ D` (`[f.IsSiteMorphism J K]`). -/
noncomputable def sheafPullbackCompPresheafToSheafIso
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [f.IsSiteMorphism J K] :
    presheafToSheaf J (Type u) ⋙ f.sheafPullback (Type u) J K ≅
      f.op.lan ⋙ presheafToSheaf K (Type u) :=
  let adj₁ := (sheafificationAdjunction J (Type u)).comp
    (f.sheafAdjunctionContinuous (Type u) J K)
  let adj₂ := (f.op.lanAdjunction (Type u)).comp (sheafificationAdjunction K (Type u))
  adj₁.leftAdjointUniq adj₂

end IsSiteMorphism

end SiteMorphism

/-! ### 5. Comorphisms of sites induce geometric morphisms -/

section Cocontinuous

/-- The pullback functor `Sheaf K A ⥤ Sheaf J A` associated to a functor `G : C ⥤ D` by
inclusion into presheaves, precomposition with `G.op`, and `J`-sheafification. -/
@[expose]
noncomputable def sheafPullbackCocontinuous
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) (A : Type w) [Category.{w'} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [HasWeakSheafify J A] : Sheaf K A ⥤ Sheaf J A :=
  sheafToPresheaf K A ⋙ (whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj G.op ⋙ presheafToSheaf J A

/-- Definitional expansion of `Functor.sheafPullbackCocontinuous`. -/
theorem sheafPullbackCocontinuous_def
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) (A : Type w) [Category.{w'} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [HasWeakSheafify J A] :
    G.sheafPullbackCocontinuous A J K =
      sheafToPresheaf K A ⋙ (whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj G.op ⋙ presheafToSheaf J A := rfl

/-- When `G : C ⥤ D` is cocontinuous (`[G.IsCocontinuous J K]`),
`G.sheafPullbackCocontinuous A J K` is left adjoint to `G.sheafPushforwardCocontinuous A J K`. -/
noncomputable def sheafAdjunctionPullbackCocontinuous
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) (A : Type w) [Category.{w'} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsCocontinuous J K] [HasWeakSheafify J A]
    [∀ (F : Cᵒᵖ ⥤ A), G.op.HasPointwiseRightKanExtension F]
    [∀ (F : Cᵒᵖ ⥤ A), G.op.HasRightKanExtension F] :
    G.sheafPullbackCocontinuous A J K ⊣ G.sheafPushforwardCocontinuous A J K :=
  ((G.op.ranAdjunction A).comp (sheafificationAdjunction J A)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf K A) (Functor.FullyFaithful.id _)
    (Iso.refl _) (G.sheafPushforwardCocontinuousCompSheafToPresheafIso A J K).symm

/-- Compatibility of `G.sheafPullbackCocontinuous` with sheafification for a cocontinuous functor
`G : C ⥤ D`. -/
noncomputable def sheafPullbackCocontinuousCompPresheafToSheafIso
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) (A : Type w) [Category.{w'} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsCocontinuous J K] [HasWeakSheafify J A] [HasWeakSheafify K A]
    [∀ (F : Cᵒᵖ ⥤ A), G.op.HasPointwiseRightKanExtension F]
    [∀ (F : Cᵒᵖ ⥤ A), G.op.HasRightKanExtension F] :
    presheafToSheaf K A ⋙ G.sheafPullbackCocontinuous A J K ≅
      (whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj G.op ⋙ presheafToSheaf J A :=
  let adj₁ := (sheafificationAdjunction K A).comp
    (G.sheafAdjunctionPullbackCocontinuous A J K)
  let adj₂ := (G.op.ranAdjunction A).comp (sheafificationAdjunction J A)
  adj₁.leftAdjointUniq adj₂

/-- When `A` has finite limits and `J`-sheafification is left exact,
`G.sheafPullbackCocontinuous A J K` preserves finite limits. -/
instance preservesFiniteLimits_sheafPullbackCocontinuous
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) (A : Type w) [Category.{w'} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [HasFiniteLimits A] [HasSheafify J A] :
    Limits.PreservesFiniteLimits (G.sheafPullbackCocontinuous A J K) := by
  dsimp [sheafPullbackCocontinuous]
  have : Limits.PreservesFiniteLimits
      ((whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj G.op ⋙ presheafToSheaf J A) :=
    Limits.comp_preservesFiniteLimits _ _
  exact Limits.comp_preservesFiniteLimits _ _

/-- A cocontinuous functor `G : C ⥤ D` (`[G.IsCocontinuous J K]`) between small categories induces
a geometric morphism `Sh(C, J) ⟶ Sh(D, K)` (SGA 4 III 2.3) with inverse image
`G.sheafPullbackCocontinuous (Type u) J K` and direct image
`G.sheafPushforwardCocontinuous (Type u) J K`. -/
@[expose]
noncomputable def IsCocontinuous.toGeometricMorphism
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsCocontinuous J K] :
    GeometricMorphism (Sheaf J (Type u)) (Sheaf K (Type u)) where
  inverseImage := G.sheafPullbackCocontinuous (Type u) J K
  directImage := G.sheafPushforwardCocontinuous (Type u) J K
  adj := G.sheafAdjunctionPullbackCocontinuous (Type u) J K
  preservesFiniteLimits := inferInstance

@[simp] theorem IsCocontinuous.toGeometricMorphism_inverseImage
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsCocontinuous J K] :
    (IsCocontinuous.toGeometricMorphism G J K).inverseImage =
      G.sheafPullbackCocontinuous (Type u) J K := rfl

@[simp] theorem IsCocontinuous.toGeometricMorphism_directImage
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsCocontinuous J K] :
    (IsCocontinuous.toGeometricMorphism G J K).directImage =
      G.sheafPushforwardCocontinuous (Type u) J K := rfl

theorem IsCocontinuous.toGeometricMorphism_adj
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsCocontinuous J K] :
    (IsCocontinuous.toGeometricMorphism G J K).adj =
      G.sheafAdjunctionPullbackCocontinuous (Type u) J K := rfl

/-- If `G : C ⥤ D` is both continuous and cocontinuous, then its cocontinuous pullback functor
`G.sheafPullbackCocontinuous A J K` is canonically isomorphic to its continuous pushforward
functor `G.sheafPushforwardContinuous A J K`. -/
noncomputable def sheafPullbackCocontinuousIsoPushforwardContinuous
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) (A : Type w) [Category.{w'} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsContinuous J K] [G.IsCocontinuous J K] [HasWeakSheafify J A]
    [∀ (F : Cᵒᵖ ⥤ A), G.op.HasPointwiseRightKanExtension F]
    [∀ (F : Cᵒᵖ ⥤ A), G.op.HasRightKanExtension F] :
    G.sheafPullbackCocontinuous A J K ≅ G.sheafPushforwardContinuous A J K :=
  (G.sheafAdjunctionPullbackCocontinuous A J K).leftAdjointUniq
    (G.sheafAdjunctionCocontinuous A J K)

end Cocontinuous

end Functor

end CategoryTheory
