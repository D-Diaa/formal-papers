module

public import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange
public import TauCeti.AlgebraicGeometry.RelativeSpec.Product

import PaperLib.AlgebraicGeometry.GoodQueryLocally.ZariskiLocal
import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-!
# Trivial Algebras, Base Sections, Augmentations, and Relative Diagonals

For a scheme `X`, the monoidal unit `CategoryTheory.CommMon.trivial X.Modules` is quasi-coherent
and initial in `QuasicoherentAlgebra X`, `𝟙 X : X ⟶ X` is terminal in `AffineSchemeOver X`, and
`Spec_X(𝒪_X) ⟶ X` is an isomorphism `(CommMon.trivial X.Modules).relativeSpec ≅ X` with inverse
`PaperLib.CategoryTheory.CommMon.relativeSpecTrivialSection X`.

Specializing the universal property of relative `Spec` to `𝟙 X` gives a canonical equivalence
`PaperLib.CategoryTheory.CommMon.relativeSpecSectionEquiv` between base sections
`s : X ⟶ A.relativeSpec` (`s ≫ A.relativeSpecToBase = 𝟙 X`) and augmentations
`ε : A ⟶ CommMon.trivial X.Modules`, natural in `A` and compatible with base change `g : Y ⟶ X`.
Every augmentation splits `algebraMap` on sections, and every base section is a closed immersion
whose ideal sheaf on affine charts matches `RingHom.ker (CommMon.sectionsAlgHom ε U)`.

Folding `𝟙 A` along `A ⊗ A` yields `PaperLib.CategoryTheory.CommMon.mulHom A :
CommMon.tensorObj A A ⟶ A` with module map `μ[A.X]`; under `Spec_X(A ⊗ A) ≅
Spec_X(A) ×_X Spec_X(A)`, `CommMon.relativeSpecMap` of `PaperLib.CategoryTheory.CommMon.mulHom A`
is `pullback.diagonal A.relativeSpecToBase`, and both are closed immersions. Over `Spec ℤ`, `ℤ[T]`
gives distinct base sections and a non-isomorphic closed-immersion relative diagonal, while `ℚ`
admits no base sections.

## Main declarations

* `PaperLib.CategoryTheory.CommMon.isQuasicoherent_trivial_X`,
  `PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.trivial`: quasi-coherence of `𝒪_X` and its
  bundled object in `QuasicoherentAlgebra X`.
* `PaperLib.CategoryTheory.CommMon.isInitialTrivial`,
  `PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.isInitialTrivial`,
  `PaperLib.CategoryTheory.CommMon.sectionsAlgHom_trivial_hom_apply`: initiality of `𝒪_X` and
  identification of its unique algebra morphism on sections with `algebraMap`.
* `PaperLib.AlgebraicGeometry.AffineSchemeOver.id`,
  `PaperLib.AlgebraicGeometry.AffineSchemeOver.isTerminalId`: terminality of `𝟙 X : X ⟶ X` in
  `AffineSchemeOver X`.
* `PaperLib.CategoryTheory.CommMon.relativeSpecTrivialSection`,
  `PaperLib.CategoryTheory.CommMon.isIso_relativeSpecToBase_trivial`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecTrivialIso`,
  `PaperLib.AlgebraicGeometry.relativeSpecTrivialOverIso`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_trivial_hom_comp_toBase`: the canonical
  isomorphism `Spec_X(𝒪_X) ≅ X` over `X` and recovery of `A.relativeSpecToBase` from the initial
  algebra map.
* `PaperLib.CategoryTheory.CommMon.sectionOfAugmentation`,
  `PaperLib.CategoryTheory.CommMon.augmentationOfSection`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecSectionEquiv`,
  `PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.relativeSpecSectionEquiv`: the canonical
  bijection between base sections of `Spec_X(A) ⟶ X` and augmentations `A ⟶ 𝒪_X`, with naturality
  and base-change compatibility (`PaperLib.AlgebraicGeometry.pullbackAugmentation`,
  `PaperLib.AlgebraicGeometry.sectionOfAugmentation_pullbackAugmentation_relativeSpecPullbackFst`).
* `PaperLib.CategoryTheory.CommMon.structureAlgebraSectionsRingEquiv_sectionsAlgHom_algebraMap`
  and `structureAlgebraSectionsRingEquiv_comp_sectionsAlgHom_comp_algebraMap` (in
  `PaperLib.CategoryTheory.CommMon`),
  `PaperLib.CategoryTheory.CommMon.surjective_sectionsAlgHom_of_augmentation`,
  `PaperLib.CategoryTheory.CommMon.isClosedImmersion_of_section`,
  `PaperLib.CategoryTheory.CommMon.isClosedImmersion_sectionOfAugmentation`,
  `PaperLib.CategoryTheory.CommMon.comap_ker_ideal_sectionOfAugmentation`: sectionwise splitting and
  surjectivity of augmentations, closed-immersion property of base sections, and chartwise
  identification of `(PaperLib.CategoryTheory.CommMon.sectionOfAugmentation ε).ker` with
  `RingHom.ker`.
* `PaperLib.CategoryTheory.CommMon.mulHom`,
  `PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.mulHom`,
  `PaperLib.CategoryTheory.CommMon.mulHom_hom_hom`,
  `PaperLib.CategoryTheory.CommMon.epi_mulHom_hom_hom`,
  `PaperLib.CategoryTheory.CommMon.surjective_sectionsAlgHom_mulHom`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_mulHom_comp_isoPullback_hom`,
  `PaperLib.CategoryTheory.CommMon.isClosedImmersion_relativeSpecMap_mulHom`,
  `PaperLib.CategoryTheory.CommMon.isClosedImmersion_diagonal_relativeSpecToBase`: the
  multiplication homomorphism `A ⊗ A ⟶ A`, its identification with the relative diagonal of
  `Spec_X(A) ⟶ X`, and closedness of both morphisms.
* `PaperLib.AlgebraicGeometry.exists_quasicoherentAlgebra_nontrivial_sections_over_spec_int`,
  `PaperLib.AlgebraicGeometry.exists_quasicoherentAlgebra_isEmpty_sections_over_spec_int`,
  `PaperLib.AlgebraicGeometry.exists_relativeSpecMap_mulHom_not_isIso_over_spec_int`:
  nontrivial positive/negative section witnesses and a closed-immersion non-isomorphism relative
  diagonal witness over `Spec ℤ`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry TauCeti
open TauCeti.AlgebraicGeometry
open Scheme.AffineZariskiSite
open scoped MonObj

universe u

noncomputable section

/-! ### Part 1: Structure algebra, initiality, and `Spec_X(𝒪_X) ≅ X` -/

namespace PaperLib.CategoryTheory.CommMon

section TrivialAlgebra

variable {X : Scheme.{u}}

/-- The underlying `𝒪_X`-module of the monoidal-unit algebra `CommMon.trivial X.Modules` is
quasi-coherent. -/
scoped instance isQuasicoherent_trivial_X : (CommMon.trivial X.Modules).X.IsQuasicoherent :=
  inferInstanceAs (𝟙_ X.Modules).IsQuasicoherent

variable (X) in
/-- The monoidal-unit commutative algebra `CommMon.trivial X.Modules` is initial in
`CommMon X.Modules`. -/
@[expose] def isInitialTrivial : IsInitial (CommMon.trivial X.Modules) :=
  IsInitial.ofUnique (CommMon.trivial X.Modules)

/-- On sections over any open `U : X.Opens`, any `𝒪_X`-algebra morphism from
`CommMon.trivial X.Modules` to `A` acts as `algebraMap Γ(X, U) Γ(A.X, U)` composed with
`X.structureAlgebraSectionsRingEquiv U`. -/
@[grind =] lemma sectionsAlgHom_trivial_hom_apply {A : CommMon X.Modules}
    (f : CommMon.trivial X.Modules ⟶ A) (U : X.Opens)
    (x : Γ((CommMon.trivial X.Modules).X, U)) :
    CommMon.sectionsAlgHom f U x =
      algebraMap Γ(X, U) Γ(A.X, U) (X.structureAlgebraSectionsRingEquiv U x) := by
  have hx : x = algebraMap Γ(X, U) Γ((CommMon.trivial X.Modules).X, U)
      (X.structureAlgebraSectionsRingEquiv U x) :=
    ((X.structureAlgebraSections_algebraMap U _).trans
      (X.structureAlgebraSectionsRingEquiv_apply U x)).symm
  conv_lhs => rw [hx]
  exact (CommMon.sectionsAlgHom f U).commutes _

/-- Canonical natural isomorphism of section-ring presheaves identifying the sections of
`CommMon.trivial X.Modules` with those of `(𝟙 X)_* 𝒪_X`. -/
@[expose] def idSectionsPresheafIso (X : Scheme.{u}) :
    (CommMon.trivial X.Modules).sectionsPresheaf ≅
      (Scheme.Hom.pushforwardStructureAlgebra (𝟙 X)).sectionsPresheaf :=
  NatIso.ofComponents
    (fun U ↦ ((X.structureAlgebraSectionsRingEquiv U.unop).trans
      (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv (𝟙 X) U.unop).symm).toCommRingCatIso)
    (fun {U V} i ↦ by
      ext x
      change (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv (𝟙 X) V.unop).symm
          (X.structureAlgebraSectionsRingEquiv V.unop
            ((CommMon.trivial X.Modules).restrictSections i.unop x)) =
        (Scheme.Hom.pushforwardStructureAlgebra (𝟙 X)).restrictSections i.unop
          ((Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv (𝟙 X) U.unop).symm
            (X.structureAlgebraSectionsRingEquiv U.unop x))
      have hV := (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_symm_apply (𝟙 X) V.unop
        (X.structureAlgebraSectionsRingEquiv V.unop
          ((CommMon.trivial X.Modules).restrictSections i.unop x))).trans
        (X.structureAlgebraSectionsRingEquiv_apply V.unop _)
      have hU := (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_symm_apply (𝟙 X) U.unop
        (X.structureAlgebraSectionsRingEquiv U.unop x)).trans
        (X.structureAlgebraSectionsRingEquiv_apply U.unop x)
      exact hV.trans ((CommMon.restrictSections_apply _ i.unop x).trans
        ((CommMon.restrictSections_apply (Scheme.Hom.pushforwardStructureAlgebra (𝟙 X)) i.unop
          x).symm.trans
          (congrArg ((Scheme.Hom.pushforwardStructureAlgebra (𝟙 X)).restrictSections i.unop)
            hU.symm))))

/-- Compatibility of `CommMon.idSectionsPresheafIso` with the structure maps from the structure
presheaf of `X`. -/
lemma toSectionsPresheaf_comp_idSectionsPresheafIso_hom (X : Scheme.{u}) :
    (CommMon.trivial X.Modules).toSectionsPresheaf ≫ (idSectionsPresheafIso X).hom =
      (Scheme.Hom.pushforwardStructureAlgebra (𝟙 X)).toSectionsPresheaf := by
  ext U r
  rw [NatTrans.comp_app, CommMon.toSectionsPresheaf_app, CommMon.toSectionsPresheaf_app]
  change (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv (𝟙 X) U).symm
      (X.structureAlgebraSectionsRingEquiv U
        (algebraMap Γ(X, U) Γ((CommMon.trivial X.Modules).X, U) r)) =
    algebraMap Γ(X, U) Γ((Scheme.Hom.pushforwardStructureAlgebra (𝟙 X)).X, U) r
  exact (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_symm_apply (𝟙 X) U _).trans
    ((X.structureAlgebraSectionsRingEquiv_apply U _).trans
      ((X.structureAlgebraSections_algebraMap U r).trans
        ((ConcreteCategory.congr_hom (Scheme.Hom.id_app U) r).symm.trans
          (Scheme.Hom.pushforwardStructureAlgebra_algebraMap (𝟙 X) U r).symm)))

variable (X) in
/-- Canonical isomorphism of `𝒪_X`-algebras identifying the trivial algebra
`CommMon.trivial X.Modules` with the pushforward function algebra `(𝟙 X)_* 𝒪_X`. -/
@[expose] def idPushforwardStructureAlgebraIso :
    CommMon.trivial X.Modules ≅ Scheme.Hom.pushforwardStructureAlgebra (𝟙 X) :=
  CommMon.isoOfSectionsPresheaf (idSectionsPresheafIso X)
    (toSectionsPresheaf_comp_idSectionsPresheafIso_hom X)

/-- Definitional unfolding of `CommMon.idPushforwardStructureAlgebraIso`. -/
lemma idPushforwardStructureAlgebraIso_def (X : Scheme.{u}) :
    idPushforwardStructureAlgebraIso X =
      CommMon.isoOfSectionsPresheaf (idSectionsPresheafIso X)
        (toSectionsPresheaf_comp_idSectionsPresheafIso_hom X) :=
  (rfl)

/-- On sections over any open `U : X.Opens`, the forward morphism of
`CommMon.idPushforwardStructureAlgebraIso X` identifies sections of `CommMon.trivial X.Modules`
with sections of `(𝟙 X)_* 𝒪_X` via `X.structureAlgebraSectionsRingEquiv U` and
`(Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv (𝟙 X) U).symm`. -/
-- Not a simp lemma: `CommMon.sectionsAlgHom_apply` already rewrites its left-hand side.
lemma sectionsAlgHom_idPushforwardStructureAlgebraIso_hom_apply (X : Scheme.{u})
    (U : X.Opens) (x : Γ((CommMon.trivial X.Modules).X, U)) :
    CommMon.sectionsAlgHom (idPushforwardStructureAlgebraIso X).hom U x =
      (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv (𝟙 X) U).symm
        (X.structureAlgebraSectionsRingEquiv U x) := by
  rw [CommMon.sectionsAlgHom_apply, idPushforwardStructureAlgebraIso,
    CommMon.isoOfSectionsPresheaf_hom, CommMon.homOfSectionsPresheaf_hom_hom_app_apply]
  rfl

variable (X) in
/-- The canonical base section `X ⟶ (CommMon.trivial X.Modules).relativeSpec` induced via the
universal property of relative `Spec` by `𝒪_X ≅ (𝟙 X)_* 𝒪_X`. -/
@[expose] def relativeSpecTrivialSection : X ⟶ (CommMon.trivial X.Modules).relativeSpec :=
  CommMon.relativeSpecLift (idPushforwardStructureAlgebraIso X).hom

/-- Definitional unfolding of `CommMon.relativeSpecTrivialSection`. -/
lemma relativeSpecTrivialSection_def (X : Scheme.{u}) :
    relativeSpecTrivialSection X =
      CommMon.relativeSpecLift (idPushforwardStructureAlgebraIso X).hom := (rfl)

/-- Composing `CommMon.relativeSpecTrivialSection X` with the structure morphism recovers `𝟙 X`. -/
@[reassoc (attr := simp)] lemma relativeSpecTrivialSection_relativeSpecToBase (X : Scheme.{u}) :
    relativeSpecTrivialSection X ≫ (CommMon.trivial X.Modules).relativeSpecToBase = 𝟙 X :=
  CommMon.relativeSpecLift_relativeSpecToBase _

/-- Composing the structure morphism of `CommMon.trivial X.Modules` with
`CommMon.relativeSpecTrivialSection X` recovers the identity on `Spec_X(𝒪_X)`. -/
@[reassoc (attr := simp)] lemma relativeSpecToBase_relativeSpecTrivialSection (X : Scheme.{u}) :
    (CommMon.trivial X.Modules).relativeSpecToBase ≫ relativeSpecTrivialSection X = 𝟙 _ := by
  let p := (CommMon.trivial X.Modules).relativeSpecToBase
  have hp : (p ≫ relativeSpecTrivialSection X) ≫ p = p := by
    rw [Category.assoc, relativeSpecTrivialSection_relativeSpecToBase, Category.comp_id]
  exact congrArg Subtype.val (((CommMon.trivial X.Modules).relativeSpecHomEquiv p).injective
    (a₁ := ⟨p ≫ relativeSpecTrivialSection X, hp⟩)
    (a₂ := ⟨𝟙 _, Category.id_comp p⟩) (Subsingleton.elim _ _))

/-- The structure morphism `(CommMon.trivial X.Modules).relativeSpecToBase : Spec_X(𝒪_X) ⟶ X` is
an isomorphism of schemes. -/
instance isIso_relativeSpecToBase_trivial (X : Scheme.{u}) :
    IsIso (CommMon.trivial X.Modules).relativeSpecToBase :=
  ⟨⟨relativeSpecTrivialSection X, relativeSpecToBase_relativeSpecTrivialSection X,
    relativeSpecTrivialSection_relativeSpecToBase X⟩⟩

/-- `CommMon.relativeSpecTrivialSection X` is an isomorphism of schemes. -/
instance isIso_relativeSpecTrivialSection (X : Scheme.{u}) :
    IsIso (relativeSpecTrivialSection X) :=
  ⟨⟨(CommMon.trivial X.Modules).relativeSpecToBase,
    relativeSpecTrivialSection_relativeSpecToBase X,
    relativeSpecToBase_relativeSpecTrivialSection X⟩⟩

variable (X) in
/-- Canonical scheme isomorphism `Spec_X(𝒪_X) ≅ X` whose forward morphism is the structure
projection `(CommMon.trivial X.Modules).relativeSpecToBase` and whose inverse is
`CommMon.relativeSpecTrivialSection X`. -/
@[expose] def relativeSpecTrivialIso : (CommMon.trivial X.Modules).relativeSpec ≅ X where
  hom := (CommMon.trivial X.Modules).relativeSpecToBase
  inv := relativeSpecTrivialSection X
  hom_inv_id := relativeSpecToBase_relativeSpecTrivialSection X
  inv_hom_id := relativeSpecTrivialSection_relativeSpecToBase X

/-- Definitional unfolding of `CommMon.relativeSpecTrivialIso`. -/
lemma relativeSpecTrivialIso_def (X : Scheme.{u}) :
    relativeSpecTrivialIso X =
      { hom := (CommMon.trivial X.Modules).relativeSpecToBase
        inv := relativeSpecTrivialSection X
        hom_inv_id := relativeSpecToBase_relativeSpecTrivialSection X
        inv_hom_id := relativeSpecTrivialSection_relativeSpecToBase X } :=
  (rfl)

/-- The forward morphism of `CommMon.relativeSpecTrivialIso X` is the structure projection
`(CommMon.trivial X.Modules).relativeSpecToBase`. -/
@[simp, grind =] lemma relativeSpecTrivialIso_hom (X : Scheme.{u}) :
    (relativeSpecTrivialIso X).hom = (CommMon.trivial X.Modules).relativeSpecToBase := (rfl)

/-- The inverse morphism of `CommMon.relativeSpecTrivialIso X` is
`CommMon.relativeSpecTrivialSection X`. -/
@[simp, grind =] lemma relativeSpecTrivialIso_inv (X : Scheme.{u}) :
    (relativeSpecTrivialIso X).inv = relativeSpecTrivialSection X := (rfl)

/-- Applying `CommMon.relativeSpecMap` to the unique algebra morphism
`CommMon.trivial X.Modules ⟶ A` and composing with `(CommMon.trivial X.Modules).relativeSpecToBase`
recovers `A.relativeSpecToBase`. -/
lemma relativeSpecMap_trivial_hom_comp_toBase (A : CommMon X.Modules) [A.X.IsQuasicoherent]
    (f : CommMon.trivial X.Modules ⟶ A) :
    CommMon.relativeSpecMap f ≫ (CommMon.trivial X.Modules).relativeSpecToBase =
      A.relativeSpecToBase := CommMon.relativeSpecMap_relativeSpecToBase f

end TrivialAlgebra

end PaperLib.CategoryTheory.CommMon

namespace PaperLib.AlgebraicGeometry

section TrivialAndTerminal

open scoped PaperLib.CategoryTheory.CommMon

variable (X : Scheme.{u})

namespace QuasicoherentAlgebra

/-- The trivial quasi-coherent commutative `𝒪_X`-algebra `𝒪_X`, packaged in
`QuasicoherentAlgebra X`. -/
@[expose] def trivial : QuasicoherentAlgebra X :=
  ⟨_root_.CategoryTheory.CommMon.trivial X.Modules, inferInstance⟩

/-- Definitional unfolding of `QuasicoherentAlgebra.trivial`. -/
lemma trivial_def :
    trivial X = ⟨_root_.CategoryTheory.CommMon.trivial X.Modules, inferInstance⟩ := (rfl)

/-- The underlying commutative `𝒪_X`-algebra of `QuasicoherentAlgebra.trivial X` is
`CommMon.trivial X.Modules`. -/
@[simp, grind =] lemma trivial_obj :
    (trivial X).obj = _root_.CategoryTheory.CommMon.trivial X.Modules := (rfl)

/-- The underlying `𝒪_X`-module of `QuasicoherentAlgebra.trivial X` is `𝟙_ X.Modules`. -/
@[grind =] lemma trivial_obj_X : (trivial X).obj.X = 𝟙_ X.Modules := (rfl)

/-- Every quasi-coherent `𝒪_X`-algebra receives a unique morphism from
`QuasicoherentAlgebra.trivial X`. -/
instance uniqueHomFromTrivial (A : QuasicoherentAlgebra X) :
    Unique (trivial X ⟶ A) where
  default := ObjectProperty.homMk
    (default : _root_.CategoryTheory.CommMon.trivial X.Modules ⟶ A.obj)
  uniq f := ObjectProperty.hom_ext _
    (Subsingleton.elim (α := _root_.CategoryTheory.CommMon.trivial X.Modules ⟶ A.obj)
      f.hom default)

/-- `QuasicoherentAlgebra.trivial X` is initial in `QuasicoherentAlgebra X`. -/
@[expose] def isInitialTrivial : IsInitial (trivial X) := IsInitial.ofUnique (trivial X)

/-- The category `QuasicoherentAlgebra X` has an initial object. -/
scoped instance instHasInitial : HasInitial (QuasicoherentAlgebra X) :=
  (isInitialTrivial X).hasInitial

end QuasicoherentAlgebra

namespace AffineSchemeOver

/-- The identity morphism `𝟙 X : X ⟶ X` packaged as an affine scheme over `X`. -/
-- `IsAffineHom (𝟙 X)` is a `Prop`, so `inferInstance` is defeq to `P.id_mem X` by proof
-- irrelevance (avoiding `ContainsIdentities @IsAffineHom` synthesis, which fails at default
-- transparency because `IsAffineHom` is typed over `Scheme.Hom`).
@[expose] def id : AffineSchemeOver X :=
  MorphismProperty.Over.mk (P := @IsAffineHom) ⊤ (𝟙 X) inferInstance

/-- Definitional unfolding of `AffineSchemeOver.id`. -/
lemma id_def :
    id X = MorphismProperty.Over.mk (P := @IsAffineHom) ⊤ (𝟙 X) inferInstance :=
  (rfl)

/-- The underlying scheme of `AffineSchemeOver.id X` is `X`. -/
@[simp, grind =] lemma id_left : (id X).left = X := (rfl)

/-- The structure morphism of `AffineSchemeOver.id X` is `𝟙 X`. -/
@[simp, grind =] lemma id_hom : (id X).hom = 𝟙 X := (rfl)

/-- Every affine scheme `V` over `X` admits a unique morphism to `AffineSchemeOver.id X`. -/
instance uniqueHomToId (V : AffineSchemeOver X) :
    Unique (V ⟶ id X) where
  default := MorphismProperty.Over.homMk V.hom (Category.comp_id V.hom)
  uniq g := MorphismProperty.Over.Hom.ext
    ((Category.comp_id g.left).symm.trans (MorphismProperty.Over.w g))

/-- `AffineSchemeOver.id X` is terminal in `AffineSchemeOver X`. -/
@[expose] def isTerminalId : IsTerminal (id X) := IsTerminal.ofUnique (id X)

-- Transparency bridge for `@IsAffineHom`: `AffineSchemeOver X` is an `abbrev` for
-- `MorphismProperty.Over (@IsAffineHom) ⊤ X`, so explicit `HasTerminal` synthesis avoids
-- transparency mismatches when resolving `ContainsIdentities @IsAffineHom`.
/-- The category `AffineSchemeOver X` has a terminal object. -/
scoped instance instHasTerminal : HasTerminal (AffineSchemeOver X) := (isTerminalId X).hasTerminal

end AffineSchemeOver

/-- Canonical isomorphism in `AffineSchemeOver X` between the relative spectrum of
`QuasicoherentAlgebra.trivial X` and `AffineSchemeOver.id X`. -/
@[expose] def relativeSpecTrivialOverIso :
    (relativeSpec X).obj (op (QuasicoherentAlgebra.trivial X)) ≅ AffineSchemeOver.id X :=
  MorphismProperty.Over.isoMk
    (PaperLib.CategoryTheory.CommMon.relativeSpecTrivialIso X) (Category.comp_id _)

/-- Definitional unfolding of `relativeSpecTrivialOverIso`. -/
lemma relativeSpecTrivialOverIso_def :
    relativeSpecTrivialOverIso X =
      MorphismProperty.Over.isoMk
        (PaperLib.CategoryTheory.CommMon.relativeSpecTrivialIso X) (Category.comp_id _) :=
  (rfl)

/-- On underlying schemes, the forward morphism of `relativeSpecTrivialOverIso X` is
`(CommMon.trivial X.Modules).relativeSpecToBase`. -/
@[simp, grind =] lemma relativeSpecTrivialOverIso_hom_left :
    (relativeSpecTrivialOverIso X).hom.left =
      (_root_.CategoryTheory.CommMon.trivial X.Modules).relativeSpecToBase := (rfl)

/-- On underlying schemes, the inverse morphism of `relativeSpecTrivialOverIso X` is
`PaperLib.CategoryTheory.CommMon.relativeSpecTrivialSection X`. -/
@[simp, grind =] lemma relativeSpecTrivialOverIso_inv_left :
    (relativeSpecTrivialOverIso X).inv.left =
      PaperLib.CategoryTheory.CommMon.relativeSpecTrivialSection X := (rfl)

end TrivialAndTerminal

end PaperLib.AlgebraicGeometry

/-! ### Part 2: Augmentations, base sections, closed immersions, and chart ideals -/

namespace PaperLib.CategoryTheory.CommMon

section AugmentationSections

variable {X : Scheme.{u}}

/-- The base section `X ⟶ A.relativeSpec` associated to an `𝒪_X`-algebra augmentation
`ε : A ⟶ CommMon.trivial X.Modules`, defined as `CommMon.relativeSpecTrivialSection X` followed by
`CommMon.relativeSpecMap ε`. -/
@[expose] def sectionOfAugmentation {A : CommMon X.Modules} [A.X.IsQuasicoherent]
    (ε : A ⟶ CommMon.trivial X.Modules) : X ⟶ A.relativeSpec :=
  relativeSpecTrivialSection X ≫ CommMon.relativeSpecMap ε

/-- Definitional unfolding of `PaperLib.CategoryTheory.CommMon.sectionOfAugmentation`. -/
lemma sectionOfAugmentation_def {A : CommMon X.Modules} [A.X.IsQuasicoherent]
    (ε : A ⟶ CommMon.trivial X.Modules) :
    sectionOfAugmentation ε =
      relativeSpecTrivialSection X ≫ CommMon.relativeSpecMap ε := (rfl)

/-- `PaperLib.CategoryTheory.CommMon.sectionOfAugmentation ε` is a section of
`A.relativeSpecToBase`. -/
@[reassoc (attr := simp)]
lemma sectionOfAugmentation_relativeSpecToBase {A : CommMon X.Modules} [A.X.IsQuasicoherent]
    (ε : A ⟶ CommMon.trivial X.Modules) :
    sectionOfAugmentation ε ≫ A.relativeSpecToBase = 𝟙 X := by
  rw [sectionOfAugmentation, Category.assoc, CommMon.relativeSpecMap_relativeSpecToBase,
    relativeSpecTrivialSection_relativeSpecToBase]

/-- `PaperLib.CategoryTheory.CommMon.sectionOfAugmentation ε` coincides with the relative-`Spec`
lift along `𝟙 X` of `ε ≫ (idPushforwardStructureAlgebraIso X).hom`. -/
lemma sectionOfAugmentation_eq_relativeSpecLift {A : CommMon X.Modules} [A.X.IsQuasicoherent]
    (ε : A ⟶ CommMon.trivial X.Modules) :
    sectionOfAugmentation ε =
      CommMon.relativeSpecLift (ε ≫ (idPushforwardStructureAlgebraIso X).hom) := by
  rw [sectionOfAugmentation, relativeSpecTrivialSection_def,
    ← CommMon.relativeSpecLift_comp]

/-- For the identity augmentation of `CommMon.trivial X.Modules`, `sectionOfAugmentation` recovers
`relativeSpecTrivialSection X`. -/
@[simp, grind =] lemma sectionOfAugmentation_id (X : Scheme.{u}) :
    sectionOfAugmentation (𝟙 (CommMon.trivial X.Modules)) =
      relativeSpecTrivialSection X := by
  rw [sectionOfAugmentation, CommMon.relativeSpecMap_id, Category.comp_id]

/-- Naturality of `sectionOfAugmentation` in `f : B ⟶ A`: precomposing an augmentation with `f`
postcomposes the section with `CommMon.relativeSpecMap f`. -/
@[reassoc] lemma sectionOfAugmentation_comp {A B : CommMon X.Modules}
    [A.X.IsQuasicoherent] [B.X.IsQuasicoherent]
    (f : B ⟶ A) (ε : A ⟶ CommMon.trivial X.Modules) :
    sectionOfAugmentation (f ≫ ε) = sectionOfAugmentation ε ≫ CommMon.relativeSpecMap f := by
  rw [sectionOfAugmentation, sectionOfAugmentation, CommMon.relativeSpecMap_comp, Category.assoc]

/-- The `𝒪_X`-algebra augmentation `A ⟶ CommMon.trivial X.Modules` associated to a base section
`s : X ⟶ A.relativeSpec` satisfying `hs : s ≫ A.relativeSpecToBase = 𝟙 X`. -/
@[expose] def augmentationOfSection {A : CommMon X.Modules} [A.X.IsQuasicoherent]
    (s : X ⟶ A.relativeSpec) (hs : s ≫ A.relativeSpecToBase = 𝟙 X) :
    A ⟶ CommMon.trivial X.Modules :=
  A.relativeSpecHomEquiv (𝟙 X) ⟨s, hs⟩ ≫ (idPushforwardStructureAlgebraIso X).inv

/-- Definitional unfolding of `PaperLib.CategoryTheory.CommMon.augmentationOfSection`. -/
lemma augmentationOfSection_def {A : CommMon X.Modules} [A.X.IsQuasicoherent]
    (s : X ⟶ A.relativeSpec) (hs : s ≫ A.relativeSpecToBase = 𝟙 X) :
    augmentationOfSection s hs =
      A.relativeSpecHomEquiv (𝟙 X) ⟨s, hs⟩ ≫
        (idPushforwardStructureAlgebraIso X).inv := (rfl)

/-- `augmentationOfSection` is left inverse to `sectionOfAugmentation`. -/
@[simp, grind =]
lemma augmentationOfSection_sectionOfAugmentation {A : CommMon X.Modules} [A.X.IsQuasicoherent]
    (ε : A ⟶ CommMon.trivial X.Modules) :
    augmentationOfSection (sectionOfAugmentation ε)
        (sectionOfAugmentation_relativeSpecToBase ε) = ε := by
  have hsub : (⟨sectionOfAugmentation ε, sectionOfAugmentation_relativeSpecToBase ε⟩ :
      {s : X ⟶ A.relativeSpec // s ≫ A.relativeSpecToBase = 𝟙 X}) =
      (A.relativeSpecHomEquiv (𝟙 X)).symm
        (ε ≫ (idPushforwardStructureAlgebraIso X).hom) :=
    Subtype.ext ((sectionOfAugmentation_eq_relativeSpecLift ε).trans
      (A.relativeSpecHomEquiv_symm_apply_coe _).symm)
  have h1 : A.relativeSpecHomEquiv (𝟙 X)
      ⟨sectionOfAugmentation ε, sectionOfAugmentation_relativeSpecToBase ε⟩ =
      ε ≫ (idPushforwardStructureAlgebraIso X).hom :=
    (congrArg (A.relativeSpecHomEquiv (𝟙 X)) hsub).trans
      ((A.relativeSpecHomEquiv (𝟙 X)).apply_symm_apply _)
  rw [augmentationOfSection, h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `sectionOfAugmentation` is right inverse to `augmentationOfSection`. -/
@[simp, grind =]
lemma sectionOfAugmentation_augmentationOfSection {A : CommMon X.Modules} [A.X.IsQuasicoherent]
    (s : X ⟶ A.relativeSpec) (hs : s ≫ A.relativeSpecToBase = 𝟙 X) :
    sectionOfAugmentation (augmentationOfSection s hs) = s := by
  rw [sectionOfAugmentation_eq_relativeSpecLift, augmentationOfSection, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← A.relativeSpecHomEquiv_symm_apply_coe]
  exact congrArg Subtype.val ((A.relativeSpecHomEquiv (𝟙 X)).symm_apply_apply ⟨s, hs⟩)

/-- Naturality of `augmentationOfSection` in `f : B ⟶ A`: postcomposing a base section with
`CommMon.relativeSpecMap f` precomposes its augmentation with `f`. -/
lemma augmentationOfSection_comp_relativeSpecMap {A B : CommMon X.Modules}
    [A.X.IsQuasicoherent] [B.X.IsQuasicoherent]
    (f : B ⟶ A) (s : X ⟶ A.relativeSpec) (hs : s ≫ A.relativeSpecToBase = 𝟙 X) :
    augmentationOfSection (s ≫ CommMon.relativeSpecMap f)
        (by rw [Category.assoc, CommMon.relativeSpecMap_relativeSpecToBase, hs]) =
      f ≫ augmentationOfSection s hs := by
  rw [augmentationOfSection,
    CommMon.relativeSpecHomEquiv_comp_relativeSpecMap f ⟨s, hs⟩,
    Category.assoc, ← augmentationOfSection]

variable (A : CommMon X.Modules) [A.X.IsQuasicoherent] in
/-- **Augmentation--section correspondence.** Base sections `s : X ⟶ A.relativeSpec` satisfying
`s ≫ A.relativeSpecToBase = 𝟙 X` correspond bijectively to `𝒪_X`-algebra augmentations
`A ⟶ CommMon.trivial X.Modules`. -/
@[expose] def relativeSpecSectionEquiv :
    {s : X ⟶ A.relativeSpec // s ≫ A.relativeSpecToBase = 𝟙 X} ≃
      (A ⟶ CommMon.trivial X.Modules) where
  toFun s := augmentationOfSection s.1 s.2
  invFun ε := ⟨sectionOfAugmentation ε, sectionOfAugmentation_relativeSpecToBase ε⟩
  left_inv s := Subtype.ext (sectionOfAugmentation_augmentationOfSection s.1 s.2)
  right_inv := augmentationOfSection_sectionOfAugmentation

/-- Evaluating `relativeSpecSectionEquiv A` on a base section yields its associated augmentation. -/
@[simp, grind =] lemma relativeSpecSectionEquiv_apply {A : CommMon X.Modules} [A.X.IsQuasicoherent]
    (s : {s : X ⟶ A.relativeSpec // s ≫ A.relativeSpecToBase = 𝟙 X}) :
    relativeSpecSectionEquiv A s = augmentationOfSection s.1 s.2 := (rfl)

/-- Evaluating the inverse of `relativeSpecSectionEquiv A` on an augmentation yields its associated
base section. -/
@[simp, grind =]
lemma relativeSpecSectionEquiv_symm_apply_coe {A : CommMon X.Modules} [A.X.IsQuasicoherent]
    (ε : A ⟶ CommMon.trivial X.Modules) :
    ((relativeSpecSectionEquiv A).symm ε).1 = sectionOfAugmentation ε := (rfl)

/-- Every `𝒪_X`-algebra augmentation `ε : A ⟶ CommMon.trivial X.Modules` splits the algebra
structure map `algebraMap Γ(X, U) Γ(A.X, U)` on sections over any open `U : X.Opens`. -/
@[grind =]
lemma structureAlgebraSectionsRingEquiv_sectionsAlgHom_algebraMap {A : CommMon X.Modules}
    (ε : A ⟶ CommMon.trivial X.Modules) (U : X.Opens) (r : Γ(X, U)) :
    X.structureAlgebraSectionsRingEquiv U
        (CommMon.sectionsAlgHom ε U (algebraMap Γ(X, U) Γ(A.X, U) r)) = r := by
  rw [(CommMon.sectionsAlgHom ε U).commutes r]
  exact (X.structureAlgebraSectionsRingEquiv_apply U _).trans
    (X.structureAlgebraSections_algebraMap U r)

/-- Bundled ring-homomorphism form of the section splitting
`(X.structureAlgebraSectionsRingEquiv U ∘ ε_U) ∘ algebraMap = id` over any open `U : X.Opens`. -/
lemma structureAlgebraSectionsRingEquiv_comp_sectionsAlgHom_comp_algebraMap
    {A : CommMon X.Modules} (ε : A ⟶ CommMon.trivial X.Modules) (U : X.Opens) :
    ((X.structureAlgebraSectionsRingEquiv U).toRingHom.comp
        (CommMon.sectionsAlgHom ε U).toRingHom).comp
      (algebraMap Γ(X, U) Γ(A.X, U)) = RingHom.id Γ(X, U) := by
  ext r
  exact structureAlgebraSectionsRingEquiv_sectionsAlgHom_algebraMap ε U r

/-- For every augmentation `ε : A ⟶ CommMon.trivial X.Modules` and every open `U : X.Opens`, the
induced `Γ(X, U)`-algebra homomorphism `CommMon.sectionsAlgHom ε U` is surjective. -/
lemma surjective_sectionsAlgHom_of_augmentation {A : CommMon X.Modules}
    (ε : A ⟶ CommMon.trivial X.Modules) (U : X.Opens) :
    Function.Surjective (CommMon.sectionsAlgHom ε U) := by
  intro y
  refine ⟨algebraMap Γ(X, U) Γ(A.X, U) (X.structureAlgebraSectionsRingEquiv U y), ?_⟩
  apply (X.structureAlgebraSectionsRingEquiv U).injective
  exact structureAlgebraSectionsRingEquiv_sectionsAlgHom_algebraMap ε U _

/-- For every augmentation `ε : A ⟶ CommMon.trivial X.Modules` and every open `U : X.Opens`, the
composite ring homomorphism `(X.structureAlgebraSectionsRingEquiv U).toRingHom.comp
(CommMon.sectionsAlgHom ε U).toRingHom : Γ(A.X, U) →+* Γ(X, U)` is surjective. -/
lemma surjective_structureAlgebraSectionsRingEquiv_comp_sectionsAlgHom {A : CommMon X.Modules}
    (ε : A ⟶ CommMon.trivial X.Modules) (U : X.Opens) :
    Function.Surjective
      ((X.structureAlgebraSectionsRingEquiv U).toRingHom.comp
        (CommMon.sectionsAlgHom ε U).toRingHom) :=
  (X.structureAlgebraSectionsRingEquiv U).surjective.comp
    (surjective_sectionsAlgHom_of_augmentation ε U)

/-- Every base section `s : X ⟶ A.relativeSpec` (`s ≫ A.relativeSpecToBase = 𝟙 X`) of a relative
spectrum is a closed immersion of schemes, since `A.relativeSpecToBase` is affine and hence
separated. -/
theorem isClosedImmersion_of_section {A : CommMon X.Modules} [A.X.IsQuasicoherent]
    (s : X ⟶ A.relativeSpec) (hs : s ≫ A.relativeSpecToBase = 𝟙 X) :
    IsClosedImmersion s :=
  s.isClosedImmersion_of_comp_eq_id hs

/-- For every augmentation `ε : A ⟶ CommMon.trivial X.Modules`, the associated base section
`sectionOfAugmentation ε : X ⟶ A.relativeSpec` is a closed immersion. -/
instance isClosedImmersion_sectionOfAugmentation {A : CommMon X.Modules} [A.X.IsQuasicoherent]
    (ε : A ⟶ CommMon.trivial X.Modules) :
    IsClosedImmersion (sectionOfAugmentation ε) :=
  isClosedImmersion_of_section (sectionOfAugmentation ε)
    (sectionOfAugmentation_relativeSpecToBase ε)

/-- Over every affine open `U : X.AffineZariskiSite`, pulling back the closed-immersion ideal sheaf
`(sectionOfAugmentation ε).ker` on `A.relativeSpecToBase ⁻¹ᵁ U` along the canonical chart section
isomorphism `Γ(A.X, U) ≃+* Γ(A.relativeSpec, A.relativeSpecToBase ⁻¹ᵁ U)` recovers the augmentation
ideal `RingHom.ker (CommMon.sectionsAlgHom ε U)`. -/
theorem comap_ker_ideal_sectionOfAugmentation (A : CommMon X.Modules) [A.X.IsQuasicoherent]
    (ε : A ⟶ CommMon.trivial X.Modules) (U : X.AffineZariskiSite) :
    Ideal.comap ((A.relativeSpecCoverFunctionAlgebraSectionsRingEquiv U).symm.trans
        (A.relativeSpecToBase.pushforwardStructureAlgebraSectionsRingEquiv U.toOpens)).toRingHom
      ((sectionOfAugmentation ε).ker.ideal
        ⟨A.relativeSpecToBase ⁻¹ᵁ U.toOpens, U.2.preimage A.relativeSpecToBase⟩) =
      RingHom.ker (CommMon.sectionsAlgHom ε U.toOpens).toRingHom := by
  rw [Scheme.Hom.ker_apply]
  have hcongr : ∀ {f g : X ⟶ A.relativeSpec}, f = g →
      ∀ (e₁ : (𝟙 X) ⁻¹ᵁ U.toOpens ≤ f ⁻¹ᵁ (A.relativeSpecToBase ⁻¹ᵁ U.toOpens))
        (e₂ : (𝟙 X) ⁻¹ᵁ U.toOpens ≤ g ⁻¹ᵁ (A.relativeSpecToBase ⁻¹ᵁ U.toOpens)),
      f.appLE (A.relativeSpecToBase ⁻¹ᵁ U.toOpens) ((𝟙 X) ⁻¹ᵁ U.toOpens) e₁ =
        g.appLE (A.relativeSpecToBase ⁻¹ᵁ U.toOpens) ((𝟙 X) ⁻¹ᵁ U.toOpens) e₂ := by
    intro _ _ hfg _ _; subst hfg; rfl
  ext x
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
  let y := (A.relativeSpecCoverFunctionAlgebraSectionsRingEquiv U).symm x
  have heq : (𝟙 X) ⁻¹ᵁ U.toOpens =
      (sectionOfAugmentation ε) ⁻¹ᵁ (A.relativeSpecToBase ⁻¹ᵁ U.toOpens) := by
    rw [← Scheme.Hom.comp_preimage, sectionOfAugmentation_relativeSpecToBase]
  have happ := CommMon.relativeSpecLift_appLE_apply
    (ε ≫ (idPushforwardStructureAlgebraIso X).hom) U
    (by rw [← Scheme.Hom.comp_preimage, CommMon.relativeSpecLift_relativeSpecToBase]) y
  rw [RingEquiv.apply_symm_apply] at happ
  have h1 : (sectionOfAugmentation ε).appLE (A.relativeSpecToBase ⁻¹ᵁ U.toOpens)
      ((𝟙 X) ⁻¹ᵁ U.toOpens) heq.le
      (A.relativeSpecToBase.pushforwardStructureAlgebraSectionsRingEquiv U.toOpens y) =
      (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv (𝟙 X) U.toOpens)
        (CommMon.sectionsAlgHom (ε ≫ (idPushforwardStructureAlgebraIso X).hom)
          U.toOpens x) :=
    (ConcreteCategory.congr_hom (hcongr (sectionOfAugmentation_eq_relativeSpecLift ε) _ _)
      (A.relativeSpecToBase.pushforwardStructureAlgebraSectionsRingEquiv U.toOpens y)).trans happ
  have happ_eq : (sectionOfAugmentation ε).appLE (A.relativeSpecToBase ⁻¹ᵁ U.toOpens)
      ((𝟙 X) ⁻¹ᵁ U.toOpens) heq.le
      (A.relativeSpecToBase.pushforwardStructureAlgebraSectionsRingEquiv U.toOpens y) =
      X.presheaf.map (eqToHom heq).op
        ((sectionOfAugmentation ε).app (A.relativeSpecToBase ⁻¹ᵁ U.toOpens)
          (A.relativeSpecToBase.pushforwardStructureAlgebraSectionsRingEquiv U.toOpens y)) := by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
    exact congrArg (fun m ↦ X.presheaf.map m _) (Subsingleton.elim _ _)
  have hbij := (ConcreteCategory.bijective_of_isIso (X.presheaf.map (eqToHom heq).op)).1
  change (sectionOfAugmentation ε).app (A.relativeSpecToBase ⁻¹ᵁ U.toOpens)
      (A.relativeSpecToBase.pushforwardStructureAlgebraSectionsRingEquiv U.toOpens y) = 0 ↔
    CommMon.sectionsAlgHom ε U.toOpens x = 0
  rw [← map_eq_zero_iff _ hbij, ← happ_eq, h1, map_eq_zero_iff _
    (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv (𝟙 X) U.toOpens).injective,
    CommMon.sectionsAlgHom_comp, AlgHom.comp_apply,
    sectionsAlgHom_idPushforwardStructureAlgebraIso_hom_apply]
  exact (map_eq_zero_iff _ (Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv (𝟙 X)
    U.toOpens).symm.injective).trans
    (map_eq_zero_iff _ (X.structureAlgebraSectionsRingEquiv U.toOpens).injective)

end AugmentationSections

end PaperLib.CategoryTheory.CommMon

namespace PaperLib.AlgebraicGeometry

section BaseChangeSections

variable {X Y : Scheme.{u}}

namespace QuasicoherentAlgebra

/-- Bundled equivalence in `QuasicoherentAlgebra X` between base sections of `Spec_X(A) ⟶ X` and
morphisms `A ⟶ QuasicoherentAlgebra.trivial X`. -/
@[expose] def relativeSpecSectionEquiv (A : QuasicoherentAlgebra X) :
    {s : X ⟶ A.obj.relativeSpec // s ≫ A.obj.relativeSpecToBase = 𝟙 X} ≃
      (A ⟶ QuasicoherentAlgebra.trivial X) :=
  (PaperLib.CategoryTheory.CommMon.relativeSpecSectionEquiv A.obj).trans
    { toFun ε := ObjectProperty.homMk ε
      invFun ε := ε.hom
      left_inv _ := (rfl)
      right_inv _ := ObjectProperty.hom_ext _ rfl }

/-- Evaluating `QuasicoherentAlgebra.relativeSpecSectionEquiv A` on a base section recovers its
underlying `PaperLib.CategoryTheory.CommMon.augmentationOfSection` morphism. -/
@[simp, grind =] lemma relativeSpecSectionEquiv_apply_hom (A : QuasicoherentAlgebra X)
    (s : {s : X ⟶ A.obj.relativeSpec // s ≫ A.obj.relativeSpecToBase = 𝟙 X}) :
    (relativeSpecSectionEquiv A s).hom =
      PaperLib.CategoryTheory.CommMon.augmentationOfSection s.1 s.2 := (rfl)

/-- Evaluating the inverse of `QuasicoherentAlgebra.relativeSpecSectionEquiv A` on an augmentation
recovers its underlying `PaperLib.CategoryTheory.CommMon.sectionOfAugmentation` morphism. -/
@[simp, grind =] lemma relativeSpecSectionEquiv_symm_apply_coe (A : QuasicoherentAlgebra X)
    (ε : A ⟶ QuasicoherentAlgebra.trivial X) :
    ((relativeSpecSectionEquiv A).symm ε).1 =
      PaperLib.CategoryTheory.CommMon.sectionOfAugmentation ε.hom := (rfl)

end QuasicoherentAlgebra

private lemma pushforward_idPushforwardIso_comp_id (g : Y ⟶ X) :
    ((Scheme.Modules.pushforward g).mapCommMon.map
        (PaperLib.CategoryTheory.CommMon.idPushforwardStructureAlgebraIso Y).hom ≫
      (Scheme.Hom.pushforwardStructureAlgebraCompIso (𝟙 Y) g).hom) =
    Scheme.Hom.pushforwardStructureAlgebraMap (𝟙 Y) (show 𝟙 Y ≫ g = 𝟙 Y ≫ g from rfl) := by
  have hdef : (PaperLib.CategoryTheory.CommMon.idPushforwardStructureAlgebraIso Y).hom =
      (default : _root_.CategoryTheory.CommMon.trivial Y.Modules ⟶
        Scheme.Hom.pushforwardStructureAlgebra (𝟙 Y)) :=
    Subsingleton.elim _ _
  rw [hdef]
  apply _root_.CategoryTheory.CommMon.hom_ext
  rw [_root_.CategoryTheory.CommMon.comp_hom, Functor.mapCommMon_map_hom_hom,
    Scheme.Hom.pushforwardStructureAlgebraCompIso_hom_hom_hom,
    Scheme.Hom.pushforwardStructureAlgebraMap_hom]
  have hd := @IsMonHom.one_hom _ _ _
    (_root_.CategoryTheory.CommMon.trivial Y.Modules).toMon.X
    (Scheme.Hom.pushforwardStructureAlgebra (𝟙 Y)).toMon.X _ _
    (default : _root_.CategoryTheory.CommMon.trivial Y.Modules ⟶
      Scheme.Hom.pushforwardStructureAlgebra (𝟙 Y)).hom.hom
    (default : _root_.CategoryTheory.CommMon.trivial Y.Modules ⟶
      Scheme.Hom.pushforwardStructureAlgebra (𝟙 Y)).hom.isMonHom_hom
  have hone : (default : _root_.CategoryTheory.CommMon.trivial Y.Modules ⟶
      Scheme.Hom.pushforwardStructureAlgebra (𝟙 Y)).hom.hom =
      SheafOfModules.unitToPushforwardObjUnit (Scheme.Hom.toRingCatSheafHom (𝟙 Y)) :=
    (Category.id_comp _).symm.trans
      (hd.trans (Scheme.Hom.pushforwardStructureAlgebra_one (𝟙 Y)))
  refine ((congrArg (fun m ↦ (Scheme.Modules.pushforward g).map m ≫ _) hone).trans
    (Category.comp_id _).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ _ ≫ ·) ?_))
  ext U x
  exact congrArg (fun f ↦ f.hom x) ((𝟙_ Y.Modules).presheaf.map_id _).symm

/-- For any morphism `g : Y ⟶ X` and augmentation `φ : (g^* A) ⟶ 𝒪_Y`, composing the base section
`PaperLib.CategoryTheory.CommMon.sectionOfAugmentation φ` with the base-change projection
`relativeSpecPullbackFst A g` recovers the morphism `Y ⟶ Spec_X(A)` over `g` corresponding to `φ`
under `relativeSpecPullbackHomEquiv A g`. -/
theorem sectionOfAugmentation_comp_relativeSpecPullbackFst
    (A : QuasicoherentAlgebra X) (g : Y ⟶ X)
    (φ : ((_root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullback g).obj A).obj ⟶
      _root_.CategoryTheory.CommMon.trivial Y.Modules) :
    PaperLib.CategoryTheory.CommMon.sectionOfAugmentation φ ≫ relativeSpecPullbackFst A g =
      ((relativeSpecPullbackHomEquiv A g).symm φ).1 := by
  have hsecY_base : PaperLib.CategoryTheory.CommMon.sectionOfAugmentation φ ≫
      ((_root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullback g).obj
        A).obj.relativeSpecToBase = 𝟙 Y :=
    PaperLib.CategoryTheory.CommMon.sectionOfAugmentation_relativeSpecToBase φ
  have hL : (PaperLib.CategoryTheory.CommMon.sectionOfAugmentation φ ≫
      relativeSpecPullbackFst A g) ≫ A.obj.relativeSpecToBase = 𝟙 Y ≫ g := by
    rw [Category.assoc, relativeSpecPullbackFst_relativeSpecToBase, ← Category.assoc, hsecY_base]
  have hR : ((relativeSpecPullbackHomEquiv A g).symm φ).1 ≫ A.obj.relativeSpecToBase =
      𝟙 Y ≫ g :=
    (((relativeSpecPullbackHomEquiv A g).symm φ).2).trans (Category.id_comp g).symm
  apply congrArg Subtype.val ((A.obj.relativeSpecHomEquiv (𝟙 Y ≫ g)).injective
    (a₁ := ⟨_, hL⟩) (a₂ := ⟨_, hR⟩) ?_)
  have h1 := relativeSpecHomEquiv_comp_relativeSpecPullbackFst A g
    ⟨PaperLib.CategoryTheory.CommMon.sectionOfAugmentation φ, hsecY_base⟩
  have hsubY : (⟨PaperLib.CategoryTheory.CommMon.sectionOfAugmentation φ, hsecY_base⟩ :
      {s : Y ⟶ ((_root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullback g).obj
          A).obj.relativeSpec //
        s ≫ ((_root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullback g).obj
          A).obj.relativeSpecToBase = 𝟙 Y}) =
      (((_root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullback g).obj
        A).obj.relativeSpecHomEquiv (𝟙 Y)).symm
        (φ ≫ (PaperLib.CategoryTheory.CommMon.idPushforwardStructureAlgebraIso Y).hom) :=
    Subtype.ext ((PaperLib.CategoryTheory.CommMon.sectionOfAugmentation_eq_relativeSpecLift φ).trans
      (((_root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullback g).obj
        A).obj.relativeSpecHomEquiv_symm_apply_coe _).symm)
  have hsecY : (((_root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullback g).obj
        A).obj.relativeSpecHomEquiv (𝟙 Y))
      ⟨PaperLib.CategoryTheory.CommMon.sectionOfAugmentation φ, hsecY_base⟩ =
      φ ≫ (PaperLib.CategoryTheory.CommMon.idPushforwardStructureAlgebraIso Y).hom :=
    (congrArg _ hsubY).trans
      ((((_root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullback g).obj
        A).obj.relativeSpecHomEquiv (𝟙 Y)).apply_symm_apply _)
  have hnatR :=
    _root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullbackHomEquiv_naturality_right
      g A φ (PaperLib.CategoryTheory.CommMon.idPushforwardStructureAlgebraIso Y).hom
  let ψ := _root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullbackHomEquiv g A
    (_root_.CategoryTheory.CommMon.trivial Y.Modules) φ
  have hL_alg : A.obj.relativeSpecHomEquiv (𝟙 Y ≫ g)
      ⟨PaperLib.CategoryTheory.CommMon.sectionOfAugmentation φ ≫ relativeSpecPullbackFst A g, hL⟩ =
      ψ ≫ ((Scheme.Modules.pushforward g).mapCommMon.map
        (PaperLib.CategoryTheory.CommMon.idPushforwardStructureAlgebraIso Y).hom ≫
        (Scheme.Hom.pushforwardStructureAlgebraCompIso (𝟙 Y) g).hom) :=
    h1.trans (((congrArg (· ≫ _) ((congrArg _ hsecY).trans hnatR)).trans
      (Category.assoc _ _ _)))
  have hlift_id : ((relativeSpecPullbackHomEquiv A g).symm φ).1 =
      (A.obj.relativeSpecHomEquiv (𝟙 Y ≫ g)).symm
        (ψ ≫ Scheme.Hom.pushforwardStructureAlgebraMap (𝟙 Y)
          (show 𝟙 Y ≫ g = 𝟙 Y ≫ g from rfl)) :=
    (relativeSpecPullbackHomEquiv_symm_apply_coe A g φ).trans
      ((Category.id_comp _).symm.trans
        ((_root_.CategoryTheory.CommMon.relativeSpecLift_comp_pushforwardStructureAlgebraMap (𝟙 Y)
          (show 𝟙 Y ≫ g = 𝟙 Y ≫ g from rfl) ψ).symm.trans
          (A.obj.relativeSpecHomEquiv_symm_apply_coe _).symm))
  have hR_alg : A.obj.relativeSpecHomEquiv (𝟙 Y ≫ g)
      ⟨((relativeSpecPullbackHomEquiv A g).symm φ).1, hR⟩ =
      ψ ≫ Scheme.Hom.pushforwardStructureAlgebraMap (𝟙 Y) (show 𝟙 Y ≫ g = 𝟙 Y ≫ g from rfl) :=
    (congrArg (A.obj.relativeSpecHomEquiv (𝟙 Y ≫ g)) (Subtype.ext hlift_id)).trans
      ((A.obj.relativeSpecHomEquiv (𝟙 Y ≫ g)).apply_symm_apply _)
  exact hL_alg.trans ((congrArg (ψ ≫ ·) (pushforward_idPushforwardIso_comp_id g)).trans
    hR_alg.symm)

/-- Pullback of an `𝒪_X`-algebra augmentation `ε : A.obj ⟶ CommMon.trivial X.Modules` along an
arbitrary morphism of schemes `g : Y ⟶ X`, producing an `𝒪_Y`-algebra augmentation of `g^* A`. -/
@[expose] def pullbackAugmentation (A : QuasicoherentAlgebra X) (g : Y ⟶ X)
    (ε : A.obj ⟶ _root_.CategoryTheory.CommMon.trivial X.Modules) :
    ((_root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullback g).obj A).obj ⟶
      _root_.CategoryTheory.CommMon.trivial Y.Modules :=
  (_root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullbackHomEquiv g A
    (_root_.CategoryTheory.CommMon.trivial Y.Modules)).symm
    (ε ≫ (default : _root_.CategoryTheory.CommMon.trivial X.Modules ⟶
      g.pushforwardStructureAlgebra))

/-- Definitional unfolding of `pullbackAugmentation`. -/
lemma pullbackAugmentation_def (A : QuasicoherentAlgebra X) (g : Y ⟶ X)
    (ε : A.obj ⟶ _root_.CategoryTheory.CommMon.trivial X.Modules) :
    pullbackAugmentation A g ε =
      (_root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullbackHomEquiv g A
        (_root_.CategoryTheory.CommMon.trivial Y.Modules)).symm
        (ε ≫ (default : _root_.CategoryTheory.CommMon.trivial X.Modules ⟶
          g.pushforwardStructureAlgebra)) := (rfl)

/-- **Base-change compatibility of the augmentation--section correspondence.** Pulling back an
augmentation `ε` of `A` along `g : Y ⟶ X` gives a base section of `Spec_Y(g^* A)` whose
projection to `Spec_X(A)` equals `g ≫ sectionOfAugmentation ε` (and hence equals the pullback
section `(Y, g) ⟶ Y ×_X Spec_X(A)` under `relativeSpecPullbackIso A g`). -/
@[reassoc] theorem sectionOfAugmentation_pullbackAugmentation_relativeSpecPullbackFst
    (A : QuasicoherentAlgebra X) (g : Y ⟶ X)
    (ε : A.obj ⟶ _root_.CategoryTheory.CommMon.trivial X.Modules) :
    PaperLib.CategoryTheory.CommMon.sectionOfAugmentation (pullbackAugmentation A g ε) ≫
        relativeSpecPullbackFst A g =
      g ≫ PaperLib.CategoryTheory.CommMon.sectionOfAugmentation ε := by
  rw [sectionOfAugmentation_comp_relativeSpecPullbackFst,
    relativeSpecPullbackHomEquiv_symm_apply_coe, pullbackAugmentation, Equiv.apply_symm_apply]
  have hlift_g := _root_.CategoryTheory.CommMon.relativeSpecLift_comp_pushforwardStructureAlgebraMap
    g (Category.comp_id g)
    (ε ≫ (PaperLib.CategoryTheory.CommMon.idPushforwardStructureAlgebraIso X).hom)
  rw [PaperLib.CategoryTheory.CommMon.sectionOfAugmentation_eq_relativeSpecLift, ← hlift_g,
    Category.assoc]
  exact congrArg (fun u ↦ _root_.CategoryTheory.CommMon.relativeSpecLift (ε ≫ u))
    (Subsingleton.elim _ _)

/-- Under the base-change isomorphism `Spec_Y(g^* A) ≅ Y ×_X Spec_X(A)`,
the base section of `pullbackAugmentation A g ε` maps to the induced pullback section
`pullback.lift (g ≫ sectionOfAugmentation ε) (𝟙 Y) ...`. -/
theorem sectionOfAugmentation_pullbackAugmentation_comp_isoPullback_hom
    (A : QuasicoherentAlgebra X) (g : Y ⟶ X)
    (ε : A.obj ⟶ _root_.CategoryTheory.CommMon.trivial X.Modules) :
    PaperLib.CategoryTheory.CommMon.sectionOfAugmentation (pullbackAugmentation A g ε) ≫
        (isPullback_relativeSpecPullbackFst A g).isoPullback.hom =
      pullback.lift (g ≫ PaperLib.CategoryTheory.CommMon.sectionOfAugmentation ε) (𝟙 Y) (by
        rw [Category.assoc,
          PaperLib.CategoryTheory.CommMon.sectionOfAugmentation_relativeSpecToBase,
          Category.comp_id, Category.id_comp]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, IsPullback.isoPullback_hom_fst,
      sectionOfAugmentation_pullbackAugmentation_relativeSpecPullbackFst, pullback.lift_fst]
  · rw [Category.assoc, IsPullback.isoPullback_hom_snd,
      PaperLib.CategoryTheory.CommMon.sectionOfAugmentation_relativeSpecToBase, pullback.lift_snd]

end BaseChangeSections

end PaperLib.AlgebraicGeometry

/-! ### Part 3: Multiplication morphism and relative diagonal -/

namespace PaperLib.CategoryTheory.CommMon

section RelativeDiagonal

variable {X : Scheme.{u}} (A : CommMon X.Modules)

/-- The codiagonal / multiplication homomorphism `A ⊗ A ⟶ A` of commutative `𝒪_X`-algebras, defined
as the binary-coproduct fold `CommMon.desc (𝟙 A) (𝟙 A)`. -/
@[expose] def mulHom : CommMon.tensorObj A A ⟶ A := CommMon.desc (𝟙 A) (𝟙 A)

/-- Definitional unfolding of `PaperLib.CategoryTheory.CommMon.mulHom`. -/
lemma mulHom_def : mulHom A = CommMon.desc (𝟙 A) (𝟙 A) := (rfl)

/-- The underlying `𝒪_X`-module morphism of `mulHom A` is the monoid multiplication
`μ[A.X] : A.X ⊗ A.X ⟶ A.X`. -/
@[simp, grind =] lemma mulHom_hom_hom : (mulHom A).hom.hom = μ[A.X] :=
  (CommMon.desc_hom_hom (𝟙 A) (𝟙 A)).trans
    ((congrArg (· ≫ μ[A.X]) (id_tensorHom_id A.X A.X)).trans (Category.id_comp μ[A.X]))

/-- Precomposing `mulHom A` with the first coproduct inclusion `CommMon.inl A A` gives `𝟙 A`. -/
@[reassoc (attr := simp)]
lemma inl_mulHom : CommMon.inl A A ≫ mulHom A = 𝟙 A := CommMon.inl_desc (𝟙 A) (𝟙 A)

/-- Precomposing `mulHom A` with the second coproduct inclusion `CommMon.inr A A` gives `𝟙 A`. -/
@[reassoc (attr := simp)]
lemma inr_mulHom : CommMon.inr A A ≫ mulHom A = 𝟙 A := CommMon.inr_desc (𝟙 A) (𝟙 A)

/-- The underlying `𝒪_X`-module morphism of `mulHom A` is a split epimorphism, split by
`(CommMon.inl A A).hom.hom`. -/
instance isSplitEpi_mulHom_hom_hom : IsSplitEpi (mulHom A).hom.hom :=
  IsSplitEpi.mk' ⟨(CommMon.inl A A).hom.hom,
    (CommMon.comp_hom (CommMon.inl A A) (mulHom A)).symm.trans
      (congrArg (fun f ↦ f.hom.hom) (inl_mulHom A))⟩

/-- The underlying `𝒪_X`-module morphism of `mulHom A` is an epimorphism in `X.Modules`. -/
instance epi_mulHom_hom_hom : Epi (mulHom A).hom.hom := inferInstance

/-- On sections over every open `U : X.Opens`, the multiplication algebra homomorphism
`CommMon.sectionsAlgHom (mulHom A) U` is surjective. -/
lemma surjective_sectionsAlgHom_mulHom (U : X.Opens) :
    Function.Surjective (CommMon.sectionsAlgHom (mulHom A) U) := by
  intro x
  refine ⟨CommMon.sectionsAlgHom (CommMon.inl A A) U x, ?_⟩
  have hcomp : CommMon.sectionsAlgHom (mulHom A) U
      (CommMon.sectionsAlgHom (CommMon.inl A A) U x) =
      CommMon.sectionsAlgHom (CommMon.inl A A ≫ mulHom A) U x :=
    (DFunLike.congr_fun
      (CommMon.sectionsAlgHom_comp (CommMon.inl A A) (mulHom A) U) x).symm
  rw [hcomp, inl_mulHom, CommMon.sectionsAlgHom_id, AlgHom.id_apply]

section QuasicoherentDiagonal

variable [A.X.IsQuasicoherent]

/-- Under the fiber-product isomorphism `Spec_X(A ⊗ A) ≅ Spec_X(A) ×_X Spec_X(A)` given by
`(CommMon.isPullback_relativeSpecMap_inl_inr A A).isoPullback`, the relative spectrum of `mulHom A`
is the relative diagonal `pullback.diagonal A.relativeSpecToBase`. -/
@[reassoc (attr := simp)] theorem relativeSpecMap_mulHom_comp_isoPullback_hom :
    CommMon.relativeSpecMap (mulHom A) ≫
        (CommMon.isPullback_relativeSpecMap_inl_inr A A).isoPullback.hom =
      pullback.diagonal A.relativeSpecToBase := by
  apply pullback.hom_ext
  · rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← CommMon.relativeSpecMap_comp,
      inl_mulHom, CommMon.relativeSpecMap_id, pullback.diagonal_fst]
  · rw [Category.assoc, IsPullback.isoPullback_hom_snd, ← CommMon.relativeSpecMap_comp,
      inr_mulHom, CommMon.relativeSpecMap_id, pullback.diagonal_snd]

/-- Companion identity expressing `CommMon.relativeSpecMap (mulHom A)` as
`pullback.diagonal A.relativeSpecToBase` followed by the inverse fiber-product isomorphism. -/
@[reassoc (attr := simp)] theorem diagonal_comp_isoPullback_inv :
    pullback.diagonal A.relativeSpecToBase ≫
        (CommMon.isPullback_relativeSpecMap_inl_inr A A).isoPullback.inv =
      CommMon.relativeSpecMap (mulHom A) := by
  rw [← relativeSpecMap_mulHom_comp_isoPullback_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The relative diagonal `pullback.diagonal A.relativeSpecToBase` of any relative spectrum is a
closed immersion. -/
theorem isClosedImmersion_diagonal_relativeSpecToBase :
    IsClosedImmersion (pullback.diagonal A.relativeSpecToBase) := inferInstance

/-- `CommMon.relativeSpecMap (mulHom A) : Spec_X(A) ⟶ Spec_X(A ⊗ A)` is a closed immersion of
schemes. -/
instance isClosedImmersion_relativeSpecMap_mulHom :
    IsClosedImmersion (CommMon.relativeSpecMap (mulHom A)) := by
  rw [← diagonal_comp_isoPullback_inv]
  infer_instance

end QuasicoherentDiagonal

end RelativeDiagonal

end PaperLib.CategoryTheory.CommMon

namespace PaperLib.AlgebraicGeometry.QuasicoherentAlgebra

/-- Bundled multiplication homomorphism `A ⊗ A ⟶ A` in `QuasicoherentAlgebra X`. -/
@[expose] def mulHom {X : Scheme.{u}} (A : QuasicoherentAlgebra X) :
    _root_.TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.tensorObj A A ⟶ A :=
  ObjectProperty.homMk (PaperLib.CategoryTheory.CommMon.mulHom A.obj)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.mulHom`. -/
lemma mulHom_def {X : Scheme.{u}} (A : QuasicoherentAlgebra X) :
    mulHom A = ObjectProperty.homMk (PaperLib.CategoryTheory.CommMon.mulHom A.obj) := (rfl)

/-- The underlying `CommMon X.Modules` morphism of `QuasicoherentAlgebra.mulHom A` is
`PaperLib.CategoryTheory.CommMon.mulHom A.obj`. -/
@[simp, grind =] lemma mulHom_hom {X : Scheme.{u}} (A : QuasicoherentAlgebra X) :
    (mulHom A).hom = PaperLib.CategoryTheory.CommMon.mulHom A.obj := (rfl)

end PaperLib.AlgebraicGeometry.QuasicoherentAlgebra

namespace PaperLib.AlgebraicGeometry

section Witnesses

private abbrev polyIntProj : Spec (.of (Polynomial ℤ)) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

private def evalZeroSec : Spec (.of ℤ) ⟶ Spec (.of (Polynomial ℤ)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

private def evalOneSec : Spec (.of ℤ) ⟶ Spec (.of (Polynomial ℤ)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 1))

private lemma evalZeroSec_comp_polyIntProj : evalZeroSec ≫ polyIntProj = 𝟙 (Spec (.of ℤ)) := by
  rw [evalZeroSec, polyIntProj, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext n
  exact Polynomial.eval_C

private lemma evalOneSec_comp_polyIntProj : evalOneSec ≫ polyIntProj = 𝟙 (Spec (.of ℤ)) := by
  rw [evalOneSec, polyIntProj, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext n
  exact Polynomial.eval_C

private lemma evalZeroSec_ne_evalOneSec : evalZeroSec ≠ evalOneSec := by
  intro h
  have hring := Spec.map_injective h
  have hx := ConcreteCategory.congr_hom hring Polynomial.X
  simp [Polynomial.eval_X] at hx

private def polyIntAlgebra : QuasicoherentAlgebra (Spec (.of ℤ)) :=
  ⟨polyIntProj.pushforwardStructureAlgebra, inferInstance⟩

private def polyIntSecZero : Spec (.of ℤ) ⟶ polyIntAlgebra.obj.relativeSpec :=
  evalZeroSec ≫ polyIntProj.relativeSpecFunctionsIso.inv

private def polyIntSecOne : Spec (.of ℤ) ⟶ polyIntAlgebra.obj.relativeSpec :=
  evalOneSec ≫ polyIntProj.relativeSpecFunctionsIso.inv

private lemma polyIntSecZero_comp :
    polyIntSecZero ≫ polyIntAlgebra.obj.relativeSpecToBase = 𝟙 (Spec (.of ℤ)) := by
  dsimp only [polyIntSecZero, polyIntAlgebra]
  rw [Scheme.Hom.relativeSpecFunctionsIso_inv,
    ← Scheme.Hom.relativeSpecFunctionsToScheme_comp polyIntProj, Category.assoc,
    IsIso.inv_hom_id_assoc, evalZeroSec_comp_polyIntProj]

private lemma polyIntSecOne_comp :
    polyIntSecOne ≫ polyIntAlgebra.obj.relativeSpecToBase = 𝟙 (Spec (.of ℤ)) := by
  dsimp only [polyIntSecOne, polyIntAlgebra]
  rw [Scheme.Hom.relativeSpecFunctionsIso_inv,
    ← Scheme.Hom.relativeSpecFunctionsToScheme_comp polyIntProj, Category.assoc,
    IsIso.inv_hom_id_assoc, evalOneSec_comp_polyIntProj]

private lemma polyIntSecZero_ne_one : polyIntSecZero ≠ polyIntSecOne := fun h ↦
  evalZeroSec_ne_evalOneSec ((cancel_mono polyIntProj.relativeSpecFunctionsIso.inv).mp h)

private lemma isEmpty_rat_to_int_ringHom : IsEmpty (ℚ →+* ℤ) := by
  refine ⟨fun φ ↦ ?_⟩
  have h : φ (1 / 2) * 2 = 1 := by
    have hmul := map_mul φ (1 / 2) 2
    have h1 : (1 / 2 : ℚ) * 2 = 1 := by norm_num
    rw [h1, map_one, map_ofNat] at hmul
    exact hmul.symm
  omega

private abbrev ratProj : Spec (.of ℚ) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))

/-- Over the nontrivial base scheme `Spec ℤ`, the pushforward polynomial algebra associated to
`Spec (ℤ[X]) ⟶ Spec ℤ` admits at least two distinct augmentations and two distinct base sections
(corresponding to evaluation at `0` and `1`). -/
theorem exists_quasicoherentAlgebra_nontrivial_sections_over_spec_int :
    ∃ X : Scheme.{0}, Nontrivial X ∧ ∃ A : QuasicoherentAlgebra X,
      Nontrivial {s : X ⟶ A.obj.relativeSpec // s ≫ A.obj.relativeSpecToBase = 𝟙 X} ∧
        Nontrivial (A.obj ⟶ _root_.CategoryTheory.CommMon.trivial X.Modules) := by
  have hne : (⟨polyIntSecZero, polyIntSecZero_comp⟩ :
      {s : Spec (.of ℤ) ⟶ polyIntAlgebra.obj.relativeSpec //
        s ≫ polyIntAlgebra.obj.relativeSpecToBase = 𝟙 (Spec (.of ℤ))}) ≠
      ⟨polyIntSecOne, polyIntSecOne_comp⟩ := fun h ↦
    polyIntSecZero_ne_one (congrArg Subtype.val h)
  have hnt : Nontrivial {s : Spec (.of ℤ) ⟶ polyIntAlgebra.obj.relativeSpec //
      s ≫ polyIntAlgebra.obj.relativeSpecToBase = 𝟙 (Spec (.of ℤ))} :=
    ⟨⟨⟨polyIntSecZero, polyIntSecZero_comp⟩, ⟨polyIntSecOne, polyIntSecOne_comp⟩, hne⟩⟩
  exact ⟨Spec (.of ℤ), _root_.AlgebraicGeometry.nontrivial_spec_int, polyIntAlgebra, hnt,
    (PaperLib.CategoryTheory.CommMon.relativeSpecSectionEquiv polyIntAlgebra.obj).symm.nontrivial⟩

/-- Over the nontrivial base scheme `Spec ℤ`, the pushforward localization algebra associated to
`Spec ℚ ⟶ Spec ℤ` admits zero base sections and zero augmentations, because `ℚ →+* ℤ` is empty. -/
theorem exists_quasicoherentAlgebra_isEmpty_sections_over_spec_int :
    ∃ X : Scheme.{0}, Nontrivial X ∧ ∃ A : QuasicoherentAlgebra X,
      IsEmpty {s : X ⟶ A.obj.relativeSpec // s ≫ A.obj.relativeSpecToBase = 𝟙 X} ∧
        IsEmpty (A.obj ⟶ _root_.CategoryTheory.CommMon.trivial X.Modules) := by
  let A : QuasicoherentAlgebra (Spec (.of ℤ)) :=
    ⟨ratProj.pushforwardStructureAlgebra, inferInstance⟩
  have hemp : IsEmpty {s : Spec (.of ℤ) ⟶ A.obj.relativeSpec //
      s ≫ A.obj.relativeSpecToBase = 𝟙 (Spec (.of ℤ))} := by
    refine ⟨fun s ↦ ?_⟩
    exact isEmpty_rat_to_int_ringHom.false
      (Spec.map_surjective (s.1 ≫ ratProj.relativeSpecFunctionsToScheme)).choose.hom
  exact ⟨Spec (.of ℤ), _root_.AlgebraicGeometry.nontrivial_spec_int, A, hemp,
    (PaperLib.CategoryTheory.CommMon.relativeSpecSectionEquiv A.obj).symm.isEmpty⟩

/-- Over the nontrivial base scheme `Spec ℤ`, the pushforward polynomial algebra `A` of
`Spec (ℤ[X]) ⟶ Spec ℤ` has a relative diagonal `pullback.diagonal A.obj.relativeSpecToBase` and
multiplication-fold morphism `CommMon.relativeSpecMap (mulHom A.obj)` that are closed immersions
yet not isomorphisms, separated by the off-diagonal pair of base sections `(0, 1)`. -/
theorem exists_relativeSpecMap_mulHom_not_isIso_over_spec_int :
    ∃ X : Scheme.{0}, Nontrivial X ∧ ∃ A : QuasicoherentAlgebra X,
      IsClosedImmersion
        (_root_.CategoryTheory.CommMon.relativeSpecMap
          (PaperLib.CategoryTheory.CommMon.mulHom A.obj)) ∧
        ¬ IsIso (_root_.CategoryTheory.CommMon.relativeSpecMap
          (PaperLib.CategoryTheory.CommMon.mulHom A.obj)) ∧
        IsClosedImmersion (pullback.diagonal A.obj.relativeSpecToBase) ∧
        ¬ IsIso (pullback.diagonal A.obj.relativeSpecToBase) := by
  let A := polyIntAlgebra
  let Δ := pullback.diagonal A.obj.relativeSpecToBase
  have hniso_diag : ¬ IsIso Δ := by
    intro hΔ
    let lift := pullback.lift polyIntSecZero polyIntSecOne
      (polyIntSecZero_comp.trans polyIntSecOne_comp.symm)
    have hfst : inv Δ = pullback.fst A.obj.relativeSpecToBase A.obj.relativeSpecToBase := by
      have h := congrArg (· ≫ pullback.fst A.obj.relativeSpecToBase A.obj.relativeSpecToBase)
        (IsIso.inv_hom_id Δ)
      simpa only [Δ, Category.assoc, pullback.diagonal_fst, Category.comp_id,
        Category.id_comp] using h
    have hsnd : inv Δ = pullback.snd A.obj.relativeSpecToBase A.obj.relativeSpecToBase := by
      have h := congrArg (· ≫ pullback.snd A.obj.relativeSpecToBase A.obj.relativeSpecToBase)
        (IsIso.inv_hom_id Δ)
      simpa only [Δ, Category.assoc, pullback.diagonal_snd, Category.comp_id,
        Category.id_comp] using h
    have h0 : lift ≫ inv Δ = polyIntSecZero := by rw [hfst, pullback.lift_fst]
    have h1 : lift ≫ inv Δ = polyIntSecOne := by rw [hsnd, pullback.lift_snd]
    exact polyIntSecZero_ne_one (h0.symm.trans h1)
  have hniso_mul : ¬ IsIso (_root_.CategoryTheory.CommMon.relativeSpecMap
      (PaperLib.CategoryTheory.CommMon.mulHom A.obj)) := by
    intro hmul
    apply hniso_diag
    rw [show Δ = _root_.CategoryTheory.CommMon.relativeSpecMap
        (PaperLib.CategoryTheory.CommMon.mulHom A.obj) ≫
        (_root_.CategoryTheory.CommMon.isPullback_relativeSpecMap_inl_inr A.obj
          A.obj).isoPullback.hom from
      (PaperLib.CategoryTheory.CommMon.relativeSpecMap_mulHom_comp_isoPullback_hom A.obj).symm]
    infer_instance
  exact ⟨Spec (.of ℤ), _root_.AlgebraicGeometry.nontrivial_spec_int, A, inferInstance, hniso_mul,
    inferInstance, hniso_diag⟩

end Witnesses

end PaperLib.AlgebraicGeometry
