module

public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.RelativeSpec.Equalizer
public import TauCeti.AlgebraicGeometry.RelativeSpec.Equivalence
public import TauCeti.AlgebraicGeometry.RelativeSpec.UniversalProperty

import Mathlib.Data.ZMod.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Image Subalgebra Presheaves, Relative Scheme-Theoretic Images, and Coequalizers

Let `X` be a scheme and let `f : A ⟶ B` be a morphism of quasi-coherent commutative
`𝒪_X`-algebras. Dual to `TauCeti`'s equalizer subalgebra presheaf
(`CommMon.equalizerSubalgebraPresheaf`), this module constructs the presheaf of section-image
subalgebras `PaperLib.CategoryTheory.CommMon.imageSubalgebraPresheaf f` inside `B`, proves that its
sections over principal basic opens of affine opens of `X` are localizations away from the base
section, and shows that its glued relative spectrum canonically factors `CommMon.relativeSpecMap f`
into a schematically dominant affine morphism followed by a closed immersion, identifying
`(PaperLib.CategoryTheory.CommMon.imageSubalgebraPresheaf f).relativeSpec` with the
scheme-theoretic image `(CommMon.relativeSpecMap f).image`.

In addition, we establish schematic dominance and separated-target epimorphicity for arbitrary
coequifibered subalgebra presheaves, prove the universal descent property of
`CommMon.equalizerSubalgebraPresheaf` against arbitrary quasi-coherent algebras and affine
`X`-schemes, and deduce that `AffineSchemeOver X` has all coequalizers and `QuasicoherentAlgebra X`
has all equalizers. Finally, we exhibit concrete `[Nontrivial]` witnesses over `Spec (.of ℤ)`
separating proper closed-subscheme images from dominant non-isomorphic algebra maps.

## Main declarations

* `PaperLib.CategoryTheory.CommMon.SubalgebraPresheaf.isAffineHom_relativeSpecπ`,
  `PaperLib.CategoryTheory.CommMon.SubalgebraPresheaf.isSchemeTheoreticallyDominant_relativeSpecπ`,
  `PaperLib.CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecπ_ext_of_isSeparated`:
  affineness, schematic dominance, and separated-target epimorphicity of `S.relativeSpecπ`.
* `PaperLib.CategoryTheory.CommMon.SubalgebraPresheaf.sectionsPresheafLift`,
  `PaperLib.CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecDesc`:
  chartwise descent of morphisms into `C.relativeSpec` across `S.relativeSpecπ`.
* `PaperLib.CategoryTheory.CommMon.imageSections`,
  `PaperLib.CategoryTheory.CommMon.imageSubalgebraPresheaf`,
  `PaperLib.CategoryTheory.CommMon.isLocalization_imageSections_basicOpen`,
  `PaperLib.CategoryTheory.CommMon.isCoequifibered_imageSubalgebraPresheaf`:
  section-image subalgebra presheaf of `f : A ⟶ B` and its coequifiberedness over `𝒪_X`.
* `PaperLib.CategoryTheory.CommMon.imageSubalgebraRelativeSpecι`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecπ_imageSubalgebraRelativeSpecι`,
  `PaperLib.CategoryTheory.CommMon.isClosedImmersion_imageSubalgebraRelativeSpecι`,
  `PaperLib.CategoryTheory.CommMon.ker_imageSubalgebraRelativeSpecι`,
  `PaperLib.CategoryTheory.CommMon.imageSubalgebraRelativeSpecIsoImage`:
  dominant--closed-immersion factorization of `CommMon.relativeSpecMap f` and canonical
  isomorphism onto `(CommMon.relativeSpecMap f).image`.
* `PaperLib.CategoryTheory.CommMon.algebraHomOfRelativeSpecHom`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_injective`,
  `PaperLib.CategoryTheory.CommMon.existsUnique_equalizerRelativeSpec_comp_iff`,
  `PaperLib.AlgebraicGeometry.equalizerCoforkIsColimit`,
  `PaperLib.AlgebraicGeometry.AffineSchemeOver.instHasCoequalizers`,
  `PaperLib.AlgebraicGeometry.QuasicoherentAlgebra.instHasEqualizers`:
  coequalizer universal property of equalizer relative spectra in `AffineSchemeOver X` and
  existence of coequalizers in `AffineSchemeOver X` and equalizers in `QuasicoherentAlgebra X`.
* `PaperLib.CategoryTheory.CommMon.exists_nontrivial_not_isIso_imageSubalgebraRelativeSpecι` and
  `PaperLib.CategoryTheory.CommMon.exists_nontrivial_isIso_imageSubalgebraRelativeSpecι_not_isIso_π`
  — separating `[Nontrivial]` witnesses over `Spec (.of ℤ)`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open Scheme.AffineZariskiSite
open TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace PaperLib.CategoryTheory.CommMon

namespace SubalgebraPresheaf

section General

variable {X : Scheme.{u}} {A C : CommMon X.Modules} (S : A.SubalgebraPresheaf)

/-- Corestricting an algebra morphism `φ : C ⟶ A` whose sections land in a subalgebra presheaf
`S` yields a morphism of presheaves of rings `C.sectionsPresheaf ⟶ S.sectionsPresheaf`. -/
@[expose] def sectionsPresheafLift (φ : C ⟶ A)
    (hφ : ∀ (U : X.Opens) (c : Γ(C.X, U)), CommMon.sectionsAlgHom φ U c ∈ S.sections U) :
    C.sectionsPresheaf ⟶ S.sectionsPresheaf where
  app U := CommRingCat.ofHom ((CommMon.sectionsAlgHom φ U.unop).codRestrict
    (S.sections U.unop) (hφ U.unop)).toRingHom
  naturality {U V} i := by
    ext c
    apply Subtype.ext
    exact CommMon.sectionsAlgHom_restrictSections φ i.unop c

/-- Componentwise evaluation of `sectionsPresheafLift S φ hφ` on an open `U`. -/
@[simp, grind =]
lemma sectionsPresheafLift_app (φ : C ⟶ A)
    (hφ : ∀ (U : X.Opens) (c : Γ(C.X, U)), CommMon.sectionsAlgHom φ U c ∈ S.sections U)
    (U : X.Opensᵒᵖ) :
    (sectionsPresheafLift S φ hφ).app U =
      CommRingCat.ofHom ((CommMon.sectionsAlgHom φ U.unop).codRestrict
        (S.sections U.unop) (hφ U.unop)).toRingHom :=
  rfl

/-- Composing `sectionsPresheafLift` with the subalgebra inclusion recovers
`CommMon.sectionsPresheafMap φ`. -/
@[reassoc (attr := simp)]
lemma sectionsPresheafLift_comp_sectionsPresheafι (φ : C ⟶ A)
    (hφ : ∀ (U : X.Opens) (c : Γ(C.X, U)), CommMon.sectionsAlgHom φ U c ∈ S.sections U) :
    sectionsPresheafLift S φ hφ ≫ S.sectionsPresheafι = CommMon.sectionsPresheafMap φ := by
  ext U c
  rw [NatTrans.comp_app, sectionsPresheafLift_app, S.sectionsPresheafι_app,
    CommMon.sectionsPresheafMap_app]
  rfl

/-- `sectionsPresheafLift` commutes with the structure morphisms from `X.presheaf`. -/
@[reassoc (attr := simp)]
lemma toSectionsPresheaf_comp_sectionsPresheafLift (φ : C ⟶ A)
    (hφ : ∀ (U : X.Opens) (c : Γ(C.X, U)), CommMon.sectionsAlgHom φ U c ∈ S.sections U) :
    C.toSectionsPresheaf ≫ sectionsPresheafLift S φ hφ = S.toSectionsPresheaf := by
  apply NatTrans.ext
  funext U
  rw [NatTrans.comp_app, CommMon.toSectionsPresheaf_app, sectionsPresheafLift_app,
    S.toSectionsPresheaf_app]
  ext r
  exact Subtype.ext ((CommMon.sectionsAlgHom φ U.unop).commutes r)

end General

section Dominance

variable {X : Scheme.{u}} {A : CommMon X.Modules} [A.X.IsQuasicoherent]
variable (S : A.SubalgebraPresheaf) [S.IsCoequifibered]

/-- For any coequifibered subalgebra presheaf `S` of a quasi-coherent algebra `A`, the canonical
projection `S.relativeSpecπ : A.relativeSpec ⟶ S.relativeSpec` is an affine morphism. -/
scoped instance isAffineHom_relativeSpecπ : IsAffineHom S.relativeSpecπ :=
  MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated)
    S.relativeSpecπ S.relativeSpecToBase inferInstance
    (S.relativeSpecπ_relativeSpecToBase.symm ▸ inferInstance)

/-- For any coequifibered subalgebra presheaf `S` of a quasi-coherent algebra `A`, the canonical
projection `S.relativeSpecπ : A.relativeSpec ⟶ S.relativeSpec` is scheme-theoretically dominant
(`S.relativeSpecπ.ker = ⊥`), because on each affine chart of `S.relativeSpec` it is the spectrum
of an injective subalgebra inclusion. -/
scoped instance isSchemeTheoreticallyDominant_relativeSpecπ :
    IsSchemeTheoreticallyDominant S.relativeSpecπ := by
  refine IsSchemeTheoreticallyDominant.of_openCover S.relativeSpecCover fun U ↦ ?_
  have hp := (S.isPullback_relativeSpecπ U).flip
  have : IsSchemeTheoreticallyDominant (Spec.map (S.sectionsPresheafι.app (op U.1))) := by
    refine (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr fun x y h ↦ ?_
    rw [S.sectionsPresheafι_app] at h
    exact Subtype.ext h
  have : IsSchemeTheoreticallyDominant
      (hp.isoPullback.inv ≫ Spec.map (S.sectionsPresheafι.app (op U.1))) := inferInstance
  rwa [hp.isoPullback_inv_snd] at this

/-- Two morphisms out of `S.relativeSpec` into a scheme separated over a base `Z` agree whenever
they agree over `Z` and after precomposition with `S.relativeSpecπ`. -/
theorem relativeSpecπ_ext_of_isSeparated {Y Z : Scheme.{u}} (s : Y ⟶ Z) [IsSeparated s]
    {k₁ k₂ : S.relativeSpec ⟶ Y} (hk : k₁ ≫ s = k₂ ≫ s)
    (hπ : S.relativeSpecπ ≫ k₁ = S.relativeSpecπ ≫ k₂) : k₁ = k₂ :=
  TauCeti.ext_of_isSchemeTheoreticallyDominant S.relativeSpecπ s hk hπ

end Dominance

section Desc

variable {X : Scheme.{u}} {A C : CommMon X.Modules} (S : A.SubalgebraPresheaf) [S.IsCoequifibered]

/-- Given a morphism `φ : C ⟶ A` of commutative `𝒪_X`-algebras (with `C` quasi-coherent) whose
sections over every open `U` lie in `S.sections U`, the corestricted section homomorphisms glue to
a scheme morphism `S.relativeSpec ⟶ C.relativeSpec` over `X`. -/
@[expose] def relativeSpecDesc [C.X.IsQuasicoherent] (φ : C ⟶ A)
    (hφ : ∀ (U : X.Opens) (c : Γ(C.X, U)), CommMon.sectionsAlgHom φ U c ∈ S.sections U) :
    S.relativeSpec ⟶ C.relativeSpec :=
  colimMap (Functor.whiskerRight
    (((toOpensFunctor X).op.whiskerLeft (sectionsPresheafLift S φ hφ)).rightOp) Scheme.Spec)

/-- Definitional unfolding of `PaperLib.CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecDesc`.
-/
lemma relativeSpecDesc_def [C.X.IsQuasicoherent] (φ : C ⟶ A)
    (hφ : ∀ (U : X.Opens) (c : Γ(C.X, U)), CommMon.sectionsAlgHom φ U c ∈ S.sections U) :
    relativeSpecDesc S φ hφ =
      colimMap (G := S.relativeSpecGluingData.functor) (F := C.relativeSpecGluingData.functor)
        (Functor.whiskerRight
          (((toOpensFunctor X).op.whiskerLeft (sectionsPresheafLift S φ hφ)).rightOp)
          Scheme.Spec) :=
  rfl

/-- Over each affine open `U` of `X`, `relativeSpecDesc S φ hφ` is `Spec` of the corestricted
algebra homomorphism on sections. -/
@[reassoc (attr := simp)]
lemma relativeSpecCover_f_relativeSpecDesc [C.X.IsQuasicoherent] (φ : C ⟶ A)
    (hφ : ∀ (U : X.Opens) (c : Γ(C.X, U)), CommMon.sectionsAlgHom φ U c ∈ S.sections U)
    (U : X.AffineZariskiSite) :
    S.relativeSpecCover.f U ≫ relativeSpecDesc S φ hφ =
      Spec.map ((sectionsPresheafLift S φ hφ).app (op U.1)) ≫ C.relativeSpecCover.f U :=
  ι_colimMap _ U

/-- The descended morphism `relativeSpecDesc S φ hφ` commutes with the structure morphisms to
`X`. -/
@[reassoc (attr := simp)]
lemma relativeSpecDesc_relativeSpecToBase [C.X.IsQuasicoherent] (φ : C ⟶ A)
    (hφ : ∀ (U : X.Opens) (c : Γ(C.X, U)), CommMon.sectionsAlgHom φ U c ∈ S.sections U) :
    relativeSpecDesc S φ hφ ≫ C.relativeSpecToBase = S.relativeSpecToBase := by
  apply S.relativeSpec_hom_ext
  intro U
  let ιS : Spec (CommRingCat.of (S.sections U.1)) ⟶ S.relativeSpec := S.relativeSpecCover.f U
  let ιC : Spec (CommRingCat.of Γ(C.X, U.1)) ⟶ C.relativeSpec := C.relativeSpecCover.f U
  let lU : CommRingCat.of Γ(C.X, U.1) ⟶ CommRingCat.of (S.sections U.1) :=
    (sectionsPresheafLift S φ hφ).app (op U.1)
  let cU : CommRingCat.of Γ(X, U.1) ⟶ CommRingCat.of Γ(C.X, U.1) :=
    C.toSectionsPresheaf.app (op U.1)
  let sU : CommRingCat.of Γ(X, U.1) ⟶ CommRingCat.of (S.sections U.1) :=
    S.toSectionsPresheaf.app (op U.1)
  have hd : ιS ≫ relativeSpecDesc S φ hφ = Spec.map lU ≫ ιC :=
    relativeSpecCover_f_relativeSpecDesc S φ hφ U
  have hC : ιC ≫ C.relativeSpecToBase = Spec.map cU ≫ U.2.fromSpec :=
    C.relativeSpecCover_f_relativeSpecToBase U
  have hS : ιS ≫ S.relativeSpecToBase = Spec.map sU ≫ U.2.fromSpec :=
    S.relativeSpecCover_f_relativeSpecToBase U
  have hcomp : cU ≫ lU = sU :=
    NatTrans.congr_app (toSectionsPresheaf_comp_sectionsPresheafLift S φ hφ) (op U.1)
  change ιS ≫ relativeSpecDesc S φ hφ ≫ C.relativeSpecToBase = ιS ≫ S.relativeSpecToBase
  rw [reassoc_of% hd, hC, ← Spec.map_comp_assoc, hcomp, hS]

/-- Precomposing `relativeSpecDesc S φ hφ` with `S.relativeSpecπ` recovers
`CommMon.relativeSpecMap φ`. -/
@[reassoc (attr := simp)]
lemma relativeSpecπ_relativeSpecDesc [A.X.IsQuasicoherent] [C.X.IsQuasicoherent] (φ : C ⟶ A)
    (hφ : ∀ (U : X.Opens) (c : Γ(C.X, U)), CommMon.sectionsAlgHom φ U c ∈ S.sections U) :
    S.relativeSpecπ ≫ relativeSpecDesc S φ hφ = CommMon.relativeSpecMap φ := by
  apply A.relativeSpec_hom_ext
  intro U
  let ιA : Spec (CommRingCat.of Γ(A.X, U.1)) ⟶ A.relativeSpec := A.relativeSpecCover.f U
  let ιS : Spec (CommRingCat.of (S.sections U.1)) ⟶ S.relativeSpec := S.relativeSpecCover.f U
  let ιC : Spec (CommRingCat.of Γ(C.X, U.1)) ⟶ C.relativeSpec := C.relativeSpecCover.f U
  let iU : CommRingCat.of (S.sections U.1) ⟶ CommRingCat.of Γ(A.X, U.1) :=
    S.sectionsPresheafι.app (op U.1)
  let lU : CommRingCat.of Γ(C.X, U.1) ⟶ CommRingCat.of (S.sections U.1) :=
    (sectionsPresheafLift S φ hφ).app (op U.1)
  let φU : CommRingCat.of Γ(C.X, U.1) ⟶ CommRingCat.of Γ(A.X, U.1) :=
    CommRingCat.ofHom (CommMon.sectionsAlgHom φ U.1).toRingHom
  have hπ : ιA ≫ S.relativeSpecπ = Spec.map iU ≫ ιS := S.relativeSpecCover_f_relativeSpecπ U
  have hd : ιS ≫ relativeSpecDesc S φ hφ = Spec.map lU ≫ ιC :=
    relativeSpecCover_f_relativeSpecDesc S φ hφ U
  have hφ_map : ιA ≫ CommMon.relativeSpecMap φ = Spec.map φU ≫ ιC :=
    CommMon.relativeSpecCover_f_relativeSpecMap φ U
  have hcomp : lU ≫ iU = φU := by
    have h := NatTrans.congr_app (sectionsPresheafLift_comp_sectionsPresheafι S φ hφ) (op U.1)
    rwa [NatTrans.comp_app, CommMon.sectionsPresheafMap_app] at h
  calc ιA ≫ S.relativeSpecπ ≫ relativeSpecDesc S φ hφ
      = (ιA ≫ S.relativeSpecπ) ≫ relativeSpecDesc S φ hφ := (Category.assoc _ _ _).symm
    _ = (Spec.map iU ≫ ιS) ≫ relativeSpecDesc S φ hφ := by rw [hπ]
    _ = Spec.map iU ≫ Spec.map lU ≫ ιC := by rw [Category.assoc, hd]
    _ = Spec.map (lU ≫ iU) ≫ ιC := (Spec.map_comp_assoc lU iU ιC).symm
    _ = Spec.map φU ≫ ιC := by rw [hcomp]
    _ = ιA ≫ CommMon.relativeSpecMap φ := hφ_map.symm

end Desc

end SubalgebraPresheaf

/-! ### Section-image subalgebra presheaf and scheme-theoretic image factorization -/

section ImageSubalgebra

open scoped PaperLib.CategoryTheory.CommMon.SubalgebraPresheaf

variable {X : Scheme.{u}} {A B : CommMon X.Modules} (f : A ⟶ B)

/-- The `Γ(X, U)`-subalgebra of sections of `B` over `U` lying in the image of
`CommMon.sectionsAlgHom f U`. -/
@[expose] def imageSections (U : X.Opens) : Subalgebra Γ(X, U) Γ(B.X, U) :=
  AlgHom.range (CommMon.sectionsAlgHom f U)

/-- Definitional unfolding of `PaperLib.CategoryTheory.CommMon.imageSections`. -/
lemma imageSections_def (U : X.Opens) :
    imageSections f U = AlgHom.range (CommMon.sectionsAlgHom f U) :=
  rfl

variable {f} in
/-- Membership characterization for the section-image subalgebra `imageSections f U`. -/
@[simp, grind =]
lemma mem_imageSections {U : X.Opens} {y : Γ(B.X, U)} :
    y ∈ imageSections f U ↔ ∃ x : Γ(A.X, U), CommMon.sectionsAlgHom f U x = y :=
  Iff.rfl

/-- Restriction of sections preserves the image subalgebra of an algebra morphism. -/
lemma restrictSections_mem_imageSections {U V : X.Opens} (i : V ⟶ U) {y : Γ(B.X, U)}
    (hy : y ∈ imageSections f U) :
    B.restrictSections i y ∈ imageSections f V := by
  rcases hy with ⟨x, rfl⟩
  exact ⟨A.restrictSections i x, CommMon.sectionsAlgHom_restrictSections f i x⟩

/-- The presheaf of section-image subalgebras `U ↦ im(f_U)` inside `B`. -/
@[expose] def imageSubalgebraPresheaf : B.SubalgebraPresheaf where
  sections := imageSections f
  restrictSections_mem i _ := restrictSections_mem_imageSections f i

/-- Definitional unfolding of `PaperLib.CategoryTheory.CommMon.imageSubalgebraPresheaf`. -/
lemma imageSubalgebraPresheaf_def :
    imageSubalgebraPresheaf f =
      ⟨imageSections f, fun i _ ↦ restrictSections_mem_imageSections f i⟩ :=
  rfl

/-- Sections of `imageSubalgebraPresheaf f` over `U` equal `imageSections f U`. -/
@[simp, grind =]
lemma imageSubalgebraPresheaf_sections (U : X.Opens) :
    (imageSubalgebraPresheaf f).sections U = imageSections f U :=
  rfl

/-- The surjective morphism of presheaves of rings `A.sectionsPresheaf ⟶ I_f.sectionsPresheaf`
given on each open `U` by range restriction of `CommMon.sectionsAlgHom f U`. -/
@[expose] def toImageSectionsPresheaf :
    A.sectionsPresheaf ⟶ (imageSubalgebraPresheaf f).sectionsPresheaf :=
  SubalgebraPresheaf.sectionsPresheafLift (imageSubalgebraPresheaf f) f fun _ x ↦ ⟨x, rfl⟩

/-- Definitional unfolding of `PaperLib.CategoryTheory.CommMon.toImageSectionsPresheaf`. -/
lemma toImageSectionsPresheaf_def :
    toImageSectionsPresheaf f =
      SubalgebraPresheaf.sectionsPresheafLift (imageSubalgebraPresheaf f) f fun _ x ↦ ⟨x, rfl⟩ :=
  rfl

/-- Componentwise evaluation of `toImageSectionsPresheaf f` on an open `U`. -/
@[simp, grind =]
lemma toImageSectionsPresheaf_app (U : X.Opensᵒᵖ) :
    (toImageSectionsPresheaf f).app U =
      CommRingCat.ofHom ((CommMon.sectionsAlgHom f U.unop).codRestrict
        (imageSections f U.unop) fun x ↦ ⟨x, rfl⟩).toRingHom :=
  rfl

/-- Composing `toImageSectionsPresheaf f` with the inclusion of `imageSubalgebraPresheaf f` into
`B` recovers `CommMon.sectionsPresheafMap f`. -/
@[reassoc (attr := simp)]
lemma toImageSectionsPresheaf_comp_ι :
    toImageSectionsPresheaf f ≫ (imageSubalgebraPresheaf f).sectionsPresheafι =
      CommMon.sectionsPresheafMap f :=
  SubalgebraPresheaf.sectionsPresheafLift_comp_sectionsPresheafι (imageSubalgebraPresheaf f) f _

/-- `toImageSectionsPresheaf f` commutes with the structure morphisms from `X.presheaf`. -/
@[reassoc (attr := simp)]
lemma toSectionsPresheaf_comp_toImageSectionsPresheaf :
    A.toSectionsPresheaf ≫ toImageSectionsPresheaf f =
      (imageSubalgebraPresheaf f).toSectionsPresheaf :=
  SubalgebraPresheaf.toSectionsPresheaf_comp_sectionsPresheafLift (imageSubalgebraPresheaf f) f _

/-- On every open `U`, `(toImageSectionsPresheaf f).app (op U)` is surjective. -/
lemma surjective_toImageSectionsPresheaf_app (U : X.Opens) :
    Function.Surjective ((toImageSectionsPresheaf f).app (op U)) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

section Quasicoherent

variable [A.X.IsQuasicoherent] [B.X.IsQuasicoherent]

/-- Over a basic open `X.basicOpen r` of an affine open `U`, the section-image subalgebra of a
morphism `f : A ⟶ B` between quasi-coherent algebras is the localization away from `r` of its
section-image subalgebra over `U`. -/
theorem isLocalization_imageSections_basicOpen {U : X.Opens} (hU : IsAffineOpen U) (r : Γ(X, U)) :
    let _ : Algebra (imageSections f U) (imageSections f (X.basicOpen r)) :=
      ((B.restrictSections (homOfLE (X.basicOpen_le r))).restrict
        (imageSections f U) (imageSections f (X.basicOpen r))
        fun _ ↦ restrictSections_mem_imageSections f _).toAlgebra
    IsLocalization.Away (algebraMap Γ(X, U) (imageSections f U) r)
      (imageSections f (X.basicOpen r)) := by
  set i : X.basicOpen r ⟶ U := homOfLE (X.basicOpen_le r)
  set I := imageSections f U
  set I' := imageSections f (X.basicOpen r)
  let _ : Algebra I I' := ((B.restrictSections i).restrict I I'
    fun _ ↦ restrictSections_mem_imageSections f _).toAlgebra
  set a := algebraMap Γ(X, U) Γ(A.X, U) r
  set b := algebraMap Γ(X, U) Γ(B.X, U) r
  have hfa : ∀ n : ℕ, CommMon.sectionsAlgHom f U (a ^ n) = b ^ n := fun n ↦ by
    rw [map_pow, AlgHom.commutes]
  have hb : ∀ n : ℕ, ((algebraMap Γ(X, U) I r ^ n : I) : Γ(B.X, U)) = b ^ n := fun n ↦ by
    rw [SubmonoidClass.coe_pow, Subalgebra.coe_algebraMap]
  have hA := A.isLocalization_basicOpen hU r
  have hB := B.isLocalization_basicOpen hU r
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    have hunit : IsUnit (algebraMap I I' (algebraMap Γ(X, U) I r)) := by
      have heq : algebraMap I I' (algebraMap Γ(X, U) I r) =
          algebraMap Γ(X, X.basicOpen r) I' (X.presheaf.map i.op r) :=
        Subtype.ext (B.restrictSections_algebraMap i r)
      rw [heq]
      exact (X.toRingedSpace.isUnit_res_basicOpen r).map _
    exact hunit.pow n
  · intro z
    rcases z with ⟨_, x', rfl⟩
    let := (A.restrictSections i).toAlgebra
    obtain ⟨⟨x, _, n, rfl⟩, hx⟩ := IsLocalization.surj (Submonoid.powers a) x'
    simp only [RingHom.algebraMap_toAlgebra] at hx
    refine ⟨⟨⟨CommMon.sectionsAlgHom f U x, x, rfl⟩, ⟨_, n, rfl⟩⟩, Subtype.ext ?_⟩
    change CommMon.sectionsAlgHom f (X.basicOpen r) x' *
        B.restrictSections i ((algebraMap Γ(X, U) I r ^ n : I) : Γ(B.X, U)) =
      B.restrictSections i (CommMon.sectionsAlgHom f U x)
    rw [hb, ← CommMon.sectionsAlgHom_restrictSections, ← hfa,
      ← CommMon.sectionsAlgHom_restrictSections, ← map_mul, hx]
  · intro x y h
    let := (B.restrictSections i).toAlgebra
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers b)
      (congrArg Subtype.val h)
    refine ⟨⟨_, n, rfl⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hb]
    exact hn

/-- On the affine opens of `X`, `imageSubalgebraPresheaf f` is coequifibered over `X.presheaf`. -/
instance isCoequifibered_imageSubalgebraPresheaf :
    (imageSubalgebraPresheaf f).IsCoequifibered :=
  .of_isLocalizationAway fun hU r ↦ isLocalization_imageSections_basicOpen f hU r

/-- The closed immersion `(imageSubalgebraPresheaf f).relativeSpec ⟶ A.relativeSpec` over `X`
glued from the surjective range-restriction homomorphisms `Γ(A.X, U) ↠ im(f_U)`. -/
@[expose] def imageSubalgebraRelativeSpecι :
    (imageSubalgebraPresheaf f).relativeSpec ⟶ A.relativeSpec :=
  SubalgebraPresheaf.relativeSpecDesc (imageSubalgebraPresheaf f) f fun _ x ↦ ⟨x, rfl⟩

/-- Definitional unfolding of `PaperLib.CategoryTheory.CommMon.imageSubalgebraRelativeSpecι`. -/
lemma imageSubalgebraRelativeSpecι_def :
    imageSubalgebraRelativeSpecι f =
      SubalgebraPresheaf.relativeSpecDesc (imageSubalgebraPresheaf f) f fun _ x ↦ ⟨x, rfl⟩ :=
  rfl

/-- Over each affine open `U` of `X`, `imageSubalgebraRelativeSpecι f` is `Spec` of the range
restriction `Γ(A.X, U) ↠ im(f_U)`. -/
@[reassoc (attr := simp)]
lemma relativeSpecCover_f_imageSubalgebraRelativeSpecι (U : X.AffineZariskiSite) :
    (imageSubalgebraPresheaf f).relativeSpecCover.f U ≫
        imageSubalgebraRelativeSpecι f =
      Spec.map ((toImageSectionsPresheaf f).app (op U.1)) ≫ A.relativeSpecCover.f U :=
  SubalgebraPresheaf.relativeSpecCover_f_relativeSpecDesc (imageSubalgebraPresheaf f) f _ U

/-- `imageSubalgebraRelativeSpecι f` is a morphism over `X`. -/
@[reassoc (attr := simp)]
lemma imageSubalgebraRelativeSpecι_relativeSpecToBase :
    imageSubalgebraRelativeSpecι f ≫ A.relativeSpecToBase =
      (imageSubalgebraPresheaf f).relativeSpecToBase :=
  SubalgebraPresheaf.relativeSpecDesc_relativeSpecToBase (imageSubalgebraPresheaf f) f _

/-- The dominant projection `(imageSubalgebraPresheaf f).relativeSpecπ` followed by
`imageSubalgebraRelativeSpecι f` factors `CommMon.relativeSpecMap f`. -/
@[reassoc (attr := simp)]
lemma relativeSpecπ_imageSubalgebraRelativeSpecι :
    (imageSubalgebraPresheaf f).relativeSpecπ ≫ imageSubalgebraRelativeSpecι f =
      CommMon.relativeSpecMap f :=
  SubalgebraPresheaf.relativeSpecπ_relativeSpecDesc (imageSubalgebraPresheaf f) f _

/-- Over each affine open `U` of `X`, the chart square for `imageSubalgebraRelativeSpecι f` is a
pullback square. -/
lemma isPullback_imageSubalgebraRelativeSpecι (U : X.AffineZariskiSite) :
    IsPullback (Spec.map ((toImageSectionsPresheaf f).app (op U.1)))
      ((imageSubalgebraPresheaf f).relativeSpecCover.f U)
      (A.relativeSpecCover.f U) (imageSubalgebraRelativeSpecι f) := by
  refine IsPullback.of_right ?_ (relativeSpecCover_f_imageSubalgebraRelativeSpecι f U).symm
    (A.isPullback_relativeSpecCover U)
  rw [imageSubalgebraRelativeSpecι_relativeSpecToBase, ← Spec.map_comp_assoc,
    ← NatTrans.comp_app, toSectionsPresheaf_comp_toImageSectionsPresheaf]
  exact (imageSubalgebraPresheaf f).isPullback_relativeSpecCover U

/-- `imageSubalgebraRelativeSpecι f` is a closed immersion of schemes. -/
instance isClosedImmersion_imageSubalgebraRelativeSpecι :
    IsClosedImmersion (imageSubalgebraRelativeSpecι f) := by
  refine MorphismProperty.IsLocalAtTarget.of_zeroHypercover A.relativeSpecCover fun U ↦ ?_
  have hp := (isPullback_imageSubalgebraRelativeSpecι f U).flip
  have hspec : IsClosedImmersion (Spec.map ((toImageSectionsPresheaf f).app (op U.1))) :=
    IsClosedImmersion.spec_of_surjective _ (surjective_toImageSectionsPresheaf_app f U.1)
  exact hp.isoPullback_inv_snd ▸
    (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion hp.isoPullback.inv _).mpr hspec

/-- The vanishing ideal sheaf of `imageSubalgebraRelativeSpecι f` coincides with the vanishing
ideal sheaf of `CommMon.relativeSpecMap f`. -/
@[simp, grind =]
theorem ker_imageSubalgebraRelativeSpecι :
    (imageSubalgebraRelativeSpecι f).ker = (CommMon.relativeSpecMap f).ker := by
  rw [← relativeSpecπ_imageSubalgebraRelativeSpecι f,
    Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant]

/-- **Relative scheme-theoretic image isomorphism.** The relative spectrum of the section-image
subalgebra presheaf `imageSubalgebraPresheaf f` is canonically isomorphic to the scheme-theoretic
image `(CommMon.relativeSpecMap f).image`. -/
@[expose] def imageSubalgebraRelativeSpecIsoImage :
    (imageSubalgebraPresheaf f).relativeSpec ≅ (CommMon.relativeSpecMap f).image := by
  have hker : (CommMon.relativeSpecMap f).imageι.ker =
      (imageSubalgebraRelativeSpecι f).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ker_imageSubalgebraRelativeSpecι]
  have : IsIso (IsClosedImmersion.lift (CommMon.relativeSpecMap f).imageι
      (imageSubalgebraRelativeSpecι f) hker.le) :=
    IsClosedImmersion.isIso_lift (CommMon.relativeSpecMap f).imageι
      (imageSubalgebraRelativeSpecι f) hker
  exact asIso (IsClosedImmersion.lift (CommMon.relativeSpecMap f).imageι
    (imageSubalgebraRelativeSpecι f) hker.le)

/-- The forward morphism of `imageSubalgebraRelativeSpecIsoImage f` is the closed-immersion lift
of `imageSubalgebraRelativeSpecι f` into `(CommMon.relativeSpecMap f).image`. -/
lemma imageSubalgebraRelativeSpecIsoImage_hom :
    (imageSubalgebraRelativeSpecIsoImage f).hom =
      IsClosedImmersion.lift (CommMon.relativeSpecMap f).imageι
        (imageSubalgebraRelativeSpecι f)
        (by rw [Scheme.IdealSheafData.ker_subschemeι, ker_imageSubalgebraRelativeSpecι]) :=
  rfl

/-- `imageSubalgebraRelativeSpecIsoImage f` commutes with the closed immersions into
`A.relativeSpec`. -/
@[reassoc (attr := simp)]
theorem imageSubalgebraRelativeSpecIsoImage_hom_imageι :
    (imageSubalgebraRelativeSpecIsoImage f).hom ≫ (CommMon.relativeSpecMap f).imageι =
      imageSubalgebraRelativeSpecι f :=
  IsClosedImmersion.lift_fac (CommMon.relativeSpecMap f).imageι
    (imageSubalgebraRelativeSpecι f) _

/-- The inverse of `imageSubalgebraRelativeSpecIsoImage f` carries the scheme-theoretic image
inclusion to `imageSubalgebraRelativeSpecι f`. -/
@[reassoc (attr := simp)]
theorem imageSubalgebraRelativeSpecIsoImage_inv_ι :
    (imageSubalgebraRelativeSpecIsoImage f).inv ≫ imageSubalgebraRelativeSpecι f =
      (CommMon.relativeSpecMap f).imageι := by
  rw [Iso.inv_comp_eq, imageSubalgebraRelativeSpecIsoImage_hom_imageι]

/-- `imageSubalgebraRelativeSpecIsoImage f` intertwines the dominant projection
`(imageSubalgebraPresheaf f).relativeSpecπ` with `(CommMon.relativeSpecMap f).toImage`. -/
@[reassoc (attr := simp)]
theorem relativeSpecπ_imageSubalgebraRelativeSpecIsoImage_hom :
    (imageSubalgebraPresheaf f).relativeSpecπ ≫
        (imageSubalgebraRelativeSpecIsoImage f).hom =
      (CommMon.relativeSpecMap f).toImage := by
  rw [← cancel_mono (CommMon.relativeSpecMap f).imageι, Category.assoc,
    imageSubalgebraRelativeSpecIsoImage_hom_imageι,
    relativeSpecπ_imageSubalgebraRelativeSpecι, Scheme.Hom.toImage_imageι]

end Quasicoherent

end ImageSubalgebra

/-! ### Coequalizer universal property of equalizer relative spectra -/

section EqualizerUniversal

variable {X : Scheme.{u}} {A B C : CommMon X.Modules}
  [A.X.IsQuasicoherent] [B.X.IsQuasicoherent] [C.X.IsQuasicoherent]

/-- The unique `𝒪_X`-algebra morphism `C ⟶ A` inducing a given `X`-morphism
`h : A.relativeSpec ⟶ C.relativeSpec`. -/
@[expose] def algebraHomOfRelativeSpecHom (h : A.relativeSpec ⟶ C.relativeSpec)
    (hh : h ≫ C.relativeSpecToBase = A.relativeSpecToBase) : C ⟶ A :=
  C.relativeSpecHomEquiv A.relativeSpecToBase ⟨h, hh⟩ ≫ A.relativeSpecPushforwardIso.hom

/-- Definitional unfolding of `PaperLib.CategoryTheory.CommMon.algebraHomOfRelativeSpecHom`. -/
lemma algebraHomOfRelativeSpecHom_def (h : A.relativeSpec ⟶ C.relativeSpec)
    (hh : h ≫ C.relativeSpecToBase = A.relativeSpecToBase) :
    algebraHomOfRelativeSpecHom h hh =
      C.relativeSpecHomEquiv A.relativeSpecToBase ⟨h, hh⟩ ≫ A.relativeSpecPushforwardIso.hom :=
  rfl

/-- Applying `CommMon.relativeSpecMap` to `algebraHomOfRelativeSpecHom h hh` recovers `h`. -/
@[simp, grind =]
lemma relativeSpecMap_algebraHomOfRelativeSpecHom (h : A.relativeSpec ⟶ C.relativeSpec)
    (hh : h ≫ C.relativeSpecToBase = A.relativeSpecToBase) :
    CommMon.relativeSpecMap (algebraHomOfRelativeSpecHom h hh) = h := by
  have hid : CommMon.relativeSpecLift A.relativeSpecPushforwardIso.inv = 𝟙 A.relativeSpec := by
    simpa only [CommMon.relativeSpecHomEquiv_id, CommMon.relativeSpecHomEquiv_symm_apply_coe] using
      congrArg Subtype.val ((A.relativeSpecHomEquiv A.relativeSpecToBase).symm_apply_apply
        ⟨𝟙 A.relativeSpec, Category.id_comp _⟩)
  calc CommMon.relativeSpecMap (algebraHomOfRelativeSpecHom h hh)
      = 𝟙 A.relativeSpec ≫ CommMon.relativeSpecMap (algebraHomOfRelativeSpecHom h hh) :=
          (Category.id_comp _).symm
    _ = CommMon.relativeSpecLift A.relativeSpecPushforwardIso.inv ≫
          CommMon.relativeSpecMap (algebraHomOfRelativeSpecHom h hh) := by rw [hid]
    _ = CommMon.relativeSpecLift
          (algebraHomOfRelativeSpecHom h hh ≫ A.relativeSpecPushforwardIso.inv) :=
          (CommMon.relativeSpecLift_comp _ _).symm
    _ = CommMon.relativeSpecLift (C.relativeSpecHomEquiv A.relativeSpecToBase ⟨h, hh⟩) := by
          simp [algebraHomOfRelativeSpecHom]
    _ = h := by
          simpa only [CommMon.relativeSpecHomEquiv_symm_apply_coe] using
            congrArg Subtype.val ((C.relativeSpecHomEquiv A.relativeSpecToBase).symm_apply_apply
              ⟨h, hh⟩)

/-- `algebraHomOfRelativeSpecHom` recovers `φ` from `CommMon.relativeSpecMap φ`. -/
@[simp, grind =]
lemma algebraHomOfRelativeSpecHom_relativeSpecMap (φ : C ⟶ A) :
    algebraHomOfRelativeSpecHom (CommMon.relativeSpecMap φ)
      (CommMon.relativeSpecMap_relativeSpecToBase φ) = φ := by
  have h1 := CommMon.relativeSpecHomEquiv_comp_relativeSpecMap φ
    (q := A.relativeSpecToBase) ⟨𝟙 A.relativeSpec, Category.id_comp _⟩
  simp only [Category.id_comp, CommMon.relativeSpecHomEquiv_id] at h1
  simp [algebraHomOfRelativeSpecHom, h1]

/-- `CommMon.relativeSpecMap` is injective on morphisms of quasi-coherent `𝒪_X`-algebras. -/
theorem relativeSpecMap_injective :
    Function.Injective (CommMon.relativeSpecMap : (C ⟶ A) → (A.relativeSpec ⟶ C.relativeSpec)) := by
  intro φ₁ φ₂ h
  rw [← algebraHomOfRelativeSpecHom_relativeSpecMap φ₁,
    ← algebraHomOfRelativeSpecHom_relativeSpecMap φ₂]
  congr 1

/-- **Coequalizer universal property of equalizer relative spectra.** For morphisms
`f, g : A ⟶ B` and a quasi-coherent algebra `C` on `X`, an `X`-morphism
`h : A.relativeSpec ⟶ C.relativeSpec` coequalizes `CommMon.relativeSpecMap f` and
`CommMon.relativeSpecMap g` if and only if `h` factors uniquely through
`(CommMon.equalizerSubalgebraPresheaf f g).relativeSpecπ` over `X`. -/
theorem existsUnique_equalizerRelativeSpec_comp_iff (f g : A ⟶ B)
    (h : A.relativeSpec ⟶ C.relativeSpec) (hh : h ≫ C.relativeSpecToBase = A.relativeSpecToBase) :
    (CommMon.relativeSpecMap f ≫ h = CommMon.relativeSpecMap g ≫ h) ↔
      ∃! k : (CommMon.equalizerSubalgebraPresheaf f g).relativeSpec ⟶ C.relativeSpec,
        k ≫ C.relativeSpecToBase = (CommMon.equalizerSubalgebraPresheaf f g).relativeSpecToBase ∧
          (CommMon.equalizerSubalgebraPresheaf f g).relativeSpecπ ≫ k = h := by
  let S := CommMon.equalizerSubalgebraPresheaf f g
  constructor
  · intro hcoeq
    let φ := algebraHomOfRelativeSpecHom h hh
    have hφ_eq : φ ≫ f = φ ≫ g := by
      apply relativeSpecMap_injective
      rw [CommMon.relativeSpecMap_comp, CommMon.relativeSpecMap_comp,
        relativeSpecMap_algebraHomOfRelativeSpecHom, hcoeq]
    have hmem : ∀ (U : X.Opens) (c : Γ(C.X, U)), CommMon.sectionsAlgHom φ U c ∈ S.sections U := by
      intro U c
      rw [CommMon.equalizerSubalgebraPresheaf_sections, CommMon.mem_equalizerSections]
      have hcomp := congrArg (fun ψ ↦ CommMon.sectionsAlgHom ψ U c) hφ_eq
      simpa only [CommMon.sectionsAlgHom_comp, AlgHom.comp_apply] using hcomp
    refine ⟨SubalgebraPresheaf.relativeSpecDesc S φ hmem,
      ⟨SubalgebraPresheaf.relativeSpecDesc_relativeSpecToBase S φ hmem,
        (SubalgebraPresheaf.relativeSpecπ_relativeSpecDesc S φ hmem).trans
          (relativeSpecMap_algebraHomOfRelativeSpecHom h hh)⟩, ?_⟩
    rintro k ⟨hk_base, hk_π⟩
    refine SubalgebraPresheaf.relativeSpecπ_ext_of_isSeparated S C.relativeSpecToBase
      (hk_base.trans (SubalgebraPresheaf.relativeSpecDesc_relativeSpecToBase S φ hmem).symm) ?_
    rw [hk_π, SubalgebraPresheaf.relativeSpecπ_relativeSpecDesc,
      relativeSpecMap_algebraHomOfRelativeSpecHom]
  · rintro ⟨k, ⟨-, rfl⟩, -⟩
    rw [← Category.assoc, ← Category.assoc,
      CommMon.relativeSpecMap_equalizerSubalgebraPresheaf_relativeSpecπ]

end EqualizerUniversal

end PaperLib.CategoryTheory.CommMon

namespace PaperLib.AlgebraicGeometry

section Coequalizers

open scoped PaperLib.CategoryTheory.CommMon

variable {X : Scheme.{u}}

/-- The relative spectrum of `CommMon.equalizerSubalgebraPresheaf f.hom g.hom` packaged as an
object of `AffineSchemeOver X`. -/
@[expose] def equalizerAffineSchemeOver {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    AffineSchemeOver X :=
  MorphismProperty.Over.mk ⊤
    (_root_.CategoryTheory.CommMon.equalizerSubalgebraPresheaf f.hom g.hom).relativeSpecToBase
    inferInstance

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.equalizerAffineSchemeOver`. -/
lemma equalizerAffineSchemeOver_def {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    equalizerAffineSchemeOver f g =
      MorphismProperty.Over.mk (P := @IsAffineHom) ⊤
        (_root_.CategoryTheory.CommMon.equalizerSubalgebraPresheaf f.hom g.hom).relativeSpecToBase
        inferInstance :=
  rfl

/-- The underlying scheme of `equalizerAffineSchemeOver f g` is the relative spectrum of
`CommMon.equalizerSubalgebraPresheaf f.hom g.hom`. -/
@[simp, grind =]
lemma equalizerAffineSchemeOver_left {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    (equalizerAffineSchemeOver f g).left =
      (_root_.CategoryTheory.CommMon.equalizerSubalgebraPresheaf f.hom g.hom).relativeSpec :=
  rfl

/-- The structure morphism of `equalizerAffineSchemeOver f g` to `X` is
`(CommMon.equalizerSubalgebraPresheaf f.hom g.hom).relativeSpecToBase`. -/
@[simp, grind =]
lemma equalizerAffineSchemeOver_hom {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    (equalizerAffineSchemeOver f g).hom =
      (_root_.CategoryTheory.CommMon.equalizerSubalgebraPresheaf f.hom g.hom).relativeSpecToBase :=
  rfl

/-- The canonical projection `(relativeSpec X).obj (op A) ⟶ equalizerAffineSchemeOver f g` in
`AffineSchemeOver X`. -/
@[expose] def equalizerAffineSchemeOverπ {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    (relativeSpec X).obj (op A) ⟶ equalizerAffineSchemeOver f g :=
  MorphismProperty.Over.homMk
    (_root_.CategoryTheory.CommMon.equalizerSubalgebraPresheaf f.hom g.hom).relativeSpecπ
    (_root_.CategoryTheory.CommMon.equalizerSubalgebraPresheaf
      f.hom g.hom).relativeSpecπ_relativeSpecToBase

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.equalizerAffineSchemeOverπ`. -/
lemma equalizerAffineSchemeOverπ_def {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    equalizerAffineSchemeOverπ f g =
      MorphismProperty.Over.homMk
        (_root_.CategoryTheory.CommMon.equalizerSubalgebraPresheaf f.hom g.hom).relativeSpecπ
        (_root_.CategoryTheory.CommMon.equalizerSubalgebraPresheaf
          f.hom g.hom).relativeSpecπ_relativeSpecToBase :=
  rfl

/-- The underlying scheme morphism of `equalizerAffineSchemeOverπ f g` is
`(CommMon.equalizerSubalgebraPresheaf f.hom g.hom).relativeSpecπ`. -/
@[simp, grind =]
lemma equalizerAffineSchemeOverπ_left {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    (equalizerAffineSchemeOverπ f g).left =
      (_root_.CategoryTheory.CommMon.equalizerSubalgebraPresheaf f.hom g.hom).relativeSpecπ :=
  rfl

/-- The canonical projection `equalizerAffineSchemeOverπ f g` coequalizes
`(relativeSpec X).map f.op` and `(relativeSpec X).map g.op` in `AffineSchemeOver X`. -/
lemma equalizerAffineSchemeOver_condition {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    (relativeSpec X).map f.op ≫ equalizerAffineSchemeOverπ f g =
      (relativeSpec X).map g.op ≫ equalizerAffineSchemeOverπ f g := by
  apply MorphismProperty.Over.Hom.ext
  exact _root_.CategoryTheory.CommMon.relativeSpecMap_equalizerSubalgebraPresheaf_relativeSpecπ
    f.hom g.hom

/-- The canonical cofork in `AffineSchemeOver X` exhibiting `equalizerAffineSchemeOver f g` as a
candidate coequalizer of `(relativeSpec X).map f.op` and `(relativeSpec X).map g.op`. -/
@[expose] def equalizerCofork {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    Cofork ((relativeSpec X).map f.op) ((relativeSpec X).map g.op) :=
  Cofork.ofπ (equalizerAffineSchemeOverπ f g) (equalizerAffineSchemeOver_condition f g)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.equalizerCofork`. -/
lemma equalizerCofork_def {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    equalizerCofork f g =
      Cofork.ofπ (equalizerAffineSchemeOverπ f g) (equalizerAffineSchemeOver_condition f g) :=
  rfl

/-- The cocone point of `equalizerCofork f g` is `equalizerAffineSchemeOver f g`. -/
@[simp, grind =]
lemma equalizerCofork_pt {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    (equalizerCofork f g).pt = equalizerAffineSchemeOver f g :=
  rfl

/-- The cofork projection of `equalizerCofork f g` is `equalizerAffineSchemeOverπ f g`. -/
@[simp, grind =]
lemma equalizerCofork_π {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    (equalizerCofork f g).π = equalizerAffineSchemeOverπ f g :=
  rfl

/-- The induced morphism `equalizerAffineSchemeOver f g ⟶ s.pt` in `AffineSchemeOver X` for any
cofork `s` coequalizing `(relativeSpec X).map f.op` and `(relativeSpec X).map g.op`. -/
@[expose] def equalizerCoforkLift {A B : QuasicoherentAlgebra X} (f g : A ⟶ B)
    (s : Cofork ((relativeSpec X).map f.op) ((relativeSpec X).map g.op)) :
    equalizerAffineSchemeOver f g ⟶ s.pt := by
  let V := s.pt
  let eV : (relativeSpec X).obj ((affineFunctions X).obj V) ≅ V :=
    (relativeSpecCounit X).app V
  let hV : (relativeSpec X).obj (op A) ⟶ (relativeSpec X).obj ((affineFunctions X).obj V) :=
    s.π ≫ eV.inv
  have hcoeq : _root_.CategoryTheory.CommMon.relativeSpecMap f.hom ≫ hV.left =
      _root_.CategoryTheory.CommMon.relativeSpecMap g.hom ≫ hV.left :=
    congrArg (fun u ↦ (u ≫ eV.inv).left) s.condition
  let k := ((PaperLib.CategoryTheory.CommMon.existsUnique_equalizerRelativeSpec_comp_iff f.hom g.hom
    hV.left (MorphismProperty.Over.w hV)).mp hcoeq).exists.choose
  have hk := ((PaperLib.CategoryTheory.CommMon.existsUnique_equalizerRelativeSpec_comp_iff f.hom
    g.hom hV.left (MorphismProperty.Over.w hV)).mp hcoeq).exists.choose_spec
  exact (MorphismProperty.Over.homMk k hk.1 :
    equalizerAffineSchemeOver f g ⟶ (relativeSpec X).obj ((affineFunctions X).obj V)) ≫ eV.hom

/-- Precomposing `equalizerCoforkLift f g s` with `equalizerAffineSchemeOverπ f g` recovers
`s.π`. -/
@[reassoc (attr := simp)]
lemma equalizerAffineSchemeOverπ_lift {A B : QuasicoherentAlgebra X} (f g : A ⟶ B)
    (s : Cofork ((relativeSpec X).map f.op) ((relativeSpec X).map g.op)) :
    equalizerAffineSchemeOverπ f g ≫ equalizerCoforkLift f g s = s.π := by
  apply MorphismProperty.Over.Hom.ext
  let V := s.pt
  let eV : (relativeSpec X).obj ((affineFunctions X).obj V) ≅ V :=
    (relativeSpecCounit X).app V
  let hV : (relativeSpec X).obj (op A) ⟶ (relativeSpec X).obj ((affineFunctions X).obj V) :=
    s.π ≫ eV.inv
  have hcoeq : _root_.CategoryTheory.CommMon.relativeSpecMap f.hom ≫ hV.left =
      _root_.CategoryTheory.CommMon.relativeSpecMap g.hom ≫ hV.left :=
    congrArg (fun u ↦ (u ≫ eV.inv).left) s.condition
  let k := ((PaperLib.CategoryTheory.CommMon.existsUnique_equalizerRelativeSpec_comp_iff f.hom g.hom
    hV.left (MorphismProperty.Over.w hV)).mp hcoeq).exists.choose
  have hk := ((PaperLib.CategoryTheory.CommMon.existsUnique_equalizerRelativeSpec_comp_iff f.hom
    g.hom hV.left (MorphismProperty.Over.w hV)).mp hcoeq).exists.choose_spec
  change (_root_.CategoryTheory.CommMon.equalizerSubalgebraPresheaf f.hom g.hom).relativeSpecπ ≫
      (k ≫ eV.hom.left) = s.π.left
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [hk.2]
  change ((s.π ≫ eV.inv) ≫ eV.hom).left = s.π.left
  rw [Category.assoc, eV.inv_hom_id, Category.comp_id]

/-- Precomposing `equalizerCoforkLift f g s` with `(equalizerCofork f g).π` recovers `s.π`. -/
@[reassoc]
lemma equalizerCofork_π_lift {A B : QuasicoherentAlgebra X} (f g : A ⟶ B)
    (s : Cofork ((relativeSpec X).map f.op) ((relativeSpec X).map g.op)) :
    (equalizerCofork f g).π ≫ equalizerCoforkLift f g s = s.π :=
  equalizerAffineSchemeOverπ_lift f g s

/-- **Coequalizer theorem in `AffineSchemeOver X`.** For any parallel pair `f, g : A ⟶ B` in
`QuasicoherentAlgebra X`, `equalizerCofork f g` is a colimit cofork in `AffineSchemeOver X`. -/
@[expose] def equalizerCoforkIsColimit {A B : QuasicoherentAlgebra X} (f g : A ⟶ B) :
    IsColimit (equalizerCofork f g) :=
  Cofork.IsColimit.mk (equalizerCofork f g)
    (equalizerCoforkLift f g)
    (equalizerCofork_π_lift f g)
    (fun s m hm ↦ by
      apply MorphismProperty.Over.Hom.ext
      refine PaperLib.CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecπ_ext_of_isSeparated
        (_root_.CategoryTheory.CommMon.equalizerSubalgebraPresheaf f.hom g.hom)
        s.pt.hom
        ((MorphismProperty.Over.w m).trans
          (MorphismProperty.Over.w (equalizerCoforkLift f g s)).symm)
        (congrArg (·.left) (hm.trans (equalizerCofork_π_lift f g s).symm)))

/-- Every parallel pair in `AffineSchemeOver X` has a colimit. -/
private lemma hasColimit_parallelPair_affineSchemeOver {V₁ V₂ : AffineSchemeOver X}
    (u v : V₁ ⟶ V₂) : HasColimit (parallelPair u v) := by
  let A₂ := ((affineFunctions X).obj V₂).unop
  let A₁ := ((affineFunctions X).obj V₁).unop
  let f : A₂ ⟶ A₁ := ((affineFunctions X).map u).unop
  let g : A₂ ⟶ A₁ := ((affineFunctions X).map v).unop
  have hc : HasColimit (parallelPair ((relativeSpec X).map f.op) ((relativeSpec X).map g.op)) :=
    ⟨⟨⟨equalizerCofork f g, equalizerCoforkIsColimit f g⟩⟩⟩
  let e₁ : (relativeSpec X).obj (op A₁) ≅ V₁ := (relativeSpecCounit X).app V₁
  let e₂ : (relativeSpec X).obj (op A₂) ≅ V₂ := (relativeSpecCounit X).app V₂
  have hu : (relativeSpec X).map f.op ≫ e₂.hom = e₁.hom ≫ u :=
    (relativeSpecCounit X).hom.naturality u
  have hv : (relativeSpec X).map g.op ≫ e₂.hom = e₁.hom ≫ v :=
    (relativeSpecCounit X).hom.naturality v
  exact @hasColimit_of_iso _ _ _ _ _ _ hc (parallelPair.ext e₁ e₂ hu hv).symm

/-- The category `AffineSchemeOver X` of schemes affine over `X` has all coequalizers. -/
scoped instance AffineSchemeOver.instHasCoequalizers : HasCoequalizers (AffineSchemeOver X) :=
  @hasCoequalizers_of_hasColimit_parallelPair _ _ fun {_ _ u v} ↦
    hasColimit_parallelPair_affineSchemeOver u v

/-- The category `QuasicoherentAlgebra X` of quasi-coherent commutative `𝒪_X`-algebras has all
equalizers. -/
scoped instance QuasicoherentAlgebra.instHasEqualizers :
    HasEqualizers (QuasicoherentAlgebra X) := by
  let _ := AffineSchemeOver.instHasCoequalizers (X := X)
  let e : QuasicoherentAlgebra X ≌ (AffineSchemeOver X)ᵒᵖ :=
    (opOpEquivalence (QuasicoherentAlgebra X)).symm.trans (relativeSpecEquiv X).op
  exact Adjunction.hasLimitsOfShape_of_equivalence e.functor

end Coequalizers

end PaperLib.AlgebraicGeometry

/-! ### Non-vacuity and separating witnesses on nontrivial affine bases -/

namespace PaperLib.CategoryTheory.CommMon

section Witnesses

open scoped PaperLib.CategoryTheory.CommMon.SubalgebraPresheaf

private lemma nontrivial_spec_int : Nontrivial (Spec (.of ℤ)) := by
  have : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  let p₀ : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  let p₂ : PrimeSpectrum ℤ :=
    PrimeSpectrum.comap (Int.castRingHom (ZMod 2)) ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨p₀, p₂, fun h ↦ ?_⟩
  have h2 : (2 : ℤ) ∈ p₂.asIdeal := by
    change ((2 : ℤ) : ZMod 2) ∈ (⊥ : Ideal (ZMod 2))
    rw [Ideal.mem_bot]
    decide
  rw [← h] at h2
  exact absurd (Ideal.mem_bot.mp h2) (by decide)

/-- Over the nontrivial base `Spec (.of ℤ)`, the quotient map `ℤ ↠ ZMod 6` induces a morphism of
quasi-coherent `𝒪_{Spec ℤ}`-algebras whose `imageSubalgebraRelativeSpecι` is a proper
(non-isomorphism) closed immersion on a nontrivial relative spectrum (containing the distinct
primes lying over `(2)` and `(3)`). -/
theorem exists_nontrivial_not_isIso_imageSubalgebraRelativeSpecι :
    ∃ (A B : CommMon (Spec (.of ℤ)).Modules)
      (_ : A.X.IsQuasicoherent) (_ : B.X.IsQuasicoherent) (f : A ⟶ B),
      Nontrivial (Spec (.of ℤ)) ∧
        Nontrivial ((imageSubalgebraPresheaf f).relativeSpec) ∧
        ¬ IsIso (imageSubalgebraRelativeSpecι f) := by
  let X : Scheme.{0} := Spec (.of ℤ)
  let pX : X ⟶ X := 𝟙 X
  let q : Spec (.of (ZMod 6)) ⟶ X := Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 6)))
  let A : CommMon X.Modules := Scheme.Hom.pushforwardStructureAlgebra pX
  let B : CommMon X.Modules := Scheme.Hom.pushforwardStructureAlgebra q
  let f : A ⟶ B := Scheme.Hom.pushforwardStructureAlgebraMap q (Category.comp_id q)
  have hnat : CommMon.relativeSpecMap f ≫ Scheme.Hom.relativeSpecFunctionsToScheme pX =
      Scheme.Hom.relativeSpecFunctionsToScheme q ≫ q :=
    Scheme.Hom.relativeSpecFunctionsToScheme_naturality q (Category.comp_id q)
  refine ⟨A, B, inferInstance, inferInstance, f, nontrivial_spec_int, ?_, ?_⟩
  · have : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
    have : NoZeroDivisors (ZMod 3) := ⟨by decide⟩
    let φ₂ : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
    let φ₃ : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
    let q₂ : Spec (.of (ZMod 6)) := PrimeSpectrum.comap φ₂ ⟨⊥, Ideal.isPrime_bot⟩
    let q₃ : Spec (.of (ZMod 6)) := PrimeSpectrum.comap φ₃ ⟨⊥, Ideal.isPrime_bot⟩
    let g : Spec (.of (ZMod 6)) ⟶ (imageSubalgebraPresheaf f).relativeSpec :=
      (asIso (Scheme.Hom.relativeSpecFunctionsToScheme q)).inv ≫
        (imageSubalgebraPresheaf f).relativeSpecπ
    refine ⟨g q₂, g q₃, fun hEq ↦ ?_⟩
    have hcomp : g ≫ imageSubalgebraRelativeSpecι f ≫
        Scheme.Hom.relativeSpecFunctionsToScheme pX = q := by
      dsimp only [g]
      rw [Category.assoc, relativeSpecπ_imageSubalgebraRelativeSpecι_assoc, hnat,
        ← Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.id_comp]
    have hq : q q₂ = q q₃ := by
      simp only [← hcomp, Scheme.Hom.comp_apply, hEq]
    have h2mem : (2 : ℤ) ∈ (q q₂).asIdeal := by
      change φ₂ ((2 : ℤ) : ZMod 6) ∈ (⊥ : Ideal (ZMod 2))
      rw [Ideal.mem_bot]
      decide
    rw [hq] at h2mem
    change φ₃ ((2 : ℤ) : ZMod 6) ∈ (⊥ : Ideal (ZMod 3)) at h2mem
    exact absurd (Ideal.mem_bot.mp h2mem) (by decide)
  · intro hiso
    have hker_bot : (CommMon.relativeSpecMap f).ker = ⊥ := by
      rw [← ker_imageSubalgebraRelativeSpecι f]
      exact IsClosedImmersion.isIso_iff_ker_eq_bot.mp hiso
    have hdom_map : IsSchemeTheoreticallyDominant (CommMon.relativeSpecMap f) := ⟨hker_bot⟩
    have hdom_comp : IsSchemeTheoreticallyDominant
        (CommMon.relativeSpecMap f ≫ Scheme.Hom.relativeSpecFunctionsToScheme pX) := inferInstance
    rw [hnat] at hdom_comp
    have hdom_q : IsSchemeTheoreticallyDominant q :=
      IsSchemeTheoreticallyDominant.of_comp (Scheme.Hom.relativeSpecFunctionsToScheme q) q
    have hinj : Function.Injective (Int.castRingHom (ZMod 6)) :=
      (isSchemeTheoreticallyDominant_SpecMap_iff
        (CommRingCat.ofHom (Int.castRingHom (ZMod 6)))).mp hdom_q
    have h60 : ((6 : ℤ) : ZMod 6) = ((0 : ℤ) : ZMod 6) := by decide
    have h6 : (6 : ℤ) = 0 := hinj h60
    omega

/-- Over the nontrivial base `Spec (.of ℤ)`, the localization map `ℤ ↪ ℚ` induces an injective
morphism of quasi-coherent `𝒪_{Spec ℤ}`-algebras whose `imageSubalgebraRelativeSpecι` IS an
isomorphism onto the nontrivial relative spectrum (isomorphic to `Spec (.of ℤ)`) while its dominant
projection `relativeSpecπ` is NOT an isomorphism. -/
theorem exists_nontrivial_isIso_imageSubalgebraRelativeSpecι_not_isIso_π :
    ∃ (A B : CommMon (Spec (.of ℤ)).Modules)
      (_ : A.X.IsQuasicoherent) (_ : B.X.IsQuasicoherent) (f : A ⟶ B),
      Nontrivial (Spec (.of ℤ)) ∧
        Nontrivial ((imageSubalgebraPresheaf f).relativeSpec) ∧
        IsIso (imageSubalgebraRelativeSpecι f) ∧
        ¬ IsIso (imageSubalgebraPresheaf f).relativeSpecπ := by
  let X : Scheme.{0} := Spec (.of ℤ)
  let pX : X ⟶ X := 𝟙 X
  let q : Spec (.of ℚ) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))
  let A : CommMon X.Modules := Scheme.Hom.pushforwardStructureAlgebra pX
  let B : CommMon X.Modules := Scheme.Hom.pushforwardStructureAlgebra q
  let f : A ⟶ B := Scheme.Hom.pushforwardStructureAlgebraMap q (Category.comp_id q)
  have hnat : CommMon.relativeSpecMap f ≫ Scheme.Hom.relativeSpecFunctionsToScheme pX =
      Scheme.Hom.relativeSpecFunctionsToScheme q ≫ q :=
    Scheme.Hom.relativeSpecFunctionsToScheme_naturality q (Category.comp_id q)
  have hdom_q : IsSchemeTheoreticallyDominant q :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr (FaithfulSMul.algebraMap_injective ℤ ℚ)
  have hdom_rhs : IsSchemeTheoreticallyDominant
      (Scheme.Hom.relativeSpecFunctionsToScheme q ≫ q) := inferInstance
  rw [← hnat] at hdom_rhs
  have hdom_f : IsSchemeTheoreticallyDominant (CommMon.relativeSpecMap f) := by
    let eX := asIso (Scheme.Hom.relativeSpecFunctionsToScheme pX)
    have hdom_lhs : IsSchemeTheoreticallyDominant (CommMon.relativeSpecMap f ≫ eX.hom) := hdom_rhs
    have h1 : IsSchemeTheoreticallyDominant
        ((CommMon.relativeSpecMap f ≫ eX.hom) ≫ eX.inv) := inferInstance
    rwa [Category.assoc, eX.hom_inv_id, Category.comp_id] at h1
  have hiso_ι : IsIso (imageSubalgebraRelativeSpecι f) := by
    rw [IsClosedImmersion.isIso_iff_ker_eq_bot, ker_imageSubalgebraRelativeSpecι]
    exact hdom_f.ker_eq_bot
  refine ⟨A, B, inferInstance, inferInstance, f, nontrivial_spec_int, ?_, hiso_ι, ?_⟩
  · let e : (imageSubalgebraPresheaf f).relativeSpec ≅ X :=
      asIso (imageSubalgebraRelativeSpecι f) ≪≫
        asIso (Scheme.Hom.relativeSpecFunctionsToScheme pX)
    obtain ⟨x, y, hxy⟩ := nontrivial_spec_int
    refine ⟨e.inv x, e.inv y, fun h ↦ hxy ?_⟩
    have h' : (e.inv ≫ e.hom) x = (e.inv ≫ e.hom) y := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]
    rw [e.inv_hom_id] at h'
    exact h'
  · intro hiso_π
    have hiso_map : IsIso (CommMon.relativeSpecMap f) := by
      rw [← relativeSpecπ_imageSubalgebraRelativeSpecι f]
      exact IsIso.comp_isIso
    have hiso_rhs : IsIso (Scheme.Hom.relativeSpecFunctionsToScheme q ≫ q) := by
      rw [← hnat]
      exact IsIso.comp_isIso' hiso_map inferInstance
    have hiso_q : IsIso (Scheme.Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)).op) :=
      IsIso.of_isIso_comp_left (Scheme.Hom.relativeSpecFunctionsToScheme q) q
    have : IsIso (CommRingCat.ofHom (algebraMap ℤ ℚ)).op :=
      Spec.fullyFaithful.isIso_of_isIso_map (CommRingCat.ofHom (algebraMap ℤ ℚ)).op
    have : IsIso (CommRingCat.ofHom (algebraMap ℤ ℚ)) := isIso_of_op _
    have hbij : Function.Bijective (CommRingCat.ofHom (algebraMap ℤ ℚ)) :=
      ConcreteCategory.bijective_of_isIso _
    obtain ⟨z, hz⟩ := hbij.2 (1 / 2 : ℚ)
    have hz' : algebraMap ℤ ℚ z = 1 / 2 := hz
    have h2z : ((2 * z : ℤ) : ℚ) = 1 := by
      push_cast
      change 2 * algebraMap ℤ ℚ z = 1
      rw [hz']
      norm_num
    have h2z' : (2 * z : ℤ) = 1 := FaithfulSMul.algebraMap_injective ℤ ℚ (by simpa using h2z)
    omega

end Witnesses

end PaperLib.CategoryTheory.CommMon

end
