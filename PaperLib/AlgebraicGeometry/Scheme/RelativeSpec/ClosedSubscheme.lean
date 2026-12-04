module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.AlgebraicGeometry.RelativeSpec.Equivalence

import PaperLib.AlgebraicGeometry.GoodQueryLocally.ZariskiLocal
import PaperLib.AlgebraicGeometry.Scheme.RelativeSpec.MorphismProperties
import Mathlib.Data.ZMod.Basic

/-!
# Closed Immersions, Quotient Structure Algebras, and Closed Subschemes in Relative Spectra

Every closed immersion `i : Z ⟶ X` is an affine morphism, so `Z` is canonically recovered over `X`
as the relative spectrum `Spec_X(i_* 𝒪_Z)` of its pushforward structure algebra. This module links
quasi-coherent ideal sheaves `I : X.IdealSheafData` and closed subschemes of relative spectra
`Spec_X(A)` directly to sectionwise surjective morphisms of quasi-coherent `𝒪_X`-algebras.

Given `I : X.IdealSheafData` on an arbitrary scheme `X`, we package its associated closed subscheme
`I.subschemeι : I.subscheme ⟶ X` as `I.subschemeOver : AffineSchemeOver X` and define its quotient
quasi-coherent algebra `I.quotientAlgebra : QuasicoherentAlgebra X` via the coordinate-algebra
functor `affineFunctions X`, together with its canonical projection `I.toQuotientAlgebra` from the
initial `𝒪_X`-algebra `CommMon.trivial X.Modules`. Evaluating the counit of the relative-spectrum
anti-equivalence recovers `I.subscheme` canonically from `I.quotientAlgebra`, while over each
affine open `U ⊆ X` the section ring `Γ(I.quotientAlgebra.obj.X, U)` is canonically isomorphic as
a `Γ(X, U)`-algebra to `Γ(X, U) ⧸ I.ideal ⟨U, hU⟩`.

Using the closed-immersion and isomorphism criteria for `CommMon.relativeSpecMap` from
`PaperLib.AlgebraicGeometry.Scheme.RelativeSpec.MorphismProperties`, we establish the exact
contravariant bridge `I ≤ J ↔ Nonempty (I.quotientAlgebra ⟶ J.quotientAlgebra)` on
`X.IdealSheafData`, together with uniqueness and affine-open surjectivity of transition morphisms,
a concrete thickened closed-subscheme witness over the nontrivial base `Spec ℤ` from `(4) ⊂ (2)`
that is a first-order thickening and universal homeomorphism yet not an isomorphism, and a
nontrivial closed-subscheme witness `V((6)) = Spec (ℤ ⧸ (6)) ↪ Spec ℤ` carrying two distinct prime
points `(2)` and `(3)`.

## Main declarations

* `PaperLib.AlgebraicGeometry.Scheme.structureAlgebraSectionsAlgEquiv`: canonical `Γ(X, U)`-algebra
  isomorphism `Γ((CommMon.trivial X.Modules).X, U) ≃ₐ[Γ(X, U)] Γ(X, U)`.
* `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.subschemeOver`: the closed subscheme `V(I)`
  viewed in `AffineSchemeOver X`.
* `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.quotientAlgebra`: the quotient
  quasi-coherent algebra `𝒪_X / I := (ι_I)_* 𝒪_{V(I)}` in `QuasicoherentAlgebra X`.
* `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.toQuotientAlgebra`: the canonical
  `𝒪_X`-algebra projection `CommMon.trivial X.Modules ⟶ I.quotientAlgebra.obj`.
* `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.relativeSpecQuotientAlgebraIso`,
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.relativeSpecQuotientAlgebraOverIso`,
  `isClosedImmersion_relativeSpecToBase_quotientAlgebra`,
  and `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.ker_relativeSpecToBase_quotientAlgebra`:
  canonical recovery isomorphisms `Spec_X(𝒪_X / I) ≅ V(I)` as schemes and in
  `AffineSchemeOver X`, closed immersion property, and ideal-sheaf kernel identification.
* `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.surjective_algebraMap_quotientAlgebra`,
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.ker_algebraMap_quotientAlgebra`, and
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.quotientAlgebraSectionsAlgEquiv`:
  surjectivity, kernel identification, and explicit `Γ(X, U)`-algebra isomorphism
  `(Γ(X, U) ⧸ I.ideal ⟨U, hU⟩) ≃ₐ[Γ(X, U)] Γ(I.quotientAlgebra.obj.X, U)` on affine opens.
* `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.inclusionOver`,
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.quotientAlgebraHomOfLE`,
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.le_iff_nonempty_quotientAlgebra_hom`,
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.isIso_quotientAlgebraHomOfLE_iff`, and
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.nonempty_quotientAlgebra_iso_iff_eq`: unique
  functorial transition morphisms between quotient algebras and the exact contravariant order and
  isomorphism equivalences on `X.IdealSheafData`.
* `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.spanFourSpecInt`,
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.spanTwoSpecInt`,
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.quotientAlgebraHomSpanFourTwo`,
  `isFirstOrderThickening_relativeSpecMap_quotientAlgebraHomSpanFourTwo`,
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.spanSixSpecInt`,
  `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.nontrivial_subschemeOver_spanSixSpecInt`,
  `nontrivial_relativeSpec_quotientAlgebra_spanSixSpecInt`,
  and `PaperLib.AlgebraicGeometry.Scheme.IdealSheafData.spanSixSpecInt_spec`: concrete
  thickening and `[Nontrivial]` closed-subscheme witnesses over `Spec ℤ`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open Scheme.AffineZariskiSite TauCeti.AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry.Scheme

noncomputable section

/-- The sections over an open `U` of the initial `𝒪_X`-algebra `CommMon.trivial X.Modules` are
canonically isomorphic as a `Γ(X, U)`-algebra to `Γ(X, U)`. -/
@[expose]
def structureAlgebraSectionsAlgEquiv (X : Scheme.{u}) (U : X.Opens) :
    Γ((CommMon.trivial X.Modules).X, U) ≃ₐ[Γ(X, U)] Γ(X, U) :=
  (AlgEquiv.ofBijective (Algebra.ofId Γ(X, U) Γ((CommMon.trivial X.Modules).X, U))
    ⟨fun a b h ↦ (X.structureAlgebraSections_algebraMap U a).symm.trans
      (h.trans (X.structureAlgebraSections_algebraMap U b)),
      fun a ↦ ⟨a, X.structureAlgebraSections_algebraMap U a⟩⟩).symm

/-- Definitional unfolding of `structureAlgebraSectionsAlgEquiv`. -/
theorem structureAlgebraSectionsAlgEquiv_def (X : Scheme.{u}) (U : X.Opens) :
    structureAlgebraSectionsAlgEquiv X U =
      (AlgEquiv.ofBijective (Algebra.ofId Γ(X, U) Γ((CommMon.trivial X.Modules).X, U))
        ⟨fun a b h ↦ (X.structureAlgebraSections_algebraMap U a).symm.trans
          (h.trans (X.structureAlgebraSections_algebraMap U b)),
          fun a ↦ ⟨a, X.structureAlgebraSections_algebraMap U a⟩⟩).symm := by
  rfl

/-- `structureAlgebraSectionsAlgEquiv` evaluates to the identity on underlying sections. -/
@[simp, grind =]
theorem structureAlgebraSectionsAlgEquiv_apply (X : Scheme.{u}) (U : X.Opens)
    (x : Γ((CommMon.trivial X.Modules).X, U)) :
    structureAlgebraSectionsAlgEquiv X U x = x := by
  rw [structureAlgebraSectionsAlgEquiv_def]
  exact (AlgEquiv.symm_apply_eq _).mpr (X.structureAlgebraSections_algebraMap U x).symm

/-- The inverse of `structureAlgebraSectionsAlgEquiv` sends a regular function `r` to `r`
viewed as a section of `CommMon.trivial X.Modules`. -/
@[simp, grind =]
theorem structureAlgebraSectionsAlgEquiv_symm_apply (X : Scheme.{u}) (U : X.Opens)
    (r : Γ(X, U)) :
    (structureAlgebraSectionsAlgEquiv X U).symm r = r :=
  X.structureAlgebraSections_algebraMap U r

end

namespace IdealSheafData

noncomputable section QuotientAlgebra

variable {X : Scheme.{u}}

/-! ### Definition of the quotient quasi-coherent algebra -/

/-- The closed subscheme `V(I)` cut out by an ideal sheaf `I` on `X`, packaged as an affine scheme
over `X` via its closed immersion `I.subschemeι : I.subscheme ⟶ X`. -/
@[expose]
def subschemeOver (I : X.IdealSheafData) : AffineSchemeOver X :=
  MorphismProperty.Over.mk ⊤ I.subschemeι (inferInstance : IsAffineHom I.subschemeι)

/-- Definitional unfolding of `IdealSheafData.subschemeOver`. -/
theorem subschemeOver_def (I : X.IdealSheafData) :
    subschemeOver I =
      MorphismProperty.Over.mk ⊤ I.subschemeι (inferInstance : IsAffineHom I.subschemeι) :=
  rfl

/-- The underlying scheme of `subschemeOver I` is `I.subscheme`. -/
@[simp, grind =]
theorem subschemeOver_left (I : X.IdealSheafData) :
    (subschemeOver I).left = I.subscheme :=
  rfl

/-- The structure morphism of `subschemeOver I` is `I.subschemeι`. -/
@[simp, grind =]
theorem subschemeOver_hom (I : X.IdealSheafData) :
    (subschemeOver I).hom = I.subschemeι :=
  rfl

/-- The quotient quasi-coherent `𝒪_X`-algebra `𝒪_X / I := (ι_I)_* 𝒪_{V(I)}` associated to an
ideal sheaf `I` on `X`, obtained by applying the coordinate-algebra functor `affineFunctions X` to
`subschemeOver I`. -/
@[expose]
def quotientAlgebra (I : X.IdealSheafData) : QuasicoherentAlgebra X :=
  ((affineFunctions X).obj (subschemeOver I)).unop

/-- Definitional unfolding of `IdealSheafData.quotientAlgebra`. -/
theorem quotientAlgebra_def (I : X.IdealSheafData) :
    quotientAlgebra I = ((affineFunctions X).obj (subschemeOver I)).unop :=
  rfl

/-- The underlying `𝒪_X`-algebra object of `quotientAlgebra I` is the pushforward structure
algebra `I.subschemeι.pushforwardStructureAlgebra`. -/
-- Not `@[simp]` so `(quotientAlgebra I).obj` stays intact in quotient-algebra simp lemmas.
@[grind =]
theorem quotientAlgebra_obj (I : X.IdealSheafData) :
    (quotientAlgebra I).obj = I.subschemeι.pushforwardStructureAlgebra :=
  rfl

/-- Evaluating `affineFunctions X` at `subschemeOver I` produces `op (quotientAlgebra I)`. -/
@[simp, grind =]
theorem affineFunctions_subschemeOver (I : X.IdealSheafData) :
    (affineFunctions X).obj (subschemeOver I) = op (quotientAlgebra I) :=
  rfl

/-- The canonical quotient `𝒪_X`-algebra projection `𝒪_X ⟶ 𝒪_X / I`, realized as the unique
morphism from the initial `𝒪_X`-algebra `CommMon.trivial X.Modules` to `(quotientAlgebra I).obj`. -/
@[expose]
def toQuotientAlgebra (I : X.IdealSheafData) :
    CommMon.trivial X.Modules ⟶ (quotientAlgebra I).obj :=
  default

/-- Definitional unfolding of `IdealSheafData.toQuotientAlgebra`. -/
theorem toQuotientAlgebra_def (I : X.IdealSheafData) :
    toQuotientAlgebra I = default := by
  rfl

/-- Any morphism of `𝒪_X`-algebras from `CommMon.trivial X.Modules` into `(quotientAlgebra I).obj`
coincides with `toQuotientAlgebra I`. -/
theorem eq_toQuotientAlgebra (I : X.IdealSheafData)
    (f : CommMon.trivial X.Modules ⟶ (quotientAlgebra I).obj) :
    f = toQuotientAlgebra I :=
  Subsingleton.elim f (toQuotientAlgebra I)

/-- On sections over any open `U`, `toQuotientAlgebra I` acts by the `Γ(X, U)`-algebra structure
map into `Γ((quotientAlgebra I).obj.X, U)`. -/
theorem sectionsAlgHom_toQuotientAlgebra_apply (I : X.IdealSheafData) (U : X.Opens)
    (r : Γ(X, U)) :
    CommMon.sectionsAlgHom (toQuotientAlgebra I) U r =
      algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U) r := by
  have h := (CommMon.sectionsAlgHom (toQuotientAlgebra I) U).commutes r
  rwa [X.structureAlgebraSections_algebraMap U r] at h

/-- On module sections over `U`, `toQuotientAlgebra I` acts by `algebraMap`. -/
@[simp, grind =]
theorem toQuotientAlgebra_hom_app (I : X.IdealSheafData) (U : X.Opens) (r : Γ(X, U)) :
    (toQuotientAlgebra I).hom.hom.app U r =
      algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U) r :=
  (CommMon.sectionsAlgHom_apply (toQuotientAlgebra I) U r).symm.trans
    (sectionsAlgHom_toQuotientAlgebra_apply I U r)

/-- Up to the canonical identification `structureAlgebraSectionsAlgEquiv X U` of the sections of
`CommMon.trivial X.Modules` with `Γ(X, U)`, the section algebra map of `toQuotientAlgebra I` is
`Algebra.ofId Γ(X, U) Γ((quotientAlgebra I).obj.X, U)`. -/
@[simp, grind =]
theorem sectionsAlgHom_toQuotientAlgebra (I : X.IdealSheafData) (U : X.Opens) :
    CommMon.sectionsAlgHom (toQuotientAlgebra I) U =
      (Algebra.ofId Γ(X, U) Γ((quotientAlgebra I).obj.X, U)).comp
        (structureAlgebraSectionsAlgEquiv X U).toAlgHom := by
  apply AlgHom.ext
  intro r
  exact (sectionsAlgHom_toQuotientAlgebra_apply I U r).trans
    (congrArg (algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U))
      (structureAlgebraSectionsAlgEquiv_apply X U r).symm)

/-- Precomposing `CommMon.sectionsAlgHom (toQuotientAlgebra I) U` with the inverse of
`structureAlgebraSectionsAlgEquiv X U` gives `Algebra.ofId`. -/
theorem sectionsAlgHom_toQuotientAlgebra_comp_symm (I : X.IdealSheafData) (U : X.Opens) :
    (CommMon.sectionsAlgHom (toQuotientAlgebra I) U).comp
        (structureAlgebraSectionsAlgEquiv X U).symm.toAlgHom =
      Algebra.ofId Γ(X, U) Γ((quotientAlgebra I).obj.X, U) := by
  apply AlgHom.ext
  intro r
  exact (sectionsAlgHom_toQuotientAlgebra_apply I U
    ((structureAlgebraSectionsAlgEquiv X U).symm r)).trans
    (congrArg (algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U))
      (structureAlgebraSectionsAlgEquiv_symm_apply X U r))

/-! ### Part (a): Recovery of `V(I)` and sectionwise quotient presentation -/

/-- The canonical isomorphism `Spec_X(𝒪_X / I) ≅ V(I)` recovering the closed subscheme cut out by
`I` from its quotient quasi-coherent algebra. -/
@[expose]
def relativeSpecQuotientAlgebraIso (I : X.IdealSheafData) :
    (quotientAlgebra I).obj.relativeSpec ≅ I.subscheme :=
  I.subschemeι.relativeSpecFunctionsIso

/-- Definitional unfolding of `IdealSheafData.relativeSpecQuotientAlgebraIso`. -/
theorem relativeSpecQuotientAlgebraIso_def (I : X.IdealSheafData) :
    relativeSpecQuotientAlgebraIso I = I.subschemeι.relativeSpecFunctionsIso := by
  rfl

/-- The forward morphism of `relativeSpecQuotientAlgebraIso I` is
`I.subschemeι.relativeSpecFunctionsToScheme`. -/
-- Not `@[simp]` so `(relativeSpecQuotientAlgebraIso I).hom` stays intact in simp lemmas.
@[grind =]
theorem relativeSpecQuotientAlgebraIso_hom (I : X.IdealSheafData) :
    (relativeSpecQuotientAlgebraIso I).hom = I.subschemeι.relativeSpecFunctionsToScheme := by
  rw [relativeSpecQuotientAlgebraIso_def]
  exact I.subschemeι.relativeSpecFunctionsIso_hom

/-- The inverse morphism of `relativeSpecQuotientAlgebraIso I` is the categorical inverse of
`I.subschemeι.relativeSpecFunctionsToScheme`. -/
-- Not `@[simp]` so `(relativeSpecQuotientAlgebraIso I).inv` stays intact in simp lemmas.
@[grind =]
theorem relativeSpecQuotientAlgebraIso_inv (I : X.IdealSheafData) :
    (relativeSpecQuotientAlgebraIso I).inv = inv I.subschemeι.relativeSpecFunctionsToScheme := by
  rw [relativeSpecQuotientAlgebraIso_def]
  exact I.subschemeι.relativeSpecFunctionsIso_inv

/-- The canonical recovery isomorphism `Spec_X(𝒪_X / I) ≅ V(I)` intertwines the relative-spectrum
structure morphism with the closed immersion `I.subschemeι`. -/
@[reassoc (attr := simp)]
theorem relativeSpecQuotientAlgebraIso_hom_subschemeι (I : X.IdealSheafData) :
    (relativeSpecQuotientAlgebraIso I).hom ≫ I.subschemeι =
      (quotientAlgebra I).obj.relativeSpecToBase := by
  rw [relativeSpecQuotientAlgebraIso_hom]
  exact I.subschemeι.relativeSpecFunctionsToScheme_comp

/-- The inverse of `relativeSpecQuotientAlgebraIso I` intertwines the closed immersion
`I.subschemeι` with `(quotientAlgebra I).obj.relativeSpecToBase`. -/
@[reassoc (attr := simp)]
theorem relativeSpecQuotientAlgebraIso_inv_relativeSpecToBase (I : X.IdealSheafData) :
    (relativeSpecQuotientAlgebraIso I).inv ≫ (quotientAlgebra I).obj.relativeSpecToBase =
      I.subschemeι := by
  rw [← relativeSpecQuotientAlgebraIso_hom_subschemeι, Iso.inv_hom_id_assoc]

/-- The canonical isomorphism `(relativeSpec X).obj (op (quotientAlgebra I)) ≅ subschemeOver I` in
`AffineSchemeOver X` furnished by the counit of the relative-spectrum equivalence. -/
@[expose]
def relativeSpecQuotientAlgebraOverIso (I : X.IdealSheafData) :
    (TauCeti.AlgebraicGeometry.relativeSpec X).obj (op (quotientAlgebra I)) ≅
      subschemeOver I :=
  (relativeSpecCounit X).app (subschemeOver I)

/-- Definitional unfolding of `IdealSheafData.relativeSpecQuotientAlgebraOverIso`. -/
theorem relativeSpecQuotientAlgebraOverIso_def (I : X.IdealSheafData) :
    relativeSpecQuotientAlgebraOverIso I = (relativeSpecCounit X).app (subschemeOver I) := by
  rfl

/-- On underlying schemes, the forward morphism of `relativeSpecQuotientAlgebraOverIso I` is
`(relativeSpecQuotientAlgebraIso I).hom`. -/
@[simp, grind =]
theorem relativeSpecQuotientAlgebraOverIso_hom_left (I : X.IdealSheafData) :
    (relativeSpecQuotientAlgebraOverIso I).hom.left =
      (relativeSpecQuotientAlgebraIso I).hom := by
  rw [relativeSpecQuotientAlgebraOverIso_def]
  exact (relativeSpecCounit_hom_app_left (subschemeOver I)).trans
    (relativeSpecQuotientAlgebraIso_hom I).symm

/-- On underlying schemes, the inverse morphism of `relativeSpecQuotientAlgebraOverIso I` is
`(relativeSpecQuotientAlgebraIso I).inv`. -/
@[simp, grind =]
theorem relativeSpecQuotientAlgebraOverIso_inv_left (I : X.IdealSheafData) :
    (relativeSpecQuotientAlgebraOverIso I).inv.left =
      (relativeSpecQuotientAlgebraIso I).inv := by
  rw [relativeSpecQuotientAlgebraOverIso_def]
  exact (relativeSpecCounit_inv_app_left (subschemeOver I)).trans
    (relativeSpecQuotientAlgebraIso_inv I).symm

/-- The structure morphism `Spec_X(𝒪_X / I) ⟶ X` of the quotient algebra of an ideal sheaf is a
closed immersion. -/
instance isClosedImmersion_relativeSpecToBase_quotientAlgebra (I : X.IdealSheafData) :
    IsClosedImmersion (quotientAlgebra I).obj.relativeSpecToBase := by
  rw [← relativeSpecQuotientAlgebraIso_hom_subschemeι]
  infer_instance

/-- The ideal sheaf kernel of `Spec_X(𝒪_X / I) ⟶ X` recovers `I`. -/
@[simp, grind =]
theorem ker_relativeSpecToBase_quotientAlgebra (I : X.IdealSheafData) :
    (quotientAlgebra I).obj.relativeSpecToBase.ker = I := by
  rw [← relativeSpecQuotientAlgebraIso_hom_subschemeι,
    _root_.AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso, I.ker_subschemeι]

/-- Over every affine open `U` of `X`, the structure map
`Γ(X, U) →+* Γ((quotientAlgebra I).obj.X, U)` is surjective. -/
theorem surjective_algebraMap_quotientAlgebra (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.Surjective (algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U)) := by
  intro x
  obtain ⟨r, hr⟩ := I.subschemeι_app_surjective ⟨U, hU⟩
    (I.subschemeι.pushforwardStructureAlgebraSectionsRingEquiv U x)
  refine ⟨r, (I.subschemeι.pushforwardStructureAlgebraSectionsRingEquiv U).injective ?_⟩
  exact (I.subschemeι.pushforwardStructureAlgebraSectionsRingEquiv_apply U _).trans
    ((I.subschemeι.pushforwardStructureAlgebra_algebraMap U r).trans hr)

/-- Over any open `U` of `X`, the kernel of `algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U)`
is the ideal of sections `I.sections U`. -/
theorem ker_algebraMap_quotientAlgebra_eq_sections (I : X.IdealSheafData) (U : X.Opens) :
    RingHom.ker (algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U)) = I.sections U := by
  ext r
  rw [RingHom.mem_ker, I.mem_sections_iff]
  let e := I.subschemeι.pushforwardStructureAlgebraSectionsRingEquiv U
  have he : e (algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U) r) = I.subschemeι.app U r :=
    (I.subschemeι.pushforwardStructureAlgebraSectionsRingEquiv_apply U _).trans
      (I.subschemeι.pushforwardStructureAlgebra_algebraMap U r)
  exact ⟨fun h ↦ he.symm.trans ((congrArg e h).trans (map_zero e)),
    fun h ↦ e.injective (he.trans (h.trans (map_zero e).symm))⟩

/-- Over every affine open `U` of `X`, the kernel of the structure map
`algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U)` is `I.ideal ⟨U, hU⟩`. -/
theorem ker_algebraMap_quotientAlgebra (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    RingHom.ker (algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U)) = I.ideal ⟨U, hU⟩ := by
  rw [ker_algebraMap_quotientAlgebra_eq_sections I U, I.sections_eq_ideal ⟨U, hU⟩]

/-- Over every affine open `U` of `X`, the quotient `Γ(X, U) ⧸ I.ideal ⟨U, hU⟩` is canonically
isomorphic as a `Γ(X, U)`-algebra to `Γ((quotientAlgebra I).obj.X, U)`. -/
@[expose]
def quotientAlgebraSectionsAlgEquiv (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    (Γ(X, U) ⧸ I.ideal ⟨U, hU⟩) ≃ₐ[Γ(X, U)] Γ((quotientAlgebra I).obj.X, U) :=
  have hker : ∀ r ∈ I.ideal ⟨U, hU⟩,
      Algebra.ofId Γ(X, U) Γ((quotientAlgebra I).obj.X, U) r = 0 := fun r hr ↦ by
    change algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U) r = 0
    exact RingHom.mem_ker.mp ((ker_algebraMap_quotientAlgebra I hU).symm ▸ hr)
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (I.ideal ⟨U, hU⟩)
      (Algebra.ofId Γ(X, U) Γ((quotientAlgebra I).obj.X, U)) hker)
    ⟨RingHom.lift_injective_of_ker_le_ideal (I.ideal ⟨U, hU⟩) hker
        (ker_algebraMap_quotientAlgebra I hU).le,
      fun y ↦ by
        obtain ⟨r, rfl⟩ := surjective_algebraMap_quotientAlgebra I hU y
        exact ⟨Ideal.Quotient.mk (I.ideal ⟨U, hU⟩) r, rfl⟩⟩

/-- As a `Γ(X, U)`-algebra homomorphism, `quotientAlgebraSectionsAlgEquiv I hU` is induced by
`Ideal.Quotient.liftₐ` applied to `Algebra.ofId`. -/
theorem quotientAlgebraSectionsAlgEquiv_def (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    (quotientAlgebraSectionsAlgEquiv I hU).toAlgHom =
      Ideal.Quotient.liftₐ (I.ideal ⟨U, hU⟩)
        (Algebra.ofId Γ(X, U) Γ((quotientAlgebra I).obj.X, U))
        (fun _ hr ↦ RingHom.mem_ker.mp ((ker_algebraMap_quotientAlgebra I hU).symm ▸ hr)) := by
  rfl

/-- `quotientAlgebraSectionsAlgEquiv I hU` sends the residue class of `r ∈ Γ(X, U)` to
`algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U) r`. -/
@[simp, grind =]
theorem quotientAlgebraSectionsAlgEquiv_mk (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (r : Γ(X, U)) :
    quotientAlgebraSectionsAlgEquiv I hU (Ideal.Quotient.mk (I.ideal ⟨U, hU⟩) r) =
      algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U) r := by
  rfl

/-- The inverse of `quotientAlgebraSectionsAlgEquiv I hU` sends `algebraMap _ _ r` back to the
residue class `Ideal.Quotient.mk (I.ideal ⟨U, hU⟩) r`. -/
-- `simp` already proves this via `AlgEquiv.commutes` and `Ideal.Quotient.algebraMap_eq`.
@[grind =]
theorem quotientAlgebraSectionsAlgEquiv_symm_algebraMap (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (r : Γ(X, U)) :
    (quotientAlgebraSectionsAlgEquiv I hU).symm
        (algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U) r) =
      Ideal.Quotient.mk (I.ideal ⟨U, hU⟩) r := by
  rw [← quotientAlgebraSectionsAlgEquiv_mk I hU r, AlgEquiv.symm_apply_apply]

end QuotientAlgebra

end IdealSheafData

end PaperLib.AlgebraicGeometry.Scheme

/-! ### Part (c): Order-reversing lattice bridge and thickened separation witness over `Spec ℤ` -/

namespace PaperLib.AlgebraicGeometry.Scheme.IdealSheafData

open _root_.AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section SubschemeBridge

variable {X : _root_.AlgebraicGeometry.Scheme.{u}}

/-- For ideal sheaves `I ≤ J` on `X`, the closed-subscheme inclusion `V(J) ⟶ V(I)` packaged as a
morphism `subschemeOver J ⟶ subschemeOver I` in `AffineSchemeOver X`. -/
@[expose]
def inclusionOver {I J : X.IdealSheafData} (h : I ≤ J) :
    subschemeOver J ⟶ subschemeOver I :=
  MorphismProperty.Over.homMk (inclusion h) (inclusion_subschemeι h)

/-- Definitional unfolding of `IdealSheafData.inclusionOver`. -/
theorem inclusionOver_def {I J : X.IdealSheafData} (h : I ≤ J) :
    inclusionOver h = MorphismProperty.Over.homMk (inclusion h) (inclusion_subschemeι h) := by
  rfl

/-- On underlying schemes, `inclusionOver h` is `inclusion h`. -/
@[simp, grind =]
theorem inclusionOver_left {I J : X.IdealSheafData} (h : I ≤ J) :
    (inclusionOver h).left = inclusion h := by
  rfl

/-- Because `I.subschemeι : V(I) ⟶ X` is a monomorphism, there is at most one morphism
`subschemeOver J ⟶ subschemeOver I` over `X`. -/
instance subsingleton_subschemeOver_hom (I J : X.IdealSheafData) :
    Subsingleton (subschemeOver J ⟶ subschemeOver I) where
  allEq f g := by
    apply MorphismProperty.Over.Hom.ext
    exact (cancel_mono I.subschemeι).mp
      ((MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm)

/-- Reflexivity `I ≤ I` induces the identity morphism on `subschemeOver I`. -/
@[simp, grind =]
theorem inclusionOver_refl (I : X.IdealSheafData) :
    inclusionOver (le_refl I) = 𝟙 (subschemeOver I) :=
  Subsingleton.elim _ _

/-- Composition of `inclusionOver` morphisms matches transitivity of `≤`. -/
@[reassoc (attr := simp)]
theorem inclusionOver_trans {I J K : X.IdealSheafData} (hIJ : I ≤ J) (hJK : J ≤ K) :
    inclusionOver hJK ≫ inclusionOver hIJ = inclusionOver (hIJ.trans hJK) :=
  Subsingleton.elim _ _

/-- For ideal sheaves `I ≤ J` on `X`, the canonical transition morphism
`quotientAlgebra I ⟶ quotientAlgebra J` in `QuasicoherentAlgebra X` induced by the
closed-subscheme inclusion `V(J) ⟶ V(I)` over `X` via `affineFunctions X`. -/
@[expose]
def quotientAlgebraHomOfLE {I J : X.IdealSheafData} (h : I ≤ J) :
    quotientAlgebra I ⟶ quotientAlgebra J :=
  ((affineFunctions X).map (inclusionOver h)).unop

/-- Definitional unfolding of `IdealSheafData.quotientAlgebraHomOfLE`. -/
theorem quotientAlgebraHomOfLE_def {I J : X.IdealSheafData} (h : I ≤ J) :
    quotientAlgebraHomOfLE h = ((affineFunctions X).map (inclusionOver h)).unop := by
  rfl

/-- Underlying `CommMon X.Modules` morphism of `quotientAlgebraHomOfLE h`. -/
-- Not `@[simp]` so `(quotientAlgebraHomOfLE h).hom` stays intact in downstream simp lemmas.
@[grind =]
theorem quotientAlgebraHomOfLE_hom {I J : X.IdealSheafData} (h : I ≤ J) :
    (quotientAlgebraHomOfLE h).hom =
      _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap
        (inclusion h) (inclusion_subschemeι h) :=
  rfl

/-- Between quotient algebras of ideal sheaves, at most one morphism of quasi-coherent
`𝒪_X`-algebras exists, since `subschemeOver J ⟶ subschemeOver I` is subsingleton and
`affineFunctions X` is fully faithful. -/
instance subsingleton_quotientAlgebra_hom (I J : X.IdealSheafData) :
    Subsingleton (quotientAlgebra I ⟶ quotientAlgebra J) where
  allEq f g := by
    apply Quiver.Hom.op_inj
    obtain ⟨f', hf'⟩ := (affineFunctions X).map_surjective f.op
    obtain ⟨g', hg'⟩ := (affineFunctions X).map_surjective g.op
    rw [← hf', ← hg', Subsingleton.elim f' g']

/-- Any morphism `quotientAlgebra I ⟶ quotientAlgebra J` when `I ≤ J` equals
`quotientAlgebraHomOfLE h`. -/
theorem eq_quotientAlgebraHomOfLE {I J : X.IdealSheafData} (h : I ≤ J)
    (ψ : quotientAlgebra I ⟶ quotientAlgebra J) :
    ψ = quotientAlgebraHomOfLE h :=
  Subsingleton.elim ψ (quotientAlgebraHomOfLE h)

/-- Reflexivity `I ≤ I` induces the identity morphism on `quotientAlgebra I`. -/
@[simp, grind =]
theorem quotientAlgebraHomOfLE_refl (I : X.IdealSheafData) :
    quotientAlgebraHomOfLE (le_refl I) = 𝟙 (quotientAlgebra I) :=
  Subsingleton.elim _ _

/-- Functoriality of `quotientAlgebraHomOfLE` with respect to transitivity `I ≤ J ≤ K`. -/
@[reassoc (attr := simp)]
theorem quotientAlgebraHomOfLE_trans {I J K : X.IdealSheafData} (hIJ : I ≤ J) (hJK : J ≤ K) :
    quotientAlgebraHomOfLE hIJ ≫ quotientAlgebraHomOfLE hJK =
      quotientAlgebraHomOfLE (hIJ.trans hJK) :=
  Subsingleton.elim _ _

/-- `quotientAlgebraHomOfLE h` commutes with the canonical projections from `CommMon.trivial`. -/
@[reassoc (attr := simp)]
theorem toQuotientAlgebra_quotientAlgebraHomOfLE {I J : X.IdealSheafData} (h : I ≤ J) :
    toQuotientAlgebra I ≫ (quotientAlgebraHomOfLE h).hom = toQuotientAlgebra J :=
  Subsingleton.elim _ _

/-- Under `CommMon.relativeSpecMap`, the transition morphism `quotientAlgebraHomOfLE h` corresponds
via `relativeSpecQuotientAlgebraIso` to `inclusion h : V(J) ⟶ V(I)`. -/
@[reassoc (attr := simp)]
theorem relativeSpecMap_quotientAlgebraHomOfLE_hom {I J : X.IdealSheafData} (h : I ≤ J) :
    CommMon.relativeSpecMap (quotientAlgebraHomOfLE h).hom ≫
        (relativeSpecQuotientAlgebraIso I).hom =
      (relativeSpecQuotientAlgebraIso J).hom ≫ inclusion h := by
  rw [quotientAlgebraHomOfLE_hom, relativeSpecQuotientAlgebraIso_hom,
    relativeSpecQuotientAlgebraIso_hom]
  exact _root_.AlgebraicGeometry.Scheme.Hom.relativeSpecFunctionsToScheme_naturality
    (inclusion h) (inclusion_subschemeι h)

/-- Conjugated form of `relativeSpecMap_quotientAlgebraHomOfLE_hom` intertwining the inverse
recovery isomorphisms with `inclusion h`. -/
@[reassoc (attr := simp)]
theorem relativeSpecQuotientAlgebraIso_inv_relativeSpecMap_quotientAlgebraHomOfLE
    {I J : X.IdealSheafData} (h : I ≤ J) :
    (relativeSpecQuotientAlgebraIso J).inv ≫
        CommMon.relativeSpecMap (quotientAlgebraHomOfLE h).hom =
      inclusion h ≫ (relativeSpecQuotientAlgebraIso I).inv := by
  rw [← cancel_mono (relativeSpecQuotientAlgebraIso I).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, relativeSpecMap_quotientAlgebraHomOfLE_hom,
    Iso.inv_hom_id_assoc]

/-- Any morphism `ψ : quotientAlgebra I ⟶ quotientAlgebra J` induces a surjective homomorphism on
sections over every affine open `U` of `X`. -/
theorem surjective_sectionsAlgHom_of_quotientAlgebra_hom {I J : X.IdealSheafData}
    (ψ : quotientAlgebra I ⟶ quotientAlgebra J) {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (CommMon.sectionsAlgHom ψ.hom U) := by
  intro y
  obtain ⟨r, rfl⟩ := surjective_algebraMap_quotientAlgebra J hU y
  exact ⟨algebraMap Γ(X, U) Γ((quotientAlgebra I).obj.X, U) r,
    (CommMon.sectionsAlgHom ψ.hom U).commutes r⟩

/-- For `I ≤ J`, `quotientAlgebraHomOfLE h` is surjective on sections over every affine open `U`
of `X`. -/
theorem surjective_sectionsAlgHom_quotientAlgebraHomOfLE {I J : X.IdealSheafData} (h : I ≤ J)
    {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (CommMon.sectionsAlgHom (quotientAlgebraHomOfLE h).hom U) :=
  surjective_sectionsAlgHom_of_quotientAlgebra_hom (quotientAlgebraHomOfLE h) hU

/-- Every morphism `ψ : quotientAlgebra I ⟶ quotientAlgebra J` induces a closed immersion on
relative spectra. -/
instance isClosedImmersion_relativeSpecMap_of_quotientAlgebra_hom {I J : X.IdealSheafData}
    (ψ : quotientAlgebra I ⟶ quotientAlgebra J) :
    IsClosedImmersion (CommMon.relativeSpecMap ψ.hom) :=
  (PaperLib.CategoryTheory.CommMon.relativeSpecMap_isClosedImmersion_iff ψ.hom).mpr fun _ hU ↦
    surjective_sectionsAlgHom_of_quotientAlgebra_hom ψ hU

/-- Over an affine open `U` of `X`, `quotientAlgebraHomOfLE h` intertwines the quotient algebra
section equivalences `quotientAlgebraSectionsAlgEquiv` with `Ideal.Quotient.factor (h ⟨U, hU⟩)`. -/
theorem sectionsAlgHom_quotientAlgebraHomOfLE_quotientAlgebraSectionsAlgEquiv
    {I J : X.IdealSheafData} (h : I ≤ J) {U : X.Opens} (hU : IsAffineOpen U)
    (x : Γ(X, U) ⧸ I.ideal ⟨U, hU⟩) :
    CommMon.sectionsAlgHom (quotientAlgebraHomOfLE h).hom U
        (quotientAlgebraSectionsAlgEquiv I hU x) =
      quotientAlgebraSectionsAlgEquiv J hU (Ideal.Quotient.factor (h ⟨U, hU⟩) x) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientAlgebraSectionsAlgEquiv_mk I hU r, Ideal.Quotient.factor_mk,
    quotientAlgebraSectionsAlgEquiv_mk J hU r]
  exact (CommMon.sectionsAlgHom (quotientAlgebraHomOfLE h).hom U).commutes r

/-- **Contravariant correspondence between ideal sheaves and quotient structure algebras**:
for ideal sheaves `I, J` on `X`, one has `I ≤ J` (equivalently `V(J) ⊆ V(I)`) if and only if there
exists a morphism of quasi-coherent `𝒪_X`-algebras `quotientAlgebra I ⟶ quotientAlgebra J`. -/
theorem le_iff_nonempty_quotientAlgebra_hom {I J : X.IdealSheafData} :
    I ≤ J ↔ Nonempty (quotientAlgebra I ⟶ quotientAlgebra J) := by
  refine ⟨fun h ↦ ⟨quotientAlgebraHomOfLE h⟩, ?_⟩
  rintro ⟨ψ⟩
  rw [le_def]
  intro U r hr
  rw [← ker_algebraMap_quotientAlgebra J U.2, RingHom.mem_ker,
    ← (CommMon.sectionsAlgHom ψ.hom U.1).commutes r]
  have hr0 : algebraMap Γ(X, U.1) Γ((quotientAlgebra I).obj.X, U.1) r = 0 :=
    RingHom.mem_ker.mp ((ker_algebraMap_quotientAlgebra I U.2).symm ▸ hr)
  rw [hr0, map_zero]

/-- For `h : I ≤ J`, the transition morphism `quotientAlgebraHomOfLE h` is an isomorphism in
`QuasicoherentAlgebra X` if and only if `I = J`. -/
@[grind =]
theorem isIso_quotientAlgebraHomOfLE_iff {I J : X.IdealSheafData} (h : I ≤ J) :
    IsIso (quotientAlgebraHomOfLE h) ↔ I = J := by
  refine ⟨fun _ ↦ le_antisymm h
    (le_iff_nonempty_quotientAlgebra_hom.mpr ⟨inv (quotientAlgebraHomOfLE h)⟩), ?_⟩
  rintro rfl
  rw [quotientAlgebraHomOfLE_refl]
  infer_instance

/-- Two ideal sheaves `I, J` on `X` have isomorphic quotient structure algebras if and only if
`I = J`. -/
theorem nonempty_quotientAlgebra_iso_iff_eq {I J : X.IdealSheafData} :
    Nonempty (quotientAlgebra I ≅ quotientAlgebra J) ↔ I = J :=
  ⟨fun ⟨e⟩ ↦ le_antisymm (le_iff_nonempty_quotientAlgebra_hom.mpr ⟨e.hom⟩)
      (le_iff_nonempty_quotientAlgebra_hom.mpr ⟨e.inv⟩),
    fun h ↦ h ▸ ⟨Iso.refl (quotientAlgebra I)⟩⟩

end SubschemeBridge

/-! ### Concrete thickened closed-subscheme separation witness over `Spec ℤ` -/

noncomputable section SpecIntWitness

/-- The quasi-coherent ideal sheaf `(4) ⊆ 𝒪_{Spec ℤ}` cut out as the kernel of
`Spec(ℤ ⧸ (4)) ⟶ Spec ℤ`. -/
@[expose]
def spanFourSpecInt : (Spec (CommRingCat.of ℤ)).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(4 : ℤ)})))).ker

/-- Definitional unfolding of `IdealSheafData.spanFourSpecInt`. -/
theorem spanFourSpecInt_def :
    spanFourSpecInt =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(4 : ℤ)})))).ker := by
  rfl

/-- The quasi-coherent ideal sheaf `(2) ⊆ 𝒪_{Spec ℤ}` cut out as the kernel of
`Spec(ℤ ⧸ (2)) ⟶ Spec ℤ`. -/
@[expose]
def spanTwoSpecInt : (Spec (CommRingCat.of ℤ)).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})))).ker

/-- Definitional unfolding of `IdealSheafData.spanTwoSpecInt`. -/
theorem spanTwoSpecInt_def :
    spanTwoSpecInt =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})))).ker := by
  rfl

/-- On `Spec ℤ`, the ideal sheaf `(4)` is contained in `(2)`. -/
theorem spanFourSpecInt_le_spanTwoSpecInt : spanFourSpecInt ≤ spanTwoSpecInt := by
  rw [spanFourSpecInt_def, spanTwoSpecInt_def, _root_.AlgebraicGeometry.Scheme.Hom.ker_Spec_map,
    CommRingCat.hom_ofHom, Ideal.mk_ker, Ideal.ofIdealTop_le_ker_Spec_map_iff,
    CommRingCat.hom_ofHom, Ideal.mk_ker, Ideal.span_singleton_le_span_singleton]
  exact ⟨2, by ring⟩

/-- On `Spec ℤ`, the containment `(4) < (2)` of ideal sheaves is strict. -/
theorem spanFourSpecInt_lt_spanTwoSpecInt : spanFourSpecInt < spanTwoSpecInt := by
  refine lt_of_le_not_ge spanFourSpecInt_le_spanTwoSpecInt fun hge ↦ ?_
  rw [spanTwoSpecInt_def, spanFourSpecInt_def, _root_.AlgebraicGeometry.Scheme.Hom.ker_Spec_map,
    CommRingCat.hom_ofHom, Ideal.mk_ker, Ideal.ofIdealTop_le_ker_Spec_map_iff,
    CommRingCat.hom_ofHom, Ideal.mk_ker, Ideal.span_singleton_le_span_singleton] at hge
  obtain ⟨k, hk⟩ := hge
  omega

/-- On `Spec ℤ`, the square of the ideal sheaf `(2)` equals `(4)`. -/
theorem spanTwoSpecInt_sq_eq_spanFourSpecInt : spanTwoSpecInt ^ 2 = spanFourSpecInt := by
  rw [spanTwoSpecInt_def, spanFourSpecInt_def, _root_.AlgebraicGeometry.Scheme.Hom.ker_Spec_map,
    _root_.AlgebraicGeometry.Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom,
    CommRingCat.hom_ofHom, Ideal.mk_ker, Ideal.mk_ker, ← ofIdealTop_pow, ← Ideal.map_pow,
    Ideal.span_singleton_pow]
  norm_num

/-- The canonical surjective quotient-algebra transition morphism
`𝒪_{Spec ℤ}/(4) ⟶ 𝒪_{Spec ℤ}/(2)` induced by `(4) ≤ (2)`. -/
@[expose]
def quotientAlgebraHomSpanFourTwo :
    quotientAlgebra spanFourSpecInt ⟶ quotientAlgebra spanTwoSpecInt :=
  quotientAlgebraHomOfLE spanFourSpecInt_le_spanTwoSpecInt

/-- Definitional unfolding of `IdealSheafData.quotientAlgebraHomSpanFourTwo`. -/
theorem quotientAlgebraHomSpanFourTwo_def :
    quotientAlgebraHomSpanFourTwo = quotientAlgebraHomOfLE spanFourSpecInt_le_spanTwoSpecInt := by
  rfl

/-- The relative-spectrum morphism induced by `quotientAlgebraHomSpanFourTwo` is a closed
immersion. -/
theorem isClosedImmersion_relativeSpecMap_quotientAlgebraHomSpanFourTwo :
    IsClosedImmersion (CommMon.relativeSpecMap quotientAlgebraHomSpanFourTwo.hom) :=
  inferInstance

/-- The relative-spectrum morphism induced by `quotientAlgebraHomSpanFourTwo` is a first-order
thickening of schemes. -/
theorem isFirstOrderThickening_relativeSpecMap_quotientAlgebraHomSpanFourTwo :
    IsFirstOrderThickening (CommMon.relativeSpecMap quotientAlgebraHomSpanFourTwo.hom) := by
  have hincl : IsFirstOrderThickening (inclusion spanFourSpecInt_le_spanTwoSpecInt) :=
    (IsFirstOrderThickening.inclusion_iff spanFourSpecInt_le_spanTwoSpecInt).mpr
      spanTwoSpecInt_sq_eq_spanFourSpecInt.le
  have hfac : CommMon.relativeSpecMap quotientAlgebraHomSpanFourTwo.hom =
      (relativeSpecQuotientAlgebraIso spanTwoSpecInt).hom ≫
        inclusion spanFourSpecInt_le_spanTwoSpecInt ≫
          (relativeSpecQuotientAlgebraIso spanFourSpecInt).inv := by
    rw [quotientAlgebraHomSpanFourTwo_def, ← cancel_mono
      (relativeSpecQuotientAlgebraIso spanFourSpecInt).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, relativeSpecMap_quotientAlgebraHomOfLE_hom]
  rw [hfac]
  infer_instance

/-- The relative-spectrum morphism induced by `quotientAlgebraHomSpanFourTwo` is a universal
homeomorphism of schemes. -/
theorem isUniversalHomeomorphism_relativeSpecMap_quotientAlgebraHomSpanFourTwo :
    IsUniversalHomeomorphism (CommMon.relativeSpecMap quotientAlgebraHomSpanFourTwo.hom) := by
  let _ := isFirstOrderThickening_relativeSpecMap_quotientAlgebraHomSpanFourTwo
  infer_instance

/-- The relative-spectrum closed immersion induced by `quotientAlgebraHomSpanFourTwo` is bijective
on underlying points. -/
theorem bijective_base_relativeSpecMap_quotientAlgebraHomSpanFourTwo :
    Function.Bijective (CommMon.relativeSpecMap quotientAlgebraHomSpanFourTwo.hom).base := by
  let _ := isUniversalHomeomorphism_relativeSpecMap_quotientAlgebraHomSpanFourTwo
  exact (IsUniversalHomeomorphism.isHomeomorph
    (CommMon.relativeSpecMap quotientAlgebraHomSpanFourTwo.hom)).bijective

/-- The quotient-algebra morphism `𝒪_{Spec ℤ}/(4) ⟶ 𝒪_{Spec ℤ}/(2)` is not an isomorphism in
`QuasicoherentAlgebra (Spec ℤ)`. -/
theorem not_isIso_quotientAlgebraHomSpanFourTwo :
    ¬ IsIso quotientAlgebraHomSpanFourTwo := by
  rw [quotientAlgebraHomSpanFourTwo_def, isIso_quotientAlgebraHomOfLE_iff]
  exact spanFourSpecInt_lt_spanTwoSpecInt.ne

/-- The relative-spectrum morphism `Spec(ℤ ⧸ (2)) ⟶ Spec(ℤ ⧸ (4))` induced by
`quotientAlgebraHomSpanFourTwo` is not an isomorphism of schemes, despite being both a closed
immersion and a universal homeomorphism. -/
theorem not_isIso_relativeSpecMap_quotientAlgebraHomSpanFourTwo :
    ¬ IsIso (CommMon.relativeSpecMap quotientAlgebraHomSpanFourTwo.hom) := by
  rw [PaperLib.CategoryTheory.CommMon.relativeSpecMap_isIso_iff_isIso]
  intro h
  apply not_isIso_quotientAlgebraHomSpanFourTwo
  exact ⟨ObjectProperty.homMk (inv quotientAlgebraHomSpanFourTwo.hom),
    ObjectProperty.hom_ext _ (IsIso.hom_inv_id quotientAlgebraHomSpanFourTwo.hom),
    ObjectProperty.hom_ext _ (IsIso.inv_hom_id quotientAlgebraHomSpanFourTwo.hom)⟩

/-- The quasi-coherent ideal sheaf `(6) ⊆ 𝒪_{Spec ℤ}` cut out as the kernel of
`Spec(ℤ ⧸ (6)) ⟶ Spec ℤ`. -/
@[expose]
def spanSixSpecInt : (Spec (CommRingCat.of ℤ)).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(6 : ℤ)})))).ker

/-- Definitional unfolding of `IdealSheafData.spanSixSpecInt`. -/
theorem spanSixSpecInt_def :
    spanSixSpecInt =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(6 : ℤ)})))).ker := by
  rfl

/-- On `Spec ℤ`, the ideal sheaf `(6)` is strictly greater than `⊥ = (0)`. -/
theorem bot_lt_spanSixSpecInt : ⊥ < spanSixSpecInt := by
  refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_
  have hle : spanSixSpecInt ≤ (Spec.map (CommRingCat.ofHom (RingHom.id ℤ))).ker := by
    have hker_id : _root_.AlgebraicGeometry.Scheme.Hom.ker (𝟙 (Spec (CommRingCat.of ℤ))) = ⊥ :=
      IsClosedImmersion.isIso_iff_ker_eq_bot.mp inferInstance
    rw [hbot, CommRingCat.ofHom_id, Spec.map_id, hker_id]
  rw [spanSixSpecInt_def, _root_.AlgebraicGeometry.Scheme.Hom.ker_Spec_map,
    CommRingCat.hom_ofHom, Ideal.mk_ker, Ideal.ofIdealTop_le_ker_Spec_map_iff,
    CommRingCat.hom_ofHom] at hle
  have h6 : (6 : ℤ) ∈ RingHom.ker (RingHom.id ℤ) := hle (Ideal.subset_span rfl)
  rw [RingHom.mem_ker] at h6
  exact absurd h6 (by decide)

/-- The closed subscheme `V((6)) = Spec (ℤ ⧸ (6))` over `Spec ℤ` is `[Nontrivial]`, carrying the
two distinct prime points `(2)` and `(3)`. -/
theorem nontrivial_subschemeOver_spanSixSpecInt :
    Nontrivial (subschemeOver spanSixSpecInt).left := by
  have : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  have : NoZeroDivisors (ZMod 3) := ⟨by decide⟩
  let f : Spec (CommRingCat.of (ℤ ⧸ Ideal.span {(6 : ℤ)})) ⟶ Spec (CommRingCat.of ℤ) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(6 : ℤ)})))
  let φ₂ : ℤ ⧸ Ideal.span {(6 : ℤ)} →+* ZMod 2 :=
    Ideal.Quotient.lift (Ideal.span {(6 : ℤ)}) (Int.castRingHom (ZMod 2)) fun a ha ↦ by
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul]
      change ((6 : ℤ) : ZMod 2) * (k : ZMod 2) = 0
      rw [show ((6 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
  let φ₃ : ℤ ⧸ Ideal.span {(6 : ℤ)} →+* ZMod 3 :=
    Ideal.Quotient.lift (Ideal.span {(6 : ℤ)}) (Int.castRingHom (ZMod 3)) fun a ha ↦ by
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul]
      change ((6 : ℤ) : ZMod 3) * (k : ZMod 3) = 0
      rw [show ((6 : ℤ) : ZMod 3) = 0 by decide, zero_mul]
  let q₂ : Spec (CommRingCat.of (ℤ ⧸ Ideal.span {(6 : ℤ)})) :=
    PrimeSpectrum.comap φ₂ ⟨⊥, Ideal.isPrime_bot⟩
  let q₃ : Spec (CommRingCat.of (ℤ ⧸ Ideal.span {(6 : ℤ)})) :=
    PrimeSpectrum.comap φ₃ ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨f.toImage q₂, f.toImage q₃, fun hEq ↦ ?_⟩
  have hf : f q₂ = f q₃ := by
    have hcomp : f.toImage ≫ f.imageι = f := f.toImage_imageι
    have h1 := congrArg f.imageι hEq
    simpa only [← _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, hcomp] using h1
  have h2mem : (2 : ℤ) ∈ (f q₂).asIdeal := by
    change φ₂ (Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) 2) ∈ (⊥ : Ideal (ZMod 2))
    rw [Ideal.mem_bot]
    change ((2 : ℤ) : ZMod 2) = 0
    decide
  rw [hf] at h2mem
  change φ₃ (Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) 2) ∈ (⊥ : Ideal (ZMod 3)) at h2mem
  rw [Ideal.mem_bot] at h2mem
  exact absurd (show ((2 : ℤ) : ZMod 3) = 0 from h2mem) (by decide)

/-- The relative spectrum `Spec_{Spec ℤ}(𝒪_{Spec ℤ} / (6))` is `[Nontrivial]`. -/
theorem nontrivial_relativeSpec_quotientAlgebra_spanSixSpecInt :
    Nontrivial (quotientAlgebra spanSixSpecInt).obj.relativeSpec := by
  have hsub : Nontrivial spanSixSpecInt.subscheme := nontrivial_subschemeOver_spanSixSpecInt
  obtain ⟨x, y, hxy⟩ := hsub
  let e := relativeSpecQuotientAlgebraIso spanSixSpecInt
  refine ⟨e.inv x, e.inv y, fun h ↦ hxy ?_⟩
  have h' : (e.inv ≫ e.hom) x = (e.inv ≫ e.hom) y := by
    rw [_root_.AlgebraicGeometry.Scheme.Hom.comp_apply,
      _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, h]
  rw [e.inv_hom_id] at h'
  exact h'

/-- Concrete `[Nontrivial]` closed-subscheme witness over `Spec ℤ`: the base `Spec ℤ`, the closed
subscheme `V((6))` in `AffineSchemeOver (Spec ℤ)`, and the relative spectrum
`Spec_{Spec ℤ}(𝒪_{Spec ℤ} / (6))` are all nontrivial, and the structure morphism
`Spec_{Spec ℤ}(𝒪_{Spec ℤ} / (6)) ⟶ Spec ℤ` is a proper closed immersion (not an isomorphism). -/
theorem spanSixSpecInt_spec :
    Nontrivial (Spec (.of ℤ)) ∧
      Nontrivial (subschemeOver spanSixSpecInt).left ∧
      Nontrivial (quotientAlgebra spanSixSpecInt).obj.relativeSpec ∧
      IsClosedImmersion (quotientAlgebra spanSixSpecInt).obj.relativeSpecToBase ∧
      ¬ IsIso (quotientAlgebra spanSixSpecInt).obj.relativeSpecToBase := by
  refine ⟨_root_.AlgebraicGeometry.nontrivial_spec_int, nontrivial_subschemeOver_spanSixSpecInt,
    nontrivial_relativeSpec_quotientAlgebra_spanSixSpecInt, inferInstance, fun h ↦ ?_⟩
  have hker := IsClosedImmersion.isIso_iff_ker_eq_bot.mp h
  rw [ker_relativeSpecToBase_quotientAlgebra] at hker
  exact bot_lt_spanSixSpecInt.ne' hker

end SpecIntWitness

end PaperLib.AlgebraicGeometry.Scheme.IdealSheafData
