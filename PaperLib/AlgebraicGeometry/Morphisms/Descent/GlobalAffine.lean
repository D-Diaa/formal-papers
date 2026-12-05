module

public import PaperLib.AlgebraicGeometry.Descent.MorphismProperties
public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.Descent
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.Descent.Open

import PaperLib.AlgebraicGeometry.Scheme.RelativeSpec.Affinization
import TauCeti.AlgebraicGeometry.Descent.Fpqc
import TauCeti.AlgebraicGeometry.Descent.Gluing
import TauCeti.AlgebraicGeometry.Descent.OverBaseChange

/-!
# Global Effective Fpqc Descent of Affine and Finite Locally Free Morphisms

Proves Grothendieck's global effective fpqc descent theorem for affine morphisms over arbitrary base
schemes `S` along any surjective, flat, quasi-compact morphism `p : S' ⟶ S` (without affineness on
`S`, `S'`, or `p`), together with the open pullback-restriction comparison and specializations to
closed immersions, finite morphisms, finite locally free morphisms (with fiber rank preservation),
and relative affine morphisms over arbitrary base changes.

## Main declarations
- `AlgebraicGeometry.Descent.instUniversalEffectiveEpiOfFpqc`,
  `AlgebraicGeometry.Descent.existsUnique_over_hom_of_descentCategory_hom`,
  `AlgebraicGeometry.Descent.isIso_comparison_map_iff`:
  scoped universal effective epimorphism instance for fpqc morphisms and full faithfulness of
  `PaperLib.CategoryTheory.DescentCategory.comparison` via
  `DescentCategory.fullyFaithfulComparison`.
- `AlgebraicGeometry.Descent.openPullbackIso`, `AlgebraicGeometry.Descent.openArrowIso`,
  `DescentDatum.pullbackOpen`, `DescentDatum.restrictOpen`,
  `DescentDatum.pullbackOpenHomRestrictOpen`,
  `AlgebraicGeometry.Descent.pullbackOpenFunctor`,
  `AlgebraicGeometry.Descent.restrictOpenFunctor`,
  `AlgebraicGeometry.Descent.pullbackOpenNatIsoRestrictOpen`,
  `DescentDatum.restrictHomOfPullbackAlong`:
  open pullback vs. open restriction comparison and affine-chart bridge.
- `DescentDatum.exists_isAffineHom_baseChange_hom_isIso`,
  `AlgebraicGeometry.Descent.AffineOver`, `DescentDatum.descendAffine`,
  `DescentDatum.fromBaseChangeDescendAffine`,
  `DescentDatum.baseChangeDescendAffineIso`,
  `AlgebraicGeometry.Descent.AffineDescentCategory`,
  `AlgebraicGeometry.Descent.existsUnique_iso_of_baseChange_iso`,
  `AlgebraicGeometry.Descent.affineBaseChangeFunctor`,
  `AlgebraicGeometry.Descent.affineOverEquivDescentCategory`:
  global effective fpqc affine descent and equivalence.
- `DescentDatum.descendAffine_hom_mem`, `DescentDatum.finrank_descendAffine_apply`,
  `DescentDatum.exists_isClosedImmersion_baseChange_hom_isIso`,
  `DescentDatum.exists_isFinite_baseChange_hom_isIso`,
  `DescentDatum.exists_finiteLocallyFree_baseChange_hom_isIso_of_fpqc`,
  `DescentDatum.exists_relative_isAffineHom_baseChange_hom_isIso`,
  `DescentDatum.Hom.exists_baseChange_hom_isIso_of_fpqc_of_isAffineHom`,
  `DescentDatum.Hom.exists_finiteLocallyFree_baseChange_hom_isIso_of_fpqc`:
  closed, finite, finite locally free (with rank equality), and relative affine fpqc descent.
- `AlgebraicGeometry.Descent.exists_nontrivial_global_affine_descent_rat`:
  `[Nontrivial]` witnesses over non-affine `projectiveLine ℚ` along `projectiveLineTwoChartCover`.
-/

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry TauCeti
open PaperLib.CategoryTheory
/-! ### Section 1: Fpqc universal effective epimorphisms and full faithfulness -/
section FpqcFullFaithfulness
namespace AlgebraicGeometry.Descent
universe u
variable {S S' : Scheme.{u}} (p : S' ⟶ S)
private theorem fpqc_pullback_fst {Z : Scheme.{u}} (g : Z ⟶ S)
    [Surjective p] [Flat p] [QuasiCompact p] :
    Surjective (pullback.fst g p) ∧ Flat (pullback.fst g p) ∧ QuasiCompact (pullback.fst g p) :=
  ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback g p).flip ‹Surjective p›,
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback g p).flip ‹Flat p›,
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback g p).flip ‹QuasiCompact p›⟩

/-- Every fpqc morphism `p : S' ⟶ S` (surjective, flat, quasi-compact) is a universally
effective epimorphism in `Scheme`. -/
scoped instance instUniversalEffectiveEpiOfFpqc [Surjective p] [Flat p] [QuasiCompact p] :
    UniversalEffectiveEpi p where
  effectiveEpi_of_isPullback h :=
    have : Surjective _ := MorphismProperty.of_isPullback h.flip ‹Surjective p›
    have : Flat _ := MorphismProperty.of_isPullback h.flip ‹Flat p›
    have : QuasiCompact _ := MorphismProperty.of_isPullback h.flip ‹QuasiCompact p›
    inferInstance

/-- **Full faithfulness of fpqc base change on arbitrary `S`-schemes.** -/
theorem existsUnique_over_hom_of_descentCategory_hom [Surjective p] [Flat p] [QuasiCompact p]
    {X₀ Y₀ : Over S}
    (α : (DescentCategory.comparison p).obj X₀ ⟶ (DescentCategory.comparison p).obj Y₀) :
    ∃! α₀ : X₀ ⟶ Y₀, (DescentCategory.comparison p).map α₀ = α :=
  (DescentCategory.fullyFaithfulComparison p).homEquiv.bijective.existsUnique α

/-- Along an fpqc morphism `p`, `α₀` is an isomorphism iff
`(DescentCategory.comparison p).map α₀` is. -/
@[grind =] theorem isIso_comparison_map_iff [Surjective p] [Flat p] [QuasiCompact p]
    {X₀ Y₀ : Over S} (α₀ : X₀ ⟶ Y₀) :
    IsIso ((DescentCategory.comparison p).map α₀) ↔ IsIso α₀ :=
  ⟨fun _ ↦ isIso_of_reflects_iso α₀ (DescentCategory.comparison p), fun _ ↦ inferInstance⟩
end AlgebraicGeometry.Descent
end FpqcFullFaithfulness
/-! ### Section 2: Open restriction vs. categorical pullback of scheme descent data -/
section OpenPullbackRestrict
universe u
variable {S S' : Scheme.{u}}
namespace AlgebraicGeometry.Descent
/-- Canonical scheme isomorphism `pullback U.ι p ≅ (p ⁻¹ᵁ U : Scheme.{u})`. -/
noncomputable def openPullbackIso (p : S' ⟶ S) (U : S.Opens) :
    pullback U.ι p ≅ (p ⁻¹ᵁ U : Scheme.{u}) :=
  (IsPullback.of_hasPullback U.ι p).isoIsPullback _ _ (isPullback_morphismRestrict p U)

/-- Composing `(openPullbackIso p U).hom` with `p ∣_ U` recovers `pullback.fst U.ι p`. -/
@[reassoc (attr := simp)] theorem openPullbackIso_hom_res (p : S' ⟶ S) (U : S.Opens) :
    (openPullbackIso p U).hom ≫ (p ∣_ U) = pullback.fst U.ι p :=
  (IsPullback.of_hasPullback U.ι p).isoIsPullback_hom_fst _ _ (isPullback_morphismRestrict p U)

/-- Composing `(openPullbackIso p U).hom` with `(p ⁻¹ᵁ U).ι` recovers `pullback.snd U.ι p`. -/
@[reassoc (attr := simp)] theorem openPullbackIso_hom_ι (p : S' ⟶ S) (U : S.Opens) :
    (openPullbackIso p U).hom ≫ (p ⁻¹ᵁ U).ι = pullback.snd U.ι p :=
  (IsPullback.of_hasPullback U.ι p).isoIsPullback_hom_snd _ _ (isPullback_morphismRestrict p U)

/-- Composing `(openPullbackIso p U).inv` with `pullback.fst U.ι p` recovers `p ∣_ U`. -/
@[reassoc (attr := simp)] theorem openPullbackIso_inv_fst (p : S' ⟶ S) (U : S.Opens) :
    (openPullbackIso p U).inv ≫ pullback.fst U.ι p = p ∣_ U :=
  (IsPullback.of_hasPullback U.ι p).isoIsPullback_inv_fst _ _ (isPullback_morphismRestrict p U)

/-- Composing `(openPullbackIso p U).inv` with `pullback.snd U.ι p` recovers `(p ⁻¹ᵁ U).ι`. -/
@[reassoc (attr := simp)] theorem openPullbackIso_inv_snd (p : S' ⟶ S) (U : S.Opens) :
    (openPullbackIso p U).inv ≫ pullback.snd U.ι p = (p ⁻¹ᵁ U).ι :=
  (IsPullback.of_hasPullback U.ι p).isoIsPullback_inv_snd _ _ (isPullback_morphismRestrict p U)

/-- Canonical arrow isomorphism `Arrow.mk (pullback.fst U.ι p) ≅ Arrow.mk (p ∣_ U)`. -/
noncomputable def openArrowIso (p : S' ⟶ S) (U : S.Opens) :
    Arrow.mk (pullback.fst U.ι p) ≅ Arrow.mk (p ∣_ U) :=
  Arrow.isoMk (openPullbackIso p U) (Iso.refl (U : Scheme.{u})) (by simp [openPullbackIso_hom_res])

/-- The left component of `(openArrowIso p U).hom` is `(openPullbackIso p U).hom`. -/
@[simp, grind =] theorem openArrowIso_hom_left (p : S' ⟶ S) (U : S.Opens) :
    (openArrowIso p U).hom.left = (openPullbackIso p U).hom := rfl

/-- The right component of `(openArrowIso p U).hom` is `𝟙 (U : Scheme.{u})`. -/
@[simp, grind =] theorem openArrowIso_hom_right (p : S' ⟶ S) (U : S.Opens) :
    (openArrowIso p U).hom.right = 𝟙 (U : Scheme.{u}) := rfl

/-- The left component of `(openArrowIso p U).inv` is `(openPullbackIso p U).inv`. -/
@[simp, grind =] theorem openArrowIso_inv_left (p : S' ⟶ S) (U : S.Opens) :
    (openArrowIso p U).inv.left = (openPullbackIso p U).inv := rfl

/-- The right component of `(openArrowIso p U).inv` is `𝟙 (U : Scheme.{u})`. -/
@[simp, grind =] theorem openArrowIso_inv_right (p : S' ⟶ S) (U : S.Opens) :
    (openArrowIso p U).inv.right = 𝟙 (U : Scheme.{u}) := rfl

/-- Carrier `X ×_{S'} p⁻¹(U) ⟶ p⁻¹(U)` over `p ⁻¹ᵁ U` of categorical open pullback `i^* D`. -/
noncomputable abbrev pullbackOpenObj (p : S' ⟶ S) (U : S.Opens) (X : Over S') :
    Over (p ⁻¹ᵁ U : Scheme.{u}) :=
  (Over.map (openArrowIso p U).hom.left).obj (DescentDatum.pullbackAlongObj (p := p) U.ι X)

/-- Preimage open subscheme `X.hom ⁻¹ᵁ p ⁻¹ᵁ U ⟶ p ⁻¹ᵁ U` over `p ⁻¹ᵁ U`. -/
noncomputable abbrev restrictOpenObj (p : S' ⟶ S) (U : S.Opens) (X : Over S') :
    Over (p ⁻¹ᵁ U : Scheme.{u}) := Over.mk (X.hom ∣_ (p ⁻¹ᵁ U))

/-- Functoriality of open preimage restriction on morphisms `f : X ⟶ Y` in `Over S'`. -/
noncomputable def overRestrictOpen {p : S' ⟶ S} {X Y : Over S'} (f : X ⟶ Y) (U : S.Opens) :
    restrictOpenObj p U X ⟶ restrictOpenObj p U Y :=
  Over.homMk
    (IsOpenImmersion.lift (Y.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι ((X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι ≫ f.left) <| by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, Scheme.Hom.mem_preimage]
      have hx := congrArg (fun k : _ ⟶ S' ↦ k x) (by rw [Category.assoc, Over.w f] :
        ((X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι ≫ f.left) ≫ Y.hom = (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι ≫ X.hom)
      simpa only [Scheme.Hom.comp_apply] using congrArg p hx ▸ x.2)
    (by dsimp only [restrictOpenObj, Over.mk_hom, Over.mk_left]
        rw [← cancel_mono (p ⁻¹ᵁ U).ι, Category.assoc, morphismRestrict_ι,
          IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w f, morphismRestrict_ι])

/-- Compatibility of `overRestrictOpen f U` with the open immersions into `X.left` and `Y.left`. -/
@[reassoc (attr := simp)] theorem overRestrictOpen_left_ι {p : S' ⟶ S} {X Y : Over S'}
    (f : X ⟶ Y) (U : S.Opens) : (overRestrictOpen (p := p) f U).left ≫ (Y.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι =
      (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι ≫ f.left := IsOpenImmersion.lift_fac _ _ _

/-- Open preimage restriction preserves the identity morphism in `Over S'`. -/
@[simp, grind =] theorem overRestrictOpen_id {p : S' ⟶ S} (X : Over S') (U : S.Opens) :
    overRestrictOpen (p := p) (𝟙 X) U = 𝟙 (restrictOpenObj p U X) := by
  ext1; rw [← cancel_mono (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι]; simp [overRestrictOpen_left_ι]

/-- Open preimage restriction preserves composition of morphisms in `Over S'`. -/
@[simp, grind =] theorem overRestrictOpen_comp {p : S' ⟶ S} {X Y Z : Over S'} (f : X ⟶ Y)
    (g : Y ⟶ Z) (U : S.Opens) : overRestrictOpen (p := p) (f ≫ g) U =
      overRestrictOpen (p := p) f U ≫ overRestrictOpen (p := p) g U := by
  ext1; rw [← cancel_mono (Z.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι]
  simp only [Over.comp_left, Category.assoc, overRestrictOpen_left_ι, overRestrictOpen_left_ι_assoc]

/-- Comparison morphism `U' ×_U π⁻¹(U') ⟶ S' ×_S X` of action spaces induced by open immersions. -/
noncomputable abbrev restrictOpenActionMap (p : S' ⟶ S) (U : S.Opens) (X : Over S') :
    pullback (p ∣_ U) ((restrictOpenObj p U X).hom ≫ (p ∣_ U)) ⟶ pullback p (X.hom ≫ p) :=
  pullback.map _ _ _ _ (p ⁻¹ᵁ U).ι (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι U.ι (morphismRestrict_ι p U)
    (by simp [restrictOpenObj, morphismRestrict_ι_assoc, morphismRestrict_ι])

/-- Cartesian square realizing `pullbackOpenObj p U X` as a pullback along `(p ⁻¹ᵁ U).ι`. -/
theorem isPullback_pullbackOpenObj (p : S' ⟶ S) (U : S.Opens) (X : Over S') :
    IsPullback (pullback.fst X.hom (pullback.snd U.ι p))
      (pullback.snd X.hom (pullback.snd U.ι p) ≫ (openPullbackIso p U).hom) X.hom (p ⁻¹ᵁ U).ι :=
  IsPullback.of_iso (IsPullback.of_hasPullback X.hom (pullback.snd U.ι p))
    (Iso.refl _) (Iso.refl _) (openPullbackIso p U) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp [openPullbackIso_hom_ι])

/-- Canonical isomorphism `X ×_{S'} p⁻¹(U) ≅ π⁻¹(p⁻¹(U))` in `Over (p ⁻¹ᵁ U : Scheme.{u})`. -/
noncomputable def pullbackOpenObjIso (p : S' ⟶ S) (U : S.Opens) (X : Over S') :
    pullbackOpenObj p U X ≅ restrictOpenObj p U X :=
  let hpb₁ := isPullback_pullbackOpenObj p U X
  let hpb₂ := (isPullback_morphismRestrict X.hom (p ⁻¹ᵁ U)).flip
  Over.isoMk (hpb₁.isoIsPullback _ _ hpb₂) (hpb₁.isoIsPullback_hom_snd _ _ hpb₂)

/-- Composing `(pullbackOpenObjIso p U X).hom.left` with `(X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι` recovers
`pullback.fst X.hom (pullback.snd U.ι p)`. -/
@[reassoc (attr := simp)] theorem pullbackOpenObjIso_hom_left_ι (p : S' ⟶ S) (U : S.Opens)
    (X : Over S') : (pullbackOpenObjIso p U X).hom.left ≫ (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι =
      pullback.fst X.hom (pullback.snd U.ι p) :=
  (isPullback_pullbackOpenObj p U X).isoIsPullback_hom_fst _ _
    (isPullback_morphismRestrict X.hom (p ⁻¹ᵁ U)).flip

/-- Composing `(pullbackOpenObjIso p U X).inv.left` with `pullback.fst X.hom (pullback.snd U.ι p)`
recovers `(X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι`. -/
@[reassoc (attr := simp)] theorem pullbackOpenObjIso_inv_left_fst (p : S' ⟶ S) (U : S.Opens)
    (X : Over S') :
    (pullbackOpenObjIso p U X).inv.left ≫ pullback.fst X.hom (pullback.snd U.ι p) =
      (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι := by
  rw [← pullbackOpenObjIso_hom_left_ι p U X, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id,
    Over.id_left, Category.id_comp]

/-- Categorical open pullback preserves affineness of the underlying morphism to `p ⁻¹ᵁ U`. -/
scoped instance isAffineHom_pullbackOpen_hom {p : S' ⟶ S} {X : Over S'} [IsAffineHom X.hom]
    (U : S.Opens) : IsAffineHom (pullbackOpenObj p U X).hom := by
  change IsAffineHom (pullback.snd X.hom (pullback.snd U.ι p) ≫ (openPullbackIso p U).hom)
  have : IsAffineHom (pullback.snd X.hom (pullback.snd U.ι p)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.hom (pullback.snd U.ι p))
      ‹IsAffineHom X.hom›
  infer_instance

/-- Open preimage restriction preserves affineness of the underlying morphism to `p ⁻¹ᵁ U`. -/
scoped instance isAffineHom_restrictOpen_hom {p : S' ⟶ S} {X : Over S'} [IsAffineHom X.hom]
    (U : S.Opens) : IsAffineHom (restrictOpenObj p U X).hom :=
  MorphismProperty.of_isPullback (isPullback_morphismRestrict X.hom (p ⁻¹ᵁ U)).flip
    ‹IsAffineHom X.hom›
end AlgebraicGeometry.Descent

namespace DescentDatum
open AlgebraicGeometry.Descent TauCeti.DescentDatum
open scoped AlgebraicGeometry.Descent
variable {p : S' ⟶ S}
/-- Categorical fiber-product pullback `i^* D` of `D : DescentDatum p X` along `p ∣_ U`. -/
noncomputable abbrev pullbackOpen {X : Over S'} (D : DescentDatum p X) (U : S.Opens) :
    DescentDatum (p ∣_ U) (pullbackOpenObj p U X) :=
  (D.pullbackAlong U.ι).transportArrow (openArrowIso p U)

/-- Functorial action of categorical open pullback `i^*` on morphisms of descent data. -/
noncomputable abbrev Hom.pullbackOpen {X Y : Over S'} {D : DescentDatum p X} {E : DescentDatum p Y}
    (f : Hom D E) (U : S.Opens) : Hom (pullbackOpen D U) (pullbackOpen E U) :=
  (f.pullbackAlong U.ι).transportArrow (openArrowIso p U)

/-- Underlying morphism in `Over (p ⁻¹ᵁ U : Scheme.{u})` of `Hom.pullbackOpen f U`. -/
theorem Hom.pullbackOpen_hom {X Y : Over S'} {D : DescentDatum p X} {E : DescentDatum p Y}
    (f : Hom D E) (U : S.Opens) :
    (Hom.pullbackOpen f U).hom = (Over.map (openArrowIso p U).hom.left).map
      ((Over.pullback (pullback.snd U.ι p)).map f.hom) := by
  rw [TauCeti.DescentDatum.Hom.transportArrow_hom, TauCeti.DescentDatum.Hom.pullbackAlong_hom]

/-- Categorical open pullback preserves the identity morphism on a descent datum. -/
theorem Hom.pullbackOpen_id {X : Over S'} (D : DescentDatum p X) (U : S.Opens) :
    Hom.pullbackOpen (TauCeti.DescentDatum.Hom.id D) U =
      TauCeti.DescentDatum.Hom.id (DescentDatum.pullbackOpen D U) := by
  dsimp only [Hom.pullbackOpen, DescentDatum.pullbackOpen]
  rw [TauCeti.DescentDatum.Hom.pullbackAlong_id, TauCeti.DescentDatum.Hom.transportArrow_id]

/-- Categorical open pullback preserves composition of descent datum morphisms. -/
theorem Hom.pullbackOpen_comp {X Y Z : Over S'} {D : DescentDatum p X} {E : DescentDatum p Y}
    {F : DescentDatum p Z} (U : S.Opens) (g : Hom E F) (f : Hom D E) :
    Hom.pullbackOpen (g.comp f) U = (Hom.pullbackOpen g U).comp (Hom.pullbackOpen f U) := by
  dsimp only [Hom.pullbackOpen]
  rw [TauCeti.DescentDatum.Hom.pullbackAlong_comp, TauCeti.DescentDatum.Hom.transportArrow_comp]

/-- Image of `restrictOpenActionMap p U X ≫ D.act` lands inside `X.hom ⁻¹ᵁ p ⁻¹ᵁ U`. -/
theorem range_restrictOpenActionMap_comp_act_subset {X : Over S'} (D : DescentDatum p X)
    (U : S.Opens) :
    Set.range (restrictOpenActionMap p U X ≫ D.act) ⊆ Set.range (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι := by
  rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; rw [SetLike.mem_coe, Scheme.Hom.mem_preimage]
  let pr₁ := pullback.fst (p ∣_ U) ((restrictOpenObj p U X).hom ≫ (p ∣_ U))
  have hcomp : (restrictOpenActionMap p U X ≫ D.act) ≫ X.hom = pr₁ ≫ (p ⁻¹ᵁ U).ι := by
    rw [Category.assoc, D.act_hom, restrictOpenActionMap, pullback.lift_fst]
  simpa only [Scheme.Hom.comp_apply] using congrArg (fun k : _ ⟶ S' ↦ k z) hcomp ▸ (pr₁ z).2

/-- Open-restricted scheme descent datum `D|_U` along `p ∣_ U : p ⁻¹ᵁ U ⟶ U`. -/
noncomputable def restrictOpen {X : Over S'} (D : DescentDatum p X) (U : S.Opens) :
    DescentDatum (p ∣_ U) (restrictOpenObj p U X) where
  act := IsOpenImmersion.lift (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι (restrictOpenActionMap p U X ≫ D.act)
    (range_restrictOpenActionMap_comp_act_subset D U)
  act_hom := by
    have hcomp : (restrictOpenActionMap p U X ≫ D.act) ≫ X.hom =
        pullback.fst (p ∣_ U) ((restrictOpenObj p U X).hom ≫ (p ∣_ U)) ≫ (p ⁻¹ᵁ U).ι := by
      rw [Category.assoc, D.act_hom, restrictOpenActionMap, pullback.lift_fst]
    dsimp only [restrictOpenObj, Over.mk_hom, Over.mk_left] at hcomp ⊢
    rw [← cancel_mono (p ⁻¹ᵁ U).ι, Category.assoc, morphismRestrict_ι,
      IsOpenImmersion.lift_fac_assoc, hcomp]
  lift_act := by
    have h : pullback.lift (f := p ∣_ U) (restrictOpenObj p U X).hom (𝟙 _) (by simp) ≫
        restrictOpenActionMap p U X =
        (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι ≫ pullback.lift (f := p) X.hom (𝟙 X.left) (by simp) :=
      pullback.hom_ext (by simp [morphismRestrict_ι]) (by simp)
    rw [← cancel_mono (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι, Category.assoc, IsOpenImmersion.lift_fac,
      reassoc_of% h, D.lift_act, Category.comp_id, Category.id_comp]
  act_assoc := by
    rw [← cancel_mono (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι]; simp only [Category.assoc, IsOpenImmersion.lift_fac]
    have key := pullback.map (p ∣_ U)
      (pullback.fst (p ∣_ U) ((restrictOpenObj p U X).hom ≫ (p ∣_ U)) ≫ (p ∣_ U))
      p (pullback.fst p (X.hom ≫ p) ≫ p) (p ⁻¹ᵁ U).ι (restrictOpenActionMap p U X) U.ι
      (morphismRestrict_ι p U) (by simp [Category.assoc, morphismRestrict_ι]) ≫= D.act_assoc
    convert key using 1 <;>
    · simp only [← Category.assoc]; congr 1
      refine pullback.hom_ext ?_ ?_ <;> simp [IsOpenImmersion.lift_fac]

/-- Compatibility of `(restrictOpen D U).act` with `(X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι` and `D.act`. -/
@[reassoc (attr := simp)] theorem restrictOpen_act_ι {X : Over S'} (D : DescentDatum p X)
    (U : S.Opens) :
    (restrictOpen D U).act ≫ (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι = restrictOpenActionMap p U X ≫ D.act :=
  IsOpenImmersion.lift_fac _ _ _

/-- Functorial action of open preimage restriction `(-)|_U` on morphisms of descent data. -/
noncomputable def Hom.restrictOpen {X Y : Over S'} {D : DescentDatum p X} {E : DescentDatum p Y}
    (f : Hom D E) (U : S.Opens) : Hom (restrictOpen D U) (restrictOpen E U) where
  hom := overRestrictOpen f.hom U
  map_act := by
    rw [← cancel_mono (Y.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι, Category.assoc, restrictOpen_act_ι E U,
      Category.assoc, overRestrictOpen_left_ι, restrictOpen_act_ι_assoc D U, ← f.map_act]
    simp only [← Category.assoc]; congr 1; refine pullback.hom_ext ?_ ?_ <;> simp

/-- The underlying morphism of `Hom.restrictOpen f U` is `overRestrictOpen f.hom U`. -/
@[simp, grind =] theorem Hom.restrictOpen_hom {X Y : Over S'} {D : DescentDatum p X}
    {E : DescentDatum p Y} (f : Hom D E) (U : S.Opens) :
    (Hom.restrictOpen f U).hom = overRestrictOpen f.hom U := rfl

/-- Open preimage restriction preserves the identity morphism on a descent datum. -/
@[simp, grind =] theorem Hom.restrictOpen_id {X : Over S'} (D : DescentDatum p X) (U : S.Opens) :
    Hom.restrictOpen (TauCeti.DescentDatum.Hom.id D) U =
      TauCeti.DescentDatum.Hom.id (DescentDatum.restrictOpen D U) := by ext1; simp

/-- Open preimage restriction preserves composition of descent datum morphisms. -/
@[simp, grind =] theorem Hom.restrictOpen_comp {X Y Z : Over S'} {D : DescentDatum p X}
    {E : DescentDatum p Y} {F : DescentDatum p Z} (U : S.Opens) (g : Hom E F) (f : Hom D E) :
    Hom.restrictOpen (g.comp f) U = (Hom.restrictOpen g U).comp (Hom.restrictOpen f U) := by
  ext1; simp

/-- **Open pullback-restriction isomorphism of descent data `i^* D ⟶ D|_U` along `p ∣_ U`.** -/
noncomputable def pullbackOpenHomRestrictOpen {X : Over S'} (D : DescentDatum p X) (U : S.Opens) :
    Hom (pullbackOpen D U) (restrictOpen D U) where
  hom := (pullbackOpenObjIso p U X).hom
  map_act := by
    rw [← cancel_mono (X.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι, Category.assoc, restrictOpen_act_ι D U,
      Category.assoc, pullbackOpenObjIso_hom_left_ι, transportArrow_act, Category.assoc,
      pullbackAlong_act_fst]
    simp only [← Category.assoc]; congr 1; refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, restrictOpenActionMap, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.comp_id, Category.assoc, pullbackAlongActionComparison_fst,
        transportArrowActionComparison_fst_assoc, openArrowIso_inv_left, openPullbackIso_inv_snd]
    · rw [Category.assoc, restrictOpenActionMap, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.assoc, Category.assoc, pullbackAlongActionComparison_snd,
        transportArrowActionComparison_snd_assoc, pullbackOpenObjIso_hom_left_ι]

/-- The underlying morphism of `pullbackOpenHomRestrictOpen D U` is
`(pullbackOpenObjIso p U X).hom`. -/
@[simp, grind =] theorem pullbackOpenHomRestrictOpen_hom {X : Over S'} (D : DescentDatum p X)
    (U : S.Opens) :
    (pullbackOpenHomRestrictOpen D U).hom = (pullbackOpenObjIso p U X).hom := rfl

/-- The underlying morphism of `pullbackOpenHomRestrictOpen D U` over `p ⁻¹ᵁ U` is invertible. -/
instance isIso_pullbackOpenHomRestrictOpen_hom {X : Over S'} (D : DescentDatum p X) (U : S.Opens) :
    IsIso (pullbackOpenHomRestrictOpen D U).hom := by
  rw [pullbackOpenHomRestrictOpen_hom]; infer_instance

/-- Naturality of `pullbackOpenHomRestrictOpen` in morphisms `f : Hom D E` of descent data. -/
@[grind =] theorem pullbackOpenHomRestrictOpen_naturality {X Y : Over S'} {D : DescentDatum p X}
    {E : DescentDatum p Y} (U : S.Opens) (f : Hom D E) :
    (pullbackOpenHomRestrictOpen E U).comp (Hom.pullbackOpen f U) =
      (Hom.restrictOpen f U).comp (pullbackOpenHomRestrictOpen D U) := by
  refine TauCeti.DescentDatum.Hom.ext (Over.OverMorphism.ext ?_)
  have hm : ((Over.pullback (pullback.snd U.ι p)).map f.hom).left ≫
      pullback.fst Y.hom (pullback.snd U.ι p) =
      pullback.fst X.hom (pullback.snd U.ι p) ≫ f.hom.left := by simp
  rw [← cancel_mono (Y.hom ⁻¹ᵁ p ⁻¹ᵁ U).ι, TauCeti.DescentDatum.Hom.comp_hom,
    TauCeti.DescentDatum.Hom.comp_hom, Over.comp_left, Over.comp_left, Category.assoc,
    Category.assoc, pullbackOpenHomRestrictOpen_hom, pullbackOpenHomRestrictOpen_hom,
    Hom.restrictOpen_hom, overRestrictOpen_left_ι, pullbackOpenObjIso_hom_left_ι_assoc,
    pullbackOpenObjIso_hom_left_ι, Hom.pullbackOpen_hom, Over.map_map_left, hm]
end DescentDatum

namespace AlgebraicGeometry.Descent
/-- Categorical open pullback `i^* : DescentCategory p ⥤ DescentCategory (p ∣_ U)`. -/
noncomputable def pullbackOpenFunctor (p : S' ⟶ S) (U : S.Opens) :
    DescentCategory p ⥤ DescentCategory (p ∣_ U) :=
  DescentCategory.pullbackAlong p U.ι ⋙ DescentCategory.transportArrow (openArrowIso p U)

/-- Underlying `Over (p ⁻¹ᵁ U)` object of `(pullbackOpenFunctor p U).obj D`. -/
@[simp, grind =] theorem pullbackOpenFunctor_obj_obj (p : S' ⟶ S) (U : S.Opens)
    (D : DescentCategory p) :
    ((pullbackOpenFunctor p U).obj D).obj = pullbackOpenObj p U D.obj := rfl

/-- Underlying descent datum of `(pullbackOpenFunctor p U).obj D`. -/
@[simp, grind =] theorem pullbackOpenFunctor_obj_datum (p : S' ⟶ S) (U : S.Opens)
    (D : DescentCategory p) :
    ((pullbackOpenFunctor p U).obj D).datum = DescentDatum.pullbackOpen D.datum U := rfl

/-- Action of `pullbackOpenFunctor p U` on a morphism `f : D ⟶ E` of descent data. -/
@[simp, grind =] theorem pullbackOpenFunctor_map (p : S' ⟶ S) (U : S.Opens)
    {D E : DescentCategory p} (f : D ⟶ E) :
    (pullbackOpenFunctor p U).map f = DescentDatum.Hom.pullbackOpen f U := rfl

/-- Preimage open restriction `(-)|_U : DescentCategory p ⥤ DescentCategory (p ∣_ U)`. -/
noncomputable def restrictOpenFunctor (p : S' ⟶ S) (U : S.Opens) :
    DescentCategory p ⥤ DescentCategory (p ∣_ U) where
  obj D := ⟨restrictOpenObj p U D.obj, DescentDatum.restrictOpen D.datum U⟩
  map f := DescentDatum.Hom.restrictOpen f U
  map_id D := DescentDatum.Hom.restrictOpen_id D.datum U
  map_comp f g := DescentDatum.Hom.restrictOpen_comp U g f

/-- Underlying `Over (p ⁻¹ᵁ U)` object of `(restrictOpenFunctor p U).obj D`. -/
@[simp, grind =] theorem restrictOpenFunctor_obj_obj (p : S' ⟶ S) (U : S.Opens)
    (D : DescentCategory p) :
    ((restrictOpenFunctor p U).obj D).obj = restrictOpenObj p U D.obj := rfl

/-- Underlying descent datum of `(restrictOpenFunctor p U).obj D`. -/
@[simp, grind =] theorem restrictOpenFunctor_obj_datum (p : S' ⟶ S) (U : S.Opens)
    (D : DescentCategory p) :
    ((restrictOpenFunctor p U).obj D).datum = DescentDatum.restrictOpen D.datum U := rfl

/-- Action of `restrictOpenFunctor p U` on a morphism `f : D ⟶ E` of descent data. -/
@[simp, grind =] theorem restrictOpenFunctor_map (p : S' ⟶ S) (U : S.Opens)
    {D E : DescentCategory p} (f : D ⟶ E) :
    (restrictOpenFunctor p U).map f = DescentDatum.Hom.restrictOpen f U := rfl

/-- **Natural isomorphism `i^* ≅ (-)|_U` between open pullback and open preimage restriction.** -/
noncomputable def pullbackOpenNatIsoRestrictOpen (p : S' ⟶ S) (U : S.Opens) :
    pullbackOpenFunctor p U ≅ restrictOpenFunctor p U :=
  NatIso.ofComponents
    (fun D ↦ @DescentCategory.isoOfHom _ _ _ _ _ _ ((pullbackOpenFunctor p U).obj D)
      ((restrictOpenFunctor p U).obj D) (DescentDatum.pullbackOpenHomRestrictOpen D.datum U)
      (DescentDatum.isIso_pullbackOpenHomRestrictOpen_hom D.datum U))
    (fun {_ _} f ↦ DescentDatum.pullbackOpenHomRestrictOpen_naturality U f)

/-- Underlying `Over`-morphism of `(pullbackOpenNatIsoRestrictOpen p U).hom.app D`. -/
@[simp, grind =] theorem pullbackOpenNatIsoRestrictOpen_hom_app_hom (p : S' ⟶ S) (U : S.Opens)
    (D : DescentCategory p) : ((pullbackOpenNatIsoRestrictOpen p U).hom.app D).hom =
      (DescentDatum.pullbackOpenHomRestrictOpen D.datum U).hom := rfl

/-- Underlying `Over`-morphism of `(pullbackOpenNatIsoRestrictOpen p U).inv.app D`. -/
@[simp, grind =] theorem pullbackOpenNatIsoRestrictOpen_inv_app_hom (p : S' ⟶ S) (U : S.Opens)
    (D : DescentCategory p) : ((pullbackOpenNatIsoRestrictOpen p U).inv.app D).hom =
      (DescentDatum.pullbackOpenHomRestrictOpen D.datum U).inv.hom := rfl

/-- `i^* D` lies in `(DescentCategory.comparison (p ∣_ U)).essImage` iff `D|_U` does. -/
@[simp, grind =] theorem essImage_pullbackOpenFunctor_iff_restrictOpenFunctor (p : S' ⟶ S)
    (U : S.Opens) (D : DescentCategory p) :
    (DescentCategory.comparison (p ∣_ U)).essImage ((pullbackOpenFunctor p U).obj D) ↔
      (DescentCategory.comparison (p ∣_ U)).essImage ((restrictOpenFunctor p U).obj D) :=
  ⟨fun h ↦ h.ofIso ((pullbackOpenNatIsoRestrictOpen p U).app D),
    fun h ↦ h.ofIso ((pullbackOpenNatIsoRestrictOpen p U).app D).symm⟩
end AlgebraicGeometry.Descent

namespace DescentDatum
open AlgebraicGeometry.Descent TauCeti.DescentDatum
open scoped AlgebraicGeometry.Descent
variable {p : S' ⟶ S}
/-- Effectivity of `pullbackOpen D U` along `p ∣_ U` is equivalent to that of
`restrictOpen D U`. -/
theorem exists_baseChange_hom_isIso_pullbackOpen_iff_restrictOpen {X : Over S'}
    (D : DescentDatum p X) (U : S.Opens) :
    (∃ (Y₀ : Over (U : Scheme.{u})) (e : Hom (baseChange (p ∣_ U) Y₀) (pullbackOpen D U)),
      IsIso e.hom) ↔
    (∃ (Y₀ : Over (U : Scheme.{u})) (e : Hom (baseChange (p ∣_ U) Y₀) (restrictOpen D U)),
      IsIso e.hom) :=
  ⟨fun ⟨Y₀, e, _⟩ ↦
    ⟨Y₀, (pullbackOpenHomRestrictOpen D U).comp e, by
      rw [TauCeti.DescentDatum.Hom.comp_hom]; infer_instance⟩,
    fun ⟨Y₀, e, _⟩ ↦
      ⟨Y₀, (pullbackOpenHomRestrictOpen D U).inv.comp e, by
        rw [TauCeti.DescentDatum.Hom.comp_hom]; infer_instance⟩⟩

/-- Composing a `pullback.fst U.ι p`-realization `(Y₀, f₀)` of `D.pullbackAlong U.ι` with `U.ι`. -/
noncomputable def homOfPullbackAlong {X : Over S'} (D : DescentDatum p X) {U : S.Opens}
    {Y₀ : Over (U : Scheme.{u})}
    (f₀ : Hom (baseChange (pullback.fst U.ι p) Y₀) (D.pullbackAlong U.ι)) :
    Hom (baseChange p (Over.mk (Y₀.hom ≫ U.ι))) D where
  hom := Over.homMk
    ((pullbackRightPullbackFstIso U.ι p Y₀.hom).inv ≫ f₀.hom.left ≫
      pullback.fst X.hom (pullback.snd U.ι p))
    (by have hw : f₀.hom.left ≫ pullback.snd X.hom (pullback.snd U.ι p) =
          pullback.snd Y₀.hom (pullback.fst U.ι p) := Over.w f₀.hom
        rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hw]; simp)
  map_act := by
    let cmp : pullback p (((Over.pullback p).obj (Over.mk (Y₀.hom ≫ U.ι))).hom ≫ p) ⟶
        pullback (pullback.fst U.ι p)
          (((Over.pullback (pullback.fst U.ι p)).obj Y₀).hom ≫ pullback.fst U.ι p) :=
      pullback.lift
        (pullback.lift (pullback.snd _ _ ≫ pullback.fst (Y₀.hom ≫ U.ι) p ≫ Y₀.hom)
          (pullback.fst _ _) (by
            simp only [Over.pullback_obj_hom, Over.mk_hom, Category.assoc]; rw [pullback.condition]
            exact (pullback.condition (f := p) (g := pullback.snd (Y₀.hom ≫ U.ι) p ≫ p)).symm))
        (pullback.snd _ _ ≫ (pullbackRightPullbackFstIso U.ι p Y₀.hom).inv)
        (by simp [← pullback.condition])
    have hact : cmp ≫ (baseChange (pullback.fst U.ι p) Y₀).act =
        (baseChange p (Over.mk (Y₀.hom ≫ U.ι))).act ≫
          (pullbackRightPullbackFstIso U.ι p Y₀.hom).inv := by
      have a₁ := baseChange_act_fst p (Over.mk (Y₀.hom ≫ U.ι))
      have a₂ := baseChange_act_snd p (Over.mk (Y₀.hom ≫ U.ι))
      simp only [Over.mk_hom, Over.pullback_obj_hom] at a₁ a₂
      refine pullback.hom_ext ?_ (pullback.hom_ext ?_ ?_) <;> simp [cmp, a₁, reassoc_of% a₁, a₂]
    have hmap := (cmp ≫= f₀.map_act) =≫ pullback.fst X.hom (pullback.snd U.ι p)
    simp only [Category.assoc, pullbackAlong_act_fst, reassoc_of% hact] at hmap
    simp only [Over.homMk_left]; rw [← hmap]; simp only [← Category.assoc]; congr 1
    refine pullback.hom_ext ?_ ?_ <;> simp [cmp]

/-- Underlying scheme morphism of `homOfPullbackAlong D f₀`. -/
@[simp, grind =] theorem homOfPullbackAlong_hom_left {X : Over S'} (D : DescentDatum p X)
    {U : S.Opens} {Y₀ : Over (U : Scheme.{u})}
    (f₀ : Hom (baseChange (pullback.fst U.ι p) Y₀) (D.pullbackAlong U.ι)) :
    (homOfPullbackAlong D f₀).hom.left = (pullbackRightPullbackFstIso U.ι p Y₀.hom).inv ≫
      f₀.hom.left ≫ pullback.fst X.hom (pullback.snd U.ι p) := rfl

/-- Bridge converting any `pullback.fst U.ι p`-realization `(Y₀, f₀)` of `D.pullbackAlong U.ι`
into a morphism of descent data along `p` onto `D.restrict ((X.hom ≫ p) ⁻¹ᵁ U)`. -/
noncomputable def restrictHomOfPullbackAlong {X : Over S'} (D : DescentDatum p X) {U : S.Opens}
    {Y₀ : Over (U : Scheme.{u})}
    (f₀ : Hom (baseChange (pullback.fst U.ι p) Y₀) (D.pullbackAlong U.ι)) :
    Hom (baseChange p (Over.mk (Y₀.hom ≫ U.ι)))
      (D.restrict ((X.hom ≫ p) ⁻¹ᵁ U) (D.isStable_comp_preimage U)) :=
  (homOfPullbackAlong D f₀).codRestrict (D.isStable_comp_preimage U) <| by
    rintro _ ⟨z, rfl⟩; rw [homOfPullbackAlong_hom_left, SetLike.mem_coe, Scheme.Hom.mem_preimage]
    let w := ((pullbackRightPullbackFstIso U.ι p Y₀.hom).inv ≫ f₀.hom.left) z
    let uPt : (U : Scheme.{u}) := ((pullbackAlongObj (p := p) U.ι X).hom ≫ pullback.fst U.ι p) w
    have hz := congrArg (fun k : _ ⟶ S ↦ k w) (isPullback_pullbackAlongObj (p := p) U.ι X).w
    have hy : U.ι uPt ∈ Set.range U.ι := ⟨uPt, rfl⟩
    rw [Scheme.Opens.range_ι] at hy; simpa only [Scheme.Hom.comp_apply, uPt, w] using hz.symm ▸ hy

/-- Composing `(restrictHomOfPullbackAlong D f₀).hom.left` with `((X.hom ≫ p) ⁻¹ᵁ U).ι`
recovers `(homOfPullbackAlong D f₀).hom.left`. -/
@[reassoc] theorem restrictHomOfPullbackAlong_hom_left_ι {X : Over S'}
    (D : DescentDatum p X) {U : S.Opens} {Y₀ : Over (U : Scheme.{u})}
    (f₀ : Hom (baseChange (pullback.fst U.ι p) Y₀) (D.pullbackAlong U.ι)) :
    (restrictHomOfPullbackAlong D f₀).hom.left ≫ ((X.hom ≫ p) ⁻¹ᵁ U).ι =
      (homOfPullbackAlong D f₀).hom.left := TauCeti.DescentDatum.Hom.codRestrict_hom_left_ι _ _ _

/-- When `f₀.hom` is invertible, `(restrictHomOfPullbackAlong D f₀).hom` is invertible. -/
instance isIso_restrictHomOfPullbackAlong_hom {X : Over S'} (D : DescentDatum p X) {U : S.Opens}
    {Y₀ : Over (U : Scheme.{u})}
    (f₀ : Hom (baseChange (pullback.fst U.ι p) Y₀) (D.pullbackAlong U.ι)) [IsIso f₀.hom] :
    IsIso (restrictHomOfPullbackAlong D f₀).hom := by
  suffices IsIso ((Over.forget S').map (restrictHomOfPullbackAlong D f₀).hom) from
    isIso_of_reflects_iso _ (Over.forget S')
  rw [Over.forget_map]; have : IsIso f₀.hom.left := (Over.forget _).map_isIso f₀.hom
  have : IsOpenImmersion (pullback.fst X.hom (pullback.snd U.ι p)) :=
    MorphismProperty.of_isPullback (isPullback_pullbackAlongObj (p := p) U.ι X).flip inferInstance
  have : IsOpenImmersion (homOfPullbackAlong D f₀).hom.left := by
    rw [homOfPullbackAlong_hom_left]; infer_instance
  let eIso := IsOpenImmersion.isoOfRangeEq (homOfPullbackAlong D f₀).hom.left
    ((X.hom ≫ p) ⁻¹ᵁ U).ι (by
      rw [homOfPullbackAlong_hom_left, ← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
        Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso,
        Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.opensRange_pullbackSnd, U.opensRange_ι,
        ← Scheme.Hom.comp_preimage, Scheme.Opens.opensRange_ι])
  have heq : (restrictHomOfPullbackAlong D f₀).hom.left = eIso.hom := by
    rw [← cancel_mono ((X.hom ≫ p) ⁻¹ᵁ U).ι, restrictHomOfPullbackAlong_hom_left_ι,
      IsOpenImmersion.isoOfRangeEq_hom_fac]
  rw [heq]; infer_instance
end DescentDatum
end OpenPullbackRestrict
/-! ### Section 3: Global effective fpqc descent of affine morphisms and categorical equivalence -/
section GlobalAffineDescent
universe u
namespace DescentDatum
open AlgebraicGeometry.Descent TauCeti.DescentDatum
open scoped AlgebraicGeometry.Descent
variable {S S' : Scheme.{u}} {p : S' ⟶ S}
/-- An invertible `e : Hom (baseChange p X₀) D` exhibits `X ⟶ S'` as a pullback of `X₀ ⟶ S`. -/
theorem isPullback_of_baseChange_hom_isIso {X₀ : Over S} {X : Over S'} {D : DescentDatum p X}
    (e : Hom (baseChange p X₀) D) [IsIso e.hom] :
    IsPullback (e.inv.hom.left ≫ pullback.fst X₀.hom p) X.hom X₀.hom p := by
  have : IsIso e.inv.hom.left := (Over.forget S').map_isIso e.inv.hom
  have hw : e.inv.hom.left ≫ pullback.snd X₀.hom p = X.hom := Over.w e.inv.hom
  exact IsPullback.of_iso_pullback
    ⟨by rw [Category.assoc, pullback.condition, reassoc_of% hw]⟩ (asIso e.inv.hom.left) rfl hw

/-- **Global effective fpqc descent of affine morphisms.** Along any surjective, flat,
quasi-compact `p : S' ⟶ S` (without affineness on `S`, `S'`, or `p`), every `D : DescentDatum p X`
on an affine morphism `X.hom` descends effectively to an affine morphism `X₀.hom : X₀.left ⟶ S`. -/
theorem exists_isAffineHom_baseChange_hom_isIso [Surjective p] [Flat p] [QuasiCompact p]
    {X : Over S'} [IsAffineHom X.hom] (D : DescentDatum p X) :
    ∃ (X₀ : Over S) (e : Hom (baseChange p X₀) D), IsAffineHom X₀.hom ∧ IsIso e.hom := by
  have hloc : ∀ U : S.affineOpens,
      ∃ (Y : Over S) (g : Hom (baseChange p Y) (D.restrict _ (D.isStable_comp_preimage U.1))),
        IsIso g.hom := fun U ↦ by
    have : IsAffine (U.1 : Scheme.{u}) := U.2
    obtain ⟨_, _, _⟩ := fpqc_pullback_fst p U.1.ι
    have : IsAffineHom (pullbackAlongObj (p := p) U.1.ι X).hom :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.hom (pullback.snd U.1.ι p))
        ‹IsAffineHom X.hom›
    obtain ⟨Y₀, _, f₀, _⟩ :=
      exists_isAffine_baseChange_hom_isIso_of_quasiCompact (D.pullbackAlong U.1.ι)
    exact ⟨Over.mk (Y₀.hom ≫ U.1.ι), restrictHomOfPullbackAlong D f₀, inferInstance⟩
  obtain ⟨X₀, e, he⟩ := exists_baseChange_hom_isIso_of_forall_affineOpens hloc
  have : IsIso e.hom := he
  exact ⟨X₀, e, MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (isPullback_of_baseChange_hom_isIso e).flip
    ⟨⟨‹Surjective p›, ‹Flat p›⟩, ‹QuasiCompact p›⟩ ‹IsAffineHom X.hom›, he⟩

/-- Canonical global `S`-scheme descended from `D : DescentDatum p X` on an affine morphism. -/
noncomputable def descendAffine [Surjective p] [Flat p] [QuasiCompact p]
    {X : Over S'} [IsAffineHom X.hom] (D : DescentDatum p X) : Over S :=
  (exists_isAffineHom_baseChange_hom_isIso D).choose

/-- The structure morphism `(descendAffine D).hom` is affine. -/
instance isAffineHom_descendAffine_hom [Surjective p] [Flat p] [QuasiCompact p]
    {X : Over S'} [IsAffineHom X.hom] (D : DescentDatum p X) :
    IsAffineHom (descendAffine D).hom :=
  (exists_isAffineHom_baseChange_hom_isIso D).choose_spec.choose_spec.1

/-- Canonical isomorphism of descent data `baseChange p (descendAffine D) ⟶ D`. -/
noncomputable def fromBaseChangeDescendAffine [Surjective p] [Flat p] [QuasiCompact p]
    {X : Over S'} [IsAffineHom X.hom] (D : DescentDatum p X) :
    Hom (baseChange p (descendAffine D)) D :=
  (exists_isAffineHom_baseChange_hom_isIso D).choose_spec.choose

/-- `fromBaseChangeDescendAffine D` is an isomorphism over `S'`. -/
instance isIso_fromBaseChangeDescendAffine_hom [Surjective p] [Flat p] [QuasiCompact p]
    {X : Over S'} [IsAffineHom X.hom] (D : DescentDatum p X) :
    IsIso (fromBaseChangeDescendAffine D).hom :=
  (exists_isAffineHom_baseChange_hom_isIso D).choose_spec.choose_spec.2

/-- Canonical isomorphism `(DescentCategory.comparison p).obj (descendAffine D) ≅ ⟨X, D⟩`. -/
noncomputable def baseChangeDescendAffineIso [Surjective p] [Flat p] [QuasiCompact p]
    {X : Over S'} [IsAffineHom X.hom] (D : DescentDatum p X) :
    (DescentCategory.comparison p).obj (descendAffine D) ≅ ⟨X, D⟩ :=
  @DescentCategory.isoOfHom _ _ _ _ _ _ ((DescentCategory.comparison p).obj (descendAffine D))
    ⟨X, D⟩ (fromBaseChangeDescendAffine D) (isIso_fromBaseChangeDescendAffine_hom D)

/-- The forward morphism of `baseChangeDescendAffineIso D` is `fromBaseChangeDescendAffine D`. -/
@[simp, grind =] theorem baseChangeDescendAffineIso_hom [Surjective p] [Flat p] [QuasiCompact p]
    {X : Over S'} [IsAffineHom X.hom] (D : DescentDatum p X) :
    (baseChangeDescendAffineIso D).hom = fromBaseChangeDescendAffine D := rfl
end DescentDatum

namespace AlgebraicGeometry.Descent
/-- **Uniqueness of global fpqc descent up to unique `S`-isomorphism.** -/
theorem existsUnique_iso_of_baseChange_iso {S S' : Scheme.{u}} {p : S' ⟶ S}
    [Surjective p] [Flat p] [QuasiCompact p]
    {D : DescentCategory p} {X₀ X₀' : Over S}
    (e : (DescentCategory.comparison p).obj X₀ ≅ D)
    (e' : (DescentCategory.comparison p).obj X₀' ≅ D) :
    ∃! u : X₀ ≅ X₀', (DescentCategory.comparison p).map u.hom ≫ e'.hom = e.hom := by
  let f : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange p X₀) D.datum := e.hom
  let f' : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange p X₀') D.datum := e'.hom
  have : IsIso f.hom := inferInstanceAs (IsIso ((DescentCategory.forget p).map e.hom))
  have : IsIso f'.hom := inferInstanceAs (IsIso ((DescentCategory.forget p).map e'.hom))
  exact ⟨f.descendIso f', f.comp_baseChangeHom_descendIso f', fun u hu ↦ f.eq_descendIso f' u hu⟩

/-- Object property on `Over S` cutting out affine morphisms `X₀.hom : X₀.left ⟶ S`. -/
def affineOverObjProp (S : Scheme.{u}) : ObjectProperty (Over S) := fun X₀ ↦ IsAffineHom X₀.hom

/-- Characterization of `affineOverObjProp S X₀` as `IsAffineHom X₀.hom`. -/
@[simp, grind =] theorem affineOverObjProp_iff (S : Scheme.{u}) (X₀ : Over S) :
    affineOverObjProp S X₀ ↔ IsAffineHom X₀.hom := Iff.rfl

/-- Full subcategory `(Sch/S)_aff` of `Over S` consisting of affine morphisms over `S`. -/
abbrev AffineOver (S : Scheme.{u}) : Type (u + 1) := (affineOverObjProp S).FullSubcategory

/-- Object property on `DescentCategory p` cutting out affine underlying morphisms to `S'`. -/
def affineDescentObjProp {S S' : Scheme.{u}} (p : S' ⟶ S) : ObjectProperty (DescentCategory p) :=
  fun D ↦ IsAffineHom D.obj.hom

/-- Characterization of `affineDescentObjProp p D` as `IsAffineHom D.obj.hom`. -/
@[simp, grind =] theorem affineDescentObjProp_iff {S S' : Scheme.{u}} (p : S' ⟶ S)
    (D : DescentCategory p) : affineDescentObjProp p D ↔ IsAffineHom D.obj.hom := Iff.rfl

/-- Full subcategory `Desc_aff(p)` of `DescentCategory p` on affine morphisms over `S'`. -/
abbrev AffineDescentCategory {S S' : Scheme.{u}} (p : S' ⟶ S) : Type (u + 1) :=
  (affineDescentObjProp p).FullSubcategory

/-- Restricted base-change functor `(Sch/S)_aff ⥤ Desc_aff(p)` along `p : S' ⟶ S`. -/
noncomputable def affineBaseChangeFunctor {S S' : Scheme.{u}} (p : S' ⟶ S) :
    AffineOver S ⥤ AffineDescentCategory p :=
  ObjectProperty.lift (affineDescentObjProp p)
    ((affineOverObjProp S).ι ⋙ DescentCategory.comparison p)
    (fun X₀ ↦ by
      have : IsAffineHom X₀.obj.hom := X₀.property; change IsAffineHom (pullback.snd X₀.obj.hom p)
      exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback X₀.obj.hom p) this)

/-- Underlying object in `DescentCategory p` of `(affineBaseChangeFunctor p).obj X₀`. -/
@[simp, grind =] theorem affineBaseChangeFunctor_obj_obj {S S' : Scheme.{u}} (p : S' ⟶ S)
    (X₀ : AffineOver S) :
    ((affineBaseChangeFunctor p).obj X₀).obj = (DescentCategory.comparison p).obj X₀.obj := rfl

/-- Underlying morphism in `DescentCategory p` of `(affineBaseChangeFunctor p).map f`. -/
@[simp, grind =] theorem affineBaseChangeFunctor_map_hom {S S' : Scheme.{u}} (p : S' ⟶ S)
    {X₀ Y₀ : AffineOver S} (f : X₀ ⟶ Y₀) :
    ((affineBaseChangeFunctor p).map f).hom = (DescentCategory.comparison p).map f.hom := rfl

/-- Along an fpqc morphism `p : S' ⟶ S`, `affineBaseChangeFunctor p` is fully faithful. -/
noncomputable def affineBaseChangeFullyFaithful {S S' : Scheme.{u}} (p : S' ⟶ S)
    [Surjective p] [Flat p] [QuasiCompact p] : (affineBaseChangeFunctor p).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := (affineDescentObjProp p).ι)
    ((ObjectProperty.fullyFaithfulι (affineOverObjProp S)).comp
      (DescentCategory.fullyFaithfulComparison p))

/-- `affineBaseChangeFunctor p` is full for fpqc `p`. -/
instance instFullAffineBaseChangeFunctor {S S' : Scheme.{u}} (p : S' ⟶ S)
    [Surjective p] [Flat p] [QuasiCompact p] : (affineBaseChangeFunctor p).Full :=
  (affineBaseChangeFullyFaithful p).full

/-- `affineBaseChangeFunctor p` is faithful for fpqc `p`. -/
instance instFaithfulAffineBaseChangeFunctor {S S' : Scheme.{u}} (p : S' ⟶ S)
    [Surjective p] [Flat p] [QuasiCompact p] : (affineBaseChangeFunctor p).Faithful :=
  (affineBaseChangeFullyFaithful p).faithful

/-- `affineBaseChangeFunctor p` is essentially surjective for fpqc `p`. -/
instance instEssSurjAffineBaseChangeFunctor {S S' : Scheme.{u}} (p : S' ⟶ S)
    [Surjective p] [Flat p] [QuasiCompact p] : (affineBaseChangeFunctor p).EssSurj where
  mem_essImage D := by
    let E := D.obj.datum; have : IsAffineHom D.obj.obj.hom := D.property
    refine ⟨⟨DescentDatum.descendAffine E, (affineOverObjProp_iff S _).mpr inferInstance⟩,
      ⟨(affineDescentObjProp p).isoMk ?_⟩⟩
    exact @DescentCategory.isoOfHom _ _ _ _ _ _
      ((DescentCategory.comparison p).obj (DescentDatum.descendAffine E))
      D.obj (DescentDatum.fromBaseChangeDescendAffine E)
      (DescentDatum.isIso_fromBaseChangeDescendAffine_hom E)

/-- `affineBaseChangeFunctor p` is an equivalence of categories for fpqc `p`. -/
instance instIsEquivalenceAffineBaseChangeFunctor {S S' : Scheme.{u}} (p : S' ⟶ S)
    [Surjective p] [Flat p] [QuasiCompact p] : (affineBaseChangeFunctor p).IsEquivalence := { }

/-- **Equivalence of categories `(Sch/S)_aff ≌ Desc_aff(p)` for global fpqc affine descent.** -/
noncomputable def affineOverEquivDescentCategory {S S' : Scheme.{u}} (p : S' ⟶ S)
    [Surjective p] [Flat p] [QuasiCompact p] : AffineOver S ≌ AffineDescentCategory p :=
  (affineBaseChangeFunctor p).asEquivalence

/-- The forward functor of `affineOverEquivDescentCategory p` is `affineBaseChangeFunctor p`. -/
@[simp, grind =] theorem affineOverEquivDescentCategory_functor {S S' : Scheme.{u}} (p : S' ⟶ S)
    [Surjective p] [Flat p] [QuasiCompact p] :
    (affineOverEquivDescentCategory p).functor = affineBaseChangeFunctor p := rfl
end AlgebraicGeometry.Descent
end GlobalAffineDescent
/-! ### Section 4: Closed, finite, finite locally free, and relative affine specializations -/
section Specializations
universe u
namespace DescentDatum
open AlgebraicGeometry.Descent TauCeti.DescentDatum
open scoped AlgebraicGeometry.Descent
variable {S S' : Scheme.{u}} {p : S' ⟶ S} [Surjective p] [Flat p] [QuasiCompact p]
/-- `(fromBaseChangeDescendAffine D).inv` exhibits `X ⟶ S'` as a pullback of
`descendAffine D`. -/
theorem isPullback_fromBaseChangeDescendAffine_inv {X : Over S'} [IsAffineHom X.hom]
    (D : DescentDatum p X) :
    IsPullback ((fromBaseChangeDescendAffine D).inv.hom.left ≫ pullback.fst (descendAffine D).hom p)
      X.hom (descendAffine D).hom p :=
  isPullback_of_baseChange_hom_isIso (fromBaseChangeDescendAffine D)

/-- Fpqc-descending morphism properties transfer from `X.hom` to `(descendAffine D).hom`. -/
theorem descendAffine_hom_mem {X : Over S'} [IsAffineHom X.hom] (D : DescentDatum p X)
    {P : MorphismProperty Scheme.{u}}
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] (hX : P X.hom) :
    P (descendAffine D).hom :=
  MorphismProperty.of_isPullback_of_descendsAlong (P := P)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (isPullback_fromBaseChangeDescendAffine_inv D).flip
    ⟨⟨‹Surjective p›, ‹Flat p›⟩, ‹QuasiCompact p›⟩ hX

/-- Global fpqc descent preserves closed immersions on `descendAffine D`. -/
instance isClosedImmersion_descendAffine_hom {X : Over S'} [IsClosedImmersion X.hom]
    (D : DescentDatum p X) : IsClosedImmersion (descendAffine D).hom :=
  descendAffine_hom_mem D (P := @IsClosedImmersion) inferInstance

/-- Global fpqc descent preserves finite morphisms on `descendAffine D`. -/
instance isFinite_descendAffine_hom {X : Over S'} [IsFinite X.hom]
    (D : DescentDatum p X) : IsFinite (descendAffine D).hom :=
  descendAffine_hom_mem D (P := @IsFinite) inferInstance

/-- Global fpqc descent preserves flatness on `descendAffine D`. -/
instance flat_descendAffine_hom {X : Over S'} [IsAffineHom X.hom] [Flat X.hom]
    (D : DescentDatum p X) : Flat (descendAffine D).hom :=
  descendAffine_hom_mem D (P := @Flat) inferInstance

/-- Global fpqc descent preserves local finite presentation on `descendAffine D`. -/
instance locallyOfFinitePresentation_descendAffine_hom {X : Over S'} [IsAffineHom X.hom]
    [LocallyOfFinitePresentation X.hom] (D : DescentDatum p X) :
    LocallyOfFinitePresentation (descendAffine D).hom :=
  descendAffine_hom_mem D (P := @LocallyOfFinitePresentation) inferInstance

/-- **Global effective fpqc descent of closed immersions.** -/
theorem exists_isClosedImmersion_baseChange_hom_isIso {X : Over S'} [IsClosedImmersion X.hom]
    (D : DescentDatum p X) :
    ∃ (X₀ : Over S) (e : Hom (baseChange p X₀) D), IsClosedImmersion X₀.hom ∧ IsIso e.hom :=
  ⟨descendAffine D, fromBaseChangeDescendAffine D, inferInstance, inferInstance⟩

/-- **Global effective fpqc descent of finite morphisms.** -/
theorem exists_isFinite_baseChange_hom_isIso {X : Over S'} [IsFinite X.hom]
    (D : DescentDatum p X) :
    ∃ (X₀ : Over S) (e : Hom (baseChange p X₀) D), IsFinite X₀.hom ∧ IsIso e.hom :=
  ⟨descendAffine D, fromBaseChangeDescendAffine D, inferInstance, inferInstance⟩

/-- Stalk rank `finrank` of `X.hom` at `s'` equals that of `(descendAffine D).hom` at `p s'`. -/
theorem finrank_descendAffine_apply {X : Over S'} [IsFinite X.hom] [Flat X.hom]
    (D : DescentDatum p X) (s' : S') :
    X.hom.finrank s' = (descendAffine D).hom.finrank (p s') :=
  Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_fromBaseChangeDescendAffine_inv D) s'

/-- **Global effective fpqc descent of finite locally free morphisms with rank preservation.** -/
theorem exists_finiteLocallyFree_baseChange_hom_isIso_of_fpqc {X : Over S'}
    [IsFinite X.hom] [Flat X.hom] [LocallyOfFinitePresentation X.hom] (D : DescentDatum p X) :
    ∃ X₀ : Over S, IsFinite X₀.hom ∧ Flat X₀.hom ∧ LocallyOfFinitePresentation X₀.hom ∧
      ∃ e : Hom (baseChange p X₀) D, IsIso e.hom ∧
        ∀ s' : S', X.hom.finrank s' = X₀.hom.finrank (p s') :=
  ⟨descendAffine D, inferInstance, inferInstance, inferInstance,
    fromBaseChangeDescendAffine D, inferInstance, finrank_descendAffine_apply D⟩

/-- **Relative affine global fpqc descent along `pullback.fst g₀ p` for any `g₀ : Z₀ ⟶ S`.** -/
theorem exists_relative_isAffineHom_baseChange_hom_isIso {Z₀ : Scheme.{u}} (g₀ : Z₀ ⟶ S)
    {Y : Over (pullback g₀ p)} [IsAffineHom Y.hom] (D : DescentDatum (pullback.fst g₀ p) Y) :
    ∃ (Y₀ : Over Z₀) (e : Hom (baseChange (pullback.fst g₀ p) Y₀) D),
      IsAffineHom Y₀.hom ∧ IsIso e.hom := by
  obtain ⟨_, _, _⟩ := fpqc_pullback_fst p g₀; exact exists_isAffineHom_baseChange_hom_isIso D

/-- **Transfer of fpqc-descending morphism properties for schemes affine over `X₀ ×_S S'`.** -/
theorem Hom.exists_baseChange_hom_isIso_of_fpqc_of_mem {X₀ : Over S} {Z : Over S'}
    {D : DescentDatum p Z} {P : MorphismProperty Scheme.{u}}
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (f : Hom D (baseChange p X₀)) [IsAffineHom f.hom.left] (hf : P f.hom.left) :
    ∃ (W : Over X₀.left) (g : Hom (baseChange p (Over.mk (W.hom ≫ X₀.hom))) D),
      IsIso g.hom ∧ f.comp g = baseChangeHom p (Over.homMk W.hom) ∧ P W.hom := by
  obtain ⟨_, _, _⟩ := fpqc_pullback_fst p X₀.hom
  have : IsAffineHom (Over.mk f.hom.left).hom := ‹IsAffineHom f.hom.left›
  let E := D.overBaseChange f
  exact ⟨descendAffine E, TauCeti.DescentDatum.Hom.ofOverBaseChange (fromBaseChangeDescendAffine E),
    inferInstance, TauCeti.DescentDatum.Hom.comp_ofOverBaseChange (fromBaseChangeDescendAffine E),
    descendAffine_hom_mem E hf⟩

/-- **Global fpqc descent for schemes affine over a descended `S`-scheme.** -/
theorem Hom.exists_baseChange_hom_isIso_of_fpqc_of_isAffineHom {X₀ : Over S} {Z : Over S'}
    {D : DescentDatum p Z} (f : Hom D (baseChange p X₀)) [IsAffineHom f.hom.left] :
    ∃ (W : Over X₀.left) (g : Hom (baseChange p (Over.mk (W.hom ≫ X₀.hom))) D),
      IsIso g.hom ∧ f.comp g = baseChangeHom p (Over.homMk W.hom) ∧ IsAffineHom W.hom :=
  Hom.exists_baseChange_hom_isIso_of_fpqc_of_mem f (P := @IsAffineHom) inferInstance

/-- **Global fpqc descent of stable closed subschemes of `X₀ ×_S S'`.** -/
theorem Hom.exists_baseChange_hom_isIso_of_fpqc_of_isClosedImmersion {X₀ : Over S} {Z : Over S'}
    {D : DescentDatum p Z} (f : Hom D (baseChange p X₀)) [IsClosedImmersion f.hom.left] :
    ∃ (W : Over X₀.left) (g : Hom (baseChange p (Over.mk (W.hom ≫ X₀.hom))) D),
      IsIso g.hom ∧ f.comp g = baseChangeHom p (Over.homMk W.hom) ∧ IsClosedImmersion W.hom :=
  Hom.exists_baseChange_hom_isIso_of_fpqc_of_mem f (P := @IsClosedImmersion) inferInstance

/-- **Global fpqc descent of finite locally free morphisms over `X₀ ×_S S'` with rank equality.** -/
theorem Hom.exists_finiteLocallyFree_baseChange_hom_isIso_of_fpqc {X₀ : Over S} {Z : Over S'}
    {D : DescentDatum p Z} (f : Hom D (baseChange p X₀))
    [IsFinite f.hom.left] [Flat f.hom.left] [LocallyOfFinitePresentation f.hom.left] :
    ∃ (W : Over X₀.left) (g : Hom (baseChange p (Over.mk (W.hom ≫ X₀.hom))) D),
      IsIso g.hom ∧ f.comp g = baseChangeHom p (Over.homMk W.hom) ∧
        IsFinite W.hom ∧ Flat W.hom ∧ LocallyOfFinitePresentation W.hom ∧
        ∀ z' : ((Over.pullback p).obj X₀).left,
          f.hom.left.finrank z' = W.hom.finrank (pullback.fst X₀.hom p z') := by
  obtain ⟨_, _, _⟩ := fpqc_pullback_fst p X₀.hom
  have : IsFinite (Over.mk f.hom.left).hom := ‹IsFinite f.hom.left›
  have : Flat (Over.mk f.hom.left).hom := ‹Flat f.hom.left›
  have : LocallyOfFinitePresentation (Over.mk f.hom.left).hom :=
    ‹LocallyOfFinitePresentation f.hom.left›
  let E := D.overBaseChange f
  exact ⟨descendAffine E, TauCeti.DescentDatum.Hom.ofOverBaseChange (fromBaseChangeDescendAffine E),
    inferInstance, TauCeti.DescentDatum.Hom.comp_ofOverBaseChange (fromBaseChangeDescendAffine E),
    inferInstance, inferInstance, inferInstance, fun z' ↦ finrank_descendAffine_apply E z'⟩
end DescentDatum

namespace AlgebraicGeometry.Descent
/-- Uniqueness up to unique `Z₀`-isomorphism for relative fpqc descent along `pullback.fst g₀ p`. -/
theorem existsUnique_relative_iso_of_baseChange_iso {S S' : Scheme.{u}} {p : S' ⟶ S}
    [Surjective p] [Flat p] [QuasiCompact p] {Z₀ : Scheme.{u}} (g₀ : Z₀ ⟶ S)
    {D : DescentCategory (pullback.fst g₀ p)} {Y₀ Y₀' : Over Z₀}
    (e : (DescentCategory.comparison (pullback.fst g₀ p)).obj Y₀ ≅ D)
    (e' : (DescentCategory.comparison (pullback.fst g₀ p)).obj Y₀' ≅ D) :
    ∃! u : Y₀ ≅ Y₀',
      (DescentCategory.comparison (pullback.fst g₀ p)).map u.hom ≫ e'.hom = e.hom := by
  obtain ⟨_, _, _⟩ := fpqc_pullback_fst p g₀; exact existsUnique_iso_of_baseChange_iso e e'
end AlgebraicGeometry.Descent
end Specializations
/-! ### Section 5: Concrete `[Nontrivial]` witnesses over non-affine `projectiveLine ℚ` -/
section ProjectiveLineWitness
open Polynomial TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
namespace AlgebraicGeometry.Descent
/-- The underlying topological space of `ℙ¹_ℚ` has at least two distinct points. -/
scoped instance nontrivial_projectiveLine_rat : Nontrivial (projectiveLine ℚ) := by
  let originPt : Spec (.of ℚ[X]) := Spec.map (CommRingCat.ofHom (evalRingHom (0 : ℚ))) default
  exact ⟨polynomialChartι ℚ 0 originPt, infinity ℚ, fun h ↦
    infinity_notMem_range_polynomialChartι ℚ ⟨originPt, h⟩⟩

/-- **Concrete `[Nontrivial]` witness over non-affine `ℙ¹_ℚ`.** -/
theorem exists_nontrivial_global_affine_descent_rat :
    ¬ IsAffine (projectiveLine ℚ) ∧
      (∃ X₀ : Over (projectiveLine ℚ),
        Nontrivial X₀.left ∧ affineOverObjProp (projectiveLine ℚ) X₀) ∧
      (∃ Y₀ : Over (projectiveLine ℚ),
        Nontrivial Y₀.left ∧ ¬ affineOverObjProp (projectiveLine ℚ) Y₀) ∧
      (∃ D : DescentCategory projectiveLineTwoChartCover, Nontrivial D.obj.left ∧
        affineDescentObjProp projectiveLineTwoChartCover D ∧
        ∃ (X₀ : Over (projectiveLine ℚ))
          (e : TauCeti.DescentDatum.Hom
            (TauCeti.DescentDatum.baseChange projectiveLineTwoChartCover X₀) D.datum),
          Nontrivial X₀.left ∧ IsAffineHom X₀.hom ∧ IsIso e.hom) ∧
      (∃ E : DescentCategory projectiveLineTwoChartCover,
        Nontrivial E.obj.left ∧ ¬ affineDescentObjProp projectiveLineTwoChartCover E) := by
  have : Surjective projectiveLineTwoChartCover := surjective_projectiveLineTwoChartCover
  obtain ⟨_, _, _⟩ := fppf_and_fpqc_projectiveLineTwoChartCover
  let p₁ := (projectiveLine ℚ ↘ Spec (.of ℚ))
  let π : pullback (C := Scheme.{0}) p₁ p₁ ⟶ projectiveLine ℚ := pullback.snd p₁ p₁
  have hSurjP1 : Surjective p₁ := ⟨fun _ ↦ ⟨infinity ℚ, Subsingleton.elim _ _⟩⟩
  have : Surjective π := MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hSurjP1
  have hNontrivπ : Nontrivial (Over.mk π).left := π.surjective.nontrivial
  have hNotAffπ : ¬ IsAffineHom π := fun hAffπ ↦ by
    have hsq : IsPullback (pullback.lift (𝟙 _) (p₁ ≫ infinitySection ℚ)
        (by simp [p₁, Category.assoc, infinitySection_over])) p₁ π (infinitySection ℚ) :=
      IsPullback.of_right (by simpa [p₁, Category.assoc, infinitySection_over] using
          (IsPullback.of_id_fst (f := p₁)))
        (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p₁ p₁)
    exact PaperLib.AlgebraicGeometry.not_isAffineHom_projectiveLine_rat
      (MorphismProperty.of_isPullback hsq hAffπ)
  have hAffId : IsAffineHom (Over.mk (𝟙 (projectiveLine ℚ))).hom :=
    inferInstanceAs (IsAffineHom (𝟙 (projectiveLine ℚ)))
  refine ⟨not_isAffine_projectiveLine_rat,
    ⟨Over.mk (𝟙 _), nontrivial_projectiveLine_rat, (affineOverObjProp_iff _ _).mpr hAffId⟩,
    ⟨Over.mk π, hNontrivπ, hNotAffπ⟩, ?_, ?_⟩
  · let D₀ :=
      (DescentCategory.comparison projectiveLineTwoChartCover).obj (Over.mk (𝟙 (projectiveLine ℚ)))
    obtain ⟨_, _, _⟩ := fpqc_pullback_fst projectiveLineTwoChartCover (𝟙 (projectiveLine ℚ))
    have hNontrivD₀ : Nontrivial D₀.obj.left :=
      (pullback.fst (𝟙 (projectiveLine ℚ)) projectiveLineTwoChartCover).surjective.nontrivial
    have : IsAffineHom D₀.obj.hom := MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (𝟙 (projectiveLine ℚ)) projectiveLineTwoChartCover) hAffId
    obtain ⟨X₀, e, hAffX₀, hIso⟩ := DescentDatum.exists_isAffineHom_baseChange_hom_isIso D₀.datum
    have : IsIso e.hom := hIso
    have : Surjective X₀.hom := MorphismProperty.of_isPullback_of_descendsAlong (P := @Surjective)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (DescentDatum.isPullback_of_baseChange_hom_isIso e).flip
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
      (MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (𝟙 (projectiveLine ℚ)) projectiveLineTwoChartCover)
        inferInstance)
    obtain ⟨x₀, hx₀⟩ := X₀.hom.surjective (polynomialChartι ℚ 0
      (Spec.map (CommRingCat.ofHom (evalRingHom (0 : ℚ))) default))
    obtain ⟨x₁, hx₁⟩ := X₀.hom.surjective (infinity ℚ)
    have hNontrivX₀ : Nontrivial X₀.left := ⟨x₀, x₁, fun h ↦ infinity_notMem_range_polynomialChartι
      ℚ ⟨_, hx₀.symm.trans ((congrArg X₀.hom h).trans hx₁)⟩⟩
    exact ⟨D₀, hNontrivD₀, (affineDescentObjProp_iff _ _).mpr inferInstance,
      X₀, e, hNontrivX₀, hAffX₀, hIso⟩
  · let E₀ := (DescentCategory.comparison projectiveLineTwoChartCover).obj (Over.mk π)
    obtain ⟨_, _, _⟩ := fpqc_pullback_fst projectiveLineTwoChartCover π
    have hNontrivE₀ : Nontrivial E₀.obj.left :=
      @Function.Surjective.nontrivial _ _ hNontrivπ _
        (pullback.fst π projectiveLineTwoChartCover).surjective
    have hNotAffE₀ : ¬ affineDescentObjProp projectiveLineTwoChartCover E₀ := fun hAffE₀ ↦
      hNotAffπ (MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom)
        (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
        (IsPullback.of_hasPullback π projectiveLineTwoChartCover).flip
        ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hAffE₀)
    exact ⟨E₀, hNontrivE₀, hNotAffE₀⟩
end AlgebraicGeometry.Descent
end ProjectiveLineWitness
