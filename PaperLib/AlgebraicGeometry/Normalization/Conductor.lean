module

public import PaperLib.AlgebraicGeometry.Normalization.Absolute
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Basic
public import TauCeti.RingTheory.Node.Branches

import PaperLib.AlgebraicGeometry.GoodQueryLocally.ZariskiLocal
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
import TauCeti.RingTheory.Localization.Reduced

/-!
# Conductor Ideal Sheaves, Closed Conductor Squares, and Split Nodal Normalization

For a finite morphism of schemes `f : X ⟶ Y` with conductor ideal sheaf `f.conductor`, this module
develops the open conductor locus `f.conductorOpen`, the Cartesian closed-subscheme conductor
square, the identification of the conductor open locus of normalization with
`AlgebraicGeometry.Scheme.normalLocus`, and the normalization of the affine split nodal curve:

1. **Conductor open locus (`ConductorOpen`)**: `f.conductorOpen` is the open complement of
   `f.conductor.support`. When `f` is scheme-theoretically dominant, `f ∣_ f.conductorOpen` is an
   isomorphism, `f ∣_ W` is an isomorphism iff `W ≤ f.conductorOpen`, `f` is an isomorphism iff
   `f.conductor = ⊤` (or `f.conductorOpen = ⊤`), and normal `X` implies
   `(f.conductorOpen : Set Y) ⊆ Y.normalLocus`.
2. **Closed conductor square (`ConductorSquare`)**: `f.conductorSubscheme` (`V(𝒞_f) ↪ Y`) and
   `f.extendedConductorSubscheme` (`V(f^* 𝒞_f) ↪ X`) form a pullback square along `f` with finite
   induced morphism `f.conductorSubschemeMap`.
3. **Normalization conductor locus (`IntegralScheme`, `AffineNormalization`)**: On any integral
   scheme `X` (without Noetherian assumptions) with finite normalization `ν_X`, `ν_X.conductorOpen`
   equals `X.normalLocus` and `ν_X.conductor.support` equals `X.normalLocusᶜ`. Likewise, for any
   reduced Noetherian N-1 commutative ring `R`, `(affineNormalizationHom R).conductorOpen` equals
   `(Spec (.of R)).normalLocus`.
4. **Split nodal curve (`NodeAlgebra`)**: Over any commutative ring `R`, `branchSpecHom R`
   is finite, scheme-theoretically dominant, and surjective with conductor `jacobianIdeal 0`, and
   over nontrivial `R` has disconnected source, proper conductor (`≠ ⊤`), and is not an
   isomorphism. Over an integrally closed domain `R`, `nodeIntegralClosureEquiv R` and
   `branchSpecIso R` identify `branchSpecHom R` with `affineNormalizationHom (NodeAlgebra R 0)` and
   prove normal source and `IsN1`. Over a field `k`, `(branchSpecHom k).conductorOpen` and
   `(Spec (.of (NodeAlgebra k 0))).normalLocus` both equal `{nodePoint k}ᶜ`. Domain-authentic
   nontrivial witnesses separate `f.conductor = ⊤` on `Spec ℤ` from `f.conductor ≠ ⊤` on
   `Spec (NodeAlgebra ℚ 0)`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.conductorOpen`, `isIso_morphismRestrict_conductorOpen`,
  `isIso_morphismRestrict_iff_le_conductorOpen`, `isIso_iff_conductor_eq_top`,
  `conductorOpen_eq_top_iff_isIso`, `coe_conductorOpen_subset_normalLocus`.
* `AlgebraicGeometry.Scheme.Hom.conductorSubscheme`, `extendedConductor`,
  `extendedConductorSubscheme`, `conductorSubschemeMap`, `isPullback_conductorSubscheme`,
  `isFinite_conductorSubschemeMap`.
* `AlgebraicGeometry.coe_conductorOpen_fromNormalization`,
  `support_conductor_fromNormalization`, `isOpen_normalLocus_of_isFinite_fromNormalization`,
  `conductor_fromNormalization_eq_top_iff`, `affineNormalizationHom`, `conductor_SpecMap`,
  `coe_conductorOpen_affineNormalizationHom`, `support_conductor_affineNormalizationHom`.
* `NodeAlgebra.branchSpecHom`, `conductor_branchSpecHom`, `conductor_branchSpecHom_ne_top`,
  `conductorOpen_branchSpecHom_ne_top`, `not_connectedSpace_spec_prod_polynomial`,
  `isNormalScheme_spec_prod_polynomial`, `nodeIntegralClosureEquiv`, `branchSpecIso`,
  `isN1_nodeAlgebra`, `nodePoint`, `coe_conductorOpen_branchSpecHom_eq_normalLocus`,
  `normalLocus_spec_nodeAlgebra_eq_compl_singleton`.
* `AlgebraicGeometry.conductorOpen_affineNormalizationHom_int`,
  `conductor_affineNormalizationHom_int`, `exists_nontrivial_conductor_eq_top`,
  `exists_nontrivial_conductor_ne_top`.
-/

public section

open CategoryTheory TopologicalSpace Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

section ConductorOpen

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]

/-- The *conductor open locus* `U_f = Y \ V(𝒞_f)` of a finite morphism `f : X ⟶ Y`, defined as the
open complement of the closed support of `f.conductor`. -/
@[expose]
noncomputable def conductorOpen : Y.Opens :=
  f.conductor.support.compl

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.conductorOpen`. -/
theorem conductorOpen_def : f.conductorOpen = f.conductor.support.compl := rfl

/-- A point `y : Y` lies in `f.conductorOpen` if and only if it does not lie in the support of
`f.conductor`. -/
@[simp, grind =]
theorem mem_conductorOpen_iff {y : Y} :
    y ∈ f.conductorOpen ↔ y ∉ f.conductor.support := Iff.rfl

/-- As a subset of `Y`, `f.conductorOpen` is the complement of `f.conductor.support`. -/
@[simp]
theorem coe_conductorOpen : (f.conductorOpen : Set Y) = (f.conductor.support : Set Y)ᶜ := rfl

/-- For a finite morphism `f`, `f.conductorOpen = ⊤` if and only if `f` is a closed immersion. -/
@[simp]
theorem conductorOpen_eq_top_iff : f.conductorOpen = ⊤ ↔ IsClosedImmersion f := by
  rw [← Opens.coe_eq_univ, f.coe_conductorOpen, Set.compl_univ_iff, Closeds.coe_eq_empty,
    Scheme.IdealSheafData.support_eq_bot_iff, f.conductor_eq_top_iff]

/-- The conductor open locus of a closed immersion is `⊤`. -/
theorem conductorOpen_eq_top [IsClosedImmersion f] : f.conductorOpen = ⊤ :=
  f.conductorOpen_eq_top_iff.mpr inferInstance

private lemma le_conductorOpen_of_surjective_app (U : Y.affineOpens)
    (hU : Function.Surjective (f.app U.1)) :
    U.1 ≤ f.conductorOpen :=
  fun _ hyU ↦ f.mem_conductorOpen_iff.mpr (f.notMem_support_conductor_iff.mpr ⟨U, hyU, hU⟩)

/-- Any open `W : Y.Opens` over which `f ∣_ W` is an isomorphism satisfies `W ≤ f.conductorOpen`. -/
theorem le_conductorOpen_of_isIso_morphismRestrict {W : Y.Opens} [IsIso (f ∣_ W)] :
    W ≤ f.conductorOpen := by
  intro y hyW
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyW W.isOpen
  have hIsoU : IsIso (f ∣_ U) :=
    (MorphismProperty.isomorphisms.iff _).mp
      (IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
        ((MorphismProperty.isomorphisms.iff _).mpr ‹_›) hUW)
  have hApp : IsIso (f.app U) := (isIso_morphismRestrict_iff_isIso_app f hU).mp hIsoU
  exact f.mem_conductorOpen_iff.mpr
    (f.notMem_support_conductor_iff.mpr
      ⟨⟨U, hU⟩, hyU, (ConcreteCategory.bijective_of_isIso (f.app U)).2⟩)

section Dominant

variable [IsSchemeTheoreticallyDominant f]

private lemma isIso_morphismRestrict_of_surjective_app (U : Y.affineOpens)
    (hU : Function.Surjective (f.app U.1)) :
    IsIso (f ∣_ U.1) := by
  rw [isIso_morphismRestrict_iff_isIso_app f U.2]
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨f.app_injective U.1, hU⟩

/-- For a finite and scheme-theoretically dominant morphism `f : X ⟶ Y`, the restriction
`f ∣_ f.conductorOpen` is an isomorphism. -/
instance isIso_morphismRestrict_conductorOpen : IsIso (f ∣_ f.conductorOpen) := by
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) fun y ↦ ?_
  obtain ⟨U, hyU, hSurj⟩ := f.notMem_support_conductor_iff.mp (f.mem_conductorOpen_iff.mp y.2)
  have hle : U.1 ≤ f.conductorOpen := f.le_conductorOpen_of_surjective_app U hSurj
  have himg : f.conductorOpen.ι ''ᵁ (f.conductorOpen.ι ⁻¹ᵁ U.1) = U.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hle
  refine ⟨f.conductorOpen.ι ⁻¹ᵁ U.1, hyU, ?_⟩
  refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f f.conductorOpen _ ≪≫ morphismRestrictEq f himg)).mpr ?_
  exact (MorphismProperty.isomorphisms.iff _).mpr
    (f.isIso_morphismRestrict_of_surjective_app U hSurj)

/-- For a finite and scheme-theoretically dominant morphism `f : X ⟶ Y` and `W : Y.Opens`,
`f ∣_ W` is an isomorphism if and only if `W ≤ f.conductorOpen`. -/
theorem isIso_morphismRestrict_iff_le_conductorOpen {W : Y.Opens} :
    IsIso (f ∣_ W) ↔ W ≤ f.conductorOpen := by
  refine ⟨fun _ ↦ f.le_conductorOpen_of_isIso_morphismRestrict, fun hW ↦ ?_⟩
  have hIsoCond : IsIso (f ∣_ f.conductorOpen) := f.isIso_morphismRestrict_conductorOpen
  exact (MorphismProperty.isomorphisms.iff _).mp
    (IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
      ((MorphismProperty.isomorphisms.iff _).mpr hIsoCond) hW)

/-- For a finite and scheme-theoretically dominant morphism `f : X ⟶ Y` and `W : Y.Opens`,
`f ∣_ W` is an isomorphism if and only if `W` is disjoint from `f.conductor.support`. -/
theorem isIso_morphismRestrict_iff_disjoint_support_conductor {W : Y.Opens} :
    IsIso (f ∣_ W) ↔ Disjoint (W : Set Y) (f.conductor.support : Set Y) := by
  rw [f.isIso_morphismRestrict_iff_le_conductorOpen, ← SetLike.coe_subset_coe,
    f.coe_conductorOpen, Set.subset_compl_iff_disjoint_right]

/-- A finite and scheme-theoretically dominant morphism `f` is an isomorphism if and only if
`f.conductor = ⊤`. -/
@[grind =]
theorem isIso_iff_conductor_eq_top : IsIso f ↔ f.conductor = ⊤ := by
  rw [f.conductor_eq_top_iff]
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr f.ker_eq_bot

/-- For a finite and scheme-theoretically dominant morphism `f`, `f.conductorOpen = ⊤` if and only
if `f` is an isomorphism. -/
theorem conductorOpen_eq_top_iff_isIso : f.conductorOpen = ⊤ ↔ IsIso f := by
  rw [f.conductorOpen_eq_top_iff, ← f.conductor_eq_top_iff, f.isIso_iff_conductor_eq_top]

/-- If `f : X ⟶ Y` is finite and scheme-theoretically dominant and `X` is normal, then
`f.conductorOpen` is a normal scheme. -/
theorem isNormalScheme_conductorOpen [TauCeti.AlgebraicGeometry.IsNormalScheme X] :
    TauCeti.AlgebraicGeometry.IsNormalScheme f.conductorOpen := by
  have : IsIso (f ∣_ f.conductorOpen) := f.isIso_morphismRestrict_conductorOpen
  exact TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion (inv (f ∣_ f.conductorOpen))

/-- If `f : X ⟶ Y` is finite and scheme-theoretically dominant and `X` is normal, then
`(f.conductorOpen : Set Y) ⊆ Y.normalLocus`. -/
theorem coe_conductorOpen_subset_normalLocus [TauCeti.AlgebraicGeometry.IsNormalScheme X] :
    (f.conductorOpen : Set Y) ⊆ Y.normalLocus :=
  Scheme.isNormalScheme_opens_iff_subset_normalLocus.mp f.isNormalScheme_conductorOpen

end Dominant

end ConductorOpen

section ConductorSquare

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]

/-- The closed *conductor subscheme* `V(𝒞_f)` of `Y` cut out by `f.conductor`. -/
@[expose]
noncomputable def conductorSubscheme : Scheme.{u} := f.conductor.subscheme

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.conductorSubscheme`. -/
theorem conductorSubscheme_def : f.conductorSubscheme = f.conductor.subscheme := rfl

/-- The canonical closed immersion `V(𝒞_f) ↪ Y` of the conductor subscheme of `f`. -/
@[expose]
noncomputable def conductorSubschemeι : f.conductorSubscheme ⟶ Y := f.conductor.subschemeι

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.conductorSubschemeι`. -/
theorem conductorSubschemeι_def : f.conductorSubschemeι = f.conductor.subschemeι := rfl

/-- The inclusion `f.conductorSubschemeι` is a closed immersion. -/
instance isClosedImmersion_conductorSubschemeι : IsClosedImmersion f.conductorSubschemeι :=
  inferInstanceAs (IsClosedImmersion f.conductor.subschemeι)

/-- The kernel ideal sheaf of `f.conductorSubschemeι` is `f.conductor`. -/
@[simp]
theorem ker_conductorSubschemeι : f.conductorSubschemeι.ker = f.conductor :=
  f.conductor.ker_subschemeι

/-- The *extended conductor ideal sheaf* `f^* 𝒞_f = 𝒞_f · 𝒪_X` on `X`. -/
@[expose]
noncomputable def extendedConductor : X.IdealSheafData := f.conductor.comap f

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.extendedConductor`. -/
theorem extendedConductor_def : f.extendedConductor = f.conductor.comap f := rfl

/-- The closed subscheme `V(f^* 𝒞_f)` of `X` cut out by `f.extendedConductor`. -/
@[expose]
noncomputable def extendedConductorSubscheme : Scheme.{u} := f.extendedConductor.subscheme

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.extendedConductorSubscheme`. -/
theorem extendedConductorSubscheme_def :
    f.extendedConductorSubscheme = f.extendedConductor.subscheme := rfl

/-- The canonical closed immersion `V(f^* 𝒞_f) ↪ X` of the extended conductor subscheme of `f`. -/
@[expose]
noncomputable def extendedConductorSubschemeι : f.extendedConductorSubscheme ⟶ X :=
  f.extendedConductor.subschemeι

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.extendedConductorSubschemeι`. -/
theorem extendedConductorSubschemeι_def :
    f.extendedConductorSubschemeι = f.extendedConductor.subschemeι := rfl

/-- The inclusion `f.extendedConductorSubschemeι` is a closed immersion. -/
instance isClosedImmersion_extendedConductorSubschemeι :
    IsClosedImmersion f.extendedConductorSubschemeι :=
  inferInstanceAs (IsClosedImmersion f.extendedConductor.subschemeι)

/-- The kernel ideal sheaf of `f.extendedConductorSubschemeι` is `f.extendedConductor`. -/
@[simp]
theorem ker_extendedConductorSubschemeι :
    f.extendedConductorSubschemeι.ker = f.extendedConductor :=
  f.extendedConductor.ker_subschemeι

/-- The induced morphism `V(f^* 𝒞_f) ⟶ V(𝒞_f)` between conductor closed subschemes. -/
@[expose]
noncomputable def conductorSubschemeMap :
    f.extendedConductorSubscheme ⟶ f.conductorSubscheme :=
  Scheme.IdealSheafData.subschemeMap f.extendedConductor f.conductor f
    (f.conductor.le_map_comap f)

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.Hom.conductorSubschemeMap`. -/
theorem conductorSubschemeMap_def :
    f.conductorSubschemeMap =
      Scheme.IdealSheafData.subschemeMap f.extendedConductor f.conductor f
        (f.conductor.le_map_comap f) := rfl

/-- Commutativity of the conductor closed-subscheme square along `f`. -/
@[reassoc (attr := simp)]
theorem conductorSubschemeMap_ι :
    f.conductorSubschemeMap ≫ f.conductorSubschemeι = f.extendedConductorSubschemeι ≫ f :=
  Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _

/-- **The Cartesian conductor square**: for any finite morphism `f : X ⟶ Y`, the closed subschemes
`V(f^* 𝒞_f) ↪ X` and `V(𝒞_f) ↪ Y` form a pullback square along `f`. -/
theorem isPullback_conductorSubscheme :
    IsPullback f.extendedConductorSubschemeι f.conductorSubschemeMap f f.conductorSubschemeι := by
  refine isPullback_of_isClosedImmersion _ _ _ _ f.conductorSubschemeMap_ι.symm ?_
  rw [f.ker_conductorSubschemeι, f.ker_extendedConductorSubschemeι, f.extendedConductor_def]

/-- For any finite morphism `f : X ⟶ Y`, `f.conductorSubschemeMap` is finite. -/
instance isFinite_conductorSubschemeMap : IsFinite f.conductorSubschemeMap :=
  MorphismProperty.of_isPullback (P := @IsFinite) f.isPullback_conductorSubscheme inferInstance

end ConductorSquare

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

universe u

private lemma conductor_eq_of_algEquiv {A B₁ B₂ : Type*} [CommRing A] [CommRing B₁] [CommRing B₂]
    [Algebra A B₁] [Algebra A B₂] (e : B₁ ≃ₐ[A] B₂) :
    TauCeti.Algebra.conductor A B₁ = TauCeti.Algebra.conductor A B₂ := by
  ext a
  rw [TauCeti.Algebra.mem_conductor_iff, TauCeti.Algebra.mem_conductor_iff]
  refine ⟨fun h b₂ ↦ ?_, fun h b₁ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h (e.symm b₂)
    refine ⟨c, ?_⟩
    have hc' := congrArg e hc
    simpa [map_mul] using hc'
  · obtain ⟨c, hc⟩ := h (e b₁)
    exact ⟨c, e.injective (by simpa [map_mul] using hc)⟩

section IntegralScheme

variable {X : Scheme.{u}} [IsIntegral X] [IsFinite X.fromNormalization]

private lemma conductor_ideal_fromNormalization {U : X.Opens} (hU : IsAffineOpen U) :
    X.fromNormalization.conductor.ideal ⟨U, hU⟩ =
      _root_.Ring.conductorIdeal Γ(X, U) := by
  have : IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization :=
    inferInstanceAs (IsFinite X.fromNormalization)
  set f := X.fromSpecStalk (genericPoint X)
  set ν := f.fromNormalization
  change ν.conductor.ideal ⟨U, hU⟩ = _root_.Ring.conductorIdeal Γ(X, U)
  let : Algebra Γ(X, U) Γ(Spec X.functionField, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(f.normalization, ν ⁻¹ᵁ U) := (ν.app U).hom.toAlgebra
  have : IsFractionRing Γ(X, U) Γ(Spec X.functionField, f ⁻¹ᵁ U) :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_app_fromSpecStalk_genericPoint hU
  let eFrac : Γ(Spec X.functionField, f ⁻¹ᵁ U) ≃ₐ[Γ(X, U)] FractionRing Γ(X, U) :=
    IsLocalization.algEquiv (nonZeroDivisors Γ(X, U)) _ _
  let eNorm : Γ(f.normalization, ν ⁻¹ᵁ U) ≃ₐ[Γ(X, U)]
      integralClosure Γ(X, U) Γ(Spec X.functionField, f ⁻¹ᵁ U) :=
    AlgEquiv.ofRingEquiv
      (f := (f.normalizationObjIso hU).commRingCatIsoToRingEquiv)
      fun a ↦ by
        change (f.normalizationObjIso hU).hom (ν.app U a) = algebraMap _ _ a
        rw [← CommRingCat.comp_apply, f.fromNormalization_app hU, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
        rfl
  rw [ν.conductor_ideal ⟨U, hU⟩, _root_.Ring.conductorIdeal_def]
  exact conductor_eq_of_algEquiv (eNorm.trans eFrac.mapIntegralClosure)

/-- On any integral scheme `X` (without Noetherian assumptions) with finite normalization morphism
`X.fromNormalization : X.normalization ⟶ X`, `X.fromNormalization.conductorOpen` equals
`X.normalLocus`. -/
theorem coe_conductorOpen_fromNormalization :
    (X.fromNormalization.conductorOpen : Set X) = X.normalLocus := by
  have hfin : IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization :=
    inferInstanceAs (IsFinite X.fromNormalization)
  set ν := X.fromNormalization
  refine Set.Subset.antisymm ν.coe_conductorOpen_subset_normalLocus fun x hx ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : TauCeti.Ring.IsN1 Γ(X, U) :=
    TauCeti.AlgebraicGeometry.isFinite_fromNormalization_fromSpecStalk_genericPoint_iff.mp
      hfin U hU ‹_›
  have hp : hU.primeIdealOf ⟨x, hxU⟩ ∈ _root_.Ring.normalLocus Γ(X, U) :=
    (X.mem_normalLocus_iff_primeIdealOf_mem hU hxU).mp hx
  rw [_root_.Ring.normalLocus_eq_compl_zeroLocus_conductorIdeal_of_isDomain Γ(X, U),
    ← conductor_ideal_fromNormalization hU,
    ← ν.conductor.fromSpec_preimage_support hU] at hp
  have hxnot : x ∉ (ν.conductor.support : Set X) := by
    intro hmem
    apply hp
    change hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) ∈ (ν.conductor.support : Set X)
    rwa [hU.fromSpec_primeIdealOf ⟨x, hxU⟩]
  exact ν.mem_conductorOpen_iff.mpr hxnot

/-- On any integral scheme `X` with finite normalization morphism `X.fromNormalization`, the closed
support of `X.fromNormalization.conductor` equals `X.normalLocusᶜ`. -/
theorem support_conductor_fromNormalization :
    ((X.fromNormalization.conductor.support : Closeds X) : Set X) = X.normalLocusᶜ := by
  rw [← coe_conductorOpen_fromNormalization (X := X),
    Scheme.Hom.coe_conductorOpen, compl_compl]

/-- Any integral scheme `X` with finite normalization morphism `X.fromNormalization` has
Zariski-open normal locus. -/
theorem isOpen_normalLocus_of_isFinite_fromNormalization :
    IsOpen X.normalLocus := by
  rw [← coe_conductorOpen_fromNormalization (X := X)]
  exact X.fromNormalization.conductorOpen.isOpen

/-- On an integral scheme `X` with finite normalization `X.fromNormalization`, the conductor ideal
sheaf of normalization equals `⊤` if and only if `X` is a normal scheme. -/
theorem conductor_fromNormalization_eq_top_iff :
    X.fromNormalization.conductor = ⊤ ↔ TauCeti.AlgebraicGeometry.IsNormalScheme X := by
  set ν := X.fromNormalization
  rw [← ν.isIso_iff_conductor_eq_top, ← ν.conductorOpen_eq_top_iff_isIso, ← Opens.coe_eq_univ,
    coe_conductorOpen_fromNormalization, Scheme.normalLocus_eq_univ_iff]

end IntegralScheme

section AffineNormalization

/-- The affine normalization morphism `Spec (integralClosure R (FractionRing R)) ⟶ Spec R` of a
commutative ring `R` in its total ring of fractions `FractionRing R`. -/
@[expose]
noncomputable def affineNormalizationHom (R : Type u) [CommRing R] :
    Spec (.of (integralClosure R (FractionRing R))) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R (FractionRing R))))

/-- Definitional unfolding of `AlgebraicGeometry.affineNormalizationHom`. -/
theorem affineNormalizationHom_def (R : Type u) [CommRing R] :
    affineNormalizationHom R =
      Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R (FractionRing R)))) := rfl

/-- For every commutative ring `R`, `affineNormalizationHom R` is an integral morphism. -/
instance isIntegralHom_affineNormalizationHom (R : Type u) [CommRing R] :
    IsIntegralHom (affineNormalizationHom R) :=
  IsIntegralHom.SpecMap_iff.mpr (RingHom.isIntegral_algebraMap_integralClosure R (FractionRing R))

/-- For every commutative ring `R`, `affineNormalizationHom R` is scheme-theoretically dominant. -/
instance isSchemeTheoreticallyDominant_affineNormalizationHom (R : Type u) [CommRing R] :
    IsSchemeTheoreticallyDominant (affineNormalizationHom R) := by
  rw [affineNormalizationHom_def, isSchemeTheoreticallyDominant_SpecMap_iff]
  intro a b hab
  exact IsFractionRing.injective R (FractionRing R) (by
    simpa [← IsScalarTower.algebraMap_apply R (integralClosure R (FractionRing R))
      (FractionRing R)] using
      congrArg (algebraMap (integralClosure R (FractionRing R)) (FractionRing R)) hab)

/-- For every commutative ring `R`, `affineNormalizationHom R` is surjective. -/
instance surjective_affineNormalizationHom (R : Type u) [CommRing R] :
    Surjective (affineNormalizationHom R) :=
  surjective_of_isDominant_of_isClosed_range (affineNormalizationHom R)
    ((affineNormalizationHom R).isClosedMap.isClosed_range)

/-- When `R` satisfies `TauCeti.Ring.IsN1`, `affineNormalizationHom R` is finite. -/
instance isFinite_affineNormalizationHom (R : Type u) [CommRing R] [TauCeti.Ring.IsN1 R] :
    IsFinite (affineNormalizationHom R) := by
  have : Module.Finite R (integralClosure R (FractionRing R)) :=
    TauCeti.Ring.IsN1.finite_integralClosure_fractionRing
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- For any reduced Noetherian commutative ring `R`,
`Spec (.of (integralClosure R (FractionRing R)))` is a normal scheme. -/
scoped instance isNormalScheme_spec_integralClosure_fractionRing (R : Type u) [CommRing R]
    [_root_.IsReduced R] [IsNoetherianRing R] :
    TauCeti.AlgebraicGeometry.IsNormalScheme
      (Spec (.of (integralClosure R (FractionRing R)))) := by
  let E := FractionRing R
  let C := integralClosure R E
  have : IsIntegrallyClosedIn C E := IsIntegrallyClosedIn.of_isIntegralClosure (R := R)
  have : IsArtinianRing E := _root_.IsFractionRing.isArtinianRing_of_isReduced R E
  have : _root_.IsReduced E := _root_.IsLocalization.isReduced (nonZeroDivisors R) E
  exact (TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff_forall_localization (.of C)).mpr
    fun Q _ ↦
      ⟨IsIntegrallyClosedIn.isDomain_localization_atPrime E Q,
        IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime E Q⟩

/-- For `φ : A ⟶ B` in `CommRingCat` with finite `Spec.map φ`, `(Spec.map φ).conductor` is
generated by `(TauCeti.Algebra.conductor A B).map (Scheme.ΓSpecIso A).inv.hom`. -/
theorem conductor_SpecMap {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsFinite (Spec.map φ)] :
    (Spec.map φ).conductor =
      Scheme.IdealSheafData.ofIdealTop
        ((let _ := φ.hom.toAlgebra; TauCeti.Algebra.conductor A B).map
          (Scheme.ΓSpecIso A).inv.hom) := by
  rw [(Spec.map φ).conductor_of_isAffine]
  congr 1
  let : Algebra A B := φ.hom.toAlgebra
  let : Algebra Γ(Spec A, ⊤) Γ(Spec B, ⊤) := (Spec.map φ).appTop.hom.toAlgebra
  let eA : A ≃+* Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  let eB : B ≃+* Γ(Spec B, ⊤) := (Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv
  have hnat : (Scheme.ΓSpecIso A).inv ≫ (Spec.map φ).appTop = φ ≫ (Scheme.ΓSpecIso B).inv :=
    (Scheme.ΓSpecIso_inv_naturality φ).symm
  have hcomm : ∀ a : A, (Spec.map φ).appTop (eA a) = eB (φ a) := fun a ↦
    ConcreteCategory.congr_hom hnat a
  ext s
  obtain ⟨a, rfl⟩ := eA.surjective s
  have hmem : a ∈ TauCeti.Algebra.conductor A B ↔
      eA a ∈ TauCeti.Algebra.conductor Γ(Spec A, ⊤) Γ(Spec B, ⊤) := by
    rw [TauCeti.Algebra.mem_conductor_iff, TauCeti.Algebra.mem_conductor_iff]
    refine ⟨fun h y ↦ ?_, fun h b ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := eB.surjective y
      obtain ⟨c, hc⟩ := h b
      refine ⟨eA c, ?_⟩
      change (Spec.map φ).appTop (eA c) = (Spec.map φ).appTop (eA a) * eB b
      rw [hcomm c, hcomm a, ← map_mul]
      exact congrArg eB hc
    · obtain ⟨y, hy⟩ := h (eB b)
      obtain ⟨c, rfl⟩ := eA.surjective y
      refine ⟨c, eB.injective ?_⟩
      have hy' : (Spec.map φ).appTop (eA c) = (Spec.map φ).appTop (eA a) * eB b := hy
      rwa [hcomm c, hcomm a, ← map_mul] at hy'
  have hmap : eA a ∈ Ideal.map (Scheme.ΓSpecIso A).inv.hom (TauCeti.Algebra.conductor A B) ↔
      a ∈ TauCeti.Algebra.conductor A B := by
    rw [Ideal.mem_map_iff_of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).2]
    exact ⟨fun ⟨c, hc, hca⟩ ↦ eA.injective hca ▸ hc, fun ha ↦ ⟨a, ha, rfl⟩⟩
  exact hmem.symm.trans hmap.symm

/-- For `φ : A ⟶ B` in `CommRingCat` with finite `Spec.map φ`, the support of
`(Spec.map φ).conductor` equals `PrimeSpectrum.zeroLocus (TauCeti.Algebra.conductor A B)`. -/
theorem coe_support_conductor_SpecMap {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsFinite (Spec.map φ)] :
    (((Spec.map φ).conductor.support : Closeds (Spec A)) : Set (Spec A)) =
      PrimeSpectrum.zeroLocus
        ((let _ := φ.hom.toAlgebra; TauCeti.Algebra.conductor A B) : Set A) := by
  let I : Ideal A := let _ := φ.hom.toAlgebra; TauCeti.Algebra.conductor A B
  have hcond : (Spec.map φ).conductor =
      Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso A).inv.hom) :=
    conductor_SpecMap φ
  change ((Spec.map φ).conductor.support : Set (Spec A)) = PrimeSpectrum.zeroLocus (I : Set A)
  rw [hcond, Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus, ← Ideal.coe_comap,
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv)]

/-- For `φ : A ⟶ B` in `CommRingCat` with finite `Spec.map φ`, `(Spec.map φ).conductorOpen` equals
`(PrimeSpectrum.zeroLocus (TauCeti.Algebra.conductor A B))ᶜ`. -/
theorem coe_conductorOpen_SpecMap {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsFinite (Spec.map φ)] :
    ((Spec.map φ).conductorOpen : Set (Spec A)) =
      (PrimeSpectrum.zeroLocus
        ((let _ := φ.hom.toAlgebra; TauCeti.Algebra.conductor A B) : Set A))ᶜ := by
  rw [(Spec.map φ).coe_conductorOpen, coe_support_conductor_SpecMap]
  rfl

/-- For any reduced Noetherian N-1 commutative ring `R`, `(affineNormalizationHom R).conductorOpen`
equals `(Spec (.of R)).normalLocus`. -/
theorem coe_conductorOpen_affineNormalizationHom (R : Type u) [CommRing R] [_root_.IsReduced R]
    [IsNoetherianRing R] [TauCeti.Ring.IsN1 R] :
    ((affineNormalizationHom R).conductorOpen : Set (Spec (.of R))) =
      (Spec (.of R)).normalLocus := by
  let φ : CommRingCat.of R ⟶ CommRingCat.of (integralClosure R (FractionRing R)) :=
    CommRingCat.ofHom (algebraMap R (integralClosure R (FractionRing R)))
  have : IsFinite (Spec.map φ) := isFinite_affineNormalizationHom R
  have hcond : (let _ := φ.hom.toAlgebra;
      (TauCeti.Algebra.conductor (CommRingCat.of R)
        (CommRingCat.of (integralClosure R (FractionRing R))) : Set R)) =
      (_root_.Ring.conductorIdeal R : Set R) := by
    ext a
    change a ∈ @TauCeti.Algebra.conductor R (integralClosure R (FractionRing R)) _ _
        φ.hom.toAlgebra ↔ a ∈ _root_.Ring.conductorIdeal R
    rw [@TauCeti.Algebra.mem_conductor_iff R (integralClosure R (FractionRing R)) _ _
      φ.hom.toAlgebra, _root_.Ring.conductorIdeal_def, TauCeti.Algebra.mem_conductor_iff]
    rfl
  change ((Spec.map φ).conductorOpen : Set (Spec (.of R))) = (Spec (.of R)).normalLocus
  rw [coe_conductorOpen_SpecMap φ, Scheme.normalLocus_Spec, hcond,
    _root_.Ring.normalLocus_eq_compl_zeroLocus_conductorIdeal R]

/-- For any reduced Noetherian N-1 commutative ring `R`, the support of
`(affineNormalizationHom R).conductor` equals `(Spec (.of R)).normalLocusᶜ`. -/
theorem support_conductor_affineNormalizationHom (R : Type u) [CommRing R] [_root_.IsReduced R]
    [IsNoetherianRing R] [TauCeti.Ring.IsN1 R] :
    (((affineNormalizationHom R).conductor.support : Closeds (Spec (.of R))) :
        Set (Spec (.of R))) =
      (Spec (.of R)).normalLocusᶜ := by
  rw [← coe_conductorOpen_affineNormalizationHom R, Scheme.Hom.coe_conductorOpen, compl_compl]

end AffineNormalization

end AlgebraicGeometry

namespace NodeAlgebra

open CategoryTheory AlgebraicGeometry Polynomial TopologicalSpace TauCeti.NodeAlgebra
open TauCeti (NodeAlgebra)
open scoped nonZeroDivisors

universe u

section SplitNodeCommRing

variable (R : Type u) [CommRing R]

/-- The affine scheme morphism `Spec (R[X] × R[X]) ⟶ Spec (NodeAlgebra R 0)` induced by the split
nodal branch map `branchMap R : NodeAlgebra R 0 →ₐ[R] R[X] × R[X]`. -/
@[expose]
noncomputable def branchSpecHom :
    Spec (.of (R[X] × R[X])) ⟶ Spec (.of (NodeAlgebra R 0)) :=
  Spec.map (CommRingCat.ofHom (branchMap R).toRingHom)

/-- Definitional unfolding of `NodeAlgebra.branchSpecHom`. -/
theorem branchSpecHom_def :
    branchSpecHom R = Spec.map (CommRingCat.ofHom (branchMap R).toRingHom) := rfl

/-- Over any commutative ring `R`, `branchSpecHom R` is finite. -/
instance isFinite_branchSpecHom : IsFinite (branchSpecHom R) :=
  (IsFinite.SpecMap_iff _).mpr (finite_branchMap R)

/-- Over any commutative ring `R`, `branchSpecHom R` is scheme-theoretically dominant. -/
instance isSchemeTheoreticallyDominant_branchSpecHom :
    IsSchemeTheoreticallyDominant (branchSpecHom R) :=
  (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr (branchMap_injective R)

/-- Over any commutative ring `R`, `branchSpecHom R` is surjective. -/
instance surjective_branchSpecHom : Surjective (branchSpecHom R) :=
  surjective_of_isDominant_of_isClosed_range (branchSpecHom R)
    ((branchSpecHom R).isClosedMap.isClosed_range)

/-- Over any commutative ring `R`, the conductor ideal of `branchMap R` in `NodeAlgebra R 0`
equals `jacobianIdeal (0 : R)`. -/
theorem conductor_branchMap_eq_jacobianIdeal :
    (let _ := (branchMap R).toRingHom.toAlgebra;
      TauCeti.Algebra.conductor (NodeAlgebra R 0) (R[X] × R[X])) =
      jacobianIdeal (0 : R) := by
  let _ := (branchMap R).toRingHom.toAlgebra
  ext a
  rw [TauCeti.Algebra.mem_conductor_iff, ← comap_branchConductor_eq_jacobianIdeal R,
    Ideal.mem_comap, mem_branchConductor_iff]
  exact ⟨fun h q ↦ h q, fun h q ↦ h q⟩

/-- Over any commutative ring `R`, `(branchSpecHom R).conductor` is generated by the global-section
image of `jacobianIdeal (0 : R)`. -/
theorem conductor_branchSpecHom :
    (branchSpecHom R).conductor =
      Scheme.IdealSheafData.ofIdealTop
        ((jacobianIdeal (0 : R)).map
          (Scheme.ΓSpecIso (.of (NodeAlgebra R 0))).inv.hom) := by
  let φ : CommRingCat.of (NodeAlgebra R 0) ⟶ CommRingCat.of (R[X] × R[X]) :=
    CommRingCat.ofHom (branchMap R).toRingHom
  have : IsFinite (Spec.map φ) := isFinite_branchSpecHom R
  have hcond : (let _ := φ.hom.toAlgebra;
      TauCeti.Algebra.conductor (CommRingCat.of (NodeAlgebra R 0))
        (CommRingCat.of (R[X] × R[X]))) = jacobianIdeal (0 : R) :=
    conductor_branchMap_eq_jacobianIdeal R
  change (Spec.map φ).conductor = _
  rw [AlgebraicGeometry.conductor_SpecMap φ, hcond]

/-- Over any commutative ring `R`, the closed support of `(branchSpecHom R).conductor` equals
`PrimeSpectrum.zeroLocus (jacobianIdeal (0 : R))`. -/
theorem support_conductor_branchSpecHom :
    (((branchSpecHom R).conductor.support : Closeds (Spec (.of (NodeAlgebra R 0)))) :
        Set (Spec (.of (NodeAlgebra R 0)))) =
      PrimeSpectrum.zeroLocus (jacobianIdeal (0 : R) : Set (NodeAlgebra R 0)) := by
  let φ : CommRingCat.of (NodeAlgebra R 0) ⟶ CommRingCat.of (R[X] × R[X]) :=
    CommRingCat.ofHom (branchMap R).toRingHom
  have : IsFinite (Spec.map φ) := isFinite_branchSpecHom R
  have hcond : (let _ := φ.hom.toAlgebra;
      (TauCeti.Algebra.conductor (CommRingCat.of (NodeAlgebra R 0))
        (CommRingCat.of (R[X] × R[X])) : Set (NodeAlgebra R 0))) =
      (jacobianIdeal (0 : R) : Set (NodeAlgebra R 0)) :=
    congrArg SetLike.coe (conductor_branchMap_eq_jacobianIdeal R)
  change (((Spec.map φ).conductor.support : Closeds (Spec (.of (NodeAlgebra R 0)))) :
    Set (Spec (.of (NodeAlgebra R 0)))) = _
  rw [AlgebraicGeometry.coe_support_conductor_SpecMap φ, hcond]

/-- Over any commutative ring `R`, `(branchSpecHom R).conductorOpen` equals
`(PrimeSpectrum.zeroLocus (jacobianIdeal (0 : R)))ᶜ`. -/
theorem coe_conductorOpen_branchSpecHom :
    ((branchSpecHom R).conductorOpen : Set (Spec (.of (NodeAlgebra R 0)))) =
      (PrimeSpectrum.zeroLocus (jacobianIdeal (0 : R) : Set (NodeAlgebra R 0)))ᶜ := by
  rw [(branchSpecHom R).coe_conductorOpen, support_conductor_branchSpecHom]
  rfl

/-- Evaluation `origin R : NodeAlgebra R 0 →ₐ[R] R` at the split node is surjective over any
commutative ring `R`. -/
theorem origin_surjective : Function.Surjective (origin R) :=
  fun r ↦ ⟨algebraMap R (NodeAlgebra R 0) r, (origin R).commutes r⟩

section Nontrivial

variable [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, `jacobianIdeal (0 : R) ≠ ⊤`. -/
theorem jacobianIdeal_zero_ne_top : jacobianIdeal (0 : R) ≠ ⊤ := by
  rw [← ker_origin R]
  intro htop
  have h1 : origin R 1 = 0 := RingHom.mem_ker.mp (htop ▸ Submodule.mem_top)
  rw [map_one] at h1
  exact one_ne_zero h1

/-- Over any nontrivial commutative ring `R`, `(branchSpecHom R).conductor ≠ ⊤`. -/
theorem conductor_branchSpecHom_ne_top : (branchSpecHom R).conductor ≠ ⊤ := by
  intro htop
  have heq := congrArg Scheme.IdealSheafData.equivOfIsAffine
    ((conductor_branchSpecHom R).symm.trans htop)
  simp only [Scheme.IdealSheafData.equivOfIsAffine_apply, Scheme.IdealSheafData.ofIdealTop_ideal,
    homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id,
    Scheme.IdealSheafData.ideal_top, Pi.top_apply] at heq
  have hj : jacobianIdeal (0 : R) = ⊤ := by
    rw [← Ideal.comap_map_of_bijective (I := jacobianIdeal (0 : R))
      (Scheme.ΓSpecIso (.of (NodeAlgebra R 0))).inv.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (NodeAlgebra R 0))).inv),
      heq, Ideal.comap_top]
  exact jacobianIdeal_zero_ne_top R hj

/-- Over any nontrivial commutative ring `R`, `branchSpecHom R` is not an isomorphism. -/
theorem not_isIso_branchSpecHom : ¬ IsIso (branchSpecHom R) := by
  rw [(branchSpecHom R).isIso_iff_conductor_eq_top]
  exact conductor_branchSpecHom_ne_top R

/-- Over any nontrivial commutative ring `R`, `(branchSpecHom R).conductorOpen ≠ ⊤`. -/
theorem conductorOpen_branchSpecHom_ne_top : (branchSpecHom R).conductorOpen ≠ ⊤ :=
  mt (branchSpecHom R).conductorOpen_eq_top_iff_isIso.mp (not_isIso_branchSpecHom R)

/-- Over any nontrivial commutative ring `R`, `Spec (.of (R[X] × R[X]))` is not preconnected. -/
theorem not_preconnectedSpace_spec_prod_polynomial :
    ¬ PreconnectedSpace (Spec (.of (R[X] × R[X]))) := by
  intro hconn
  let U : Set (Spec (.of (R[X] × R[X]))) :=
    ((PrimeSpectrum.basicOpen ((1, 0) : R[X] × R[X]) : Opens (PrimeSpectrum (R[X] × R[X]))) :
      Set (PrimeSpectrum (R[X] × R[X])))
  let V : Set (Spec (.of (R[X] × R[X]))) :=
    ((PrimeSpectrum.basicOpen ((0, 1) : R[X] × R[X]) : Opens (PrimeSpectrum (R[X] × R[X]))) :
      Set (PrimeSpectrum (R[X] × R[X])))
  have hUopen : IsOpen U := (PrimeSpectrum.basicOpen ((1, 0) : R[X] × R[X])).isOpen
  have hVopen : IsOpen V := (PrimeSpectrum.basicOpen ((0, 1) : R[X] × R[X])).isOpen
  have hcov : (Set.univ : Set (Spec (.of (R[X] × R[X])))) ⊆ U ∪ V := by
    intro p _
    by_contra hp
    rw [Set.mem_union, not_or] at hp
    have h10 : ((1, 0) : R[X] × R[X]) ∈ p.asIdeal := not_not.mp hp.1
    have h01 : ((0, 1) : R[X] × R[X]) ∈ p.asIdeal := not_not.mp hp.2
    have h1 : (1 : R[X] × R[X]) ∈ p.asIdeal := by
      have hone : ((1, 0) : R[X] × R[X]) + (0, 1) = 1 := by ext <;> simp
      exact hone ▸ p.asIdeal.add_mem h10 h01
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one p.asIdeal).mpr h1)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R[X]
  have hm_prime : m.IsPrime := hm.isPrime
  have hUnonempty : (Set.univ ∩ U).Nonempty := by
    let p₁ : Spec (.of (R[X] × R[X])) := ⟨Ideal.prod m ⊤, Ideal.isPrime_ideal_prod_top⟩
    refine ⟨p₁, Set.mem_univ _, ?_⟩
    change ((1, 0) : R[X] × R[X]) ∉ p₁.asIdeal
    rw [Ideal.mem_prod]
    exact fun h ↦ hm.ne_top ((Ideal.eq_top_iff_one m).mpr h.1)
  have hVnonempty : (Set.univ ∩ V).Nonempty := by
    let p₂ : Spec (.of (R[X] × R[X])) := ⟨Ideal.prod ⊤ m, Ideal.isPrime_ideal_prod_top'⟩
    refine ⟨p₂, Set.mem_univ _, ?_⟩
    change ((0, 1) : R[X] × R[X]) ∉ p₂.asIdeal
    rw [Ideal.mem_prod]
    exact fun h ↦ hm.ne_top ((Ideal.eq_top_iff_one m).mpr h.2)
  obtain ⟨p, -, hpUV⟩ := hconn.isPreconnected_univ U V hUopen hVopen hcov hUnonempty hVnonempty
  have hmul : ((1, 0) : R[X] × R[X]) * (0, 1) ∉ p.asIdeal :=
    p.isPrime.mul_notMem hpUV.1 hpUV.2
  have hzero : ((1, 0) : R[X] × R[X]) * (0, 1) = 0 := by ext <;> simp
  exact hmul (hzero ▸ p.asIdeal.zero_mem)

/-- Over any nontrivial commutative ring `R`, `Spec (.of (R[X] × R[X]))` is disconnected. -/
theorem not_connectedSpace_spec_prod_polynomial :
    ¬ ConnectedSpace (Spec (.of (R[X] × R[X]))) :=
  fun h ↦ not_preconnectedSpace_spec_prod_polynomial R h.toPreconnectedSpace

end Nontrivial

end SplitNodeCommRing

section SplitNodeDomain

private lemma isNormalScheme_spec_prod (A B : Type u) [CommRing A] [CommRing B]
    [TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of A))]
    [TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of B))] :
    TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of (A × B))) := by
  have hcoprod : TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of A) ⨿ Spec (.of B)) := by
    rw [TauCeti.AlgebraicGeometry.isNormalScheme_iff_openCover
      (coprodOpenCover.{u, 0} (Spec (.of A)) (Spec (.of B)))]
    rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> dsimp [coprodOpenCover] <;> infer_instance
  exact TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion
    (inv (coprodSpec A B))

variable (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

/-- Over an integrally closed domain `R`, `Spec (.of (R[X] × R[X]))` is a normal scheme. -/
scoped instance isNormalScheme_spec_prod_polynomial :
    TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of (R[X] × R[X]))) :=
  isNormalScheme_spec_prod R[X] R[X]

private noncomputable def nodeIntegralClosureAlgEquiv :
    let _ : Algebra (NodeAlgebra R 0) (R[X] × R[X]) := (branchMap R).toRingHom.toAlgebra
    integralClosure (NodeAlgebra R 0) (FractionRing (NodeAlgebra R 0)) ≃ₐ[NodeAlgebra R 0]
      (R[X] × R[X]) := by
  let A := NodeAlgebra R 0
  let F := FractionRing R[X]
  let : Algebra A (R[X] × R[X]) := (branchMap R).toRingHom.toAlgebra
  let : Algebra A (F × F) := (branchFractionMap R F).toAlgebra
  let : Algebra (R[X] × R[X]) (F × F) :=
    ((algebraMap R[X] F).prodMap (algebraMap R[X] F)).toAlgebra
  have : IsScalarTower A (R[X] × R[X]) (F × F) :=
    IsScalarTower.of_algebraMap_eq' (branchFractionMap_def R F)
  have : IsFractionRing A (F × F) := isFractionRing_branchFractionMap R F
  have : IsIntegralClosure (R[X] × R[X]) A (F × F) :=
    isIntegralClosure_branchFractionMap R F
  exact (IsLocalization.algEquiv A⁰ (FractionRing A) (F × F)).mapIntegralClosure.trans
    (IsIntegralClosure.equiv A (integralClosure A (F × F)) (F × F) (R[X] × R[X]))

/-- Over an integrally closed domain `R`, the canonical ring isomorphism identifying
`integralClosure (NodeAlgebra R 0) (FractionRing (NodeAlgebra R 0))` with `R[X] × R[X]`. -/
noncomputable def nodeIntegralClosureEquiv :
    integralClosure (NodeAlgebra R 0) (FractionRing (NodeAlgebra R 0)) ≃+* (R[X] × R[X]) :=
  let _ : Algebra (NodeAlgebra R 0) (R[X] × R[X]) := (branchMap R).toRingHom.toAlgebra
  (nodeIntegralClosureAlgEquiv R).toRingEquiv

/-- `nodeIntegralClosureEquiv R` intertwines the canonical algebra map with `branchMap R`. -/
@[simp]
theorem nodeIntegralClosureEquiv_algebraMap (a : NodeAlgebra R 0) :
    nodeIntegralClosureEquiv R (algebraMap (NodeAlgebra R 0) _ a) = branchMap R a := by
  let _ : Algebra (NodeAlgebra R 0) (R[X] × R[X]) := (branchMap R).toRingHom.toAlgebra
  exact (nodeIntegralClosureAlgEquiv R).commutes a

/-- `(nodeIntegralClosureEquiv R).symm` sends `branchMap R a` to `algebraMap (NodeAlgebra R 0) _ a`.
-/
@[simp]
theorem nodeIntegralClosureEquiv_symm_branchMap (a : NodeAlgebra R 0) :
    (nodeIntegralClosureEquiv R).symm (branchMap R a) = algebraMap (NodeAlgebra R 0) _ a := by
  apply (nodeIntegralClosureEquiv R).injective
  rw [RingEquiv.apply_symm_apply, nodeIntegralClosureEquiv_algebraMap]

/-- Over an integrally closed domain `R`, `NodeAlgebra R 0` satisfies `TauCeti.Ring.IsN1`. -/
theorem isN1_nodeAlgebra : TauCeti.Ring.IsN1 (NodeAlgebra R 0) := by
  let _ : Algebra (NodeAlgebra R 0) (R[X] × R[X]) := (branchMap R).toRingHom.toAlgebra
  have : Module.Finite (NodeAlgebra R 0) (R[X] × R[X]) := finite_branchMap R
  exact ⟨Module.Finite.equiv (nodeIntegralClosureAlgEquiv R).symm.toLinearEquiv⟩

/-- Over an integrally closed domain `R`, the canonical scheme isomorphism between
`Spec (.of (integralClosure (NodeAlgebra R 0) (FractionRing (NodeAlgebra R 0))))` and
`Spec (.of (R[X] × R[X]))` induced by `nodeIntegralClosureEquiv R`. -/
@[expose]
noncomputable def branchSpecIso :
    Spec (.of (integralClosure (NodeAlgebra R 0) (FractionRing (NodeAlgebra R 0)))) ≅
      Spec (.of (R[X] × R[X])) :=
  (Scheme.Spec.mapIso (nodeIntegralClosureEquiv R).toCommRingCatIso.op).symm

/-- Definitional unfolding of `NodeAlgebra.branchSpecIso`. -/
theorem branchSpecIso_def :
    branchSpecIso R =
      (Scheme.Spec.mapIso (nodeIntegralClosureEquiv R).toCommRingCatIso.op).symm := rfl

/-- Forward morphism of `NodeAlgebra.branchSpecIso`. -/
theorem branchSpecIso_hom :
    (branchSpecIso R).hom =
      Spec.map (CommRingCat.ofHom (nodeIntegralClosureEquiv R).symm.toRingHom) := rfl

/-- Inverse morphism of `NodeAlgebra.branchSpecIso`. -/
theorem branchSpecIso_inv :
    (branchSpecIso R).inv =
      Spec.map (CommRingCat.ofHom (nodeIntegralClosureEquiv R).toRingHom) := rfl

/-- Compatibility of `(branchSpecIso R).hom` with `branchSpecHom R` and
`affineNormalizationHom (NodeAlgebra R 0)`. -/
@[reassoc (attr := simp)]
theorem branchSpecIso_hom_branchSpecHom :
    (branchSpecIso R).hom ≫ branchSpecHom R =
      AlgebraicGeometry.affineNormalizationHom (NodeAlgebra R 0) := by
  rw [branchSpecIso_hom, branchSpecHom_def,
    AlgebraicGeometry.affineNormalizationHom_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact nodeIntegralClosureEquiv_symm_branchMap R a

/-- Compatibility of `(branchSpecIso R).inv` with `affineNormalizationHom (NodeAlgebra R 0)` and
`branchSpecHom R`. -/
@[reassoc (attr := simp)]
theorem branchSpecIso_inv_affineNormalizationHom :
    (branchSpecIso R).inv ≫ AlgebraicGeometry.affineNormalizationHom (NodeAlgebra R 0) =
      branchSpecHom R := by
  rw [Iso.inv_comp_eq, branchSpecIso_hom_branchSpecHom]

end SplitNodeDomain

section SplitNodeField

variable (k : Type u) [Field k]

/-- Over a field `k`, `jacobianIdeal (0 : k)` is a maximal ideal of `NodeAlgebra k 0`. -/
theorem isMaximal_jacobianIdeal_zero : (jacobianIdeal (0 : k)).IsMaximal := by
  rw [← ker_origin k]
  exact RingHom.ker_isMaximal_of_surjective (origin k).toRingHom (origin_surjective k)

/-- The closed singular node point `(x̄, ȳ)` of `Spec (.of (NodeAlgebra k 0))` over a field `k`. -/
@[expose]
noncomputable def nodePoint : Spec (.of (NodeAlgebra k 0)) :=
  ⟨jacobianIdeal (0 : k), (isMaximal_jacobianIdeal_zero k).isPrime⟩

/-- Definitional unfolding of `NodeAlgebra.nodePoint`. -/
theorem nodePoint_def :
    nodePoint k = ⟨jacobianIdeal (0 : k), (isMaximal_jacobianIdeal_zero k).isPrime⟩ := rfl

/-- The underlying prime ideal of `nodePoint k` is `jacobianIdeal (0 : k)`. -/
@[simp]
theorem asIdeal_nodePoint : (nodePoint k).asIdeal = jacobianIdeal (0 : k) := rfl

/-- Over a field `k`, `PrimeSpectrum.zeroLocus (jacobianIdeal (0 : k))` equals `{nodePoint k}`. -/
theorem zeroLocus_jacobianIdeal_eq_singleton :
    PrimeSpectrum.zeroLocus (jacobianIdeal (0 : k) : Set (NodeAlgebra k 0)) = {nodePoint k} := by
  have := isMaximal_jacobianIdeal_zero k
  exact PrimeSpectrum.zeroLocus_eq_singleton (jacobianIdeal (0 : k))

/-- Over a field `k`, `(branchSpecHom k).conductorOpen` coincides with
`(Spec (.of (NodeAlgebra k 0))).normalLocus`. -/
theorem coe_conductorOpen_branchSpecHom_eq_normalLocus :
    ((branchSpecHom k).conductorOpen : Set (Spec (.of (NodeAlgebra k 0)))) =
      (Spec (.of (NodeAlgebra k 0))).normalLocus := by
  let A := NodeAlgebra k 0
  have : _root_.IsReduced A := isReduced_of_injective (branchMap k) (branchMap_injective k)
  have : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  have : TauCeti.Ring.IsN1 A := isN1_nodeAlgebra k
  have hcondIdeal : _root_.Ring.conductorIdeal A = jacobianIdeal (0 : k) := by
    rw [_root_.Ring.conductorIdeal_def]
    ext a
    rw [TauCeti.Algebra.mem_conductor_iff, ← conductor_branchMap_eq_jacobianIdeal k]
    change (∀ b : integralClosure A (FractionRing A), ∃ c : A, algebraMap A _ c =
        algebraMap A _ a * b) ↔
      a ∈ @TauCeti.Algebra.conductor A (k[X] × k[X]) _ _ (branchMap k).toRingHom.toAlgebra
    rw [@TauCeti.Algebra.mem_conductor_iff A (k[X] × k[X]) _ _ (branchMap k).toRingHom.toAlgebra]
    refine ⟨fun h q ↦ ?_, fun h b ↦ ?_⟩
    · obtain ⟨c, hc⟩ := h ((nodeIntegralClosureEquiv k).symm q)
      have hc' := congrArg (nodeIntegralClosureEquiv k) hc
      rw [nodeIntegralClosureEquiv_algebraMap, map_mul, nodeIntegralClosureEquiv_algebraMap,
        RingEquiv.apply_symm_apply] at hc'
      exact ⟨c, hc'⟩
    · obtain ⟨c, hc⟩ := h (nodeIntegralClosureEquiv k b)
      exact ⟨c, (nodeIntegralClosureEquiv k).injective (by
        rw [nodeIntegralClosureEquiv_algebraMap, map_mul, nodeIntegralClosureEquiv_algebraMap]
        exact hc)⟩
  rw [coe_conductorOpen_branchSpecHom k, Scheme.normalLocus_Spec,
    _root_.Ring.normalLocus_eq_compl_zeroLocus_conductorIdeal A, hcondIdeal]

/-- Over a field `k`, `(branchSpecHom k).conductorOpen` equals `{nodePoint k}ᶜ`. -/
theorem coe_conductorOpen_branchSpecHom_eq_compl_singleton :
    ((branchSpecHom k).conductorOpen : Set (Spec (.of (NodeAlgebra k 0)))) = {nodePoint k}ᶜ :=
  (coe_conductorOpen_branchSpecHom k).trans
    (congrArg compl (zeroLocus_jacobianIdeal_eq_singleton k))

/-- Over a field `k`, `(Spec (.of (NodeAlgebra k 0))).normalLocus` equals
`(PrimeSpectrum.zeroLocus (jacobianIdeal (0 : k)))ᶜ`. -/
theorem normalLocus_spec_nodeAlgebra_eq_compl_zeroLocus :
    (Spec (.of (NodeAlgebra k 0))).normalLocus =
      (PrimeSpectrum.zeroLocus (jacobianIdeal (0 : k) : Set (NodeAlgebra k 0)))ᶜ := by
  rw [← coe_conductorOpen_branchSpecHom_eq_normalLocus k, coe_conductorOpen_branchSpecHom k]

/-- Over a field `k`, `(Spec (.of (NodeAlgebra k 0))).normalLocus` equals `{nodePoint k}ᶜ`. -/
theorem normalLocus_spec_nodeAlgebra_eq_compl_singleton :
    (Spec (.of (NodeAlgebra k 0))).normalLocus = {nodePoint k}ᶜ :=
  (normalLocus_spec_nodeAlgebra_eq_compl_zeroLocus k).trans
    (congrArg compl (zeroLocus_jacobianIdeal_eq_singleton k))

end SplitNodeField

end NodeAlgebra

namespace AlgebraicGeometry

section Witnesses

/-- Domain-authentic positive witness: `(affineNormalizationHom ℤ).conductorOpen = ⊤` on the
nontrivial scheme `Spec (.of ℤ)`. -/
theorem conductorOpen_affineNormalizationHom_int :
    (affineNormalizationHom ℤ).conductorOpen = ⊤ := by
  rw [← Opens.coe_eq_univ, coe_conductorOpen_affineNormalizationHom ℤ,
    Scheme.normalLocus_spec_int_eq_univ]

/-- Domain-authentic positive witness: `(affineNormalizationHom ℤ).conductor = ⊤` on the
nontrivial scheme `Spec (.of ℤ)`. -/
theorem conductor_affineNormalizationHom_int :
    (affineNormalizationHom ℤ).conductor = ⊤ := by
  rw [← (affineNormalizationHom ℤ).isIso_iff_conductor_eq_top,
    ← (affineNormalizationHom ℤ).conductorOpen_eq_top_iff_isIso]
  exact conductorOpen_affineNormalizationHom_int

/-- Non-vacuity witness: there exists a finite, scheme-theoretically dominant morphism `f : X ⟶ Y`
into a nontrivial scheme `Y` (`Spec (.of ℤ)`) with `f.conductor = ⊤` and `f.conductorOpen = ⊤`. -/
theorem exists_nontrivial_conductor_eq_top :
    ∃ (X Y : Scheme.{0}) (f : X ⟶ Y) (_ : Nontrivial Y) (_ : IsFinite f)
      (_ : IsSchemeTheoreticallyDominant f),
      f.conductor = ⊤ ∧ f.conductorOpen = ⊤ :=
  ⟨_, Spec (.of ℤ), affineNormalizationHom ℤ, AlgebraicGeometry.nontrivial_spec_int, inferInstance,
    inferInstance, conductor_affineNormalizationHom_int, conductorOpen_affineNormalizationHom_int⟩

/-- Non-tautology witness: there exists a finite, scheme-theoretically dominant morphism `f : X ⟶ Y`
into a nontrivial scheme `Y` (`Spec (.of (TauCeti.NodeAlgebra ℚ 0))`) with `f.conductor ≠ ⊤` and
`f.conductorOpen ≠ ⊤`. -/
theorem exists_nontrivial_conductor_ne_top :
    ∃ (X Y : Scheme.{0}) (f : X ⟶ Y) (_ : Nontrivial Y) (_ : IsFinite f)
      (_ : IsSchemeTheoreticallyDominant f),
      f.conductor ≠ ⊤ ∧ f.conductorOpen ≠ ⊤ :=
  ⟨_, Spec (.of (TauCeti.NodeAlgebra ℚ 0)), NodeAlgebra.branchSpecHom ℚ,
    Scheme.nontrivial_spec_nodeAlgebra_rat, inferInstance, inferInstance,
    NodeAlgebra.conductor_branchSpecHom_ne_top ℚ,
    NodeAlgebra.conductorOpen_branchSpecHom_ne_top ℚ⟩

end Witnesses

end AlgebraicGeometry

namespace TauCeti.NodeAlgebra

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
export _root_.NodeAlgebra (branchSpecHom branchSpecHom_def isFinite_branchSpecHom
  isSchemeTheoreticallyDominant_branchSpecHom surjective_branchSpecHom
  conductor_branchMap_eq_jacobianIdeal conductor_branchSpecHom support_conductor_branchSpecHom
  coe_conductorOpen_branchSpecHom origin_surjective jacobianIdeal_zero_ne_top
  conductor_branchSpecHom_ne_top not_isIso_branchSpecHom conductorOpen_branchSpecHom_ne_top
  not_preconnectedSpace_spec_prod_polynomial not_connectedSpace_spec_prod_polynomial
  isNormalScheme_spec_prod_polynomial nodeIntegralClosureEquiv nodeIntegralClosureEquiv_algebraMap
  nodeIntegralClosureEquiv_symm_branchMap isN1_nodeAlgebra branchSpecIso branchSpecIso_def
  branchSpecIso_hom branchSpecIso_inv branchSpecIso_hom_branchSpecHom
  branchSpecIso_hom_branchSpecHom_assoc branchSpecIso_inv_affineNormalizationHom
  branchSpecIso_inv_affineNormalizationHom_assoc isMaximal_jacobianIdeal_zero nodePoint
  nodePoint_def asIdeal_nodePoint zeroLocus_jacobianIdeal_eq_singleton
  coe_conductorOpen_branchSpecHom_eq_normalLocus
  coe_conductorOpen_branchSpecHom_eq_compl_singleton
  normalLocus_spec_nodeAlgebra_eq_compl_zeroLocus
  normalLocus_spec_nodeAlgebra_eq_compl_singleton)

end TauCeti.NodeAlgebra

end
