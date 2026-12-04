module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MarkedIdeal
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NodeResolution
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Flat Base Change of Blowups, Colon Commutation, and Étale Singular-Locus Invariance

This module develops center-congruence and flat base-change isomorphisms for blowups, morphism
property lifting along `Scheme.IdealSheafData.blowupMap`, divisibility-guarded pullback of
controlled and marked transforms along arbitrary scheme morphisms (including closed immersions of
maximal-contact hypersurfaces), flat pullback commutation for ideal intersections, finite-type
colons, saturations, and unconditional blowup transforms, étale invariance of pointwise vanishing
orders and singular loci, and Kollár's non-flat sharpness counterexamples on `𝔸²_ℚ` (Bierstone and
Milman 1997, §4, Włodarczyk 2005, §3.4, and Kollár 2007, Props. 3.19 and 3.60 and Ex. 3.19.1).

## Main declarations

* `AlgebraicGeometry.MaximalContactBlowup.FlatTransform`:
  `blowupCongr`, `blowupCongr_hom_blowupToBase`, `blowupCongr_inv_blowupToBase`,
  `blowupCongr_refl`, `blowupCongr_symm`, `blowupCongr_trans`, `blowupBaseChangeIso`,
  `blowupBaseChangeIso_hom`, `blowupBaseChangeIso_hom_fst`, `blowupBaseChangeIso_hom_snd`,
  `blowupBaseChangeIso_inv_comp_fst`, `blowupBaseChangeIso_inv_comp_snd`, `isIso_blowupMap`,
  `blowupMapIso`, `blowupMapIso_hom`, `blowupMapIso_hom_blowupToBase`,
  `blowupMapIso_inv_blowupToBase`, `blowupMap_id`, `blowupMap_comp`, `flat_blowupMap`,
  `universallyOpen_blowupMap`, `smooth_blowupMap`, `etale_blowupMap`,
  `comap_exceptionalIdealSheaf_blowupMap`, `comap_totalTransform_blowupMap`,
  `isPermissibleCenter_comap`, `comap_controlledTransform_blowupMap_of_totalTransform_le`,
  `comap_controlledTransform_blowupMap_of_le_pow`,
  `comap_markedTransform_blowupMap_of_totalTransform_le`,
  `comap_markedTransform_blowupMap_of_isPermissibleCenter`, `map_inf_of_flat`,
  `map_colon_singleton_of_flat`, `map_colon_of_fg_of_flat`, `comap_inf_of_flat`,
  `comap_colon_of_flat`, `comap_saturation_of_flat`,
  `comap_controlledTransform_blowupMap_of_flat`, `comap_strictTransform_blowupMap_of_flat`,
  `comap_markedTransform_blowupMap_of_flat`, `orderAt_le_orderAt_comap`,
  `preimage_singularLocus_subset_comap`, `orderAt_comap_of_etale`,
  `singularLocus_comap_of_etale`, `isResolved_comap_of_etale`,
  `isResolved_comap_iff_of_etale_of_surjective`,
  `preimage_blowupMap_singularLocus_markedTransform_of_etale`, `blowupCongr_witness_specInt`,
  `blowupCongr_witness_affinePlane`, `blowupBaseChangeIso_witness_specInt`,
  `blowupBaseChangeIso_witness_affinePlane`, `blowupMapIso_witness_specInt`,
  `blowupMapIso_witness_affinePlane`, `affinePlaneYZeroι`,
  `isClosedImmersion_affinePlaneYZeroι`, `not_isPullback_blowupMap_affinePlaneYZero`,
  `not_isIso_blowupBaseChangeHom_affinePlaneYZero`, `affinePlaneParabolaIdealSheaf`,
  `controlledTransform_comap_ne_comap_controlledTransform_affinePlaneYZero`,
  `strictTransform_comap_ne_comap_strictTransform_affinePlaneYZero`,
  `markedTransform_comap_ne_comap_markedTransform_affinePlaneYZero`.
-/

@[expose] public section
universe u
open CategoryTheory CategoryTheory.Limits IsLocalRing MorphismProperty TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.Localization reesAlgebra
open scoped Polynomial

namespace AlgebraicGeometry.MaximalContactBlowup.FlatTransform

/-! ### 1. Center Congruence, Flat Base-Change Isomorphism, and Isomorphism Blowup Lifts -/
section Definitions
variable {X Y : Scheme.{u}}

/-- Canonical scheme isomorphism `C₁.blowup ≅ C₂.blowup` over `X` induced by `h : C₁ = C₂`
(`\label{def:mcb_ftr_blowup_base_change}`). -/
noncomputable def blowupCongr {C₁ C₂ : X.IdealSheafData} (h : C₁ = C₂) :
    C₁.blowup ≅ C₂.blowup where
  hom := C₂.blowupLift C₁.blowupToBase (h ▸ C₁.isEffectiveCartier_comap_blowupToBase)
  inv := C₁.blowupLift C₂.blowupToBase (h.symm ▸ C₂.isEffectiveCartier_comap_blowupToBase)
  hom_inv_id := C₁.blowup_hom_ext (by simp)
    (by simpa using C₁.isEffectiveCartier_comap_blowupToBase)
  inv_hom_id := C₂.blowup_hom_ext (by simp)
    (by simpa using C₂.isEffectiveCartier_comap_blowupToBase)

/-- `(blowupCongr h).hom` commutes with `blowupToBase` (`\label{def:mcb_ftr_blowup_base_change}`).
-/
@[reassoc (attr := simp)] theorem blowupCongr_hom_blowupToBase {C₁ C₂ : X.IdealSheafData}
    (h : C₁ = C₂) : (blowupCongr h).hom ≫ C₂.blowupToBase = C₁.blowupToBase :=
  C₂.blowupLift_blowupToBase _ _

/-- `(blowupCongr h).inv` commutes with `blowupToBase` (`\label{def:mcb_ftr_blowup_base_change}`).
-/
@[reassoc (attr := simp)] theorem blowupCongr_inv_blowupToBase {C₁ C₂ : X.IdealSheafData}
    (h : C₁ = C₂) : (blowupCongr h).inv ≫ C₁.blowupToBase = C₂.blowupToBase :=
  C₁.blowupLift_blowupToBase _ _

/-- `blowupCongr` on `rfl` is `Iso.refl` (`\label{def:mcb_ftr_blowup_base_change}`). -/
@[simp] theorem blowupCongr_refl (C : X.IdealSheafData) :
    blowupCongr (rfl : C = C) = Iso.refl C.blowup := by
  ext1
  exact C.blowup_hom_ext (by simp) (by simpa using C.isEffectiveCartier_comap_blowupToBase)

/-- Symmetry of `blowupCongr` (`\label{def:mcb_ftr_blowup_base_change}`). -/
@[simp] theorem blowupCongr_symm {C₁ C₂ : X.IdealSheafData} (h : C₁ = C₂) :
    (blowupCongr h).symm = blowupCongr h.symm := rfl

/-- Transitivity of `blowupCongr` (`\label{def:mcb_ftr_blowup_base_change}`). -/
theorem blowupCongr_trans {C₁ C₂ C₃ : X.IdealSheafData} (h₁₂ : C₁ = C₂) (h₂₃ : C₂ = C₃) :
    blowupCongr (h₁₂.trans h₂₃) = (blowupCongr h₁₂).trans (blowupCongr h₂₃) := by
  ext1
  exact C₃.blowup_hom_ext (by simp)
    (by simpa [← h₁₂, ← h₂₃] using C₁.isEffectiveCartier_comap_blowupToBase)

/-- **Flat blowup base-change isomorphism**: `(C.comap g).blowup ≅ pullback g C.blowupToBase` for
flat `g : Y ⟶ X` (`\label{def:mcb_ftr_blowup_base_change}`). -/
noncomputable def blowupBaseChangeIso (C : X.IdealSheafData) (g : Y ⟶ X) [Flat g] :
    (C.comap g).blowup ≅ pullback g C.blowupToBase :=
  asIso (C.blowupBaseChangeHom g)

/-- Forward morphism of `blowupBaseChangeIso C g` (`\label{def:mcb_ftr_blowup_base_change}`). -/
@[simp] theorem blowupBaseChangeIso_hom (C : X.IdealSheafData) (g : Y ⟶ X) [Flat g] :
    (blowupBaseChangeIso C g).hom = C.blowupBaseChangeHom g := rfl

/-- First projection of `blowupBaseChangeIso C g` (`\label{def:mcb_ftr_blowup_base_change}`). -/
@[reassoc] theorem blowupBaseChangeIso_hom_fst (C : X.IdealSheafData) (g : Y ⟶ X)
    [Flat g] : (blowupBaseChangeIso C g).hom ≫ pullback.fst g C.blowupToBase =
      (C.comap g).blowupToBase := C.blowupBaseChangeHom_fst g

/-- Second projection of `blowupBaseChangeIso C g` (`\label{def:mcb_ftr_blowup_base_change}`). -/
@[reassoc] theorem blowupBaseChangeIso_hom_snd (C : X.IdealSheafData) (g : Y ⟶ X)
    [Flat g] : (blowupBaseChangeIso C g).hom ≫ pullback.snd g C.blowupToBase = C.blowupMap g :=
  C.blowupBaseChangeHom_snd g

/-- `(blowupBaseChangeIso C g).inv` followed by `(C.comap g).blowupToBase`
(`\label{def:mcb_ftr_blowup_base_change}`). -/
@[reassoc (attr := simp)] theorem blowupBaseChangeIso_inv_comp_fst (C : X.IdealSheafData)
    (g : Y ⟶ X) [Flat g] : (blowupBaseChangeIso C g).inv ≫ (C.comap g).blowupToBase =
      pullback.fst g C.blowupToBase := by
  rw [← blowupBaseChangeIso_hom_fst C g, Iso.inv_hom_id_assoc]

/-- `(blowupBaseChangeIso C g).inv` followed by `C.blowupMap g`
(`\label{def:mcb_ftr_blowup_base_change}`). -/
@[reassoc (attr := simp)] theorem blowupBaseChangeIso_inv_comp_snd (C : X.IdealSheafData)
    (g : Y ⟶ X) [Flat g] :
    (blowupBaseChangeIso C g).inv ≫ C.blowupMap g = pullback.snd g C.blowupToBase := by
  rw [← blowupBaseChangeIso_hom_snd C g, Iso.inv_hom_id_assoc]

/-- `C.blowupMap g` is an isomorphism whenever `g : Y ⟶ X` is an isomorphism
(`\label{def:mcb_ftr_blowup_base_change}`). -/
theorem isIso_blowupMap (C : X.IdealSheafData) (g : Y ⟶ X) [IsIso g] :
    IsIso (C.blowupMap g) := by
  rw [← C.blowupBaseChangeHom_snd g]
  infer_instance
attribute [local instance] isIso_blowupMap

/-- Scheme isomorphism `(C.comap α.hom).blowup ≅ C.blowup` induced by `α : Y ≅ X`
(`\label{def:mcb_ftr_blowup_base_change}`). -/
noncomputable def blowupMapIso (C : X.IdealSheafData) (α : Y ≅ X) :
    (C.comap α.hom).blowup ≅ C.blowup :=
  asIso (C.blowupMap α.hom)

/-- Forward morphism of `blowupMapIso C α` (`\label{def:mcb_ftr_blowup_base_change}`). -/
@[simp] theorem blowupMapIso_hom (C : X.IdealSheafData) (α : Y ≅ X) :
    (blowupMapIso C α).hom = C.blowupMap α.hom := rfl

/-- `blowupMapIso C α` commutes with `blowupToBase` and `α.hom`
(`\label{def:mcb_ftr_blowup_base_change}`). -/
@[reassoc] theorem blowupMapIso_hom_blowupToBase (C : X.IdealSheafData) (α : Y ≅ X) :
    (blowupMapIso C α).hom ≫ C.blowupToBase = (C.comap α.hom).blowupToBase ≫ α.hom :=
  C.blowupMap_blowupToBase α.hom

/-- `(blowupMapIso C α).inv` commutes with `blowupToBase` and `α.inv`
(`\label{def:mcb_ftr_blowup_base_change}`). -/
@[reassoc (attr := simp)] theorem blowupMapIso_inv_blowupToBase (C : X.IdealSheafData) (α : Y ≅ X) :
    (blowupMapIso C α).inv ≫ (C.comap α.hom).blowupToBase = C.blowupToBase ≫ α.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, blowupMapIso_hom_blowupToBase, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
end Definitions

/-! ### 2. Functoriality of `blowupMap` and Divisibility-Guarded Transform Pullback -/
section FunctorialityAndDivisibility
variable {X Y Z : Scheme.{u}}

/-- `C.blowupMap (𝟙 X)` equals `(blowupCongr (C.comap_id)).hom`
(`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
theorem blowupMap_id (C : X.IdealSheafData) :
    C.blowupMap (𝟙 X) = (blowupCongr (Scheme.IdealSheafData.comap_id C)).hom :=
  (C.eq_blowupMap (𝟙 X) (by simp)).symm

/-- Composition law for `blowupMap` along `f : Z ⟶ Y` and `g : Y ⟶ X`
(`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
theorem blowupMap_comp (C : X.IdealSheafData) (f : Z ⟶ Y) (g : Y ⟶ X) :
    C.blowupMap (f ≫ g) =
      (blowupCongr (C.comap_comp f g)).hom ≫ (C.comap g).blowupMap f ≫ C.blowupMap g := by
  symm
  refine C.eq_blowupMap (f ≫ g) ?_
  rw [Category.assoc, Category.assoc, C.blowupMap_blowupToBase g,
    reassoc_of% ((C.comap g).blowupMap_blowupToBase f),
    reassoc_of% (blowupCongr_hom_blowupToBase (C.comap_comp f g))]

/-- `C.blowupMap g` is flat (`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
theorem flat_blowupMap (C : X.IdealSheafData) (g : Y ⟶ X) [Flat g] : Flat (C.blowupMap g) :=
  MorphismProperty.of_isPullback (C.isPullback_blowupMap_of_flat g) ‹_›
attribute [local instance] flat_blowupMap

/-- `C.blowupMap g` is universally open for flat universally open `g`
(`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
theorem universallyOpen_blowupMap (C : X.IdealSheafData) (g : Y ⟶ X) [Flat g]
    [UniversallyOpen g] : UniversallyOpen (C.blowupMap g) :=
  MorphismProperty.of_isPullback (C.isPullback_blowupMap_of_flat g) ‹_›
attribute [local instance] universallyOpen_blowupMap

/-- `C.blowupMap g` is smooth for smooth `g`
(`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
theorem smooth_blowupMap (C : X.IdealSheafData) (g : Y ⟶ X) [Smooth g] :
    Smooth (C.blowupMap g) :=
  MorphismProperty.of_isPullback (C.isPullback_blowupMap_of_flat g) ‹_›
attribute [local instance] smooth_blowupMap

/-- `C.blowupMap g` is étale for étale `g`
(`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
theorem etale_blowupMap (C : X.IdealSheafData) (g : Y ⟶ X) [Etale g] :
    Etale (C.blowupMap g) :=
  MorphismProperty.of_isPullback (C.isPullback_blowupMap_of_flat g) ‹_›
attribute [local instance] etale_blowupMap

/-- Unconditional pullback of `exceptionalIdealSheaf` along `C.blowupMap g`
(`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
@[scoped simp, grind =] theorem comap_exceptionalIdealSheaf_blowupMap (C : X.IdealSheafData)
    (g : Y ⟶ X) : C.exceptionalIdealSheaf.comap (C.blowupMap g) =
      (C.comap g).exceptionalIdealSheaf := by
  rw [Scheme.IdealSheafData.exceptionalIdealSheaf_def,
    Scheme.IdealSheafData.exceptionalIdealSheaf_def]
  exact C.comap_comap_blowupMap g

/-- Unconditional pullback of `totalTransform` along `C.blowupMap g`
(`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
@[scoped simp, grind =] theorem comap_totalTransform_blowupMap (C I : X.IdealSheafData)
    (g : Y ⟶ X) :
    (C.totalTransform I).comap (C.blowupMap g) = (C.comap g).totalTransform (I.comap g) := by
  rw [Scheme.IdealSheafData.totalTransform_def, Scheme.IdealSheafData.totalTransform_def,
    ← Scheme.IdealSheafData.comap_comp, C.blowupMap_blowupToBase g,
    Scheme.IdealSheafData.comap_comp]

/-- Algebraic permissibility pulls back along any scheme morphism `g : Y ⟶ X`
(`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
theorem isPermissibleCenter_comap {M : MarkedIdeal X} {C : X.IdealSheafData}
    (hC : M.IsPermissibleCenter C) (g : Y ⟶ X) : (M.comap g).IsPermissibleCenter (C.comap g) := by
  rw [MarkedIdeal.isPermissibleCenter_iff, MarkedIdeal.comap_ideal, MarkedIdeal.comap_mult]
  exact (Scheme.IdealSheafData.comap_mono g (MarkedIdeal.isPermissibleCenter_iff.mp hC)).trans_eq
    (C.comap_pow g M.mult)

/-- **Divisibility-guarded controlled-transform commutation (Kollár 2007, Prop. 3.60(1))**: for an
arbitrary morphism `g : Y ⟶ X`, `C.totalTransform I ≤ C.exceptionalIdealSheaf ^ b` implies
`(C.controlledTransform I b).comap (C.blowupMap g) = (C.comap g).controlledTransform (I.comap g) b`
(`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
theorem comap_controlledTransform_blowupMap_of_totalTransform_le {C I : X.IdealSheafData} {b : ℕ}
    (g : Y ⟶ X) (hle : C.totalTransform I ≤ C.exceptionalIdealSheaf ^ b) :
    (C.controlledTransform I b).comap (C.blowupMap g) =
      (C.comap g).controlledTransform (I.comap g) b := by
  have hfac := (C.totalTransform_le_pow_iff_eq_mul_controlledTransform I b).mp hle
  have hpull := congrArg (Scheme.IdealSheafData.comap · (C.blowupMap g)) hfac
  rw [comap_totalTransform_blowupMap, Scheme.IdealSheafData.totalTransform_def,
    Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
    comap_exceptionalIdealSheaf_blowupMap] at hpull
  rw [Scheme.IdealSheafData.controlledTransform_def (C := C.comap g), hpull]
  exact (((C.comap g).isEffectiveCartier_exceptionalIdealSheaf_pow b).colon_mul_self_left _).symm

/-- Specialization of `comap_controlledTransform_blowupMap_of_totalTransform_le` to `I ≤ C ^ b`
(`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
theorem comap_controlledTransform_blowupMap_of_le_pow {C I : X.IdealSheafData} {b : ℕ}
    (g : Y ⟶ X) (h : I ≤ C ^ b) :
    (C.controlledTransform I b).comap (C.blowupMap g) =
      (C.comap g).controlledTransform (I.comap g) b :=
  comap_controlledTransform_blowupMap_of_totalTransform_le g <| by
    rw [Scheme.IdealSheafData.totalTransform_def, Scheme.IdealSheafData.exceptionalIdealSheaf_def,
      ← Scheme.IdealSheafData.comap_pow]
    exact Scheme.IdealSheafData.comap_mono C.blowupToBase h

/-- Divisibility-guarded marked-transform commutation along arbitrary `g : Y ⟶ X`
(`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
theorem comap_markedTransform_blowupMap_of_totalTransform_le {M : MarkedIdeal X}
    {C : X.IdealSheafData} (g : Y ⟶ X)
    (hle : C.totalTransform M.ideal ≤ C.exceptionalIdealSheaf ^ M.mult) :
    (M.markedTransform C).comap (C.blowupMap g) = (M.comap g).markedTransform (C.comap g) :=
  MarkedIdeal.ext (comap_controlledTransform_blowupMap_of_totalTransform_le g hle) rfl

/-- Permissible centers commute with `markedTransform` along arbitrary `g : Y ⟶ X`
(`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
theorem comap_markedTransform_blowupMap_of_isPermissibleCenter {M : MarkedIdeal X}
    {C : X.IdealSheafData} (g : Y ⟶ X) (hC : M.IsPermissibleCenter C) :
    (M.markedTransform C).comap (C.blowupMap g) = (M.comap g).markedTransform (C.comap g) :=
  MarkedIdeal.ext
    (comap_controlledTransform_blowupMap_of_le_pow g (MarkedIdeal.isPermissibleCenter_iff.mp hC))
    rfl
end FunctorialityAndDivisibility
attribute [local instance] isIso_blowupMap flat_blowupMap universallyOpen_blowupMap
  smooth_blowupMap etale_blowupMap

/-! ### 3. Flat Colon Commutation, Unconditional Flat Transform Pullback, and Étale Order -/
section FlatColonAndEtaleOrder

private lemma exists_sum_smul_of_mem_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal R} {z : S} (hz : z ∈ I.map (algebraMap R S)) :
    ∃ (κ : Type) (_ : Fintype κ) (r : κ → R) (u : κ → S),
      (∀ i, r i ∈ I) ∧ z = ∑ i, r i • u i := by
  rw [Ideal.map] at hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨r₀, hr₀, rfl⟩
    exact ⟨Unit, inferInstance, fun _ ↦ r₀, fun _ ↦ 1, fun _ ↦ hr₀, by simp [Algebra.smul_def]⟩
  · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i ↦ i.elim, by simp⟩
  · rintro x y _ _ ⟨κ₁, _, r₁, u₁, hr₁, rfl⟩ ⟨κ₂, _, r₂, u₂, hr₂, rfl⟩
    refine ⟨κ₁ ⊕ κ₂, inferInstance, Sum.elim r₁ r₂, Sum.elim u₁ u₂, ?_, ?_⟩
    · rintro (i | j)
      · exact hr₁ i
      · exact hr₂ j
    · simp [Fintype.sum_sum_type]
  · rintro c x _ ⟨κ, _, r, u, hr, rfl⟩
    refine ⟨κ, inferInstance, r, fun i ↦ c * u i, hr, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Algebra.smul_def, smul_eq_mul, mul_left_comm]

/-- **Flat base change of ideal intersections**: `(I ⊓ J) S = I S ⊓ J S` for flat `S` over `R`
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem map_inf_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (I J : Ideal R) :
    (I ⊓ J).map (algebraMap R S) = I.map (algebraMap R S) ⊓ J.map (algebraMap R S) := by
  refine le_antisymm (le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right)) ?_
  rintro z ⟨hzI, hzJ⟩
  obtain ⟨κ₁, _, r₁, u₁, hr₁, hsum₁⟩ := exists_sum_smul_of_mem_map hzI
  obtain ⟨κ₂, _, r₂, u₂, hr₂, hsum₂⟩ := exists_sum_smul_of_mem_map hzJ
  let f : κ₁ ⊕ κ₂ → R := Sum.elim r₁ (-r₂)
  let x : κ₁ ⊕ κ₂ → S := Sum.elim u₁ u₂
  have hrel : ∑ i, f i • x i = 0 := by simp [f, x, Fintype.sum_sum_type, ← hsum₁, ← hsum₂]
  obtain ⟨k, a, y, hx, hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  let b : Fin k → R := fun j ↦ ∑ m : κ₁, r₁ m * a (Sum.inl m) j
  have hbIJ (j : Fin k) : b j ∈ I ⊓ J := by
    refine ⟨I.sum_mem fun m _ ↦ I.mul_mem_right _ (hr₁ m), ?_⟩
    have hj := hf j
    simp only [f, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib] at hj
    have hbeq : b j = ∑ n : κ₂, r₂ n * a (Sum.inr n) j :=
      sub_eq_zero.mp (by simpa [b, sub_eq_add_neg] using hj)
    rw [hbeq]
    exact J.sum_mem fun n _ ↦ J.mul_mem_right _ (hr₂ n)
  have hz_eq : z = ∑ j : Fin k, algebraMap R S (b j) * y j := by
    calc
      z = ∑ m : κ₁, r₁ m • u₁ m := hsum₁
      _ = ∑ m : κ₁, r₁ m • ∑ j : Fin k, a (Sum.inl m) j • y j :=
        Finset.sum_congr rfl fun m _ ↦ congrArg (r₁ m • ·) (hx (Sum.inl m))
      _ = ∑ m : κ₁, ∑ j : Fin k, (r₁ m * a (Sum.inl m) j) • y j := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (mul_smul _ _ _).symm
      _ = ∑ j : Fin k, b j • y j := by
        rw [Finset.sum_comm]
        simp [b, Finset.sum_smul]
      _ = ∑ j : Fin k, algebraMap R S (b j) * y j := by simp [Algebra.smul_def]
  rw [hz_eq]
  exact Submodule.sum_mem _ fun j _ ↦
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hbIJ j))

/-- **Flat base change of singleton colon ideals**
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem map_colon_singleton_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (I : Ideal R) (d : R) :
    (I.colon ({d} : Set R)).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon ({algebraMap R S d} : Set S) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, Submodule.mem_colon_singleton]
    have hrd : r * d ∈ I := Submodule.mem_colon_singleton.mp hr
    simpa [map_mul] using Ideal.mem_map_of_mem (algebraMap R S) hrd
  · intro s hs
    have hsd : d • s ∈ I.map (algebraMap R S) := by
      rw [Algebra.smul_def, mul_comm]
      exact Submodule.mem_colon_singleton.mp hs
    obtain ⟨κ, _, r, u, hr, hsum⟩ := exists_sum_smul_of_mem_map hsd
    let f : Option κ → R := fun o ↦ Option.casesOn o d fun m ↦ -r m
    let x : Option κ → S := fun o ↦ Option.casesOn o s u
    have hrel : ∑ i, f i • x i = 0 := by simp [f, x, Fintype.sum_option, hsum]
    obtain ⟨k, a, y, hx, hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
    have ha0 (j : Fin k) : a none j ∈ I.colon ({d} : Set R) := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      have hj := hf j
      simp only [f, Fintype.sum_option, neg_mul, Finset.sum_neg_distrib] at hj
      have heq : a none j * d = ∑ m : κ, r m * a (some m) j := by
        rw [mul_comm]
        exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hj)
      rw [heq]
      exact I.sum_mem fun m _ ↦ I.mul_mem_right _ (hr m)
    have hs_eq : s = ∑ j : Fin k, algebraMap R S (a none j) * y j := by
      simpa [x, Algebra.smul_def] using hx none
    rw [hs_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (ha0 j))

private lemma ideal_colon_sup {A : Type*} [CommRing A] (K L₁ L₂ : Ideal A) :
    K.colon (↑(L₁ ⊔ L₂) : Set A) = K.colon (L₁ : Set A) ⊓ K.colon (L₂ : Set A) := by
  ext x
  simp only [Submodule.mem_colon, SetLike.mem_coe, Ideal.mem_inf]
  refine ⟨fun h ↦ ⟨fun u hu ↦ h u (Ideal.mem_sup_left hu),
    fun v hv ↦ h v (Ideal.mem_sup_right hv)⟩, fun ⟨h₁, h₂⟩ w hw ↦ ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
  simpa [smul_eq_mul, mul_add] using K.add_mem (h₁ u hu) (h₂ v hv)

/-- **Flat base change of finitely generated colon ideals**
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem map_colon_of_fg_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (I : Ideal R) {J : Ideal R} (hJ : J.FG) :
    (I.colon (J : Set R)).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon (J.map (algebraMap R S) : Set S) := by
  classical
  obtain ⟨F, hF⟩ := hJ
  have hspan (G : Finset R) :
      (I.colon (Ideal.span (G : Set R) : Set R)).map (algebraMap R S) =
        (I.map (algebraMap R S)).colon
          ((Ideal.span (G : Set R)).map (algebraMap R S) : Set S) := by
    induction G using Finset.induction_on with
    | empty =>
      simp only [Finset.coe_empty, Ideal.span_empty, Ideal.map_bot]
      have htopR : I.colon (⊥ : Ideal R) = ⊤ := eq_top_iff.mpr fun _ _ ↦
        Submodule.mem_colon.mpr fun _ hb ↦ by simp [Ideal.mem_bot.mp hb]
      have htopS : (I.map (algebraMap R S)).colon (⊥ : Ideal S) = ⊤ :=
        eq_top_iff.mpr fun _ _ ↦ Submodule.mem_colon.mpr fun _ hb ↦ by simp [Ideal.mem_bot.mp hb]
      rw [htopR, htopS, Ideal.map_top]
    | insert d G hdG ih =>
      have hsupR : Ideal.span ((insert d G : Finset R) : Set R) =
          Ideal.span ({d} : Set R) ⊔ Ideal.span (G : Set R) := by
        rw [Finset.coe_insert, ← Set.singleton_union, Ideal.span_union]
      have hd_map : (Ideal.span ({d} : Set R)).map (algebraMap R S) =
          Ideal.span ({algebraMap R S d} : Set S) := by
        rw [Ideal.map_span, Set.image_singleton]
      rw [hsupR, ideal_colon_sup I (Ideal.span {d}) (Ideal.span G), map_inf_of_flat, ih,
        Ideal.map_sup, ideal_colon_sup (I.map (algebraMap R S)), hd_map, Ideal.colon_span,
        Ideal.colon_span, map_colon_singleton_of_flat]
  simpa only [hF] using hspan F

variable {X Y : Scheme.{u}}

/-- **Flat pullback of ideal-sheaf intersections**: `(I ⊓ J).comap f = I.comap f ⊓ J.comap f`
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem comap_inf_of_flat (I J : X.IdealSheafData) (f : Y ⟶ X) [Flat f] :
    (I ⊓ J).comap f = I.comap f ⊓ J.comap f := by
  have hex (y : Y) : ∃ (U : X.affineOpens) (V : Y.affineOpens),
      y ∈ V.1 ∧ V.1 ≤ f ⁻¹ᵁ U.1 := by
    obtain ⟨U, hU, hfy, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f y))
    obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := f ⁻¹ᵁ U) hfy
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hyV, hVU⟩
  choose U V hyV hVU using hex
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun y ↦ V y)
    (eq_top_iff.mpr fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hyV y⟩) fun y ↦ ?_
  let _ : Algebra Γ(X, U y) Γ(Y, V y) := (f.appLE (U y).1 (V y).1 (hVU y)).hom.toAlgebra
  have : Module.Flat Γ(X, U y) Γ(Y, V y) := f.flat_appLE (U y).2 (V y).2 (hVU y)
  rw [Scheme.IdealSheafData.ideal_comap_of_le (I ⊓ J) f (U y) (V y) (hVU y),
    Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, Scheme.IdealSheafData.ideal_inf, Pi.inf_apply,
    Scheme.IdealSheafData.ideal_comap_of_le I f (U y) (V y) (hVU y),
    Scheme.IdealSheafData.ideal_comap_of_le J f (U y) (V y) (hVU y)]
  exact map_inf_of_flat (I.ideal (U y)) (J.ideal (U y))

/-- **Flat pullback of colon ideal sheaves** for finite-type `J.sheaf`
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem comap_colon_of_flat (I J : X.IdealSheafData) [J.sheaf.IsFiniteType] (f : Y ⟶ X)
    [Flat f] : (I.colon J).comap f = (I.comap f).colon (J.comap f) := by
  have : (J.comap f).sheaf.IsFiniteType := Scheme.IdealSheafData.isFiniteType_sheaf_comap J f
  have hex (y : Y) : ∃ (U : X.affineOpens) (V : Y.affineOpens),
      y ∈ V.1 ∧ V.1 ≤ f ⁻¹ᵁ U.1 := by
    obtain ⟨U, hU, hfy, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f y))
    obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := f ⁻¹ᵁ U) hfy
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hyV, hVU⟩
  choose U V hyV hVU using hex
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun y ↦ V y)
    (eq_top_iff.mpr fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hyV y⟩) fun y ↦ ?_
  let _ : Algebra Γ(X, U y) Γ(Y, V y) := (f.appLE (U y).1 (V y).1 (hVU y)).hom.toAlgebra
  have : Module.Flat Γ(X, U y) Γ(Y, V y) := f.flat_appLE (U y).2 (V y).2 (hVU y)
  have hfg : (J.ideal (U y)).FG := Scheme.IdealSheafData.fg_ideal_of_isFiniteType_sheaf J (U y)
  rw [Scheme.IdealSheafData.ideal_comap_of_le (I.colon J) f (U y) (V y) (hVU y),
    Scheme.IdealSheafData.ideal_colon_of_isFiniteType_sheaf,
    Scheme.IdealSheafData.ideal_colon_of_isFiniteType_sheaf,
    Scheme.IdealSheafData.ideal_comap_of_le I f (U y) (V y) (hVU y),
    Scheme.IdealSheafData.ideal_comap_of_le J f (U y) (V y) (hVU y)]
  exact map_colon_of_fg_of_flat (I.ideal (U y)) hfg

/-- **Flat pullback of saturation ideal sheaves** for finite-type `J.sheaf`
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem comap_saturation_of_flat (I J : X.IdealSheafData) [J.sheaf.IsFiniteType] (f : Y ⟶ X)
    [Flat f] : (I.saturation J).comap f = (I.comap f).saturation (J.comap f) := by
  rw [Scheme.IdealSheafData.saturation_def, Scheme.IdealSheafData.saturation_def,
    (Scheme.IdealSheafData.map_gc f).l_iSup]
  refine iSup_congr fun n ↦ ?_
  have : (J ^ n).sheaf.IsFiniteType := Scheme.IdealSheafData.isFiniteType_sheaf_pow J n
  rw [comap_colon_of_flat I (J ^ n) f, Scheme.IdealSheafData.comap_pow]

/-- **Unconditional flat commutation of controlled transforms (Kollár 2007, Prop. 3.19)**
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem comap_controlledTransform_blowupMap_of_flat (C I : X.IdealSheafData) (b : ℕ)
    (g : Y ⟶ X) [Flat g] :
    (C.controlledTransform I b).comap (C.blowupMap g) =
      (C.comap g).controlledTransform (I.comap g) b := by
  have : (C.exceptionalIdealSheaf ^ b).sheaf.IsFiniteType :=
    (C.isEffectiveCartier_exceptionalIdealSheaf_pow b).isFiniteType_sheaf
  rw [Scheme.IdealSheafData.controlledTransform_def, Scheme.IdealSheafData.controlledTransform_def,
    comap_colon_of_flat _ _ (C.blowupMap g), ← Scheme.IdealSheafData.totalTransform_def,
    comap_totalTransform_blowupMap, Scheme.IdealSheafData.totalTransform_def,
    Scheme.IdealSheafData.comap_pow, comap_exceptionalIdealSheaf_blowupMap]

/-- **Unconditional flat commutation of strict transforms (Kollár 2007, Prop. 3.19)**
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem comap_strictTransform_blowupMap_of_flat (C I : X.IdealSheafData) (g : Y ⟶ X) [Flat g] :
    (C.strictTransform I).comap (C.blowupMap g) = (C.comap g).strictTransform (I.comap g) := by
  rw [Scheme.IdealSheafData.strictTransform_def, Scheme.IdealSheafData.strictTransform_def,
    comap_saturation_of_flat _ _ (C.blowupMap g), ← Scheme.IdealSheafData.totalTransform_def,
    comap_totalTransform_blowupMap, Scheme.IdealSheafData.totalTransform_def,
    comap_exceptionalIdealSheaf_blowupMap]

/-- **Unconditional flat commutation of marked transforms (Włodarczyk 2005, §3.4)**
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem comap_markedTransform_blowupMap_of_flat (M : MarkedIdeal X) (C : X.IdealSheafData)
    (g : Y ⟶ X) [Flat g] :
    (M.markedTransform C).comap (C.blowupMap g) = (M.comap g).markedTransform (C.comap g) :=
  MarkedIdeal.ext (comap_controlledTransform_blowupMap_of_flat C M.ideal M.mult g) rfl

/-- Pointwise local vanishing order is nondecreasing under pullback along `g : Y ⟶ X`
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem orderAt_le_orderAt_comap (I : X.IdealSheafData) (g : Y ⟶ X) (y : Y) :
    I.orderAt (g y) ≤ (I.comap g).orderAt y := by
  refine ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_
  rw [Scheme.IdealSheafData.natCast_le_orderAt_iff] at hn ⊢
  rw [I.stalkIdeal_comap g y]
  have hmax : (maximalIdeal (X.presheaf.stalk (g y))).map (g.stalkMap y).hom ≤
      maximalIdeal (Y.presheaf.stalk y) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    rw [mem_maximalIdeal, mem_nonunits_iff] at ha
    exact fun hu ↦ ha (isUnit_of_map_unit (g.stalkMap y).hom a hu)
  exact (Ideal.map_mono hn).trans ((Ideal.map_pow _ _ n).trans_le (pow_le_pow_left₀ bot_le hmax n))

/-- `g ⁻¹' M.singularLocus ⊆ (M.comap g).singularLocus` for any morphism `g : Y ⟶ X`
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem preimage_singularLocus_subset_comap (M : MarkedIdeal X) (g : Y ⟶ X) :
    g ⁻¹' M.singularLocus ⊆ (M.comap g).singularLocus := fun y hy ↦ by
  rw [MarkedIdeal.mem_singularLocus_iff, MarkedIdeal.comap_mult, MarkedIdeal.comap_ideal]
  exact (MarkedIdeal.mem_singularLocus_iff.mp hy).trans (orderAt_le_orderAt_comap M.ideal g y)

/-- **Étale invariance of pointwise vanishing order**
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem orderAt_comap_of_etale (I : X.IdealSheafData) (g : Y ⟶ X) [Etale g] (y : Y) :
    (I.comap g).orderAt y = I.orderAt (g y) := by
  refine le_antisymm ?_ (orderAt_le_orderAt_comap I g y)
  refine ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_
  rw [Scheme.IdealSheafData.natCast_le_orderAt_iff] at hn ⊢
  let _ : Algebra (X.presheaf.stalk (g y)) (Y.presheaf.stalk y) := (g.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap (X.presheaf.stalk (g y)) (Y.presheaf.stalk y)) :=
    g.isLocalHom_stalkMap_toAlgebra y
  have : Module.Flat (X.presheaf.stalk (g y)) (Y.presheaf.stalk y) := Flat.stalkMap g y
  have : Module.FaithfullyFlat (X.presheaf.stalk (g y)) (Y.presheaf.stalk y) :=
    .of_flat_of_isLocalHom
  have hmax : maximalIdeal (Y.presheaf.stalk y) =
      (maximalIdeal (X.presheaf.stalk (g y))).map
        (algebraMap (X.presheaf.stalk (g y)) (Y.presheaf.stalk y)) :=
    (g.map_maximalIdeal_stalkMap_of_formallyUnramified y).symm
  rw [I.stalkIdeal_comap g y] at hn
  change (I.stalkIdeal (g y)).map (algebraMap (X.presheaf.stalk (g y)) (Y.presheaf.stalk y)) ≤ _
    at hn
  rw [hmax, ← Ideal.map_pow] at hn
  have hcomap :=
    Ideal.comap_mono (f := algebraMap (X.presheaf.stalk (g y)) (Y.presheaf.stalk y)) hn
  rwa [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.comap_map_eq_self_of_faithfullyFlat]
    at hcomap

/-- **Étale invariance of marked singular loci (Bierstone–Milman 1997, §4)**
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem singularLocus_comap_of_etale (M : MarkedIdeal X) (g : Y ⟶ X) [Etale g] :
    (M.comap g).singularLocus = g ⁻¹' M.singularLocus := by
  ext y
  rw [MarkedIdeal.mem_singularLocus_iff, Set.mem_preimage, MarkedIdeal.mem_singularLocus_iff,
    MarkedIdeal.comap_mult, MarkedIdeal.comap_ideal, orderAt_comap_of_etale M.ideal g y]

/-- Étale pullback preserves `MarkedIdeal.IsResolved`
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem isResolved_comap_of_etale {M : MarkedIdeal X} (hM : M.IsResolved) (g : Y ⟶ X) [Etale g] :
    (M.comap g).IsResolved := by
  rw [MarkedIdeal.isResolved_iff, singularLocus_comap_of_etale,
    MarkedIdeal.isResolved_iff.mp hM, Set.preimage_empty]

/-- Surjective étale morphisms preserve and reflect `MarkedIdeal.IsResolved`
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem isResolved_comap_iff_of_etale_of_surjective (M : MarkedIdeal X) (g : Y ⟶ X) [Etale g]
    [Surjective g] : (M.comap g).IsResolved ↔ M.IsResolved := by
  rw [MarkedIdeal.isResolved_iff, MarkedIdeal.isResolved_iff, singularLocus_comap_of_etale]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_,
    fun h ↦ by rw [h, Set.preimage_empty]⟩
  obtain ⟨y, rfl⟩ := g.surjective x
  exact Set.eq_empty_iff_forall_notMem.mp h y hx

/-- **Étale singular-locus commutation with marked blowup transforms**
(`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem preimage_blowupMap_singularLocus_markedTransform_of_etale (M : MarkedIdeal X)
    (C : X.IdealSheafData) (g : Y ⟶ X) [Etale g] :
    C.blowupMap g ⁻¹' (M.markedTransform C).singularLocus =
      ((M.comap g).markedTransform (C.comap g)).singularLocus := by
  rw [← singularLocus_comap_of_etale (M.markedTransform C) (C.blowupMap g),
    comap_markedTransform_blowupMap_of_flat]
end FlatColonAndEtaleOrder

/-! ### 4. Witnesses and Non-Flat Base-Change Sharpness Counterexamples -/
section WitnessesAndCounterexamples

/-- Witness 1 for `blowupCongr` on `Spec (.of ℤ)`
(`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
theorem blowupCongr_witness_specInt :
    let C := Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2
    Nontrivial C.blowup ∧
      (blowupCongr (Scheme.IdealSheafData.comap_id C)).hom ≫ C.blowupToBase =
        (C.comap (𝟙 (Spec (.of ℤ)))).blowupToBase :=
  ⟨Scheme.IdealSheafData.strict_chain_transforms_specInt_twelve_two.1,
    blowupCongr_hom_blowupToBase _⟩

/-- Witness 2 for `blowupCongr` on `𝔸²_ℚ`
(`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
theorem blowupCongr_witness_affinePlane :
    let C := affinePlaneOriginIdealSheaf
    ¬ IsIso C.blowupToBase ∧
      (blowupCongr (Scheme.IdealSheafData.comap_id C)).hom ≫ C.blowupToBase =
        (C.comap (𝟙 (Spec (.of (MvPolynomial (Fin 2) ℚ))))).blowupToBase :=
  ⟨not_isIso_blowupToBase_affinePlaneOriginIdealSheaf, blowupCongr_hom_blowupToBase _⟩

/-- Witness 1 for `blowupBaseChangeIso` on `Spec (.of ℤ)`
(`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
theorem blowupBaseChangeIso_witness_specInt :
    let U := (Spec (.of ℤ)).basicOpen ((Scheme.ΓSpecIso (.of ℤ)).inv (2 : ℤ))
    let C := Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2
    (blowupBaseChangeIso C U.ι).hom ≫ pullback.snd U.ι C.blowupToBase = C.blowupMap U.ι :=
  blowupBaseChangeIso_hom_snd _ _

/-- Witness 2 for `blowupBaseChangeIso` on `𝔸²_ℚ`
(`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
theorem blowupBaseChangeIso_witness_affinePlane :
    let U := (Spec (.of (MvPolynomial (Fin 2) ℚ))).basicOpen
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv (MvPolynomial.X 0))
    (blowupBaseChangeIso affinePlaneOriginIdealSheaf U.ι).hom ≫
      pullback.snd U.ι affinePlaneOriginIdealSheaf.blowupToBase =
      affinePlaneOriginIdealSheaf.blowupMap U.ι :=
  blowupBaseChangeIso_hom_snd _ _

/-- Witness 1 for `blowupMapIso` on `Spec (.of ℤ)`
(`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
theorem blowupMapIso_witness_specInt :
    let C := Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2
    Nontrivial C.blowup ∧
      (blowupMapIso C (Iso.refl (Spec (.of ℤ)))).hom ≫ C.blowupToBase =
        (C.comap (𝟙 (Spec (.of ℤ)))).blowupToBase := by
  intro C
  exact ⟨Scheme.IdealSheafData.strict_chain_transforms_specInt_twelve_two.1, by simp⟩

/-- Witness 2 for `blowupMapIso` on `𝔸²_ℚ` along the coordinate-swap isomorphism
(`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
theorem blowupMapIso_witness_affinePlane :
    let α := Scheme.Spec.mapIso
      (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.toCommRingCatIso.op
    (blowupMapIso affinePlaneOriginIdealSheaf α).hom ≫ affinePlaneOriginIdealSheaf.blowupToBase =
      (affinePlaneOriginIdealSheaf.comap α.hom).blowupToBase ≫ α.hom :=
  blowupMapIso_hom_blowupToBase _ _

private noncomputable def projIdealSheafIsoAux {A : Type u} [CommRing A] (I : Ideal A) :
    Proj (grade I) ≅
      (Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup := by
  set πI := Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom
  let C := Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  have hCart₁ : (C.comap πI).IsEffectiveCartier := isEffectiveCartier_comap_toSpecZero_reesAlgebra I
  have hCart₂ : (C.comap C.blowupToBase).IsEffectiveCartier :=
    C.isEffectiveCartier_comap_blowupToBase
  exact
    { hom := C.blowupLift πI hCart₁
      inv := projReesAlgebraLift I C.blowupToBase hCart₂
      hom_inv_id := projReesAlgebra_hom_ext
        (by rw [Category.assoc, projReesAlgebraLift_toSpecZero, C.blowupLift_blowupToBase,
              Category.id_comp])
        (by rw [Category.assoc, projReesAlgebraLift_toSpecZero, C.blowupLift_blowupToBase]
            exact hCart₁)
      inv_hom_id := C.blowup_hom_ext
        (by rw [Category.assoc, C.blowupLift_blowupToBase, projReesAlgebraLift_toSpecZero,
              Category.id_comp])
        (by rw [Category.assoc, C.blowupLift_blowupToBase, projReesAlgebraLift_toSpecZero]
            exact hCart₂) }

private lemma coordCenterIdeal_fin2_rat :
    coordCenterIdeal ℚ (le_rfl : 2 ≤ 2) = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := by
  rw [coordCenterIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr hi.symm
  · rcases h with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma mem_coordCenterIdeal_fin2_rat (i : Fin 2) :
    MvPolynomial.X (Fin.castLE (le_rfl : 2 ≤ 2) i) ∈ coordCenterIdeal ℚ (le_rfl : 2 ≤ 2) := by
  rw [coordCenterIdeal_def]
  exact Ideal.subset_span ⟨i, rfl⟩

private lemma ofIdealTop_coordCenterIdeal_eq_origin :
    Scheme.IdealSheafData.ofIdealTop
      ((coordCenterIdeal ℚ (le_rfl : 2 ≤ 2)).map
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom) =
      affinePlaneOriginIdealSheaf := by
  rw [coordCenterIdeal_fin2_rat, affinePlaneOriginIdealSheaf_def]

private noncomputable def affinePlaneX0Chartι :
    Spec (.of (MvPolynomial (Fin 2) ℚ)) ⟶ affinePlaneOriginIdealSheaf.blowup :=
  Spec.map (coordBlowupAlgEquiv ℚ (le_rfl : 2 ≤ 2) 0).symm.toRingEquiv.toCommRingCatIso.hom ≫
    affineBlowupι (Localization.Away (MvPolynomial.X (R := ℚ) (Fin.castLE (le_rfl : 2 ≤ 2) 0)))
      (mem_coordCenterIdeal_fin2_rat 0) ≫
    (projIdealSheafIsoAux (coordCenterIdeal ℚ (le_rfl : 2 ≤ 2))).hom ≫
    (blowupCongr ofIdealTop_coordCenterIdeal_eq_origin).hom

private instance isOpenImmersion_affinePlaneX0Chartι : IsOpenImmersion affinePlaneX0Chartι := by
  dsimp [affinePlaneX0Chartι]
  infer_instance

private lemma affinePlaneX0Chartι_blowupToBase :
    affinePlaneX0Chartι ≫ affinePlaneOriginIdealSheaf.blowupToBase =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]).toRingHom) := by
  let R2 := MvPolynomial (Fin 2) ℚ
  let e0 := coordBlowupAlgEquiv ℚ (le_rfl : 2 ≤ 2) 0
  have h1 : affinePlaneX0Chartι ≫ affinePlaneOriginIdealSheaf.blowupToBase =
      Spec.map e0.symm.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R2
          ((coordCenterIdeal ℚ (le_rfl : 2 ≤ 2)).affineBlowup
            (MvPolynomial.X (R := ℚ) (Fin.castLE (le_rfl : 2 ≤ 2) 0))
            (Localization.Away (MvPolynomial.X (R := ℚ) (Fin.castLE (le_rfl : 2 ≤ 2) 0)))))) := by
    dsimp [affinePlaneX0Chartι, projIdealSheafIsoAux]
    rw [Category.assoc, Category.assoc, Category.assoc, blowupCongr_hom_blowupToBase,
      Scheme.IdealSheafData.blowupLift_blowupToBase, affineBlowupι_toSpecZero]
  rw [h1, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  have halg : e0.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ R2
      ((coordCenterIdeal ℚ (le_rfl : 2 ≤ 2)).affineBlowup
        (MvPolynomial.X (R := ℚ) (Fin.castLE (le_rfl : 2 ≤ 2) 0))
        (Localization.Away (MvPolynomial.X (R := ℚ) (Fin.castLE (le_rfl : 2 ≤ 2) 0))))) =
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
      refine (coordBlowupAlgEquiv_symm_algebraMap_X_self ℚ (le_rfl : 2 ≤ 2) 0).trans ?_
      simp
    · let x0 : R2 := MvPolynomial.X (Fin.castLE (le_rfl : 2 ≤ 2) 0)
      have hdiv_mem : divBy (MvPolynomial.X (R := ℚ) 1) x0 ∈
          (coordCenterIdeal ℚ (le_rfl : 2 ≤ 2)).affineBlowup x0 (Localization.Away x0) :=
        Ideal.divBy_mem_affineBlowup (mem_coordCenterIdeal_fin2_rat 1)
      have hmul : algebraMap R2
          ((coordCenterIdeal ℚ (le_rfl : 2 ≤ 2)).affineBlowup x0 (Localization.Away x0))
          (MvPolynomial.X 1) =
          algebraMap R2 _ x0 * ⟨divBy (MvPolynomial.X 1) x0, hdiv_mem⟩ := by
        ext1
        exact (algebraMap_mul_divBy (S := Localization.Away x0) (MvPolynomial.X 1) x0).symm
      change e0.symm (algebraMap R2 _ (MvPolynomial.X 1)) = _
      have hx0 : e0.symm (algebraMap R2 _ x0) = MvPolynomial.X 0 :=
        coordBlowupAlgEquiv_symm_algebraMap_X_self ℚ (le_rfl : 2 ≤ 2) 0
      have hx1 : e0.symm ⟨divBy (MvPolynomial.X 1) x0, hdiv_mem⟩ = MvPolynomial.X 1 :=
        coordBlowupAlgEquiv_symm_divBy_X ℚ (le_rfl : 2 ≤ 2) 0 1 (by decide)
      rw [hmul, map_mul, hx0, hx1]
      simp
  exact RingHom.ext fun p ↦ congrArg (fun ψ : R2 →ₐ[ℚ] R2 ↦ ψ p) halg

/-- Non-flat closed immersion `g : V(X_1) = Spec ℚ[X] ↪ 𝔸²_ℚ` (`X_0 ↦ X`, `X_1 ↦ 0`)
(`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
noncomputable def affinePlaneYZeroι :
    Spec (.of ℚ[X]) ⟶ Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval ![Polynomial.X, (0 : ℚ[X])]).toRingHom)

/-- `affinePlaneYZeroι` is a closed immersion
(`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
theorem isClosedImmersion_affinePlaneYZeroι : IsClosedImmersion affinePlaneYZeroι :=
  IsClosedImmersion.spec_of_surjective _ fun f ↦
    ⟨Polynomial.aeval (MvPolynomial.X (R := ℚ) 0) f, by
      have hcomp : (MvPolynomial.aeval ![Polynomial.X, (0 : ℚ[X])]).comp
          (Polynomial.aeval (MvPolynomial.X (R := ℚ) 0)) = AlgHom.id ℚ ℚ[X] := by
        ext
        simp
      exact congrArg (fun ψ : ℚ[X] →ₐ[ℚ] ℚ[X] ↦ ψ f) hcomp⟩
attribute [local instance] isClosedImmersion_affinePlaneYZeroι

private lemma comap_affinePlaneOrigin_yZero :
    affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {Polynomial.X} : Ideal ℚ[X]).map (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom) := by
  rw [affinePlaneOriginIdealSheaf_def, affinePlaneYZeroι,
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
  congr 2
  change (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}).map
      (MvPolynomial.aeval ![Polynomial.X, (0 : ℚ[X])]).toRingHom = Ideal.span {Polynomial.X}
  rw [Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨p, hp, rfl⟩
    rcases Set.mem_insert_iff.mp hp with rfl | hp1
    · simp
    · rw [Set.mem_singleton_iff.mp hp1]
      simp
  · intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact Ideal.subset_span ⟨MvPolynomial.X 0, Set.mem_insert _ _, by simp⟩

private lemma isIso_blowupToBase_comap_affinePlaneYZeroι :
    IsIso (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).blowupToBase := by
  rw [Scheme.IdealSheafData.isIso_blowupToBase_iff, comap_affinePlaneOrigin_yZero]
  let e : ℚ[X] ≃+* Γ(Spec (.of ℚ[X]), ⊤) :=
    (Scheme.ΓSpecIso (.of ℚ[X])).symm.commRingCatIsoToRingEquiv
  have hspan : (Ideal.span {Polynomial.X} : Ideal ℚ[X]).map (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom =
      Ideal.span {e Polynomial.X} := by
    change (Ideal.span {Polynomial.X} : Ideal ℚ[X]).map e.toRingHom = Ideal.span {e.toRingHom _}
    rw [Ideal.map_span, Set.image_singleton]
  have hb : IsSMulRegular Γ(Spec (.of ℚ[X]), ⊤) (e Polynomial.X) := fun a₁ a₂ h ↦ by
    apply e.symm.injective
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℚ))
    have h' := congrArg e.symm (show e Polynomial.X * a₁ = e Polynomial.X * a₂ from h)
    simpa [map_mul] using h'
  rw [hspan]
  exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_singleton (e Polynomial.X)
    fun U ↦ (isAffineOpen_top (Spec (.of ℚ[X]))).isSMulRegular_map (le_top : U.1 ≤ ⊤) hb

/-- **Sharpness counterexample 1a (Kollár 2007, Ex. 3.19.1)**: along `affinePlaneYZeroι`, the
blowup square is *not* cartesian (`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
theorem not_isPullback_blowupMap_affinePlaneYZero :
    ¬ IsPullback (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).blowupToBase
        (affinePlaneOriginIdealSheaf.blowupMap affinePlaneYZeroι)
        affinePlaneYZeroι affinePlaneOriginIdealSheaf.blowupToBase := by
  intro hpb
  have : IsIso (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).blowupToBase :=
    isIso_blowupToBase_comap_affinePlaneYZeroι
  let p0 : Spec (.of ℚ) ⟶ Spec (.of ℚ[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
  let q0 : Spec (.of ℚ) ⟶ Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval ![(0 : ℚ), 0]).toRingHom)
  let q1 : Spec (.of ℚ) ⟶ Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval ![(0 : ℚ), 1]).toRingHom)
  have hcomm (b : ℚ) :
      (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval ![(0 : ℚ), b]).toRingHom) ≫
          affinePlaneX0Chartι) ≫ affinePlaneOriginIdealSheaf.blowupToBase =
        p0 ≫ affinePlaneYZeroι := by
    rw [Category.assoc, affinePlaneX0Chartι_blowupToBase]
    dsimp [p0, affinePlaneYZeroι]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    have halg : (MvPolynomial.aeval ![(0 : ℚ), b]).comp
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]) =
        (Polynomial.aeval (0 : ℚ)).comp (MvPolynomial.aeval ![Polynomial.X, (0 : ℚ[X])]) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp
      · simp
    refine RingHom.ext fun f ↦ ?_
    have hf := congrArg (fun ψ ↦ ψ f) halg
    simpa [Polynomial.coe_aeval_eq_eval] using hf
  let l0 := hpb.lift p0 (q0 ≫ affinePlaneX0Chartι) (hcomm 0).symm
  let l1 := hpb.lift p0 (q1 ≫ affinePlaneX0Chartι) (hcomm 1).symm
  have hl_eq : l0 = l1 := by
    rw [← cancel_mono (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).blowupToBase]
    exact (hpb.lift_fst _ _ _).trans (hpb.lift_fst _ _ _).symm
  have hq_chart : q0 ≫ affinePlaneX0Chartι = q1 ≫ affinePlaneX0Chartι := by
    have hs0 := hpb.lift_snd p0 (q0 ≫ affinePlaneX0Chartι) (hcomm 0).symm
    have hs1 := hpb.lift_snd p0 (q1 ≫ affinePlaneX0Chartι) (hcomm 1).symm
    exact hs0.symm.trans ((congrArg (· ≫ _) hl_eq).trans hs1)
  have hq_eq : q0 = q1 := (cancel_mono affinePlaneX0Chartι).mp hq_chart
  have hring : (MvPolynomial.aeval ![(0 : ℚ), 0]).toRingHom =
      (MvPolynomial.aeval ![(0 : ℚ), 1]).toRingHom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hq_eq)
  have h01 := congrArg (fun φ : MvPolynomial (Fin 2) ℚ →+* ℚ ↦ φ (MvPolynomial.X 1)) hring
  simp at h01

/-- **Sharpness counterexample 1b (Kollár 2007, Ex. 3.19.1)**: along `affinePlaneYZeroι`,
`blowupBaseChangeHom` is *not* an isomorphism
(`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
theorem not_isIso_blowupBaseChangeHom_affinePlaneYZero :
    ¬ IsIso (affinePlaneOriginIdealSheaf.blowupBaseChangeHom affinePlaneYZeroι) := fun hiso ↦
  not_isPullback_blowupMap_affinePlaneYZero <|
    IsPullback.of_iso_pullback
      ⟨(affinePlaneOriginIdealSheaf.blowupMap_blowupToBase affinePlaneYZeroι).symm⟩
      (@asIso _ _ _ _ _ hiso)
      (affinePlaneOriginIdealSheaf.blowupBaseChangeHom_fst affinePlaneYZeroι)
      (affinePlaneOriginIdealSheaf.blowupBaseChangeHom_snd affinePlaneYZeroι)

/-- Smooth parabola ideal sheaf `I = (X_0^2 + X_1)` on `𝔸²_ℚ`
(`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
noncomputable def affinePlaneParabolaIdealSheaf :
    (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((Ideal.span {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) ℚ)).map
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom)

private lemma strictTransform_comap_yZero_eq_top_and_pullback_ne_top :
    (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).controlledTransform
      (affinePlaneParabolaIdealSheaf.comap affinePlaneYZeroι) 2 = ⊤ ∧
      (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).strictTransform
        (affinePlaneParabolaIdealSheaf.comap affinePlaneYZeroι) = ⊤ ∧
      (affinePlaneOriginIdealSheaf.strictTransform affinePlaneParabolaIdealSheaf).comap
        (affinePlaneOriginIdealSheaf.blowupMap affinePlaneYZeroι) ≠ ⊤ := by
  have hIg : affinePlaneParabolaIdealSheaf.comap affinePlaneYZeroι =
      affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι ^ 2 := by
    rw [comap_affinePlaneOrigin_yZero]
    dsimp [affinePlaneParabolaIdealSheaf, affinePlaneYZeroι]
    rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv,
      ← Scheme.IdealSheafData.ofIdealTop_pow, ← Ideal.map_pow, Ideal.span_singleton_pow]
    congr 2
    change (Ideal.span {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1} :
        Ideal (MvPolynomial (Fin 2) ℚ)).map
        (MvPolynomial.aeval ![Polynomial.X, (0 : ℚ[X])]).toRingHom =
      Ideal.span {Polynomial.X ^ 2}
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hctrl_top : (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).controlledTransform
      (affinePlaneParabolaIdealSheaf.comap affinePlaneYZeroι) 2 = ⊤ := by
    rw [hIg, (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).controlledTransform_pow_self 2]
  have hstr_top : (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).strictTransform
      (affinePlaneParabolaIdealSheaf.comap affinePlaneYZeroι) = ⊤ :=
    top_unique (hctrl_top ▸
      (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).controlledTransform_le_strictTransform
        (affinePlaneParabolaIdealSheaf.comap affinePlaneYZeroι) 2)
  refine ⟨hctrl_top, hstr_top, fun hpull_top ↦ ?_⟩
  let s0 : Spec (.of ℚ[X]) ⟶ Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval ![Polynomial.X, (0 : ℚ[X])]).toRingHom)
  have hmap_eq : affinePlaneOriginIdealSheaf.blowupMap affinePlaneYZeroι =
      (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).blowupToBase ≫
        s0 ≫ affinePlaneX0Chartι := by
    symm
    refine affinePlaneOriginIdealSheaf.eq_blowupMap affinePlaneYZeroι ?_
    rw [Category.assoc, Category.assoc, affinePlaneX0Chartι_blowupToBase]
    congr 1
    dsimp [s0, affinePlaneYZeroι]
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    have halg : (MvPolynomial.aeval ![Polynomial.X, (0 : ℚ[X])]).comp
        (MvPolynomial.aeval ![MvPolynomial.X (R := ℚ) 0,
          MvPolynomial.X (R := ℚ) 0 * MvPolynomial.X (R := ℚ) 1]) =
        MvPolynomial.aeval ![Polynomial.X, (0 : ℚ[X])] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp
      · simp
    exact RingHom.ext fun f ↦ congrArg (fun ψ ↦ ψ f) halg
  let Jchart : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1}
  let Echart : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X (R := ℚ) 0}
  have hstr_chart :
      (affinePlaneOriginIdealSheaf.strictTransform affinePlaneParabolaIdealSheaf).comap
        affinePlaneX0Chartι =
      Scheme.IdealSheafData.ofIdealTop
        ((⨆ n : ℕ, Jchart.colon ((Echart ^ n : Ideal (MvPolynomial (Fin 2) ℚ)) :
          Set (MvPolynomial (Fin 2) ℚ))).map
          (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom) := by
    rw [Scheme.IdealSheafData.strictTransform_def, comap_saturation_of_flat,
      ← Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.exceptionalIdealSheaf_def,
      ← Scheme.IdealSheafData.comap_comp, affinePlaneX0Chartι_blowupToBase]
    have hIchart : affinePlaneParabolaIdealSheaf.comap (Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![MvPolynomial.X (R := ℚ) 0,
          MvPolynomial.X (R := ℚ) 0 * MvPolynomial.X (R := ℚ) 1]).toRingHom)) =
        Scheme.IdealSheafData.ofIdealTop
          (Jchart.map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom) := by
      dsimp [affinePlaneParabolaIdealSheaf, Jchart]
      rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
      congr 2
      change (Ideal.span {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1} :
          Ideal (MvPolynomial (Fin 2) ℚ)).map
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]).toRingHom =
        Ideal.span {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1}
      rw [Ideal.map_span, Set.image_singleton]
      simp
    have hCchart : affinePlaneOriginIdealSheaf.comap (Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![MvPolynomial.X (R := ℚ) 0,
          MvPolynomial.X (R := ℚ) 0 * MvPolynomial.X (R := ℚ) 1]).toRingHom)) =
        Scheme.IdealSheafData.ofIdealTop
          (Echart.map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom) := by
      rw [affinePlaneOriginIdealSheaf_def, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
      congr 2
      change (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}).map
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]).toRingHom =
        Echart
      rw [Ideal.map_span]
      refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro _ ⟨p, hp, rfl⟩
        rcases Set.mem_insert_iff.mp hp with rfl | hp1
        · simp [Echart]
        · rw [Set.mem_singleton_iff.mp hp1]
          simpa [Echart] using Ideal.mul_mem_right (MvPolynomial.X 1) _
            (Ideal.subset_span (Set.mem_singleton _))
      · intro p hp
        rw [Set.mem_singleton_iff.mp hp]
        exact Ideal.subset_span ⟨MvPolynomial.X 0, Set.mem_insert _ _, by simp⟩
    rw [hIchart, hCchart, Scheme.IdealSheafData.ofIdealTop_saturation_map_ΓSpecIso_inv]
  have hle_ker : (⨆ n : ℕ, Jchart.colon
      ((Echart ^ n : Ideal (MvPolynomial (Fin 2) ℚ)) : Set (MvPolynomial (Fin 2) ℚ))) ≤
      RingHom.ker (MvPolynomial.aeval (0 : Fin 2 → ℚ)).toRingHom := by
    refine iSup_le fun n f hf ↦ ?_
    let evalDiag : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X] :=
      MvPolynomial.aeval ![Polynomial.X, -Polynomial.X]
    have hpow_mem : MvPolynomial.X (R := ℚ) 0 ^ n ∈ Echart ^ n := by
      dsimp [Echart]
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Submodule.mem_colon.mp hf _ hpow_mem)
    rw [smul_eq_mul] at hq
    have hdiag0 : evalDiag f * Polynomial.X ^ n = 0 := by
      have h1 := congrArg evalDiag hq
      have hgen0 : evalDiag (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1) = 0 := by
        dsimp [evalDiag]
        simp only [map_add, map_pow, map_mul, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have h0 : evalDiag (MvPolynomial.X 0) = Polynomial.X := by
        dsimp [evalDiag]
        simp
      rw [map_mul, map_pow, h0, map_mul, hgen0, zero_mul] at h1
      exact h1
    have hf_diag : evalDiag f = 0 :=
      (mul_eq_zero.mp hdiag0).resolve_right (pow_ne_zero n (Polynomial.X_ne_zero (R := ℚ)))
    have halg : (Polynomial.aeval (0 : ℚ)).comp evalDiag = MvPolynomial.aeval 0 := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [evalDiag]
      · simp [evalDiag]
    have hcc : Polynomial.eval 0 (evalDiag f) = (MvPolynomial.aeval (0 : Fin 2 → ℚ)) f := by
      simpa [Polynomial.coe_aeval_eq_eval] using congrArg (fun ψ ↦ ψ f) halg
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hcc, hf_diag,
      Polynomial.eval_zero]
  have hs0_pull :
      (((affinePlaneOriginIdealSheaf.strictTransform affinePlaneParabolaIdealSheaf).comap
        affinePlaneX0Chartι).comap s0) ≤
      Scheme.IdealSheafData.ofIdealTop
        ((RingHom.ker (Polynomial.evalRingHom (0 : ℚ))).map
          (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom) := by
    rw [hstr_chart]
    dsimp [s0]
    rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
    intro V
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, Scheme.IdealSheafData.ofIdealTop_ideal]
    refine Ideal.map_mono (Ideal.map_mono ?_)
    refine (Ideal.map_mono hle_ker).trans ?_
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have halg : (Polynomial.aeval (0 : ℚ)).comp
        (MvPolynomial.aeval ![Polynomial.X, (0 : ℚ[X])]) = MvPolynomial.aeval 0 := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp
      · simp
    have hcc2 : Polynomial.eval 0 ((MvPolynomial.aeval ![Polynomial.X, (0 : ℚ[X])]) p) =
        (MvPolynomial.aeval (0 : Fin 2 → ℚ)) p := by
      simpa [Polynomial.coe_aeval_eq_eval] using congrArg (fun ψ ↦ ψ p) halg
    exact hcc2.trans hp
  have : IsIso (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).blowupToBase :=
    isIso_blowupToBase_comap_affinePlaneYZeroι
  have hs0_top :
      ((affinePlaneOriginIdealSheaf.strictTransform affinePlaneParabolaIdealSheaf).comap
        affinePlaneX0Chartι).comap s0 = ⊤ := by
    have hcomp_top :
        (((affinePlaneOriginIdealSheaf.strictTransform affinePlaneParabolaIdealSheaf).comap
          affinePlaneX0Chartι).comap s0).comap
          (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).blowupToBase = ⊤ := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Category.assoc, ← hmap_eq]
      exact hpull_top
    simpa [← Scheme.IdealSheafData.comap_comp] using congrArg
      (Scheme.IdealSheafData.comap ·
        (inv (affinePlaneOriginIdealSheaf.comap affinePlaneYZeroι).blowupToBase))
      hcomp_top
  rw [hs0_top, top_le_iff] at hs0_pull
  let Utop : (Spec (.of ℚ[X])).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have h1mem : (1 : Γ(Spec (.of ℚ[X]), Utop)) ∈
      (Scheme.IdealSheafData.ofIdealTop
        ((RingHom.ker (Polynomial.evalRingHom (0 : ℚ))).map
          (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom)).ideal Utop := by
    rw [hs0_pull]
    trivial
  have hideal : (Scheme.IdealSheafData.ofIdealTop
      ((RingHom.ker (Polynomial.evalRingHom (0 : ℚ))).map
        (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom)).ideal Utop =
      (RingHom.ker (Polynomial.evalRingHom (0 : ℚ))).map (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom :=
    Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _
  rw [hideal] at h1mem
  have hbij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℚ[X])).inv
  obtain ⟨q, hq, hq1⟩ := (Ideal.mem_map_iff_of_surjective _ hbij.2).mp h1mem
  have hq_eq : q = 1 := hbij.1 (hq1.trans (map_one _).symm)
  subst hq_eq
  simp at hq

/-- **Sharpness counterexample 2a**: non-flat failure of unconditional controlled-transform
commutation (`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
theorem controlledTransform_comap_ne_comap_controlledTransform_affinePlaneYZero :
    let C0 := affinePlaneOriginIdealSheaf
    let g := affinePlaneYZeroι
    let I := affinePlaneParabolaIdealSheaf
    (C0.controlledTransform I 2).comap (C0.blowupMap g) ≠
      (C0.comap g).controlledTransform (I.comap g) 2 := by
  intro C0 g I heq
  obtain ⟨hctrl_top, _, hstr_ne⟩ := strictTransform_comap_yZero_eq_top_and_pullback_ne_top
  rw [hctrl_top] at heq
  refine hstr_ne (top_unique (heq ▸ ?_))
  exact Scheme.IdealSheafData.comap_mono (C0.blowupMap g)
    (C0.controlledTransform_le_strictTransform I 2)

/-- **Sharpness counterexample 2b**: non-flat failure of strict-transform commutation
(`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
theorem strictTransform_comap_ne_comap_strictTransform_affinePlaneYZero :
    let C0 := affinePlaneOriginIdealSheaf
    let g := affinePlaneYZeroι
    let I := affinePlaneParabolaIdealSheaf
    (C0.strictTransform I).comap (C0.blowupMap g) ≠
      (C0.comap g).strictTransform (I.comap g) := by
  intro C0 g I heq
  obtain ⟨_, hstr_top, hstr_ne⟩ := strictTransform_comap_yZero_eq_top_and_pullback_ne_top
  exact hstr_ne (heq.trans hstr_top)

/-- **Sharpness counterexample 2c**: non-flat failure of unconditional marked-transform commutation
(`\label{rem:mcb_ftr_witnesses_and_nonflat_counterexample}`). -/
theorem markedTransform_comap_ne_comap_markedTransform_affinePlaneYZero :
    let C0 := affinePlaneOriginIdealSheaf
    let g := affinePlaneYZeroι
    let M : MarkedIdeal (Spec (.of (MvPolynomial (Fin 2) ℚ))) := ⟨affinePlaneParabolaIdealSheaf, 2⟩
    (M.markedTransform C0).comap (C0.blowupMap g) ≠
      (M.comap g).markedTransform (C0.comap g) := by
  intro C0 g M heq
  exact controlledTransform_comap_ne_comap_controlledTransform_affinePlaneYZero
    (congrArg MarkedIdeal.ideal heq)
end WitnessesAndCounterexamples

end AlgebraicGeometry.MaximalContactBlowup.FlatTransform
