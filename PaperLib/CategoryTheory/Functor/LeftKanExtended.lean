/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Functors Left Kan Extended Along a Functor or Full Subcategory

This module develops the theory of functors `G : D ⥤ H` that are left Kan extended along a
functor `L : C ⥤ D` (`PaperLib.CategoryTheory.Functor.IsLeftKanExtendedAlong`), meaning that
`(G, 𝟙 (L ⋙ G))` exhibits `G` as a left Kan extension of its restriction `L ⋙ G` along `L`.

## Main definitions

- `PaperLib.CategoryTheory.Functor.IsLeftKanExtendedAlong`: predicate asserting that `G : D ⥤ H`
  is a left Kan extension of `L ⋙ G` along `L : C ⥤ D` via `𝟙 (L ⋙ G)`.
- `PaperLib.CategoryTheory.Functor.IsLeftKanExtendedAlong.homEquiv`: canonical bijection
  `(G₁ ⟶ G₂) ≃ (L ⋙ G₁ ⟶ L ⋙ G₂)` given by whiskering along `L` whenever `G₁` is left Kan
  extended along `L`.
- `PaperLib.CategoryTheory.Functor.IsLeftKanExtendedAlong.natIsoEquiv`: equivalence of natural
  isomorphisms `(G₁ ≅ G₂) ≃ (L ⋙ G₁ ≅ L ⋙ G₂)` between functors left Kan extended along `L`.
- `PaperLib.CategoryTheory.Functor.lanFullyFaithful`: full faithfulness of `L.lan` when `L` is
  fully faithful and pointwise left Kan extensions exist.
- `PaperLib.CategoryTheory.ObjectProperty.IsLeftKanExtendedFrom`: specialization of
  `IsLeftKanExtendedAlong` to full subcategory inclusions `P.ι : P.FullSubcategory ⥤ D`.

## Main results

- `PaperLib.CategoryTheory.Functor.isLeftKanExtendedAlong_id`,
  `PaperLib.CategoryTheory.Functor.IsLeftKanExtendedAlong.of_iso`,
  `PaperLib.CategoryTheory.Functor.isLeftKanExtendedAlong_iff_of_iso`,
  `PaperLib.CategoryTheory.Functor.IsLeftKanExtendedAlong.hom_ext`,
  `PaperLib.CategoryTheory.Functor.IsLeftKanExtendedAlong.hom_eq_iff_forall_app_eq`: stability
  along identity and natural isomorphism, and uniqueness of natural transformations out of a left
  Kan extended functor.
- `PaperLib.CategoryTheory.Functor.IsLeftKanExtendedAlong.isIso_iff_isIso_whiskerLeft`,
  `PaperLib.CategoryTheory.Functor.IsLeftKanExtendedAlong.isIso_iff_forall_isIso_app`: detection of
  natural isomorphisms on the image of `L`.
- `PaperLib.CategoryTheory.Functor.isLeftKanExtendedAlong_iff_isIso_counit_app`,
  `PaperLib.CategoryTheory.Functor.isLeftKanExtendedAlong_lan_obj`,
  `PaperLib.CategoryTheory.Functor.isLeftKanExtendedAlong_iff_essImage_lan`: adjunction counit
  and essential-image characterizations via `L.lan`.
- `PaperLib.CategoryTheory.ObjectProperty.isLeftKanExtendedFrom_of_deflationaryRetraction`:
  pointwise left Kan extension criterion for preorders with monotone deflationary retractions.

## References

* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Ch. 2, doi:10.1007/3-540-27950-4.
* [E. Riehl, *Category Theory in Context*][riehl2017] (2017), Dover Publications, Ch. 6, ISBN
  048680903X.

## Tags

category theory, Kan extension, left Kan extension, full subcategory, coreflective subcategory
-/

public section

open CategoryTheory Category Limits

namespace PaperLib.CategoryTheory

namespace Functor

section LeftKanExtendedAlong

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]

/-- A functor `G : D ⥤ H` is left Kan extended along `L : C ⥤ D` if `(G, 𝟙 (L ⋙ G))` is a left
Kan extension of `L ⋙ G` along `L`. -/
@[expose] def IsLeftKanExtendedAlong (G : D ⥤ H) (L : C ⥤ D) : Prop :=
  G.IsLeftKanExtension (𝟙 (L ⋙ G))

/-- `G` is left Kan extended along `L` if and only if `(G, 𝟙 (L ⋙ G))` is a left Kan extension of
`L ⋙ G` along `L`. -/
lemma isLeftKanExtendedAlong_iff (G : D ⥤ H) (L : C ⥤ D) :
    IsLeftKanExtendedAlong G L ↔ G.IsLeftKanExtension (𝟙 (L ⋙ G)) :=
  Iff.rfl

/-- Every functor `G : C ⥤ H` is left Kan extended along the identity functor `𝟭 C`. -/
theorem isLeftKanExtendedAlong_id (G : C ⥤ H) : IsLeftKanExtendedAlong G (𝟭 C) := by
  rw [isLeftKanExtendedAlong_iff]
  infer_instance

namespace IsLeftKanExtendedAlong

variable {L : C ⥤ D} {G G₁ G₂ G₃ : D ⥤ H}

/-- Extract the `_root_.CategoryTheory.Functor.IsLeftKanExtension` typeclass witness from
`IsLeftKanExtendedAlong`. -/
theorem isLeftKanExtension (hG : IsLeftKanExtendedAlong G L) :
    G.IsLeftKanExtension (𝟙 (L ⋙ G)) :=
  hG

/-- `IsLeftKanExtendedAlong` transfers along natural isomorphisms `G₁ ≅ G₂`. -/
theorem of_iso (hG₁ : IsLeftKanExtendedAlong G₁ L) (e : G₁ ≅ G₂) :
    IsLeftKanExtendedAlong G₂ L := by
  have := hG₁.isLeftKanExtension
  exact (_root_.CategoryTheory.Functor.isLeftKanExtension_iff_of_iso₂
    (𝟙 (L ⋙ G₁)) (𝟙 (L ⋙ G₂))
    (_root_.CategoryTheory.Functor.isoWhiskerLeft L e) e (by simp)).mp inferInstance

/-- Universal bijection `(G₁ ⟶ G₂) ≃ (L ⋙ G₁ ⟶ L ⋙ G₂)` given by whiskering along `L` when `G₁`
is left Kan extended along `L`. -/
@[expose] noncomputable def homEquiv (hG₁ : IsLeftKanExtendedAlong G₁ L) (G₂ : D ⥤ H) :
    (G₁ ⟶ G₂) ≃ (L ⋙ G₁ ⟶ L ⋙ G₂) :=
  let := hG₁.isLeftKanExtension
  G₁.homEquivOfIsLeftKanExtension (𝟙 (L ⋙ G₁)) G₂

/-- Definitional formula for `PaperLib.CategoryTheory.Functor.IsLeftKanExtendedAlong.homEquiv`. -/
theorem homEquiv_def (hG₁ : IsLeftKanExtendedAlong G₁ L) (G₂ : D ⥤ H) :
    have := hG₁.isLeftKanExtension
    hG₁.homEquiv G₂ = G₁.homEquivOfIsLeftKanExtension (𝟙 (L ⋙ G₁)) G₂ :=
  rfl

/-- Applying `homEquiv` to a natural transformation `φ : G₁ ⟶ G₂` whiskered on the left along `L`
yields `whiskerLeft L φ`. -/
@[simp, grind =]
lemma homEquiv_apply (hG₁ : IsLeftKanExtendedAlong G₁ L) (G₂ : D ⥤ H) (φ : G₁ ⟶ G₂) :
    hG₁.homEquiv G₂ φ = _root_.CategoryTheory.Functor.whiskerLeft L φ := by
  let := hG₁.isLeftKanExtension
  dsimp [homEquiv, _root_.CategoryTheory.Functor.homEquivOfIsLeftKanExtension]
  exact id_comp _

/-- `homEquiv` sends the identity natural transformation `𝟙 G₁` to `𝟙 (L ⋙ G₁)`. -/
@[grind =]
lemma homEquiv_id (hG₁ : IsLeftKanExtendedAlong G₁ L) :
    hG₁.homEquiv G₁ (𝟙 G₁) = 𝟙 (L ⋙ G₁) := by
  simp

/-- `homEquiv` is compatible with postcomposition of natural transformations. -/
@[grind =]
lemma homEquiv_comp (hG₁ : IsLeftKanExtendedAlong G₁ L) (φ : G₁ ⟶ G₂) (ψ : G₂ ⟶ G₃) :
    hG₁.homEquiv G₃ (φ ≫ ψ) =
      hG₁.homEquiv G₂ φ ≫ _root_.CategoryTheory.Functor.whiskerLeft L ψ := by
  simp

/-- Restricting the unique extension `(hG₁.homEquiv G₂).symm α` along `L` recovers `α`. -/
@[simp, grind =]
lemma whiskerLeft_homEquiv_symm (hG₁ : IsLeftKanExtendedAlong G₁ L) (G₂ : D ⥤ H)
    (α : L ⋙ G₁ ⟶ L ⋙ G₂) :
    _root_.CategoryTheory.Functor.whiskerLeft L ((hG₁.homEquiv G₂).symm α) = α := by
  simpa only [homEquiv_apply] using (hG₁.homEquiv G₂).apply_symm_apply α

/-- At any object `L.obj X`, the component of the extended natural transformation
`(hG₁.homEquiv G₂).symm α` equals `α.app X`. -/
@[simp, grind =]
lemma homEquiv_symm_app_obj (hG₁ : IsLeftKanExtendedAlong G₁ L) (G₂ : D ⥤ H)
    (α : L ⋙ G₁ ⟶ L ⋙ G₂) (X : C) :
    ((hG₁.homEquiv G₂).symm α).app (L.obj X) = α.app X :=
  _root_.CategoryTheory.NatTrans.congr_app (hG₁.whiskerLeft_homEquiv_symm G₂ α) X

/-- Two natural transformations out of a functor `G₁` left Kan extended along `L` are equal as
soon as their restrictions along `L` coincide. -/
theorem hom_ext (hG₁ : IsLeftKanExtendedAlong G₁ L) {φ ψ : G₁ ⟶ G₂}
    (h : _root_.CategoryTheory.Functor.whiskerLeft L φ =
      _root_.CategoryTheory.Functor.whiskerLeft L ψ) : φ = ψ :=
  (hG₁.homEquiv G₂).injective (by simpa only [homEquiv_apply] using h)

/-- Objectwise determination on `C`: two natural transformations out of `G₁` agree if and only if
they agree on `L.obj X` for every `X : C`. -/
theorem hom_eq_iff_forall_app_eq (hG₁ : IsLeftKanExtendedAlong G₁ L) {φ ψ : G₁ ⟶ G₂} :
    φ = ψ ↔ ∀ X : C, φ.app (L.obj X) = ψ.app (L.obj X) :=
  ⟨fun h _ ↦ by rw [h], fun h ↦ hG₁.hom_ext (by ext X; exact h X)⟩

/-- Extending the identity natural transformation on `L ⋙ G₁` yields `𝟙 G₁`. -/
@[simp, grind =]
theorem homEquiv_symm_id (hG₁ : IsLeftKanExtendedAlong G₁ L) :
    (hG₁.homEquiv G₁).symm (𝟙 (L ⋙ G₁)) = 𝟙 G₁ :=
  hG₁.hom_ext (by simp)

/-- Functoriality of natural-transformation extension across composition between left Kan extended
functors. -/
theorem homEquiv_symm_comp (hG₁ : IsLeftKanExtendedAlong G₁ L) (hG₂ : IsLeftKanExtendedAlong G₂ L)
    (α : L ⋙ G₁ ⟶ L ⋙ G₂) (β : L ⋙ G₂ ⟶ L ⋙ G₃) :
    (hG₁.homEquiv G₃).symm (α ≫ β) =
      (hG₁.homEquiv G₂).symm α ≫ (hG₂.homEquiv G₃).symm β :=
  hG₁.hom_ext (by simp)

/-- Equivalence of natural isomorphisms `(G₁ ≅ G₂) ≃ (L ⋙ G₁ ≅ L ⋙ G₂)` between functors left Kan
extended along `L`. -/
@[expose] noncomputable def natIsoEquiv (hG₁ : IsLeftKanExtendedAlong G₁ L)
    (hG₂ : IsLeftKanExtendedAlong G₂ L) :
    (G₁ ≅ G₂) ≃ (L ⋙ G₁ ≅ L ⋙ G₂) where
  toFun e := _root_.CategoryTheory.Functor.isoWhiskerLeft L e
  invFun i :=
    { hom := (hG₁.homEquiv G₂).symm i.hom
      inv := (hG₂.homEquiv G₁).symm i.inv
      hom_inv_id := by
        rw [← hG₁.homEquiv_symm_comp hG₂, i.hom_inv_id, hG₁.homEquiv_symm_id]
      inv_hom_id := by
        rw [← hG₂.homEquiv_symm_comp hG₁, i.inv_hom_id, hG₂.homEquiv_symm_id] }
  left_inv e := by
    ext1
    dsimp
    rw [← homEquiv_apply hG₁ G₂ e.hom, (hG₁.homEquiv G₂).symm_apply_apply]
  right_inv i := by
    ext1
    exact hG₁.whiskerLeft_homEquiv_symm G₂ i.hom

/-- Applying `natIsoEquiv` to a natural isomorphism `e : G₁ ≅ G₂` whiskered on the left along `L`
yields `isoWhiskerLeft L e`. -/
@[simp, grind =]
lemma natIsoEquiv_apply (hG₁ : IsLeftKanExtendedAlong G₁ L)
    (hG₂ : IsLeftKanExtendedAlong G₂ L) (e : G₁ ≅ G₂) :
    hG₁.natIsoEquiv hG₂ e = _root_.CategoryTheory.Functor.isoWhiskerLeft L e :=
  rfl

/-- `natIsoEquiv` preserves reflexive natural isomorphisms. -/
@[grind =]
lemma natIsoEquiv_refl (hG₁ : IsLeftKanExtendedAlong G₁ L) :
    hG₁.natIsoEquiv hG₁ (Iso.refl G₁) = Iso.refl (L ⋙ G₁) := by
  ext1; simp

/-- `natIsoEquiv` preserves composition of natural isomorphisms. -/
@[grind =]
lemma natIsoEquiv_trans (hG₁ : IsLeftKanExtendedAlong G₁ L) (hG₂ : IsLeftKanExtendedAlong G₂ L)
    (hG₃ : IsLeftKanExtendedAlong G₃ L) (e₁ : G₁ ≅ G₂) (e₂ : G₂ ≅ G₃) :
    hG₁.natIsoEquiv hG₃ (e₁ ≪≫ e₂) = hG₁.natIsoEquiv hG₂ e₁ ≪≫ hG₂.natIsoEquiv hG₃ e₂ := by
  ext1; simp

/-- The forward morphism of `(hG₁.natIsoEquiv hG₂).symm i` is the unique extension
`(hG₁.homEquiv G₂).symm i.hom`. -/
@[simp, grind =]
lemma natIsoEquiv_symm_hom (hG₁ : IsLeftKanExtendedAlong G₁ L)
    (hG₂ : IsLeftKanExtendedAlong G₂ L) (i : L ⋙ G₁ ≅ L ⋙ G₂) :
    ((hG₁.natIsoEquiv hG₂).symm i).hom = (hG₁.homEquiv G₂).symm i.hom :=
  rfl

/-- The inverse morphism of `(hG₁.natIsoEquiv hG₂).symm i` is the unique extension
`(hG₂.homEquiv G₁).symm i.inv`. -/
@[simp, grind =]
lemma natIsoEquiv_symm_inv (hG₁ : IsLeftKanExtendedAlong G₁ L)
    (hG₂ : IsLeftKanExtendedAlong G₂ L) (i : L ⋙ G₁ ≅ L ⋙ G₂) :
    ((hG₁.natIsoEquiv hG₂).symm i).inv = (hG₂.homEquiv G₁).symm i.inv :=
  rfl

/-- Between two functors left Kan extended along `L`, a natural transformation `φ : G₁ ⟶ G₂` is a
natural isomorphism if and only if its restriction `whiskerLeft L φ` is a natural isomorphism. -/
theorem isIso_iff_isIso_whiskerLeft (hG₁ : IsLeftKanExtendedAlong G₁ L)
    (hG₂ : IsLeftKanExtendedAlong G₂ L) (φ : G₁ ⟶ G₂) :
    IsIso φ ↔ IsIso (_root_.CategoryTheory.Functor.whiskerLeft L φ) := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ?_⟩
  let e := (hG₁.natIsoEquiv hG₂).symm (asIso (_root_.CategoryTheory.Functor.whiskerLeft L φ))
  have hφ : φ = e.hom := hG₁.hom_ext (by simp [e])
  rw [hφ]
  infer_instance

/-- Objectwise isomorphism detection: for `G₁, G₂` left Kan extended along `L`, a natural
transformation `φ : G₁ ⟶ G₂` is an isomorphism if and only if `φ.app (L.obj X)` is an isomorphism
for every `X : C`. -/
theorem isIso_iff_forall_isIso_app (hG₁ : IsLeftKanExtendedAlong G₁ L)
    (hG₂ : IsLeftKanExtendedAlong G₂ L) (φ : G₁ ⟶ G₂) :
    IsIso φ ↔ ∀ X : C, IsIso (φ.app (L.obj X)) := by
  rw [hG₁.isIso_iff_isIso_whiskerLeft hG₂, NatTrans.isIso_iff_isIso_app]
  rfl

end IsLeftKanExtendedAlong

/-- Invariance of `IsLeftKanExtendedAlong` under natural isomorphism. -/
theorem isLeftKanExtendedAlong_iff_of_iso {L : C ⥤ D} {G₁ G₂ : D ⥤ H} (e : G₁ ≅ G₂) :
    IsLeftKanExtendedAlong G₁ L ↔ IsLeftKanExtendedAlong G₂ L :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end LeftKanExtendedAlong

section LanAdjunctionAndCoreflection

variable {C D H : Type*} [Category* C] [Category* D] [Category* H] (L : C ⥤ D)

/-- When left Kan extensions along `L` exist, `G : D ⥤ H` is left Kan extended along `L` if and
only if the counit of `L.lanAdjunction H` at `G` is an isomorphism. -/
theorem isLeftKanExtendedAlong_iff_isIso_counit_app
    [∀ F : C ⥤ H, _root_.CategoryTheory.Functor.HasLeftKanExtension L F] (G : D ⥤ H) :
    IsLeftKanExtendedAlong G L ↔ IsIso ((L.lanAdjunction H).counit.app G) :=
  (L.isIso_lanAdjunction_counit_app_iff G).symm

/-- When `L : C ⥤ D` is fully faithful and pointwise left Kan extensions into `H` exist, the left
Kan extension functor `L.lan : (C ⥤ H) ⥤ (D ⥤ H)` is fully faithful. -/
@[expose] noncomputable def lanFullyFaithful (H : Type*) [Category* H] [L.Full] [L.Faithful]
    [∀ F : C ⥤ H, _root_.CategoryTheory.Functor.HasPointwiseLeftKanExtension L F] :
    (L.lan (H := H)).FullyFaithful :=
  have : ∀ F : C ⥤ H, _root_.CategoryTheory.Functor.HasLeftKanExtension L F := fun F ↦
    (_root_.CategoryTheory.Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
      L F).hasLeftKanExtension
  (L.lanAdjunction H).fullyFaithfulLOfIsIsoUnit

/-- Definitional formula for `PaperLib.CategoryTheory.Functor.lanFullyFaithful`. -/
theorem lanFullyFaithful_def (H : Type*) [Category* H] [L.Full] [L.Faithful]
    [∀ F : C ⥤ H, _root_.CategoryTheory.Functor.HasPointwiseLeftKanExtension L F] :
    have : ∀ F : C ⥤ H, _root_.CategoryTheory.Functor.HasLeftKanExtension L F := fun F ↦
      (_root_.CategoryTheory.Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
        L F).hasLeftKanExtension
    lanFullyFaithful L H = (L.lanAdjunction H).fullyFaithfulLOfIsIsoUnit :=
  rfl

/-- When `L : C ⥤ D` is fully faithful and pointwise left Kan extensions exist, every functor of
the form `L.lan.obj F` is left Kan extended along `L`. -/
theorem isLeftKanExtendedAlong_lan_obj [L.Full] [L.Faithful]
    [∀ F : C ⥤ H, _root_.CategoryTheory.Functor.HasPointwiseLeftKanExtension L F] (F : C ⥤ H) :
    IsLeftKanExtendedAlong (L.lan.obj F) L := by
  have : ∀ F' : C ⥤ H, _root_.CategoryTheory.Functor.HasLeftKanExtension L F' := fun F' ↦
    (_root_.CategoryTheory.Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
      L F').hasLeftKanExtension
  rw [isLeftKanExtendedAlong_iff_isIso_counit_app]
  have htri := (L.lanAdjunction H).left_triangle_components F
  have : IsIso (L.lan.map ((L.lanAdjunction H).unit.app F)) := inferInstance
  exact IsIso.of_isIso_fac_left htri

/-- Essential-image characterization: when `L : C ⥤ D` is fully faithful and pointwise left Kan
extensions into `H` exist, `G : D ⥤ H` is left Kan extended along `L` if and only if `G` lies in
the essential image of `L.lan`. -/
theorem isLeftKanExtendedAlong_iff_essImage_lan [L.Full] [L.Faithful]
    [∀ F : C ⥤ H, _root_.CategoryTheory.Functor.HasPointwiseLeftKanExtension L F] (G : D ⥤ H) :
    IsLeftKanExtendedAlong G L ↔ (L.lan (H := H)).essImage G := by
  have : ∀ F' : C ⥤ H, _root_.CategoryTheory.Functor.HasLeftKanExtension L F' := fun F' ↦
    (_root_.CategoryTheory.Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
      L F').hasLeftKanExtension
  refine ⟨fun hG ↦ ?_, fun ⟨F, ⟨e⟩⟩ ↦ (isLeftKanExtendedAlong_lan_obj L F).of_iso e⟩
  have : IsIso ((L.lanAdjunction H).counit.app G) :=
    (isLeftKanExtendedAlong_iff_isIso_counit_app L G).mp hG
  exact ⟨L ⋙ G, ⟨asIso ((L.lanAdjunction H).counit.app G)⟩⟩

end LanAdjunctionAndCoreflection

end Functor

namespace ObjectProperty

section FullSubcategory

variable {D H : Type*} [Category* D] [Category* H]

/-- A functor `G : D ⥤ H` is left Kan extended from an object property (full subcategory)
`P : ObjectProperty D` if `G` is left Kan extended along `P.ι : P.FullSubcategory ⥤ D`. -/
@[expose] def IsLeftKanExtendedFrom (P : _root_.CategoryTheory.ObjectProperty D) (G : D ⥤ H) :
    Prop :=
  Functor.IsLeftKanExtendedAlong G P.ι

/-- `G` is left Kan extended from `P` if and only if `G` is left Kan extended along `P.ι`. -/
lemma isLeftKanExtendedFrom_iff (P : _root_.CategoryTheory.ObjectProperty D) (G : D ⥤ H) :
    IsLeftKanExtendedFrom P G ↔ Functor.IsLeftKanExtendedAlong G P.ι :=
  Iff.rfl

/-- `IsLeftKanExtendedFrom` transfers along natural isomorphisms `G₁ ≅ G₂`. -/
theorem IsLeftKanExtendedFrom.of_iso {P : _root_.CategoryTheory.ObjectProperty D} {G₁ G₂ : D ⥤ H}
    (hG₁ : IsLeftKanExtendedFrom P G₁) (e : G₁ ≅ G₂) :
    IsLeftKanExtendedFrom P G₂ :=
  Functor.IsLeftKanExtendedAlong.of_iso hG₁ e

/-- Invariance of `IsLeftKanExtendedFrom` under natural isomorphism. -/
theorem isLeftKanExtendedFrom_iff_of_iso (P : _root_.CategoryTheory.ObjectProperty D)
    {G₁ G₂ : D ⥤ H} (e : G₁ ≅ G₂) :
    IsLeftKanExtendedFrom P G₁ ↔ IsLeftKanExtendedFrom P G₂ :=
  Functor.isLeftKanExtendedAlong_iff_of_iso e

/-- Two natural transformations out of a functor left Kan extended from `P` are equal if and only
if their components agree on every object satisfying `P`. -/
theorem IsLeftKanExtendedFrom.hom_eq_iff {P : _root_.CategoryTheory.ObjectProperty D}
    {G₁ G₂ : D ⥤ H} (hG₁ : IsLeftKanExtendedFrom P G₁) {φ ψ : G₁ ⟶ G₂} :
    φ = ψ ↔ ∀ X : D, P X → φ.app X = ψ.app X := by
  rw [isLeftKanExtendedFrom_iff] at hG₁
  rw [hG₁.hom_eq_iff_forall_app_eq]
  exact ⟨fun h X hX ↦ h ⟨X, hX⟩, fun h X ↦ h X.obj X.property⟩

/-- Between two functors left Kan extended from `P`, a natural transformation `φ : G₁ ⟶ G₂` is an
isomorphism if and only if `φ.app X` is an isomorphism for every `X` satisfying `P`. -/
theorem IsLeftKanExtendedFrom.isIso_iff {P : _root_.CategoryTheory.ObjectProperty D}
    {G₁ G₂ : D ⥤ H} (hG₁ : IsLeftKanExtendedFrom P G₁)
    (hG₂ : IsLeftKanExtendedFrom P G₂) (φ : G₁ ⟶ G₂) :
    IsIso φ ↔ ∀ X : D, P X → IsIso (φ.app X) := by
  rw [isLeftKanExtendedFrom_iff] at hG₁ hG₂
  rw [hG₁.isIso_iff_forall_isIso_app hG₂]
  exact ⟨fun h X hX ↦ h ⟨X, hX⟩, fun h X ↦ h X.obj X.property⟩

/-- General preorder criterion: if `P` is an object property on a preorder `Q` admitting a monotone
deflationary retraction `r : Q → Q` (`r x ≤ x`, `P (r x)`, and `r x = x` on `P`), then any functor
`G : Q ⥤ H` sending `r x ≤ x` to an isomorphism for all `x : Q` is pointwise (hence universally)
left Kan extended from `P`. -/
theorem isLeftKanExtendedFrom_of_deflationaryRetraction {Q : Type*} [Preorder Q]
    (P : _root_.CategoryTheory.ObjectProperty Q) (r : Q → Q) (hr_mono : Monotone r)
    (hr_le : ∀ x, r x ≤ x) (hr_mem : ∀ x, P (r x)) (hr_id : ∀ x, P x → r x = x) (G : Q ⥤ H)
    (hG : ∀ x : Q, IsIso (G.map (homOfLE (hr_le x)))) :
    IsLeftKanExtendedFrom P G := by
  let E : _root_.CategoryTheory.Functor.LeftExtension P.ι (P.ι ⋙ G) :=
    _root_.CategoryTheory.Functor.LeftExtension.mk G (𝟙 (P.ι ⋙ G))
  have hpt : E.IsPointwiseLeftKanExtension := fun x ↦ by
    let y₀ : P.FullSubcategory := ⟨r x, hr_mem x⟩
    have hy₀ : P.ι.obj y₀ ≤ x := hr_le x
    let t : CostructuredArrow P.ι x := CostructuredArrow.mk (Y := y₀) (homOfLE hy₀)
    have hle_t : ∀ j : CostructuredArrow P.ι x, j.left.obj ≤ r x := fun j ↦
      hr_id j.left.obj j.left.property ▸ hr_mono (leOfHom j.hom)
    let toT : ∀ j : CostructuredArrow P.ι x, j ⟶ t := fun j ↦
      CostructuredArrow.homMk
        (_root_.CategoryTheory.ObjectProperty.homMk (homOfLE (hle_t j))) (Subsingleton.elim _ _)
    have hiso : IsIso ((E.coconeAt x).ι.app t) := by
      have happ : (E.coconeAt x).ι.app t = G.map (homOfLE (hr_le x)) := by
        simp [E, t, y₀]
      rw [happ]
      exact hG x
    exact
      { desc := fun s ↦ inv ((E.coconeAt x).ι.app t) ≫ s.ι.app t
        fac := fun s j ↦ by
          have hw := (E.coconeAt x).w (toT j)
          rw [← hw, assoc, IsIso.hom_inv_id_assoc, s.w (toT j)]
        uniq := fun s m hm ↦ by
          rw [← hm t, IsIso.inv_hom_id_assoc] }
  exact hpt.isLeftKanExtension

end FullSubcategory

end ObjectProperty

end PaperLib.CategoryTheory
