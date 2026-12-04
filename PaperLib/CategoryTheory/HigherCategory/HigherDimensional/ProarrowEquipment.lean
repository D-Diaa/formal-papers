/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.HigherDimensional.DoubleCategory
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Companion–Conjoint Calculus and Proarrow Equipments

This module develops companion and conjoint pairs in strict double categories, essential
uniqueness and functorial composition of companions and conjoints, the induced horizontal internal
adjunction and adjoint equivalence in `CategoryTheory.HorBicat D`, and equipment versus
non-equipment separation on `CategoryTheory.RelDouble` and `CategoryTheory.SquareDouble`:

1. **Companions, conjoints, and proarrow equipments**:
   `PaperLib.CategoryTheory.Companion`, `PaperLib.CategoryTheory.Conjoint`,
   `PaperLib.CategoryTheory.HasCompanions`, `PaperLib.CategoryTheory.HasConjoints`, and
   `PaperLib.CategoryTheory.IsProarrowEquipment` axiomatize companion and conjoint pairs and
   proarrow equipments (strict framed bicategories).
2. **Essential uniqueness, functoriality, and horizontal internal adjunctions**:
   - `PaperLib.CategoryTheory.Companion.uniqueIso`,
     `PaperLib.CategoryTheory.Companion.eq_hom_of_unit`,
     `PaperLib.CategoryTheory.Conjoint.uniqueIso`, and
     `PaperLib.CategoryTheory.Conjoint.eq_hom_of_unit` establish essential uniqueness up to unique
     globular horizontal 2-isomorphism; `PaperLib.CategoryTheory.Companion.id`,
     `PaperLib.CategoryTheory.Conjoint.id`, `PaperLib.CategoryTheory.Companion.comp`, and
     `PaperLib.CategoryTheory.Conjoint.comp` establish vertical identity and composition closure.
   - `PaperLib.CategoryTheory.companionConjointAdj` constructs the internal adjunction `f_* ⊣ f^*`
     in `HorBicat D`, upgraded when `f` is a vertical isomorphism
     (`PaperLib.CategoryTheory.Conjoint.toCompanionInv`,
     `PaperLib.CategoryTheory.Companion.toConjointInv`) to an explicit internal adjoint equivalence
     `PaperLib.CategoryTheory.companionConjointIsoEquiv` /
     `PaperLib.CategoryTheory.companionConjointEquiv`.
3. **Equipments versus non-equipments on nontrivial double categories**:
   - `RelDouble` is a nontrivial proarrow equipment
     (`PaperLib.CategoryTheory.RelDouble.instIsProarrowEquipment`), with graph and cograph relations
     as companions and conjoints (`PaperLib.CategoryTheory.RelDouble.companion`,
     `PaperLib.CategoryTheory.RelDouble.conjoint`).
   - In `SquareDouble C`, every vertical morphism has a companion
     (`PaperLib.CategoryTheory.SquareDouble.instHasCompanions`), while
     `Nonempty (Conjoint f) ↔ IsIso f`
     (`PaperLib.CategoryTheory.SquareDouble.nonempty_conjoint_iff_isIso`,
     `PaperLib.CategoryTheory.SquareDouble.hasConjoints_iff_isGroupoid`,
     `PaperLib.CategoryTheory.SquareDouble.isProarrowEquipment_iff_isGroupoid`), separating
     `HasCompanions` from `IsProarrowEquipment` on `SquareDouble (Type u)`
     (`PaperLib.CategoryTheory.SquareDouble.not_hasConjoints_type`,
     `PaperLib.CategoryTheory.SquareDouble.not_isProarrowEquipment_type`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Companion`, `PaperLib.CategoryTheory.Conjoint`,
  `PaperLib.CategoryTheory.HasCompanions`, `PaperLib.CategoryTheory.HasConjoints`,
  `PaperLib.CategoryTheory.IsProarrowEquipment`: companion pairs, conjoint pairs, and proarrow
  equipments.
- `PaperLib.CategoryTheory.Companion.id`, `PaperLib.CategoryTheory.Companion.hom`,
  `PaperLib.CategoryTheory.Companion.uniqueIso`, `PaperLib.CategoryTheory.Companion.comp`,
  `PaperLib.CategoryTheory.Conjoint.id`, `PaperLib.CategoryTheory.Conjoint.hom`,
  `PaperLib.CategoryTheory.Conjoint.uniqueIso`, `PaperLib.CategoryTheory.Conjoint.comp`,
  `PaperLib.CategoryTheory.Conjoint.toCompanionInv`,
  `PaperLib.CategoryTheory.Companion.toConjointInv`: identity, composition, canonical comparison
  isomorphisms, and inversion along vertical isomorphisms.
- `PaperLib.CategoryTheory.companionConjointUnit`,
  `PaperLib.CategoryTheory.companionConjointCounit`,
  `PaperLib.CategoryTheory.companionConjointAdj`,
  `PaperLib.CategoryTheory.companionConjointIsoEquiv`,
  `PaperLib.CategoryTheory.companionConjointEquiv`: horizontal internal adjunction `f_* ⊣ f^*` and
  adjoint equivalence for vertical isomorphisms.
- `PaperLib.CategoryTheory.RelDouble.companion`, `PaperLib.CategoryTheory.RelDouble.conjoint`,
  `PaperLib.CategoryTheory.SquareDouble.companion`,
  `PaperLib.CategoryTheory.SquareDouble.conjointOfIsIso`,
  `PaperLib.CategoryTheory.SquareDouble.constZeroMap`: companion and conjoint constructions on
  `RelDouble` and `SquareDouble`.

## Main results

- `PaperLib.CategoryTheory.isProarrowEquipment_iff`: characterization of `IsProarrowEquipment D`
  as `HasCompanions D ∧ HasConjoints D`.
- `PaperLib.CategoryTheory.Companion.unit_vComp_hom`,
  `PaperLib.CategoryTheory.Companion.hom_vComp_counit`,
  `PaperLib.CategoryTheory.Companion.eq_hom_of_unit`,
  `PaperLib.CategoryTheory.Conjoint.unit_vComp_hom`,
  `PaperLib.CategoryTheory.Conjoint.hom_vComp_counit`,
  `PaperLib.CategoryTheory.Conjoint.eq_hom_of_unit`: essential uniqueness of companions and
  conjoints.
- `PaperLib.CategoryTheory.RelDouble.instIsProarrowEquipment`,
  `PaperLib.CategoryTheory.SquareDouble.instHasCompanions`,
  `PaperLib.CategoryTheory.SquareDouble.nonempty_conjoint_iff_isIso`,
  `PaperLib.CategoryTheory.SquareDouble.hasConjoints_iff_isGroupoid`,
  `PaperLib.CategoryTheory.SquareDouble.isProarrowEquipment_iff_isGroupoid`,
  `PaperLib.CategoryTheory.SquareDouble.not_hasConjoints_type`,
  `PaperLib.CategoryTheory.SquareDouble.not_isProarrowEquipment_type`: positive equipment and
  negative separation theorems on nontrivial double categories.

## References

* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738.

## Tags

double category, proarrow equipment, framed bicategory, companion, conjoint
-/

public section

open CategoryTheory CategoryTheory.StrictDoubleCategory CategoryTheory.Bicategory

namespace PaperLib.CategoryTheory

universe w v₁ v₂ u

section Equipment

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- A companion `(f_*, η_f, ε_f)` of a vertical morphism `f : a ⟶ b` in a strict double category
consists of a proarrow `pro : Pro a b`, a unit square `unit : Sq (hId a) (𝟙 a) f pro`, and a
counit square `counit : Sq pro f (𝟙 b) (hId b)` satisfying the vertical and horizontal companion
triangle identities `unit ⋆_v counit ≍ hIdSq f` and `unit ⋆_h counit ≍ vIdSq pro`. -/
structure Companion {a b : D} (f : a ⟶ b) where
  /-- Underlying companion proarrow `f_* : Pro a b`. -/
  pro : Pro a b
  /-- Companion unit square `η_f : Sq (hId a) (𝟙 a) f pro`. -/
  unit : Sq (hId a) (𝟙 a) f pro
  /-- Companion counit square `ε_f : Sq pro f (𝟙 b) (hId b)`. -/
  counit : Sq pro f (𝟙 b) (hId b)
  /-- Vertical companion triangle identity `η_f ⋆_v ε_f ≍ U_f`. -/
  unit_vComp_counit : HEq (vCompSq unit counit) (hIdSq f)
  /-- Horizontal companion triangle identity `η_f ⋆_h ε_f ≍ id^v_{f_*}`. -/
  unit_hComp_counit : HEq (hCompSq unit counit) (vIdSq pro)

/-- A conjoint `(f^*, η̄_f, ε̄_f)` of a vertical morphism `f : a ⟶ b` in a strict double category
consists of a proarrow `pro : Pro b a`, a unit square `unit : Sq (hId a) f (𝟙 a) pro`, and a
counit square `counit : Sq pro (𝟙 b) f (hId b)` satisfying the vertical and horizontal conjoint
triangle identities `unit ⋆_v counit ≍ hIdSq f` and `counit ⋆_h unit ≍ vIdSq pro`. -/
structure Conjoint {a b : D} (f : a ⟶ b) where
  /-- Underlying conjoint proarrow `f^* : Pro b a`. -/
  pro : Pro b a
  /-- Conjoint unit square `η̄_f : Sq (hId a) f (𝟙 a) pro`. -/
  unit : Sq (hId a) f (𝟙 a) pro
  /-- Conjoint counit square `ε̄_f : Sq pro (𝟙 b) f (hId b)`. -/
  counit : Sq pro (𝟙 b) f (hId b)
  /-- Vertical conjoint triangle identity `η̄_f ⋆_v ε̄_f ≍ U_f`. -/
  unit_vComp_counit : HEq (vCompSq unit counit) (hIdSq f)
  /-- Horizontal conjoint triangle identity `ε̄_f ⋆_h η̄_f ≍ id^v_{f^*}`. -/
  counit_hComp_unit : HEq (hCompSq counit unit) (vIdSq pro)

/-- A strict double category `D` `HasCompanions` if every vertical morphism admits a companion. -/
class HasCompanions (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] : Prop where
  /-- Existence of a companion for every vertical morphism `f : a ⟶ b`. -/
  has_companion {a b : D} (f : a ⟶ b) : Nonempty (Companion f)

/-- A strict double category `D` `HasConjoints` if every vertical morphism admits a conjoint. -/
class HasConjoints (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] : Prop where
  /-- Existence of a conjoint for every vertical morphism `f : a ⟶ b`. -/
  has_conjoint {a b : D} (f : a ⟶ b) : Nonempty (Conjoint f)

/-- A strict double category `D` is a proarrow equipment (`IsProarrowEquipment D`, also called a
strict framed bicategory) if every vertical morphism admits both a companion and a conjoint. -/
class IsProarrowEquipment (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] : Prop extends
    HasCompanions D, HasConjoints D

/-- Characterization of `IsProarrowEquipment D` as the conjunction
`HasCompanions D ∧ HasConjoints D`. -/
lemma isProarrowEquipment_iff (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    IsProarrowEquipment D ↔ HasCompanions D ∧ HasConjoints D :=
  ⟨fun h ↦ ⟨h.toHasCompanions, h.toHasConjoints⟩,
   fun h ↦ { toHasCompanions := h.1, toHasConjoints := h.2 }⟩

namespace Companion

/-- The horizontal unit `hId a` is a companion of the vertical identity `𝟙 a`. -/
@[expose]
def id (a : D) : Companion (𝟙 a) where
  pro := hId a
  unit := vIdSq (hId a)
  counit := vIdSq (hId a)
  unit_vComp_counit := by
    rw [hIdSq_id]
    exact vIdSq_vCompSq (vIdSq (hId a))
  unit_hComp_counit := vIdSq_hCompSq_globular (vIdSq (hId a))

/-- The underlying proarrow of `Companion.id a` is `hId a`. -/
@[simp] lemma id_pro (a : D) : (id a).pro = hId a := rfl

/-- Transport a companion along an equality of vertical morphisms. -/
@[expose]
def cast {a b : D} {f f' : a ⟶ b} (h : f = f') (c : Companion f) : Companion f' :=
  h ▸ c

/-- Transporting a companion preserves its underlying proarrow. -/
@[simp]
lemma cast_pro {a b : D} {f f' : a ⟶ b} (h : f = f') (c : Companion f) :
    (cast h c).pro = c.pro := by
  subst h; rfl

/-- Canonical globular horizontal comparison 2-cell `c₁.pro ⟶ c₂.pro` between two companions of
the same vertical morphism `f`, obtained by horizontally pasting `c₂.unit` and `c₁.counit`. -/
@[expose]
def hom {a b : D} {f : a ⟶ b} (c₁ c₂ : Companion f) : GlobularHorSq c₁.pro c₂.pro :=
  castSq (hId_hComp c₁.pro) rfl rfl (hComp_hId c₂.pro) (hCompSq c₂.unit c₁.counit)

/-- `Companion.hom c₁ c₂` is heterogeneously equal to `hCompSq c₂.unit c₁.counit`. -/
lemma hom_heq {a b : D} {f : a ⟶ b} (c₁ c₂ : Companion f) :
    HEq (hom c₁ c₂) (hCompSq c₂.unit c₁.counit) :=
  castSq_heq _ _ _ _ _

/-- Compatibility `c₁.unit ⋆_v hom c₁ c₂ ≍ c₂.unit` of the canonical companion comparison with
companion units. -/
lemma unit_vComp_hom {a b : D} {f : a ⟶ b} (c₁ c₂ : Companion f) :
    HEq (vCompSq c₁.unit (hom c₁ c₂)) c₂.unit := by
  have hLeftUnit : HEq c₁.unit (hCompSq (vIdSq (hId a)) c₁.unit) := by
    rw [← hIdSq_id a]; exact (hIdSq_hCompSq c₁.unit).symm
  have hCast := vCompSq_heq (hId_hComp (hId a)).symm (hId_hComp c₁.pro).symm
    (hComp_hId c₂.pro).symm rfl rfl rfl rfl hLeftUnit (hom_heq c₁ c₂)
  have hInter := (interchange (vIdSq (hId a)) c₂.unit c₁.unit c₁.counit).symm
  have hCollapse := hCompSq_heq rfl rfl rfl rfl
    (Category.id_comp (𝟙 a)) (Category.id_comp f) (Category.comp_id f)
    (vIdSq_vCompSq c₂.unit) c₁.unit_vComp_counit
  exact (hCast.trans (heq_of_eq hInter)).trans (hCollapse.trans (hCompSq_hIdSq c₂.unit))

/-- Compatibility `hom c₁ c₂ ⋆_v c₂.counit ≍ c₁.counit` of the canonical companion comparison with
companion counits. -/
lemma hom_vComp_counit {a b : D} {f : a ⟶ b} (c₁ c₂ : Companion f) :
    HEq (vCompSq (hom c₁ c₂) c₂.counit) c₁.counit := by
  have hRightUnit : HEq c₂.counit (hCompSq c₂.counit (vIdSq (hId b))) := by
    rw [← hIdSq_id b]; exact (hCompSq_hIdSq c₂.counit).symm
  have hCast := vCompSq_heq (hId_hComp c₁.pro).symm (hComp_hId c₂.pro).symm
    (hComp_hId (hId b)).symm rfl rfl rfl rfl (hom_heq c₁ c₂) hRightUnit
  have hInter := (interchange c₂.unit c₂.counit c₁.counit (vIdSq (hId b))).symm
  have hCollapse := hCompSq_heq rfl rfl rfl rfl
    (Category.id_comp f) (Category.comp_id f) (Category.id_comp (𝟙 b))
    c₂.unit_vComp_counit (vCompSq_vIdSq c₁.counit)
  exact (hCast.trans (heq_of_eq hInter)).trans (hCollapse.trans (hIdSq_hCompSq c₁.counit))

/-- Vertical inverse law `hom c₁ c₂ ⋆_v hom c₂ c₁ ≍ vIdSq c₁.pro` between companion comparisons. -/
lemma hom_vCompSq_hom {a b : D} {f : a ⟶ b} (c₁ c₂ : Companion f) :
    HEq (vCompSq (hom c₁ c₂) (hom c₂ c₁)) (vIdSq c₁.pro) := by
  have hCast := vCompSq_heq (hId_hComp c₁.pro).symm (hId_hComp c₂.pro).symm
    (hComp_hId c₁.pro).symm rfl rfl rfl rfl
    (vIdSq_hCompSq_globular (hom c₁ c₂)).symm (hom_heq c₂ c₁)
  have hInter := (interchange (vIdSq (hId a)) c₁.unit (hom c₁ c₂) c₂.counit).symm
  have hCollapse := hCompSq_heq rfl rfl rfl rfl
    (Category.id_comp (𝟙 a)) (Category.id_comp f) (Category.id_comp (𝟙 b))
    (vIdSq_vCompSq c₁.unit) (hom_vComp_counit c₁ c₂)
  exact (hCast.trans (heq_of_eq hInter)).trans (hCollapse.trans c₁.unit_hComp_counit)

/-- Canonical globular 2-isomorphism `c₁.pro ≅ c₂.pro` in `HorBicat D` between any two companions
of the same vertical morphism `f`. -/
@[expose]
def uniqueIso {a b : D} {f : a ⟶ b} (c₁ c₂ : Companion f) :
    HorBicat.ofPro c₁.pro ≅ HorBicat.ofPro c₂.pro where
  hom := hom c₁ c₂
  inv := hom c₂ c₁
  hom_inv_id := eq_of_heq ((vCompGlobular_heq _ _).trans (hom_vCompSq_hom c₁ c₂))
  inv_hom_id := eq_of_heq ((vCompGlobular_heq _ _).trans (hom_vCompSq_hom c₂ c₁))

/-- The forward 2-cell of `Companion.uniqueIso c₁ c₂` is `Companion.hom c₁ c₂`. -/
@[simp]
lemma uniqueIso_hom {a b : D} {f : a ⟶ b} (c₁ c₂ : Companion f) :
    (uniqueIso c₁ c₂).hom = hom c₁ c₂ := rfl

/-- The inverse 2-cell of `Companion.uniqueIso c₁ c₂` is `Companion.hom c₂ c₁`. -/
@[simp]
lemma uniqueIso_inv {a b : D} {f : a ⟶ b} (c₁ c₂ : Companion f) :
    (uniqueIso c₁ c₂).inv = hom c₂ c₁ := rfl

/-- Uniqueness of the companion comparison: any globular horizontal 2-cell `φ` satisfying
`c₁.unit ⋆_v φ ≍ c₂.unit` equals `Companion.hom c₁ c₂`. -/
lemma eq_hom_of_unit {a b : D} {f : a ⟶ b} (c₁ c₂ : Companion f)
    (φ : GlobularHorSq c₁.pro c₂.pro) (hφ : HEq (vCompSq c₁.unit φ) c₂.unit) :
    φ = hom c₁ c₂ := by
  refine eq_of_heq ?_
  have hIdLeft := (vIdSq_vCompSq φ).symm
  have hCast := vCompSq_heq (hId_hComp c₁.pro).symm (hComp_hId c₁.pro).symm
    (hComp_hId c₂.pro).symm rfl rfl rfl rfl
    c₁.unit_hComp_counit.symm (hCompSq_vIdSq_globular φ).symm
  have hInter := (interchange c₁.unit φ c₁.counit (vIdSq (hId b))).symm
  have hCollapse := hCompSq_heq rfl rfl rfl rfl
    (Category.id_comp (𝟙 a)) (Category.comp_id f) (Category.id_comp (𝟙 b))
    hφ (vCompSq_vIdSq c₁.counit)
  exact hIdLeft.trans
    ((hCast.trans (heq_of_eq hInter)).trans (hCollapse.trans (hom_heq c₁ c₂).symm))

private lemma comp_unit_vComp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (cf : Companion f) (cg : Companion g) :
    HEq
      (vCompSq
        (castSq rfl (Category.id_comp (𝟙 a)) rfl rfl
          (vCompSq cf.unit (castSq (hComp_hId cf.pro) rfl rfl rfl
            (hCompSq (vIdSq cf.pro) cg.unit))))
        (castSq rfl rfl (Category.comp_id (𝟙 c)) rfl
          (vCompSq (castSq rfl rfl rfl (hId_hComp cg.pro)
            (hCompSq cf.counit (vIdSq cg.pro))) cg.counit)))
      (hIdSq (f ≫ g)) := by
  -- Step 1: rewrite the outer unit and counit squares as `vCompSq u1 u2` and `vCompSq c1 c2`.
  let u1 := hCompSq cf.unit (hIdSq f)
  let u2 := hCompSq (vIdSq cf.pro) cg.unit
  let c1 := hCompSq cf.counit (vIdSq cg.pro)
  let c2 := hCompSq (hIdSq g) cg.counit
  have hu : HEq (castSq rfl (Category.id_comp (𝟙 a)) rfl rfl
      (vCompSq cf.unit (castSq (hComp_hId cf.pro) rfl rfl rfl u2)))
      (vCompSq u1 u2) := by
    refine (castSq_heq _ _ _ _ _).trans ?_
    exact vCompSq_heq (hComp_hId (hId a)).symm (hComp_hId cf.pro).symm rfl
      rfl rfl rfl rfl (hCompSq_hIdSq cf.unit).symm (castSq_heq _ _ _ _ _)
  have hc : HEq (castSq rfl rfl (Category.comp_id (𝟙 c)) rfl
      (vCompSq (castSq rfl rfl rfl (hId_hComp cg.pro) c1) cg.counit))
      (vCompSq c1 c2) := by
    refine (castSq_heq _ _ _ _ _).trans ?_
    exact vCompSq_heq rfl (hId_hComp cg.pro).symm (hId_hComp (hId c)).symm
      rfl rfl rfl rfl (castSq_heq _ _ _ _ _) (hIdSq_hCompSq cg.counit).symm
  -- Step 2: exchange the middle squares `u2` and `c1` to `hCompSq cf.counit cg.unit`.
  have hmid : HEq (vCompSq u2 c1) (hCompSq cf.counit cg.unit) := by
    rw [← interchange]
    exact hCompSq_heq rfl rfl rfl rfl
      (Category.id_comp f) (Category.id_comp (𝟙 b)) (Category.comp_id g)
      (vIdSq_vCompSq cf.counit) (vCompSq_vIdSq cg.unit)
  have hInner : HEq (vCompSq (vCompSq u1 u2) (vCompSq c1 c2))
      (vCompSq u1 (vCompSq (hCompSq cf.counit cg.unit) c2)) := by
    have a1 := vCompSq_assoc u1 u2 (vCompSq c1 c2)
    have a2 := vCompSq_heq rfl rfl rfl rfl rfl
      (Category.assoc (𝟙 a) f g).symm (Category.assoc g (𝟙 c) (𝟙 c)).symm
      (HEq.refl u1) (vCompSq_assoc u2 c1 c2).symm
    have a3 := vCompSq_heq rfl rfl rfl rfl rfl
      (by simp) (by simp) (HEq.refl u1)
      (vCompSq_heq rfl rfl rfl (Category.id_comp f) (Category.comp_id g) rfl rfl
        hmid (HEq.refl c2))
    exact a1.trans (a2.trans a3)
  -- Step 3: apply interchange across the top and bottom rows to collapse via `cf` and `cg`.
  have hOuter : HEq (vCompSq u1 (vCompSq (hCompSq cf.counit cg.unit) c2))
      (hCompSq (hIdSq (f ≫ g)) (hIdSq (f ≫ g))) := by
    have b1 := (vCompSq_assoc u1 (hCompSq cf.counit cg.unit) c2).symm
    have b2 := vCompSq_heq rfl rfl rfl rfl rfl rfl rfl
      (heq_of_eq (interchange cf.unit cf.counit (hIdSq f) cg.unit).symm) (HEq.refl c2)
    have b3 := heq_of_eq (interchange (vCompSq cf.unit cf.counit) (hIdSq g)
      (vCompSq (hIdSq f) cg.unit) cg.counit).symm
    have bL : HEq (vCompSq (vCompSq cf.unit cf.counit) (hIdSq g)) (hIdSq (f ≫ g)) := by
      refine (vCompSq_heq rfl rfl rfl (Category.id_comp f) (Category.comp_id f) rfl rfl
        cf.unit_vComp_counit (HEq.refl (hIdSq g))).trans ?_
      exact heq_of_eq (hIdSq_comp f g).symm
    have bR : HEq (vCompSq (vCompSq (hIdSq f) cg.unit) cg.counit) (hIdSq (f ≫ g)) := by
      refine (vCompSq_assoc (hIdSq f) cg.unit cg.counit).trans ?_
      refine (vCompSq_heq rfl rfl rfl rfl rfl (Category.id_comp g) (Category.comp_id g)
        (HEq.refl (hIdSq f)) cg.unit_vComp_counit).trans ?_
      exact heq_of_eq (hIdSq_comp f g).symm
    have b4 := hCompSq_heq rfl rfl rfl rfl (by simp) (by simp) (by simp) bL bR
    exact b1.trans (b2.trans (b3.trans b4))
  have hUnfold := vCompSq_heq (hComp_hId (hId a)).symm rfl (hId_hComp (hId c)).symm
    (Category.id_comp (𝟙 a)).symm rfl rfl (Category.comp_id (𝟙 c)).symm hu hc
  exact hUnfold.trans (hInner.trans (hOuter.trans (hCompSq_hIdSq (hIdSq (f ≫ g)))))

private lemma comp_unit_hComp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (cf : Companion f) (cg : Companion g) :
    HEq
      (hCompSq
        (castSq rfl (Category.id_comp (𝟙 a)) rfl rfl
          (vCompSq cf.unit (castSq (hComp_hId cf.pro) rfl rfl rfl
            (hCompSq (vIdSq cf.pro) cg.unit))))
        (castSq rfl rfl (Category.comp_id (𝟙 c)) rfl
          (vCompSq (castSq rfl rfl rfl (hId_hComp cg.pro)
            (hCompSq cf.counit (vIdSq cg.pro))) cg.counit)))
      (vIdSq (hComp cf.pro cg.pro)) := by
  -- Step 1: apply middle-four interchange to decompose the horizontal composite into two rows.
  let u2 := castSq (hComp_hId cf.pro) rfl rfl rfl (hCompSq (vIdSq cf.pro) cg.unit)
  let c1 := castSq rfl rfl rfl (hId_hComp cg.pro) (hCompSq cf.counit (vIdSq cg.pro))
  have hu0 := castSq_heq rfl (Category.id_comp (𝟙 a)) rfl rfl (vCompSq cf.unit u2)
  have hc0 := castSq_heq rfl rfl (Category.comp_id (𝟙 c)) rfl (vCompSq c1 cg.counit)
  have hUnfold := hCompSq_heq rfl rfl rfl rfl
    (Category.id_comp (𝟙 a)).symm rfl (Category.comp_id (𝟙 c)).symm hu0 hc0
  have hInter := hUnfold.trans (heq_of_eq (interchange cf.unit u2 c1 cg.counit))
  -- Step 2: collapse the top and bottom rows to `vIdSq (hComp cf.pro cg.pro)`.
  have htop : HEq (hCompSq cf.unit c1) (vIdSq (hComp cf.pro cg.pro)) := by
    refine (hCompSq_heq rfl rfl rfl (hId_hComp cg.pro).symm rfl rfl rfl
      (HEq.refl cf.unit) (castSq_heq _ _ _ _ _)).trans ?_
    refine (hCompSq_assoc cf.unit cf.counit (vIdSq cg.pro)).symm.trans ?_
    refine (hCompSq_heq (hId_hComp cf.pro) rfl (hComp_hId cf.pro) rfl rfl rfl rfl
      cf.unit_hComp_counit (HEq.refl (vIdSq cg.pro))).trans ?_
    exact heq_of_eq (hCompSq_vIdSq cf.pro cg.pro)
  have hbot : HEq (hCompSq u2 cg.counit) (vIdSq (hComp cf.pro cg.pro)) := by
    refine (hCompSq_heq (hComp_hId cf.pro).symm rfl rfl rfl rfl rfl rfl
      (castSq_heq _ _ _ _ _) (HEq.refl cg.counit)).trans ?_
    refine (hCompSq_assoc (vIdSq cf.pro) cg.unit cg.counit).trans ?_
    refine (hCompSq_heq rfl (hId_hComp cg.pro) rfl (hComp_hId cg.pro) rfl rfl rfl
      (HEq.refl (vIdSq cf.pro)) cg.unit_hComp_counit).trans ?_
    exact heq_of_eq (hCompSq_vIdSq cf.pro cg.pro)
  have hVert := vCompSq_heq
    (hId_hComp (hComp cf.pro cg.pro)) rfl (hComp_hId (hComp cf.pro cg.pro))
    rfl rfl rfl rfl htop hbot
  exact hInter.trans (hVert.trans (vIdSq_vCompSq (vIdSq (hComp cf.pro cg.pro))))

/-- Covariant composition of companions: if `cf` is a companion of `f : a ⟶ b` and `cg` is a
companion of `g : b ⟶ c`, then `hComp cf.pro cg.pro` (`f_* ⊙ g_*`) is a companion of `f ≫ g`. -/
@[expose]
def comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (cf : Companion f) (cg : Companion g) :
    Companion (f ≫ g) where
  pro := hComp cf.pro cg.pro
  unit := castSq rfl (Category.id_comp (𝟙 a)) rfl rfl
    (vCompSq cf.unit (castSq (hComp_hId cf.pro) rfl rfl rfl (hCompSq (vIdSq cf.pro) cg.unit)))
  counit := castSq rfl rfl (Category.comp_id (𝟙 c)) rfl
    (vCompSq (castSq rfl rfl rfl (hId_hComp cg.pro) (hCompSq cf.counit (vIdSq cg.pro))) cg.counit)
  unit_vComp_counit := by exact comp_unit_vComp_counit cf cg
  unit_hComp_counit := by exact comp_unit_hComp_counit cf cg

/-- The underlying proarrow of `cf.comp cg` is `hComp cf.pro cg.pro`. -/
@[simp]
lemma comp_pro {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (cf : Companion f) (cg : Companion g) :
    (cf.comp cg).pro = hComp cf.pro cg.pro := rfl

end Companion

namespace Conjoint

/-- View a conjoint of `f` in `D` as a companion of `f` in the horizontal opposite
`HorOpDouble D`. -/
@[expose]
def toHorOpCompanion {a b : D} {f : a ⟶ b} (j : Conjoint f) :
    Companion (D := HorOpDouble D) (HorOpDouble.ofHom f) where
  pro := j.pro
  unit := j.unit
  counit := j.counit
  unit_vComp_counit := j.unit_vComp_counit
  unit_hComp_counit := j.counit_hComp_unit

/-- View a companion of `f` in `HorOpDouble D` as a conjoint of `f` in `D`. -/
@[expose]
def ofHorOpCompanion {a b : D} {f : a ⟶ b}
    (c : Companion (D := HorOpDouble D) (HorOpDouble.ofHom f)) : Conjoint f where
  pro := c.pro
  unit := c.unit
  counit := c.counit
  unit_vComp_counit := c.unit_vComp_counit
  counit_hComp_unit := c.unit_hComp_counit

/-- The horizontal unit `hId a` is a conjoint of the vertical identity `𝟙 a`. -/
@[expose]
def id (a : D) : Conjoint (𝟙 a) :=
  ofHorOpCompanion (Companion.id (HorOpDouble.mk a))

/-- The underlying proarrow of `Conjoint.id a` is `hId a`. -/
@[simp] lemma id_pro (a : D) : (id a).pro = hId a := rfl

/-- Canonical globular horizontal comparison 2-cell `j₁.pro ⟶ j₂.pro` between two conjoints of
the same vertical morphism `f`, obtained by horizontally pasting `j₁.counit` and `j₂.unit`. -/
@[expose]
def hom {a b : D} {f : a ⟶ b} (j₁ j₂ : Conjoint f) : GlobularHorSq j₁.pro j₂.pro :=
  castSq (hComp_hId j₁.pro) rfl rfl (hId_hComp j₂.pro) (hCompSq j₁.counit j₂.unit)

/-- `Conjoint.hom j₁ j₂` is heterogeneously equal to `hCompSq j₁.counit j₂.unit`. -/
lemma hom_heq {a b : D} {f : a ⟶ b} (j₁ j₂ : Conjoint f) :
    HEq (hom j₁ j₂) (hCompSq j₁.counit j₂.unit) :=
  castSq_heq _ _ _ _ _

/-- Compatibility `j₁.unit ⋆_v hom j₁ j₂ ≍ j₂.unit` of the canonical conjoint comparison with
conjoint units. -/
lemma unit_vComp_hom {a b : D} {f : a ⟶ b} (j₁ j₂ : Conjoint f) :
    HEq (vCompSq j₁.unit (hom j₁ j₂)) j₂.unit :=
  Companion.unit_vComp_hom j₁.toHorOpCompanion j₂.toHorOpCompanion

/-- Compatibility `hom j₁ j₂ ⋆_v j₂.counit ≍ j₁.counit` of the canonical conjoint comparison with
conjoint counits. -/
lemma hom_vComp_counit {a b : D} {f : a ⟶ b} (j₁ j₂ : Conjoint f) :
    HEq (vCompSq (hom j₁ j₂) j₂.counit) j₁.counit :=
  Companion.hom_vComp_counit j₁.toHorOpCompanion j₂.toHorOpCompanion

/-- Canonical globular 2-isomorphism `j₁.pro ≅ j₂.pro` in `HorBicat D` between any two conjoints
of the same vertical morphism `f`. -/
@[expose]
def uniqueIso {a b : D} {f : a ⟶ b} (j₁ j₂ : Conjoint f) :
    HorBicat.ofPro j₁.pro ≅ HorBicat.ofPro j₂.pro where
  hom := hom j₁ j₂
  inv := hom j₂ j₁
  hom_inv_id := eq_of_heq ((vCompGlobular_heq _ _).trans
    (Companion.hom_vCompSq_hom j₁.toHorOpCompanion j₂.toHorOpCompanion))
  inv_hom_id := eq_of_heq ((vCompGlobular_heq _ _).trans
    (Companion.hom_vCompSq_hom j₂.toHorOpCompanion j₁.toHorOpCompanion))

/-- The forward 2-cell of `Conjoint.uniqueIso j₁ j₂` is `Conjoint.hom j₁ j₂`. -/
@[simp]
lemma uniqueIso_hom {a b : D} {f : a ⟶ b} (j₁ j₂ : Conjoint f) :
    (uniqueIso j₁ j₂).hom = hom j₁ j₂ := rfl

/-- The inverse 2-cell of `Conjoint.uniqueIso j₁ j₂` is `Conjoint.hom j₂ j₁`. -/
@[simp]
lemma uniqueIso_inv {a b : D} {f : a ⟶ b} (j₁ j₂ : Conjoint f) :
    (uniqueIso j₁ j₂).inv = hom j₂ j₁ := rfl

/-- Uniqueness of the conjoint comparison: any globular horizontal 2-cell `ψ` satisfying
`j₁.unit ⋆_v ψ ≍ j₂.unit` equals `Conjoint.hom j₁ j₂`. -/
lemma eq_hom_of_unit {a b : D} {f : a ⟶ b} (j₁ j₂ : Conjoint f)
    (ψ : GlobularHorSq j₁.pro j₂.pro) (hψ : HEq (vCompSq j₁.unit ψ) j₂.unit) :
    ψ = hom j₁ j₂ :=
  Companion.eq_hom_of_unit j₁.toHorOpCompanion j₂.toHorOpCompanion ψ hψ

/-- Contravariant composition of conjoints: if `jf` is a conjoint of `f : a ⟶ b` and `jg` is a
conjoint of `g : b ⟶ c`, then `hComp jg.pro jf.pro` (`g^* ⊙ f^*`) is a conjoint of `f ≫ g`. -/
@[expose]
def comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (jf : Conjoint f) (jg : Conjoint g) :
    Conjoint (f ≫ g) :=
  ofHorOpCompanion (jf.toHorOpCompanion.comp jg.toHorOpCompanion)

/-- The underlying proarrow of `jf.comp jg` is `hComp jg.pro jf.pro`. -/
@[simp]
lemma comp_pro {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (jf : Conjoint f) (jg : Conjoint g) :
    (jf.comp jg).pro = hComp jg.pro jf.pro := rfl

private lemma toCompanionInv_unit_vComp_counit {a b : D} (e : a ≅ b) (j : Conjoint e.hom) :
    HEq
      (vCompSq
        (castSq rfl e.inv_hom_id (Category.comp_id e.inv) rfl
          (vCompSq (hIdSq e.inv) j.unit))
        (castSq rfl (Category.id_comp e.inv) e.hom_inv_id rfl
          (vCompSq j.counit (hIdSq e.inv))))
      (hIdSq e.inv) := by
  have hu0 := castSq_heq rfl e.inv_hom_id (Category.comp_id e.inv) rfl
    (vCompSq (hIdSq e.inv) j.unit)
  have hc0 := castSq_heq rfl (Category.id_comp e.inv) e.hom_inv_id rfl
    (vCompSq j.counit (hIdSq e.inv))
  have hUnfold := vCompSq_heq rfl rfl rfl
    e.inv_hom_id.symm (Category.comp_id e.inv).symm
    (Category.id_comp e.inv).symm e.hom_inv_id.symm hu0 hc0
  have hAssocOuter := vCompSq_assoc (hIdSq e.inv) j.unit (vCompSq j.counit (hIdSq e.inv))
  have hAssocInner := vCompSq_heq rfl rfl rfl rfl rfl
    (Category.assoc e.hom (𝟙 b) e.inv).symm (Category.assoc (𝟙 a) e.hom e.inv).symm
    (HEq.refl (hIdSq e.inv)) (vCompSq_assoc j.unit j.counit (hIdSq e.inv)).symm
  have hCancelMid := vCompSq_heq rfl rfl rfl rfl rfl (by simp) (by simp)
    (HEq.refl (hIdSq e.inv))
    (vCompSq_heq rfl rfl rfl (Category.comp_id e.hom) (Category.id_comp e.hom) rfl rfl
      j.unit_vComp_counit (HEq.refl (hIdSq e.inv)))
  have hCollapse :
      HEq (vCompSq (hIdSq e.inv) (vCompSq (hIdSq e.hom) (hIdSq e.inv))) (hIdSq e.inv) := by
    rw [← hIdSq_comp, ← hIdSq_comp, e.hom_inv_id, Category.comp_id]
  exact hUnfold.trans (hAssocOuter.trans (hAssocInner.trans (hCancelMid.trans hCollapse)))

private lemma toCompanionInv_unit_hComp_counit {a b : D} (e : a ≅ b) (j : Conjoint e.hom) :
    HEq
      (hCompSq
        (castSq rfl e.inv_hom_id (Category.comp_id e.inv) rfl
          (vCompSq (hIdSq e.inv) j.unit))
        (castSq rfl (Category.id_comp e.inv) e.hom_inv_id rfl
          (vCompSq j.counit (hIdSq e.inv))))
      (vIdSq j.pro) := by
  -- Step 1: border the horizontal composite with `ε̄_e ⋆_h η̄_e` above and below.
  let u := castSq rfl e.inv_hom_id (Category.comp_id e.inv) rfl (vCompSq (hIdSq e.inv) j.unit)
  let k := castSq rfl (Category.id_comp e.inv) e.hom_inv_id rfl (vCompSq j.counit (hIdSq e.inv))
  let m := hCompSq u k
  let mid := castSq (hId_hComp j.pro) rfl rfl (hComp_hId j.pro) m
  have hu0 := castSq_heq rfl e.inv_hom_id (Category.comp_id e.inv) rfl
    (vCompSq (hIdSq e.inv) j.unit)
  have hk0 := castSq_heq rfl (Category.id_comp e.inv) e.hom_inv_id rfl
    (vCompSq j.counit (hIdSq e.inv))
  have hmid : HEq m mid := (castSq_heq _ _ _ _ _).symm
  have hRow : HEq mid
      (vCompSq (hCompSq j.counit j.unit) (vCompSq m (hCompSq j.counit j.unit))) := by
    have hRight : HEq mid (vCompSq m (hCompSq j.counit j.unit)) :=
      (vCompSq_vIdSq mid).symm.trans <|
        vCompSq_heq (hId_hComp j.pro).symm (hComp_hId j.pro).symm (hId_hComp j.pro).symm
          rfl rfl rfl rfl hmid.symm j.counit_hComp_unit.symm
    exact (vIdSq_vCompSq mid).symm.trans <|
      vCompSq_heq (hComp_hId j.pro).symm (hId_hComp j.pro).symm (hId_hComp j.pro).symm
        rfl rfl (Category.id_comp (𝟙 b)).symm (Category.id_comp (𝟙 a)).symm
        j.counit_hComp_unit.symm hRight
  -- Step 2: apply middle-four interchange to factor the grid into left and right columns.
  rw [← interchange, ← interchange] at hRow
  have hCol1 : HEq (vCompSq j.counit (vCompSq u j.counit)) j.counit := by
    have hMid1 : HEq (vCompSq u j.counit) (vIdSq (hId b)) := by
      refine (vCompSq_heq rfl rfl rfl e.inv_hom_id.symm (Category.comp_id e.inv).symm rfl rfl
        hu0 (HEq.refl j.counit)).trans ?_
      refine (vCompSq_assoc (hIdSq e.inv) j.unit j.counit).trans ?_
      refine (vCompSq_heq rfl rfl rfl rfl rfl
        (Category.comp_id e.hom) (Category.id_comp e.hom)
        (HEq.refl (hIdSq e.inv)) j.unit_vComp_counit).trans ?_
      rw [← hIdSq_comp, e.inv_hom_id, hIdSq_id]
    exact (vCompSq_heq rfl rfl rfl rfl rfl
      (Category.id_comp (𝟙 b)) e.inv_hom_id
      (HEq.refl j.counit) hMid1).trans (vCompSq_vIdSq j.counit)
  have hCol2 : HEq (vCompSq j.unit (vCompSq k j.unit)) j.unit := by
    have hMid2 : HEq (vCompSq j.unit k) (vIdSq (hId a)) := by
      refine (vCompSq_heq rfl rfl rfl rfl rfl (Category.id_comp e.inv).symm e.hom_inv_id.symm
        (HEq.refl j.unit) hk0).trans ?_
      refine (vCompSq_assoc j.unit j.counit (hIdSq e.inv)).symm.trans ?_
      refine (vCompSq_heq rfl rfl rfl
        (Category.comp_id e.hom) (Category.id_comp e.hom) rfl rfl
        j.unit_vComp_counit (HEq.refl (hIdSq e.inv))).trans ?_
      rw [← hIdSq_comp, e.hom_inv_id, hIdSq_id]
    refine (vCompSq_assoc j.unit k j.unit).symm.trans ?_
    exact (vCompSq_heq rfl rfl rfl
      e.hom_inv_id (Category.id_comp (𝟙 a)) rfl rfl
      hMid2 (HEq.refl j.unit)).trans (vIdSq_vCompSq j.unit)
  -- Step 3: reduce to the conjoint horizontal triangle identity.
  exact hmid.trans <| hRow.trans <|
    (hCompSq_heq rfl rfl rfl rfl (by simp) (by simp) (by simp) hCol1 hCol2).trans
      j.counit_hComp_unit

/-- For a vertical isomorphism `e : a ≅ b`, pasting `hIdSq e.inv` turns any conjoint `j` of
`e.hom` into a companion of `e.inv` on the same underlying proarrow `j.pro`. -/
@[expose]
def toCompanionInv {a b : D} (e : a ≅ b) (j : Conjoint e.hom) : Companion e.inv where
  pro := j.pro
  unit := castSq rfl e.inv_hom_id (Category.comp_id e.inv) rfl
    (vCompSq (hIdSq e.inv) j.unit)
  counit := castSq rfl (Category.id_comp e.inv) e.hom_inv_id rfl
    (vCompSq j.counit (hIdSq e.inv))
  unit_vComp_counit := by exact toCompanionInv_unit_vComp_counit e j
  unit_hComp_counit := by exact toCompanionInv_unit_hComp_counit e j

/-- The underlying proarrow of `j.toCompanionInv e` is `j.pro`. -/
@[simp]
lemma toCompanionInv_pro {a b : D} (e : a ≅ b) (j : Conjoint e.hom) :
    (j.toCompanionInv e).pro = j.pro := rfl

end Conjoint

/-- Dually, for a vertical isomorphism `e : a ≅ b`, pasting `hIdSq e.inv` turns any companion `c`
of `e.hom` into a conjoint of `e.inv` on the same underlying proarrow `c.pro`. -/
@[expose]
def Companion.toConjointInv {a b : D} (e : a ≅ b) (c : Companion e.hom) : Conjoint e.inv :=
  let eOp : HorOpDouble.mk a ≅ HorOpDouble.mk b :=
    { hom := HorOpDouble.ofHom e.hom
      inv := HorOpDouble.ofHom e.inv
      hom_inv_id := e.hom_inv_id
      inv_hom_id := e.inv_hom_id }
  let jOp : Conjoint (D := HorOpDouble D) eOp.hom :=
    { pro := c.pro
      unit := c.unit
      counit := c.counit
      unit_vComp_counit := c.unit_vComp_counit
      counit_hComp_unit := c.unit_hComp_counit }
  Conjoint.ofHorOpCompanion (jOp.toCompanionInv eOp)

/-- The underlying proarrow of `c.toConjointInv e` is `c.pro`. -/
@[simp]
lemma Companion.toConjointInv_pro {a b : D} (e : a ≅ b) (c : Companion e.hom) :
    (c.toConjointInv e).pro = c.pro := rfl

/-- Globular horizontal unit `θ_f = η_f ⋆_h η̄_f : 𝟙 a ⟶ f_* ≫ f^*` in `HorBicat D` associated to
a companion `c` and a conjoint `j` of `f`. -/
@[expose]
def companionConjointUnit {a b : D} {f : a ⟶ b} (c : Companion f) (j : Conjoint f) :
    𝟙 (HorBicat.mk a) ⟶ HorBicat.ofPro c.pro ≫ HorBicat.ofPro j.pro :=
  castSq (hId_hComp (hId a)) rfl rfl rfl (hCompSq c.unit j.unit)

/-- Globular horizontal counit `ζ_f = ε̄_f ⋆_h ε_f : f^* ≫ f_* ⟶ 𝟙 b` in `HorBicat D` associated
to a companion `c` and a conjoint `j` of `f`. -/
@[expose]
def companionConjointCounit {a b : D} {f : a ⟶ b} (c : Companion f) (j : Conjoint f) :
    HorBicat.ofPro j.pro ≫ HorBicat.ofPro c.pro ⟶ 𝟙 (HorBicat.mk b) :=
  castSq rfl rfl rfl (hId_hComp (hId b)) (hCompSq j.counit c.counit)

private lemma companionConjointAdj_left_triangle {a b : D} {f : a ⟶ b}
    (c : Companion f) (j : Conjoint f) :
    leftZigzag (companionConjointUnit c j) (companionConjointCounit c j) =
      (λ_ (HorBicat.ofPro c.pro)).hom ≫ (ρ_ (HorBicat.ofPro c.pro)).inv := by
  -- Step 1: unfold `leftZigzag` and strip the strict associator `eqToHom`.
  let F := HorBicat.ofPro c.pro
  let G := HorBicat.ofPro j.pro
  let η := companionConjointUnit c j
  let ε := companionConjointCounit c j
  have hL : leftZigzag η ε = η ▷ F ≫ (α_ F G F).hom ≫ F ◁ ε := by
    simp [leftZigzag, bicategoricalComp, F, G]
  rw [hL]
  change HorBicat.toSq (η ▷ F ≫ (α_ F G F).hom ≫ F ◁ ε) =
    HorBicat.toSq ((λ_ F).hom ≫ (ρ_ F).inv)
  rw [HorBicat.toSq_comp]
  refine eq_of_heq ?_
  have hVComp :=
    vCompGlobular_heq (HorBicat.toSq (η ▷ F)) (HorBicat.toSq ((α_ F G F).hom ≫ F ◁ ε))
  have hAssocStrip : HEq ((α_ F G F).hom ≫ F ◁ ε) (F ◁ ε) := by
    rw [Bicategory.Strict.associator_eqToIso, eqToIso.hom]
    exact eqToHom_comp_heq (F ◁ ε) (Bicategory.Strict.assoc F G F)
  -- Step 2: compute the top and bottom whiskered squares in `Sq`.
  have hTop : HEq (HorBicat.toSq (η ▷ F))
      (hCompSq c.unit (hCompSq j.unit (vIdSq c.pro))) := by
    rw [HorBicat.toSq_whiskerRight]
    refine (hCompSq_heq (hId_hComp (hId a)).symm rfl rfl rfl rfl rfl rfl
      (castSq_heq _ _ _ _ _) (HEq.refl (vIdSq c.pro))).trans ?_
    exact hCompSq_assoc c.unit j.unit (vIdSq c.pro)
  have hBot : HEq (HorBicat.toSq (F ◁ ε))
      (hCompSq (vIdSq c.pro) (hCompSq j.counit c.counit)) := by
    rw [HorBicat.toSq_whiskerLeft]
    exact hCompSq_heq rfl rfl rfl (hId_hComp (hId b)).symm rfl rfl rfl
      (HEq.refl (vIdSq c.pro)) (castSq_heq _ _ _ _ _)
  -- Step 3: apply middle-four interchange to collapse the middle conjoint column.
  have hMid : HEq (vCompSq (hCompSq c.unit (hCompSq j.unit (vIdSq c.pro)))
      (hCompSq (vIdSq c.pro) (hCompSq j.counit c.counit))) (vIdSq c.pro) := by
    rw [← interchange, ← interchange]
    have mInner : HEq (hCompSq (vCompSq j.unit j.counit) (vCompSq (vIdSq c.pro) c.counit))
        c.counit := by
      refine (hCompSq_heq rfl rfl rfl rfl
        (Category.comp_id f) (Category.id_comp f) (Category.id_comp (𝟙 b))
        j.unit_vComp_counit (vIdSq_vCompSq c.counit)).trans ?_
      exact hIdSq_hCompSq c.counit
    refine (hCompSq_heq rfl (hId_hComp c.pro) rfl (hId_hComp (hId b))
      (Category.comp_id (𝟙 a)) (Category.comp_id f) (Category.id_comp (𝟙 b))
      (vCompSq_vIdSq c.unit) mInner).trans c.unit_hComp_counit
  have hBot' : HEq (HorBicat.toSq ((α_ F G F).hom ≫ F ◁ ε))
      (hCompSq (vIdSq c.pro) (hCompSq j.counit c.counit)) :=
    HEq.trans hAssocStrip hBot
  have hCombine := vCompSq_heq
    (by simp only [F, HorBicat.toPro_comp, HorBicat.toPro_id, HorBicat.toPro_ofPro, hId_hComp])
    (hComp_assoc c.pro j.pro c.pro)
    (by simp only [F, HorBicat.toPro_comp, HorBicat.toPro_id, HorBicat.toPro_ofPro, hComp_hId])
    rfl rfl rfl rfl hTop hBot'
  have hRHS : HEq (HorBicat.toSq ((λ_ F).hom ≫ (ρ_ F).inv)) (vIdSq c.pro) := by
    rw [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, ← Category.id_comp (eqToHom (Bicategory.Strict.comp_id F).symm)]
    exact (eqToHom_comp_heq _ (Bicategory.Strict.id_comp F)).trans
      (comp_eqToHom_heq (𝟙 F) (Bicategory.Strict.comp_id F).symm)
  exact (hVComp.trans (hCombine.trans hMid)).trans hRHS.symm

private lemma companionConjointAdj_right_triangle {a b : D} {f : a ⟶ b}
    (c : Companion f) (j : Conjoint f) :
    rightZigzag (companionConjointUnit c j) (companionConjointCounit c j) =
      (ρ_ (HorBicat.ofPro j.pro)).hom ≫ (λ_ (HorBicat.ofPro j.pro)).inv := by
  -- Step 1: unfold `rightZigzag` and strip the strict inverse associator `eqToHom`.
  let F := HorBicat.ofPro c.pro
  let G := HorBicat.ofPro j.pro
  let η := companionConjointUnit c j
  let ε := companionConjointCounit c j
  have hR : rightZigzag η ε = G ◁ η ≫ (α_ G F G).inv ≫ ε ▷ G := by
    simp [rightZigzag, bicategoricalComp, F, G]
  rw [hR]
  change HorBicat.toSq (G ◁ η ≫ (α_ G F G).inv ≫ ε ▷ G) =
    HorBicat.toSq ((ρ_ G).hom ≫ (λ_ G).inv)
  rw [HorBicat.toSq_comp]
  refine eq_of_heq ?_
  have hVComp :=
    vCompGlobular_heq (HorBicat.toSq (G ◁ η)) (HorBicat.toSq ((α_ G F G).inv ≫ ε ▷ G))
  have hAssocStrip : HEq ((α_ G F G).inv ≫ ε ▷ G) (ε ▷ G) := by
    rw [Bicategory.Strict.associator_eqToIso, eqToIso.inv]
    exact eqToHom_comp_heq (ε ▷ G) (Bicategory.Strict.assoc G F G).symm
  -- Step 2: compute the top and bottom whiskered squares in `Sq`.
  have hTop : HEq (HorBicat.toSq (G ◁ η))
      (hCompSq (vIdSq j.pro) (hCompSq c.unit j.unit)) := by
    rw [HorBicat.toSq_whiskerLeft]
    exact hCompSq_heq rfl (hId_hComp (hId a)).symm rfl rfl rfl rfl rfl
      (HEq.refl (vIdSq j.pro)) (castSq_heq _ _ _ _ _)
  have hBot : HEq (HorBicat.toSq (ε ▷ G))
      (hCompSq j.counit (hCompSq c.counit (vIdSq j.pro))) := by
    rw [HorBicat.toSq_whiskerRight]
    refine (hCompSq_heq rfl rfl (hId_hComp (hId b)).symm rfl rfl rfl rfl
      (castSq_heq _ _ _ _ _) (HEq.refl (vIdSq j.pro))).trans ?_
    exact hCompSq_assoc j.counit c.counit (vIdSq j.pro)
  -- Step 3: apply middle-four interchange to collapse the middle companion column.
  have hMid : HEq (vCompSq (hCompSq (vIdSq j.pro) (hCompSq c.unit j.unit))
      (hCompSq j.counit (hCompSq c.counit (vIdSq j.pro)))) (vIdSq j.pro) := by
    rw [← interchange, ← interchange]
    have mInner : HEq (hCompSq (vCompSq c.unit c.counit) (vCompSq j.unit (vIdSq j.pro)))
        j.unit := by
      refine (hCompSq_heq rfl rfl rfl rfl
        (Category.id_comp f) (Category.comp_id f) (Category.comp_id (𝟙 a))
        c.unit_vComp_counit (vCompSq_vIdSq j.unit)).trans ?_
      exact hIdSq_hCompSq j.unit
    refine (hCompSq_heq rfl (hId_hComp (hId a)) rfl (hId_hComp j.pro)
      (Category.id_comp (𝟙 b)) (Category.id_comp f) (Category.comp_id (𝟙 a))
      (vIdSq_vCompSq j.counit) mInner).trans j.counit_hComp_unit
  have hBot' : HEq (HorBicat.toSq ((α_ G F G).inv ≫ ε ▷ G))
      (hCompSq j.counit (hCompSq c.counit (vIdSq j.pro))) :=
    HEq.trans hAssocStrip hBot
  have hCombine := vCompSq_heq
    (by simp only [G, HorBicat.toPro_comp, HorBicat.toPro_id, HorBicat.toPro_ofPro, hComp_hId])
    rfl
    (by simp only [G, HorBicat.toPro_comp, HorBicat.toPro_id, HorBicat.toPro_ofPro, hId_hComp])
    rfl rfl rfl rfl hTop hBot'
  have hRHS : HEq (HorBicat.toSq ((ρ_ G).hom ≫ (λ_ G).inv)) (vIdSq j.pro) := by
    rw [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, ← Category.id_comp (eqToHom (Bicategory.Strict.id_comp G).symm)]
    exact (eqToHom_comp_heq _ (Bicategory.Strict.comp_id G)).trans
      (comp_eqToHom_heq (𝟙 G) (Bicategory.Strict.id_comp G).symm)
  exact (hVComp.trans (hCombine.trans hMid)).trans hRHS.symm

/-- Horizontal internal adjunction `f_* ⊣ f^*` in `HorBicat D` induced by a companion `c` and a
conjoint `j` of the same vertical morphism `f : a ⟶ b`. -/
@[expose]
def companionConjointAdj {a b : D} {f : a ⟶ b} (c : Companion f) (j : Conjoint f) :
    HorBicat.ofPro c.pro ⊣ HorBicat.ofPro j.pro where
  unit := companionConjointUnit c j
  counit := companionConjointCounit c j
  left_triangle := by exact companionConjointAdj_left_triangle c j
  right_triangle := by exact companionConjointAdj_right_triangle c j

/-- The unit of `companionConjointAdj c j` is `companionConjointUnit c j`. -/
@[simp]
lemma companionConjointAdj_unit {a b : D} {f : a ⟶ b} (c : Companion f) (j : Conjoint f) :
    (companionConjointAdj c j).unit = companionConjointUnit c j := rfl

/-- The counit of `companionConjointAdj c j` is `companionConjointCounit c j`. -/
@[simp]
lemma companionConjointAdj_counit {a b : D} {f : a ⟶ b} (c : Companion f) (j : Conjoint f) :
    (companionConjointAdj c j).counit = companionConjointCounit c j := rfl

/-- Explicit internal adjoint equivalence `HorBicat.mk a ≌ HorBicat.mk b` in `HorBicat D` built
from a companion `c` and a conjoint `j` of a vertical isomorphism `e : a ≅ b`. -/
@[expose]
def companionConjointIsoEquiv {a b : D} (e : a ≅ b) (c : Companion e.hom) (j : Conjoint e.hom) :
    HorBicat.mk a ≌ HorBicat.mk b :=
  let cinv := j.toCompanionInv e
  let cIdA := Companion.cast e.hom_inv_id (c.comp cinv)
  let cIdB := Companion.cast e.inv_hom_id (cinv.comp c)
  have hProA : HorBicat.ofPro cIdA.pro = HorBicat.ofPro c.pro ≫ HorBicat.ofPro j.pro := by
    simp [cIdA, cinv]
  have hProB : HorBicat.ofPro cIdB.pro = HorBicat.ofPro j.pro ≫ HorBicat.ofPro c.pro := by
    simp [cIdB, cinv]
  let ηIso : 𝟙 (HorBicat.mk a) ≅ HorBicat.ofPro c.pro ≫ HorBicat.ofPro j.pro :=
    (Companion.uniqueIso (Companion.id a) cIdA).trans (eqToIso hProA)
  let εIso : HorBicat.ofPro j.pro ≫ HorBicat.ofPro c.pro ≅ 𝟙 (HorBicat.mk b) :=
    (eqToIso hProB.symm).trans (Companion.uniqueIso cIdB (Companion.id b))
  Bicategory.Equivalence.mkOfAdjointifyCounit ηIso εIso

/-- Forward 1-cell of `companionConjointIsoEquiv e c j` is `HorBicat.ofPro c.pro`. -/
@[simp]
lemma companionConjointIsoEquiv_hom {a b : D} (e : a ≅ b)
    (c : Companion e.hom) (j : Conjoint e.hom) :
    (companionConjointIsoEquiv e c j).hom = HorBicat.ofPro c.pro := rfl

/-- Inverse 1-cell of `companionConjointIsoEquiv e c j` is `HorBicat.ofPro j.pro`. -/
@[simp]
lemma companionConjointIsoEquiv_inv {a b : D} (e : a ≅ b)
    (c : Companion e.hom) (j : Conjoint e.hom) :
    (companionConjointIsoEquiv e c j).inv = HorBicat.ofPro j.pro := rfl

/-- When a vertical morphism `f : a ⟶ b` is an isomorphism in `D`, any companion `c` and conjoint
`j` of `f` upgrade to an internal adjoint equivalence `HorBicat.mk a ≌ HorBicat.mk b` in
`HorBicat D`. -/
@[expose]
noncomputable def companionConjointEquiv {a b : D} {f : a ⟶ b} [IsIso f]
    (c : Companion f) (j : Conjoint f) :
    HorBicat.mk a ≌ HorBicat.mk b :=
  companionConjointIsoEquiv (asIso f) c j

/-- Forward 1-cell of `companionConjointEquiv c j` is `HorBicat.ofPro c.pro`. -/
@[simp]
lemma companionConjointEquiv_hom {a b : D} {f : a ⟶ b} [IsIso f]
    (c : Companion f) (j : Conjoint f) :
    (companionConjointEquiv c j).hom = HorBicat.ofPro c.pro := rfl

/-- Inverse 1-cell of `companionConjointEquiv c j` is `HorBicat.ofPro j.pro`. -/
@[simp]
lemma companionConjointEquiv_inv {a b : D} {f : a ⟶ b} [IsIso f]
    (c : Companion f) (j : Conjoint f) :
    (companionConjointEquiv c j).inv = HorBicat.ofPro j.pro := rfl

end Equipment

section SquareDoubleSection

open _root_.CategoryTheory.SquareDouble
  (toHom ofHom mkSq sq_w ofHom_toHom toHom_comp toHom_ofHom ofHom_id)

namespace SquareDouble

section Category

variable {C : Type u} [Category.{v₁} C]

/-- Every morphism `f : X ⟶ Y` in `SquareDouble C` admits itself as a companion (`f_* = f`). -/
@[expose]
def companion {X Y : SquareDouble C} (f : X ⟶ Y) : Companion f where
  pro := toHom f
  unit := mkSq (by simp)
  counit := mkSq (by simp)
  unit_vComp_counit := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  unit_hComp_counit := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)

/-- The underlying proarrow of `SquareDouble.companion f` is `toHom f`. -/
@[simp]
lemma companion_pro {X Y : SquareDouble C} (f : X ⟶ Y) :
    (companion f).pro = toHom f := rfl

/-- `SquareDouble C` unconditionally has all companions for any category `C`. -/
instance instHasCompanions : HasCompanions (SquareDouble C) where
  has_companion f := ⟨companion f⟩

/-- Any vertical isomorphism `f` in `SquareDouble C` admits its inverse `inv f` as conjoint. -/
@[expose]
noncomputable def conjointOfIsIso {X Y : SquareDouble C} (f : X ⟶ Y) [IsIso f] : Conjoint f :=
  let g : Y ⟶ X := inv f
  { pro := toHom g
    unit := mkSq (by
      have hfg : f ≫ g = 𝟙 X := IsIso.hom_inv_id f
      simpa using congrArg toHom hfg)
    counit := mkSq (by
      have hgf : g ≫ f = 𝟙 Y := IsIso.inv_hom_id f
      simpa using (congrArg toHom hgf).symm)
    unit_vComp_counit := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
    counit_hComp_unit := heq_of_cast_eq (by simp) (Subsingleton.elim _ _) }

/-- Any morphism `f` in `SquareDouble C` admitting a conjoint is an isomorphism. -/
lemma isIso_of_conjoint {X Y : SquareDouble C} {f : X ⟶ Y} (j : Conjoint f) : IsIso f := by
  rcases X with ⟨X⟩
  rcases Y with ⟨Y⟩
  let g : _root_.CategoryTheory.SquareDouble.mk Y ⟶
      _root_.CategoryTheory.SquareDouble.mk X := ofHom j.pro
  have hu : toHom f ≫ (j.pro : Y ⟶ X) = 𝟙 X := by simpa using sq_w j.unit
  have hc : 𝟙 Y = (j.pro : Y ⟶ X) ≫ toHom f := by simpa using sq_w j.counit
  have hfg : f ≫ g = 𝟙 (_root_.CategoryTheory.SquareDouble.mk X) := by
    rw [← ofHom_toHom (f ≫ g), toHom_comp, toHom_ofHom, hu, ofHom_id]
  have hgf : g ≫ f = 𝟙 (_root_.CategoryTheory.SquareDouble.mk Y) := by
    rw [← ofHom_toHom (g ≫ f), toHom_comp, toHom_ofHom, ← hc, ofHom_id]
  exact ⟨⟨g, hfg, hgf⟩⟩

/-- In `SquareDouble C`, a vertical morphism `f` admits a conjoint if and only if `f` is an
isomorphism. -/
theorem nonempty_conjoint_iff_isIso {X Y : SquareDouble C} (f : X ⟶ Y) :
    Nonempty (Conjoint f) ↔ IsIso f :=
  ⟨fun ⟨j⟩ ↦ isIso_of_conjoint j, fun _ ↦ ⟨conjointOfIsIso f⟩⟩

/-- `SquareDouble C` has all conjoints if and only if `C` is a groupoid. -/
theorem hasConjoints_iff_isGroupoid :
    HasConjoints (SquareDouble C) ↔ IsGroupoid C := by
  constructor
  · intro h
    refine { all_isIso := fun {X Y} (f : X ⟶ Y) ↦ ?_ }
    obtain ⟨j⟩ := h.has_conjoint (ofHom f)
    have hf : IsIso (ofHom f) := isIso_of_conjoint j
    obtain ⟨g, hfg, hgf⟩ := hf.out
    exact ⟨⟨g, hfg, hgf⟩⟩
  · intro _
    refine { has_conjoint := fun {X Y} f ↦ ?_ }
    have hf : IsIso (toHom f) := IsGroupoid.all_isIso (toHom f)
    obtain ⟨g, hfg, hgf⟩ := hf.out
    have : IsIso f := ⟨⟨g, hfg, hgf⟩⟩
    exact ⟨conjointOfIsIso f⟩

/-- `SquareDouble C` is a proarrow equipment if and only if `C` is a groupoid. -/
theorem isProarrowEquipment_iff_isGroupoid :
    IsProarrowEquipment (SquareDouble C) ↔ IsGroupoid C := by
  rw [isProarrowEquipment_iff, ← hasConjoints_iff_isGroupoid]
  exact ⟨And.right, fun h ↦ ⟨inferInstance, h⟩⟩

end Category

section TypeSeparation

/-- Constant map `ULift (Fin 2) ⟶ ULift (Fin 2)` sending every element to `0` in `Type u`. -/
@[expose]
def constZeroMap : ULift.{u} (Fin 2) ⟶ ULift.{u} (Fin 2) :=
  TypeCat.ofHom (fun _ ↦ ULift.up (0 : Fin 2))

/-- The constant map `constZeroMap` on `ULift (Fin 2)` is not an isomorphism in `Type u`. -/
theorem not_isIso_constZeroMap : ¬ IsIso constZeroMap.{u} := by
  intro h
  obtain ⟨g, hfg, _⟩ := h.out
  have h0 : (constZeroMap.{u} ≫ g) (ULift.up (0 : Fin 2)) = ULift.up (0 : Fin 2) :=
    congrArg (fun k : ULift.{u} (Fin 2) ⟶ ULift.{u} (Fin 2) ↦ k (ULift.up (0 : Fin 2))) hfg
  have h1 : (constZeroMap.{u} ≫ g) (ULift.up (1 : Fin 2)) = ULift.up (1 : Fin 2) :=
    congrArg (fun k : ULift.{u} (Fin 2) ⟶ ULift.{u} (Fin 2) ↦ k (ULift.up (1 : Fin 2))) hfg
  have hSame : (constZeroMap.{u} ≫ g) (ULift.up (0 : Fin 2)) =
      (constZeroMap.{u} ≫ g) (ULift.up (1 : Fin 2)) := rfl
  have hEq : (0 : Fin 2) = 1 := congrArg ULift.down (h0.symm.trans (hSame.trans h1))
  omega

/-- `SquareDouble (Type u)` does not have all conjoints, witnessed by `constZeroMap` on `Fin 2`. -/
theorem not_hasConjoints_type : ¬ HasConjoints (SquareDouble (Type u)) := by
  intro h
  obtain ⟨j⟩ := h.has_conjoint (ofHom constZeroMap.{u})
  have hf : IsIso (ofHom constZeroMap.{u}) := isIso_of_conjoint j
  obtain ⟨g, hfg, hgf⟩ := hf.out
  exact not_isIso_constZeroMap.{u} ⟨⟨g, hfg, hgf⟩⟩

/-- `SquareDouble (Type u)` has all companions (`SquareDouble.instHasCompanions`) but is not a
proarrow equipment. -/
theorem not_isProarrowEquipment_type : ¬ IsProarrowEquipment (SquareDouble (Type u)) := by
  rw [isProarrowEquipment_iff]
  exact fun ⟨_, hc⟩ ↦ not_hasConjoints_type hc

end TypeSeparation

end SquareDouble

end SquareDoubleSection

namespace RelDouble

/-- Graph relation `Γ_f(x, y) ↔ (f x = y)` as companion of `f : X ⟶ Y` in `RelDouble`. -/
@[expose]
def companion {X Y : RelDouble.{u}} (f : X ⟶ Y) : Companion f where
  pro x y := f x = y
  unit := ⟨fun _ _ h ↦ congrArg f h⟩
  counit := ⟨fun _ _ h ↦ h⟩
  unit_vComp_counit := HEq.rfl
  unit_hComp_counit := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)

/-- The underlying relation of `RelDouble.companion f` is `fun x y ↦ f x = y`. -/
@[simp]
lemma companion_pro {X Y : RelDouble.{u}} (f : X ⟶ Y) (x : X.as) (y : Y.as) :
    (companion f).pro x y ↔ f x = y := Iff.rfl

/-- Cograph relation `Γ^f(y, x) ↔ (y = f x)` as conjoint of `f : X ⟶ Y` in `RelDouble`. -/
@[expose]
def conjoint {X Y : RelDouble.{u}} (f : X ⟶ Y) : Conjoint f where
  pro y x := y = f x
  unit := ⟨fun _ _ h ↦ congrArg f h⟩
  counit := ⟨fun _ _ h ↦ h⟩
  unit_vComp_counit := HEq.rfl
  counit_hComp_unit := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)

/-- The underlying relation of `RelDouble.conjoint f` is `fun y x ↦ y = f x`. -/
@[simp]
lemma conjoint_pro {X Y : RelDouble.{u}} (f : X ⟶ Y) (y : Y.as) (x : X.as) :
    (conjoint f).pro y x ↔ y = f x := Iff.rfl

/-- `RelDouble.{u}` has all companions. -/
instance instHasCompanions : HasCompanions RelDouble.{u} where
  has_companion f := ⟨companion f⟩

/-- `RelDouble.{u}` has all conjoints. -/
instance instHasConjoints : HasConjoints RelDouble.{u} where
  has_conjoint f := ⟨conjoint f⟩

/-- `RelDouble.{u}` is a proarrow equipment. -/
instance instIsProarrowEquipment : IsProarrowEquipment RelDouble.{u} where

end RelDouble

end PaperLib.CategoryTheory
