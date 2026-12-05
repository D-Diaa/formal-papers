/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Basic
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Sequence
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Translate
public import TauCeti.Algebra.Category.ModuleCat.HaradaSai
public import TauCeti.Algebra.Category.ModuleCat.MatlisDuality.Basic
public import TauCeti.Algebra.Module.AuslanderReiten.DualPresentation
public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic
public import TauCeti.Examples.CategoryTheory.Exact.AlmostSplit

import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RingTheory.LocalRing.Basic
import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
import TauCeti.Algebra.Homology.ShortComplex.LocalEnd
import TauCeti.Algebra.Module.Injective.Envelope.Basic
import TauCeti.CategoryTheory.AlmostSplit.Components
import TauCeti.CategoryTheory.AlmostSplit.Irreducible
import TauCeti.CategoryTheory.AlmostSplit.Minimal
import TauCeti.CategoryTheory.AlmostSplit.Uniqueness
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct
import TauCeti.CategoryTheory.Preadditive.Indecomposable
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Basic
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Injective
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.ExtensionClass
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.LeftAlmostSplit
import TauCeti.Algebra.Category.ModuleCat.FiniteLength
import TauCeti.Algebra.Category.ModuleCat.HomCocycle
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Category.ModuleCat.MatlisDuality.FiniteLength
import TauCeti.Algebra.Category.ModuleCat.Projective.Stable
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Module.AuslanderReiten.DoubleTranspose.Minimal
import TauCeti.Algebra.Module.AuslanderReiten.HomCokernel
import TauCeti.Algebra.Module.AuslanderReiten.Inverse
import TauCeti.Algebra.Module.AuslanderReiten.RightTorsionfree
import TauCeti.Algebra.Module.AuslanderReiten.TensorCokernel
import TauCeti.Algebra.Module.AuslanderReiten.Transpose
import TauCeti.Algebra.Module.HomCocycle.Basic
import TauCeti.Algebra.Module.Injective.Hom
import TauCeti.Algebra.Module.MinimalProjectivePresentation.Basic
import TauCeti.Algebra.Module.MinimalProjectivePresentation.Finite
import TauCeti.CategoryTheory.AlmostSplit.Ext
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.Injective
import TauCeti.CategoryTheory.Exact.Projective
import TauCeti.CategoryTheory.Exact.Stable.Injective
import TauCeti.CategoryTheory.Linear.HomCokernel.Basic
import TauCeti.Data.ZMod.LocalRing
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Length.Algebra
import TauCeti.RingTheory.MatlisDuality.ArtinAlgebra
import TauCeti.RingTheory.MatlisDuality.Semilocal

/-!
# Almost-split sequences, irreducible morphisms, Auslander–Reiten duality, and Harada–Sai

This module develops minimal almost-split morphisms (`IsLeftMinimal`, `IsRightMinimal`,
`IsMinimalLeftAlmostSplit`, `IsMinimalRightAlmostSplit`), irreducible morphism factorizations
along middle-term biproducts (`IsAlmostSplitSequence`,
`IsAlmostSplitSequence.exists_iso_biproduct_iff_exists_isIrreducibleMorphism`), uniqueness of
almost-split sequences from either end (`almostSplit_unique_upToIso_ends`), Auslander–Reiten
duality in both injective-stable (`auslanderReitenFormula_tauDTr_duality`) and projective-stable
(`auslanderReitenFormula_tauInv_duality`) forms together with `auslanderReitenTranslate_isZero_iff`,
`auslanderReitenTranslate_indecomposable_iff`, `exists_isAlmostSplitSequence_endingIn`, and
`exists_isAlmostSplitSequence_startingIn`, the radical-power Harada–Sai theorem
(`haradaSai_radicalPower_nonIsoChain`, `haradaSai_radicalChain_comp_eq_zero`,
`haradaSai_jacobsonRadical_pow_eq_zero_of_biproduct`, `haradaSai_finChain_comp_eq_zero`), and
explicit `ZMod 4` witnesses (`zmod4_residue_isAlmostSplitSequence`, `haradaSai_zmod4_sharpness`),
under standard Lean axioms.
-/

public section
noncomputable section
namespace RepresentationTheory.FrobeniusAlmostSplit
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti

/-! ### 1. Minimal morphisms, minimal almost-split morphisms, and `IsAlmostSplitSequence` -/
section MinimalMorphisms
variable {C : Type*} [Category* C]
/-- A morphism `f : X ⟶ Y` is **left minimal** when every endomorphism of its target fixing `f`
on the right is an isomorphism. -/
@[expose] def IsLeftMinimal {X Y : C} (f : X ⟶ Y) : Prop := ∀ b : Y ⟶ Y, f ≫ b = f → IsIso b

/-- A morphism `g : X ⟶ Y` is **right minimal** when every endomorphism of its source fixing `g`
on the left is an isomorphism. -/
@[expose] def IsRightMinimal {X Y : C} (g : X ⟶ Y) : Prop := ∀ b : X ⟶ X, b ≫ g = g → IsIso b

theorem isLeftMinimal_def {X Y : C} (f : X ⟶ Y) :
    IsLeftMinimal f = (∀ b : Y ⟶ Y, f ≫ b = f → IsIso b) := rfl

theorem isRightMinimal_def {X Y : C} (g : X ⟶ Y) :
    IsRightMinimal g = (∀ b : X ⟶ X, b ≫ g = g → IsIso b) := rfl

theorem isLeftMinimal_iff {X Y : C} {f : X ⟶ Y} :
    IsLeftMinimal f ↔ ∀ b : Y ⟶ Y, f ≫ b = f → IsIso b := Iff.rfl

theorem isRightMinimal_iff {X Y : C} {g : X ⟶ Y} :
    IsRightMinimal g ↔ ∀ b : X ⟶ X, b ≫ g = g → IsIso b := Iff.rfl

theorem IsLeftMinimal.isIso_of_comp_eq {X Y : C} {f : X ⟶ Y} (hf : IsLeftMinimal f)
    {b : Y ⟶ Y} (hb : f ≫ b = f) : IsIso b := hf b hb

theorem IsRightMinimal.isIso_of_comp_eq {X Y : C} {g : X ⟶ Y} (hg : IsRightMinimal g)
    {b : X ⟶ X} (hb : b ≫ g = g) : IsIso b := hg b hb

@[simp] theorem isLeftMinimal_op_iff {X Y : C} {f : X ⟶ Y} :
    IsLeftMinimal f.op ↔ IsRightMinimal f :=
  ⟨fun h b hb ↦ (isIso_op_iff b).mp (h b.op (Quiver.Hom.unop_inj (by simpa using hb))),
   fun h b hb ↦ (isIso_unop_iff b).mp (h b.unop (Quiver.Hom.op_inj (by simpa using hb)))⟩

@[simp] theorem isRightMinimal_op_iff {X Y : C} {g : X ⟶ Y} :
    IsRightMinimal g.op ↔ IsLeftMinimal g :=
  ⟨fun h b hb ↦ (isIso_op_iff b).mp (h b.op (Quiver.Hom.unop_inj (by simpa using hb))),
   fun h b hb ↦ (isIso_unop_iff b).mp (h b.unop (Quiver.Hom.op_inj (by simpa using hb)))⟩

@[simp] theorem isLeftMinimal_unop_iff {X Y : Cᵒᵖ} {f : X ⟶ Y} :
    IsLeftMinimal f.unop ↔ IsRightMinimal f := (isRightMinimal_op_iff (g := f.unop)).symm

@[simp] theorem isRightMinimal_unop_iff {X Y : Cᵒᵖ} {g : X ⟶ Y} :
    IsRightMinimal g.unop ↔ IsLeftMinimal g := (isLeftMinimal_op_iff (f := g.unop)).symm

@[simp] theorem isLeftMinimal_id (X : C) : IsLeftMinimal (𝟙 X) :=
  fun b hb ↦ (show b = 𝟙 X by simpa using hb) ▸ inferInstance

@[simp] theorem isRightMinimal_id (X : C) : IsRightMinimal (𝟙 X) :=
  fun b hb ↦ (show b = 𝟙 X by simpa using hb) ▸ inferInstance

theorem IsLeftMinimal.of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : IsLeftMinimal f :=
  fun b hb ↦ ((cancel_epi f).mp (by simpa using hb) : b = 𝟙 Y) ▸ inferInstance

theorem IsRightMinimal.of_mono {X Y : C} (g : X ⟶ Y) [Mono g] : IsRightMinimal g :=
  fun b hb ↦ ((cancel_mono g).mp (by simpa using hb) : b = 𝟙 X) ▸ inferInstance

theorem IsLeftMinimal.comp_iso {X Y Y' : C} {f : X ⟶ Y} (hf : IsLeftMinimal f)
    (e : Y ⟶ Y') [IsIso e] : IsLeftMinimal (f ≫ e) := fun b hb ↦ by
  have : IsIso (e ≫ b ≫ inv e) := hf _ (by
    rw [← Category.assoc, ← Category.assoc, hb, Category.assoc]; simp)
  simpa using (inferInstance : IsIso (inv e ≫ (e ≫ b ≫ inv e) ≫ e))

theorem IsLeftMinimal.iso_comp {X' X Y : C} {f : X ⟶ Y} (hf : IsLeftMinimal f)
    (e : X' ⟶ X) [IsIso e] : IsLeftMinimal (e ≫ f) :=
  fun b hb ↦ hf b (by rw [← cancel_epi e, ← Category.assoc]; exact hb)

theorem IsRightMinimal.comp_iso {X Y Y' : C} {g : X ⟶ Y} (hg : IsRightMinimal g)
    (e : Y ⟶ Y') [IsIso e] : IsRightMinimal (g ≫ e) :=
  fun b hb ↦ hg b (by rw [← cancel_mono e, Category.assoc]; exact hb)

theorem IsRightMinimal.iso_comp {X' X Y : C} {g : X ⟶ Y} (hg : IsRightMinimal g)
    (e : X' ⟶ X) [IsIso e] : IsRightMinimal (e ≫ g) := fun b hb ↦ by
  have : IsIso (inv e ≫ b ≫ e) := hg _ (by
    rw [Category.assoc, Category.assoc, hb, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp])
  simpa using (inferInstance : IsIso (e ≫ (inv e ≫ b ≫ e) ≫ inv e))

@[simp] theorem isLeftMinimal_comp_iso_iff {X Y Y' : C} {f : X ⟶ Y} (e : Y ⟶ Y') [IsIso e] :
    IsLeftMinimal (f ≫ e) ↔ IsLeftMinimal f :=
  ⟨fun h ↦ by simpa using h.comp_iso (inv e), fun h ↦ h.comp_iso e⟩

@[simp] theorem isLeftMinimal_iso_comp_iff {X' X Y : C} {f : X ⟶ Y} (e : X' ⟶ X) [IsIso e] :
    IsLeftMinimal (e ≫ f) ↔ IsLeftMinimal f :=
  ⟨fun h ↦ by simpa using h.iso_comp (inv e), fun h ↦ h.iso_comp e⟩

@[simp] theorem isRightMinimal_comp_iso_iff {X Y Y' : C} {g : X ⟶ Y} (e : Y ⟶ Y') [IsIso e] :
    IsRightMinimal (g ≫ e) ↔ IsRightMinimal g :=
  ⟨fun h ↦ by simpa using h.comp_iso (inv e), fun h ↦ h.comp_iso e⟩

@[simp] theorem isRightMinimal_iso_comp_iff {X' X Y : C} {g : X ⟶ Y} (e : X' ⟶ X) [IsIso e] :
    IsRightMinimal (e ≫ g) ↔ IsRightMinimal g :=
  ⟨fun h ↦ by simpa using h.iso_comp (inv e), fun h ↦ h.iso_comp e⟩

/-- A morphism `f : X ⟶ Y` is **minimal left almost split** when it is both left minimal and
left almost split. -/
@[expose] def IsMinimalLeftAlmostSplit {X Y : C} (f : X ⟶ Y) : Prop :=
  IsLeftMinimal f ∧ IsLeftAlmostSplit f

/-- A morphism `g : X ⟶ Y` is **minimal right almost split** when it is both right minimal and
right almost split. -/
@[expose] def IsMinimalRightAlmostSplit {X Y : C} (g : X ⟶ Y) : Prop :=
  IsRightMinimal g ∧ IsRightAlmostSplit g

theorem isMinimalLeftAlmostSplit_def {X Y : C} (f : X ⟶ Y) :
    IsMinimalLeftAlmostSplit f = (IsLeftMinimal f ∧ IsLeftAlmostSplit f) := rfl

theorem isMinimalRightAlmostSplit_def {X Y : C} (g : X ⟶ Y) :
    IsMinimalRightAlmostSplit g = (IsRightMinimal g ∧ IsRightAlmostSplit g) := rfl

theorem isMinimalLeftAlmostSplit_iff {X Y : C} {f : X ⟶ Y} :
    IsMinimalLeftAlmostSplit f ↔ IsLeftMinimal f ∧ IsLeftAlmostSplit f := Iff.rfl

theorem isMinimalRightAlmostSplit_iff {X Y : C} {g : X ⟶ Y} :
    IsMinimalRightAlmostSplit g ↔ IsRightMinimal g ∧ IsRightAlmostSplit g := Iff.rfl

theorem IsMinimalLeftAlmostSplit.isLeftMinimal {X Y : C} {f : X ⟶ Y}
    (hf : IsMinimalLeftAlmostSplit f) : IsLeftMinimal f := hf.1

theorem IsMinimalLeftAlmostSplit.isLeftAlmostSplit {X Y : C} {f : X ⟶ Y}
    (hf : IsMinimalLeftAlmostSplit f) : IsLeftAlmostSplit f := hf.2

theorem IsMinimalRightAlmostSplit.isRightMinimal {X Y : C} {g : X ⟶ Y}
    (hg : IsMinimalRightAlmostSplit g) : IsRightMinimal g := hg.1

theorem IsMinimalRightAlmostSplit.isRightAlmostSplit {X Y : C} {g : X ⟶ Y}
    (hg : IsMinimalRightAlmostSplit g) : IsRightAlmostSplit g := hg.2

theorem IsMinimalLeftAlmostSplit.not_isSplitMono {X Y : C} {f : X ⟶ Y}
    (hf : IsMinimalLeftAlmostSplit f) : ¬ IsSplitMono f := hf.2.not_isSplitMono

theorem IsMinimalRightAlmostSplit.not_isSplitEpi {X Y : C} {g : X ⟶ Y}
    (hg : IsMinimalRightAlmostSplit g) : ¬ IsSplitEpi g := hg.2.not_isSplitEpi

theorem IsMinimalLeftAlmostSplit.factors {X Y : C} {f : X ⟶ Y}
    (hf : IsMinimalLeftAlmostSplit f) (Z : C) (h : X ⟶ Z) (hh : ¬ IsSplitMono h) :
    ∃ t : Y ⟶ Z, f ≫ t = h := hf.2.factors Z h hh

theorem IsMinimalRightAlmostSplit.factors {X Y : C} {g : X ⟶ Y}
    (hg : IsMinimalRightAlmostSplit g) (Z : C) (h : Z ⟶ Y) (hh : ¬ IsSplitEpi h) :
    ∃ t : Z ⟶ X, t ≫ g = h := hg.2.factors Z h hh

theorem IsMinimalLeftAlmostSplit.comp_iso {X Y Y' : C} {f : X ⟶ Y}
    (hf : IsMinimalLeftAlmostSplit f) (e : Y ⟶ Y') [IsIso e] :
    IsMinimalLeftAlmostSplit (f ≫ e) := ⟨hf.1.comp_iso e, hf.2.comp_iso e⟩

theorem IsMinimalLeftAlmostSplit.iso_comp {X' X Y : C} {f : X ⟶ Y}
    (hf : IsMinimalLeftAlmostSplit f) (e : X' ⟶ X) [IsIso e] :
    IsMinimalLeftAlmostSplit (e ≫ f) := ⟨hf.1.iso_comp e, hf.2.iso_comp e⟩

theorem IsMinimalRightAlmostSplit.comp_iso {X Y Y' : C} {g : X ⟶ Y}
    (hg : IsMinimalRightAlmostSplit g) (e : Y ⟶ Y') [IsIso e] :
    IsMinimalRightAlmostSplit (g ≫ e) := ⟨hg.1.comp_iso e, hg.2.comp_iso e⟩

theorem IsMinimalRightAlmostSplit.iso_comp {X' X Y : C} {g : X ⟶ Y}
    (hg : IsMinimalRightAlmostSplit g) (e : X' ⟶ X) [IsIso e] :
    IsMinimalRightAlmostSplit (e ≫ g) := ⟨hg.1.iso_comp e, hg.2.iso_comp e⟩

@[simp] theorem isMinimalLeftAlmostSplit_op_iff {X Y : C} {f : X ⟶ Y} :
    IsMinimalLeftAlmostSplit f.op ↔ IsMinimalRightAlmostSplit f := by
  simp [isMinimalLeftAlmostSplit_iff, isMinimalRightAlmostSplit_iff]

@[simp] theorem isMinimalRightAlmostSplit_op_iff {X Y : C} {g : X ⟶ Y} :
    IsMinimalRightAlmostSplit g.op ↔ IsMinimalLeftAlmostSplit g := by
  simp [isMinimalLeftAlmostSplit_iff, isMinimalRightAlmostSplit_iff]

@[simp] theorem isMinimalLeftAlmostSplit_unop_iff {X Y : Cᵒᵖ} {f : X ⟶ Y} :
    IsMinimalLeftAlmostSplit f.unop ↔ IsMinimalRightAlmostSplit f :=
  (isMinimalRightAlmostSplit_op_iff (g := f.unop)).symm

@[simp] theorem isMinimalRightAlmostSplit_unop_iff {X Y : Cᵒᵖ} {g : X ⟶ Y} :
    IsMinimalRightAlmostSplit g.unop ↔ IsMinimalLeftAlmostSplit g :=
  (isMinimalLeftAlmostSplit_op_iff (f := g.unop)).symm

@[simp] theorem isMinimalLeftAlmostSplit_comp_iso_iff {X Y Y' : C} {f : X ⟶ Y} (e : Y ⟶ Y')
    [IsIso e] : IsMinimalLeftAlmostSplit (f ≫ e) ↔ IsMinimalLeftAlmostSplit f := by
  simp [isMinimalLeftAlmostSplit_iff]

@[simp] theorem isMinimalLeftAlmostSplit_iso_comp_iff {X' X Y : C} {f : X ⟶ Y} (e : X' ⟶ X)
    [IsIso e] : IsMinimalLeftAlmostSplit (e ≫ f) ↔ IsMinimalLeftAlmostSplit f := by
  simp [isMinimalLeftAlmostSplit_iff]

@[simp] theorem isMinimalRightAlmostSplit_comp_iso_iff {X Y Y' : C} {g : X ⟶ Y} (e : Y ⟶ Y')
    [IsIso e] : IsMinimalRightAlmostSplit (g ≫ e) ↔ IsMinimalRightAlmostSplit g := by
  simp [isMinimalRightAlmostSplit_iff]

@[simp] theorem isMinimalRightAlmostSplit_iso_comp_iff {X' X Y : C} {g : X ⟶ Y} (e : X' ⟶ X)
    [IsIso e] : IsMinimalRightAlmostSplit (e ≫ g) ↔ IsMinimalRightAlmostSplit g := by
  simp [isMinimalRightAlmostSplit_iff]

theorem IsMinimalLeftAlmostSplit.indecomposable [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {X Y : C} {f : X ⟶ Y} (hf : IsMinimalLeftAlmostSplit f) : Indecomposable X :=
  hf.2.indecomposable

theorem IsMinimalRightAlmostSplit.indecomposable [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {X Y : C} {g : X ⟶ Y} (hg : IsMinimalRightAlmostSplit g) : Indecomposable Y :=
  hg.2.indecomposable

theorem IsMinimalLeftAlmostSplit.isLocalRing_end [Preadditive C] {X Y : C} {f : X ⟶ Y}
    (hf : IsMinimalLeftAlmostSplit f) : IsLocalRing (End X) := hf.2.isLocalRing_end

theorem IsMinimalRightAlmostSplit.isLocalRing_end [Preadditive C] {X Y : C} {g : X ⟶ Y}
    (hg : IsMinimalRightAlmostSplit g) : IsLocalRing (End Y) := hg.2.isLocalRing_end

theorem IsMinimalLeftAlmostSplit.mem_jacobsonRadical [Preadditive C] {X Y : C} {f : X ⟶ Y}
    (hf : IsMinimalLeftAlmostSplit f) : f ∈ jacobsonRadical X Y := hf.2.mem_jacobsonRadical

theorem IsMinimalRightAlmostSplit.mem_jacobsonRadical [Preadditive C] {X Y : C} {g : X ⟶ Y}
    (hg : IsMinimalRightAlmostSplit g) : g ∈ jacobsonRadical X Y := hg.2.mem_jacobsonRadical

end MinimalMorphisms

section AlmostSplitSeq

variable {C : Type*} [Category* C]

/-- An **almost-split sequence** (or Auslander–Reiten sequence) is a short exact sequence whose
first map is left almost split and whose second map is right almost split. -/
abbrev IsAlmostSplitSequence [HasZeroMorphisms C] (S : ShortComplex C) : Prop := S.IsAlmostSplit

theorem isAlmostSplitSequence_iff [HasZeroMorphisms C] (S : ShortComplex C) :
    IsAlmostSplitSequence S ↔ S.ShortExact ∧ IsLeftAlmostSplit S.f ∧ IsRightAlmostSplit S.g :=
  ⟨fun h ↦ ⟨h.shortExact, h.isLeftAlmostSplit_f, h.isRightAlmostSplit_g⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

theorem isAlmostSplitSequence_iff_minimal_right [Abelian C] (S : ShortComplex C) :
    IsAlmostSplitSequence S ↔ S.ShortExact ∧ IsMinimalRightAlmostSplit S.g :=
  ⟨fun h ↦ ⟨h.shortExact, fun b hb ↦ h.isIso_of_comp_g_eq b hb, h.isRightAlmostSplit_g⟩,
    fun ⟨hS, hg⟩ ↦ hS.isAlmostSplit_of_isRightAlmostSplit hg.2 hg.1⟩

theorem isAlmostSplitSequence_iff_minimal_left [Abelian C] (S : ShortComplex C) :
    IsAlmostSplitSequence S ↔ S.ShortExact ∧ IsMinimalLeftAlmostSplit S.f :=
  ⟨fun h ↦ ⟨h.shortExact, fun b hb ↦ h.isIso_of_f_comp_eq b hb, h.isLeftAlmostSplit_f⟩,
    fun ⟨hS, hf⟩ ↦ hS.isAlmostSplit_of_isLeftAlmostSplit hf.2 hf.1⟩

theorem IsAlmostSplitSequence.not_split [Preadditive C] {S : ShortComplex C}
    (hS : IsAlmostSplitSequence S) : IsEmpty S.Splitting :=
  isEmpty_splitting_of_isRightAlmostSplit hS.isRightAlmostSplit_g

theorem IsAlmostSplitSequence.indecomposable_X₁ [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {S : ShortComplex C} (hS : IsAlmostSplitSequence S) : Indecomposable S.X₁ :=
  hS.isLeftAlmostSplit_f.indecomposable

theorem IsAlmostSplitSequence.indecomposable_X₃ [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {S : ShortComplex C} (hS : IsAlmostSplitSequence S) : Indecomposable S.X₃ :=
  hS.isRightAlmostSplit_g.indecomposable

theorem IsAlmostSplitSequence.not_projective_X₃ [HasZeroMorphisms C] {S : ShortComplex C}
    (hS : IsAlmostSplitSequence S) : ¬ Projective S.X₃ :=
  ShortComplex.IsAlmostSplit.not_projective_X₃ hS

theorem IsAlmostSplitSequence.not_injective_X₁ [HasZeroMorphisms C] {S : ShortComplex C}
    (hS : IsAlmostSplitSequence S) : ¬ Injective S.X₁ :=
  ShortComplex.IsAlmostSplit.not_injective_X₁ hS

theorem IsAlmostSplitSequence.isMinimalLeftAlmostSplit_f [Preadditive C] [Balanced C]
    {S : ShortComplex C} (hS : IsAlmostSplitSequence S) : IsMinimalLeftAlmostSplit S.f :=
  ⟨fun b hb ↦ hS.isIso_of_f_comp_eq b hb, hS.isLeftAlmostSplit_f⟩

theorem IsAlmostSplitSequence.isMinimalRightAlmostSplit_g [Preadditive C] [Balanced C]
    {S : ShortComplex C} (hS : IsAlmostSplitSequence S) : IsMinimalRightAlmostSplit S.g :=
  ⟨fun b hb ↦ hS.isIso_of_comp_g_eq b hb, hS.isRightAlmostSplit_g⟩

theorem isAlmostSplitSequence_op_iff [HasZeroMorphisms C] (S : ShortComplex C) :
    IsAlmostSplitSequence S.op ↔ IsAlmostSplitSequence S := ShortComplex.isAlmostSplit_op_iff

theorem isAlmostSplitSequence_unop_iff [HasZeroMorphisms C] (S : ShortComplex Cᵒᵖ) :
    IsAlmostSplitSequence S.unop ↔ IsAlmostSplitSequence S := ShortComplex.isAlmostSplit_unop_iff

theorem isAlmostSplitSequence_iff_of_iso [HasZeroMorphisms C] {S₁ S₂ : ShortComplex C}
    (e : S₁ ≅ S₂) : IsAlmostSplitSequence S₁ ↔ IsAlmostSplitSequence S₂ :=
  ShortComplex.isAlmostSplit_iff_of_iso e

end AlmostSplitSeq

/-! ### 2. Irreducible morphism factorizations and biproduct decompositions -/

section IrreducibleFactorization

variable {C : Type*} [Category* C] [Preadditive C]

/-- Any split-epimorphism quotient of a minimal left almost-split morphism into a nonzero object
is an irreducible morphism, without requiring a full almost-split sequence. -/
theorem IsMinimalLeftAlmostSplit.isIrreducibleMorphism_comp_of_isSplitEpi {X Y W : C}
    {f : X ⟶ Y} (hf : IsMinimalLeftAlmostSplit f) (hW : ¬ IsZero W) (p : Y ⟶ W)
    [IsSplitEpi p] : IsIrreducibleMorphism (f ≫ p) :=
  have := hf.isLocalRing_end
  hf.2.isIrreducibleMorphism_comp_of_isSplitEpi hf.1 p fun _ ↦
    hW (isZero_of_isSplitEpi_of_mem_jacobsonRadical
      (comp_mem_jacobsonRadical_right hf.mem_jacobsonRadical p))

/-- A morphism out of `X` into a nonzero object `W` is irreducible if and only if it is the
composition of a minimal left almost-split morphism `f : X ⟶ Y` with a split epimorphism
`p : Y ⟶ W`. -/
theorem IsMinimalLeftAlmostSplit.isIrreducibleMorphism_iff_exists_isSplitEpi {X Y W : C}
    {f : X ⟶ Y} (hf : IsMinimalLeftAlmostSplit f) (hW : ¬ IsZero W) (h : X ⟶ W) :
    IsIrreducibleMorphism h ↔ ∃ p : Y ⟶ W, IsSplitEpi p ∧ f ≫ p = h :=
  ⟨hf.2.exists_isSplitEpi_of_isIrreducibleMorphism,
    fun ⟨p, _, hp⟩ ↦ hp ▸ hf.isIrreducibleMorphism_comp_of_isSplitEpi hW p⟩

/-- Any split-monomorphism restriction of a minimal right almost-split morphism from a nonzero
object is an irreducible morphism, without requiring a full almost-split sequence. -/
theorem IsMinimalRightAlmostSplit.isIrreducibleMorphism_comp_of_isSplitMono {Y Z W : C}
    {g : Y ⟶ Z} (hg : IsMinimalRightAlmostSplit g) (hW : ¬ IsZero W) (i : W ⟶ Y)
    [IsSplitMono i] : IsIrreducibleMorphism (i ≫ g) :=
  have := hg.isLocalRing_end
  hg.2.isIrreducibleMorphism_comp_of_isSplitMono hg.1 i fun _ ↦
    hW (isZero_of_isSplitMono_of_mem_jacobsonRadical
      (comp_mem_jacobsonRadical_left i hg.mem_jacobsonRadical))

/-- A morphism from a nonzero object `W` into `Z` is irreducible if and only if it is the
composition of a split monomorphism `i : W ⟶ Y` with a minimal right almost-split morphism
`g : Y ⟶ Z`. -/
theorem IsMinimalRightAlmostSplit.isIrreducibleMorphism_iff_exists_isSplitMono {Y Z W : C}
    {g : Y ⟶ Z} (hg : IsMinimalRightAlmostSplit g) (hW : ¬ IsZero W) (h : W ⟶ Z) :
    IsIrreducibleMorphism h ↔ ∃ i : W ⟶ Y, IsSplitMono i ∧ i ≫ g = h :=
  ⟨hg.2.exists_isSplitMono_of_isIrreducibleMorphism,
    fun ⟨i, _, hi⟩ ↦ hi ▸ hg.isIrreducibleMorphism_comp_of_isSplitMono hW i⟩

private theorem not_isZero_of_isLocalRing_end {X : C} [IsLocalRing (End X)] : ¬ IsZero X :=
  fun h0 ↦ one_ne_zero (α := End X) (End.ext (h0.eq_of_src (𝟙 X) 0))

/-- Every biproduct projection component of a minimal left almost-split morphism into a biproduct
of objects with local endomorphism rings is irreducible. -/
theorem IsMinimalLeftAlmostSplit.isIrreducibleMorphism_biproduct_π {J : Type*} {X : C}
    {B : J → C} [HasBiproduct B] (hB : ∀ j, IsLocalRing (End (B j)))
    {f : X ⟶ ⨁ B} (hf : IsMinimalLeftAlmostSplit f) (j : J) :
    IsIrreducibleMorphism (f ≫ biproduct.π B j) :=
  have := hB j
  have : IsSplitEpi (biproduct.π B j) := ⟨⟨biproduct.ι B j, biproduct.ι_π_self B j⟩⟩
  hf.isIrreducibleMorphism_comp_of_isSplitEpi not_isZero_of_isLocalRing_end (biproduct.π B j)

/-- Along an isomorphism `Y ≅ ⨁ B` into objects with local endomorphism rings, every biproduct
component `f ≫ e.hom ≫ biproduct.π B j` of a minimal left almost-split morphism `f : X ⟶ Y`
is irreducible. -/
theorem IsMinimalLeftAlmostSplit.isIrreducibleMorphism_comp_biproduct_π {J : Type*} {X Y : C}
    {B : J → C} [HasBiproduct B] (hB : ∀ j, IsLocalRing (End (B j)))
    {f : X ⟶ Y} (hf : IsMinimalLeftAlmostSplit f) (e : Y ≅ ⨁ B) (j : J) :
    IsIrreducibleMorphism (f ≫ e.hom ≫ biproduct.π B j) := by
  rw [← Category.assoc]; exact (hf.comp_iso e.hom).isIrreducibleMorphism_biproduct_π hB j

/-- Every biproduct injection component of a minimal right almost-split morphism out of a
biproduct of objects with local endomorphism rings is irreducible. -/
theorem IsMinimalRightAlmostSplit.isIrreducibleMorphism_biproduct_ι {J : Type*} {Z : C}
    {B : J → C} [HasBiproduct B] (hB : ∀ j, IsLocalRing (End (B j)))
    {g : ⨁ B ⟶ Z} (hg : IsMinimalRightAlmostSplit g) (j : J) :
    IsIrreducibleMorphism (biproduct.ι B j ≫ g) :=
  have := hB j
  have : IsSplitMono (biproduct.ι B j) := ⟨⟨biproduct.π B j, biproduct.ι_π_self B j⟩⟩
  hg.isIrreducibleMorphism_comp_of_isSplitMono not_isZero_of_isLocalRing_end (biproduct.ι B j)

/-- Along an isomorphism `Y ≅ ⨁ B` into objects with local endomorphism rings, every biproduct
component `biproduct.ι B j ≫ e.inv ≫ g` of a minimal right almost-split morphism `g : Y ⟶ Z`
is irreducible. -/
theorem IsMinimalRightAlmostSplit.isIrreducibleMorphism_biproduct_ι_comp {J : Type*} {Y Z : C}
    {B : J → C} [HasBiproduct B] (hB : ∀ j, IsLocalRing (End (B j)))
    {g : Y ⟶ Z} (hg : IsMinimalRightAlmostSplit g) (e : Y ≅ ⨁ B) (j : J) :
    IsIrreducibleMorphism (biproduct.ι B j ≫ e.inv ≫ g) :=
  (hg.iso_comp e.inv).isIrreducibleMorphism_biproduct_ι hB j

private def endRingEquivOfIso {X Y : C} (u : X ≅ Y) : End X ≃+* End Y where
  toFun f := End.of (u.inv ≫ f.asHom ≫ u.hom)
  invFun g := End.of (u.hom ≫ g.asHom ≫ u.inv)
  left_inv _ := End.ext (by simp)
  right_inv _ := End.ext (by simp)
  map_mul' _ _ := End.ext (by simp)
  map_add' _ _ := End.ext (by simp)

private theorem exists_iso_biproduct_of_retract_aux [HasFiniteBiproducts C]
    [HasBinaryBiproducts C] [IsIdempotentComplete C] (n : ℕ) :
    ∀ {J : Type*} [Fintype J] {W W' : C} (B : J → C),
      Fintype.card J = n → Indecomposable W →
      (∀ j, IsLocalRing (End (B j))) → (W ⊞ W' ≅ ⨁ B) →
      ∃ j : J, Nonempty (W ≅ B j) := by
  classical
  induction n with
  | zero =>
    intro J _ W W' B hn hW _ e
    have : IsEmpty J := Fintype.card_eq_zero_iff.1 hn
    have h0 := congrArg (fun f ↦ biprod.inl ≫ f ≫ biprod.fst)
      (((isZero_biproduct_of_isEmpty B).of_iso e).eq_of_src (𝟙 (W ⊞ W')) 0)
    exact (hW.1 ((IsZero.iff_id_eq_zero W).mpr (by simpa using h0))).elim
  | succ n ih =>
    intro J _ W W' B hn hW hB e
    obtain ⟨j₀⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
    have := hB j₀
    let f : W ⊞ W' ≅ B j₀ ⊞ ⨁ Subtype.restrict (· ≠ j₀) B := e ≪≫ biproductSubtypeNeIso B j₀
    let a := biprod.inl ≫ f.inv ≫ biprod.fst ≫ biprod.inl ≫ f.hom ≫ biprod.fst
    let b := biprod.inl ≫ f.inv ≫ biprod.snd ≫ biprod.inr ≫ f.hom ≫ biprod.fst
    have hsum : End.of a + End.of b = 1 := by
      ext; simpa only [End.add_asHom, End.one_asHom, a, b, Preadditive.comp_add,
        Preadditive.add_comp, Category.assoc] using
        (by rw [biprod.total, Category.id_comp, Iso.inv_hom_id_assoc, biprod.inl_fst] :
          biprod.inl ≫ f.inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
            f.hom ≫ biprod.fst = 𝟙 (B j₀))
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (R := End (B j₀))
        (by rw [add_comm]; exact hsum) with hb | ha
    · have : IsIso b := (isUnit_iff_isIso (End.of b)).mp hb
      let iB : B j₀ ⟶ W' := biprod.inl ≫ f.inv ≫ biprod.snd
      let rB : W' ⟶ B j₀ := biprod.inr ≫ f.hom ≫ biprod.fst ≫ inv b
      have hiBrB : iB ≫ rB = 𝟙 (B j₀) := by
        simpa only [iB, rB, b, Category.assoc] using IsIso.hom_inv_id b
      obtain ⟨W'', i₂, r₂, h₂, hr₂⟩ := IsIdempotentComplete.idempotents_split W' _
        (by simp [Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% hiBrB] :
          (𝟙 W' - rB ≫ iB) ≫ (𝟙 W' - rB ≫ iB) = 𝟙 W' - rB ≫ iB)
      let hW' : W' ≅ B j₀ ⊞ W'' := isoBiprodOfRetracts iB rB i₂ r₂ hiBrB h₂ (by rw [hr₂]; abel)
      let g₀ : B j₀ ⊞ (W'' ⊞ W) ≅ B j₀ ⊞ ⨁ Subtype.restrict (· ≠ j₀) B :=
        (biprod.associator (B j₀) W'' W).symm ≪≫ biprod.mapIso hW'.symm (Iso.refl W) ≪≫
          biprod.braiding W' W ≪≫ f
      have hg₀_11 : biprod.inl ≫ g₀.hom ≫ biprod.fst = b := by
        have h1 : biprod.inl ≫ (biprod.associator (B j₀) W'' W).inv = biprod.inl ≫ biprod.inl :=
          by apply biprod.hom_ext <;> [apply biprod.hom_ext <;> simp; simp]
        have h4 : biprod.inl ≫ hW'.inv = iB := by dsimp [hW']; rw [isoBiprodOfRetracts_inv]; simp
        have h5 : biprod.inl ≫ (biprod.braiding W' W).hom = biprod.inr := by
          apply biprod.hom_ext <;> simp
        simp only [g₀, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Iso.refl_hom,
          Category.assoc, reassoc_of% h1, biprod.inl_map_assoc, reassoc_of% h4, reassoc_of% h5]
        simp [iB, b, Category.assoc]
      have : IsIso (biprod.inl ≫ g₀.hom ≫ biprod.fst) := hg₀_11 ▸ ‹IsIso b›
      obtain ⟨⟨j, _⟩, hiso⟩ := ih (Subtype.restrict (· ≠ j₀) B)
        (by simp [Fintype.card_subtype_compl, hn]) hW (fun j ↦ hB j.1)
        (biprod.braiding W W'' ≪≫ Biprod.isoElim g₀)
      exact ⟨j, hiso⟩
    · have : IsIso a := (isUnit_iff_isIso (End.of a)).mp ha
      let iB : B j₀ ⟶ W := biprod.inl ≫ f.inv ≫ biprod.fst
      let rB : W ⟶ B j₀ := biprod.inl ≫ f.hom ≫ biprod.fst ≫ inv a
      have hiBrB : iB ≫ rB = 𝟙 (B j₀) := by
        simpa only [iB, rB, a, Category.assoc] using IsIso.hom_inv_id a
      rcases idempotent_eq_zero_or_id_of_indecomposable hW (e := rB ≫ iB)
          (by rw [Category.assoc, reassoc_of% hiBrB]) with h0 | h1
      · have h0' := congrArg (fun u ↦ iB ≫ u ≫ rB) h0
        exact absurd (End.ext (by simpa [← Category.assoc, hiBrB] using h0'))
          (one_ne_zero (α := End (B j₀)))
      · exact ⟨j₀, ⟨⟨rB, iB, h1, hiBrB⟩⟩⟩

theorem exists_isIso_comp_π_of_retract_of_indecomposable {J : Type*} [Finite J] {W : C}
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] [IsIdempotentComplete C] (hW : Indecomposable W)
    (B : J → C) (hB : ∀ j, IsLocalRing (End (B j))) (r : Retract W (⨁ B)) :
    ∃ j : J, IsIso (r.i ≫ biproduct.π B j) := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨W', i₂, r₂, h₂, hr₂⟩ := IsIdempotentComplete.idempotents_split (⨁ B) _
    (by simp [Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% r.retract] :
      (𝟙 (⨁ B) - r.r ≫ r.i) ≫ (𝟙 (⨁ B) - r.r ≫ r.i) = 𝟙 (⨁ B) - r.r ≫ r.i)
  obtain ⟨j₀, ⟨u⟩⟩ := exists_iso_biproduct_of_retract_aux (Fintype.card J) B rfl hW hB
    (isoBiprodOfRetracts r.i r.r i₂ r₂ r.retract h₂ (by rw [hr₂]; abel)).symm
  have := hB j₀
  let : IsLocalRing (End W) := (endRingEquivOfIso u).symm.isLocalRing
  exact exists_isIso_comp_π_of_retract B hB r

/-- Every irreducible morphism out of `X` into a target `W` with local endomorphism ring factors
through a minimal left almost-split morphism `f : X ⟶ Y` (with `Y ≅ ⨁ B`) by a split
epimorphism whose restriction to some summand `B j` is an isomorphism `B j ≅ W`. -/
theorem IsMinimalLeftAlmostSplit.exists_biproduct_component_of_isIrreducibleMorphism_of_local
    {J : Type*} [Finite J] {X Y W : C} [HasFiniteBiproducts C]
    {B : J → C} (hB : ∀ j, IsLocalRing (End (B j))) [IsLocalRing (End W)]
    {f : X ⟶ Y} (hf : IsMinimalLeftAlmostSplit f) (e : Y ≅ ⨁ B)
    {h : X ⟶ W} (hh : IsIrreducibleMorphism h) :
    ∃ (j : J) (p : Y ⟶ W), IsSplitEpi p ∧ f ≫ p = h ∧
      IsIso (biproduct.ι B j ≫ e.inv ≫ p) := by
  have := Fintype.ofFinite J
  obtain ⟨p, hp, hfp⟩ := hf.isLeftAlmostSplit.exists_isSplitEpi_of_isIrreducibleMorphism hh
  let r : Retract W (⨁ B) := ⟨section_ p ≫ e.hom, e.inv ≫ p, by simp⟩
  have hsum : ∑ j, End.of (r.i ≫ biproduct.π B j ≫ biproduct.ι B j ≫ r.r) = 1 := by
    ext; have hr : ∑ j, biproduct.π B j ≫ biproduct.ι B j ≫ r.r = r.r := by
      simp only [← Category.assoc, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]
    simp only [End.sum_asHom, End.one_asHom, ← Preadditive.comp_sum, hr, r.retract]
  obtain ⟨j, -, hj⟩ := IsLocalRing.exists_of_isUnit_sum (hsum ▸ isUnit_one : IsUnit (∑ j, _))
  have hcomp : IsIso ((r.i ≫ biproduct.π B j) ≫ (biproduct.ι B j ≫ r.r)) := by
    simpa only [Category.assoc] using (isUnit_iff_isIso _).1 hj
  have := hB j
  have hi : IsIso (r.i ≫ biproduct.π B j) := isIso_of_isIso_comp
    (not_isZero_of_isLocalRing_end.elim ∘ (IsZero.iff_id_eq_zero W).mpr)
    (fun q hq ↦ (IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing
      (a := End.of q) (End.ext hq)).imp (congrArg End.asHom) (congrArg End.asHom)) _ _ hcomp
  have hr_iso : IsIso (biproduct.ι B j ≫ r.r) := by
    have : IsIso (inv (r.i ≫ biproduct.π B j) ≫
        ((r.i ≫ biproduct.π B j) ≫ (biproduct.ι B j ≫ r.r))) := inferInstance
    rwa [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at this
  exact ⟨j, p, hp, hfp, by simpa [r, Category.assoc] using hr_iso⟩

/-- Every irreducible morphism out of `X` into an indecomposable target `W` (in an
idempotent-complete category) factors through a minimal left almost-split morphism `f : X ⟶ Y`
(with `Y ≅ ⨁ B`) by a split epimorphism restricting isomorphically on some summand `B j ≅ W`. -/
theorem IsMinimalLeftAlmostSplit.exists_biproduct_component_of_isIrreducibleMorphism
    {J : Type*} [Finite J] {X Y W : C} [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    [IsIdempotentComplete C] {B : J → C} (hB : ∀ j, IsLocalRing (End (B j)))
    (hW : Indecomposable W) {f : X ⟶ Y} (hf : IsMinimalLeftAlmostSplit f) (e : Y ≅ ⨁ B)
    {h : X ⟶ W} (hh : IsIrreducibleMorphism h) :
    ∃ (j : J) (p : Y ⟶ W), IsSplitEpi p ∧ f ≫ p = h ∧
      IsIso (biproduct.ι B j ≫ e.inv ≫ p) := by
  obtain ⟨p, _, _⟩ := hf.isLeftAlmostSplit.exists_isSplitEpi_of_isIrreducibleMorphism hh
  let r : Retract W (⨁ B) := ⟨section_ p ≫ e.hom, e.inv ≫ p, by simp⟩
  obtain ⟨j₀, _⟩ := exists_isIso_comp_π_of_retract_of_indecomposable hW B hB r
  have := hB j₀
  let : IsLocalRing (End W) := (endRingEquivOfIso (asIso (r.i ≫ biproduct.π B j₀))).symm.isLocalRing
  exact hf.exists_biproduct_component_of_isIrreducibleMorphism_of_local hB e hh

/-- Every irreducible morphism from an object `W` with local endomorphism ring into `Z` factors
through a minimal right almost-split morphism `g : Y ⟶ Z` (with `Y ≅ ⨁ B`) by a split
monomorphism whose projection onto some summand `B j` is an isomorphism `W ≅ B j`. -/
theorem IsMinimalRightAlmostSplit.exists_biproduct_component_of_isIrreducibleMorphism_of_local
    {J : Type*} [Finite J] {Y Z W : C} [HasFiniteBiproducts C]
    {B : J → C} (hB : ∀ j, IsLocalRing (End (B j))) [IsLocalRing (End W)]
    {g : Y ⟶ Z} (hg : IsMinimalRightAlmostSplit g) (e : Y ≅ ⨁ B)
    {h : W ⟶ Z} (hh : IsIrreducibleMorphism h) :
    ∃ (j : J) (i : W ⟶ Y), IsSplitMono i ∧ i ≫ g = h ∧
      IsIso (i ≫ e.hom ≫ biproduct.π B j) := by
  obtain ⟨i, hi, hig⟩ := hg.isRightAlmostSplit.exists_isSplitMono_of_isIrreducibleMorphism hh
  let r : Retract W (⨁ B) := ⟨i ≫ e.hom, e.inv ≫ retraction i, by simp⟩
  obtain ⟨j, hj⟩ := exists_isIso_comp_π_of_retract B hB r
  exact ⟨j, i, hi, hig, by simpa [r, Category.assoc] using hj⟩

/-- Every irreducible morphism from an indecomposable object `W` (in an idempotent-complete
category) into `Z` factors through a minimal right almost-split morphism `g : Y ⟶ Z` (with
`Y ≅ ⨁ B`) by a split monomorphism projecting isomorphically onto some summand `W ≅ B j`. -/
theorem IsMinimalRightAlmostSplit.exists_biproduct_component_of_isIrreducibleMorphism
    {J : Type*} [Finite J] {Y Z W : C} [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    [IsIdempotentComplete C] {B : J → C} (hB : ∀ j, IsLocalRing (End (B j)))
    (hW : Indecomposable W) {g : Y ⟶ Z} (hg : IsMinimalRightAlmostSplit g) (e : Y ≅ ⨁ B)
    {h : W ⟶ Z} (hh : IsIrreducibleMorphism h) :
    ∃ (j : J) (i : W ⟶ Y), IsSplitMono i ∧ i ≫ g = h ∧
      IsIso (i ≫ e.hom ≫ biproduct.π B j) := by
  obtain ⟨i, hi, hig⟩ := hg.isRightAlmostSplit.exists_isSplitMono_of_isIrreducibleMorphism hh
  let r : Retract W (⨁ B) := ⟨i ≫ e.hom, e.inv ≫ retraction i, by simp⟩
  obtain ⟨j, hj⟩ := exists_isIso_comp_π_of_retract_of_indecomposable hW B hB r
  exact ⟨j, i, hi, hig, by simpa [r, Category.assoc] using hj⟩

section MeshSupport

variable [Balanced C] {S : ShortComplex C} {W : C}

theorem IsAlmostSplitSequence.isIrreducibleMorphism_comp_g (hS : IsAlmostSplitSequence S)
    (hW : ¬ IsZero W) (i : W ⟶ S.X₂) [IsSplitMono i] : IsIrreducibleMorphism (i ≫ S.g) :=
  ShortComplex.IsAlmostSplit.isIrreducibleMorphism_comp_g hS hW i

theorem IsAlmostSplitSequence.isIrreducibleMorphism_f_comp (hS : IsAlmostSplitSequence S)
    (hW : ¬ IsZero W) (p : S.X₂ ⟶ W) [IsSplitEpi p] : IsIrreducibleMorphism (S.f ≫ p) :=
  ShortComplex.IsAlmostSplit.isIrreducibleMorphism_f_comp hS hW p

theorem IsAlmostSplitSequence.isIrreducibleMorphism_iff_exists_isSplitMono
    (hS : IsAlmostSplitSequence S) (hW : ¬ IsZero W) (g : W ⟶ S.X₃) :
    IsIrreducibleMorphism g ↔ ∃ i : W ⟶ S.X₂, IsSplitMono i ∧ i ≫ S.g = g :=
  ShortComplex.IsAlmostSplit.isIrreducibleMorphism_iff_exists_isSplitMono hS hW g

theorem IsAlmostSplitSequence.isIrreducibleMorphism_iff_exists_isSplitEpi
    (hS : IsAlmostSplitSequence S) (hW : ¬ IsZero W) (f : S.X₁ ⟶ W) :
    IsIrreducibleMorphism f ↔ ∃ p : S.X₂ ⟶ W, IsSplitEpi p ∧ S.f ≫ p = f :=
  ShortComplex.IsAlmostSplit.isIrreducibleMorphism_iff_exists_isSplitEpi hS hW f

/-- Support of the Auslander–Reiten mesh relation: a nonzero object `W` admits an irreducible
morphism into `S.X₃` if and only if it admits one out of `S.X₁`. -/
theorem IsAlmostSplitSequence.exists_isIrreducibleMorphism_into_iff_out_of
    (hS : IsAlmostSplitSequence S) (hW : ¬ IsZero W) :
    (∃ g : W ⟶ S.X₃, IsIrreducibleMorphism g) ↔
      ∃ f : S.X₁ ⟶ W, IsIrreducibleMorphism f :=
  ShortComplex.IsAlmostSplit.exists_isIrreducibleMorphism_into_iff_out_of hS hW

/-- For an almost-split sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0` whose middle term decomposes as
`S.X₂ ≅ ⨁ B` into objects with local endomorphism rings, an indecomposable `W` has an irreducible
morphism into `S.X₃` (and out of `S.X₁`) if and only if `W` is isomorphic to some summand `B j`.
-/
theorem IsAlmostSplitSequence.exists_iso_biproduct_iff_exists_isIrreducibleMorphism
    {J : Type*} [Finite J] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    [IsIdempotentComplete C] (hS : IsAlmostSplitSequence S) (B : J → C)
    (hB : ∀ j, IsLocalRing (End (B j))) (e : S.X₂ ≅ ⨁ B) (hW : Indecomposable W) :
    (∃ j : J, Nonempty (W ≅ B j)) ↔ ∃ g : W ⟶ S.X₃, IsIrreducibleMorphism g := by
  constructor
  · rintro ⟨j, ⟨u⟩⟩
    exact ⟨u.hom ≫ biproduct.ι B j ≫ e.inv ≫ S.g,
      (hS.isMinimalRightAlmostSplit_g.isIrreducibleMorphism_biproduct_ι_comp hB e j).iso_comp u.hom⟩
  · rintro ⟨g, hg⟩
    obtain ⟨j, i, -, -, hiso⟩ :=
      hS.isMinimalRightAlmostSplit_g.exists_biproduct_component_of_isIrreducibleMorphism hB hW e hg
    exact ⟨j, ⟨asIso (i ≫ e.hom ≫ biproduct.π B j)⟩⟩

end MeshSupport

end IrreducibleFactorization

/-! ### 3. Uniqueness of almost-split sequences and minimal almost-split morphisms -/

section Uniqueness

variable {C : Type*} [Category* C] [Preadditive C] [Balanced C]

private def shortComplexUnopIso {S S' : ShortComplex C} (e : S.op ≅ S'.op) : S ≅ S' :=
  ShortComplex.isoMk
    ⟨e.inv.τ₃.unop, e.hom.τ₃.unop, Quiver.Hom.op_inj (congrArg (·.τ₃) e.hom_inv_id),
      Quiver.Hom.op_inj (congrArg (·.τ₃) e.inv_hom_id)⟩
    ⟨e.inv.τ₂.unop, e.hom.τ₂.unop, Quiver.Hom.op_inj (congrArg (·.τ₂) e.hom_inv_id),
      Quiver.Hom.op_inj (congrArg (·.τ₂) e.inv_hom_id)⟩
    ⟨e.inv.τ₁.unop, e.hom.τ₁.unop, Quiver.Hom.op_inj (congrArg (·.τ₁) e.hom_inv_id),
      Quiver.Hom.op_inj (congrArg (·.τ₁) e.inv_hom_id)⟩
    (Quiver.Hom.op_inj e.inv.comm₂₃.symm) (Quiver.Hom.op_inj e.inv.comm₁₂.symm)

theorem IsAlmostSplitSequence.exists_iso_τ₃_eq {S S' : ShortComplex C}
    (hS : IsAlmostSplitSequence S) (hS' : IsAlmostSplitSequence S') (e : S.X₃ ≅ S'.X₃) :
    ∃ f : S ≅ S', f.hom.τ₃ = e.hom := ShortComplex.IsAlmostSplit.exists_iso_τ₃_eq hS hS' e

theorem IsAlmostSplitSequence.exists_iso_τ₁_eq {S S' : ShortComplex C}
    (hS : IsAlmostSplitSequence S) (hS' : IsAlmostSplitSequence S') (e : S.X₁ ≅ S'.X₁) :
    ∃ f : S ≅ S', f.hom.τ₁ = e.hom := by
  obtain ⟨φ, hφ⟩ := ShortComplex.IsAlmostSplit.exists_iso_τ₃_eq hS'.op hS.op e.op
  exact ⟨(shortComplexUnopIso φ).symm, by simpa [shortComplexUnopIso] using congrArg (·.unop) hφ⟩

/-- **Uniqueness of almost-split sequences from either end.** Two almost-split sequences with
isomorphic left ends OR isomorphic right ends are isomorphic as short complexes. -/
theorem almostSplit_unique_upToIso_ends {S S' : ShortComplex C}
    (hS : IsAlmostSplitSequence S) (hS' : IsAlmostSplitSequence S')
    (hend : Nonempty (S.X₁ ≅ S'.X₁) ∨ Nonempty (S.X₃ ≅ S'.X₃)) : Nonempty (S ≅ S') := by
  rcases hend with ⟨⟨e₁⟩⟩ | ⟨⟨e₃⟩⟩
  · exact (hS.exists_iso_τ₁_eq hS' e₁).elim fun f _ ↦ ⟨f⟩
  · exact ShortComplex.IsAlmostSplit.nonempty_iso hS hS' e₃

omit [Preadditive C] [Balanced C] in
/-- Uniqueness of minimal right almost-split morphisms into the same target. -/
theorem IsMinimalRightAlmostSplit.exists_iso {X X' Y : C} {g : X ⟶ Y} {g' : X' ⟶ Y}
    (hg : IsMinimalRightAlmostSplit g) (hg' : IsMinimalRightAlmostSplit g') :
    ∃ e : X ≅ X', e.hom ≫ g' = g :=
  hg.isRightAlmostSplit.exists_iso_of_minimal hg'.isRightAlmostSplit
    (fun b hb ↦ hg.isRightMinimal b hb) (fun b hb ↦ hg'.isRightMinimal b hb)

omit [Preadditive C] [Balanced C] in
/-- Uniqueness of minimal left almost-split morphisms out of the same source. -/
theorem IsMinimalLeftAlmostSplit.exists_iso {X Y Y' : C} {f : X ⟶ Y} {f' : X ⟶ Y'}
    (hf : IsMinimalLeftAlmostSplit f) (hf' : IsMinimalLeftAlmostSplit f') :
    ∃ e : Y ≅ Y', f ≫ e.hom = f' := by
  obtain ⟨e, he⟩ := (isMinimalRightAlmostSplit_op_iff.mpr hf').exists_iso
    (isMinimalRightAlmostSplit_op_iff.mpr hf)
  exact ⟨e.unop, Quiver.Hom.op_inj (by simpa using he)⟩

end Uniqueness

/-! ### 4. Auslander–Reiten duality (`τ = D Tr`, `τ⁻¹ = Tr D`) and existence -/

section AuslanderReitenDuality

open scoped ModuleCat.Algebra

universe u v w

/-- **Auslander–Reiten formula (presentation form)**: for any finite projective presentation
`f : P₁ →ₗ[A] P₀` over a `k`-algebra `A` (`Field k`), injective-stable maps
`Hom^¯(N, D Tr f)` are `k`-linearly isomorphic to the `k`-dual of `Ext¹(P₀ / Im f, N)`. -/
def auslanderReitenFormulaPresentationDuality (k : Type u) {A : Type v} [Field k] [Ring A]
    [Algebra k A] {P₀ P₁ : Type (max u v w)} [AddCommGroup P₀] [Module A P₀]
    [Module.Finite A P₀] [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁]
    [Module.Finite A P₁] [Module.Projective A P₁] (f : P₁ →ₗ[A] P₀)
    (N : ModuleCat.{max u v w} A) :
    ((ExactStructure.abelian (ModuleCat.{max u v w} A)).injectiveStableFunctor.obj N ⟶
      (ExactStructure.abelian (ModuleCat.{max u v w} A)).injectiveStableFunctor.obj
        (ModuleCat.of A (AuslanderReitenTranslate k f))) ≃ₗ[k]
      Module.Dual k (Abelian.Ext (ModuleCat.of A (P₀ ⧸ LinearMap.range f)) N 1) :=
  LinearMap.auslanderReitenExtEquiv.{u, v, w} (k := k) f N

private def injStablePostcompLinearEquiv (k : Type u) {A : Type v} [Field k] [Ring A]
    [Algebra k A] (N : ModuleCat.{max u v w} A) {X Y : ModuleCat.{max u v w} A} (e : X ≅ Y) :
    ((ExactStructure.abelian (ModuleCat.{max u v w} A)).injectiveStableFunctor.obj N ⟶
      (ExactStructure.abelian (ModuleCat.{max u v w} A)).injectiveStableFunctor.obj X) ≃ₗ[k]
    ((ExactStructure.abelian (ModuleCat.{max u v w} A)).injectiveStableFunctor.obj N ⟶
      (ExactStructure.abelian (ModuleCat.{max u v w} A)).injectiveStableFunctor.obj Y) where
  toFun f := f ≫ (ExactStructure.abelian _).injectiveStableFunctor.map e.hom
  invFun g := g ≫ (ExactStructure.abelian _).injectiveStableFunctor.map e.inv
  left_inv _ := by simp [← Functor.map_comp]
  right_inv _ := by simp [← Functor.map_comp]
  map_add' _ _ := by simp [Preadditive.add_comp]
  map_smul' _ _ := by simp

/-- **Auslander–Reiten formula (`τ = D Tr`)**: over a finite-dimensional `k`-algebra `A`, for any
finitely generated left `A`-module `M` and arbitrary left `A`-module `N`, injective-stable
morphisms `Hom^¯(N, τ M)` are `k`-linearly isomorphic to `D Ext¹(M, N)`. -/
theorem auslanderReitenFormula_tauDTr_duality (k : Type u) {A : Type v} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] (M N : ModuleCat.{max u v w} A)
    [Module.Finite A M] :
    Nonempty
      (((ExactStructure.abelian (ModuleCat.{max u v w} A)).injectiveStableFunctor.obj N ⟶
        (ExactStructure.abelian (ModuleCat.{max u v w} A)).injectiveStableFunctor.obj
          (ModuleCat.arTranslate k M)) ≃ₗ[k]
        Module.Dual k (Abelian.Ext M N 1)) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : Small.{max u v w} A := inferInstance
  let P := FiniteProjectivePresentation.minimal (M := M)
  obtain ⟨eτ⟩ := ModuleCat.nonempty_iso_arTranslate k M P
    FiniteProjectivePresentation.isMinimal_minimal
  let eP : ModuleCat.of A (P.P₀ ⧸ LinearMap.range P.p) ≅ M :=
    ((Submodule.quotEquivOfEq _ _ P.exact.linearMap_ker_eq.symm).trans
      (LinearMap.quotKerEquivOfSurjective P.π P.surjective)).toModuleIso
  exact ⟨((injStablePostcompLinearEquiv k N eτ).trans
    (LinearMap.auslanderReitenExtEquiv.{u, v, w} (k := k) P.p N)).trans
      (TauCeti.extLinearEquivOfIso k eP (Iso.refl N) 1).symm.dualMap⟩

private theorem module_finite_matlisDualObj (k : Type u) {A : Type v} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] (C : ModuleCat.{max u v w} A) [Module.Finite A C] :
    Module.Finite Aᵐᵒᵖ (ModuleCat.matlisDualObj k k C) := by
  let _ := ModuleCat.moduleOfAlgebra k C; have _ := ModuleCat.isScalarTower_moduleOfAlgebra k C
  have _ : Module.Finite k C := Module.Finite.trans A C
  have _ : Module.Finite k (MatlisDual k k C) :=
    Module.Finite.equiv (MatlisDual.equivLinearMap k k C).symm
  have _ : Module.Finite Aᵐᵒᵖ (MatlisDual k k C) := Module.Finite.of_restrictScalars_finite k Aᵐᵒᵖ _
  exact Module.Finite.equiv (ModuleCat.matlisDualObjEquiv k k C).symm

private def arInvPres (k : Type u) {A : Type v} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (C : ModuleCat.{max u v w} A) [Module.Finite A C] :
    FiniteProjectivePresentation.{v, max u v w} (ModuleCat.matlisDualObj k k C) :=
  have : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite k Aᵐᵒᵖ
  have : Module.Finite Aᵐᵒᵖ (ModuleCat.matlisDualObj k k C) := module_finite_matlisDualObj k C
  have : Small.{max u v w} Aᵐᵒᵖ := inferInstance
  FiniteProjectivePresentation.minimal.{v, max u v w} (M := ModuleCat.matlisDualObj k k C)

/-- Inverse Auslander–Reiten translation `τ⁻¹ C = Tr (D C)` defined via a minimal projective
presentation of the Matlis `k`-dual `D C`. -/
def arInvTranslate (k : Type u) {A : Type v} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (C : ModuleCat.{max u v w} A) [Module.Finite A C] :
    ModuleCat.{max u v w} A := (arInvPres k C).rightTranspose

private theorem field_moduleInjective (k : Type u) [Field k] : Module.Injective k k :=
  Module.Baer.injective fun I g ↦ (Ideal.eq_bot_or_top I).elim
    (fun h ↦ ⟨0, fun _ hx ↦ by subst h; cases Ideal.mem_bot.mp hx; exact (map_zero g).symm⟩)
    (fun h ↦ ⟨LinearMap.toSpanSingleton k k (g ⟨1, h ▸ Submodule.mem_top⟩), fun x hx ↦ by
      rw [LinearMap.toSpanSingleton_apply, ← map_smul,
        show x • (⟨1, h ▸ Submodule.mem_top⟩ : I) = ⟨x, hx⟩ from Subtype.ext (mul_one x)]⟩)

private theorem matlisDual_proj_injective (k : Type u) {A : Type v} [Field k] [Ring A]
    [Algebra k A] (X : ModuleCat.{max u v w} A) [Module.Projective A X] :
    Injective (ModuleCat.matlisDualObj k k X) := by
  let _ := ModuleCat.moduleOfAlgebra k X; have _ := ModuleCat.isScalarTower_moduleOfAlgebra k X
  have _ : Module.Injective k k := field_moduleInjective k
  have _ : Module.Injective Aᵐᵒᵖ (MatlisDual k k X) := inferInstance
  have hM : Injective (ModuleCat.of Aᵐᵒᵖ (MatlisDual k k X)) := ⟨fun {U V} f i _ ↦ by
    obtain ⟨h, hh⟩ := Module.Injective.out i.hom
      ((ModuleCat.mono_iff_injective i).mp inferInstance) f.hom
    exact ⟨ModuleCat.homEquiv.symm h, ModuleCat.hom_ext (LinearMap.ext hh)⟩⟩
  exact CategoryTheory.Injective.of_iso (ModuleCat.matlisDualObjEquiv k k X).toModuleIso.symm hM

private abbrev matlisDualShortComplex (k : Type u) {A : Type v} [Field k] [Ring A] [Algebra k A]
    (S : ShortComplex (ModuleCat.{max u v w} A)) : ShortComplex (ModuleCat.{max u v w} Aᵐᵒᵖ) :=
  ShortComplex.mk (ModuleCat.matlisDualMap k k S.g) (ModuleCat.matlisDualMap k k S.f) (by
    change (ModuleCat.matlisDual k k).map S.g.op ≫ (ModuleCat.matlisDual k k).map S.f.op = 0
    rw [← Functor.map_comp, ← op_comp, S.zero, op_zero, Functor.map_zero])

private theorem matlisDual_shortExact (k : Type u) {A : Type v} [Field k] [Ring A] [Algebra k A]
    {S : ShortComplex (ModuleCat.{max u v w} A)} (hS : S.ShortExact) :
    (matlisDualShortComplex k S).ShortExact := by
  let _ := ModuleCat.moduleOfAlgebra k S.X₁; let _ := ModuleCat.moduleOfAlgebra k S.X₂
  let _ := ModuleCat.moduleOfAlgebra k S.X₃
  have _ := ModuleCat.isScalarTower_moduleOfAlgebra k S.X₁
  have _ := ModuleCat.isScalarTower_moduleOfAlgebra k S.X₂
  have _ := ModuleCat.isScalarTower_moduleOfAlgebra k S.X₃
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply ShortComplex.Exact.moduleCat_of_range_eq_ker; ext φ
    refine ⟨fun ⟨θ, hθ⟩ ↦ ?_, fun hφ ↦ ?_⟩
    · rw [← hθ, LinearMap.mem_ker]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (matlisDualShortComplex k S).zero) θ
    · rw [LinearMap.mem_ker] at hφ
      let φ_k : S.X₂ →ₗ[k] k := ModuleCat.matlisDualObjLinearEquiv k k _ φ
      let g_k : S.X₂ →ₗ[k] S.X₃ := S.g.hom.restrictScalars k
      have hker : LinearMap.ker g_k ≤ LinearMap.ker φ_k := fun y hy ↦ by
        obtain ⟨x, hx⟩ := (SetLike.ext_iff.mp hS.exact.moduleCat_range_eq_ker y).mpr hy
        simpa [φ_k, ModuleCat.matlisDualObjLinearEquiv_apply,
          ModuleCat.matlisDualObjEquiv_map_apply, hx] using
          congrArg (fun t ↦ ModuleCat.matlisDualObjLinearEquiv k k _ t x) hφ
      let eg := g_k.quotKerEquivOfSurjective ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)
      refine ⟨(ModuleCat.matlisDualObjLinearEquiv k k _).symm
        ((g_k.ker.liftQ φ_k hker).comp eg.symm.toLinearMap), ?_⟩
      apply (ModuleCat.matlisDualObjLinearEquiv k k _).injective; ext y
      rw [ModuleCat.matlisDualObjLinearEquiv_apply]
      simp only [ModuleCat.matlisDualObjEquiv_map_apply]
      rw [← ModuleCat.matlisDualObjLinearEquiv_apply, LinearEquiv.apply_symm_apply]
      change (g_k.ker.liftQ φ_k hker) (eg.symm (g_k y)) = φ_k y
      rw [eg.symm_apply_eq.mpr (LinearMap.quotKerEquivOfSurjective_apply_mk g_k _ y).symm]; rfl
  · refine (ModuleCat.mono_iff_injective _).mpr fun φ ψ hφψ ↦
      (ModuleCat.matlisDualObjLinearEquiv k k _).injective (LinearMap.ext fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g x
    simpa [matlisDualShortComplex, ModuleCat.matlisDualObjLinearEquiv_apply,
      ModuleCat.matlisDualObjEquiv_map_apply] using
      congrArg (fun θ ↦ ModuleCat.matlisDualObjLinearEquiv k k _ θ y) hφψ
  · refine (ModuleCat.epi_iff_surjective _).mpr fun ψ ↦ ?_
    obtain ⟨φ_k, hφk⟩ := IsSemisimpleModule.extension_property (S.f.hom.restrictScalars k)
      ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f) (ModuleCat.matlisDualObjLinearEquiv k k _ ψ)
    refine ⟨(ModuleCat.matlisDualObjLinearEquiv k k _).symm φ_k, ?_⟩
    apply (ModuleCat.matlisDualObjLinearEquiv k k _).injective; ext x
    rw [ModuleCat.matlisDualObjLinearEquiv_apply]
    simp only [matlisDualShortComplex, ModuleCat.matlisDualObjEquiv_map_apply]
    rw [← ModuleCat.matlisDualObjLinearEquiv_apply, LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun hφk x

private def matlisDualIsoOfRightTranspose (k : Type u) {A : Type v} [Field k] [Ring A]
    [Algebra k A] {N : ModuleCat.{max u v w} Aᵐᵒᵖ}
    (Q : FiniteProjectivePresentation.{v, max u v w} N) :
    ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranslate k Q.p) ≅
      ModuleCat.matlisDualObj k k Q.rightTranspose :=
  let _ := ModuleCat.moduleOfAlgebra k Q.rightTranspose
  have _ := ModuleCat.isScalarTower_moduleOfAlgebra k Q.rightTranspose
  let eTr := Q.rightTransposeEquiv
  let eTr_k : Q.rightTranspose ≃ₗ[k] AuslanderReitenTranspose Q.p :=
    { toEquiv := eTr.toEquiv, map_add' := eTr.map_add, map_smul' := fun c x ↦ by
        have h1 := eTr.map_smul' (algebraMap k A c) x
        change eTr ((algebraMap k A c) • x) = MulOpposite.op (algebraMap k Aᵐᵒᵖ c) • eTr x at h1
        rwa [algebraMap_smul, AuslanderReitenTranspose.op_algebraMap_smul] at h1 }
  let eFun : AuslanderReitenTranslate k Q.p ≃ₗ[Aᵐᵒᵖ] MatlisDual k k Q.rightTranspose :=
    { toFun := fun ψ ↦ (MatlisDual.equivLinearMap k k _).symm
        ((ψ : AuslanderReitenTranspose Q.p →ₗ[k] k).comp eTr_k.toLinearMap)
      invFun := fun φ ↦ (MatlisDual.equivLinearMap k k _ φ).comp eTr_k.symm.toLinearMap
      left_inv := fun _ ↦ by ext y; simp
      right_inv := fun _ ↦ MatlisDual.ext fun _ ↦ by simp
      map_add' := fun _ _ ↦ MatlisDual.ext fun _ ↦ by simp
      map_smul' := fun b ψ ↦ MatlisDual.ext fun x ↦ by
        rw [MatlisDual.smul_op_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        change (b • ψ) (eTr x) = ψ (eTr (b.unop • x))
        simp [AuslanderReitenTranslate.smul_apply, map_smulₛₗ eTr b.unop x, RingEquiv.opOp_apply] }
  (eFun.trans (ModuleCat.matlisDualObjEquiv k k Q.rightTranspose).symm).toModuleIso

private def matlisDualHomLinearEquiv (k : Type u) {A : Type v} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (X Y : ModuleCat.{max u v w} A) [Module.Finite A X]
    [Module.Finite A Y] :
    (X ⟶ Y) ≃ₗ[k] (ModuleCat.matlisDualObj k k Y ⟶ ModuleCat.matlisDualObj k k X) :=
  let _ := ModuleCat.moduleOfAlgebra k X; let _ := ModuleCat.moduleOfAlgebra k Y
  have _ := ModuleCat.isScalarTower_moduleOfAlgebra k X
  have _ := ModuleCat.isScalarTower_moduleOfAlgebra k Y
  have _ : Module.Injective k k := field_moduleInjective k
  have _ : Module.Finite k X := Module.Finite.trans A X
  have _ : Module.Finite k Y := Module.Finite.trans A Y
  have hX := TauCeti.isFiniteLength_of_finite k X; have hY := TauCeti.isFiniteLength_of_finite k Y
  have hlen : ∀ 𝔪 : Ideal k, 𝔪.IsMaximal → Module.length k (k ⧸ 𝔪 →ₗ[k] k) = 1 := fun 𝔪 hm ↦ by
    let e1 := Submodule.quotEquivOfEqBot 𝔪 ((Ideal.eq_bot_or_top 𝔪).resolve_right hm.ne_top)
    have : IsSimpleModule k k := (LinearEquiv.isSimpleModule_iff e1).mp
      (isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hm))
    rw [((e1.arrowCongr (LinearEquiv.refl k k)).trans
      (LinearMap.ringLmapEquivSelf k k k)).length_eq, Module.length_eq_one]
  LinearEquiv.ofBijective
    { toFun := ModuleCat.matlisDualMap k k, map_add' := ModuleCat.matlisDualMap_add k k
      map_smul' := fun r f ↦ by
        ext φ; apply (ModuleCat.matlisDualObjLinearEquiv k k _).injective; ext x
        simp [ModuleCat.matlisDualObjLinearEquiv_apply, ModuleCat.matlisDualObjEquiv_map_apply] }
    (ModuleCat.bijective_matlisDualMap.{u, u, max v w, v} hlen hX hY)

private abbrev minPresShortComplex {A : Type v} [Ring A] {M : ModuleCat.{w} A}
    (P : FiniteProjectivePresentation.{v, w} M) : ShortComplex (ModuleCat.{w} A) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker P.π).subtype) (ModuleCat.ofHom P.π)
    (by ext x; exact x.2)

private theorem minPresShortComplex_shortExact {A : Type v} [Ring A] {M : ModuleCat.{w} A}
    (P : FiniteProjectivePresentation.{v, w} M) : (minPresShortComplex P).ShortExact :=
  ShortComplex.ShortExact.mk'
    (by apply ShortComplex.Exact.moduleCat_of_range_eq_ker; exact Submodule.range_subtype _)
    ((ModuleCat.mono_iff_injective _).mpr Subtype.coe_injective)
    ((ModuleCat.epi_iff_surjective _).mpr P.surjective)

private theorem matlisDualExtEquiv (k : Type u) {A : Type v} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (M C : ModuleCat.{max u v w} A) [Module.Finite A M]
    [Module.Finite A C] :
    Nonempty (Abelian.Ext M C 1 ≃ₗ[k]
      Abelian.Ext (ModuleCat.matlisDualObj k k C) (ModuleCat.matlisDualObj k k M) 1) := by
  have : IsArtinianRing A := .of_finite k A; have : Small.{max u v w} A := inferInstance
  let S := minPresShortComplex (FiniteProjectivePresentation.minimal.{v, max u v w} (M := M))
  have hS : S.ShortExact := minPresShortComplex_shortExact _
  have : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective S.X₂
  let DS := matlisDualShortComplex k S; have hDS : DS.ShortExact := matlisDual_shortExact k hS
  let DC := ModuleCat.matlisDualObj k k C
  have : Injective DS.X₂ := matlisDual_proj_injective k S.X₂
  have : Subsingleton (Abelian.Ext DC DS.X₂ 1) :=
    ⟨fun a b ↦ (Abelian.Ext.eq_zero_of_injective a).trans (Abelian.Ext.eq_zero_of_injective b).symm⟩
  let δ : (DC ⟶ ModuleCat.matlisDualObj k k S.X₁) →ₗ[k]
      Abelian.Ext DC (ModuleCat.matlisDualObj k k M) 1 :=
    { toFun := fun g ↦ (hDS.extClass.postcompOfLinear k DC (zero_add 1)) (Abelian.Ext.mk₀ g)
      map_add' := fun _ _ ↦ by simp [Abelian.Ext.mk₀_add]
      map_smul' := fun _ _ ↦ by simp [Abelian.Ext.mk₀_smul] }
  have hδ_surj : Function.Surjective δ := fun α ↦ by
    obtain ⟨g, hg⟩ := (TauCeti.exact_postcompOfLinear₁ k hDS DC 0 1 (zero_add 1) α).mp
      (Subsingleton.elim _ _)
    exact ⟨Abelian.Ext.addEquiv₀ g, by simpa [δ, Abelian.Ext.mk₀_addEquiv₀_apply] using hg⟩
  have hδ_ker : LinearMap.ker δ = LinearMap.range (Linear.rightComp k DC DS.g) := by
    have hex3 := TauCeti.exact_postcompOfLinear₃ k hDS DC 0 1 (zero_add 1)
    ext g; refine ⟨fun hg ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · obtain ⟨u, hu⟩ := (hex3 (Abelian.Ext.mk₀ g)).mp (by simpa [δ] using LinearMap.mem_ker.mp hg)
      refine ⟨Abelian.Ext.addEquiv₀ u, ?_⟩
      change Abelian.Ext.addEquiv₀ u ≫ DS.g = g; rw [← TauCeti.ext_addEquiv₀_comp_mk₀]
      exact (Abelian.Ext.mk₀_bijective _ _).injective
        (by rw [Abelian.Ext.mk₀_addEquiv₀_apply]; exact hu)
    · rw [← hu, LinearMap.mem_ker]
      change (hDS.extClass.postcompOfLinear k DC (zero_add 1)) (Abelian.Ext.mk₀ (u ≫ DS.g)) = 0
      rw [show Abelian.Ext.mk₀ (u ≫ DS.g) = ((Abelian.Ext.mk₀ DS.g).postcompOfLinear k DC
        (add_zero 0)) (Abelian.Ext.mk₀ u) by rw [← Abelian.Ext.mk₀_comp_mk₀]; rfl]
      exact (hex3 _).mpr ⟨Abelian.Ext.mk₀ u, rfl⟩
  let eTop := matlisDualHomLinearEquiv k S.X₁ C; let eMid := matlisDualHomLinearEquiv k S.X₂ C
  have hcomm (u : S.X₂ ⟶ C) : eTop (S.f ≫ u) = eMid u ≫ DS.g := by
    change (ModuleCat.matlisDual k k).map (S.f ≫ u).op = _; rw [op_comp, Functor.map_comp]; rfl
  have him : Submodule.map eTop.toLinearMap (Linear.leftComp k C S.f).range = LinearMap.ker δ := by
    rw [hδ_ker]; ext v; simp only [Submodule.mem_map, LinearMap.mem_range,
      Linear.leftComp_apply, Linear.rightComp_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨_, ⟨u, hu⟩, hx⟩ ↦ ⟨eMid u, by rw [← hx, ← hu, hcomm u]⟩, fun ⟨z, hz⟩ ↦
      ⟨S.f ≫ eMid.symm z, ⟨eMid.symm z, rfl⟩, by rw [hcomm, eMid.apply_symm_apply, hz]⟩⟩
  exact ⟨(TauCeti.homCokernelEquivExt k hS C).symm.trans
    ((Submodule.Quotient.equiv _ _ eTop him).trans (δ.quotKerEquivOfSurjective hδ_surj))⟩

private theorem matlisDualProjectiveStableEquivInjectiveStable (k : Type u) {A : Type v} [Field k]
    [Ring A] [Algebra k A] [FiniteDimensional k A] (X Y : ModuleCat.{max u v w} A)
    [Module.Finite A X] [Module.Finite A Y] :
    Nonempty (((ExactStructure.abelian (ModuleCat.{max u v w} A)).projectiveStableFunctor.obj X ⟶
      (ExactStructure.abelian (ModuleCat.{max u v w} A)).projectiveStableFunctor.obj Y) ≃ₗ[k]
    ((ExactStructure.abelian (ModuleCat.{max u v w} Aᵐᵒᵖ)).injectiveStableFunctor.obj
        (ModuleCat.matlisDualObj k k Y) ⟶
      (ExactStructure.abelian (ModuleCat.{max u v w} Aᵐᵒᵖ)).injectiveStableFunctor.obj
        (ModuleCat.matlisDualObj k k X))) := by
  have : IsArtinianRing A := .of_finite k A; have : Small.{max u v w} A := inferInstance
  let E := ExactStructure.abelian (ModuleCat.{max u v w} A)
  let Eop := ExactStructure.abelian (ModuleCat.{max u v w} Aᵐᵒᵖ)
  let S := minPresShortComplex (FiniteProjectivePresentation.minimal.{v, max u v w} (M := Y))
  have hS : S.ShortExact := minPresShortComplex_shortExact _
  let DS := matlisDualShortComplex k S; have hDS : DS.ShortExact := matlisDual_shortExact k hS
  let DX := ModuleCat.matlisDualObj k k X
  let π_proj : (X ⟶ Y) →ₗ[k] (E.projectiveStableFunctor.obj X ⟶ E.projectiveStableFunctor.obj Y) :=
    { toFun := E.projectiveStableFunctor.map
      map_add' := fun _ _ ↦ E.projectiveStableFunctor.map_add
      map_smul' := fun r f ↦ E.projectiveStableFunctor.map_smul r f }
  have hπ_ker : LinearMap.ker π_proj = (CategoryTheory.Linear.rightComp k X S.g).range := by
    ext f; rw [LinearMap.mem_ker]
    change E.projectiveStableFunctor.map f = 0 ↔ ∃ h : X ⟶ S.X₂, h ≫ S.g = f
    rw [ExactStructure.projectiveStableFunctor_map_eq_zero_iff,
      CategoryTheory.ObjectProperty.factorsThrough_iff]
    refine ⟨fun ⟨Q, hQ, a, b, h⟩ ↦ ?_, fun ⟨h, hf⟩ ↦ ⟨S.X₂, (ExactStructure.abelian_isProjective_iff
      _).mpr (ModuleCat.projective_of_categoryTheory_projective S.X₂), h, S.g, hf.symm⟩⟩
    have : Projective Q := (ExactStructure.abelian_isProjective_iff _).mp hQ
    have : Epi S.g := hS.epi_g; exact ⟨a ≫ Projective.factorThru b S.g, by simp [Category.assoc, h]⟩
  let eHom := matlisDualHomLinearEquiv k X Y; let eP0 := matlisDualHomLinearEquiv k X S.X₂
  have hcomm (u : X ⟶ S.X₂) : eHom (u ≫ S.g) = DS.f ≫ eP0 u := by
    change (ModuleCat.matlisDual k k).map (u ≫ S.g).op = _; rw [op_comp, Functor.map_comp]; rfl
  have him : Submodule.map eHom.toLinearMap (LinearMap.ker π_proj) =
      (Linear.leftComp k DX DS.f).range := by
    rw [hπ_ker]; ext v; simp only [Submodule.mem_map, LinearMap.mem_range,
      Linear.rightComp_apply, Linear.leftComp_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨_, ⟨u, hu⟩, hx⟩ ↦ ⟨eP0 u, by rw [← hx, ← hu, hcomm u]⟩, fun ⟨z, hz⟩ ↦
      ⟨eP0.symm z ≫ S.g, ⟨eP0.symm z, rfl⟩, by rw [hcomm, eP0.apply_symm_apply, hz]⟩⟩
  exact ⟨((π_proj.quotKerEquivOfSurjective
    (fun f ↦ E.projectiveStableFunctor.map_surjective f)).symm.trans
    (Submodule.Quotient.equiv _ _ eHom him)).trans (Eop.homCokernelEquivInjectiveStableHom k DS.f
      ((ExactStructure.abelian_isInflation_iff _).mpr hDS.mono_f)
      ((ExactStructure.abelian_isInjective_iff _).mpr (matlisDual_proj_injective k S.X₂)) DX)⟩

/-- **Projective-stable Auslander–Reiten formula (`τ⁻¹ = Tr D`)**: over a finite-dimensional
`k`-algebra `A`, for any finitely generated left `A`-modules `C` and `M`, projective-stable
morphisms `Hom_̲(τ⁻¹ C, M)` are `k`-linearly isomorphic to `D Ext¹(M, C)`. -/
theorem auslanderReitenFormula_tauInv_duality (k : Type u) {A : Type v} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] (C M : ModuleCat.{max u v w} A)
    [Module.Finite A C] [Module.Finite A M] :
    Nonempty
      (((ExactStructure.abelian (ModuleCat.{max u v w} A)).projectiveStableFunctor.obj
          (arInvTranslate.{u, v, w} k C) ⟶
        (ExactStructure.abelian (ModuleCat.{max u v w} A)).projectiveStableFunctor.obj M) ≃ₗ[k]
        Module.Dual k (Abelian.Ext M C 1)) := by
  have : IsArtinianRing A := .of_finite k A; have : IsArtinianRing Aᵐᵒᵖ := .of_finite k Aᵐᵒᵖ
  have : Module.Finite Aᵐᵒᵖ (ModuleCat.matlisDualObj k k C) := module_finite_matlisDualObj k C
  have : Module.Finite A (arInvPres k C).rightTranspose := inferInstance
  dsimp only [arInvTranslate]
  obtain ⟨e1⟩ := matlisDualProjectiveStableEquivInjectiveStable.{u, v, w} k
    (arInvPres k C).rightTranspose M
  obtain ⟨eτ⟩ := ModuleCat.nonempty_iso_arTranslate k (ModuleCat.matlisDualObj k k C)
    (arInvPres k C) (by unfold arInvPres; exact FiniteProjectivePresentation.isMinimal_minimal)
  obtain ⟨e4⟩ := auslanderReitenFormula_tauDTr_duality k
    (ModuleCat.matlisDualObj k k C) (ModuleCat.matlisDualObj k k M)
  obtain ⟨e5⟩ := matlisDualExtEquiv k M C
  exact ⟨(((e1.trans (injStablePostcompLinearEquiv k _ (matlisDualIsoOfRightTranspose k
    (arInvPres k C)).symm)).trans (injStablePostcompLinearEquiv k _ eτ.symm)).trans e4).trans
      e5.dualMap⟩

/-- Under a finite-dimensional `k`-algebra `A`, `τ M` vanishes if and only if `M` is
projective. -/
theorem auslanderReitenTranslate_isZero_iff (k : Type u) {A : Type v} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] (M : ModuleCat.{max u v w} A) [Module.Finite A M] :
    IsZero (ModuleCat.arTranslate k M) ↔ Projective M := ModuleCat.isZero_arTranslate_iff k M

/-- Under a finite-dimensional `k`-algebra `A`, `τ M` is indecomposable if and only if `M` is
indecomposable and non-projective. -/
theorem auslanderReitenTranslate_indecomposable_iff (k : Type u) {A : Type v} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] (M : ModuleCat.{max u v w} A) [Module.Finite A M]
    (hiM : Indecomposable M) :
    Indecomposable (ModuleCat.arTranslate k M) ↔ ¬ Projective M :=
  ModuleCat.indecomposable_arTranslate_iff k M hiM

/-- **Existence of almost-split sequences ending at `M`**: for every finitely generated
indecomposable non-projective module `M` over a finite-dimensional `k`-algebra `A`, there exists
an almost-split sequence `0 → τ M → E → M → 0` with finitely generated middle term `E`. -/
theorem exists_isAlmostSplitSequence_endingIn (k : Type u) {A : Type v} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] (M : ModuleCat.{max u v w} A) [Module.Finite A M]
    (hiM : Indecomposable M) (hpM : ¬ Projective M) :
    ∃ (E : ModuleCat.{max u v w} A) (i : ModuleCat.arTranslate k M ⟶ E) (p : E ⟶ M)
      (h : i ≫ p = 0), Module.Finite A E ∧
        IsAlmostSplitSequence (ShortComplex.mk i p h) :=
  ModuleCat.exists_isAlmostSplit_arTranslate k M hiM hpM

/-- **Existence of almost-split sequences starting at `N`**: for every finitely generated
indecomposable non-injective module `N` over a finite-dimensional `k`-algebra `A`, there exists
an almost-split sequence `0 → N → E → M → 0` with finitely generated `E` and `M`. -/
theorem exists_isAlmostSplitSequence_startingIn (k : Type u) {A : Type v} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] (N : ModuleCat.{max u v w} A) [Module.Finite A N]
    (hiN : Indecomposable N) (hi : ¬ Injective N) :
    ∃ (E M : ModuleCat.{max u v w} A) (i : N ⟶ E) (p : E ⟶ M) (h : i ≫ p = 0),
      Module.Finite A E ∧ Module.Finite A M ∧
        IsAlmostSplitSequence (ShortComplex.mk i p h) :=
  ModuleCat.exists_isAlmostSplit_of_not_injective k N hiN hi

end AuslanderReitenDuality

/-! ### 5. Harada–Sai lemma and radical-power vanishing -/

section HaradaSai

universe u v

/-- **Harada–Sai lemma (`Functor.ofSequence` form)**: any chain of non-isomorphisms among
indecomposable modules of length at most `b` vanishes after `2 ^ b - 1` steps. -/
theorem haradaSai_radicalPower_nonIsoChain {A : Type u} [Ring A] {b : ℕ}
    {M : ℕ → ModuleCat.{v} A} (f : ∀ i, M i ⟶ M (i + 1)) (hM : ∀ i, Indecomposable (M i))
    (hlen : ∀ i, Module.length A (M i) ≤ b) (hf : ∀ i, ¬ IsIso (f i)) {n : ℕ}
    (hn : 2 ^ b - 1 ≤ n) : (Functor.ofSequence f).map (homOfLE (Nat.zero_le n)) = 0 :=
  TauCeti.ofSequence_map_eq_zero_of_length_le f hM hlen hf hn

/-- **Harada–Sai lemma for radical morphisms**: any chain of morphisms in `TauCeti.jacobsonRadical`
among indecomposable modules of length at most `b` vanishes after `2 ^ b - 1` steps. -/
theorem haradaSai_radicalChain_comp_eq_zero {A : Type u} [Ring A] {b : ℕ}
    {M : ℕ → ModuleCat.{v} A} (f : ∀ i, M i ⟶ M (i + 1)) (hM : ∀ i, Indecomposable (M i))
    (hlen : ∀ i, Module.length A (M i) ≤ b)
    (hf : ∀ i, f i ∈ jacobsonRadical (M i) (M (i + 1))) {n : ℕ} (hn : 2 ^ b - 1 ≤ n) :
    (Functor.ofSequence f).map (homOfLE (Nat.zero_le n)) = 0 :=
  haradaSai_radicalPower_nonIsoChain f hM hlen (fun i _ ↦
    (hM i).1 ((IsZero.iff_id_eq_zero _).mpr
      (TauCeti.id_eq_zero_of_isIso_of_mem_jacobsonRadical (hf i)))) hn

/-- Composite morphism along a finite chain `M 0 ⟶ M 1 ⟶ ... ⟶ M m`. -/
def finChainComp {C : Type*} [Category* C] :
    ∀ {m : ℕ} {M : Fin (m + 1) → C} (_ : ∀ i : Fin m, M i.castSucc ⟶ M i.succ),
      M 0 ⟶ M (Fin.last m)
  | 0, M, _ => 𝟙 (M 0)
  | _ + 1, M, f => f 0 ≫ finChainComp (M := fun i ↦ M i.succ) (fun i ↦ f i.succ)

private theorem ofSequence_map_zero_succ {C : Type*} [Category* C] (M : ℕ → C)
    (f : ∀ i, M i ⟶ M (i + 1)) (n : ℕ) :
    (Functor.ofSequence f).map (homOfLE (Nat.zero_le (n + 1))) =
      f 0 ≫ (Functor.ofSequence (fun i ↦ f (i + 1))).map (homOfLE (Nat.zero_le n)) := by
  have hstep (N : ℕ → C) (g : ∀ i, N i ⟶ N (i + 1)) (k : ℕ) :
      (Functor.ofSequence g).map (homOfLE (Nat.zero_le (k + 1))) =
        (Functor.ofSequence g).map (homOfLE (Nat.zero_le k)) ≫ g k := by
    rw [show homOfLE (Nat.zero_le (k + 1)) = homOfLE (Nat.zero_le k) ≫ homOfLE (Nat.le_succ k)
      from rfl, Functor.map_comp, Functor.ofSequence_map_homOfLE_succ]; rfl
  induction n with
  | zero =>
    erw [Functor.ofSequence_map_homOfLE_succ f 0, CategoryTheory.Functor.map_id, Category.comp_id]
  | succ n ih => erw [hstep M f (n + 1), ih, hstep _ (fun i ↦ f (i + 1)) n, Category.assoc]; rfl

private theorem not_isIso_eqToHom_comp {C : Type*} [Category* C] {X X' Y Y' : C}
    (hX : X' = X) (hY : Y = Y') {f : X ⟶ Y} (hf : ¬ IsIso f) :
    ¬ IsIso (eqToHom hX ≫ f ≫ eqToHom hY) := by subst hX; subst hY; simpa using hf

private theorem ofSequence_eq_finChainComp {C : Type*} [Category* C] :
    ∀ {m : ℕ} {M : Fin (m + 1) → C} (f : ∀ i : Fin m, M i.castSucc ⟶ M i.succ)
      (N : ℕ → C) (g : ∀ k, N k ⟶ N (k + 1))
      (e : ∀ (k : ℕ) (hk : k ≤ m), N k = M ⟨k, Nat.lt_succ_of_le hk⟩)
      (_ : ∀ (k : ℕ) (hk : k < m),
        g k = eqToHom (e k hk.le) ≫ f ⟨k, hk⟩ ≫ eqToHom (e (k + 1) hk).symm),
      eqToHom (e 0 (Nat.zero_le m)).symm ≫ (Functor.ofSequence g).map (homOfLE (Nat.zero_le m)) ≫
        eqToHom (e m le_rfl) = finChainComp f
  | 0, M, _, N, g, e, _ => by
    erw [CategoryTheory.Functor.map_id (Functor.ofSequence g) 0, Category.id_comp, eqToHom_trans]
    exact eqToHom_refl (M 0) _
  | m + 1, M, f, N, g, e, hg => by
    have ih := ofSequence_eq_finChainComp (M := fun i ↦ M i.succ) (fun i ↦ f i.succ)
      (fun k ↦ N (k + 1)) (fun k ↦ g (k + 1)) (fun k hk ↦ e (k + 1) (Nat.succ_le_succ hk))
      (fun k hk ↦ hg (k + 1) (Nat.succ_lt_succ hk))
    rw [ofSequence_map_zero_succ N g m, hg 0 (Nat.zero_lt_succ m)]
    erw [← Category.assoc, ← Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.assoc, Category.assoc, ih]; rfl

private def IsIndecRadChain {A : Type u} [Ring A] (b n : ℕ) {U V : FGModuleCat.{v} A}
    (h : U ⟶ V) : Prop :=
  ∃ (M : ℕ → FGModuleCat.{v} A) (f : ∀ i, M i ⟶ M (i + 1)), (∀ i, Indecomposable (M i)) ∧
    (∀ i, Module.length A (M i).obj ≤ b) ∧ (∀ i, ¬ IsIso (f i)) ∧ ∃ (e0 : U ≅ M 0) (en : M n ≅ V),
      h = e0.hom ≫ (Functor.ofSequence f).map (homOfLE (Nat.zero_le n)) ≫ en.hom

private theorem isIndecRadChain_single {A : Type u} [Ring A] {b : ℕ} {U V : FGModuleCat.{v} A}
    (hU : Indecomposable U) (hV : Indecomposable V)
    (hlU : Module.length A U.obj ≤ b) (hlV : Module.length A V.obj ≤ b)
    {g : U ⟶ V} (hg : g ∈ jacobsonRadical U V) : IsIndecRadChain b 1 g := by
  refine ⟨fun | 0 => U | _ + 1 => V, fun | 0 => g | _ + 1 => 0,
    fun | 0 => hU | _ + 1 => hV, fun | 0 => hlU | _ + 1 => hlV,
    fun | 0 => fun _ ↦ hU.1 ((IsZero.iff_id_eq_zero U).mpr
            (TauCeti.id_eq_zero_of_isIso_of_mem_jacobsonRadical hg))
        | _ + 1 => fun _ ↦ hV.1 ((IsZero.iff_id_eq_zero V).mpr
            (by simpa using (IsIso.inv_hom_id (0 : V ⟶ V)).symm)),
    Iso.refl U, Iso.refl V, ?_⟩
  erw [show homOfLE (Nat.zero_le 1) = homOfLE (Nat.le_add_right 0 1) from rfl,
    Functor.ofSequence_map_homOfLE_succ, Iso.refl_hom, Category.id_comp, Category.comp_id]

private theorem isIndecRadChain_step {A : Type u} [Ring A] {b n : ℕ}
    {U Z V : FGModuleCat.{v} A} (hU : Indecomposable U) (hlU : Module.length A U.obj ≤ b)
    {a : U ⟶ Z} (ha : ¬ IsIso a) {w : Z ⟶ V} (hw : IsIndecRadChain b n w) :
    IsIndecRadChain b (n + 1) (a ≫ w) := by
  obtain ⟨M, f, hM, hlM, hf, e0, en, rfl⟩ := hw
  let M' : ℕ → FGModuleCat.{v} A := fun | 0 => U | k + 1 => M k
  let f' : ∀ i, M' i ⟶ M' (i + 1) := fun | 0 => a ≫ e0.hom | k + 1 => f k
  refine ⟨M', f', fun | 0 => hU | k + 1 => hM k, fun | 0 => hlU | k + 1 => hlM k,
    fun | 0 => fun _ ↦ ha (by simpa using (inferInstance : IsIso ((a ≫ e0.hom) ≫ e0.inv)))
        | k + 1 => hf k, Iso.refl U, en, ?_⟩
  simp only [Iso.refl_hom, Category.id_comp]; rw [ofSequence_map_zero_succ M' f' n]; rfl

private theorem isIndecRadChain_eq_zero {A : Type u} [Ring A] {b : ℕ} {U V : FGModuleCat.{v} A}
    {h : U ⟶ V} (hh : IsIndecRadChain b (2 ^ b - 1) h) : h = 0 := by
  obtain ⟨M, f, hM, hlM, hf, e0, en, rfl⟩ := hh
  have hnat (k : ℕ) : ((Functor.ofSequence f).map (homOfLE (Nat.zero_le k))).hom =
      (Functor.ofSequence fun i ↦ (f i).hom).map (homOfLE (Nat.zero_le k)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show homOfLE (Nat.zero_le (k + 1)) = homOfLE (Nat.zero_le k) ≫ homOfLE (Nat.le_succ k)
        from rfl, Functor.map_comp, Functor.map_comp, Functor.ofSequence_map_homOfLE_succ,
        Functor.ofSequence_map_homOfLE_succ]
      change ((Functor.ofSequence f).map (homOfLE (Nat.zero_le k))).hom ≫ (f k).hom = _
      rw [ih]; rfl
  let F := forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)
  have hz : (Functor.ofSequence f).map (homOfLE (Nat.zero_le (2 ^ b - 1))) = 0 :=
    FGModuleCat.hom_ext (congrArg ModuleCat.Hom.hom ((hnat (2 ^ b - 1)).trans
      (TauCeti.ofSequence_map_eq_zero_of_length_le (fun i ↦ (f i).hom)
        (fun i ↦ (FGModuleCat.indecomposable_obj_iff (M i)).mpr (hM i)) hlM
        (fun i hfi ↦ have _ : IsIso (F.map (f i)) := hfi; hf i (isIso_of_reflects_iso (f i) F))
        le_rfl)))
  erw [hz, zero_comp, comp_zero]

private theorem mem_closure_isIndecRadChain {A : Type u} [Ring A] [IsArtinianRing A] {b : ℕ}
    (hb : ∀ X : FGModuleCat.{v} A, Indecomposable X → Module.length A X.obj ≤ b) :
    ∀ (n : ℕ) {U V : FGModuleCat.{v} A}, IsLocalRing (End U) → IsLocalRing (End V) →
      ∀ h ∈ (jacobsonRadicalIdeal (FGModuleCat.{v} A) ^ (n + 1)).hom U V,
        h ∈ AddSubgroup.closure {w : U ⟶ V | IsIndecRadChain b (n + 1) w}
  | 0, U, V, hU, hV, h, hh => by
    rw [pow_one, TauCeti.jacobsonRadicalIdeal_hom] at hh
    have := FGModuleCat.isKrullSchmidt_of_isArtinianRing (A := A)
    have hUi := (TauCeti.IsKrullSchmidt.indecomposable_iff_isLocalRing_end U).mpr hU
    have hVi := (TauCeti.IsKrullSchmidt.indecomposable_iff_isLocalRing_end V).mpr hV
    exact AddSubgroup.subset_closure (isIndecRadChain_single hUi hVi (hb U hUi) (hb V hVi) hh)
  | n + 1, U, V, hU, hV, h, hh => by
    have := FGModuleCat.isKrullSchmidt_of_isArtinianRing (A := A)
    have hUi := (TauCeti.IsKrullSchmidt.indecomposable_iff_isLocalRing_end U).mpr hU
    rw [pow_succ] at hh
    obtain ⟨Z, g, f, hg, hf, rfl⟩ := TauCeti.MorphismIdeal.mem_mul_iff_exists_comp.mp hh
    rw [TauCeti.jacobsonRadicalIdeal_hom] at hg
    obtain ⟨r, R, hR, ⟨eZ⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct Z
    rw [show g ≫ f = ∑ t : Fin r, (g ≫ eZ.hom ≫ biproduct.π R t) ≫
        (biproduct.ι R t ≫ eZ.inv ≫ f) by
      conv_lhs => rw [← Category.comp_id g, ← show eZ.hom ≫ (∑ t : Fin r, biproduct.π R t ≫
        biproduct.ι R t) ≫ eZ.inv = 𝟙 Z by rw [biproduct.total, Category.id_comp, eZ.hom_inv_id]]
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]]
    refine AddSubgroup.sum_mem _ fun t _ ↦ by
      simpa only [Category.assoc] using AddSubgroup.closure_induction
        (p := fun w _ ↦ (g ≫ eZ.hom ≫ biproduct.π R t) ≫ w ∈
          AddSubgroup.closure {w : U ⟶ V | IsIndecRadChain b (n + 1 + 1) w})
        (fun _ hw ↦ AddSubgroup.subset_closure (isIndecRadChain_step hUi (hb U hUi) (fun _ ↦
          hUi.1 ((IsZero.iff_id_eq_zero U).mpr (TauCeti.id_eq_zero_of_isIso_of_mem_jacobsonRadical
            (comp_mem_jacobsonRadical_right hg (eZ.hom ≫ biproduct.π R t))))) hw))
        (by simp) (fun _ _ _ _ hx hy ↦ by simpa [Preadditive.comp_add] using add_mem hx hy)
        (fun _ _ hx ↦ by simpa [Preadditive.comp_neg] using neg_mem hx)
        (mem_closure_isIndecRadChain hb n (hR t) hV _ ((jacobsonRadicalIdeal
          (FGModuleCat.{v} A) ^ (n + 1)).comp_mem_left (biproduct.ι R t ≫ eZ.inv) hf))

/-- **Harada–Sai radical-power vanishing**: over any left Artinian ring `A`, if every
indecomposable module in `FGModuleCat.{v} A` has length at most `b`, then the `(2 ^ b - 1)`-th
power of the categorical Jacobson radical of `FGModuleCat.{v} A` vanishes identically. -/
theorem haradaSai_jacobsonRadical_pow_eq_zero_of_biproduct {A : Type u} [Ring A]
    [IsArtinianRing A] {b : ℕ}
    (hb : ∀ X : FGModuleCat.{v} A, Indecomposable X → Module.length A X.obj ≤ b) :
    jacobsonRadicalIdeal (FGModuleCat.{v} A) ^ (2 ^ b - 1) = ⊥ := by
  have := FGModuleCat.isKrullSchmidt_of_isArtinianRing (A := A)
  refine le_antisymm (TauCeti.MorphismIdeal.le_def.mpr fun X Y h hh ↦ ?_) bot_le
  rw [TauCeti.MorphismIdeal.bot_hom, AddSubgroup.mem_bot]
  obtain ⟨m, P, hP, ⟨eX⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct X
  obtain ⟨k, Q, hQ, ⟨eY⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct Y
  by_cases hb0 : b = 0
  · subst hb0
    have : IsEmpty (Fin m) := ⟨fun i ↦
      have hi := (TauCeti.IsKrullSchmidt.indecomposable_iff_isLocalRing_end (P i)).mpr (hP i)
      ((FGModuleCat.indecomposable_obj_iff (P i)).mpr hi).1 (ModuleCat.isZero_iff_subsingleton.mpr
        (Module.length_eq_zero_iff.mp (by simpa using hb (P i) hi)))⟩
    exact ((isZero_biproduct_of_isEmpty P).of_iso eX).eq_of_src h 0
  · obtain ⟨n, hn⟩ : ∃ n, 2 ^ b - 1 = n + 1 :=
      ⟨2 ^ b - 1 - 1, by have := Nat.one_lt_two_pow hb0; omega⟩
    rw [show h = ∑ j : Fin k, ∑ i : Fin m, (eX.hom ≫ biproduct.π P i) ≫
        (biproduct.ι P i ≫ eX.inv ≫ h ≫ eY.hom ≫ biproduct.π Q j) ≫ (biproduct.ι Q j ≫ eY.inv) by
      conv_lhs => rw [← Category.id_comp h, ← Category.comp_id h,
        ← show eX.hom ≫ (∑ i : Fin m, biproduct.π P i ≫ biproduct.ι P i) ≫ eX.inv = 𝟙 X by
          rw [biproduct.total, Category.id_comp, eX.hom_inv_id],
        ← show eY.hom ≫ (∑ j : Fin k, biproduct.π Q j ≫ biproduct.ι Q j) ≫ eY.inv = 𝟙 Y by
          rw [biproduct.total, Category.id_comp, eY.hom_inv_id]]
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ by
      simp [AddSubgroup.closure_induction (p := fun w _ ↦ w = 0)
        (fun _ hw ↦ isIndecRadChain_eq_zero (hn ▸ hw)) rfl
        (fun _ _ _ _ ha hb' ↦ by simp [ha, hb']) (fun _ _ ha ↦ by simp [ha])
        (mem_closure_isIndecRadChain hb n (hP i) (hQ j) _ (by
          rw [← hn]; simpa only [Category.assoc] using
            (jacobsonRadicalIdeal (FGModuleCat.{v} A) ^ (2 ^ b - 1)).comp_mem_left
              (biproduct.ι P i ≫ eX.inv) ((jacobsonRadicalIdeal (FGModuleCat.{v} A) ^
                (2 ^ b - 1)).comp_mem_right (eY.hom ≫ biproduct.π Q j) hh)))]

/-- **Harada–Sai lemma (finite chain form)**: for `m ≥ 2 ^ b - 1`, any composite of `m`
non-isomorphisms between indecomposable modules of length at most `b` is zero. -/
theorem haradaSai_finChain_comp_eq_zero {A : Type u} [Ring A] {b m : ℕ}
    (hm : 2 ^ b - 1 ≤ m) {M : Fin (m + 1) → ModuleCat.{v} A}
    (f : ∀ i : Fin m, M i.castSucc ⟶ M i.succ)
    (hM : ∀ i, Indecomposable (M i)) (hlen : ∀ i, Module.length A (M i) ≤ b)
    (hf : ∀ i, ¬ IsIso (f i)) : finChainComp f = 0 := by
  let N : ℕ → ModuleCat.{v} A :=
    fun k ↦ if h : k ≤ m then M ⟨k, Nat.lt_succ_of_le h⟩ else M (Fin.last m)
  let g : ∀ k, N k ⟶ N (k + 1) := fun k ↦
    if hk : k < m then eqToHom (by dsimp only [N]; simp [hk.le]) ≫ f ⟨k, hk⟩ ≫
      eqToHom (by dsimp only [N]; simp [hk]) else 0
  have hN : ∀ k, Indecomposable (N k) := fun k ↦ by dsimp only [N]; split_ifs <;> exact hM _
  have hNlen : ∀ k, Module.length A (N k) ≤ b := fun k ↦ by
    obtain ⟨i, hi⟩ : ∃ i, N k = M i := by dsimp only [N]; split_ifs <;> exact ⟨_, rfl⟩
    rw [hi]; exact hlen i
  have hg : ∀ k, ¬ IsIso (g k) := fun k ↦ by
    by_cases hk : k < m
    · rw [show g k = _ from dite_eq_left hk]; exact not_isIso_eqToHom_comp _ _ (hf ⟨k, hk⟩)
    · rw [show g k = 0 from dite_eq_right hk]; intro h0
      exact (hN k).1 ((IsZero.iff_id_eq_zero _).mpr
        (by rw [← @IsIso.hom_inv_id _ _ _ _ (0 : N k ⟶ N (k + 1)) h0, zero_comp]))
  erw [← ofSequence_eq_finChainComp f N g (fun k hk ↦ dite_eq_left hk) (fun k hk ↦ dite_eq_left hk),
    haradaSai_radicalPower_nonIsoChain g hN hNlen hg hm, zero_comp, comp_zero]; rfl

end HaradaSai

/-! ### 6. Concrete witnesses over `ZMod 4` -/

section Witnesses

/-- Over `ZMod 4`, the short exact sequence `0 → ZMod 4 / (2) → ZMod 4 → ZMod 4 / (2) → 0`
(with first map multiplication by `2`) is an almost-split sequence in `FGModuleCat.{0} (ZMod 4)`
that does not split and whose end terms are isomorphic, indecomposable, non-projective, and
non-injective. -/
theorem zmod4_residue_isAlmostSplitSequence :
    let S := TauCeti.residueSequence (ZMod.maximalIdeal_prime_pow_eq_span 2 2)
      (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le 2 le_rfl)
    IsAlmostSplitSequence S ∧ IsEmpty S.Splitting ∧ Nonempty (S.X₁ ≅ S.X₃) ∧
      Indecomposable S.X₁ ∧ ¬ Projective S.X₁ ∧ ¬ Injective S.X₁ := by
  have hAS : IsAlmostSplitSequence (TauCeti.residueSequence
      (ZMod.maximalIdeal_prime_pow_eq_span 2 2)
      (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le 2 le_rfl)) := TauCeti.isAlmostSplit_zmod 2
  exact ⟨hAS, hAS.not_split, ⟨Iso.refl _⟩, hAS.indecomposable_X₁, hAS.not_projective_X₃,
    hAS.not_injective_X₁⟩

/-- **Sharpness of Harada–Sai at length `b = 2` (`2 ^ b - 1 = 3`) over `ZMod 4`**: the alternating
chain `ZMod 4 → R/m → ZMod 4 → ...` has nonzero length-`2` composite and zero length-`3`
composite. -/
theorem haradaSai_zmod4_sharpness :
    ∃ (M : ℕ → ModuleCat.{0} (ZMod 4)) (f : ∀ i, M i ⟶ M (i + 1)),
      (∀ i, Indecomposable (M i)) ∧ (∀ i, Module.length (ZMod 4) (M i) ≤ 2) ∧
      (∀ i, ¬ IsIso (f i)) ∧ (Functor.ofSequence f).map (homOfLE (by decide : 0 ≤ 2)) ≠ 0 ∧
      (Functor.ofSequence f).map (homOfLE (by decide : 0 ≤ 3)) = 0 := by
  have : IsLocalRing (ZMod (2 ^ 2)) := inferInstance
  let S := TauCeti.residueSequence (ZMod.maximalIdeal_prime_pow_eq_span 2 2)
    (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le 2 le_rfl)
  have hAS : IsAlmostSplitSequence S := TauCeti.isAlmostSplit_zmod 2
  have := hAS.shortExact.mono_f; have := hAS.shortExact.epi_g
  let R₀ : ModuleCat.{0} (ZMod 4) := S.X₂.obj; let K₀ : ModuleCat.{0} (ZMod 4) := S.X₁.obj
  let fR : K₀ ⟶ R₀ := S.f.hom; let gK : R₀ ⟶ K₀ := S.g.hom
  have : IsSimpleModule (ZMod 4) K₀ :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal _))
  have hK_len : Module.length (ZMod 4) K₀ = 1 := Module.length_eq_one (ZMod 4) K₀
  have hR_len : Module.length (ZMod 4) R₀ = 2 := by
    rw [Module.length_eq_add_of_exact fR.hom gK.hom
      ((ModuleCat.mono_iff_injective fR).mp ((forget₂ _ _).map_mono S.f))
      ((ModuleCat.epi_iff_surjective gK).mp ((forget₂ _ _).map_epi S.g))
      (TauCeti.exact_residueMul _ _), hK_len]; norm_num
  have hR_loc : IsLocalRing (End R₀) := (show ZMod 4 ≃+* End R₀ from
    { toFun := fun a ↦ End.of (ModuleCat.ofHom (LinearMap.mulLeft (ZMod 4) a))
      invFun := fun φ ↦ φ.asHom.hom 1, left_inv := fun a ↦ mul_one a
      right_inv := fun _ ↦ End.ext (ModuleCat.hom_ext (LinearMap.ext_ring (mul_one _)))
      map_mul' := fun _ _ ↦ End.ext (ModuleCat.hom_ext (LinearMap.ext_ring (by dsimp; ring)))
      map_add' := fun _ _ ↦
        End.ext (ModuleCat.hom_ext (LinearMap.ext_ring (by dsimp; ring))) }).isLocalRing
  let M : ℕ → ModuleCat.{0} (ZMod 4) := fun n ↦ if Even n then R₀ else K₀
  let f : ∀ i, M i ⟶ M (i + 1) := fun i ↦
    if h : Even i then eqToHom (by simp [M, h]) ≫ gK ≫ eqToHom (by simp [M, Nat.even_add_one, h])
    else eqToHom (by simp [M, h]) ≫ fR ≫ eqToHom (by simp [M, Nat.even_add_one, h])
  have hM_ind : ∀ i, Indecomposable (M i) := fun i ↦ by
    dsimp only [M]; split_ifs
    · exact (TauCeti.indecomposable_iff_isLocalRing_end R₀ (isFiniteLength_of_finite _ R₀)).mpr
        hR_loc
    · exact (FGModuleCat.indecomposable_obj_iff S.X₁).mpr hAS.indecomposable_X₁
  have hM_len : ∀ i, Module.length (ZMod 4) (M i) ≤ 2 := fun i ↦ by
    by_cases h : Even i
    · rw [show M i = R₀ from ite_eq_left h, hR_len]
    · rw [show M i = K₀ from ite_eq_right h, hK_len]; decide
  have hnot {X Y : ModuleCat.{0} (ZMod 4)} {φ : X ⟶ Y}
      (h : Module.length (ZMod 4) X ≠ Module.length (ZMod 4) Y) : ¬ IsIso φ :=
    fun _ ↦ h (asIso φ).toLinearEquiv.length_eq
  have hf_not_iso : ∀ i, ¬ IsIso (f i) := fun i ↦ by
    dsimp only [f]; split_ifs
    · exact not_isIso_eqToHom_comp _ _ (hnot (by rw [hR_len, hK_len]; decide))
    · exact not_isIso_eqToHom_comp _ _ (hnot (by rw [hK_len, hR_len]; decide))
  refine ⟨M, f, hM_ind, hM_len, hf_not_iso, ?_,
    haradaSai_radicalPower_nonIsoChain f hM_ind hM_len hf_not_iso (by decide)⟩
  intro hzero
  have h2 : (Functor.ofSequence f).map (homOfLE (by decide : 0 ≤ 2)) = f 0 ≫ f 1 := by
    rw [show homOfLE (by decide : 0 ≤ 2) = homOfLE (Nat.le_add_right 0 1) ≫
        homOfLE (Nat.le_add_right 1 1) from rfl, Functor.map_comp,
      Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]; rfl
  rw [h2] at hzero; change f 0 ≫ f 1 = 0 at hzero
  simp only [f, dite_eq_left Even.zero, dite_eq_right Nat.not_even_one] at hzero
  have hgf0 : gK ≫ fR = 0 := by simpa [Category.assoc] using congrArg (fun t : M 0 ⟶ M 2 ↦
    eqToHom (ite_eq_left Even.zero).symm ≫ t ≫ eqToHom (ite_eq_left (by decide : Even 2))) hzero
  exact absurd ((TauCeti.residueMul_one _ _ : (gK ≫ fR) (1 : ZMod 4) = 2).symm.trans
    (by change (gK ≫ fR) (1 : ZMod 4) = 0; rw [hgf0]; rfl)) (by decide : (2 : ZMod 4) ≠ 0)

/-- **Positive, negative, and separation witnesses over `ZMod 4`**: `S.f`/`S.g` are minimal
almost split, `S.f ≫ biprod.inl` and `biprod.fst ≫ S.g` separate almost-split from minimal,
and the split biproduct sequence on `S.X₁` is exact yet not almost split. -/
theorem zmod4_minimal_and_almostSplit_separation_witness :
    let S := TauCeti.residueSequence (ZMod.maximalIdeal_prime_pow_eq_span 2 2)
      (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le 2 le_rfl)
    let f' : S.X₁ ⟶ S.X₂ ⊞ S.X₁ := S.f ≫ biprod.inl
    let g' : S.X₂ ⊞ S.X₃ ⟶ S.X₃ := biprod.fst ≫ S.g
    let S_split := ShortComplex.mk (biprod.inl : S.X₁ ⟶ S.X₁ ⊞ S.X₁) biprod.snd biprod.inl_snd
    IsLeftMinimal S.f ∧ IsMinimalLeftAlmostSplit S.f ∧ IsRightMinimal S.g ∧
      IsMinimalRightAlmostSplit S.g ∧
      (IsLeftAlmostSplit f' ∧ ¬ IsLeftMinimal f' ∧ ¬ IsMinimalLeftAlmostSplit f') ∧
      (IsRightAlmostSplit g' ∧ ¬ IsRightMinimal g' ∧ ¬ IsMinimalRightAlmostSplit g') ∧
      (S_split.ShortExact ∧ ¬ IsAlmostSplitSequence S_split) := by
  let S := TauCeti.residueSequence (ZMod.maximalIdeal_prime_pow_eq_span 2 2)
    (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le 2 le_rfl)
  have hAS : IsAlmostSplitSequence S := TauCeti.isAlmostSplit_zmod 2
  have hml := hAS.isMinimalLeftAlmostSplit_f; have hmr := hAS.isMinimalRightAlmostSplit_g
  have hf'_las : IsLeftAlmostSplit (S.f ≫ biprod.inl : S.X₁ ⟶ S.X₂ ⊞ S.X₁) :=
    isLeftAlmostSplit_iff.mpr
      ⟨fun ⟨⟨r⟩⟩ ↦ hml.not_isSplitMono
        ⟨⟨⟨biprod.inl ≫ r.retraction, by rw [← Category.assoc]; exact r.id⟩⟩⟩,
        fun Z h nh ↦ let ⟨u, hu⟩ := hml.factors Z h nh; ⟨biprod.fst ≫ u, by simpa using hu⟩⟩
  have hf'_nmin : ¬ IsLeftMinimal (S.f ≫ biprod.inl : S.X₁ ⟶ S.X₂ ⊞ S.X₁) := fun hm ↦ by
    have _ : IsIso (biprod.fst ≫ biprod.inl : S.X₂ ⊞ S.X₁ ⟶ S.X₂ ⊞ S.X₁) := hm _ (by simp)
    have h0 : (biprod.inr : S.X₁ ⟶ S.X₂ ⊞ S.X₁) = 0 :=
      (cancel_mono (biprod.fst ≫ biprod.inl : S.X₂ ⊞ S.X₁ ⟶ S.X₂ ⊞ S.X₁)).mp (by simp)
    exact hAS.indecomposable_X₁.1 ((IsZero.iff_id_eq_zero S.X₁).mpr
      (by simpa [h0] using (biprod.inr_snd (X := S.X₂) (Y := S.X₁)).symm))
  have hg'_ras : IsRightAlmostSplit (biprod.fst ≫ S.g : S.X₂ ⊞ S.X₃ ⟶ S.X₃) :=
    isRightAlmostSplit_iff.mpr
      ⟨fun ⟨⟨s⟩⟩ ↦ hmr.not_isSplitEpi ⟨⟨⟨s.section_ ≫ biprod.fst, by simp⟩⟩⟩,
        fun Z h nh ↦ let ⟨u, hu⟩ := hmr.factors Z h nh; ⟨u ≫ biprod.inl, by simpa using hu⟩⟩
  have hg'_nmin : ¬ IsRightMinimal (biprod.fst ≫ S.g : S.X₂ ⊞ S.X₃ ⟶ S.X₃) := fun hm ↦ by
    have _ : IsIso (biprod.fst ≫ biprod.inl : S.X₂ ⊞ S.X₃ ⟶ S.X₂ ⊞ S.X₃) := hm _ (by simp)
    have h0 : (biprod.snd : S.X₂ ⊞ S.X₃ ⟶ S.X₃) = 0 :=
      (cancel_epi (biprod.fst ≫ biprod.inl : S.X₂ ⊞ S.X₃ ⟶ S.X₂ ⊞ S.X₃)).mp (by simp)
    exact hAS.indecomposable_X₃.1 ((IsZero.iff_id_eq_zero S.X₃).mpr
      (by simpa [h0] using (biprod.inr_snd (X := S.X₂) (Y := S.X₃)).symm))
  exact ⟨hml.1, hml, hmr.1, hmr, ⟨hf'_las, hf'_nmin, fun h ↦ hf'_nmin h.1⟩,
    ⟨hg'_ras, hg'_nmin, fun h ↦ hg'_nmin h.1⟩,
    ⟨(ShortComplex.Splitting.ofHasBinaryBiproduct S.X₁ S.X₁).shortExact,
      fun h ↦ h.not_split.elim (ShortComplex.Splitting.ofHasBinaryBiproduct S.X₁ S.X₁)⟩⟩
end Witnesses
end RepresentationTheory.FrobeniusAlmostSplit
