/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization

import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.Data.ZMod.Basic

/-!
# Generated Serre Subcategories and Gabriel's Characterization of Serre Quotients

This module develops the Galois closure operator generating the smallest Serre subcategory
containing an arbitrary object property in an abelian category, together with Gabriel's universal
exact-functor characterization of Serre quotient localizations, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Generated Serre subcategory (`PaperLib.CategoryTheory.ObjectProperty.serreClosure`)**:
   In any abelian category `A`, Serre classes (`ObjectProperty.IsSerreClass`) are closed under
   binary and arbitrary infima (`instIsSerreClassInf`, `instIsSerreClassIInf`). For any
   `P : ObjectProperty A`, `P.serreClosure` is the infimum of all Serre classes containing `P`. It
   is itself a Serre class (`instIsSerreClassSerreClosure`) and forms an idempotent closure
   operator satisfying `P.serreClosure ≤ Q ↔ P ≤ Q` for every Serre class `Q`. In particular, for
   any exact functor `G : A ⥤ B` into an abelian category `B`,
   `P.serreClosure ≤ G.kernel ↔ P ≤ G.kernel` and
   `P.serreClosure.isoModSerre.IsInvertedBy G ↔ P ≤ G.kernel`.
2. **Gabriel's characterization of Serre quotients**
   (`isLocalization_isoModSerre_iff_forall_isExactQuotientFor`):
   For an exact functor `F : A ⥤ A'` between abelian categories and a Serre class
   `C : ObjectProperty A`,
   `PaperLib.CategoryTheory.ExactFunctor.precomp F B : (A' ⥤ₑ B) ⥤ (A ⥤ₑ B)` denotes precomposition
   with `F`, and `IsExactQuotientFor C F B` asserts that `precomp F B` is full and faithful with
   essential image `{G : A ⥤ₑ B | C ≤ G.obj.kernel}`. We prove that:
   - if `F.IsLocalization C.isoModSerre`, then `IsExactQuotientFor C F B` holds for every abelian
     category `B` in an arbitrary universe (`isExactQuotientFor_of_isLocalization`);
   - conversely, `IsExactQuotientFor C F A'` and
     `IsExactQuotientFor C F C.isoModSerre.Localization` alone imply
     `F.IsLocalization C.isoModSerre` (`isLocalization_isoModSerre_of_isExactQuotientFor`);
   - consequently, `F.IsLocalization C.isoModSerre` is equivalent both to
     `∀ (B : Type (max w u₁ v₁ u₂ v₂)) [SmallCategory B] [Abelian B], IsExactQuotientFor C F B`
     and to `∃ E : C.isoModSerre.Localization ≌ A', Nonempty (C.isoModSerre.Q ⋙ E.functor ≅ F)`.
3. **Abelian-group separation witnesses (`AddCommGrpCat.{0}`)**:
   For `isoZMod2 : ObjectProperty AddCommGrpCat.{0}` given by `X ↦ Nonempty (X ≅ ZMod 2)`, the
   extension `0 ⟶ ZMod 2 ⟶ ZMod 4 ⟶ ZMod 2 ⟶ 0` places `ZMod 4` in `serreClosure isoZMod2` while
   `¬ isoZMod2 (AddCommGrpCat.of (ZMod 4))`, whereas comparison with the Serre class
   `PaperLib.AddCommGrpCat.isFiniteObj` of finite abelian groups shows `¬ serreClosure isoZMod2 ℤ`,
   witnessing both strict inclusions `isoZMod2 < serreClosure isoZMod2 < ⊤` and
   `IsZero < serreClosure isoZMod2 < ⊤`.

## Main definitions

* `PaperLib.CategoryTheory.ObjectProperty.instIsSerreClassInf`,
  `PaperLib.CategoryTheory.ObjectProperty.instIsSerreClassIInf`,
  `PaperLib.CategoryTheory.ObjectProperty.serreClosure`,
  `PaperLib.CategoryTheory.ObjectProperty.instIsSerreClassSerreClosure`:
  infimum stability of Serre classes and the generated Serre subcategory `serreClosure P`.
* `PaperLib.CategoryTheory.ExactFunctor.precomp`,
  `PaperLib.CategoryTheory.ExactFunctor.postcomp`,
  `PaperLib.CategoryTheory.ExactFunctor.postcompEquiv`:
  precomposition and postcomposition functors on bundled exact functors `⥤ₑ` and equivalence
  transfer.
* `PaperLib.CategoryTheory.ObjectProperty.IsExactQuotientFor`,
  `PaperLib.CategoryTheory.ObjectProperty.IsExactQuotientFor.fullyFaithful`:
  Gabriel's universal exact-quotient property.
* `PaperLib.AddCommGrpCat.isFiniteObj`, `PaperLib.AddCommGrpCat.instIsSerreClassIsFiniteObj`,
  `PaperLib.CategoryTheory.ObjectProperty.isoZMod2`:
  Serre class of finite abelian groups and the isomorphism class of `ℤ/2ℤ`.

## Main results

* `PaperLib.CategoryTheory.ObjectProperty.serreClosure_le_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.serreClosure_le_kernel_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.isoModSerre_serreClosure_isInvertedBy_iff`:
  Galois property, exact-kernel characterization, and `isoModSerre`-inversion characterization of
  `serreClosure`.
* `PaperLib.CategoryTheory.ObjectProperty.isExactQuotientFor_iff_of_equivalence`,
  `PaperLib.CategoryTheory.ObjectProperty.isExactQuotientFor_of_isLocalization`,
  `PaperLib.CategoryTheory.ObjectProperty.isLocalization_isoModSerre_of_isExactQuotientFor`,
  `PaperLib.CategoryTheory.ObjectProperty.isLocalization_isoModSerre_iff_forall_isExactQuotientFor`,
  `PaperLib.CategoryTheory.ObjectProperty.isLocalization_isoModSerre_iff_exists_equivalence`,
  `PaperLib.CategoryTheory.ObjectProperty.tfae_isLocalization_isoModSerre`:
  Gabriel's universal characterization of Serre quotient functors, together with the
  `serreClosure` essential-image criterion
  (`essImage_precomp_iff_le_kernel_of_isLocalization_serreClosure`).
* `PaperLib.CategoryTheory.ObjectProperty.serreClosure_isoZMod2_zmod4`,
  `PaperLib.CategoryTheory.ObjectProperty.not_isoZMod2_zmod4`,
  `PaperLib.CategoryTheory.ObjectProperty.isoZMod2_lt_serreClosure`,
  `PaperLib.CategoryTheory.ObjectProperty.isZero_lt_serreClosure_isoZMod2`,
  `PaperLib.CategoryTheory.ObjectProperty.not_serreClosure_isoZMod2_int`,
  `PaperLib.CategoryTheory.ObjectProperty.serreClosure_isoZMod2_lt_top`:
  concrete non-vacuity and strict lattice separation witnesses in `AddCommGrpCat.{0}`.

## References

* P. Gabriel, *Des catégories abéliennes*, Bull. Soc. Math. France **90** (1962), 323–448,
  Chapitre III, §1, doi:10.24033/bsmf.1583.
* N. Popescu, *Abelian Categories with Applications to Rings and Modules*, London Mathematical
  Society Monographs, no. 3, Academic Press, London–New York, 1973.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften **332**, Springer-Verlag, Berlin, 2006, doi:10.1007/3-540-27950-4.
* H. Krause, *Homological Theory of Representations*, Cambridge Studies in Advanced Mathematics
  **195**, Cambridge University Press, 2021, doi:10.1017/9781108979108.

## Tags

abelian category, Serre subcategory, Serre quotient, localization, exact functor, Gabriel
-/

public section

universe u w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace PaperLib

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.Functor
open _root_.CategoryTheory.Limits
open ZeroObject
open _root_.CategoryTheory.ObjectProperty

namespace CategoryTheory

/-! ### Generated Serre Subcategory (`serreClosure`) -/

namespace ObjectProperty

section SerreClosure

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

/-- The binary infimum `P ⊓ Q` of two Serre classes in an abelian category is a Serre class. -/
scoped instance instIsSerreClassInf (P Q : ObjectProperty A) [P.IsSerreClass] [Q.IsSerreClass] :
    (P ⊓ Q).IsSerreClass where
  prop_of_mono f _ h := ⟨P.prop_of_mono f h.1, Q.prop_of_mono f h.2⟩
  prop_of_epi f _ h := ⟨P.prop_of_epi f h.1, Q.prop_of_epi f h.2⟩
  prop_X₂_of_shortExact hS h₁ h₃ :=
    ⟨P.prop_X₂_of_shortExact hS h₁.1 h₃.1, Q.prop_X₂_of_shortExact hS h₁.2 h₃.2⟩

/-- Any indexed infimum `⨅ i, P i` of Serre classes in an abelian category is a Serre class. -/
scoped instance instIsSerreClassIInf {ι : Sort*} (P : ι → ObjectProperty A)
    [∀ i, (P i).IsSerreClass] : (⨅ i, P i).IsSerreClass where
  exists_zero :=
    ⟨0, isZero_zero A, by
      simp only [iInf_apply, iInf_Prop_eq]
      exact fun i ↦ (P i).prop_zero⟩
  prop_of_mono f _ hY := by
    simp only [iInf_apply, iInf_Prop_eq] at hY ⊢
    exact fun i ↦ (P i).prop_of_mono f (hY i)
  prop_of_epi f _ hX := by
    simp only [iInf_apply, iInf_Prop_eq] at hX ⊢
    exact fun i ↦ (P i).prop_of_epi f (hX i)
  prop_X₂_of_shortExact hS h₁ h₃ := by
    simp only [iInf_apply, iInf_Prop_eq] at h₁ h₃ ⊢
    exact fun i ↦ (P i).prop_X₂_of_shortExact hS (h₁ i) (h₃ i)

/-- The Serre subcategory `serreClosure P` generated by an object property `P` in an abelian
category `A`, defined as the infimum of all Serre classes containing `P`. -/
@[expose] def serreClosure (P : ObjectProperty A) : ObjectProperty A :=
  sInf {Q : ObjectProperty A | P ≤ Q ∧ Q.IsSerreClass}

/-- Definitional unfolding of `PaperLib.CategoryTheory.ObjectProperty.serreClosure`. -/
theorem serreClosure_def (P : ObjectProperty A) :
    serreClosure P = sInf {Q : ObjectProperty A | P ≤ Q ∧ Q.IsSerreClass} :=
  rfl

/-- An object `X : A` belongs to `serreClosure P` if and only if `Q X` holds for every Serre class
`Q : ObjectProperty A` containing `P`. -/
theorem prop_serreClosure_iff (P : ObjectProperty A) (X : A) :
    serreClosure P X ↔ ∀ Q : ObjectProperty A, P ≤ Q → Q.IsSerreClass → Q X := by
  simp only [serreClosure_def, sInf_apply, iInf_Prop_eq, Subtype.forall]
  exact ⟨fun h Q hPQ hQ ↦ h Q ⟨hPQ, hQ⟩, fun h Q ⟨hPQ, hQ⟩ ↦ h Q hPQ hQ⟩

/-- For any `P : ObjectProperty A` in an abelian category `A`, `serreClosure P` is a Serre
class. -/
instance instIsSerreClassSerreClosure (P : ObjectProperty A) : (serreClosure P).IsSerreClass := by
  rw [serreClosure_def, sInf_eq_iInf']
  have (Q : {Q : ObjectProperty A | P ≤ Q ∧ Q.IsSerreClass}) : Q.1.IsSerreClass := Q.2.2
  infer_instance

/-- Every object property `P` is contained in the Serre class `serreClosure P` it generates. -/
theorem le_serreClosure (P : ObjectProperty A) : P ≤ serreClosure P :=
  le_sInf fun _ hQ ↦ hQ.1

/-- Every zero object belongs to `serreClosure P`. -/
theorem isZero_le_serreClosure (P : ObjectProperty A) : IsZero ≤ serreClosure P :=
  fun _ hX ↦ (serreClosure P).prop_of_isZero hX

/-- Least-Serre-class property: if `Q` is a Serre class with `P ≤ Q`, then `serreClosure P ≤ Q`. -/
theorem serreClosure_le {P Q : ObjectProperty A} [hQ : Q.IsSerreClass] (h : P ≤ Q) :
    serreClosure P ≤ Q :=
  sInf_le ⟨h, hQ⟩

/-- Galois universal property of `serreClosure`: for any Serre class `Q`,
`serreClosure P ≤ Q` holds if and only if `P ≤ Q`. -/
@[simp, grind =]
theorem serreClosure_le_iff {P Q : ObjectProperty A} [Q.IsSerreClass] :
    serreClosure P ≤ Q ↔ P ≤ Q :=
  ⟨(le_serreClosure P).trans, serreClosure_le⟩

/-- Monotonicity of `PaperLib.CategoryTheory.ObjectProperty.serreClosure`. -/
theorem serreClosure_mono {P Q : ObjectProperty A} (h : P ≤ Q) :
    serreClosure P ≤ serreClosure Q :=
  serreClosure_le (h.trans (le_serreClosure Q))

/-- A Serre class equals its own Serre closure. -/
@[simp]
theorem serreClosure_eq_self (P : ObjectProperty A) [P.IsSerreClass] :
    serreClosure P = P :=
  le_antisymm (serreClosure_le le_rfl) (le_serreClosure P)

/-- Idempotence of `PaperLib.CategoryTheory.ObjectProperty.serreClosure`. -/
theorem serreClosure_idem (P : ObjectProperty A) :
    serreClosure (serreClosure P) = serreClosure P :=
  serreClosure_eq_self (serreClosure P)

/-- The Serre subcategory generated by `⊥` consists precisely of the zero objects `IsZero`. -/
@[simp]
theorem serreClosure_bot : serreClosure (⊥ : ObjectProperty A) = IsZero :=
  le_antisymm (serreClosure_le bot_le) (isZero_le_serreClosure ⊥)

/-- The Serre subcategory generated by `⊤` is `⊤`. -/
theorem serreClosure_top : serreClosure (⊤ : ObjectProperty A) = ⊤ :=
  serreClosure_eq_self ⊤

/-- The Serre subcategory generated by `IsZero` is `IsZero`. -/
theorem serreClosure_isZero : serreClosure (IsZero (C := A)) = IsZero :=
  serreClosure_eq_self IsZero

/-- Generating a Serre subcategory absorbs `ObjectProperty.isoClosure`. -/
@[simp]
theorem serreClosure_isoClosure (P : ObjectProperty A) :
    serreClosure P.isoClosure = serreClosure P :=
  le_antisymm (serreClosure_le ((P.isoClosure_le_iff (serreClosure P)).mpr (le_serreClosure P)))
    (serreClosure_mono P.le_isoClosure)

/-- Binary join absorption for `PaperLib.CategoryTheory.ObjectProperty.serreClosure`. -/
theorem serreClosure_sup (P Q : ObjectProperty A) :
    serreClosure (P ⊔ Q) = serreClosure (serreClosure P ⊔ serreClosure Q) :=
  le_antisymm
    (serreClosure_mono (sup_le_sup (le_serreClosure P) (le_serreClosure Q)))
    (serreClosure_le (sup_le (serreClosure_mono le_sup_left) (serreClosure_mono le_sup_right)))

/-- Indexed supremum absorption for `PaperLib.CategoryTheory.ObjectProperty.serreClosure`. -/
theorem serreClosure_iSup {ι : Sort*} (P : ι → ObjectProperty A) :
    serreClosure (⨆ i, P i) = serreClosure (⨆ i, serreClosure (P i)) :=
  le_antisymm
    (serreClosure_mono (iSup_mono fun i ↦ le_serreClosure (P i)))
    (serreClosure_le (iSup_le fun i ↦ serreClosure_mono (le_iSup P i)))

/-- An exact functor `G : A ⥤ B` into an abelian category `B` annihilates `serreClosure P` if and
only if it annihilates `P`. -/
@[grind =]
theorem serreClosure_le_kernel_iff {B : Type u₂} [Category.{v₂} B] [Abelian B]
    (P : ObjectProperty A) (G : A ⥤ B) [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    serreClosure P ≤ G.kernel ↔ P ≤ G.kernel :=
  serreClosure_le_iff

/-- An exact functor `G : A ⥤ B` into an abelian category `B` inverts
`(serreClosure P).isoModSerre` if and only if `G` annihilates `P` (`P ≤ G.kernel`). -/
theorem isoModSerre_serreClosure_isInvertedBy_iff {B : Type u₂} [Category.{v₂} B] [Abelian B]
    (P : ObjectProperty A) (G : A ⥤ B) [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (serreClosure P).isoModSerre.IsInvertedBy G ↔ P ≤ G.kernel :=
  ((serreClosure P).isoModSerre_isInvertedBy_iff G).trans serreClosure_le_iff

end SerreClosure

end ObjectProperty

/-! ### Exact-Functor Precomposition, Postcomposition, and Gabriel's Serre Quotient Theorem -/

namespace ExactFunctor

section PrecompPostcomp

variable {A : Type u₁} [Category.{v₁} A] {A' : Type u₂} [Category.{v₂} A']

/-- Precomposition with a finite-limit- and finite-colimit-preserving functor `F : A ⥤ A'` on
bundled exact functors into `B`, sending `G : A' ⥤ₑ B` to `ExactFunctor.of (F ⋙ G.obj)`. -/
@[expose] def precomp (F : A ⥤ A') [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (B : Type u₃) [Category.{v₃} B] : (A' ⥤ₑ B) ⥤ (A ⥤ₑ B) :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft A A' B).obj F)
    (fun G ↦ ⟨by dsimp; exact comp_preservesFiniteLimits F G.obj,
      by dsimp; exact comp_preservesFiniteColimits F G.obj⟩)

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExactFunctor.precomp`. -/
theorem precomp_def (F : A ⥤ A') [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (B : Type u₃) [Category.{v₃} B] :
    precomp F B = ObjectProperty.lift _
      (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft A A' B).obj F)
      (fun G ↦ ⟨by dsimp; exact comp_preservesFiniteLimits F G.obj,
        by dsimp; exact comp_preservesFiniteColimits F G.obj⟩) :=
  rfl

/-- Object evaluation of `PaperLib.CategoryTheory.ExactFunctor.precomp` as `ExactFunctor.of`. -/
theorem precomp_obj (F : A ⥤ A') [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {B : Type u₃} [Category.{v₃} B] (G : A' ⥤ₑ B) :
    (precomp F B).obj G = ExactFunctor.of (F ⋙ G.obj) :=
  rfl

/-- Underlying functor of `(PaperLib.CategoryTheory.ExactFunctor.precomp F B).obj G`. -/
@[simp, grind =]
theorem precomp_obj_obj (F : A ⥤ A') [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {B : Type u₃} [Category.{v₃} B] (G : A' ⥤ₑ B) :
    ((precomp F B).obj G).obj = F ⋙ G.obj :=
  rfl

/-- Underlying natural transformation of
`(PaperLib.CategoryTheory.ExactFunctor.precomp F B).map α`. -/
@[simp, grind =]
theorem precomp_map_hom (F : A ⥤ A') [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {B : Type u₃} [Category.{v₃} B] {G₁ G₂ : A' ⥤ₑ B} (α : G₁ ⟶ G₂) :
    ((precomp F B).map α).hom = Functor.whiskerLeft F α.hom :=
  rfl

/-- Postcomposition with a finite-limit- and finite-colimit-preserving functor `H : B ⥤ B'` on
bundled exact functors out of `A`, sending `G : A ⥤ₑ B` to `ExactFunctor.of (G.obj ⋙ H)`. -/
@[expose] def postcomp (A : Type u₁) [Category.{v₁} A]
    {B : Type u₃} [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B']
    (H : B ⥤ B') [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    (A ⥤ₑ B) ⥤ (A ⥤ₑ B') :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight A B B').obj H)
    (fun G ↦ ⟨by dsimp; exact comp_preservesFiniteLimits G.obj H,
      by dsimp; exact comp_preservesFiniteColimits G.obj H⟩)

/-- Definitional unfolding of `PaperLib.CategoryTheory.ExactFunctor.postcomp`. -/
theorem postcomp_def (A : Type u₁) [Category.{v₁} A]
    {B : Type u₃} [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B']
    (H : B ⥤ B') [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    postcomp A H = ObjectProperty.lift _
      (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight A B B').obj H)
      (fun G ↦ ⟨by dsimp; exact comp_preservesFiniteLimits G.obj H,
        by dsimp; exact comp_preservesFiniteColimits G.obj H⟩) :=
  rfl

/-- Object evaluation of `PaperLib.CategoryTheory.ExactFunctor.postcomp` as `ExactFunctor.of`. -/
theorem postcomp_obj (A : Type u₁) [Category.{v₁} A]
    {B : Type u₃} [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B']
    (H : B ⥤ B') [PreservesFiniteLimits H] [PreservesFiniteColimits H] (G : A ⥤ₑ B) :
    (postcomp A H).obj G = ExactFunctor.of (G.obj ⋙ H) :=
  rfl

/-- Underlying functor of `(PaperLib.CategoryTheory.ExactFunctor.postcomp A H).obj G`. -/
@[simp, grind =]
theorem postcomp_obj_obj (A : Type u₁) [Category.{v₁} A]
    {B : Type u₃} [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B']
    (H : B ⥤ B') [PreservesFiniteLimits H] [PreservesFiniteColimits H] (G : A ⥤ₑ B) :
    ((postcomp A H).obj G).obj = G.obj ⋙ H :=
  rfl

/-- Underlying natural transformation of
`(PaperLib.CategoryTheory.ExactFunctor.postcomp A H).map α`. -/
@[simp, grind =]
theorem postcomp_map_hom (A : Type u₁) [Category.{v₁} A]
    {B : Type u₃} [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B']
    (H : B ⥤ B') [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {G₁ G₂ : A ⥤ₑ B} (α : G₁ ⟶ G₂) :
    ((postcomp A H).map α).hom = Functor.whiskerRight α.hom H :=
  rfl

/-- An equivalence of target categories `E : B ≌ B'` induces an equivalence of exact-functor
categories `(A ⥤ₑ B) ≌ (A ⥤ₑ B')` via `PaperLib.CategoryTheory.ExactFunctor.postcomp`. -/
@[expose] noncomputable def postcompEquiv (A : Type u₁) [Category.{v₁} A]
    {B : Type u₃} [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B'] (E : B ≌ B') :
    (A ⥤ₑ B) ≌ (A ⥤ₑ B') := by
  have hEquiv : (postcomp A E.functor).IsEquivalence :=
    Functor.IsEquivalence.mk' (postcomp A E.inverse)
      (NatIso.ofComponents
        (fun G ↦ ObjectProperty.isoMk _
          ((Functor.rightUnitor G.obj).symm ≪≫
            isoWhiskerLeft G.obj E.unitIso ≪≫
            (Functor.associator G.obj E.functor E.inverse).symm))
        (fun {G₁ G₂} α ↦ by
          apply ObjectProperty.hom_ext
          ext X
          simp [ObjectProperty.isoMk, ObjectProperty.homMk]))
      (NatIso.ofComponents
        (fun G' ↦ ObjectProperty.isoMk _
          (Functor.associator G'.obj E.inverse E.functor ≪≫
            isoWhiskerLeft G'.obj E.counitIso ≪≫
            Functor.rightUnitor G'.obj))
        (fun {G₁' G₂'} α ↦ by
          apply ObjectProperty.hom_ext
          ext X
          simp [ObjectProperty.isoMk, ObjectProperty.homMk]))
  exact (postcomp A E.functor).asEquivalence

/-- Forward functor of `PaperLib.CategoryTheory.ExactFunctor.postcompEquiv`. -/
@[simp]
theorem postcompEquiv_functor (A : Type u₁) [Category.{v₁} A]
    {B : Type u₃} [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B'] (E : B ≌ B') :
    (postcompEquiv A E).functor = postcomp A E.functor :=
  rfl

end PrecompPostcomp

end ExactFunctor

namespace ObjectProperty

section IsExactQuotientFor

variable {A : Type u₁} [Category.{v₁} A] {A' : Type u₂} [Category.{v₂} A']

/-- Universal exact-annihilation property of `F : A ⥤ A'` with respect to `C : ObjectProperty A`
at target category `B`: precomposition `ExactFunctor.precomp F B : (A' ⥤ₑ B) ⥤ (A ⥤ₑ B)` is full
and faithful, and its essential image consists of those exact functors `G : A ⥤ₑ B` satisfying
`C ≤ G.obj.kernel`. -/
@[expose] def IsExactQuotientFor (C : ObjectProperty A) (F : A ⥤ A')
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (B : Type u₃) [Category.{v₃} B] : Prop :=
  (ExactFunctor.precomp F B).Full ∧ (ExactFunctor.precomp F B).Faithful ∧
    ∀ G : A ⥤ₑ B, (ExactFunctor.precomp F B).essImage G ↔ C ≤ G.obj.kernel

/-- Definitional unfolding of `PaperLib.CategoryTheory.ObjectProperty.IsExactQuotientFor`. -/
theorem isExactQuotientFor_def (C : ObjectProperty A) (F : A ⥤ A')
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (B : Type u₃) [Category.{v₃} B] :
    IsExactQuotientFor C F B =
      ((ExactFunctor.precomp F B).Full ∧ (ExactFunctor.precomp F B).Faithful ∧
        ∀ G : A ⥤ₑ B, (ExactFunctor.precomp F B).essImage G ↔ C ≤ G.obj.kernel) :=
  rfl

/-- Unfolding characterization of `PaperLib.CategoryTheory.ObjectProperty.IsExactQuotientFor`. -/
@[grind =]
theorem isExactQuotientFor_iff (C : ObjectProperty A) (F : A ⥤ A')
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (B : Type u₃) [Category.{v₃} B] :
    IsExactQuotientFor C F B ↔
      (ExactFunctor.precomp F B).Full ∧ (ExactFunctor.precomp F B).Faithful ∧
        ∀ G : A ⥤ₑ B, (ExactFunctor.precomp F B).essImage G ↔ C ≤ G.obj.kernel :=
  Iff.rfl

/-- Fullness projection from `PaperLib.CategoryTheory.ObjectProperty.IsExactQuotientFor`. -/
theorem IsExactQuotientFor.full {C : ObjectProperty A} {F : A ⥤ A'}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {B : Type u₃} [Category.{v₃} B] (h : IsExactQuotientFor C F B) :
    (ExactFunctor.precomp F B).Full :=
  h.1

/-- Faithfulness projection from `PaperLib.CategoryTheory.ObjectProperty.IsExactQuotientFor`. -/
theorem IsExactQuotientFor.faithful {C : ObjectProperty A} {F : A ⥤ A'}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {B : Type u₃} [Category.{v₃} B] (h : IsExactQuotientFor C F B) :
    (ExactFunctor.precomp F B).Faithful :=
  h.2.1

/-- Bundled `FullyFaithful` witness extracted from
`PaperLib.CategoryTheory.ObjectProperty.IsExactQuotientFor`. -/
noncomputable def IsExactQuotientFor.fullyFaithful {C : ObjectProperty A} {F : A ⥤ A'}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {B : Type u₃} [Category.{v₃} B] (h : IsExactQuotientFor C F B) :
    (ExactFunctor.precomp F B).FullyFaithful := by
  have := h.full
  have := h.faithful
  exact Functor.FullyFaithful.ofFullyFaithful _

/-- Essential-image characterization projection from
`PaperLib.CategoryTheory.ObjectProperty.IsExactQuotientFor`. -/
theorem IsExactQuotientFor.essImage_iff {C : ObjectProperty A} {F : A ⥤ A'}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {B : Type u₃} [Category.{v₃} B] (h : IsExactQuotientFor C F B) (G : A ⥤ₑ B) :
    (ExactFunctor.precomp F B).essImage G ↔ C ≤ G.obj.kernel :=
  h.2.2 G

private lemma isZero_equivalence_functor_obj_iff {B : Type u₃} [Category.{v₃} B]
    {B' : Type u₄} [Category.{v₄} B'] (E : B ≌ B') (X : B) :
    IsZero (E.functor.obj X) ↔ IsZero X :=
  ⟨IsZero.of_full_of_faithful_of_isZero E.functor X, fun hX ↦
    IsZero.of_full_of_faithful_of_isZero E.inverse (E.functor.obj X)
      (hX.of_iso (E.unitIso.app X).symm)⟩

private lemma isExactQuotientFor_of_equivalence_imp {C : ObjectProperty A} {F : A ⥤ A'}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {B : Type u₃} [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B']
    (E : B ≌ B') (hB : IsExactQuotientFor C F B) :
    IsExactQuotientFor C F B' := by
  -- Step 1: Conjugate `precomp F B'` with `precomp F B` via postcomposition equivalences.
  have := hB.full
  have := hB.faithful
  let EA := ExactFunctor.postcompEquiv A E
  let EA' := ExactFunctor.postcompEquiv A' E
  let commIso : ExactFunctor.precomp F B ⋙ ExactFunctor.postcomp A E.functor ≅
      ExactFunctor.postcomp A' E.functor ⋙ ExactFunctor.precomp F B' :=
    NatIso.ofComponents
      (fun G ↦ ObjectProperty.isoMk _ (Functor.associator F G.obj E.functor))
      (fun α ↦ by
        apply ObjectProperty.hom_ext
        ext X
        simp [ObjectProperty.isoMk, ObjectProperty.homMk])
  let conjIso : ExactFunctor.precomp F B' ≅
      EA'.inverse ⋙ ExactFunctor.precomp F B ⋙ EA.functor :=
    (Functor.leftUnitor _).symm ≪≫
      isoWhiskerRight EA'.counitIso.symm (ExactFunctor.precomp F B') ≪≫
      Functor.associator EA'.inverse EA'.functor (ExactFunctor.precomp F B') ≪≫
      isoWhiskerLeft EA'.inverse commIso.symm
  -- Step 2: Transfer fullness, faithfulness, and the essential-image kernel condition along `E`.
  refine ⟨Functor.Full.of_iso conjIso.symm, Functor.Faithful.of_iso conjIso.symm, fun G' ↦ ?_⟩
  have hEss : (ExactFunctor.precomp F B').essImage G' ↔
      (ExactFunctor.precomp F B).essImage ((ExactFunctor.postcomp A E.inverse).obj G') := by
    constructor
    · rintro ⟨H', ⟨eH'⟩⟩
      refine ⟨(ExactFunctor.postcomp A' E.inverse).obj H', ⟨?_⟩⟩
      exact ObjectProperty.isoMk _
        ((Functor.associator F H'.obj E.inverse).symm ≪≫
          isoWhiskerRight ((ExactFunctor.forget A B').mapIso eH') E.inverse)
    · rintro ⟨H, ⟨eH⟩⟩
      refine ⟨(ExactFunctor.postcomp A' E.functor).obj H, ⟨?_⟩⟩
      exact ObjectProperty.isoMk _
        ((Functor.associator F H.obj E.functor).symm ≪≫
          isoWhiskerRight ((ExactFunctor.forget A B).mapIso eH) E.functor ≪≫
          Functor.associator G'.obj E.inverse E.functor ≪≫
          isoWhiskerLeft G'.obj E.counitIso ≪≫
          Functor.rightUnitor G'.obj)
  have hKer : C ≤ (((ExactFunctor.postcomp A E.inverse).obj G').obj).kernel ↔
      C ≤ G'.obj.kernel := by
    refine forall_congr' fun X ↦ imp_congr_right fun _ ↦ ?_
    exact isZero_equivalence_functor_obj_iff E.symm (G'.obj.obj X)
  exact hEss.trans ((hB.essImage_iff _).trans hKer)

/-- Invariance of `PaperLib.CategoryTheory.ObjectProperty.IsExactQuotientFor` under categorical
equivalence of the target category `B ≌ B'`. -/
theorem isExactQuotientFor_iff_of_equivalence (C : ObjectProperty A) (F : A ⥤ A')
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {B : Type u₃} [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B'] (E : B ≌ B') :
    IsExactQuotientFor C F B ↔ IsExactQuotientFor C F B' :=
  ⟨isExactQuotientFor_of_equivalence_imp E, isExactQuotientFor_of_equivalence_imp E.symm⟩

end IsExactQuotientFor

section GabrielQuotient

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {A' : Type u₂} [Category.{v₂} A'] [Abelian A']

/-- **Gabriel's Serre quotient theorem, forward direction.** If `F : A ⥤ A'` is an exact functor
between abelian categories satisfying `F.IsLocalization C.isoModSerre` for a Serre class
`C : ObjectProperty A`, then `IsExactQuotientFor C F B` holds for every abelian category `B` (in
any universe). -/
theorem isExactQuotientFor_of_isLocalization (C : ObjectProperty A) [C.IsSerreClass]
    (F : A ⥤ A') [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.IsLocalization C.isoModSerre]
    (B : Type u₃) [Category.{v₃} B] [Abelian B] :
    IsExactQuotientFor C F B := by
  have : F.Additive := F.additive_of_preserves_binary_products
  have hEq : ExactFunctor.precomp F B = SerreClassLocalization.whiskeringLeft F C B := rfl
  refine ⟨?_, ?_, fun G ↦ ?_⟩
  · rw [hEq]; infer_instance
  · rw [hEq]; infer_instance
  · rw [hEq]
    exact (iff_of_eq (congrFun (SerreClassLocalization.essImage_whiskeringLeft F C B) G)).trans
      (C.isoModSerre_isInvertedBy_iff G.obj)

/-- Universal factorization criterion for localizations at a generated Serre subcategory
`serreClosure P`: an exact functor `G : A ⥤ₑ B` into an abelian category `B` lies in the essential
image of `ExactFunctor.precomp F B` if and only if `P ≤ G.obj.kernel`. -/
theorem essImage_precomp_iff_le_kernel_of_isLocalization_serreClosure
    (P : ObjectProperty A) (F : A ⥤ A') [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.IsLocalization (serreClosure P).isoModSerre]
    {B : Type u₃} [Category.{v₃} B] [Abelian B] (G : A ⥤ₑ B) :
    (ExactFunctor.precomp F B).essImage G ↔ P ≤ G.obj.kernel :=
  ((isExactQuotientFor_of_isLocalization (serreClosure P) F B).essImage_iff G).trans
    serreClosure_le_iff

/-- **Gabriel's Serre quotient theorem, two-target converse (Gabriel 1962, III.1).** Let
`F : A ⥤ A'` be an exact functor between abelian categories and `C : ObjectProperty A` a Serre
class. If `IsExactQuotientFor C F A'` and `IsExactQuotientFor C F C.isoModSerre.Localization` hold,
then `F.IsLocalization C.isoModSerre`. -/
theorem isLocalization_isoModSerre_of_isExactQuotientFor
    (C : ObjectProperty A) [C.IsSerreClass]
    (F : A ⥤ A') [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hA' : IsExactQuotientFor C F A')
    (hLoc : IsExactQuotientFor C F C.isoModSerre.Localization) :
    F.IsLocalization C.isoModSerre := by
  -- Step 1: Factor `F` through the canonical quotient `Q : A ⥤ C.isoModSerre.Localization`.
  have hF_ess : (ExactFunctor.precomp F A').essImage (ExactFunctor.of F) :=
    ⟨ExactFunctor.of (𝟭 A'), ⟨ObjectProperty.isoMk _ (Functor.rightUnitor F)⟩⟩
  have hCF : C ≤ F.kernel := (hA'.essImage_iff (ExactFunctor.of F)).mp hF_ess
  have hF_inv : C.isoModSerre.IsInvertedBy F := (C.isoModSerre_isInvertedBy_iff F).mpr hCF
  let Q := C.isoModSerre.Q
  let _instAbelian : Abelian C.isoModSerre.Localization := SerreClassLocalization.abelian Q C
  have : PreservesFiniteLimits Q := SerreClassLocalization.preservesFiniteLimits Q C
  have : PreservesFiniteColimits Q := SerreClassLocalization.preservesFiniteColimits Q C
  let G : C.isoModSerre.Localization ⥤ A' := Localization.lift F hF_inv Q
  let eG : Q ⋙ G ≅ F := Localization.fac F hF_inv Q
  have hG_exact : exactFunctor C.isoModSerre.Localization A' G :=
    (SerreClassLocalization.exactFunctor_comp_iff Q C G).mp
      ((exactFunctor A A').prop_of_iso eG.symm (ExactFunctor.of F).property)
  have : PreservesFiniteLimits G := hG_exact.1
  have : PreservesFiniteColimits G := hG_exact.2
  -- Step 2: Factor `Q` through `F` via `hLoc` and invert `G` via full faithfulness of `Q^*`/`F^*`.
  have hCQ : C ≤ Q.kernel := fun X hX ↦ (SerreClassLocalization.isZero_obj_iff Q C X).mpr hX
  obtain ⟨H, ⟨eHₑ⟩⟩ := (hLoc.essImage_iff (ExactFunctor.of Q)).mpr hCQ
  let eH : F ⋙ H.obj ≅ Q := (ExactFunctor.forget A C.isoModSerre.Localization).mapIso eHₑ
  let η₁ : G ⋙ H.obj ≅ 𝟭 C.isoModSerre.Localization :=
    (Localization.fullyFaithfulWhiskeringLeft Q C.isoModSerre
      C.isoModSerre.Localization).preimageIso
      ((Functor.associator Q G H.obj).symm ≪≫
        isoWhiskerRight eG H.obj ≪≫
        eH ≪≫
        (Functor.rightUnitor Q).symm)
  let η₂ₑ : ExactFunctor.of (H.obj ⋙ G) ≅ ExactFunctor.of (𝟭 A') :=
    hA'.fullyFaithful.preimageIso
      (ObjectProperty.isoMk _
        ((Functor.associator F H.obj G).symm ≪≫
          isoWhiskerRight eH G ≪≫
          eG ≪≫
          (Functor.rightUnitor F).symm))
  let η₂ : H.obj ⋙ G ≅ 𝟭 A' := (ExactFunctor.forget A' A').mapIso η₂ₑ
  have : G.IsEquivalence := Functor.IsEquivalence.mk' H.obj η₁.symm η₂
  exact Functor.IsLocalization.of_equivalence_target Q C.isoModSerre F G.asEquivalence eG

/-- **Gabriel's characterization of Serre quotients (Gabriel 1962, III.1).** An exact functor
`F : A ⥤ A'` between abelian categories is a localization for `C.isoModSerre` if and only if
`IsExactQuotientFor C F B` holds for every small abelian category `B` in universe
`max w u₁ v₁ u₂ v₂`. -/
theorem isLocalization_isoModSerre_iff_forall_isExactQuotientFor
    (C : ObjectProperty A) [C.IsSerreClass]
    (F : A ⥤ A') [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.IsLocalization C.isoModSerre ↔
      ∀ (B : Type (max w u₁ v₁ u₂ v₂)) [SmallCategory B] [Abelian B],
        IsExactQuotientFor C F B := by
  refine ⟨fun _ B _ _ ↦ isExactQuotientFor_of_isLocalization C F B, fun h ↦ ?_⟩
  have hA' : IsExactQuotientFor C F A' :=
    (isExactQuotientFor_iff_of_equivalence C F
      (AsSmall.equiv (C := A') : A' ≌ AsSmall.{max w u₁ v₁} A')).mpr
      (h (AsSmall.{max w u₁ v₁} A'))
  have hLoc : IsExactQuotientFor C F C.isoModSerre.Localization := by
    let _instAbelian : Abelian C.isoModSerre.Localization :=
      SerreClassLocalization.abelian C.isoModSerre.Q C
    exact (isExactQuotientFor_iff_of_equivalence C F
      (AsSmall.equiv (C := C.isoModSerre.Localization) :
        C.isoModSerre.Localization ≌
          AsSmall.{max w u₂ v₂} C.isoModSerre.Localization)).mpr
      (h (AsSmall.{max w u₂ v₂} C.isoModSerre.Localization))
  exact isLocalization_isoModSerre_of_isExactQuotientFor C F hA' hLoc

end GabrielQuotient

section LocalizationEquivalence

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {A' : Type u₂} [Category.{v₂} A']

/-- Characterization of `F.IsLocalization C.isoModSerre` by existence of a categorical equivalence
`E : C.isoModSerre.Localization ≌ A'` compatible with the canonical quotient functor
`C.isoModSerre.Q`. -/
theorem isLocalization_isoModSerre_iff_exists_equivalence
    (C : ObjectProperty A) [C.IsSerreClass] (F : A ⥤ A') :
    F.IsLocalization C.isoModSerre ↔
      ∃ E : C.isoModSerre.Localization ≌ A', Nonempty (C.isoModSerre.Q ⋙ E.functor ≅ F) :=
  ⟨fun _ ↦ ⟨Localization.equivalenceFromModel F C.isoModSerre,
    ⟨Localization.qCompEquivalenceFromModelFunctorIso F C.isoModSerre⟩⟩,
    fun ⟨E, ⟨e⟩⟩ ↦ Functor.IsLocalization.of_equivalence_target
      C.isoModSerre.Q C.isoModSerre F E e⟩

end LocalizationEquivalence

section GabrielQuotientTFAE

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {A' : Type u₂} [Category.{v₂} A'] [Abelian A']

/-- Four-way `List.TFAE` summary of Gabriel's Serre quotient theorem for an exact functor
`F : A ⥤ A'` between abelian categories and a Serre class `C : ObjectProperty A`. -/
theorem tfae_isLocalization_isoModSerre
    (C : ObjectProperty A) [C.IsSerreClass]
    (F : A ⥤ A') [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    List.TFAE
      [F.IsLocalization C.isoModSerre,
        ∃ E : C.isoModSerre.Localization ≌ A', Nonempty (C.isoModSerre.Q ⋙ E.functor ≅ F),
        ∀ (B : Type (max w u₁ v₁ u₂ v₂)) [SmallCategory B] [Abelian B],
          IsExactQuotientFor C F B,
        IsExactQuotientFor C F A' ∧ IsExactQuotientFor C F C.isoModSerre.Localization] := by
  tfae_have 1 ↔ 2 := isLocalization_isoModSerre_iff_exists_equivalence C F
  tfae_have 1 ↔ 3 := isLocalization_isoModSerre_iff_forall_isExactQuotientFor.{w} C F
  tfae_have 1 → 4 := fun _ ↦ by
    let _instAbelian : Abelian C.isoModSerre.Localization :=
      SerreClassLocalization.abelian C.isoModSerre.Q C
    exact ⟨isExactQuotientFor_of_isLocalization C F A',
      isExactQuotientFor_of_isLocalization C F C.isoModSerre.Localization⟩
  tfae_have 4 → 1 := fun ⟨hA', hLoc⟩ ↦
    isLocalization_isoModSerre_of_isExactQuotientFor C F hA' hLoc
  tfae_finish

end GabrielQuotientTFAE

end ObjectProperty

end CategoryTheory

/-! ### Domain-Authentic Non-Vacuity & Strict Lattice Separation Witnesses (`AddCommGrpCat.{0}`) -/

namespace AddCommGrpCat

/-- The object property of finite abelian groups in `AddCommGrpCat.{u}`. -/
@[expose] def isFiniteObj : ObjectProperty _root_.AddCommGrpCat.{u} :=
  fun X ↦ Finite X

/-- Definitional unfolding of `PaperLib.AddCommGrpCat.isFiniteObj`. -/
theorem isFiniteObj_def :
    isFiniteObj.{u} = fun X : _root_.AddCommGrpCat.{u} ↦ Finite X :=
  rfl

/-- An abelian group `X : AddCommGrpCat.{u}` satisfies `PaperLib.AddCommGrpCat.isFiniteObj` if and
only if `Finite X`. -/
@[simp, grind =]
theorem isFiniteObj_iff (X : _root_.AddCommGrpCat.{u}) :
    isFiniteObj X ↔ Finite X :=
  Iff.rfl

/-- Finite abelian groups form a Serre class in `AddCommGrpCat.{u}`. -/
instance instIsSerreClassIsFiniteObj : isFiniteObj.{u}.IsSerreClass where
  exists_zero :=
    ⟨_root_.AddCommGrpCat.of PUnit,
      ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by ext ⟨⟩; exact f.hom.map_zero⟩⟩,
        fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by ext y⟩⟩⟩,
      (isFiniteObj_iff _).mpr inferInstance⟩
  prop_of_mono f hf hY := by
    rw [isFiniteObj_iff] at hY ⊢
    exact Finite.of_injective f ((_root_.AddCommGrpCat.mono_iff_injective f).mp hf)
  prop_of_epi f hf hX := by
    rw [isFiniteObj_iff] at hX ⊢
    exact Finite.of_surjective f ((_root_.AddCommGrpCat.epi_iff_surjective f).mp hf)
  prop_X₂_of_shortExact hS h₁ h₃ :=
    (hS.ab_finite_iff).mpr ⟨h₁, h₃⟩

end AddCommGrpCat

namespace CategoryTheory.ObjectProperty

section Witnesses

/-- The isomorphism class of `ℤ/2ℤ` as an object property on `AddCommGrpCat.{0}`. -/
@[expose] def isoZMod2 : ObjectProperty _root_.AddCommGrpCat.{0} :=
  fun X ↦ Nonempty (X ≅ _root_.AddCommGrpCat.of (ZMod 2))

/-- Definitional unfolding of `PaperLib.CategoryTheory.ObjectProperty.isoZMod2`. -/
theorem isoZMod2_def :
    isoZMod2 =
      fun X : _root_.AddCommGrpCat.{0} ↦ Nonempty (X ≅ _root_.AddCommGrpCat.of (ZMod 2)) :=
  rfl

/-- An abelian group `X : AddCommGrpCat.{0}` satisfies
`PaperLib.CategoryTheory.ObjectProperty.isoZMod2` if and only if it is isomorphic to
`AddCommGrpCat.of (ZMod 2)`. -/
@[simp, grind =]
theorem isoZMod2_iff (X : _root_.AddCommGrpCat.{0}) :
    isoZMod2 X ↔ Nonempty (X ≅ _root_.AddCommGrpCat.of (ZMod 2)) :=
  Iff.rfl

/-- `ℤ/2ℤ` satisfies `PaperLib.CategoryTheory.ObjectProperty.isoZMod2`. -/
theorem isoZMod2_zmod2 : isoZMod2 (_root_.AddCommGrpCat.of (ZMod 2)) :=
  ⟨Iso.refl _⟩

private def zmod2ToZMod4Hom : ZMod 2 →+ ZMod 4 :=
  AddMonoidHom.mk' (fun x ↦ (2 : ZMod 4) * (x.val : ZMod 4)) (by decide)

private def zmod4ToZMod2Hom : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom

private lemma shortExact_zmod2_zmod4_zmod2 :
    (ShortComplex.mk
      (_root_.AddCommGrpCat.ofHom zmod2ToZMod4Hom)
      (_root_.AddCommGrpCat.ofHom zmod4ToZMod2Hom)
      (by ext x; revert x; decide)).ShortExact where
  mono_f := (_root_.AddCommGrpCat.mono_iff_injective _).mpr (by decide)
  epi_g := (_root_.AddCommGrpCat.epi_iff_surjective _).mpr (by decide)
  exact := (ShortComplex.ab_exact_iff _).mpr (by decide)

/-- `ℤ/4ℤ` belongs to `serreClosure isoZMod2` via the non-split extension
`0 ⟶ ℤ/2ℤ ⟶ ℤ/4ℤ ⟶ ℤ/2ℤ ⟶ 0` in `AddCommGrpCat.{0}`. -/
theorem serreClosure_isoZMod2_zmod4 :
    serreClosure isoZMod2 (_root_.AddCommGrpCat.of (ZMod 4)) :=
  (serreClosure isoZMod2).prop_X₂_of_shortExact shortExact_zmod2_zmod4_zmod2
    (le_serreClosure isoZMod2 _ isoZMod2_zmod2)
    (le_serreClosure isoZMod2 _ isoZMod2_zmod2)

/-- `ℤ/4ℤ` is not isomorphic to `ℤ/2ℤ` in `AddCommGrpCat.{0}`. -/
theorem not_isoZMod2_zmod4 :
    ¬ isoZMod2 (_root_.AddCommGrpCat.of (ZMod 4)) := by
  rintro ⟨e⟩
  have hcard : Fintype.card (ZMod 4) = Fintype.card (ZMod 2) :=
    Fintype.card_congr e.addCommGroupIsoToAddEquiv.toEquiv
  revert hcard
  decide

/-- Strict inclusion `isoZMod2 < serreClosure isoZMod2` in `ObjectProperty AddCommGrpCat.{0}`,
witnessed on `ℤ/4ℤ`. -/
theorem isoZMod2_lt_serreClosure :
    isoZMod2 < serreClosure isoZMod2 :=
  lt_of_le_not_ge (le_serreClosure isoZMod2) fun h ↦
    not_isoZMod2_zmod4 (h _ serreClosure_isoZMod2_zmod4)

/-- Strict inclusion `IsZero < serreClosure isoZMod2` in `ObjectProperty AddCommGrpCat.{0}`,
witnessed on `ℤ/2ℤ`. -/
theorem isZero_lt_serreClosure_isoZMod2 :
    IsZero < serreClosure isoZMod2 := by
  refine lt_of_le_not_ge (isZero_le_serreClosure isoZMod2) fun h ↦ ?_
  have hZ : IsZero (_root_.AddCommGrpCat.of (ZMod 2)) :=
    h _ (le_serreClosure isoZMod2 _ isoZMod2_zmod2)
  have hid : (𝟙 (_root_.AddCommGrpCat.of (ZMod 2)) :
      _root_.AddCommGrpCat.of (ZMod 2) ⟶ _root_.AddCommGrpCat.of (ZMod 2)) = 0 :=
    hZ.eq_of_src _ _
  have h1 : ((𝟙 (_root_.AddCommGrpCat.of (ZMod 2)) :
      _root_.AddCommGrpCat.of (ZMod 2) ⟶ _root_.AddCommGrpCat.of (ZMod 2)) (1 : ZMod 2)) = 0 := by
    rw [hid]; rfl
  exact absurd h1 (by decide)

/-- The infinite cyclic group `ℤ` does not belong to `serreClosure isoZMod2`, since `isoZMod2` is
contained in the Serre class `PaperLib.AddCommGrpCat.isFiniteObj` of finite abelian groups. -/
theorem not_serreClosure_isoZMod2_int :
    ¬ serreClosure isoZMod2 (_root_.AddCommGrpCat.of ℤ) := by
  have hle : serreClosure isoZMod2 ≤ AddCommGrpCat.isFiniteObj.{0} := by
    refine serreClosure_le fun X hX ↦ ?_
    obtain ⟨e⟩ := hX
    rw [AddCommGrpCat.isFiniteObj_iff]
    exact Finite.of_equiv (ZMod 2) e.symm.addCommGroupIsoToAddEquiv.toEquiv
  intro hInt
  have hFin : Finite (_root_.AddCommGrpCat.of ℤ) :=
    (AddCommGrpCat.isFiniteObj_iff _).mp (hle _ hInt)
  exact not_finite (_root_.AddCommGrpCat.of ℤ)

/-- Strict properness `serreClosure isoZMod2 < ⊤` in `ObjectProperty AddCommGrpCat.{0}`,
witnessed on `ℤ`. -/
theorem serreClosure_isoZMod2_lt_top :
    serreClosure isoZMod2 < ⊤ :=
  lt_of_le_not_ge le_top fun h ↦
    not_serreClosure_isoZMod2_int (h _ trivial)

end Witnesses

end CategoryTheory.ObjectProperty

end PaperLib
