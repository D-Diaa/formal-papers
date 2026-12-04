/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Quiver.ExceptionalSequence.Braid

import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Wide Subcategories and Schofield Perpendicular Categories of Quiver Representations

This module develops wide abelian subcategories and Schofield's left and right perpendicular
categories inside `TauCeti.QuiverRep k Q` (living in `PaperLib.RepresentationTheory.Quiver`),
all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Wide subcategories (`IsWide`)**:
   An `ObjectProperty (QuiverRep k Q)` containing zero and closed under isomorphisms, finite
   products, kernels, cokernels, and extensions. By `CategoryTheory.ObjectProperty`, its
   `FullSubcategory` is an abelian category whose inclusion `P.ι` preserves finite limits and
   finite colimits (`instPreservesFiniteLimitsWideι`, `instPreservesFiniteColimitsWideι`), lifts
   ambient short exact sequences (`exists_shortExact_lift_of_isWide`), and preserves extension
   vanishing (`forall_shortExact_splitting_iff_extZero`).
2. **Finite-dimensional wide subcategory (`fdRep`) and wide closure (`wideClosure`)**:
   `fdRep k Q := IsFinDim k Q` is a wide subcategory (`instIsWideFdRep`), and `wideClosure k Q X` is
   the smallest wide subcategory containing a family `X` (`instIsWideWideClosure`,
   `wideClosure_le_of_isWide`, `wideClosure_le_fdRep`, `mem_wideClosure`).
3. **Schofield perpendicular categories (`rightPerp`, `leftPerp`, `rightPerpFamily`,
   `leftPerpFamily`)**:
   `rightPerp E M := IsHomExtOrthogonal E M` (`E^⊥`) and `leftPerp E M := IsHomExtOrthogonal M E`
   (`^⊥ E`), together with their family and finite-dimensional intersections (`fdRightPerp`,
   `fdLeftPerp`, `fdRightPerpFamily`, `fdLeftPerpFamily`).
4. **Wide closure of perpendicular categories (`instIsWideRightPerp`, `instIsWideLeftPerp`)**:
   For *any* representation `E` (no rigidity, finiteness, or acyclicity required), both
   `rightPerp E` and `leftPerp E` — hence also their family and `fdRep` intersections — are wide
   subcategories of `QuiverRep k Q`.

## Main declarations

* `PaperLib.RepresentationTheory.Quiver.IsWide`,
  `PaperLib.RepresentationTheory.Quiver.isWide_iff`,
  `PaperLib.RepresentationTheory.Quiver.IsWide.mk'`,
  `PaperLib.RepresentationTheory.Quiver.instIsWideTop`,
  `PaperLib.RepresentationTheory.Quiver.instIsWideInf`,
  `PaperLib.RepresentationTheory.Quiver.isWide_iInf`,
  `PaperLib.RepresentationTheory.Quiver.instIsWideiInf`.
* `PaperLib.RepresentationTheory.Quiver.instPreservesFiniteLimitsWideι`,
  `PaperLib.RepresentationTheory.Quiver.instPreservesFiniteColimitsWideι`,
  `PaperLib.RepresentationTheory.Quiver.exists_shortExact_lift_of_isWide`,
  `PaperLib.RepresentationTheory.Quiver.forall_shortExact_splitting_iff_extZero`.
* `PaperLib.RepresentationTheory.Quiver.fdRep`,
  `PaperLib.RepresentationTheory.Quiver.fdRep_def`,
  `PaperLib.RepresentationTheory.Quiver.mem_fdRep_iff`,
  `PaperLib.RepresentationTheory.Quiver.instIsWideFdRep`,
  `PaperLib.RepresentationTheory.Quiver.wideClosure`,
  `PaperLib.RepresentationTheory.Quiver.wideClosure_def`,
  `PaperLib.RepresentationTheory.Quiver.mem_wideClosure_iff`,
  `PaperLib.RepresentationTheory.Quiver.instIsWideWideClosure`,
  `PaperLib.RepresentationTheory.Quiver.wideClosure_le_of_isWide`,
  `PaperLib.RepresentationTheory.Quiver.wideClosure_le_fdRep`,
  `PaperLib.RepresentationTheory.Quiver.mem_wideClosure`.
* `PaperLib.RepresentationTheory.Quiver.rightPerp`,
  `PaperLib.RepresentationTheory.Quiver.rightPerp_def`,
  `PaperLib.RepresentationTheory.Quiver.mem_rightPerp_iff`,
  `PaperLib.RepresentationTheory.Quiver.leftPerp`,
  `PaperLib.RepresentationTheory.Quiver.leftPerp_def`,
  `PaperLib.RepresentationTheory.Quiver.mem_leftPerp_iff`,
  `PaperLib.RepresentationTheory.Quiver.rightPerpFamily`,
  `PaperLib.RepresentationTheory.Quiver.rightPerpFamily_def`,
  `PaperLib.RepresentationTheory.Quiver.mem_rightPerpFamily_iff`,
  `PaperLib.RepresentationTheory.Quiver.leftPerpFamily`,
  `PaperLib.RepresentationTheory.Quiver.leftPerpFamily_def`,
  `PaperLib.RepresentationTheory.Quiver.mem_leftPerpFamily_iff`,
  `PaperLib.RepresentationTheory.Quiver.fdRightPerp`,
  `PaperLib.RepresentationTheory.Quiver.fdRightPerp_def`,
  `PaperLib.RepresentationTheory.Quiver.mem_fdRightPerp_iff`,
  `PaperLib.RepresentationTheory.Quiver.fdLeftPerp`,
  `PaperLib.RepresentationTheory.Quiver.fdLeftPerp_def`,
  `PaperLib.RepresentationTheory.Quiver.mem_fdLeftPerp_iff`,
  `PaperLib.RepresentationTheory.Quiver.fdRightPerpFamily`,
  `PaperLib.RepresentationTheory.Quiver.fdRightPerpFamily_def`,
  `PaperLib.RepresentationTheory.Quiver.mem_fdRightPerpFamily_iff`,
  `PaperLib.RepresentationTheory.Quiver.fdLeftPerpFamily`,
  `PaperLib.RepresentationTheory.Quiver.fdLeftPerpFamily_def`,
  `PaperLib.RepresentationTheory.Quiver.mem_fdLeftPerpFamily_iff`.
* `PaperLib.RepresentationTheory.Quiver.instIsWideRightPerp`,
  `PaperLib.RepresentationTheory.Quiver.instIsWideLeftPerp`,
  `PaperLib.RepresentationTheory.Quiver.instIsWideRightPerpFamily`,
  `PaperLib.RepresentationTheory.Quiver.instIsWideLeftPerpFamily`,
  `PaperLib.RepresentationTheory.Quiver.instIsWideFdRightPerp`,
  `PaperLib.RepresentationTheory.Quiver.instIsWideFdLeftPerp`,
  `PaperLib.RepresentationTheory.Quiver.instIsWideFdRightPerpFamily`,
  `PaperLib.RepresentationTheory.Quiver.instIsWideFdLeftPerpFamily`.

## References

* A. Schofield, *Semi-invariants of quivers*, J. London Math. Soc. (2) **43** (1991), no. 3,
  385--395, `doi:10.1112/jlms/s2-43.3.385`.
* W. Geigle and H. Lenzing, *Perpendicular categories with applications to representations and
  sheaves*, J. Algebra **144** (1991), no. 2, 273--343, `doi:10.1016/0021-8693(91)90107-j`.
* A. Hubery and H. Krause, *A categorification of non-crossing partitions*, J. Eur. Math. Soc.
  **18** (2016), no. 10, 2273--2313, `doi:10.4171/jems/641`.
* F. Marks and J. Šťovíček, *Torsion classes, wide subcategories and localisations*, Bull. London
  Math. Soc. **49** (2017), no. 3, 405--416, `doi:10.1112/blms.12033`.
* H. Derksen and J. Weyman, *An Introduction to Quiver Representations*, Graduate Studies in
  Mathematics **184**, Amer. Math. Soc., Providence, RI, 2017, `doi:10.1090/gsm/184`,
  `ISBN 978-1-4704-2556-2`.
-/

public section

namespace PaperLib.RepresentationTheory.Quiver

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.QuiverRep
open scoped BigOperators ZeroObject

universe u v w t

/-! ### 1. Wide Subcategories of `QuiverRep k Q` -/

section WideSubcategories

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q]

/-- A full subcategory `P : ObjectProperty (QuiverRep k Q)` is **wide** if it contains the zero
objects and is closed under isomorphisms, finite products, kernels, cokernels, and extensions. -/
class IsWide (P : ObjectProperty (QuiverRep.{u, v, w, t} k Q)) : Prop extends
    P.ContainsZero,
    P.IsClosedUnderIsomorphisms,
    P.IsClosedUnderFiniteProducts,
    P.IsClosedUnderKernels,
    P.IsClosedUnderCokernels,
    P.IsClosedUnderExtensions

/-- Explicit characterization of `PaperLib.RepresentationTheory.Quiver.IsWide`. -/
@[grind =]
theorem isWide_iff (P : ObjectProperty (QuiverRep.{u, v, w, t} k Q)) :
    IsWide P ↔ P.ContainsZero ∧ P.IsClosedUnderIsomorphisms ∧ P.IsClosedUnderFiniteProducts ∧
      P.IsClosedUnderKernels ∧ P.IsClosedUnderCokernels ∧ P.IsClosedUnderExtensions :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ @IsWide.mk k Q _ _ P h₁ h₂ h₃ h₄ h₅ h₆⟩

/-- Constructor for `IsWide` from `P 0`, isomorphism closure, kernel closure, cokernel closure,
and extension closure (deriving finite-product closure automatically from binary biproduct
extensions and terminal-zero). -/
theorem IsWide.mk' (P : ObjectProperty (QuiverRep.{u, v, w, t} k Q))
    (h0 : P 0)
    [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderKernels]
    [P.IsClosedUnderCokernels]
    [P.IsClosedUnderExtensions] : IsWide P := by
  have hcz : P.ContainsZero := ⟨⟨0, isZero_zero _, h0⟩⟩
  have hbin : P.IsClosedUnderBinaryProducts :=
    P.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ hX hY ↦ P.prop_biprod hX hY
  have hfp : P.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  exact @IsWide.mk k Q _ _ P hcz ‹_› hfp ‹_› ‹_› ‹_›

/-- The ambient category `⊤ : ObjectProperty (QuiverRep k Q)` is wide. -/
instance instIsWideTop : IsWide (⊤ : ObjectProperty (QuiverRep.{u, v, w, t} k Q)) :=
  IsWide.mk' ⊤ trivial

/-- Binary intersection of wide subcategories is wide. -/
instance instIsWideInf (P₁ P₂ : ObjectProperty (QuiverRep.{u, v, w, t} k Q))
    [IsWide P₁] [IsWide P₂] : IsWide (P₁ ⊓ P₂) := by
  have h0 : (P₁ ⊓ P₂) 0 := ⟨P₁.prop_zero, P₂.prop_zero⟩
  have hker : (P₁ ⊓ P₂).IsClosedUnderKernels :=
    ⟨fun _ ⟨_, kf, hkf, ⟨hX₁, hX₂⟩, ⟨hY₁, hY₂⟩⟩ ↦
      ⟨P₁.prop_of_isLimit_kernelFork hkf hX₁ hY₁,
       P₂.prop_of_isLimit_kernelFork hkf hX₂ hY₂⟩⟩
  have hcoker : (P₁ ⊓ P₂).IsClosedUnderCokernels :=
    ⟨fun _ ⟨_, cf, hcf, ⟨hX₁, hX₂⟩, ⟨hY₁, hY₂⟩⟩ ↦
      ⟨P₁.prop_of_isColimit_cokernelCofork hcf hX₁ hY₁,
       P₂.prop_of_isColimit_cokernelCofork hcf hX₂ hY₂⟩⟩
  have hext : (P₁ ⊓ P₂).IsClosedUnderExtensions :=
    ⟨fun hS ⟨hA₁, hA₂⟩ ⟨hC₁, hC₂⟩ ↦
      ⟨P₁.prop_X₂_of_shortExact hS hA₁ hC₁,
       P₂.prop_X₂_of_shortExact hS hA₂ hC₂⟩⟩
  exact IsWide.mk' (P₁ ⊓ P₂) h0

/-- Arbitrary `Sort*`-indexed intersection of wide subcategories is wide. -/
theorem isWide_iInf {ι : Sort*} (P : ι → ObjectProperty (QuiverRep.{u, v, w, t} k Q))
    (hP : ∀ i, IsWide (P i)) : IsWide (⨅ i, P i) := by
  have _ : ∀ i, IsWide (P i) := hP
  have h0 : (⨅ i, P i) 0 := by
    simp only [iInf_apply, iInf_Prop_eq]
    intro i
    exact (P i).prop_zero
  have hker : (⨅ i, P i).IsClosedUnderKernels :=
    ⟨fun _ ⟨_, kf, hkf, hX, hY⟩ ↦ by
      simp only [iInf_apply, iInf_Prop_eq] at hX hY ⊢
      intro i
      exact (P i).prop_of_isLimit_kernelFork hkf (hX i) (hY i)⟩
  have hcoker : (⨅ i, P i).IsClosedUnderCokernels :=
    ⟨fun _ ⟨_, cf, hcf, hX, hY⟩ ↦ by
      simp only [iInf_apply, iInf_Prop_eq] at hX hY ⊢
      intro i
      exact (P i).prop_of_isColimit_cokernelCofork hcf (hX i) (hY i)⟩
  have hext : (⨅ i, P i).IsClosedUnderExtensions :=
    ⟨fun hS h₁ h₃ ↦ by
      simp only [iInf_apply, iInf_Prop_eq] at h₁ h₃ ⊢
      intro i
      exact (P i).prop_X₂_of_shortExact hS (h₁ i) (h₃ i)⟩
  exact IsWide.mk' (⨅ i, P i) h0

/-- Typeclass instance for `Sort*`-indexed intersections of wide subcategories. -/
instance instIsWideiInf {ι : Sort*} (P : ι → ObjectProperty (QuiverRep.{u, v, w, t} k Q))
    [hP : ∀ i, IsWide (P i)] : IsWide (⨅ i, P i) :=
  isWide_iInf P hP

/-! ### 2. Exactness and `Hom`/`Ext¹` Preservation of Wide Inclusions -/

/-- The inclusion functor `P.ι` of a wide subcategory preserves finite limits. -/
instance instPreservesFiniteLimitsWideι (P : ObjectProperty (QuiverRep.{u, v, w, t} k Q))
    [IsWide P] : PreservesFiniteLimits P.ι := by
  have := P.preservesKernels_ι
  exact Functor.preservesFiniteLimits_of_preservesKernels P.ι

/-- The inclusion functor `P.ι` of a wide subcategory preserves finite colimits. -/
instance instPreservesFiniteColimitsWideι (P : ObjectProperty (QuiverRep.{u, v, w, t} k Q))
    [IsWide P] : PreservesFiniteColimits P.ι := by
  have := P.preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels P.ι

/-- Every ambient short exact sequence in `QuiverRep k Q` whose outer terms belong to a wide
subcategory `P` lifts to a short exact sequence in `P.FullSubcategory`. -/
theorem exists_shortExact_lift_of_isWide {P : ObjectProperty (QuiverRep.{u, v, w, t} k Q)}
    [IsWide P] {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)} (hS : S.ShortExact)
    (h₁ : P S.X₁) (h₃ : P S.X₃) :
    ∃ (S' : ShortComplex P.FullSubcategory), S'.ShortExact ∧ S'.map P.ι = S := by
  have h₂ : P S.X₂ := P.prop_X₂_of_shortExact hS h₁ h₃
  let X₁ : P.FullSubcategory := ⟨S.X₁, h₁⟩
  let X₂ : P.FullSubcategory := ⟨S.X₂, h₂⟩
  let X₃ : P.FullSubcategory := ⟨S.X₃, h₃⟩
  let S' : ShortComplex P.FullSubcategory :=
    ShortComplex.mk (ObjectProperty.homMk (X := X₁) (Y := X₂) S.f)
      (ObjectProperty.homMk (X := X₂) (Y := X₃) S.g)
      (by apply ObjectProperty.hom_ext; exact S.zero)
  have hmap : S'.map P.ι = S := by
    cases S
    rfl
  refine ⟨S', ?_, hmap⟩
  rw [← ShortExact.shortExact_map_iff P.ι, hmap]
  exact hS

/-- **Extension preservation (`Ext¹_P(M, N) = 0 ↔ Ext¹_{Rep Q}(M, N) = 0`)**: in any wide
subcategory `P`, every short exact sequence `0 ⟶ N ⟶ E ⟶ M ⟶ 0` in `P.FullSubcategory` splits if
and only if `ExtZero M.obj N.obj` holds in the ambient category `QuiverRep k Q`. -/
theorem forall_shortExact_splitting_iff_extZero {P : ObjectProperty (QuiverRep.{u, v, w, t} k Q)}
    [IsWide P] (M N : P.FullSubcategory) :
    (∀ (E : P.FullSubcategory) (f : N ⟶ E) (g : E ⟶ M) (hfg : f ≫ g = 0),
      (ShortComplex.mk f g hfg).ShortExact → Nonempty (ShortComplex.mk f g hfg).Splitting) ↔
      ExtZero M.obj N.obj := by
  rw [extZero_iff_all_extensions_split]
  constructor
  · intro h E₀ f₀ g₀ hfg₀ hS₀
    have hE₀ : P E₀ := P.prop_X₂_of_shortExact hS₀ N.property M.property
    let E : P.FullSubcategory := ⟨E₀, hE₀⟩
    let f : N ⟶ E := ObjectProperty.homMk f₀
    let g : E ⟶ M := ObjectProperty.homMk g₀
    have hfg : f ≫ g = 0 := by apply ObjectProperty.hom_ext; exact hfg₀
    have hS : (ShortComplex.mk f g hfg).ShortExact := by
      rw [← ShortExact.shortExact_map_iff P.ι]
      exact hS₀
    obtain ⟨sp⟩ := h E f g hfg hS
    exact ⟨sp.map P.ι⟩
  · intro h E f g hfg hS
    have hS₀ : (ShortComplex.mk f.hom g.hom (P.ι.congr_map hfg)).ShortExact :=
      (ShortExact.shortExact_map_iff P.ι).mpr hS
    obtain ⟨sp₀⟩ := h E.obj f.hom g.hom _ hS₀
    refine ⟨{ r := ObjectProperty.homMk sp₀.r
              s := ObjectProperty.homMk sp₀.s
              f_r := by apply ObjectProperty.hom_ext; exact sp₀.f_r
              s_g := by apply ObjectProperty.hom_ext; exact sp₀.s_g
              id := by apply ObjectProperty.hom_ext; exact sp₀.id }⟩

/-! ### 3. Finite-Dimensional Wide Subcategory `fdRep` and Wide Closure `wideClosure` -/

variable (k Q) in
/-- The object property of pointwise finite-dimensional representations of `Q` over `k`. -/
def fdRep : ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  IsFinDim.{u, v, w, t} k Q

variable (k Q) in
/-- Definitional unfolding of `PaperLib.RepresentationTheory.Quiver.fdRep`. -/
theorem fdRep_def : fdRep.{u, v, w, t} k Q = IsFinDim.{u, v, w, t} k Q := (rfl)

/-- Membership in `fdRep k Q` is pointwise finite-dimensionality `IsFinDim k Q M`. -/
@[simp, grind =]
theorem mem_fdRep_iff (M : QuiverRep.{u, v, w, t} k Q) :
    fdRep k Q M ↔ IsFinDim k Q M := Iff.rfl

/-- `fdRep k Q` is a wide subcategory of `QuiverRep k Q`. -/
instance instIsWideFdRep : IsWide (fdRep.{u, v, w, t} k Q) := by
  rw [fdRep_def]
  have hiso : ObjectProperty.IsClosedUnderIsomorphisms (IsFinDim.{u, v, w, t} k Q) :=
    ⟨fun e hM ↦ hM.of_iso e⟩
  have hext : ObjectProperty.IsClosedUnderExtensions (IsFinDim.{u, v, w, t} k Q) :=
    (ExactStructure.isExtensionClosed_abelian_iff _).mp
      (IsFinDim.isExtensionClosed k Q)
  exact @IsWide.mk k Q _ _ (IsFinDim.{u, v, w, t} k Q)
    inferInstance hiso inferInstance inferInstance inferInstance hext

variable (k Q) in
/-- The **wide closure** `wideClosure k Q X` of a family `X : ι → QuiverRep k Q`:
the intersection of all wide subcategories containing every `X i`. -/
def wideClosure {ι : Sort*} (X : ι → QuiverRep.{u, v, w, t} k Q) :
    ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  ⨅ (P : ObjectProperty (QuiverRep.{u, v, w, t} k Q)) (_ : IsWide P) (_ : ∀ i, P (X i)), P

/-- Definitional unfolding of `PaperLib.RepresentationTheory.Quiver.wideClosure`. -/
theorem wideClosure_def {ι : Sort*} (X : ι → QuiverRep.{u, v, w, t} k Q) :
    wideClosure k Q X =
      ⨅ (P : ObjectProperty (QuiverRep.{u, v, w, t} k Q))
        (_ : IsWide P) (_ : ∀ i, P (X i)), P := (rfl)

/-- Explicit membership characterization for
`PaperLib.RepresentationTheory.Quiver.wideClosure`. -/
@[grind =]
theorem mem_wideClosure_iff {ι : Sort*} (X : ι → QuiverRep.{u, v, w, t} k Q)
    (M : QuiverRep.{u, v, w, t} k Q) :
    wideClosure k Q X M ↔
      ∀ (P : ObjectProperty (QuiverRep.{u, v, w, t} k Q)),
        IsWide P → (∀ i, P (X i)) → P M := by
  simp only [wideClosure_def, iInf_apply, iInf_Prop_eq]

/-- `wideClosure k Q X` is a wide subcategory of `QuiverRep k Q`. -/
instance instIsWideWideClosure {ι : Sort*} (X : ι → QuiverRep.{u, v, w, t} k Q) :
    IsWide (wideClosure k Q X) := by
  rw [wideClosure_def]
  exact isWide_iInf _ fun P ↦ isWide_iInf _ fun _ ↦ isWide_iInf _ fun _ ↦ ‹_›

/-- Minimality of `wideClosure`: if `P` is a wide subcategory containing every `X i`, then
`wideClosure k Q X ≤ P`. -/
theorem wideClosure_le_of_isWide {ι : Sort*} {X : ι → QuiverRep.{u, v, w, t} k Q}
    {P : ObjectProperty (QuiverRep.{u, v, w, t} k Q)} [hP : IsWide P]
    (hX : ∀ i, P (X i)) :
    wideClosure k Q X ≤ P :=
  fun _ hM ↦ (mem_wideClosure_iff X _).mp hM P hP hX

/-- `wideClosure k Q X` is contained in `fdRep k Q` whenever every `X i` is finite-dimensional. -/
theorem wideClosure_le_fdRep {ι : Sort*} (X : ι → QuiverRep.{u, v, w, t} k Q)
    (hX : ∀ i, fdRep k Q (X i)) :
    wideClosure k Q X ≤ fdRep k Q :=
  wideClosure_le_of_isWide hX

/-- Every generator `X i` belongs to `wideClosure k Q X`. -/
theorem mem_wideClosure {ι : Sort*} (X : ι → QuiverRep.{u, v, w, t} k Q) (i : ι) :
    wideClosure k Q X (X i) :=
  (mem_wideClosure_iff X (X i)).mpr fun _ _ hX ↦ hX i

end WideSubcategories

/-! ### 4. Schofield Perpendicular Categories -/

section PerpendicularCategories

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q]

/-- **Right perpendicular category** `E^⊥` (`rightPerp E`): objects `M` satisfying
`Hom(E, M) = 0 ∧ Ext¹(E, M) = 0` (`IsHomExtOrthogonal E M`). -/
def rightPerp (E : QuiverRep.{u, v, w, t} k Q) :
    ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  fun M ↦ IsHomExtOrthogonal E M

/-- Definitional unfolding of `PaperLib.RepresentationTheory.Quiver.rightPerp`. -/
theorem rightPerp_def (E : QuiverRep.{u, v, w, t} k Q) :
    rightPerp E = fun M ↦ IsHomExtOrthogonal E M := (rfl)

/-- Membership in `rightPerp E` is `IsHomExtOrthogonal E M`. -/
@[simp, grind =]
theorem mem_rightPerp_iff (E M : QuiverRep.{u, v, w, t} k Q) :
    rightPerp E M ↔ IsHomExtOrthogonal E M := Iff.rfl

/-- **Left perpendicular category** `^⊥ E` (`leftPerp E`): objects `M` satisfying
`Hom(M, E) = 0 ∧ Ext¹(M, E) = 0` (`IsHomExtOrthogonal M E`). -/
def leftPerp (E : QuiverRep.{u, v, w, t} k Q) :
    ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  fun M ↦ IsHomExtOrthogonal M E

/-- Definitional unfolding of `PaperLib.RepresentationTheory.Quiver.leftPerp`. -/
theorem leftPerp_def (E : QuiverRep.{u, v, w, t} k Q) :
    leftPerp E = fun M ↦ IsHomExtOrthogonal M E := (rfl)

/-- Membership in `leftPerp E` is `IsHomExtOrthogonal M E`. -/
@[simp, grind =]
theorem mem_leftPerp_iff (E M : QuiverRep.{u, v, w, t} k Q) :
    leftPerp E M ↔ IsHomExtOrthogonal M E := Iff.rfl

/-- **Right perpendicular category of a family** `{E_i}^⊥`: intersection `⨅ i, rightPerp (E i)`. -/
def rightPerpFamily {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q) :
    ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  ⨅ i, rightPerp (E i)

/-- Definitional unfolding of `PaperLib.RepresentationTheory.Quiver.rightPerpFamily`. -/
theorem rightPerpFamily_def {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q) :
    rightPerpFamily E = ⨅ i, rightPerp (E i) := (rfl)

/-- Membership in `rightPerpFamily E` holds iff `IsHomExtOrthogonal (E i) M` for every `i`. -/
@[grind =]
theorem mem_rightPerpFamily_iff {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q)
    (M : QuiverRep.{u, v, w, t} k Q) :
    rightPerpFamily E M ↔ ∀ i, IsHomExtOrthogonal (E i) M := by
  simp only [rightPerpFamily_def, iInf_apply, iInf_Prop_eq, mem_rightPerp_iff]

/-- **Left perpendicular category of a family** `^⊥ {E_i}`: intersection `⨅ i, leftPerp (E i)`. -/
def leftPerpFamily {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q) :
    ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  ⨅ i, leftPerp (E i)

/-- Definitional unfolding of `PaperLib.RepresentationTheory.Quiver.leftPerpFamily`. -/
theorem leftPerpFamily_def {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q) :
    leftPerpFamily E = ⨅ i, leftPerp (E i) := (rfl)

/-- Membership in `leftPerpFamily E` holds iff `IsHomExtOrthogonal M (E i)` for every `i`. -/
@[grind =]
theorem mem_leftPerpFamily_iff {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q)
    (M : QuiverRep.{u, v, w, t} k Q) :
    leftPerpFamily E M ↔ ∀ i, IsHomExtOrthogonal M (E i) := by
  simp only [leftPerpFamily_def, iInf_apply, iInf_Prop_eq, mem_leftPerp_iff]

/-- Finite-dimensional right perpendicular category `fdRep k Q ⊓ rightPerp E`. -/
def fdRightPerp (E : QuiverRep.{u, v, w, t} k Q) :
    ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  fdRep k Q ⊓ rightPerp E

/-- Definitional unfolding of `PaperLib.RepresentationTheory.Quiver.fdRightPerp`. -/
theorem fdRightPerp_def (E : QuiverRep.{u, v, w, t} k Q) :
    fdRightPerp E = fdRep k Q ⊓ rightPerp E := (rfl)

/-- Membership in `fdRightPerp E` is `IsFinDim k Q M ∧ IsHomExtOrthogonal E M`. -/
@[grind =]
theorem mem_fdRightPerp_iff (E M : QuiverRep.{u, v, w, t} k Q) :
    fdRightPerp E M ↔ IsFinDim k Q M ∧ IsHomExtOrthogonal E M := Iff.rfl

/-- Finite-dimensional left perpendicular category `fdRep k Q ⊓ leftPerp E`. -/
def fdLeftPerp (E : QuiverRep.{u, v, w, t} k Q) :
    ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  fdRep k Q ⊓ leftPerp E

/-- Definitional unfolding of `PaperLib.RepresentationTheory.Quiver.fdLeftPerp`. -/
theorem fdLeftPerp_def (E : QuiverRep.{u, v, w, t} k Q) :
    fdLeftPerp E = fdRep k Q ⊓ leftPerp E := (rfl)

/-- Membership in `fdLeftPerp E` is `IsFinDim k Q M ∧ IsHomExtOrthogonal M E`. -/
@[grind =]
theorem mem_fdLeftPerp_iff (E M : QuiverRep.{u, v, w, t} k Q) :
    fdLeftPerp E M ↔ IsFinDim k Q M ∧ IsHomExtOrthogonal M E := Iff.rfl

/-- Finite-dimensional right perpendicular category of a family `fdRep k Q ⊓ rightPerpFamily E`. -/
def fdRightPerpFamily {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q) :
    ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  fdRep k Q ⊓ rightPerpFamily E

/-- Definitional unfolding of `PaperLib.RepresentationTheory.Quiver.fdRightPerpFamily`. -/
theorem fdRightPerpFamily_def {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q) :
    fdRightPerpFamily E = fdRep k Q ⊓ rightPerpFamily E := (rfl)

/-- Membership in `fdRightPerpFamily E` is `IsFinDim k Q M ∧ ∀ i, IsHomExtOrthogonal (E i) M`. -/
@[grind =]
theorem mem_fdRightPerpFamily_iff {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q)
    (M : QuiverRep.{u, v, w, t} k Q) :
    fdRightPerpFamily E M ↔ IsFinDim k Q M ∧ ∀ i, IsHomExtOrthogonal (E i) M := by
  rw [fdRightPerpFamily_def, ObjectProperty.prop_inf_iff, mem_fdRep_iff, mem_rightPerpFamily_iff]

/-- Finite-dimensional left perpendicular category of a family `fdRep k Q ⊓ leftPerpFamily E`. -/
def fdLeftPerpFamily {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q) :
    ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  fdRep k Q ⊓ leftPerpFamily E

/-- Definitional unfolding of `PaperLib.RepresentationTheory.Quiver.fdLeftPerpFamily`. -/
theorem fdLeftPerpFamily_def {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q) :
    fdLeftPerpFamily E = fdRep k Q ⊓ leftPerpFamily E := (rfl)

/-- Membership in `fdLeftPerpFamily E` is `IsFinDim k Q M ∧ ∀ i, IsHomExtOrthogonal M (E i)`. -/
@[grind =]
theorem mem_fdLeftPerpFamily_iff {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q)
    (M : QuiverRep.{u, v, w, t} k Q) :
    fdLeftPerpFamily E M ↔ IsFinDim k Q M ∧ ∀ i, IsHomExtOrthogonal M (E i) := by
  rw [fdLeftPerpFamily_def, ObjectProperty.prop_inf_iff, mem_fdRep_iff, mem_leftPerpFamily_iff]

/-! ### 5. Wide Closure of Schofield Perpendicular Categories -/

private lemma isHomExtOrthogonal_congr {A A' B B' : QuiverRep.{u, v, w, t} k Q}
    (eA : A ≅ A') (eB : B ≅ B') :
    IsHomExtOrthogonal A B ↔ IsHomExtOrthogonal A' B' := by
  rw [isHomExtOrthogonal_iff, isHomExtOrthogonal_iff, extZero_congr eA eB]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h f'
    have h0 := h (eA.hom ≫ f' ≫ eB.inv)
    simpa only [Category.assoc, eB.inv_hom_id, Category.comp_id, eA.inv_hom_id_assoc,
      Limits.zero_comp, Limits.comp_zero] using congrArg (fun g ↦ eA.inv ≫ g ≫ eB.hom) h0
  · intro h f
    have h0 := h (eA.inv ≫ f ≫ eB.hom)
    simpa only [Category.assoc, eB.hom_inv_id, Category.comp_id, eA.hom_inv_id_assoc,
      Limits.zero_comp, Limits.comp_zero] using congrArg (fun g ↦ eA.hom ≫ g ≫ eB.inv) h0

private lemma isHomExtOrthogonal_zero_right (E : QuiverRep.{u, v, w, t} k Q) :
    IsHomExtOrthogonal E (0 : QuiverRep.{u, v, w, t} k Q) := by
  rw [isHomExtOrthogonal_iff, extZero_iff]
  refine ⟨fun f ↦ (isZero_zero _).eq_of_tgt f 0, fun c ↦ ⟨0, ?_⟩⟩
  ext i j a x
  have hzero : IsZero ((0 : QuiverRep.{u, v, w, t} k Q).obj ((Paths.of Q).obj j)) :=
    Functor.zero_obj _
  let _ : Subsingleton (vertexSpace k Q (0 : QuiverRep.{u, v, w, t} k Q) j) :=
    ModuleCat.subsingleton_of_isZero hzero
  exact Subsingleton.elim _ _

private lemma isHomExtOrthogonal_zero_left (E : QuiverRep.{u, v, w, t} k Q) :
    IsHomExtOrthogonal (0 : QuiverRep.{u, v, w, t} k Q) E := by
  rw [isHomExtOrthogonal_iff, extZero_iff]
  refine ⟨fun f ↦ (isZero_zero _).eq_of_src f 0, fun c ↦ ⟨0, ?_⟩⟩
  ext i j a x
  have hzero : IsZero ((0 : QuiverRep.{u, v, w, t} k Q).obj ((Paths.of Q).obj i)) :=
    Functor.zero_obj _
  let _ : Subsingleton (vertexSpace k Q (0 : QuiverRep.{u, v, w, t} k Q) i) :=
    ModuleCat.subsingleton_of_isZero hzero
  have hx : x = 0 := Subsingleton.elim x 0
  simp [hx]

private lemma shortExact_kernel_factorThruImage {X Y : QuiverRep.{u, v, w, t} k Q} (f : X ⟶ Y) :
    (ShortComplex.mk (kernel.ι f) (factorThruImage f)
      (by
        rw [← cancel_mono (Limits.image.ι f), Category.assoc, Limits.image.fac, kernel.condition,
          Limits.zero_comp])).ShortExact := by
  have hk : IsLimit (KernelFork.ofι (kernel.ι f)
      (by
        rw [← cancel_mono (Limits.image.ι f), Category.assoc, Limits.image.fac, kernel.condition,
          Limits.zero_comp] : kernel.ι f ≫ factorThruImage f = 0)) :=
    KernelFork.IsLimit.ofι _ _
      (fun s hs ↦ kernel.lift f s (by rw [← Limits.image.fac f, ← Category.assoc, hs, zero_comp]))
      (fun _ _ ↦ kernel.lift_ι _ _ _)
      (fun _ _ m hm ↦ by rw [← cancel_mono (kernel.ι f), hm, kernel.lift_ι])
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hk)
    inferInstance inferInstance

private lemma shortExact_image_cokernel {X Y : QuiverRep.{u, v, w, t} k Q} (f : X ⟶ Y) :
    (ShortComplex.mk (Limits.image.ι f) (cokernel.π f)
      (by
        rw [← cancel_epi (factorThruImage f), ← Category.assoc, Limits.image.fac,
          cokernel.condition, Limits.comp_zero])).ShortExact := by
  have hc : IsColimit (CokernelCofork.ofπ (cokernel.π f)
      (by
        rw [← cancel_epi (factorThruImage f), ← Category.assoc, Limits.image.fac,
          cokernel.condition, Limits.comp_zero] : Limits.image.ι f ≫ cokernel.π f = 0)) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun s hs ↦ cokernel.desc f s (by rw [← Limits.image.fac f, Category.assoc, hs, comp_zero]))
      (fun _ _ ↦ cokernel.π_desc _ _ _)
      (fun _ _ m hm ↦ by rw [← cancel_epi (cokernel.π f), hm, cokernel.π_desc])
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hc)
    inferInstance inferInstance

/-- **Schofield–Geigle–Lenzing Theorem (Right Perpendicular)**: for *any* representation
`E : QuiverRep k Q`, the right perpendicular subcategory `rightPerp E` (`E^⊥`) is wide. -/
instance instIsWideRightPerp (E : QuiverRep.{u, v, w, t} k Q) : IsWide (rightPerp E) := by
  have hiso : (rightPerp E).IsClosedUnderIsomorphisms :=
    ⟨fun e hX ↦ (isHomExtOrthogonal_congr (Iso.refl E) e).mp hX⟩
  have hext : (rightPerp E).IsClosedUnderExtensions :=
    ⟨fun hS h₁ h₃ ↦ (isHomExtOrthogonal_shortExact_right hS E).1 h₁ h₃⟩
  have himg : ∀ {X Y : QuiverRep.{u, v, w, t} k Q} (f : X ⟶ Y),
      rightPerp E X → rightPerp E Y → rightPerp E (Limits.image f) := by
    intro X Y f hX hY
    obtain ⟨_, hX_ext⟩ := (isHomExtOrthogonal_iff E X).mp hX
    obtain ⟨hY_hom, _⟩ := (isHomExtOrthogonal_iff E Y).mp hY
    have hI_hom : ∀ φ : E ⟶ Limits.image f, φ = 0 := fun φ ↦
      (cancel_mono (Limits.image.ι f)).mp ((hY_hom (φ ≫ Limits.image.ι f)).trans zero_comp.symm)
    have hI_ext : ExtZero E (Limits.image f) := hX_ext.of_epi_right (factorThruImage f)
    exact (isHomExtOrthogonal_iff E (Limits.image f)).mpr ⟨hI_hom, hI_ext⟩
  have hker : (rightPerp E).IsClosedUnderKernels :=
    ⟨fun _ ⟨f, kf, hkf, hX, hY⟩ ↦ by
      have hIf : rightPerp E (Limits.image f) := himg f hX hY
      have hKf : rightPerp E (kernel f) :=
        (isHomExtOrthogonal_shortExact_right (shortExact_kernel_factorThruImage f) E).2.2 hX hIf
      exact (rightPerp E).prop_of_iso (IsLimit.conePointUniqueUpToIso (kernelIsKernel f) hkf) hKf⟩
  have hcoker : (rightPerp E).IsClosedUnderCokernels :=
    ⟨fun _ ⟨f, cf, hcf, hX, hY⟩ ↦ by
      have hIf : rightPerp E (Limits.image f) := himg f hX hY
      have hCf : rightPerp E (cokernel f) :=
        (isHomExtOrthogonal_shortExact_right (shortExact_image_cokernel f) E).2.1 hIf hY
      exact (rightPerp E).prop_of_iso
        (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) hcf) hCf⟩
  exact IsWide.mk' (rightPerp E) (isHomExtOrthogonal_zero_right E)

/-- **Schofield–Geigle–Lenzing Theorem (Left Perpendicular)**: for *any* representation
`E : QuiverRep k Q`, the left perpendicular subcategory `leftPerp E` (`^⊥ E`) is wide. -/
instance instIsWideLeftPerp (E : QuiverRep.{u, v, w, t} k Q) : IsWide (leftPerp E) := by
  have hiso : (leftPerp E).IsClosedUnderIsomorphisms :=
    ⟨fun e hX ↦ (isHomExtOrthogonal_congr e (Iso.refl E)).mp hX⟩
  have hext : (leftPerp E).IsClosedUnderExtensions :=
    ⟨fun hS h₁ h₃ ↦ (isHomExtOrthogonal_shortExact_left hS E).1 h₁ h₃⟩
  have himg : ∀ {X Y : QuiverRep.{u, v, w, t} k Q} (f : X ⟶ Y),
      leftPerp E X → leftPerp E Y → leftPerp E (Limits.image f) := by
    intro X Y f hX hY
    obtain ⟨hX_hom, _⟩ := (isHomExtOrthogonal_iff X E).mp hX
    obtain ⟨_, hY_ext⟩ := (isHomExtOrthogonal_iff Y E).mp hY
    have hI_hom : ∀ φ : Limits.image f ⟶ E, φ = 0 := fun φ ↦
      (cancel_epi (factorThruImage f)).mp ((hX_hom (factorThruImage f ≫ φ)).trans comp_zero.symm)
    have hI_ext : ExtZero (Limits.image f) E := hY_ext.of_mono_left (Limits.image.ι f)
    exact (isHomExtOrthogonal_iff (Limits.image f) E).mpr ⟨hI_hom, hI_ext⟩
  have hker : (leftPerp E).IsClosedUnderKernels :=
    ⟨fun _ ⟨f, kf, hkf, hX, hY⟩ ↦ by
      have hIf : leftPerp E (Limits.image f) := himg f hX hY
      have hKf : leftPerp E (kernel f) :=
        (isHomExtOrthogonal_shortExact_left (shortExact_kernel_factorThruImage f) E).2.2 hX hIf
      exact (leftPerp E).prop_of_iso (IsLimit.conePointUniqueUpToIso (kernelIsKernel f) hkf) hKf⟩
  have hcoker : (leftPerp E).IsClosedUnderCokernels :=
    ⟨fun _ ⟨f, cf, hcf, hX, hY⟩ ↦ by
      have hIf : leftPerp E (Limits.image f) := himg f hX hY
      have hCf : leftPerp E (cokernel f) :=
        (isHomExtOrthogonal_shortExact_left (shortExact_image_cokernel f) E).2.1 hIf hY
      exact (leftPerp E).prop_of_iso
        (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) hcf) hCf⟩
  exact IsWide.mk' (leftPerp E) (isHomExtOrthogonal_zero_left E)

/-- The right perpendicular category `rightPerpFamily E` of any family `E` is wide. -/
instance instIsWideRightPerpFamily {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q) :
    IsWide (rightPerpFamily E) := by
  rw [rightPerpFamily_def]
  infer_instance

/-- The left perpendicular category `leftPerpFamily E` of any family `E` is wide. -/
instance instIsWideLeftPerpFamily {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q) :
    IsWide (leftPerpFamily E) := by
  rw [leftPerpFamily_def]
  infer_instance

/-- `fdRightPerp E` is a wide subcategory of `QuiverRep k Q`. -/
instance instIsWideFdRightPerp (E : QuiverRep.{u, v, w, t} k Q) : IsWide (fdRightPerp E) := by
  rw [fdRightPerp_def]
  infer_instance

/-- `fdLeftPerp E` is a wide subcategory of `QuiverRep k Q`. -/
instance instIsWideFdLeftPerp (E : QuiverRep.{u, v, w, t} k Q) : IsWide (fdLeftPerp E) := by
  rw [fdLeftPerp_def]
  infer_instance

/-- `fdRightPerpFamily E` is a wide subcategory of `QuiverRep k Q`. -/
instance instIsWideFdRightPerpFamily {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q) :
    IsWide (fdRightPerpFamily E) := by
  rw [fdRightPerpFamily_def]
  infer_instance

/-- `fdLeftPerpFamily E` is a wide subcategory of `QuiverRep k Q`. -/
instance instIsWideFdLeftPerpFamily {ι : Sort*} (E : ι → QuiverRep.{u, v, w, t} k Q) :
    IsWide (fdLeftPerpFamily E) := by
  rw [fdLeftPerpFamily_def]
  infer_instance

end PerpendicularCategories

/-! ### 6. Example on the Kronecker Quiver -/

example :
    ∃ (E M : QuiverRep.{0, 0, 0, 0} ℚ (TauCeti.Quiver.Kronecker (Fin 2))),
      IsWide (fdRightPerp E) ∧
      Nontrivial (M.obj ((Paths.of (TauCeti.Quiver.Kronecker (Fin 2))).obj .src)) ∧
      fdRightPerp E M ∧
      fdRep ℚ (TauCeti.Quiver.Kronecker (Fin 2)) E ∧
      ¬ fdRightPerp E E := by
  let E := simpleRep ℚ (TauCeti.Quiver.Kronecker (Fin 2)) .tgt
  let M := simpleRep ℚ (TauCeti.Quiver.Kronecker (Fin 2)) .src
  have hnt : Nontrivial (M.obj ((Paths.of (TauCeti.Quiver.Kronecker (Fin 2))).obj .src)) :=
    ⟨⟨simpleRepGenerator ℚ (Q := TauCeti.Quiver.Kronecker (Fin 2)) .src, 0,
      simpleRepGenerator_ne_zero ℚ (Q := TauCeti.Quiver.Kronecker (Fin 2)) .src⟩⟩
  have hEfd : IsFinDim ℚ (TauCeti.Quiver.Kronecker (Fin 2)) E :=
    isExceptional_simpleRep_kronecker_tgt_rat.isFinDim
  have hMfd : IsFinDim ℚ (TauCeti.Quiver.Kronecker (Fin 2)) M := isFinDim_iff.mpr fun v ↦ by
    cases v with
    | src =>
      change FiniteDimensional ℚ ((simpleRep ℚ (TauCeti.Quiver.Kronecker (Fin 2)) .src).obj .src)
      rw [simpleRep_obj_self]
      exact inferInstanceAs (FiniteDimensional ℚ ℚ)
    | tgt =>
      have hzero : IsZero (M.obj .tgt) := isZero_simpleRep_obj (by decide)
      let _ : Subsingleton (M.obj .tgt) := ModuleCat.subsingleton_of_isZero hzero
      infer_instance
  have hEM_hom : ∀ f : E ⟶ M, f = 0 := by
    intro f
    apply (simpleRep_hom_eq_zero_iff f).mpr
    have hzero : IsZero (M.obj .tgt) :=
      isZero_simpleRep_obj TauCeti.Quiver.Kronecker.src_ne_tgt.symm
    exact hzero.eq_of_tgt _ _
  have hEM_ext : ExtZero E M := by
    rw [extZero_iff]
    intro c
    refine ⟨0, ?_⟩
    ext i j a x
    cases i <;> cases j
    · exact PEmpty.elim a
    · have hzero : IsZero (E.obj .src) := isZero_simpleRep_obj (by decide)
      let _ : Subsingleton (E.obj .src) := ModuleCat.subsingleton_of_isZero hzero
      have hx : x = 0 := Subsingleton.elim (α := E.obj .src) x 0
      simp [hx]
    · exact PEmpty.elim a
    · exact PEmpty.elim a
  have hnot_EE : ¬ fdRightPerp E E := by
    intro hEE
    obtain ⟨hhom, _⟩ := (isHomExtOrthogonal_iff E E).mp hEE.2
    have hid0 : (𝟙 E : E ⟶ E) = 0 := hhom (𝟙 E)
    exact isExceptional_simpleRep_kronecker_tgt_rat.not_isZero
      ((IsZero.iff_id_eq_zero E).mpr hid0)
  exact ⟨E, M, inferInstance, hnt,
    ⟨hMfd, (isHomExtOrthogonal_iff E M).mpr ⟨hEM_hom, hEM_ext⟩⟩, hEfd, hnot_EE⟩

end PaperLib.RepresentationTheory.Quiver
