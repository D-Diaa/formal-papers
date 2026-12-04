/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BrauerConfiguration.SpecialMultiserial
public import PaperLib.RepresentationTheory.Tilting.Defs.TiltingObject
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Category.ModuleCat.RepresentationFinite
public import TauCeti.Algebra.Homology.GorensteinProjective.Basic

import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import PaperLib.RingTheory.QuasiFrobenius.Nakayama
import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.TotallyAcyclic.Ext
import TauCeti.CategoryTheory.Skeletal

/-!
# Foundations of Gorenstein Projective Modules, CM-Finiteness, and Nakayama Rings

This module develops foundational definitions and basic APIs for finitely generated modules left
orthogonal to the regular module, Cohen–Macaulay finiteness (`PaperLib.IsCMFinite`), Nakayama
rings (`PaperLib.Ring.IsNakayama`), and maximal `n`-orthogonal subcategories of finitely generated
modules (`PaperLib.ModuleCat.IsMaximalNOrthogonal`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Regular left `Ext`-orthogonal subcategory `𝒞` (`PaperLib.extLeftOrthogonalRegular`)**:
   finitely generated left `A`-modules `M` satisfying $\mathrm{Ext}^i_A(M, A) = 0$ for all
   $i \ge 1$, together with inclusion of Gorenstein projectives and finite projectives, vanishing
   against all finitely generated projectives, and closure under isomorphisms, zero, binary
   biproducts, retracts, and extensions.
2. **CM-finite rings (`PaperLib.IsCMFinite`)**: rings having finitely many isomorphism classes of
   indecomposable Gorenstein projective modules, together with finiteness from a finite
   spanning family, implication from `TauCeti.IsRepresentationFinite`, and semisimple base cases.
3. **Nakayama rings (`PaperLib.Ring.IsNakayama`)**: two-sided Artinian rings whose indecomposable
   finitely generated projective left and right modules are uniserial (`Module.IsUniserial`),
   together with opposite symmetry, ring isomorphism invariance, reduction to a complete family
   of primitive orthogonal idempotents over two-sided Artinian rings, and division-ring witnesses.
4. **Maximal `n`-orthogonal subcategories (`PaperLib.ModuleCat.IsMaximalNOrthogonal`)**:
   subcategories of finitely generated modules equal to both their left and right `n`-orthogonal
   complements, along with containment of finite projectives and injectives, triviality, and
   semisimple witnesses.

## Main declarations

* `PaperLib.extLeftOrthogonalRegular`, `PaperLib.mem_extLeftOrthogonalRegular_iff`,
  `PaperLib.IsGorensteinProjective.extLeftOrthogonalRegular`,
  `PaperLib.extLeftOrthogonalRegular_of_projective`,
  `PaperLib.extLeftOrthogonalRegular_ext_projective_eq_zero`,
  `PaperLib.isExtensionClosed_extLeftOrthogonalRegular`.
* `PaperLib.IsCMFinite`, `PaperLib.isCMFinite_iff`, `PaperLib.finite_skeleton_of_le`,
  `PaperLib.isCMFinite_of_forall_exists_iso`, `PaperLib.IsRepresentationFinite.isCMFinite`,
  `PaperLib.IsCMFinite.finite_skeleton_selfOrthogonal`,
  `PaperLib.isCMFinite_of_isSemisimpleRing`.
* `PaperLib.Ring.IsNakayama`, `PaperLib.Ring.isNakayama_iff`,
  `PaperLib.Ring.isNakayama_mulOpposite_iff`,
  `PaperLib.RingEquiv.isNakayama_iff`, `PaperLib.Ring.isNakayama_iff_of_complete_primitive`,
  `PaperLib.Ring.instIsNakayamaOfIsDivisionRing`.
* `PaperLib.ModuleCat.finExtRightOrthogonal`, `PaperLib.ModuleCat.finExtLeftOrthogonal`,
  `PaperLib.ModuleCat.IsMaximalNOrthogonal`,
  `PaperLib.ModuleCat.IsTrivialOrthogonalSubcategory`,
  `PaperLib.ModuleCat.IsMaximalNOrthogonal.mem_of_projective`,
  `PaperLib.ModuleCat.IsMaximalNOrthogonal.mem_of_injective`,
  `PaperLib.ModuleCat.isMaximalNOrthogonal_isFG_of_isSemisimpleRing`.

## References

* E. E. Enochs and O. M. G. Jenda, *Relative Homological Algebra*, Walter de Gruyter, 2000,
  `doi:10.1515/9783110803662`.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge Studies in Advanced Mathematics **36**, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511623608`, ISBN 978-0-521-41134-9.
* A. Beligiannis, *Cohen–Macaulay modules, (co)torsion pairs and virtually Gorenstein algebras*,
  J. Algebra **288** (2005), 137–211, `doi:10.1016/j.jalgebra.2005.02.022`.
* O. Iyama, *Higher-dimensional Auslander–Reiten theory on maximal orthogonal subcategories*,
  Adv. Math. **210** (2007), 22–50, `doi:10.1016/j.aim.2006.06.002`.

## Tags

Gorenstein projective module, Cohen–Macaulay finite, Nakayama ring, maximal orthogonal
subcategory, cluster tilting
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti

universe w v u

/-! ### 1. Regular Left `Ext`-Orthogonal Subcategory `𝒞` -/

namespace PaperLib

section ExtLeftOrthogonalRegular

variable (A : Type u) [Ring A]

/-- The full subcategory `𝒞` of finitely generated left `A`-modules `M` satisfying
$\mathrm{Ext}^i_A(M, A) = 0$ for every $i \ge 1$. -/
@[expose]
def extLeftOrthogonalRegular : ObjectProperty (ModuleCat.{u} A) :=
  fun M ↦ Module.Finite A M ∧ ∀ (k : ℕ) (e : Ext.{u} M (ModuleCat.of A A) (k + 1)), e = 0

variable {A}

/-- Definitional characterization of `PaperLib.extLeftOrthogonalRegular`. -/
theorem extLeftOrthogonalRegular_def (M : ModuleCat.{u} A) :
    extLeftOrthogonalRegular A M =
      (Module.Finite A M ∧ ∀ (k : ℕ) (e : Ext.{u} M (ModuleCat.of A A) (k + 1)), e = 0) :=
  rfl

/-- Membership characterization for `PaperLib.extLeftOrthogonalRegular`. -/
@[grind =]
theorem mem_extLeftOrthogonalRegular_iff (M : ModuleCat.{u} A) :
    extLeftOrthogonalRegular A M ↔
      Module.Finite A M ∧ ∀ (k : ℕ) (e : Ext.{u} M (ModuleCat.of A A) (k + 1)), e = 0 :=
  Iff.rfl

/-- Every module in `PaperLib.extLeftOrthogonalRegular A` is finitely generated. -/
theorem extLeftOrthogonalRegular_finite {M : ModuleCat.{u} A}
    (hM : extLeftOrthogonalRegular A M) : Module.Finite A M :=
  hM.1

/-- Every module in `PaperLib.extLeftOrthogonalRegular A` has vanishing positive `Ext` into `A`. -/
theorem extLeftOrthogonalRegular_ext_eq_zero {M : ModuleCat.{u} A}
    (hM : extLeftOrthogonalRegular A M) (k : ℕ) (e : Ext.{u} M (ModuleCat.of A A) (k + 1)) :
    e = 0 :=
  hM.2 k e

/-- Every Gorenstein projective module lies in `PaperLib.extLeftOrthogonalRegular A`. -/
theorem IsGorensteinProjective.extLeftOrthogonalRegular {M : ModuleCat.{u} A}
    (hM : IsGorensteinProjective A M) : extLeftOrthogonalRegular A M :=
  ⟨hM.finite, fun _ e ↦ hM.ext_eq_zero (ModuleCat.of A A) e⟩

/-- Every finitely generated projective module lies in `PaperLib.extLeftOrthogonalRegular A`. -/
theorem extLeftOrthogonalRegular_of_projective (P : ModuleCat.{u} A) [Module.Finite A P]
    [Projective P] : extLeftOrthogonalRegular A P :=
  ⟨inferInstance, fun _ e ↦ Ext.eq_zero_of_projective e⟩

private theorem extLeftOrthogonalRegular_ext_eq_zero_of_iso {M N : ModuleCat.{u} A}
    (e : M ≅ N) (h : ∀ (k : ℕ) (x : Ext.{u} M (ModuleCat.of A A) (k + 1)), x = 0)
    (k : ℕ) (x : Ext.{u} N (ModuleCat.of A A) (k + 1)) : x = 0 :=
  ext_eq_zero_of_iso e.symm (h k) x

instance : (extLeftOrthogonalRegular A).IsClosedUnderIsomorphisms where
  of_iso e h :=
    have : Module.Finite A _ := h.1
    ⟨Module.Finite.equiv e.toLinearEquiv, extLeftOrthogonalRegular_ext_eq_zero_of_iso e h.2⟩

instance : (extLeftOrthogonalRegular A).ContainsZero where
  exists_zero :=
    ⟨ModuleCat.of A PUnit.{u + 1},
      ModuleCat.isZero_of_subsingleton (ModuleCat.of A PUnit.{u + 1}),
      ⟨inferInstance, fun _ _ ↦
        (subsingleton_ext_of_isZero_left
          (ModuleCat.isZero_of_subsingleton (ModuleCat.of A PUnit.{u + 1})) _ _).elim _ _⟩⟩

instance : (extLeftOrthogonalRegular A).IsStableUnderRetracts where
  of_retract r hY :=
    have : Module.Finite A _ := hY.1
    have hXfin : Module.Finite A _ :=
      Module.Finite.of_surjective r.r.hom fun x ↦
        ⟨r.i.hom x, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom r.retract) x⟩
    ⟨hXfin, fun k ↦ (ObjectProperty.posExtLeftOrthogonalObj_iff (ModuleCat.of A A) _).mp
      ((ObjectProperty.posExtLeftOrthogonalObj (ModuleCat.of A A)).prop_of_retract r
        ((ObjectProperty.posExtLeftOrthogonalObj_iff (ModuleCat.of A A) _).mpr hY.2)) k⟩

instance : (extLeftOrthogonalRegular A).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN ↦
    have : Module.Finite A M := hM.1
    have : Module.Finite A N := hN.1
    let MN : ModuleCat.{u} A := M ⊞ N
    have hMNfin : Module.Finite A MN :=
      Module.Finite.equiv (ModuleCat.biprodIsoProd M N).symm.toLinearEquiv
    ⟨hMNfin, fun k ↦ (ObjectProperty.posExtLeftOrthogonalObj_iff (ModuleCat.of A A) MN).mp
      ((ObjectProperty.posExtLeftOrthogonalObj (ModuleCat.of A A)).prop_biprod
        ((ObjectProperty.posExtLeftOrthogonalObj_iff (ModuleCat.of A A) M).mpr hM.2)
        ((ObjectProperty.posExtLeftOrthogonalObj_iff (ModuleCat.of A A) N).mpr hN.2)) k⟩

private theorem moduleFinite_of_shortExact {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h₁ : Module.Finite A S.X₁) (h₃ : Module.Finite A S.X₃) : Module.Finite A S.X₂ := by
  have h1' : Module.Finite A (LinearMap.range S.f.hom) :=
    Module.Finite.of_surjective S.f.hom.rangeRestrict S.f.hom.surjective_rangeRestrict
  have hker : LinearMap.ker S.g.hom = LinearMap.range S.f.hom :=
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact).linearMap_ker_eq
  have heq : (S.X₂ ⧸ LinearMap.range S.f.hom) ≃ₗ[A] S.X₃ :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective S.g.hom hS.moduleCat_surjective_g)
  have h3' : Module.Finite A (S.X₂ ⧸ LinearMap.range S.f.hom) := Module.Finite.equiv heq.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.range S.f.hom)

/-- `PaperLib.extLeftOrthogonalRegular A` is closed under extensions in `ModuleCat.{u} A`. -/
theorem isExtensionClosed_extLeftOrthogonalRegular :
    (ExactStructure.abelian (ModuleCat.{u} A)).IsExtensionClosed (extLeftOrthogonalRegular A) :=
  (ExactStructure.isExtensionClosed_abelian_iff (extLeftOrthogonalRegular A)).mpr
    ⟨fun {S} hS h₁ h₃ ↦
      ⟨moduleFinite_of_shortExact hS h₁.1 h₃.1,
        fun k ↦ (ObjectProperty.posExtLeftOrthogonalObj_iff (ModuleCat.of A A) S.X₂).mp
          ((ObjectProperty.posExtLeftOrthogonalObj (ModuleCat.of A A)).prop_X₂_of_shortExact hS
            ((ObjectProperty.posExtLeftOrthogonalObj_iff (ModuleCat.of A A) S.X₁).mpr h₁.2)
            ((ObjectProperty.posExtLeftOrthogonalObj_iff (ModuleCat.of A A) S.X₃).mpr h₃.2)) k⟩⟩

/-- For `M ∈ 𝒞` (`extLeftOrthogonalRegular A M`) and any finitely generated projective module `Q`,
$\mathrm{Ext}^i_A(M, Q) = 0$ for all $i \ge 1$. -/
theorem extLeftOrthogonalRegular_ext_projective_eq_zero {M : ModuleCat.{u} A}
    (hM : extLeftOrthogonalRegular A M) (Q : ModuleCat.{u} A) [Module.Finite A Q] [Projective Q]
    {k : ℕ} (e : Ext.{u} M Q (k + 1)) : e = 0 := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A Q
  let F : ModuleCat.{u} A := ModuleCat.of A (Fin n → A)
  have : Epi (ModuleCat.ofHom π) := (ModuleCat.epi_iff_surjective _).mpr hπ
  let s : Q ⟶ F := Projective.factorThru (𝟙 Q) (ModuleCat.ofHom π)
  have hs : s ≫ ModuleCat.ofHom π = 𝟙 Q := Projective.factorThru_comp _ _
  have hF0 : ∀ x : Ext.{u} M F (k + 1), x = 0 := fun x ↦ by
    let P : Fin n → ModuleCat.{u} A := fun _ ↦ ModuleCat.of A A
    let eF : F ≅ biproduct P := (ModuleCat.biproductIsoPi P).symm
    apply (extAddEquivOfIso (Iso.refl M) eF (k + 1)).injective
    rw [map_zero]
    apply (Ext.addEquivBiproduct M (biproduct.isBilimit P) (k + 1)).injective
    rw [map_zero]
    ext i
    exact hM.2 k _
  rw [← e.comp_mk₀_id, ← hs, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    hF0 (e.comp (Ext.mk₀ s) (add_zero (k + 1))), Ext.zero_comp]

end ExtLeftOrthogonalRegular

/-! ### 2. CM-Finite Rings -/

section CMFinite

variable (A : Type u) [Ring A]

/-- A ring `A` is **CM-finite** (of finite Cohen–Macaulay type) if there are only finitely many
isomorphism classes of indecomposable finitely generated Gorenstein projective left `A`-modules (in
universe `w`). -/
@[expose]
def IsCMFinite : Prop :=
  Finite (Skeleton (ObjectProperty.FullSubcategory
    fun M : ModuleCat.{w} A ↦ IsGorensteinProjective.{w} A M ∧ Indecomposable M))

variable {A}

/-- Definitional equation for `PaperLib.IsCMFinite`. -/
theorem isCMFinite_def :
    IsCMFinite.{w} A =
      Finite (Skeleton (ObjectProperty.FullSubcategory
        fun M : ModuleCat.{w} A ↦ IsGorensteinProjective.{w} A M ∧ Indecomposable M)) :=
  rfl

/-- Unfolding characterization of `PaperLib.IsCMFinite`. -/
@[grind =]
theorem isCMFinite_iff :
    IsCMFinite.{w} A ↔
      Finite (Skeleton (ObjectProperty.FullSubcategory
        fun M : ModuleCat.{w} A ↦ IsGorensteinProjective.{w} A M ∧ Indecomposable M)) :=
  Iff.rfl

/-- If `P ≤ Q` on `ObjectProperty C`, the induced map on skeletons is injective, so finiteness of
isomorphism classes passes from `Q` to `P`. -/
theorem finite_skeleton_of_le {C : Type*} [Category* C] {P Q : ObjectProperty C} (hPQ : P ≤ Q)
    (hQ : Finite (Skeleton Q.FullSubcategory)) : Finite (Skeleton P.FullSubcategory) := by
  let lift : Skeleton P.FullSubcategory → Skeleton Q.FullSubcategory :=
    P.skeletonLift (fun X ↦ toSkeleton ⟨X.obj, hPQ X.obj X.property⟩)
      fun X Y hiso ↦
        (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso Q
          (hPQ X.obj X.property) (hPQ Y.obj Y.property)).mpr hiso
  have hinj : Function.Injective lift := by
    intro a b hab
    rw [← toSkeleton_fromSkeleton_obj a, ← toSkeleton_fromSkeleton_obj b] at hab ⊢
    simp only [lift, ObjectProperty.skeletonLift_toSkeleton] at hab
    have hiso := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso Q _ _).mp hab
    exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P _ _).mpr hiso
  exact @Finite.of_injective _ _ hQ lift hinj

/-- A ring `A` is CM-finite as soon as every indecomposable Gorenstein projective module is
isomorphic to a member of a fixed finite set of modules. -/
theorem isCMFinite_of_forall_exists_iso {S : Set (ModuleCat.{w} A)} (hS : S.Finite)
    (h : ∀ M : ModuleCat.{w} A, IsGorensteinProjective.{w} A M → Indecomposable M →
      ∃ Q ∈ S, Nonempty (M ≅ Q)) :
    IsCMFinite.{w} A := by
  rw [isCMFinite_iff]
  let P : ObjectProperty (ModuleCat.{w} A) :=
    fun M ↦ IsGorensteinProjective.{w} A M ∧ Indecomposable M
  have := hS.to_subtype
  have hrep (x : Skeleton P.FullSubcategory) :=
    h ((fromSkeleton P.FullSubcategory).obj x).obj ((fromSkeleton _).obj x).property.1
      ((fromSkeleton _).obj x).property.2
  choose q hq he using hrep
  refine Finite.of_injective (fun x ↦ (⟨q x, hq x⟩ : S)) fun x y hxy ↦ ?_
  have hxy' : q x = q y := congrArg Subtype.val hxy
  obtain ⟨ex⟩ := he x
  obtain ⟨ey⟩ := he y
  let e : ((fromSkeleton P.FullSubcategory).obj x).obj ≅ ((fromSkeleton _).obj y).obj :=
    ex ≪≫ eqToIso hxy' ≪≫ ey.symm
  exact skeleton_skeletal _ ⟨(fromSkeleton _).preimageIso (P.fullyFaithfulι.preimageIso e)⟩

/-- Every representation-finite ring is CM-finite. -/
theorem IsRepresentationFinite.isCMFinite (h : IsRepresentationFinite.{w} A) :
    IsCMFinite.{w} A := by
  rw [isCMFinite_iff]
  rw [isRepresentationFinite_iff] at h
  exact finite_skeleton_of_le (fun _ hM ↦ ⟨hM.1.finite, hM.2⟩) h

/-- CM-finiteness implies finiteness of isomorphism classes of self-orthogonal indecomposable
Gorenstein projective modules. -/
theorem IsCMFinite.finite_skeleton_selfOrthogonal (h : IsCMFinite.{w} A) :
    Finite (Skeleton (ObjectProperty.FullSubcategory
      fun M : ModuleCat.{w} A ↦
        IsGorensteinProjective.{w} A M ∧ IsSelfOrthogonal M ∧ Indecomposable M)) := by
  rw [isCMFinite_iff] at h
  exact finite_skeleton_of_le (fun _ hM ↦ ⟨hM.1, hM.2.2⟩) h

end CMFinite

/-- Every semisimple ring is CM-finite in every module universe `w`: every module over a
semisimple ring is projective, and a left Artinian ring has only finitely many isomorphism classes
of indecomposable projectives. -/
theorem isCMFinite_of_isSemisimpleRing (A : Type u) [Ring A] [IsSemisimpleRing A] :
    IsCMFinite.{w} A := by
  rw [isCMFinite_iff]
  obtain ⟨n, e, he, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent A
  let P : ObjectProperty (ModuleCat.{w} A) :=
    fun M ↦ IsGorensteinProjective.{w} A M ∧ Indecomposable M
  have hrep : ∀ x : Skeleton P.FullSubcategory,
      ∃ i : Fin n, Nonempty (((fromSkeleton P.FullSubcategory).obj x).obj ≃ₗ[A]
        (Ideal.span {e i} : Ideal A)) := fun x ↦ by
    have : Module.Projective A ((fromSkeleton P.FullSubcategory).obj x).obj :=
      Module.projective_of_isSemisimpleRing A _
    exact he.exists_linearEquiv_span_singleton_of_isIndecomposableModule hprim
      ((indecomposable_iff_isIndecomposableModule _).mp
        ((fromSkeleton P.FullSubcategory).obj x).property.2)
  choose f hf using hrep
  refine Finite.of_injective f fun x y hxy ↦ ?_
  obtain ⟨φx⟩ := hf x
  obtain ⟨φy⟩ := hf y
  rw [hxy] at φx
  exact skeleton_skeletal _ ⟨(fromSkeleton _).preimageIso
    (P.fullyFaithfulι.preimageIso (φx.trans φy.symm).toModuleIso)⟩

/-! ### 3. Nakayama Rings -/

namespace Ring

section Defs

variable (A : Type u) [Ring A]

/-- A ring `A` is a **Nakayama ring** (generalized uniserial) if it is two-sided Artinian
(`IsArtinianRing A` and `IsArtinianRing Aᵐᵒᵖ`) and every indecomposable finitely generated
projective left `A`-module and every indecomposable finitely generated projective right `A`-module
is uniserial (`Module.IsUniserial`). -/
class IsNakayama : Prop where
  /-- A Nakayama ring is left Artinian. -/
  isArtinianRing : IsArtinianRing A := by infer_instance
  /-- A Nakayama ring is right Artinian (`IsArtinianRing Aᵐᵒᵖ`). -/
  isArtinianRing_op : IsArtinianRing Aᵐᵒᵖ := by infer_instance
  /-- Every indecomposable finitely generated projective left `A`-module is uniserial. -/
  isUniserial_left : ∀ P : ModuleCat.{u} A,
    Module.Finite A P → Projective P → Indecomposable P → Module.IsUniserial A P
  /-- Every indecomposable finitely generated projective right `A`-module is uniserial. -/
  isUniserial_right : ∀ P : ModuleCat.{u} Aᵐᵒᵖ,
    Module.Finite Aᵐᵒᵖ P → Projective P → Indecomposable P → Module.IsUniserial Aᵐᵒᵖ P

attribute [instance] IsNakayama.isArtinianRing IsNakayama.isArtinianRing_op

/-- Unfolding characterization of `PaperLib.Ring.IsNakayama`. -/
theorem isNakayama_iff :
    IsNakayama A ↔
      IsArtinianRing A ∧ IsArtinianRing Aᵐᵒᵖ ∧
      (∀ P : ModuleCat.{u} A,
        Module.Finite A P → Projective P → Indecomposable P → Module.IsUniserial A P) ∧
      (∀ P : ModuleCat.{u} Aᵐᵒᵖ,
        Module.Finite Aᵐᵒᵖ P → Projective P → Indecomposable P → Module.IsUniserial Aᵐᵒᵖ P) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩,
    fun ⟨hArt, hArtOp, hL, hR⟩ ↦
      { isArtinianRing := hArt
        isArtinianRing_op := hArtOp
        isUniserial_left := hL
        isUniserial_right := hR }⟩

end Defs

section OppositeAndEquiv

private theorem isNakayama_of_ringEquiv {A B : Type u} [Ring A] [Ring B] (σ : A ≃+* B)
    (hA : IsNakayama A) : IsNakayama B := by
  have := hA.isArtinianRing
  have := hA.isArtinianRing_op
  let e : ModuleCat.{u} B ≌ ModuleCat.{u} A :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv σ
  let eOp : ModuleCat.{u} Bᵐᵒᵖ ≌ ModuleCat.{u} Aᵐᵒᵖ :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.op σ)
  have hLeft : ∀ P : ModuleCat.{u} B,
      Module.Finite B P → Projective P → Indecomposable P → Module.IsUniserial B P := by
    intro P hfin hproj hind
    have hfinA : Module.Finite A (e.functor.obj P) := (e.finite_functor_obj_iff P).mpr hfin
    have hprojA : Projective (e.functor.obj P) := (e.map_projective_iff P).mpr hproj
    have hindA : Indecomposable (e.functor.obj P) :=
      e.functor.indecomposable_obj_of_map_bijective hind
        ⟨fun _ _ h ↦ e.functor.map_injective h, e.functor.map_surjective⟩
    have huniA := hA.isUniserial_left (e.functor.obj P) hfinA hprojA hindA
    have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
    let idMap : e.functor.obj P →ₛₗ[σ.toRingHom] P :=
      { toFun := id
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact (idMap.isUniserial_iff_of_bijective Function.bijective_id).mp huniA
  refine
    { isArtinianRing := σ.isArtinianRing
      isArtinianRing_op := (RingEquiv.op σ).isArtinianRing
      isUniserial_left := hLeft
      isUniserial_right := fun P hfin hproj hind ↦ ?_ }
  have hfinA : Module.Finite Aᵐᵒᵖ (eOp.functor.obj P) := (eOp.finite_functor_obj_iff P).mpr hfin
  have hprojA : Projective (eOp.functor.obj P) := (eOp.map_projective_iff P).mpr hproj
  have hindA : Indecomposable (eOp.functor.obj P) :=
    eOp.functor.indecomposable_obj_of_map_bijective hind
      ⟨fun _ _ h ↦ eOp.functor.map_injective h, eOp.functor.map_surjective⟩
  have huniA := hA.isUniserial_right (eOp.functor.obj P) hfinA hprojA hindA
  have : RingHomSurjective (RingEquiv.op σ).toRingHom := ⟨(RingEquiv.op σ).surjective⟩
  let idMap : eOp.functor.obj P →ₛₗ[(RingEquiv.op σ).toRingHom] P :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (idMap.isUniserial_iff_of_bijective Function.bijective_id).mp huniA

/-- Opposite symmetry of `PaperLib.Ring.IsNakayama`: `Aᵐᵒᵖ` is Nakayama if and only if `A` is
Nakayama. -/
theorem isNakayama_mulOpposite_iff (A : Type u) [Ring A] : IsNakayama Aᵐᵒᵖ ↔ IsNakayama A := by
  constructor
  · intro h
    have := h.isArtinianRing_op
    let eOp : ModuleCat.{u} A ≌ ModuleCat.{u} Aᵐᵒᵖᵐᵒᵖ :=
      ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.opOp A).symm
    have hLeft : ∀ P : ModuleCat.{u} A,
        Module.Finite A P → Projective P → Indecomposable P → Module.IsUniserial A P := by
      intro P hfin hproj hind
      have huni := h.isUniserial_right (eOp.functor.obj P)
        ((eOp.finite_functor_obj_iff P).mpr hfin) ((eOp.map_projective_iff P).mpr hproj)
        (eOp.functor.indecomposable_obj_of_map_bijective hind
          ⟨fun _ _ h ↦ eOp.functor.map_injective h, eOp.functor.map_surjective⟩)
      have : RingHomSurjective (RingEquiv.opOp A).symm.toRingHom :=
        ⟨(RingEquiv.opOp A).symm.surjective⟩
      let idMap : eOp.functor.obj P →ₛₗ[(RingEquiv.opOp A).symm.toRingHom] P :=
        { toFun := id
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact (idMap.isUniserial_iff_of_bijective Function.bijective_id).mp huni
    exact
      { isArtinianRing := (RingEquiv.opOp A).symm.isArtinianRing
        isArtinianRing_op := h.isArtinianRing
        isUniserial_left := hLeft
        isUniserial_right := h.isUniserial_left }
  · intro h
    have := h.isArtinianRing
    refine
      { isArtinianRing := h.isArtinianRing_op
        isArtinianRing_op := (RingEquiv.opOp A).isArtinianRing
        isUniserial_left := h.isUniserial_right
        isUniserial_right := fun P hfin hproj hind ↦ ?_ }
    exact (isNakayama_of_ringEquiv (RingEquiv.opOp A) h).isUniserial_left P hfin hproj hind

end OppositeAndEquiv

end Ring

namespace RingEquiv

/-- Being a Nakayama ring is invariant under ring isomorphism. -/
theorem isNakayama_iff {A B : Type u} [Ring A] [Ring B] (σ : A ≃+* B) :
    Ring.IsNakayama A ↔ Ring.IsNakayama B :=
  ⟨fun h ↦ Ring.isNakayama_of_ringEquiv σ h, fun h ↦ Ring.isNakayama_of_ringEquiv σ.symm h⟩

end RingEquiv

namespace Ring

private theorem isPrimitiveIdempotent_op {A : Type u} [Ring A] {e : A}
    (he : TauCeti.IsPrimitiveIdempotent e) :
    TauCeti.IsPrimitiveIdempotent (MulOpposite.op e) where
  isIdempotentElem := by rw [IsIdempotentElem, ← MulOpposite.op_mul, he.isIdempotentElem.eq]
  ne_zero h := he.ne_zero ((MulOpposite.op_eq_zero_iff _).mp h)
  eq_zero_or_eq_zero_of_add {e₁ e₂} h₁ h₂ h₁₂ h₂₁ hsum := by
    have hu₁ : IsIdempotentElem e₁.unop := by
      rw [IsIdempotentElem, ← MulOpposite.unop_mul, h₁.eq]
    have hu₂ : IsIdempotentElem e₂.unop := by
      rw [IsIdempotentElem, ← MulOpposite.unop_mul, h₂.eq]
    have hu12 : e₁.unop * e₂.unop = 0 := by
      rw [← MulOpposite.unop_mul, h₂₁, MulOpposite.unop_zero]
    have hu21 : e₂.unop * e₁.unop = 0 := by
      rw [← MulOpposite.unop_mul, h₁₂, MulOpposite.unop_zero]
    have husum : e₁.unop + e₂.unop = e := by
      rw [← MulOpposite.unop_add, hsum, MulOpposite.unop_op]
    exact (he.eq_zero_or_eq_zero_of_add hu₁ hu₂ hu12 hu21 husum).imp
      (fun h ↦ by rw [← MulOpposite.op_unop e₁, h, MulOpposite.op_zero])
      (fun h ↦ by rw [← MulOpposite.op_unop e₂, h, MulOpposite.op_zero])

/-- Over a two-sided Artinian ring `A`, `PaperLib.Ring.IsNakayama A` can be checked on any fixed
complete family of primitive orthogonal idempotents on both sides. -/
theorem isNakayama_iff_of_complete_primitive {A : Type u} [Ring A] [IsArtinianRing A]
    [IsArtinianRing Aᵐᵒᵖ] {ι : Type*} [Fintype ι] {e : ι → A}
    (he : CompleteOrthogonalIdempotents e) (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i)) :
    IsNakayama A ↔
      (∀ i, Module.IsUniserial A (Ideal.span {e i} : Ideal A)) ∧
      (∀ i, Module.IsUniserial Aᵐᵒᵖ (Ideal.span {MulOpposite.op (e i)} : Ideal Aᵐᵒᵖ)) := by
  have heOp : CompleteOrthogonalIdempotents (MulOpposite.op ∘ e) := he.op
  have hprimOp : ∀ i, TauCeti.IsPrimitiveIdempotent ((MulOpposite.op ∘ e) i) :=
    fun i ↦ isPrimitiveIdempotent_op (hprim i)
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hL, hR⟩ ↦
    { isArtinianRing := inferInstance
      isArtinianRing_op := inferInstance
      isUniserial_left := fun P _ hproj hind ↦ ?_
      isUniserial_right := fun P _ hproj hind ↦ ?_ }⟩
  · have := (he.idem i).projective_span_singleton
    let M := ModuleCat.of A (Ideal.span {e i} : Ideal A)
    have hPproj : Projective M := ModuleCat.projective_of_categoryTheory_projective M
    have hPind : Indecomposable M :=
      (TauCeti.indecomposable_iff_isIndecomposableModule M).mpr (hprim i).isIndecomposableModule
    exact h.isUniserial_left M inferInstance hPproj hPind
  · have : Module.Projective Aᵐᵒᵖ (Ideal.span {MulOpposite.op (e i)} : Ideal Aᵐᵒᵖ) :=
      (hprimOp i).isIdempotentElem.projective_span_singleton
    let M := ModuleCat.of Aᵐᵒᵖ (Ideal.span {MulOpposite.op (e i)} : Ideal Aᵐᵒᵖ)
    have hPproj : Projective M := ModuleCat.projective_of_categoryTheory_projective M
    have hPind : Indecomposable M :=
      (TauCeti.indecomposable_iff_isIndecomposableModule M).mpr (hprimOp i).isIndecomposableModule
    exact h.isUniserial_right M inferInstance hPproj hPind
  · have := ModuleCat.projective_of_categoryTheory_projective P
    obtain ⟨i, ⟨φ⟩⟩ := he.exists_linearEquiv_span_singleton_of_isIndecomposableModule hprim
      ((TauCeti.indecomposable_iff_isIndecomposableModule P).mp hind)
    exact (φ.isUniserial_iff).mpr (hL i)
  · have := ModuleCat.projective_of_categoryTheory_projective P
    obtain ⟨i, ⟨φ⟩⟩ := heOp.exists_linearEquiv_span_singleton_of_isIndecomposableModule hprimOp
      ((TauCeti.indecomposable_iff_isIndecomposableModule P).mp hind)
    exact (φ.isUniserial_iff).mpr (hR i)

/-- Every division ring is a Nakayama ring. -/
instance instIsNakayamaOfIsDivisionRing (D : Type u) [DivisionRing D] : IsNakayama D := by
  have isSimpleOfIndec {R : Type u} [DivisionRing R] (P : ModuleCat.{u} R)
      (hind : Indecomposable P) : IsSimpleModule R P := by
    rw [isSimpleModule_iff]
    have hnt : Nontrivial P :=
      (not_subsingleton_iff_nontrivial.mp ((ModuleCat.isZero_iff_subsingleton.not).mp hind.1))
    refine ⟨fun N ↦ ?_⟩
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl N
    have he := ((TauCeti.indecomposable_iff_isIndecomposableModule P).mp hind).eq_bot_or_eq_bot hK
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simpa using hK.sup_eq_top)
  refine
    { isArtinianRing := inferInstance
      isArtinianRing_op := inferInstance
      isUniserial_left := fun P _ _ hind ↦ by
        have := isSimpleOfIndec P hind
        exact Module.IsUniserial.of_isSimpleModule
      isUniserial_right := fun P _ _ hind ↦ by
        have := isSimpleOfIndec P hind
        exact Module.IsUniserial.of_isSimpleModule }

/- Non-Artinian sharpness checks: `ℤ`, `ℕ → ZMod 2`, and the discrete valuation ring `ℤ_{(2)}`
are not Nakayama rings. -/

example : ¬ IsNakayama ℤ :=
  fun h ↦ have := h.isArtinianRing; not_isArtinianRing_int inferInstance

example : ¬ IsNakayama (ℕ → ZMod 2) := by
  intro h
  have := h.isArtinianRing
  let I : ℕ →o Ideal (ℕ → ZMod 2) :=
    { toFun := fun n ↦
        { carrier := {f | ∀ k ≥ n, f k = 0}
          add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
          zero_mem' := fun _ _ ↦ rfl
          smul_mem' := fun c f hf k hk ↦ by simp [hf k hk] }
      monotone' := fun m n hmn f hf k hk ↦ hf k (le_trans hmn hk) }
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition I
  have hmem : (Pi.single n 1 : ℕ → ZMod 2) ∈ I (n + 1) := fun k hk ↦
    Pi.single_eq_of_ne (by omega) 1
  rw [← hn (n + 1) (Nat.le_succ n)] at hmem
  have h0 := hmem n le_rfl
  simp at h0

example : ∃ _ : (Ideal.span {(2 : ℤ)}).IsPrime,
    ¬ IsNakayama (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)]
    exact Int.prime_iff_natAbs_prime.mpr (by decide)
  refine ⟨hp, fun h ↦ ?_⟩
  have := h.isArtinianRing
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let R := Localization.AtPrime P
  let I : ℕ →o (Ideal R)ᵒᵈ :=
    { toFun := fun n ↦ OrderDual.toDual (Ideal.span {(algebraMap ℤ R 2) ^ n})
      monotone' := fun m n hmn ↦ OrderDual.toDual_le_toDual.mpr
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hmn)) }
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition I
  have hmem : (algebraMap ℤ R 2) ^ n ∈
      (Ideal.span {(algebraMap ℤ R 2) ^ (n + 1)} : Ideal R) := by
    have heq : (Ideal.span {(algebraMap ℤ R 2) ^ (n + 1)} : Ideal R) =
        Ideal.span {(algebraMap ℤ R 2) ^ n} :=
      congrArg OrderDual.ofDual (hn (n + 1) (Nat.le_succ n)).symm
    rw [heq]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl q
  have hq' : algebraMap ℤ R ((2 : ℤ) ^ n) * algebraMap ℤ R b =
      algebraMap ℤ R ((2 : ℤ) ^ (n + 1) * a) := by
    have h1 := congrArg (· * algebraMap ℤ R b) hq
    dsimp only at h1
    rw [← map_pow, mul_assoc, IsLocalization.mk'_spec R a b, ← map_pow, ← map_mul] at h1
    exact h1
  have hmul : algebraMap ℤ R ((2 : ℤ) ^ n * (b : ℤ) - (2 : ℤ) ^ (n + 1) * a) = 0 := by
    rw [map_sub, sub_eq_zero, map_mul]
    exact hq'
  rw [IsLocalization.map_eq_zero_iff P.primeCompl R] at hmul
  obtain ⟨⟨c, hc⟩, hc0⟩ := hmul
  have hc0' : c * ((b : ℤ) * 2 ^ n) = c * (2 ^ (n + 1) * a) := by
    change c * (2 ^ n * (b : ℤ) - 2 ^ (n + 1) * a) = 0 at hc0
    linear_combination hc0
  have hpow0 : (2 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by decide)
  have hcb : c * (b : ℤ) = 2 * (c * a) := by
    have h1 : (c * (b : ℤ) - 2 * (c * a)) * (2 : ℤ) ^ n = 0 := by
      calc (c * (b : ℤ) - 2 * (c * a)) * (2 : ℤ) ^ n
        _ = c * ((b : ℤ) * 2 ^ n) - c * (2 ^ (n + 1) * a) := by ring
        _ = 0 := sub_eq_zero.mpr hc0'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hpow0)
  have hmem2 : c * (b : ℤ) ∈ P := Ideal.mem_span_singleton.mpr ⟨c * a, hcb⟩
  rcases hp.mem_or_mem hmem2 with hc2 | hb2
  · exact hc hc2
  · exact b.2 hb2

end Ring

/-! ### 4. Maximal `n`-Orthogonal Subcategories -/

section MaximalOrthogonalScope

open ModuleCat (of isFG isFG_iff projective_of_categoryTheory_projective isZero_of_subsingleton)

namespace ModuleCat

section MaximalOrthogonal

variable {A : Type u} [Ring A]

/-- The finite-generation right `n`-orthogonal $\mathcal{C}^{\perp_n} \cap \mathrm{mod}\,A$
(`finExtRightOrthogonal C n`) of an object property `C` on `ModuleCat.{u} A`: finitely generated
modules `X` with $\mathrm{Ext}^i_A(Y, X) = 0$ for all `1 ≤ i ≤ n` and `Y ∈ C`. -/
@[expose]
def finExtRightOrthogonal (C : ObjectProperty (_root_.ModuleCat.{u} A)) (n : ℕ) :
    ObjectProperty (_root_.ModuleCat.{u} A) :=
  fun X ↦ Module.Finite A X ∧
    ∀ (i : ℕ), 1 ≤ i → i ≤ n → ∀ ⦃Y : _root_.ModuleCat.{u} A⦄, C Y → ∀ e : Ext.{u} Y X i, e = 0

/-- Definitional equation for `PaperLib.ModuleCat.finExtRightOrthogonal`. -/
theorem finExtRightOrthogonal_def (C : ObjectProperty (_root_.ModuleCat.{u} A)) (n : ℕ)
    (X : _root_.ModuleCat.{u} A) :
    finExtRightOrthogonal C n X =
      (Module.Finite A X ∧
        ∀ (i : ℕ), 1 ≤ i → i ≤ n →
          ∀ ⦃Y : _root_.ModuleCat.{u} A⦄, C Y → ∀ e : Ext.{u} Y X i, e = 0) :=
  rfl

/-- Membership characterization for `PaperLib.ModuleCat.finExtRightOrthogonal`. -/
@[grind =]
theorem mem_finExtRightOrthogonal_iff (C : ObjectProperty (_root_.ModuleCat.{u} A)) (n : ℕ)
    (X : _root_.ModuleCat.{u} A) :
    finExtRightOrthogonal C n X ↔
      Module.Finite A X ∧
        ∀ (i : ℕ), 1 ≤ i → i ≤ n →
          ∀ ⦃Y : _root_.ModuleCat.{u} A⦄, C Y → ∀ e : Ext.{u} Y X i, e = 0 :=
  Iff.rfl

/-- The finite-generation left `n`-orthogonal ${}^{\perp_n}\mathcal{C} \cap \mathrm{mod}\,A$
(`finExtLeftOrthogonal C n`) of an object property `C` on `ModuleCat.{u} A`: finitely generated
modules `X` with $\mathrm{Ext}^i_A(X, Y) = 0$ for all `1 ≤ i ≤ n` and `Y ∈ C`. -/
@[expose]
def finExtLeftOrthogonal (C : ObjectProperty (_root_.ModuleCat.{u} A)) (n : ℕ) :
    ObjectProperty (_root_.ModuleCat.{u} A) :=
  fun X ↦ Module.Finite A X ∧
    ∀ (i : ℕ), 1 ≤ i → i ≤ n → ∀ ⦃Y : _root_.ModuleCat.{u} A⦄, C Y → ∀ e : Ext.{u} X Y i, e = 0

/-- Definitional equation for `PaperLib.ModuleCat.finExtLeftOrthogonal`. -/
theorem finExtLeftOrthogonal_def (C : ObjectProperty (_root_.ModuleCat.{u} A)) (n : ℕ)
    (X : _root_.ModuleCat.{u} A) :
    finExtLeftOrthogonal C n X =
      (Module.Finite A X ∧
        ∀ (i : ℕ), 1 ≤ i → i ≤ n →
          ∀ ⦃Y : _root_.ModuleCat.{u} A⦄, C Y → ∀ e : Ext.{u} X Y i, e = 0) :=
  rfl

/-- Membership characterization for `PaperLib.ModuleCat.finExtLeftOrthogonal`. -/
@[grind =]
theorem mem_finExtLeftOrthogonal_iff (C : ObjectProperty (_root_.ModuleCat.{u} A)) (n : ℕ)
    (X : _root_.ModuleCat.{u} A) :
    finExtLeftOrthogonal C n X ↔
      Module.Finite A X ∧
        ∀ (i : ℕ), 1 ≤ i → i ≤ n →
          ∀ ⦃Y : _root_.ModuleCat.{u} A⦄, C Y → ∀ e : Ext.{u} X Y i, e = 0 :=
  Iff.rfl

variable (A) in
/-- A subcategory `C` of finitely generated left `A`-modules is **maximal `n`-orthogonal** if `C`
equals both `finExtRightOrthogonal C n` and `finExtLeftOrthogonal C n` (note: being an
`(n + 1)`-cluster tilting subcategory additionally requires functorial finiteness). -/
@[expose]
def IsMaximalNOrthogonal (C : ObjectProperty (_root_.ModuleCat.{u} A)) (n : ℕ) : Prop :=
  C = finExtRightOrthogonal C n ∧ C = finExtLeftOrthogonal C n

/-- Definitional equation for `PaperLib.ModuleCat.IsMaximalNOrthogonal`. -/
theorem isMaximalNOrthogonal_def (C : ObjectProperty (_root_.ModuleCat.{u} A)) (n : ℕ) :
    IsMaximalNOrthogonal A C n =
      (C = finExtRightOrthogonal C n ∧ C = finExtLeftOrthogonal C n) :=
  rfl

/-- Characterization of `PaperLib.ModuleCat.IsMaximalNOrthogonal`. -/
@[grind =]
theorem isMaximalNOrthogonal_iff (C : ObjectProperty (_root_.ModuleCat.{u} A)) (n : ℕ) :
    IsMaximalNOrthogonal A C n ↔
      C = finExtRightOrthogonal C n ∧ C = finExtLeftOrthogonal C n :=
  Iff.rfl

variable (A) in
/-- A subcategory `C` of `ModuleCat.{u} A` is **projective-injective trivial** if every object of
`C` is isomorphic to a finite direct sum `P ⊞ I` of a finitely generated projective module `P`
and a finitely generated injective module `I`. -/
@[expose]
def IsTrivialOrthogonalSubcategory (C : ObjectProperty (_root_.ModuleCat.{u} A)) : Prop :=
  ∀ ⦃X : _root_.ModuleCat.{u} A⦄, C X →
    ∃ (P I : _root_.ModuleCat.{u} A), Module.Finite A P ∧ Projective P ∧
      Module.Finite A I ∧ Injective I ∧ Nonempty (X ≅ P ⊞ I)

/-- Characterization of `PaperLib.ModuleCat.IsTrivialOrthogonalSubcategory`. -/
theorem isTrivialOrthogonalSubcategory_iff (C : ObjectProperty (_root_.ModuleCat.{u} A)) :
    IsTrivialOrthogonalSubcategory A C ↔
      ∀ ⦃X : _root_.ModuleCat.{u} A⦄, C X →
        ∃ (P I : _root_.ModuleCat.{u} A), Module.Finite A P ∧ Projective P ∧
          Module.Finite A I ∧ Injective I ∧ Nonempty (X ≅ P ⊞ I) :=
  Iff.rfl

/-- Every object of a maximal `n`-orthogonal subcategory is finitely generated. -/
theorem IsMaximalNOrthogonal.finite {C : ObjectProperty (_root_.ModuleCat.{u} A)} {n : ℕ}
    (hC : IsMaximalNOrthogonal A C n) {X : _root_.ModuleCat.{u} A} (hX : C X) :
    Module.Finite A X := by
  rw [hC.1] at hX
  exact hX.1

/-- Every finitely generated projective module belongs to any maximal `n`-orthogonal subcategory. -/
theorem IsMaximalNOrthogonal.mem_of_projective {C : ObjectProperty (_root_.ModuleCat.{u} A)} {n : ℕ}
    (hC : IsMaximalNOrthogonal A C n) (P : _root_.ModuleCat.{u} A) [Module.Finite A P]
    [Projective P] : C P := by
  rw [hC.2]
  refine ⟨inferInstance, fun i hi _ Y _ e ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact Ext.eq_zero_of_projective e

/-- Every finitely generated injective module belongs to any maximal `n`-orthogonal subcategory. -/
theorem IsMaximalNOrthogonal.mem_of_injective {C : ObjectProperty (_root_.ModuleCat.{u} A)} {n : ℕ}
    (hC : IsMaximalNOrthogonal A C n) (I : _root_.ModuleCat.{u} A) [Module.Finite A I]
    [Injective I] : C I := by
  rw [hC.1]
  refine ⟨inferInstance, fun i hi _ Y _ e ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact Ext.eq_zero_of_injective e

end MaximalOrthogonal

/-- Over a semisimple ring `A`, `ModuleCat.isFG A` is a trivial maximal `n`-orthogonal subcategory
for every `n : ℕ`. -/
theorem isMaximalNOrthogonal_isFG_of_isSemisimpleRing (A : Type u) [Ring A] [IsSemisimpleRing A]
    (n : ℕ) :
    IsMaximalNOrthogonal A (isFG.{u} A) n ∧
      IsTrivialOrthogonalSubcategory A (isFG.{u} A) := by
  refine ⟨⟨funext fun X ↦ propext ?_, funext fun X ↦ propext ?_⟩, fun X hX ↦ ?_⟩
  · refine ⟨fun hX ↦ ⟨(isFG_iff X).mp hX, fun i hi _ Y _ e ↦ ?_⟩,
      fun hX ↦ (isFG_iff X).mpr hX.1⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have := Module.projective_of_isSemisimpleRing A Y
    have : Projective Y := projective_of_categoryTheory_projective Y
    exact Ext.eq_zero_of_projective e
  · refine ⟨fun hX ↦ ⟨(isFG_iff X).mp hX, fun i hi _ Y _ e ↦ ?_⟩,
      fun hX ↦ (isFG_iff X).mpr hX.1⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have := Module.projective_of_isSemisimpleRing A X
    have : Projective X := projective_of_categoryTheory_projective X
    exact Ext.eq_zero_of_projective e
  · have : Module.Finite A X := (isFG_iff X).mp hX
    have := Module.projective_of_isSemisimpleRing A X
    have : Projective X := projective_of_categoryTheory_projective X
    have : Injective (of A PUnit.{u + 1}) :=
      (isZero_of_subsingleton (of A PUnit.{u + 1})).injective
    refine ⟨X, of A PUnit.{u + 1}, inferInstance, inferInstance, inferInstance,
      inferInstance, ⟨{ hom := biprod.lift (𝟙 X) 0
                        inv := biprod.fst
                        hom_inv_id := by simp
                        inv_hom_id := by
                          apply biprod.hom_ext
                          · simp
                          · simp [(isZero_of_subsingleton
                              (of A PUnit.{u + 1})).eq_of_tgt _ 0] }⟩⟩

end ModuleCat

end MaximalOrthogonalScope

end PaperLib
