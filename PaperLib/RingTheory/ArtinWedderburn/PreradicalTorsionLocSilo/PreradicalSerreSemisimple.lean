/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import PaperLib.CategoryTheory.Abelian.ModulePreradical
public import PaperLib.CategoryTheory.Localization.Homotopical
public import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
import PaperLib.CategoryTheory.Abelian.TorsionPair
import PaperLib.RingTheory.ArtinWedderburn.DensitySemisimple.JacobsonWedderburn

/-!
# Abelian Preradicals, Serre Quotient Localization, and Semisimple Wedderburn Splitting

This module unifies subfunctors of the identity
(`CategoryTheory.CopointedEndofunctor.IsSubfunctorOfId`),
Stenström preradicals (`CategoryTheory.Abelian.Preradical` and `ModuleCat.ModulePreradical`),
Serre quotient localization (`CategoryTheory.ObjectProperty.isoModSerre` and
`MorphismProperty.HasTwoOutOfSix`), and semisimple Artin--Wedderburn module categories
(`TauCeti.WedderburnPresentation`) under standard Lean axioms.

## Main definitions

* `PaperLib.RingTheory.ArtinWedderburn.preradicalZeroCoker`:
  object class `{X : C | Limits.IsZero (P.cokernelQuotient.toFunctor.obj X)}` of objects on
  which the cokernel quotient of `P` vanishes (`IsIso (P.counit.app X)`).
* `PaperLib.RingTheory.ArtinWedderburn.wedderburnBlockPreradical` and
  `PaperLib.RingTheory.ArtinWedderburn.wedderburnBlockPreradicalOrderIso`:
  explicit module preradical attached to a subset of blocks of `TauCeti.WedderburnPresentation R`
  and full order isomorphism `Set (Fin P.blockCount) ≃o ModuleCat.ModulePreradical.{u, u} R`.

## Main results

* `PaperLib.RingTheory.ArtinWedderburn.preradicalZeroCoker_isSerreClass`,
  `PaperLib.RingTheory.ArtinWedderburn.preradicalZeroCoker_hasTwoOutOfSix`,
  `PaperLib.RingTheory.ArtinWedderburn.preradicalZeroCoker_isHomotopical`, and
  `PaperLib.RingTheory.ArtinWedderburn.preradicalZeroCoker_isLocalizationSaturated`:
  when `P` is a left-exact (`PreservesFiniteLimits`) radical (`P.IsRadical`),
  `preradicalZeroCoker P` is a Serre class and `(preradicalZeroCoker P).isoModSerre` satisfies
  `HasTwoOutOfSix`, `IsHomotopical`, and `IsLocalizationSaturated`.
* `PaperLib.RingTheory.ArtinWedderburn.copointed_shortComplexObj_splitting` and
  `PaperLib.RingTheory.ArtinWedderburn.semisimple_idempotentPreradical_split`:
  canonical splitting of `P.shortComplexObj X` from `IsSplitMono (P.counit.app X)`,
  `SplitMonoCategory` / `SplitEpiCategory` on `ModuleCat.{v} R` over any semisimple ring `R`,
  simple Artinian preradical dichotomy `σ = ⊥ ∨ σ = ⊤`, and full classification of
  `ModuleCat.ModulePreradical.{u, u} R` over semisimple rings.

## References

* Bo Stenström, *Rings of quotients*, Springer-Verlag, 1975.
* Pierre Gabriel, *Des catégories abéliennes*, Bull. Soc. Math. France 90 (1962), 323–448,
  doi:10.24033/bsmf.1583.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer, 2001,
  doi:10.1007/978-1-4419-8616-0.
-/

namespace PaperLib.RingTheory.ArtinWedderburn

open _root_.CategoryTheory Limits ZeroObject

public section

universe u v w

/-! ### 1. Zero-Cokernel Object Class of a Subfunctor of the Identity -/

section PreradicalZeroCoker

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Object class `{X : C | Limits.IsZero (P.cokernelQuotient.toFunctor.obj X)}` of objects on
which the cokernel quotient of `P : CopointedEndofunctor C` vanishes. -/
@[expose]
def preradicalZeroCoker (P : CopointedEndofunctor C) : ObjectProperty C :=
  fun X ↦ Limits.IsZero (P.cokernelQuotient.toFunctor.obj X)

/-- Definitional unfolding of `preradicalZeroCoker P X`. -/
lemma preradicalZeroCoker_def (P : CopointedEndofunctor C) (X : C) :
    preradicalZeroCoker P X = Limits.IsZero (P.cokernelQuotient.toFunctor.obj X) := rfl

/-- Characterization of membership in `preradicalZeroCoker P`. -/
@[simp, grind =]
theorem preradicalZeroCoker_iff (P : CopointedEndofunctor C) (X : C) :
    preradicalZeroCoker P X ↔ Limits.IsZero (P.cokernelQuotient.toFunctor.obj X) := Iff.rfl

/-- An object `X` belongs to `preradicalZeroCoker P` if and only if `P.counit.app X : P(X) ⟶ X`
is an isomorphism. -/
theorem preradicalZeroCoker_iff_isIso_counit (P : CopointedEndofunctor C) [P.IsSubfunctorOfId]
    (X : C) : preradicalZeroCoker P X ↔ IsIso (P.counit.app X) := by
  have hS := P.shortExact_shortComplexObj X
  have : Epi (P.shortComplexObj X).g := hS.epi_g
  constructor
  · intro hzero
    have hg0 : (P.shortComplexObj X).g = 0 := hzero.eq_of_tgt _ _
    exact (hS.isIso_f_iff).2 (.of_epi_eq_zero _ hg0)
  · intro hiso
    have : Epi (P.counit.app X) := inferInstance
    exact Limits.isZero_cokernel_of_epi (P.counit.app X)

/-- For the identity subfunctor `CopointedEndofunctor.id C`, every object lies in
`preradicalZeroCoker`. -/
@[simp]
theorem preradicalZeroCoker_id_eq_top :
    preradicalZeroCoker (CopointedEndofunctor.id C) = ⊤ := by
  ext X
  change preradicalZeroCoker (CopointedEndofunctor.id C) X ↔ True
  rw [iff_true, preradicalZeroCoker_iff_isIso_counit]
  change IsIso (𝟙 X)
  infer_instance

/-- `preradicalZeroCoker P` is closed under isomorphisms. -/
theorem preradicalZeroCoker_isClosedUnderIsomorphisms (P : CopointedEndofunctor C) :
    (preradicalZeroCoker P).IsClosedUnderIsomorphisms where
  of_iso e hX := hX.of_iso (P.cokernelQuotient.toFunctor.mapIso e).symm

/-- `preradicalZeroCoker P` contains zero objects. -/
theorem preradicalZeroCoker_containsZero (P : CopointedEndofunctor C) :
    (preradicalZeroCoker P).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, by
    rw [preradicalZeroCoker_iff]
    have : Epi (P.counit.app (0 : C)) := ⟨fun _ _ _ ↦ (isZero_zero C).eq_of_src _ _⟩
    exact Limits.isZero_cokernel_of_epi (P.counit.app (0 : C))⟩

end PreradicalZeroCoker

/-! ### 2. Serre Class Structure and Two-out-of-Six Saturation -/

section PreradicalSerreTwoOutOfSix

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem preradicalZeroCoker_closed_subobjects (P : CopointedEndofunctor C)
    [P.IsSubfunctorOfId] [PreservesFiniteLimits P.toFunctor] :
    (preradicalZeroCoker P).IsClosedUnderSubobjects where
  prop_of_mono {X Y} i hi hY := by
    rw [preradicalZeroCoker_iff_isIso_counit] at hY ⊢
    -- Step 1: `P` preserves the kernel fork `0 ⟶ X ⟶ Y ⟶ cokernel i`.
    let p : Y ⟶ cokernel i := cokernel.π i
    let S : ShortComplex C := ShortComplex.mk i p (cokernel.condition i)
    have hS_exact : S.Exact :=
      ShortComplex.exact_of_g_is_cokernel S (Limits.cokernelIsCokernel i)
    have : Mono S.f := hi
    have : Epi S.g := inferInstance
    have hS : S.ShortExact := ⟨hS_exact⟩
    have hlim : IsLimit (KernelFork.ofι i (cokernel.condition i)) := hS.fIsKernel
    have : P.toFunctor.PreservesZeroMorphisms := inferInstance
    have hP_lim :
        IsLimit
          (KernelFork.ofι (P.toFunctor.map i)
            (by rw [← P.toFunctor.map_comp, cokernel.condition, Functor.map_zero])) :=
      Limits.isLimitForkMapOfIsLimit' P.toFunctor (cokernel.condition i) hlim
    -- Step 2: lift `i ≫ (P.counit.app Y)⁻¹` through `P.toFunctor.map i` to retract
    -- `P.counit.app X`.
    let u : X ⟶ P.toFunctor.obj Y := i ≫ inv (P.counit.app Y)
    have hu_comp : u ≫ P.toFunctor.map p = 0 := by
      apply (cancel_mono (P.counit.app (cokernel i))).1
      have hnatp : P.toFunctor.map p ≫ P.counit.app (cokernel i) = P.counit.app Y ≫ p :=
        P.counit.naturality p
      calc
        (u ≫ P.toFunctor.map p) ≫ P.counit.app (cokernel i)
          = u ≫ P.toFunctor.map p ≫ P.counit.app (cokernel i) := by rw [Category.assoc]
        _ = u ≫ P.counit.app Y ≫ p := by rw [hnatp]
        _ = i ≫ p := by simp only [u, Category.assoc, IsIso.inv_hom_id_assoc]
        _ = 0 := cokernel.condition i
        _ = 0 ≫ P.counit.app (cokernel i) := by rw [zero_comp]
    let s : X ⟶ P.toFunctor.obj X :=
      Limits.Fork.IsLimit.lift hP_lim u (by simpa [p] using hu_comp)
    have hs_fac : s ≫ P.toFunctor.map i = u :=
      Limits.Fork.IsLimit.lift_ι hP_lim
    have hretract : s ≫ P.counit.app X = 𝟙 X := by
      apply (cancel_mono i).1
      have hnati : P.counit.app X ≫ i = P.toFunctor.map i ≫ P.counit.app Y :=
        (P.counit.naturality i).symm
      calc
        (s ≫ P.counit.app X) ≫ i
          = s ≫ P.counit.app X ≫ i := by rw [Category.assoc]
        _ = s ≫ P.toFunctor.map i ≫ P.counit.app Y := by rw [hnati]
        _ = (s ≫ P.toFunctor.map i) ≫ P.counit.app Y := by rw [Category.assoc]
        _ = u ≫ P.counit.app Y := by rw [hs_fac]
        _ = i := by simp only [u, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        _ = 𝟙 X ≫ i := by rw [Category.id_comp]
    have : IsSplitEpi (P.counit.app X) := ⟨⟨⟨s, hretract⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi (P.counit.app X)

private theorem preradicalZeroCoker_closed_quotients (P : CopointedEndofunctor C)
    [P.IsSubfunctorOfId] :
    (preradicalZeroCoker P).IsClosedUnderQuotients where
  prop_of_epi {X Y} e he hX := by
    rw [preradicalZeroCoker_iff_isIso_counit] at hX ⊢
    have : Epi (P.toFunctor.map e ≫ P.counit.app Y) := by
      rw [P.counit.naturality e]
      exact epi_comp _ _
    have : Epi (P.counit.app Y) := epi_of_epi (P.toFunctor.map e) (P.counit.app Y)
    exact isIso_of_mono_of_epi (P.counit.app Y)

private theorem preradicalZeroCoker_closed_extensions (P : CopointedEndofunctor C)
    [P.IsSubfunctorOfId] [P.IsRadical] :
    (preradicalZeroCoker P).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [preradicalZeroCoker_iff_isIso_counit] at h₁ h₃ ⊢
    have := hS.epi_g
    have hcok0 : P.counit.app S.X₁ ≫ S.f ≫ P.cokernelQuotient.unit.app S.X₂ = 0 := by
      have hnat : P.counit.app S.X₁ ≫ S.f = P.toFunctor.map S.f ≫ P.counit.app S.X₂ :=
        (P.counit.naturality S.f).symm
      rw [← Category.assoc, hnat, Category.assoc,
        P.counit_comp_cokernelQuotient_unit_app, comp_zero]
    have hf0 : S.f ≫ P.cokernelQuotient.unit.app S.X₂ = 0 :=
      (cancel_epi (P.counit.app S.X₁)).1 (by rw [hcok0, comp_zero])
    let q : S.X₃ ⟶ P.cokernelQuotient.toFunctor.obj S.X₂ :=
      hS.exact.desc (P.cokernelQuotient.unit.app S.X₂) hf0
    have hq_comp : P.counit.app S.X₃ ≫ q =
        P.toFunctor.map q ≫ P.counit.app (P.cokernelQuotient.toFunctor.obj S.X₂) :=
      (P.counit.naturality q).symm
    have hzero : IsZero (P.toFunctor.obj (P.cokernelQuotient.toFunctor.obj S.X₂)) := by
      simpa [CopointedEndofunctor.cokernelQuotient_toFunctor_obj] using
        CopointedEndofunctor.IsRadical.isZero_obj_cokernel (P := P) S.X₂
    have hq0 : P.counit.app S.X₃ ≫ q = 0 := by
      rw [hq_comp, hzero.eq_of_tgt (P.toFunctor.map q) 0, zero_comp]
    have hq_zero : q = 0 := (cancel_epi (P.counit.app S.X₃)).1 (by rw [hq0, comp_zero])
    have hpi0 : P.cokernelQuotient.unit.app S.X₂ = 0 := by
      rw [← hS.exact.g_desc (P.cokernelQuotient.unit.app S.X₂) hf0,
        show hS.exact.desc _ hf0 = q from rfl, hq_zero, comp_zero]
    have hS2 := P.shortExact_shortComplexObj S.X₂
    have : Epi (P.shortComplexObj S.X₂).g := hS2.epi_g
    have hg0 : (P.shortComplexObj S.X₂).g = 0 := by
      change (P.cokernelQuotient.unit.app S.X₂ :
        (P.shortComplexObj S.X₂).X₂ ⟶ (P.shortComplexObj S.X₂).X₃) = 0
      exact hpi0
    exact (hS2.isIso_f_iff).2 (.of_epi_eq_zero _ hg0)

/-- For a left-exact (`PreservesFiniteLimits`) radical subfunctor `P` of `𝟭 C`,
`preradicalZeroCoker P` is a Serre class (`ObjectProperty.IsSerreClass`) in `C`. -/
theorem preradicalZeroCoker_isSerreClass (P : CopointedEndofunctor C)
    [P.IsSubfunctorOfId] [P.IsRadical] [PreservesFiniteLimits P.toFunctor] :
    (preradicalZeroCoker P).IsSerreClass :=
  { toContainsZero := preradicalZeroCoker_containsZero P
    toIsClosedUnderSubobjects := preradicalZeroCoker_closed_subobjects P
    toIsClosedUnderQuotients := preradicalZeroCoker_closed_quotients P
    toIsClosedUnderExtensions := preradicalZeroCoker_closed_extensions P }

/-- Localization-level characterization of `(preradicalZeroCoker P).isoModSerre`:
a morphism `f : X ⟶ Y` belongs to `isoModSerre` iff both `kernel f` and `cokernel f` lie in
`preradicalZeroCoker P`, equivalently iff `P.counit` is an isomorphism on `kernel f` and
`cokernel f`. -/
theorem preradicalZeroCoker_isoModSerre (P : CopointedEndofunctor C)
    [P.IsSubfunctorOfId] [P.IsRadical] [PreservesFiniteLimits P.toFunctor] {X Y : C}
    (f : X ⟶ Y) :
    let _ : (preradicalZeroCoker P).IsSerreClass := preradicalZeroCoker_isSerreClass P
    (preradicalZeroCoker P).isoModSerre f ↔
      IsIso (P.counit.app (kernel f)) ∧ IsIso (P.counit.app (cokernel f)) := by
  let _ : (preradicalZeroCoker P).IsSerreClass := preradicalZeroCoker_isSerreClass P
  change (preradicalZeroCoker P).isoModSerre f ↔ _
  rw [ObjectProperty.isoModSerre_iff, ObjectProperty.monoModSerre_iff,
    ObjectProperty.epiModSerre_iff, preradicalZeroCoker_iff_isIso_counit,
    preradicalZeroCoker_iff_isIso_counit]

/-- **Two-out-of-six property for left-exact radical Serre localizations**: for any left-exact
radical subfunctor `P` of `𝟭 C`, the class `(preradicalZeroCoker P).isoModSerre` of isomorphisms
modulo `preradicalZeroCoker P` satisfies `MorphismProperty.HasTwoOutOfSix`. -/
theorem preradicalZeroCoker_hasTwoOutOfSix (P : CopointedEndofunctor C)
    [P.IsSubfunctorOfId] [P.IsRadical] [PreservesFiniteLimits P.toFunctor] :
    let _ : (preradicalZeroCoker P).IsSerreClass := preradicalZeroCoker_isSerreClass P
    ((preradicalZeroCoker P).isoModSerre).HasTwoOutOfSix := by
  let _ : (preradicalZeroCoker P).IsSerreClass := preradicalZeroCoker_isSerreClass P
  let W := (preradicalZeroCoker P).isoModSerre
  let L := W.Q
  let : Preadditive W.Localization := Localization.preadditive L W
  have : L.Additive := Localization.functor_additive L W
  have hSat : W.IsSaturated L := by
    intro X Y f
    exact ObjectProperty.SerreClassLocalization.isIso_map_iff L (preradicalZeroCoker P) f
  exact hSat.hasTwoOutOfSix

/-- For any left-exact radical subfunctor `P` of `𝟭 C`, `(preradicalZeroCoker P).isoModSerre`
is DHKS homotopical (`MorphismProperty.IsHomotopical`). -/
theorem preradicalZeroCoker_isHomotopical (P : CopointedEndofunctor C)
    [P.IsSubfunctorOfId] [P.IsRadical] [PreservesFiniteLimits P.toFunctor] :
    let _ : (preradicalZeroCoker P).IsSerreClass := preradicalZeroCoker_isSerreClass P
    ((preradicalZeroCoker P).isoModSerre).IsHomotopical := by
  let _ : (preradicalZeroCoker P).IsSerreClass := preradicalZeroCoker_isSerreClass P
  have : ((preradicalZeroCoker P).isoModSerre).ContainsIdentities := ⟨fun X ↦
    (preradicalZeroCoker P).isoModSerre_of_isIso (𝟙 X)⟩
  have : ((preradicalZeroCoker P).isoModSerre).HasTwoOutOfSix :=
    preradicalZeroCoker_hasTwoOutOfSix P
  exact ⟨⟩

/-- For any left-exact radical subfunctor `P` of `𝟭 C`, `(preradicalZeroCoker P).isoModSerre`
is localization-saturated (`MorphismProperty.IsLocalizationSaturated`). -/
theorem preradicalZeroCoker_isLocalizationSaturated (P : CopointedEndofunctor C)
    [P.IsSubfunctorOfId] [P.IsRadical] [PreservesFiniteLimits P.toFunctor] :
    let _ : (preradicalZeroCoker P).IsSerreClass := preradicalZeroCoker_isSerreClass P
    ((preradicalZeroCoker P).isoModSerre).IsLocalizationSaturated := by
  let _ : (preradicalZeroCoker P).IsSerreClass := preradicalZeroCoker_isSerreClass P
  let W := (preradicalZeroCoker P).isoModSerre
  let L := W.Q
  let : Preadditive W.Localization := Localization.preadditive L W
  have : L.Additive := Localization.functor_additive L W
  rw [MorphismProperty.isLocalizationSaturated_iff]
  intro X Y f
  exact ObjectProperty.SerreClassLocalization.isIso_map_iff L (preradicalZeroCoker P) f

end PreradicalSerreTwoOutOfSix

/-! ### 3. Semisimple Splitting, Simple Dichotomy, and Wedderburn Classification -/

section SemisimpleSplitting

/-- **Abstract splitting of preradical short exact sequences**: in any abelian category `C`, if
`P.counit.app X : P(X) ⟶ X` is a split monomorphism (`IsSplitMono`), then the canonical short
exact sequence `0 ⟶ P(X) ⟶ X ⟶ P.cokernelQuotient(X) ⟶ 0` splits (`Nonempty (.Splitting)`). -/
theorem copointed_shortComplexObj_splitting {C : Type u} [Category.{v} C] [Abelian C]
    (P : CopointedEndofunctor C) [P.IsSubfunctorOfId] (X : C)
    [hSplit : IsSplitMono (P.counit.app X)] :
    Nonempty (P.shortComplexObj X).Splitting := by
  have hS := P.shortExact_shortComplexObj X
  let r : (P.shortComplexObj X).X₂ ⟶ (P.shortComplexObj X).X₁ :=
    @retraction _ _ _ _ (P.counit.app X) hSplit
  have hr : (P.shortComplexObj X).f ≫ r = 𝟙 (P.shortComplexObj X).X₁ :=
    @IsSplitMono.id _ _ _ _ (P.counit.app X) hSplit
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction (P.shortComplexObj X) hS.exact r hr hS.epi_g⟩

/-- Over any semisimple ring `R`, every monomorphism in `ModuleCat.{v} R` is a split
monomorphism (`SplitMonoCategory (ModuleCat.{v} R)`). -/
theorem semisimple_moduleCat_splitMonoCategory (R : Type u) [Ring R] [IsSemisimpleRing R] :
    SplitMonoCategory (ModuleCat.{v} R) where
  isSplitMono_of_mono {X Y} f hf := by
    have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 hf
    obtain ⟨g, hg⟩ := IsSemisimpleModule.extension_property f.hom hinj LinearMap.id
    exact ⟨⟨⟨ModuleCat.ofHom g, by
      ext x
      exact LinearMap.congr_fun hg x⟩⟩⟩

/-- Over any semisimple ring `R`, every epimorphism in `ModuleCat.{v} R` is a split
epimorphism (`SplitEpiCategory (ModuleCat.{v} R)`). -/
theorem semisimple_moduleCat_splitEpiCategory (R : Type u) [Ring R] [IsSemisimpleRing R] :
    SplitEpiCategory (ModuleCat.{v} R) where
  isSplitEpi_of_epi {X Y} f hf := by
    have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).1 hf
    obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property f.hom hsurj LinearMap.id
    exact ⟨⟨⟨ModuleCat.ofHom s, by
      ext y
      exact LinearMap.congr_fun hs y⟩⟩⟩

private theorem mem_modulePreradical_submodule_of_le {R : Type u} [Ring R] [IsSemisimpleRing R]
    (σ : ModuleCat.ModulePreradical.{u, u} R) {X : ModuleCat.{u} R}
    {S : Submodule R X} (hSle : S ≤ σ X) (a : S) : a ∈ σ (ModuleCat.of R S) := by
  obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property S.subtype S.subtype_injective LinearMap.id
  have hm := σ.linearMap_mem p (hSle a.2)
  have hpa : p (S.subtype a) = a := LinearMap.congr_fun hp a
  rwa [show p (a : X) = a from hpa] at hm

/-- Any simple Artinian ring `R` admits only the two trivial preradicals `⊥` and `⊤` on
`ModuleCat.{u} R`. -/
theorem simpleRing_modulePreradical_eq_bot_or_top {R : Type u} [Ring R]
    [IsSimpleRing R] [IsArtinianRing R] (σ : ModuleCat.ModulePreradical.{u, u} R) :
    σ = ⊥ ∨ σ = ⊤ := by
  have : IsSemisimpleRing R := inferInstance
  let RMod : ModuleCat.{u} R := ModuleCat.of R R
  rcases IsSemisimpleModule.eq_bot_or_exists_simple_le (σ RMod) with
    hbot | ⟨m, hmle, hmSimple⟩
  · -- Case 1: `σ R = ⊥`, so every simple submodule of `σ X` embeds into `R` and must vanish.
    left
    ext X x
    simp only [ModuleCat.ModulePreradical.bot_apply, Submodule.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (σ X).zero_mem⟩
    by_contra hx0
    have hσX_ne : σ X ≠ ⊥ := fun h0 ↦ hx0 (by rwa [h0, Submodule.mem_bot] at hx)
    obtain ⟨S, hSle, hSsimple⟩ :=
      (IsSemisimpleModule.eq_bot_or_exists_simple_le (σ X)).resolve_left hσX_ne
    have : IsSimpleModule R S := hSsimple
    have : Nontrivial S := IsSimpleModule.nontrivial R S
    obtain ⟨I, ⟨eI⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R S
    obtain ⟨a, ha0⟩ := exists_ne (0 : S)
    have ha_in_σS : a ∈ σ (ModuleCat.of R S) := mem_modulePreradical_submodule_of_le σ hSle a
    let j : S →ₗ[R] R := I.subtype ∘ₗ eI.toLinearMap
    have hj_inj : Function.Injective j := I.subtype_injective.comp eI.injective
    have hja_in_σR : j a ∈ σ RMod := σ.linearMap_mem j ha_in_σS
    rw [hbot, Submodule.mem_bot] at hja_in_σR
    exact ha0 (hj_inj (hja_in_σR.trans (map_zero j).symm))
  · -- Case 2: `σ R` contains a simple left ideal `m`, so `σ m = ⊤` transfers to every simple
    -- `S ≤ X`.
    right
    have hσm_top : σ (ModuleCat.of R m) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      exact mem_modulePreradical_submodule_of_le σ hmle z
    ext X x
    simp only [ModuleCat.ModulePreradical.top_apply, Submodule.mem_top, iff_true]
    have htop : (⊤ : Submodule R X) = sSup {S : Submodule R X | IsSimpleModule R S} :=
      (IsSemisimpleModule.sSup_simples_eq_top R X).symm
    have hx_sup : x ∈ sSup {S : Submodule R X | IsSimpleModule R S} := by
      rw [← htop]
      trivial
    have hsub_le : sSup {S : Submodule R X | IsSimpleModule R S} ≤ σ X := by
      refine sSup_le ?_
      rintro S hSsimple y hy
      have : IsSimpleModule R S := hSsimple
      obtain ⟨e⟩ := IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule R m S
      let φ : ModuleCat.of R m ⟶ X := ModuleCat.ofHom (S.subtype ∘ₗ e.toLinearMap)
      have hpre : e.symm ⟨y, hy⟩ ∈ σ (ModuleCat.of R m) := by
        rw [hσm_top]
        trivial
      simpa [φ] using σ.map_mem φ hpre
    exact hsub_le hx_sup

/-- Explicit module preradical on `ModuleCat.{u} R` attached to a subset
`S : Set (Fin P.blockCount)` of blocks of a Wedderburn presentation `P`. -/
def wedderburnBlockPreradical {R : Type u} [Ring R] (P : TauCeti.WedderburnPresentation.{u, w} R)
    (S : Set (Fin P.blockCount)) : ModuleCat.ModulePreradical.{u, u} R where
  toFun X :=
    { carrier := {x : X | ∀ r : R, (∀ i ∈ S, P.equiv r i = 0) → r • x = 0}
      zero_mem' := fun r _ ↦ smul_zero r
      add_mem' := fun hx hy r hr ↦ by rw [smul_add, hx r hr, hy r hr, add_zero]
      smul_mem' := fun a x hx r hr ↦ by
        rw [smul_smul]
        apply hx (r * a)
        intro i hi
        simp only [map_mul, Pi.mul_apply, hr i hi, zero_mul] }
  map_mem' {X Y} f x hx r hr := by
    rw [show (r • f.hom x : Y) = f.hom (r • x) from (map_smul f.hom r x).symm, hx r hr, map_zero]

/-- Membership characterization for `wedderburnBlockPreradical P S X`. -/
theorem mem_wedderburnBlockPreradical_iff {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, w} R) (S : Set (Fin P.blockCount))
    {X : ModuleCat.{u} R} {x : X} :
    x ∈ wedderburnBlockPreradical P S X ↔ ∀ r : R, (∀ i ∈ S, P.equiv r i = 0) → r • x = 0 :=
  Iff.rfl

private def wedderburnBlockCentralElement {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, w} R) (i : Fin P.blockCount) : R :=
  P.equiv.symm (Pi.single i 1)

private theorem wedderburnBlockCentralElement_equiv_self {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, w} R) (i : Fin P.blockCount) :
    P.equiv (wedderburnBlockCentralElement P i) i = 1 := by
  simp [wedderburnBlockCentralElement]

private theorem wedderburnBlockCentralElement_equiv_ne {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, w} R) {i j : Fin P.blockCount} (hij : j ≠ i) :
    P.equiv (wedderburnBlockCentralElement P i) j = 0 := by
  simp [wedderburnBlockCentralElement, Pi.single_eq_of_ne hij]

private theorem wedderburnBlockCentralElement_mul_idemp {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, w} R) (i : Fin P.blockCount) :
    wedderburnBlockCentralElement P i * wedderburnBlockCentralElement P i =
      wedderburnBlockCentralElement P i := by
  apply P.equiv.injective
  ext j
  by_cases h : j = i
  · subst h
    simp [wedderburnBlockCentralElement]
  · simp [wedderburnBlockCentralElement, Pi.single_eq_of_ne h]

private theorem wedderburnBlockCentralElement_comm {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, w} R) (i : Fin P.blockCount) (c : R) :
    wedderburnBlockCentralElement P i * c = c * wedderburnBlockCentralElement P i := by
  apply P.equiv.injective
  ext k
  by_cases hki : k = i
  · subst hki
    simp [wedderburnBlockCentralElement_equiv_self]
  · simp [wedderburnBlockCentralElement_equiv_ne P hki]

private theorem sum_wedderburnBlockCentralElement_eq_one {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, w} R) :
    ∑ i : Fin P.blockCount, wedderburnBlockCentralElement P i = 1 := by
  apply P.equiv.injective
  ext j
  simp only [map_sum, map_one, Pi.one_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · exact congrFun (congrFun (wedderburnBlockCentralElement_equiv_self P j) _) _
  · intro k _ hk
    simp [wedderburnBlockCentralElement_equiv_ne P hk.symm]
  · simp

private theorem wedderburnBlockCentralElement_mul_eq_zero {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, w} R) {S : Set (Fin P.blockCount)}
    {i : Fin P.blockCount} (hi : i ∈ S) {r : R} (hr : ∀ j ∈ S, P.equiv r j = 0) :
    wedderburnBlockCentralElement P i * r = 0 := by
  apply P.equiv.injective
  ext j
  rw [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply]
  by_cases hji : j = i
  · subst hji
    rw [hr j hi, mul_zero]
  · rw [wedderburnBlockCentralElement_equiv_ne P hji, zero_mul]

private theorem wedderburnBlockCentralElement_mem_iff {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, w} R) (S : Set (Fin P.blockCount))
    (j : Fin P.blockCount) :
    wedderburnBlockCentralElement P j ∈ wedderburnBlockPreradical P S (ModuleCat.of R R) ↔
      j ∈ S := by
  constructor
  · intro hj
    by_contra hjS
    have h0 := hj (wedderburnBlockCentralElement P j) (fun i hi ↦
      wedderburnBlockCentralElement_equiv_ne P (fun hij ↦ hjS (hij ▸ hi)))
    change wedderburnBlockCentralElement P j * wedderburnBlockCentralElement P j = 0 at h0
    rw [wedderburnBlockCentralElement_mul_idemp] at h0
    have h1 := congrArg (fun x ↦ P.equiv x j) h0
    rw [wedderburnBlockCentralElement_equiv_self, map_zero, Pi.zero_apply] at h1
    have hdeg := (P.instNeZeroDegree j).ne
    have h00 : (1 : Matrix (Fin (P.degree j)) (Fin (P.degree j)) (P.divisionRing j))
        ⟨0, Nat.pos_of_ne_zero hdeg⟩ ⟨0, Nat.pos_of_ne_zero hdeg⟩ = 0 :=
      congrArg (fun M ↦ M ⟨0, Nat.pos_of_ne_zero hdeg⟩ ⟨0, Nat.pos_of_ne_zero hdeg⟩) h1
    simp at h00
  · intro hjS r hr
    change r * wedderburnBlockCentralElement P j = 0
    rw [← wedderburnBlockCentralElement_comm]
    exact wedderburnBlockCentralElement_mul_eq_zero P hjS hr

private theorem wedderburnBlockPreradical_strictMono {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, w} R) {S₁ S₂ : Set (Fin P.blockCount)} :
    wedderburnBlockPreradical P S₁ ≤ wedderburnBlockPreradical P S₂ ↔ S₁ ≤ S₂ := by
  constructor
  · intro hle i hi
    rw [← wedderburnBlockCentralElement_mem_iff P S₂ i]
    exact hle (ModuleCat.of R R) ((wedderburnBlockCentralElement_mem_iff P S₁ i).2 hi)
  · intro hle X x hx r hr
    exact hx r (fun i hi ↦ hr i (hle hi))

private theorem wedderburnBlockCentralElement_mem_of_equiv_ne_zero {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, u} R) (σ : ModuleCat.ModulePreradical.{u, u} R)
    {i : Fin P.blockCount} {w : R} (hw_σR : w ∈ σ (ModuleCat.of R R))
    (hMi : P.equiv w i ≠ 0) :
    wedderburnBlockCentralElement P i ∈ σ (ModuleCat.of R R) := by
  -- Step 1: pick a nonzero entry `(p, q)` in the `i`-th matrix block `P.equiv w i`.
  have hent : ∃ p q : Fin (P.degree i), P.equiv w i p q ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hMi
    ext p q
    exact hall p q
  obtain ⟨p, q, hpq⟩ := hent
  -- Step 2: each diagonal matrix-unit conjugate `E_{ap} * w * E_{qa} * (w_{pq})⁻¹` lies in
  -- `σ R`.
  have hrow : ∀ a : Fin (P.degree i),
      P.equiv.symm (Function.update 0 i (Matrix.single a p (1 : P.divisionRing i))) * w *
        P.equiv.symm
          (Function.update 0 i (Matrix.single q a (P.equiv w i p q)⁻¹)) ∈
          σ (ModuleCat.of R R) := by
    intro a
    let l : R := P.equiv.symm (Function.update 0 i (Matrix.single a p (1 : P.divisionRing i)))
    let r' : R := P.equiv.symm
      (Function.update 0 i (Matrix.single q a (P.equiv w i p q)⁻¹))
    have h1 : l * w ∈ σ (ModuleCat.of R R) := (σ (ModuleCat.of R R)).smul_mem l hw_σR
    have h2 : (l * w) * r' ∈ σ (ModuleCat.of R R) := by
      have hmem := σ.linearMap_mem (LinearMap.mulRight R r') h1
      simpa [LinearMap.mulRight_apply] using hmem
    exact h2
  have hsum_mem :
      (∑ a : Fin (P.degree i),
        P.equiv.symm (Function.update 0 i (Matrix.single a p (1 : P.divisionRing i))) * w *
          P.equiv.symm
            (Function.update 0 i (Matrix.single q a (P.equiv w i p q)⁻¹))) ∈
          σ (ModuleCat.of R R) :=
    (σ (ModuleCat.of R R)).sum_mem (fun a _ ↦ hrow a)
  -- Step 3: summing over `a` reconstructs the central idempotent
  -- `wedderburnBlockCentralElement P i`.
  have hsum_eq :
      (∑ a : Fin (P.degree i),
        P.equiv.symm (Function.update 0 i (Matrix.single a p (1 : P.divisionRing i))) * w *
          P.equiv.symm
            (Function.update 0 i (Matrix.single q a (P.equiv w i p q)⁻¹))) =
        wedderburnBlockCentralElement P i := by
    apply P.equiv.injective
    funext k
    simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply,
      RingEquiv.apply_symm_apply]
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self, wedderburnBlockCentralElement_equiv_self]
      ext u v
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply,
        Matrix.one_apply]
      have hinner : ∀ a : Fin (P.degree k),
          (∑ c : Fin (P.degree k),
            (∑ b : Fin (P.degree k),
              (if a = u ∧ p = b then (1 : P.divisionRing k) else 0) * P.equiv w k b c) *
            (if q = c ∧ a = v then (P.equiv w k p q)⁻¹ else 0)) =
          (if a = u ∧ a = v then (1 : P.divisionRing k) else 0) := by
        intro a
        rw [Finset.sum_eq_single q]
        · simp only [true_and]
          rw [Finset.sum_eq_single p]
          · by_cases hau : a = u
            · by_cases hav : a = v
              · subst hau hav
                simp [mul_inv_cancel₀ hpq]
              · have huv : u ≠ v := fun h ↦ hav (hau.trans h)
                simp [hau, huv]
            · simp [hau]
          · intro b _ hbp
            simp [hbp.symm]
          · simp
        · intro c _ hcq
          simp [hcq.symm]
        · simp
      simp_rw [hinner]
      rw [Finset.sum_eq_single u]
      · by_cases huv : u = v
        · subst huv
          simp
        · simp [huv]
      · intro a _ hau
        simp [hau]
      · simp
    · simp [Function.update_of_ne hki, wedderburnBlockCentralElement_equiv_ne P hki]
  rwa [hsum_eq] at hsum_mem

/-- **Full Wedderburn order classification of module preradicals**: for any semisimple ring `R`
presented by `P : TauCeti.WedderburnPresentation.{u, u} R`, `ModulePreradical.{u, u} R` is order
isomorphic to `Set (Fin P.blockCount)`, and every `σ : ModulePreradical.{u, u} R` is
idempotent, a radical, and splits every module short exact sequence. -/
noncomputable def wedderburnBlockPreradicalOrderIso {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, u} R) :
    Set (Fin P.blockCount) ≃o ModuleCat.ModulePreradical.{u, u} R where
  toFun := wedderburnBlockPreradical P
  invFun σ := { i : Fin P.blockCount |
    wedderburnBlockCentralElement P i ∈ σ (ModuleCat.of R R) }
  left_inv S := by
    ext i
    exact wedderburnBlockCentralElement_mem_iff P S i
  right_inv σ := by
    have hss : IsSemisimpleRing R := P.isSemisimpleRing
    ext X x
    rw [mem_wedderburnBlockPreradical_iff]
    constructor
    · -- Forward direction: decompose `x = ∑ i, e_i • x`.
      intro hx
      have hx_sum : (∑ i : Fin P.blockCount, wedderburnBlockCentralElement P i • x) = x := by
        rw [← Finset.sum_smul, sum_wedderburnBlockCentralElement_eq_one, one_smul]
      rw [← hx_sum]
      refine (σ X).sum_mem (fun i _ ↦ ?_)
      by_cases hi : wedderburnBlockCentralElement P i ∈ σ (ModuleCat.of R R)
      · let φ : ModuleCat.of R R ⟶ X :=
          ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)
        simpa [φ] using σ.map_mem φ hi
      · have hzero : wedderburnBlockCentralElement P i • x = 0 :=
          hx (wedderburnBlockCentralElement P i) (fun j hj ↦
            wedderburnBlockCentralElement_equiv_ne P (fun hij ↦ hi (hij ▸ hj)))
        rw [hzero]
        exact (σ X).zero_mem
    · -- Backward direction: decompose `r = ∑ i, e_i * r` and rule out nonzero `i ∉ S_σ` blocks.
      intro hx r hr
      have hsumR : (∑ i : Fin P.blockCount, wedderburnBlockCentralElement P i * r) = r := by
        rw [← Finset.sum_mul, sum_wedderburnBlockCentralElement_eq_one, one_mul]
      rw [← hsumR, Finset.sum_smul]
      refine Finset.sum_eq_zero (fun i _ ↦ ?_)
      by_cases hi : wedderburnBlockCentralElement P i ∈ σ (ModuleCat.of R R)
      · rw [wedderburnBlockCentralElement_mul_eq_zero P hi hr, zero_smul]
      · by_contra hy0
        let y : X := (wedderburnBlockCentralElement P i * r) • x
        have hy_ne : y ≠ 0 := hy0
        have hy_mem : y ∈ σ X := (σ X).smul_mem _ hx
        have he_i_y : wedderburnBlockCentralElement P i • y = y := by
          change wedderburnBlockCentralElement P i •
            ((wedderburnBlockCentralElement P i * r) • x) = y
          rw [smul_smul, ← mul_assoc, wedderburnBlockCentralElement_mul_idemp]
        let N : Submodule R X := Submodule.span R {y}
        have hN_le : N ≤ σ X := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy_mem)
        have hN_ne : N ≠ ⊥ := fun hbot ↦ by
          have hyN : y ∈ N := Submodule.subset_span (Set.mem_singleton y)
          rw [hbot, Submodule.mem_bot] at hyN
          exact hy_ne hyN
        obtain ⟨m, hm_le_N, hmSimple⟩ :=
          (IsSemisimpleModule.eq_bot_or_exists_simple_le N).resolve_left hN_ne
        have : IsSimpleModule R m := hmSimple
        have : Nontrivial m := IsSimpleModule.nontrivial R m
        have he_i_m : ∀ z : m, wedderburnBlockCentralElement P i • (z : X) = z := by
          intro z
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hm_le_N z.2)
          rw [← hc, smul_smul, wedderburnBlockCentralElement_comm, ← smul_smul, he_i_y]
        obtain ⟨I, ⟨eI⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R m
        obtain ⟨z, hz0⟩ := exists_ne (0 : m)
        have hz_σm : z ∈ σ (ModuleCat.of R m) :=
          mem_modulePreradical_submodule_of_le σ (hm_le_N.trans hN_le) z
        let j : m →ₗ[R] R := I.subtype ∘ₗ eI.toLinearMap
        have hj_inj : Function.Injective j := I.subtype_injective.comp eI.injective
        let w : R := j z
        have hw_ne : w ≠ 0 := fun h0 ↦ hz0 (hj_inj (h0.trans (map_zero j).symm))
        have hw_σR : w ∈ σ (ModuleCat.of R R) := σ.linearMap_mem j hz_σm
        have he_w_eq : wedderburnBlockCentralElement P i * w = w := by
          calc
            wedderburnBlockCentralElement P i * w
              = wedderburnBlockCentralElement P i • j z := rfl
            _ = j (wedderburnBlockCentralElement P i • z) := (map_smul j _ z).symm
            _ = j z := by
                congr 1
                apply Subtype.ext
                exact he_i_m z
            _ = w := rfl
        have hM_ne : P.equiv w i ≠ 0 := by
          intro hMi
          apply hw_ne
          apply P.equiv.injective
          ext k
          by_cases hki : k = i
          · subst hki
            rw [hMi, map_zero, Pi.zero_apply]
          · have h1 := congrArg (fun a ↦ P.equiv a k) he_w_eq
            rw [map_mul, Pi.mul_apply, wedderburnBlockCentralElement_equiv_ne P hki,
              zero_mul] at h1
            rw [← h1, map_zero, Pi.zero_apply]
        exact hi (wedderburnBlockCentralElement_mem_of_equiv_ne_zero P σ hw_σR hM_ne)
  map_rel_iff' := wedderburnBlockPreradical_strictMono P

/-- **Semisimple splitting theorem for module preradicals**: over any semisimple ring `R`
(with Wedderburn presentation `P : TauCeti.WedderburnPresentation.{u, u} R`), every preradical
`σ : ModuleCat.ModulePreradical.{u, u} R` is idempotent, radical, and splits every short exact
sequence `0 ⟶ σ X ⟶ X ⟶ X / σ X ⟶ 0`, and `σ` is uniquely classified by a block subset via
`wedderburnBlockPreradicalOrderIso P`. -/
theorem semisimple_idempotentPreradical_split {R : Type u} [Ring R] [IsSemisimpleRing R]
    (σ : ModuleCat.ModulePreradical.{u, u} R) (X : ModuleCat.{u} R) :
    let P := IsSemisimpleRing.wedderburnPresentation R
    σ * σ = σ ∧ σ.colon σ = σ ∧
      Nonempty (σ.toAbelianPreradical.toCopointedEndofunctor.shortComplexObj X).Splitting ∧
      ∃ S : Set (Fin P.blockCount), wedderburnBlockPreradicalOrderIso P S = σ := by
  let P := IsSemisimpleRing.wedderburnPresentation R
  let : SplitMonoCategory (ModuleCat.{u} R) := semisimple_moduleCat_splitMonoCategory R
  let : SplitEpiCategory (ModuleCat.{u} R) := semisimple_moduleCat_splitEpiCategory R
  have : IsSplitMono (σ.toAbelianPreradical.toCopointedEndofunctor.counit.app X) :=
    SplitMonoCategory.isSplitMono_of_mono _
  have hsplit :=
    copointed_shortComplexObj_splitting σ.toAbelianPreradical.toCopointedEndofunctor X
  have hmul : σ * σ = σ := by
    ext M m
    rw [ModuleCat.ModulePreradical.mem_mul_iff]
    constructor
    · rintro ⟨hm, _⟩
      exact hm
    · intro hm
      refine ⟨hm, ?_⟩
      exact mem_modulePreradical_submodule_of_le σ le_rfl ⟨m, hm⟩
  have hcol : σ.colon σ = σ := by
    ext M m
    rw [ModuleCat.ModulePreradical.mem_colon_iff]
    constructor
    · intro hm
      obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property (σ M).mkQ
        (Submodule.mkQ_surjective (σ M)) LinearMap.id
      let q : M ⧸ σ M := (σ M).mkQ m
      have hsm : s q ∈ σ M := σ.linearMap_mem s hm
      have hdiff : m - s q ∈ σ M := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
        have hqs : (σ M).mkQ (s q) = q := LinearMap.congr_fun hs q
        rw [hqs, sub_self]
      simpa using (σ M).add_mem hdiff hsm
    · intro hm
      exact ModuleCat.ModulePreradical.le_colon_left σ σ M hm
  exact ⟨hmul, hcol, hsplit,
    (wedderburnBlockPreradicalOrderIso P).apply_symm_apply σ |> fun h ↦ ⟨_, h⟩⟩

end SemisimpleSplitting

/-! ### 4. Private Non-Vacuity Witnesses (`ℤ`-Torsion and Semisimple `M₂(ℚ) × ℚ`) -/

section Witnesses

private theorem torsionPreradical_twoOutSix_witness :
    ∃ (P : CopointedEndofunctor (ModuleCat.{0} ℤ)) (_ : P.IsSubfunctorOfId) (_ : P.IsRadical)
      (_ : PreservesFiniteLimits P.toFunctor) (X Y : ModuleCat.{0} ℤ),
      let _ : (preradicalZeroCoker P).IsSerreClass := preradicalZeroCoker_isSerreClass P
      ¬ IsZero X ∧ ¬ IsZero Y ∧
      ((preradicalZeroCoker P).isoModSerre).HasTwoOutOfSix ∧
      preradicalZeroCoker P X ∧
      ¬ preradicalZeroCoker P Y ∧
      (preradicalZeroCoker P).isoModSerre (0 : X ⟶ 0) ∧
      ¬ (preradicalZeroCoker P).isoModSerre (0 : Y ⟶ 0) := by
  let hTP := ModuleCat.isDicksonTorsionPair_int.{0}
  let P := hTP.torsionSubfunctor
  have hSub : P.IsSubfunctorOfId := inferInstance
  have hRad : P.IsRadical := inferInstance
  have hFinLim : PreservesFiniteLimits P.toFunctor :=
    (hTP.isHereditary_iff_preservesFiniteLimits).1 ModuleCat.isHereditaryTorsionPair_int.{0}
  have : (preradicalZeroCoker P).IsSerreClass := preradicalZeroCoker_isSerreClass P
  have hmem_iff : ∀ M : ModuleCat.{0} ℤ,
      preradicalZeroCoker P M ↔ ModuleCat.intTorsionClass M := by
    intro M
    rw [preradicalZeroCoker_iff_isIso_counit]
    rw [CategoryTheory.Abelian.IsDicksonTorsionPair.torsionSubfunctor_counit_app]
    exact (hTP.iff_isIso_σ M).symm
  let X : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
  let Y : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  have hX_nz : ¬ IsZero X := by
    intro h0
    have h1 : (1 : ZMod 2) = 0 := by
      have hEq : (𝟙 X : X ⟶ X) = 0 := h0.eq_of_src _ _
      exact congrArg (fun f : X ⟶ X ↦ f.hom (1 : ZMod 2)) hEq
    exact one_ne_zero h1
  have hY_nz : ¬ IsZero Y := by
    intro h0
    have h1 : (1 : ℤ) = 0 := by
      have hEq : (𝟙 Y : Y ⟶ Y) = 0 := h0.eq_of_src _ _
      exact congrArg (fun f : Y ⟶ Y ↦ f.hom (1 : ℤ)) hEq
    exact one_ne_zero h1
  have hz2 : preradicalZeroCoker P X :=
    (hmem_iff _).2 ModuleCat.intTorsionClass_zmodTwo
  have hnz : ¬ preradicalZeroCoker P Y :=
    fun h ↦ ModuleCat.not_intTorsionClass_int ((hmem_iff _).1 h)
  have h0z2 : (preradicalZeroCoker P).isoModSerre (0 : X ⟶ 0) := by
    rw [ObjectProperty.isoModSerre_zero_iff]
    exact ⟨hz2, (preradicalZeroCoker P).prop_zero⟩
  have hn0z : ¬ (preradicalZeroCoker P).isoModSerre (0 : Y ⟶ 0) := by
    rw [ObjectProperty.isoModSerre_zero_iff]
    exact fun h ↦ hnz h.1
  exact ⟨P, hSub, hRad, hFinLim, X, Y, hX_nz, hY_nz,
    preradicalZeroCoker_hasTwoOutOfSix P, hz2, hnz, h0z2, hn0z⟩

private theorem semisimple_blockZero_preradical_witness :
    ∃ (R : Type) (_ : Ring R) (_ : IsSemisimpleRing R)
      (P : TauCeti.WedderburnPresentation.{0, 0} R)
      (σ : ModuleCat.ModulePreradical.{0, 0} R),
      P.blockCount = 2 ∧ ⊥ < σ ∧ σ < ⊤ ∧ σ * σ = σ ∧ σ.colon σ = σ := by
  let R := Matrix (Fin 2) (Fin 2) ℚ × ℚ
  let P := RingTheory.ArtinCleanPI.artinWedderburnSemisimplePresentation R
  have hcount : P.blockCount = 2 :=
    RingTheory.ArtinCleanPI.artinWedderburn_witness_prod_fin_two_rat.2
  have hpos : 0 < P.blockCount := by omega
  have hone : 1 < P.blockCount := by omega
  let i0 : Fin P.blockCount := ⟨0, hpos⟩
  let i1 : Fin P.blockCount := ⟨1, hone⟩
  have hne : i0 ≠ i1 := by
    intro h
    have hval := congrArg Fin.val h
    simp [i0, i1] at hval
  let S : Set (Fin P.blockCount) := {i0}
  let σ : ModuleCat.ModulePreradical.{0, 0} R := wedderburnBlockPreradicalOrderIso P S
  have hσ_bot : ⊥ < σ := by
    rw [lt_iff_le_and_ne]
    refine ⟨bot_le, ?_⟩
    intro hbot
    have h01 : (∅ : Set (Fin P.blockCount)) = S := by
      apply (wedderburnBlockPreradicalOrderIso P).injective
      change wedderburnBlockPreradical P ∅ = wedderburnBlockPreradical P S
      change (⊥ : ModuleCat.ModulePreradical.{0, 0} R) = wedderburnBlockPreradical P S at hbot
      rw [← hbot]
      ext M m
      simp only [mem_wedderburnBlockPreradical_iff, ModuleCat.ModulePreradical.bot_apply,
        Submodule.mem_bot]
      constructor
      · intro h
        simpa using h 1 (fun _ hmem ↦ False.elim hmem)
      · rintro rfl r _
        exact smul_zero r
    have hmem : i0 ∈ (∅ : Set (Fin P.blockCount)) := h01 ▸ Set.mem_singleton i0
    exact False.elim hmem
  have hσ_top : σ < ⊤ := by
    rw [lt_iff_le_and_ne]
    refine ⟨le_top, ?_⟩
    intro htop
    have h1 : S = Set.univ := by
      apply (wedderburnBlockPreradicalOrderIso P).injective
      change wedderburnBlockPreradical P S = wedderburnBlockPreradical P Set.univ
      change wedderburnBlockPreradical P S = (⊤ : ModuleCat.ModulePreradical.{0, 0} R) at htop
      rw [htop]
      ext M m
      simp only [mem_wedderburnBlockPreradical_iff, ModuleCat.ModulePreradical.top_apply,
        Submodule.mem_top, true_iff]
      intro r hr
      have hr0 : r = 0 := P.equiv.injective (funext fun j ↦ by
        rw [map_zero, Pi.zero_apply]
        exact hr j (Set.mem_univ j))
      rw [hr0, zero_smul]
    have hi1 : i1 ∈ S := h1 ▸ Set.mem_univ i1
    exact hne (Set.mem_singleton_iff.mp hi1).symm
  obtain ⟨hmul, hcol, _, _⟩ :=
    semisimple_idempotentPreradical_split σ (ModuleCat.of R R)
  exact ⟨R, inferInstance, inferInstance, P, σ, hcount, hσ_bot, hσ_top, hmul, hcol⟩

end Witnesses

end

end PaperLib.RingTheory.ArtinWedderburn
