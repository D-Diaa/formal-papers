module

public import Mathlib.CategoryTheory.EffectiveEpi.Enough
public import Mathlib.CategoryTheory.EffectiveEpi.Preserves
public import Mathlib.CategoryTheory.RegularCategory.Basic

import Mathlib.CategoryTheory.Sites.Coherent.ReflectsPrecoherent
import Mathlib.CategoryTheory.Sites.Coherent.ReflectsPreregular
import Mathlib.Data.ZMod.Basic
import TauCeti.CategoryTheory.EffectiveEpi.Action
import TauCeti.CategoryTheory.EffectiveEpi.Over
import TauCeti.CategoryTheory.EffectiveEpi.Types

/-!
# Preservation and Reflection of Effective Epimorphisms and Effective Epimorphic Families

This module develops general categorical preservation, reflection, cancellation, and slice/coslice
criteria for effective epimorphisms (`CategoryTheory.EffectiveEpi`) and effective epimorphic
families (`CategoryTheory.EffectiveEpiFamily`), resolving the `(co)limit` TODO in
`Mathlib.CategoryTheory.EffectiveEpi.Preserves`:

1. **Pullback-free preservation by left adjoints**: every adjunction `L ⊣ R` induces explicit
   `EffectiveEpiFamilyStruct` and `EffectiveEpiStruct` data on images under `L` directly via
   `adj.homEquiv`, without assuming any limits or colimits in either category. Consequently, every
   left adjoint preserves arbitrary effective epimorphic families, finite effective epimorphic
   families, and effective epimorphisms.
2. **Natural isomorphism invariance and composition cancellation**: preservation and reflection of
   effective epimorphisms, finite effective epimorphic families, and arbitrary effective epimorphic
   families, as well as `Functor.EffectivelyEnough`, are invariant under natural isomorphism;
   preservation and reflection cancel along functor composition `F ⋙ G`; and
   `Functor.EffectivelyEnough` is closed under composition when the outer functor preserves
   effective epimorphisms into a `Preregular` target.
3. **(Co)limit criteria for preserving and reflecting effective epimorphisms**: preserving the
   coequalizer of the kernel pair of an effective epimorphism preserves its effectiveness without
   requiring pullback preservation; preserving kernel pairs and reflecting their coequalizers
   reflects effective epimorphisms; and any conservative regular-exact functor out of a `Regular`
   category both preserves and reflects effective epimorphisms
   (`PaperLib.CategoryTheory.Functor.effectiveEpi_map_iff`).
4. **Automatic reflection for fully faithful `EffectivelyEnough` functors**: any fully faithful
   functor `F : C ⥤ D` satisfying `F.EffectivelyEnough` automatically reflects arbitrary effective
   epimorphic families, eliminating the redundant reflection hypotheses from
   `Functor.reflects_preregular` and `Functor.reflects_precoherent`.
5. **Slice (`Over S`), coslice (`Under S`), and `[Nontrivial]` separation witnesses**: re-exporting
   `TauCeti.CategoryTheory.EffectiveEpi.Over`, `(Over.forget S)` unconditionally reflects arbitrary
   effective epimorphic families and preserves them when `[HasBinaryProducts C]`, yielding
   `PaperLib.CategoryTheory.Over.effectiveEpi_iff_left` and
   `PaperLib.CategoryTheory.Over.effectiveEpiFamily_iff_left`; slice postcomposition
   `Over.map q` and coslice cobase-change `Under.pushout q` preserve arbitrary effective epimorphic
   families whenever `Over.mapPullbackAdj q` and `Under.mapPushoutAdj q` exist; and explicit
   `[Nontrivial]` witnesses separate right adjoints from `PreservesEffectiveEpis` and general
   functors from `ReflectsEffectiveEpis`.

## Main declarations

- `PaperLib.CategoryTheory.Adjunction.effectiveEpiFamilyStruct`,
  `PaperLib.CategoryTheory.Adjunction.effectiveEpiStruct`,
  `PaperLib.CategoryTheory.Adjunction.preservesEffectiveEpiFamilies`,
  `PaperLib.CategoryTheory.Adjunction.preservesFiniteEffectiveEpiFamilies`,
  `PaperLib.CategoryTheory.Adjunction.preservesEffectiveEpis`,
  `PaperLib.CategoryTheory.Functor.instPreservesEffectiveEpiFamiliesOfIsLeftAdjoint`,
  `PaperLib.CategoryTheory.Functor.instPreservesFiniteEffectiveEpiFamiliesOfIsLeftAdjoint`,
  `PaperLib.CategoryTheory.Functor.instPreservesEffectiveEpisOfIsLeftAdjoint`: pullback-free
  preservation of effective epimorphic families and effective epimorphisms by left adjoints.
- `PaperLib.CategoryTheory.Functor.PreservesEffectiveEpis.of_iso`,
  `PaperLib.CategoryTheory.Functor.preservesEffectiveEpis_iff_of_iso`,
  `PaperLib.CategoryTheory.Functor.PreservesFiniteEffectiveEpiFamilies.of_iso`,
  `PaperLib.CategoryTheory.Functor.preservesFiniteEffectiveEpiFamilies_iff_of_iso`,
  `PaperLib.CategoryTheory.Functor.PreservesEffectiveEpiFamilies.of_iso`,
  `PaperLib.CategoryTheory.Functor.preservesEffectiveEpiFamilies_iff_of_iso`,
  `PaperLib.CategoryTheory.Functor.ReflectsEffectiveEpis.of_iso`,
  `PaperLib.CategoryTheory.Functor.reflectsEffectiveEpis_iff_of_iso`,
  `PaperLib.CategoryTheory.Functor.ReflectsFiniteEffectiveEpiFamilies.of_iso`,
  `PaperLib.CategoryTheory.Functor.reflectsFiniteEffectiveEpiFamilies_iff_of_iso`,
  `PaperLib.CategoryTheory.Functor.ReflectsEffectiveEpiFamilies.of_iso`,
  `PaperLib.CategoryTheory.Functor.reflectsEffectiveEpiFamilies_iff_of_iso`,
  `PaperLib.CategoryTheory.Functor.EffectivelyEnough.of_iso`,
  `PaperLib.CategoryTheory.Functor.effectivelyEnough_iff_of_iso`: natural isomorphism invariance.
- `PaperLib.CategoryTheory.Functor.reflectsEffectiveEpis_of_comp`,
  `PaperLib.CategoryTheory.Functor.reflectsFiniteEffectiveEpiFamilies_of_comp`,
  `PaperLib.CategoryTheory.Functor.reflectsEffectiveEpiFamilies_of_comp`,
  `PaperLib.CategoryTheory.Functor.preservesEffectiveEpis_of_comp`,
  `PaperLib.CategoryTheory.Functor.preservesFiniteEffectiveEpiFamilies_of_comp`,
  `PaperLib.CategoryTheory.Functor.preservesEffectiveEpiFamilies_of_comp`,
  `PaperLib.CategoryTheory.Functor.instEffectivelyEnoughComp`: composition cancellation and closure
  of `Functor.EffectivelyEnough`.
- `PaperLib.CategoryTheory.effectiveEpi_map_of_preservesCoequalizer`,
  `PaperLib.CategoryTheory.Functor.PreservesEffectiveEpis.of_preservesCoequalizers`,
  `PaperLib.CategoryTheory.effectiveEpi_of_map_of_reflectsCoequalizer`,
  `Functor.ReflectsEffectiveEpis.of_preservesPullbacks_of_reflectsCoequalizers`
  (in `PaperLib.CategoryTheory`),
  `PaperLib.CategoryTheory.Functor.preservesEffectiveEpis_of_regular`,
  `PaperLib.CategoryTheory.Functor.reflectsEffectiveEpis_of_regular`,
  `PaperLib.CategoryTheory.Functor.effectiveEpi_map_iff`,
  `PaperLib.CategoryTheory.Functor.effectiveEpi_map_iff_of_regular`: kernel-pair and coequalizer
  criteria for preserving and reflecting effective epimorphisms.
- `PaperLib.CategoryTheory.Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough`,
  and in `PaperLib.CategoryTheory.Functor`:
  `reflectsEffectiveEpiFamilies_of_full_of_faithful_of_effectivelyEnough`,
  `reflectsFiniteEffectiveEpiFamilies_of_full_of_faithful_of_effectivelyEnough`,
  `reflectsEffectiveEpis_of_full_of_faithful_of_effectivelyEnough`,
  `reflects_preregular_of_preservesEffectiveEpis`,
  `reflects_precoherent_of_preservesFiniteEffectiveEpiFamilies`:
  automatic reflection of effective epimorphic families along fully faithful `EffectivelyEnough`
  functors.
- `PaperLib.CategoryTheory.Over.effectiveEpiFamilyStructOfLeft`,
  `PaperLib.CategoryTheory.Over.effectiveEpiFamily_of_left`,
  `PaperLib.CategoryTheory.Over.instReflectsEffectiveEpiFamiliesForget`,
  `PaperLib.CategoryTheory.Over.preservesEffectiveEpiFamilies_forget`,
  `PaperLib.CategoryTheory.Over.effectiveEpi_iff_left`,
  `PaperLib.CategoryTheory.Over.effectiveEpiFamily_iff_left`,
  `PaperLib.CategoryTheory.Over.preservesEffectiveEpiFamilies_map`,
  `PaperLib.CategoryTheory.Under.preservesEffectiveEpiFamilies_pushout`,
  `PaperLib.CategoryTheory.exists_rightAdjoint_not_preservesEffectiveEpis`,
  `PaperLib.CategoryTheory.exists_functor_not_reflectsEffectiveEpis`: slice/coslice
  characterizations and `[Nontrivial]` separation witnesses.
-/

public section

namespace PaperLib

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Functor

namespace CategoryTheory

/-! ### 1. Left adjoints preserve effective epimorphisms and effective epimorphic families -/

section Adjunction

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {L : C ⥤ D} {R : D ⥤ C}

/-- Compatibility of `fun a ↦ adj.homEquiv (X a) W (ε a)` with relations coequalized by `π`
whenever `ε` is compatible with relations coequalized by `fun a ↦ L.map (π a)`. -/
lemma Adjunction.effectiveEpiFamilyStruct_aux (adj : L ⊣ R) {α : Type w} {B : C} (X : α → C)
    (π : (a : α) → X a ⟶ B) {W : D} (ε : (a : α) → L.obj (X a) ⟶ W)
    (h : ∀ {Z : D} (a₁ a₂ : α) (g₁ : Z ⟶ L.obj (X a₁)) (g₂ : Z ⟶ L.obj (X a₂)),
      g₁ ≫ L.map (π a₁) = g₂ ≫ L.map (π a₂) → g₁ ≫ ε a₁ = g₂ ≫ ε a₂)
    {Z : C} (a₁ a₂ : α) (g₁ : Z ⟶ X a₁) (g₂ : Z ⟶ X a₂) (hg : g₁ ≫ π a₁ = g₂ ≫ π a₂) :
    g₁ ≫ adj.homEquiv (X a₁) W (ε a₁) = g₂ ≫ adj.homEquiv (X a₂) W (ε a₂) := by
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  exact congrArg (adj.homEquiv Z W)
    (h a₁ a₂ (L.map g₁) (L.map g₂) (by rw [← L.map_comp, ← L.map_comp, hg]))

/-- Compatibility of `adj.homEquiv X W ε` with morphisms coequalized by `f` whenever `ε` is
compatible with morphisms coequalized by `L.map f`. -/
lemma Adjunction.effectiveEpiStruct_aux (adj : L ⊣ R) {X B : C} (f : X ⟶ B) {W : D}
    (ε : L.obj X ⟶ W)
    (h : ∀ {Z : D} (g₁ g₂ : Z ⟶ L.obj X), g₁ ≫ L.map f = g₂ ≫ L.map f → g₁ ≫ ε = g₂ ≫ ε)
    {Z : C} (g₁ g₂ : Z ⟶ X) (hg : g₁ ≫ f = g₂ ≫ f) :
    g₁ ≫ adj.homEquiv X W ε = g₂ ≫ adj.homEquiv X W ε := by
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  exact congrArg (adj.homEquiv Z W)
    (h (L.map g₁) (L.map g₂) (by rw [← L.map_comp, ← L.map_comp, hg]))

/-- Given an adjunction `adj : L ⊣ R` and an effective epimorphic family `π : (a : α) → X a ⟶ B`,
the image family `fun a ↦ L.map (π a)` carries an explicit `EffectiveEpiFamilyStruct` constructed
directly via `adj.homEquiv`, with zero limit or colimit assumptions on `C` or `D`. -/
@[expose]
noncomputable def Adjunction.effectiveEpiFamilyStruct (adj : L ⊣ R) {α : Type w} {B : C}
    (X : α → C) (π : (a : α) → X a ⟶ B) [EffectiveEpiFamily X π] :
    EffectiveEpiFamilyStruct (fun a ↦ L.obj (X a)) (fun a ↦ L.map (π a)) where
  desc ε h := (adj.homEquiv B _).symm
    (EffectiveEpiFamily.desc X π (fun a ↦ adj.homEquiv (X a) _ (ε a))
      (Adjunction.effectiveEpiFamilyStruct_aux adj X π ε h))
  fac ε h a := (adj.homEquiv (X a) _).injective <| by
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply, EffectiveEpiFamily.fac]
  uniq ε h m hm := (adj.homEquiv B _).injective <| by
    rw [Equiv.apply_symm_apply]
    refine EffectiveEpiFamily.uniq X π _ _ (adj.homEquiv B _ m) fun a ↦ ?_
    rw [← adj.homEquiv_naturality_left, hm a]

/-- Definitional formula for the descended morphism of
`PaperLib.CategoryTheory.Adjunction.effectiveEpiFamilyStruct`. -/
lemma Adjunction.effectiveEpiFamilyStruct_desc (adj : L ⊣ R) {α : Type w} {B : C}
    (X : α → C) (π : (a : α) → X a ⟶ B) [EffectiveEpiFamily X π]
    {W : D} (ε : (a : α) → L.obj (X a) ⟶ W)
    (h : ∀ {Z : D} (a₁ a₂ : α) (g₁ : Z ⟶ L.obj (X a₁)) (g₂ : Z ⟶ L.obj (X a₂)),
      g₁ ≫ L.map (π a₁) = g₂ ≫ L.map (π a₂) → g₁ ≫ ε a₁ = g₂ ≫ ε a₂) :
    (Adjunction.effectiveEpiFamilyStruct adj X π).desc ε h =
      (adj.homEquiv B W).symm
        (EffectiveEpiFamily.desc X π (fun a ↦ adj.homEquiv (X a) W (ε a))
          (Adjunction.effectiveEpiFamilyStruct_aux adj X π ε h)) :=
  rfl

/-- Applying `adj.homEquiv` to `(Adjunction.effectiveEpiFamilyStruct adj X π).desc ε h` recovers the
descended morphism in `C`. -/
@[simp, grind =]
lemma Adjunction.homEquiv_effectiveEpiFamilyStruct_desc (adj : L ⊣ R) {α : Type w} {B : C}
    (X : α → C) (π : (a : α) → X a ⟶ B) [EffectiveEpiFamily X π]
    {W : D} (ε : (a : α) → L.obj (X a) ⟶ W)
    (h : ∀ {Z : D} (a₁ a₂ : α) (g₁ : Z ⟶ L.obj (X a₁)) (g₂ : Z ⟶ L.obj (X a₂)),
      g₁ ≫ L.map (π a₁) = g₂ ≫ L.map (π a₂) → g₁ ≫ ε a₁ = g₂ ≫ ε a₂) :
    adj.homEquiv B W ((Adjunction.effectiveEpiFamilyStruct adj X π).desc ε h) =
      EffectiveEpiFamily.desc X π (fun a ↦ adj.homEquiv (X a) W (ε a))
        (Adjunction.effectiveEpiFamilyStruct_aux adj X π ε h) :=
  Equiv.apply_symm_apply _ _

/-- Given an adjunction `adj : L ⊣ R` and an effective epimorphism `f : X ⟶ B`, `L.map f` carries
an explicit `EffectiveEpiStruct` constructed directly via `adj.homEquiv`, without any limit or
colimit assumptions on `C` or `D`. -/
@[expose]
noncomputable def Adjunction.effectiveEpiStruct (adj : L ⊣ R) {X B : C} (f : X ⟶ B)
    [EffectiveEpi f] : EffectiveEpiStruct (L.map f) where
  desc ε h := (adj.homEquiv B _).symm
    (EffectiveEpi.desc f (adj.homEquiv X _ ε) (Adjunction.effectiveEpiStruct_aux adj f ε h))
  fac ε h := (adj.homEquiv X _).injective <| by
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply, EffectiveEpi.fac]
  uniq ε h m hm := (adj.homEquiv B _).injective <| by
    rw [Equiv.apply_symm_apply]
    refine EffectiveEpi.uniq f _ _ (adj.homEquiv B _ m) ?_
    rw [← adj.homEquiv_naturality_left, hm]

/-- Definitional formula for the descended morphism of
`PaperLib.CategoryTheory.Adjunction.effectiveEpiStruct`. -/
lemma Adjunction.effectiveEpiStruct_desc (adj : L ⊣ R) {X B : C} (f : X ⟶ B) [EffectiveEpi f]
    {W : D} (ε : L.obj X ⟶ W)
    (h : ∀ {Z : D} (g₁ g₂ : Z ⟶ L.obj X), g₁ ≫ L.map f = g₂ ≫ L.map f → g₁ ≫ ε = g₂ ≫ ε) :
    (Adjunction.effectiveEpiStruct adj f).desc ε h =
      (adj.homEquiv B W).symm
        (EffectiveEpi.desc f (adj.homEquiv X W ε) (Adjunction.effectiveEpiStruct_aux adj f ε h)) :=
  rfl

/-- Applying `adj.homEquiv` to `(Adjunction.effectiveEpiStruct adj f).desc ε h` recovers the
descended morphism in `C`. -/
@[simp, grind =]
lemma Adjunction.homEquiv_effectiveEpiStruct_desc (adj : L ⊣ R) {X B : C} (f : X ⟶ B)
    [EffectiveEpi f] {W : D} (ε : L.obj X ⟶ W)
    (h : ∀ {Z : D} (g₁ g₂ : Z ⟶ L.obj X), g₁ ≫ L.map f = g₂ ≫ L.map f → g₁ ≫ ε = g₂ ≫ ε) :
    adj.homEquiv B W ((Adjunction.effectiveEpiStruct adj f).desc ε h) =
      EffectiveEpi.desc f (adj.homEquiv X W ε) (Adjunction.effectiveEpiStruct_aux adj f ε h) :=
  Equiv.apply_symm_apply _ _

/-- The left adjoint in any adjunction `L ⊣ R` preserves `Type w`-indexed effective epimorphic
families. -/
theorem Adjunction.preservesEffectiveEpiFamilies (adj : L ⊣ R) :
    L.PreservesEffectiveEpiFamilies.{w} where
  preserves X π := ⟨⟨Adjunction.effectiveEpiFamilyStruct adj X π⟩⟩

/-- The left adjoint in any adjunction `L ⊣ R` preserves finite effective epimorphic families. -/
theorem Adjunction.preservesFiniteEffectiveEpiFamilies (adj : L ⊣ R) :
    L.PreservesFiniteEffectiveEpiFamilies := by
  have := Adjunction.preservesEffectiveEpiFamilies.{0} adj
  infer_instance

/-- The left adjoint in any adjunction `L ⊣ R` preserves effective epimorphisms. -/
theorem Adjunction.preservesEffectiveEpis (adj : L ⊣ R) : L.PreservesEffectiveEpis where
  preserves f := ⟨⟨Adjunction.effectiveEpiStruct adj f⟩⟩

/-- Every left adjoint functor preserves arbitrary `Type w`-indexed effective epimorphic families,
without requiring pullbacks or colimits. -/
theorem Functor.instPreservesEffectiveEpiFamiliesOfIsLeftAdjoint
    (L : C ⥤ D) [L.IsLeftAdjoint] : L.PreservesEffectiveEpiFamilies.{w} :=
  Adjunction.preservesEffectiveEpiFamilies (_root_.CategoryTheory.Adjunction.ofIsLeftAdjoint L)

attribute [scoped instance 100] Functor.instPreservesEffectiveEpiFamiliesOfIsLeftAdjoint

/-- Every left adjoint functor preserves finite effective epimorphic families. -/
theorem Functor.instPreservesFiniteEffectiveEpiFamiliesOfIsLeftAdjoint
    (L : C ⥤ D) [L.IsLeftAdjoint] : L.PreservesFiniteEffectiveEpiFamilies :=
  Adjunction.preservesFiniteEffectiveEpiFamilies
    (_root_.CategoryTheory.Adjunction.ofIsLeftAdjoint L)

attribute [scoped instance 100] Functor.instPreservesFiniteEffectiveEpiFamiliesOfIsLeftAdjoint

/-- Every left adjoint functor preserves effective epimorphisms. -/
theorem Functor.instPreservesEffectiveEpisOfIsLeftAdjoint
    (L : C ⥤ D) [L.IsLeftAdjoint] : L.PreservesEffectiveEpis :=
  Adjunction.preservesEffectiveEpis (_root_.CategoryTheory.Adjunction.ofIsLeftAdjoint L)

attribute [scoped instance 100] Functor.instPreservesEffectiveEpisOfIsLeftAdjoint

end Adjunction

/-! ### 2. Natural isomorphism invariance and composition cancellation -/

namespace Functor

section IsoInvariance

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

private lemma effectiveEpiFamily_congr_natIso {F G : C ⥤ D} (α : F ≅ G) {ι : Type w} {B : C}
    (X : ι → C) (π : (a : ι) → X a ⟶ B)
    [EffectiveEpiFamily (fun a ↦ F.obj (X a)) (fun a ↦ F.map (π a))] :
    EffectiveEpiFamily (fun a ↦ G.obj (X a)) (fun a ↦ G.map (π a)) := by
  have : EffectiveEpiFamily (fun a ↦ F.obj (X a)) (fun a ↦ F.map (π a) ≫ α.hom.app B) :=
    inferInstance
  have hpre : EffectiveEpiFamily (fun a ↦ G.obj (X a))
      (fun a ↦ α.inv.app (X a) ≫ F.map (π a) ≫ α.hom.app B) := inferInstance
  convert hpre using 1
  funext a
  simp

/-- `Functor.PreservesEffectiveEpis` transfers across a natural isomorphism of functors. -/
theorem PreservesEffectiveEpis.of_iso {F G : C ⥤ D} [F.PreservesEffectiveEpis] (α : F ≅ G) :
    G.PreservesEffectiveEpis where
  preserves {X B} f _ := by
    have : EffectiveEpi (F.map f ≫ α.hom.app B) := inferInstance
    have hpre : EffectiveEpi (α.inv.app X ≫ F.map f ≫ α.hom.app B) := inferInstance
    simpa using hpre

/-- Naturally isomorphic functors preserve effective epimorphisms simultaneously. -/
theorem preservesEffectiveEpis_iff_of_iso {F G : C ⥤ D} (α : F ≅ G) :
    F.PreservesEffectiveEpis ↔ G.PreservesEffectiveEpis :=
  ⟨fun _ ↦ PreservesEffectiveEpis.of_iso α, fun _ ↦ PreservesEffectiveEpis.of_iso α.symm⟩

/-- `Functor.PreservesFiniteEffectiveEpiFamilies` transfers across a natural isomorphism of
functors. -/
theorem PreservesFiniteEffectiveEpiFamilies.of_iso {F G : C ⥤ D}
    [F.PreservesFiniteEffectiveEpiFamilies] (α : F ≅ G) :
    G.PreservesFiniteEffectiveEpiFamilies where
  preserves X π _ := effectiveEpiFamily_congr_natIso α X π

/-- Naturally isomorphic functors preserve finite effective epimorphic families simultaneously. -/
theorem preservesFiniteEffectiveEpiFamilies_iff_of_iso {F G : C ⥤ D} (α : F ≅ G) :
    F.PreservesFiniteEffectiveEpiFamilies ↔ G.PreservesFiniteEffectiveEpiFamilies :=
  ⟨fun _ ↦ PreservesFiniteEffectiveEpiFamilies.of_iso α,
    fun _ ↦ PreservesFiniteEffectiveEpiFamilies.of_iso α.symm⟩

/-- `Functor.PreservesEffectiveEpiFamilies` transfers across a natural isomorphism of functors. -/
theorem PreservesEffectiveEpiFamilies.of_iso {F G : C ⥤ D}
    [F.PreservesEffectiveEpiFamilies.{w}] (α : F ≅ G) :
    G.PreservesEffectiveEpiFamilies.{w} where
  preserves X π _ := effectiveEpiFamily_congr_natIso α X π

/-- Naturally isomorphic functors preserve `Type w`-indexed effective epimorphic families
simultaneously. -/
theorem preservesEffectiveEpiFamilies_iff_of_iso {F G : C ⥤ D} (α : F ≅ G) :
    F.PreservesEffectiveEpiFamilies.{w} ↔ G.PreservesEffectiveEpiFamilies.{w} :=
  ⟨fun _ ↦ PreservesEffectiveEpiFamilies.of_iso α,
    fun _ ↦ PreservesEffectiveEpiFamilies.of_iso α.symm⟩

/-- `Functor.ReflectsEffectiveEpis` transfers across a natural isomorphism of functors. -/
theorem ReflectsEffectiveEpis.of_iso {F G : C ⥤ D} [F.ReflectsEffectiveEpis] (α : F ≅ G) :
    G.ReflectsEffectiveEpis where
  reflects {X B} f hG := by
    apply F.effectiveEpi_of_map f
    have : EffectiveEpi (G.map f ≫ α.inv.app B) := inferInstance
    have hpre : EffectiveEpi (α.hom.app X ≫ G.map f ≫ α.inv.app B) := inferInstance
    simpa using hpre

/-- Naturally isomorphic functors reflect effective epimorphisms simultaneously. -/
theorem reflectsEffectiveEpis_iff_of_iso {F G : C ⥤ D} (α : F ≅ G) :
    F.ReflectsEffectiveEpis ↔ G.ReflectsEffectiveEpis :=
  ⟨fun _ ↦ ReflectsEffectiveEpis.of_iso α, fun _ ↦ ReflectsEffectiveEpis.of_iso α.symm⟩

/-- `Functor.ReflectsFiniteEffectiveEpiFamilies` transfers across a natural isomorphism of
functors. -/
theorem ReflectsFiniteEffectiveEpiFamilies.of_iso {F G : C ⥤ D}
    [F.ReflectsFiniteEffectiveEpiFamilies] (α : F ≅ G) :
    G.ReflectsFiniteEffectiveEpiFamilies where
  reflects X π hG :=
    let _ := hG
    F.finite_effectiveEpiFamily_of_map X π (effectiveEpiFamily_congr_natIso α.symm X π)

/-- Naturally isomorphic functors reflect finite effective epimorphic families simultaneously. -/
theorem reflectsFiniteEffectiveEpiFamilies_iff_of_iso {F G : C ⥤ D} (α : F ≅ G) :
    F.ReflectsFiniteEffectiveEpiFamilies ↔ G.ReflectsFiniteEffectiveEpiFamilies :=
  ⟨fun _ ↦ ReflectsFiniteEffectiveEpiFamilies.of_iso α,
    fun _ ↦ ReflectsFiniteEffectiveEpiFamilies.of_iso α.symm⟩

/-- `Functor.ReflectsEffectiveEpiFamilies` transfers across a natural isomorphism of functors. -/
theorem ReflectsEffectiveEpiFamilies.of_iso {F G : C ⥤ D}
    [F.ReflectsEffectiveEpiFamilies.{w}] (α : F ≅ G) :
    G.ReflectsEffectiveEpiFamilies.{w} where
  reflects X π hG :=
    let _ := hG
    F.effectiveEpiFamily_of_map X π (effectiveEpiFamily_congr_natIso α.symm X π)

/-- Naturally isomorphic functors reflect `Type w`-indexed effective epimorphic families
simultaneously. -/
theorem reflectsEffectiveEpiFamilies_iff_of_iso {F G : C ⥤ D} (α : F ≅ G) :
    F.ReflectsEffectiveEpiFamilies.{w} ↔ G.ReflectsEffectiveEpiFamilies.{w} :=
  ⟨fun _ ↦ ReflectsEffectiveEpiFamilies.of_iso α,
    fun _ ↦ ReflectsEffectiveEpiFamilies.of_iso α.symm⟩

/-- `Functor.EffectivelyEnough` transfers across a natural isomorphism of functors. -/
theorem EffectivelyEnough.of_iso {F G : C ⥤ D} [F.EffectivelyEnough] (α : F ≅ G) :
    G.EffectivelyEnough where
  presentation X :=
    let pX := (EffectivelyEnough.presentation (F := F) X).some
    have : EffectiveEpi pX.f := pX.effectiveEpi
    ⟨⟨pX.p, α.inv.app pX.p ≫ pX.f, inferInstance⟩⟩

/-- Naturally isomorphic functors satisfy `Functor.EffectivelyEnough` simultaneously. -/
theorem effectivelyEnough_iff_of_iso {F G : C ⥤ D} (α : F ≅ G) :
    F.EffectivelyEnough ↔ G.EffectivelyEnough :=
  ⟨fun _ ↦ EffectivelyEnough.of_iso α, fun _ ↦ EffectivelyEnough.of_iso α.symm⟩

end IsoInvariance

section CompositionCancellation

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Reflection cancellation for effective epimorphisms: if `F ⋙ G` reflects effective epimorphisms
and `G` preserves them, then `F` reflects effective epimorphisms. -/
theorem reflectsEffectiveEpis_of_comp (F : C ⥤ D) (G : D ⥤ E)
    [(F ⋙ G).ReflectsEffectiveEpis] [G.PreservesEffectiveEpis] :
    F.ReflectsEffectiveEpis where
  reflects f hF :=
    let _ := hF
    (F ⋙ G).effectiveEpi_of_map f (inferInstanceAs (EffectiveEpi (G.map (F.map f))))

/-- Reflection cancellation for finite effective epimorphic families: if `F ⋙ G` reflects finite
effective epimorphic families and `G` preserves them, then `F` reflects finite effective epimorphic
families. -/
theorem reflectsFiniteEffectiveEpiFamilies_of_comp (F : C ⥤ D) (G : D ⥤ E)
    [(F ⋙ G).ReflectsFiniteEffectiveEpiFamilies] [G.PreservesFiniteEffectiveEpiFamilies] :
    F.ReflectsFiniteEffectiveEpiFamilies where
  reflects X π hF :=
    let _ := hF
    (F ⋙ G).finite_effectiveEpiFamily_of_map X π
      (inferInstanceAs (EffectiveEpiFamily (fun a ↦ G.obj (F.obj (X a)))
        (fun a ↦ G.map (F.map (π a)))))

/-- Reflection cancellation for `Type w`-indexed effective epimorphic families: if `F ⋙ G`
reflects effective epimorphic families and `G` preserves them, then `F` reflects effective
epimorphic families. -/
theorem reflectsEffectiveEpiFamilies_of_comp (F : C ⥤ D) (G : D ⥤ E)
    [(F ⋙ G).ReflectsEffectiveEpiFamilies.{w}] [G.PreservesEffectiveEpiFamilies.{w}] :
    F.ReflectsEffectiveEpiFamilies.{w} where
  reflects X π hF :=
    let _ := hF
    (F ⋙ G).effectiveEpiFamily_of_map X π
      (inferInstanceAs (EffectiveEpiFamily (fun a ↦ G.obj (F.obj (X a)))
        (fun a ↦ G.map (F.map (π a)))))

/-- Preservation cancellation for effective epimorphisms: if `F ⋙ G` preserves effective
epimorphisms and `G` reflects them, then `F` preserves effective epimorphisms. -/
theorem preservesEffectiveEpis_of_comp (F : C ⥤ D) (G : D ⥤ E)
    [(F ⋙ G).PreservesEffectiveEpis] [G.ReflectsEffectiveEpis] :
    F.PreservesEffectiveEpis where
  preserves f _ :=
    G.effectiveEpi_of_map (F.map f) (inferInstanceAs (EffectiveEpi ((F ⋙ G).map f)))

/-- Preservation cancellation for finite effective epimorphic families: if `F ⋙ G` preserves
finite effective epimorphic families and `G` reflects them, then `F` preserves finite effective
epimorphic families. -/
theorem preservesFiniteEffectiveEpiFamilies_of_comp (F : C ⥤ D) (G : D ⥤ E)
    [(F ⋙ G).PreservesFiniteEffectiveEpiFamilies] [G.ReflectsFiniteEffectiveEpiFamilies] :
    F.PreservesFiniteEffectiveEpiFamilies where
  preserves X π _ :=
    G.finite_effectiveEpiFamily_of_map (fun a ↦ F.obj (X a)) (fun a ↦ F.map (π a))
      (inferInstanceAs (EffectiveEpiFamily (fun a ↦ (F ⋙ G).obj (X a))
        (fun a ↦ (F ⋙ G).map (π a))))

/-- Preservation cancellation for `Type w`-indexed effective epimorphic families: if `F ⋙ G`
preserves effective epimorphic families and `G` reflects them, then `F` preserves effective
epimorphic families. -/
theorem preservesEffectiveEpiFamilies_of_comp (F : C ⥤ D) (G : D ⥤ E)
    [(F ⋙ G).PreservesEffectiveEpiFamilies.{w}] [G.ReflectsEffectiveEpiFamilies.{w}] :
    F.PreservesEffectiveEpiFamilies.{w} where
  preserves X π _ :=
    G.effectiveEpiFamily_of_map (fun a ↦ F.obj (X a)) (fun a ↦ F.map (π a))
      (inferInstanceAs (EffectiveEpiFamily (fun a ↦ (F ⋙ G).obj (X a))
        (fun a ↦ (F ⋙ G).map (π a))))

end CompositionCancellation

end Functor

section EffectivelyEnoughComp

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Composition of `Functor.EffectivelyEnough`: if `F : C ⥤ D` and `G : D ⥤ E` are both
`EffectivelyEnough`, `G` preserves effective epimorphisms, and `E` is `Preregular` (so effective
epimorphisms in `E` compose), then `F ⋙ G` is `EffectivelyEnough`. -/
theorem Functor.instEffectivelyEnoughComp (F : C ⥤ D) (G : D ⥤ E)
    [F.EffectivelyEnough] [G.EffectivelyEnough] [G.PreservesEffectiveEpis] [Preregular E] :
    (F ⋙ G).EffectivelyEnough where
  presentation X :=
    let pX := (EffectivelyEnough.presentation (F := G) X).some
    let pY := (EffectivelyEnough.presentation (F := F) pX.p).some
    have : EffectiveEpi pX.f := pX.effectiveEpi
    have : EffectiveEpi pY.f := pY.effectiveEpi
    ⟨⟨pY.p, G.map pY.f ≫ pX.f, inferInstance⟩⟩

attribute [scoped instance] Functor.instEffectivelyEnoughComp

end EffectivelyEnoughComp

/-! ### 3. (Co)limit criteria for preserving and reflecting effective epimorphisms -/

section ColimitCriteria

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- If `f : X ⟶ B` is an effective epimorphism admitting a kernel pair `pullback f f`, and
`F : C ⥤ D` preserves the coequalizer of `(pullback.fst f f, pullback.snd f f)`, then `F.map f` is
an effective epimorphism — without requiring `F` to preserve pullbacks. -/
theorem effectiveEpi_map_of_preservesCoequalizer (F : C ⥤ D) {X B : C} (f : X ⟶ B)
    [EffectiveEpi f] [HasPullback f f]
    [PreservesColimit (parallelPair (pullback.fst f f) (pullback.snd f f)) F] :
    EffectiveEpi (F.map f) := by
  let hc : IsColimit (Cofork.ofπ f pullback.condition) :=
    isColimitCoforkOfEffectiveEpi f (pullback.cone f f) (pullback.isLimit f f)
  let hcMap := isColimitCoforkMapOfIsColimit F pullback.condition hc
  exact RegularEpi.effectiveEpi (Cofork.IsColimit.regularEpi hcMap)

/-- Any functor `F : C ⥤ D` that preserves coequalizers preserves effective epimorphisms whenever
every effective epimorphism in `C` admits a kernel pair. -/
theorem Functor.PreservesEffectiveEpis.of_preservesCoequalizers (F : C ⥤ D)
    [∀ {X B : C} (f : X ⟶ B) [EffectiveEpi f], HasPullback f f]
    [PreservesColimitsOfShape WalkingParallelPair F] : F.PreservesEffectiveEpis where
  preserves f := effectiveEpi_map_of_preservesCoequalizer F f

/-- If `f : X ⟶ B` admits a kernel pair preserved by `F : C ⥤ D` and `F` reflects the coequalizer
of `(pullback.fst f f, pullback.snd f f)`, then `EffectiveEpi (F.map f)` implies
`EffectiveEpi f`. -/
theorem effectiveEpi_of_map_of_reflectsCoequalizer (F : C ⥤ D) {X B : C} (f : X ⟶ B)
    [HasPullback f f] [PreservesLimit (cospan f f) F]
    [ReflectsColimit (parallelPair (pullback.fst f f) (pullback.snd f f)) F]
    (hf : EffectiveEpi (F.map f)) : EffectiveEpi f := by
  let hpMap := isLimitPullbackConeMapOfIsLimit F pullback.condition (pullbackIsPullback f f)
  let hcMap := @isColimitCoforkOfEffectiveEpi _ _ _ _ (F.map f) hf _ hpMap
  let hc := isColimitOfIsColimitCoforkMap F pullback.condition hcMap
  exact effectiveEpi_of_kernelPair f hc

/-- If `C` has pullbacks and `F : C ⥤ D` preserves pullbacks and reflects coequalizers, then `F`
reflects effective epimorphisms. -/
theorem Functor.ReflectsEffectiveEpis.of_preservesPullbacks_of_reflectsCoequalizers (F : C ⥤ D)
    [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F]
    [ReflectsColimitsOfShape WalkingParallelPair F] : F.ReflectsEffectiveEpis where
  reflects f hf := effectiveEpi_of_map_of_reflectsCoequalizer F f hf

/-- Out of a `Regular` category `C`, any coequalizer-preserving functor `F : C ⥤ D` preserves
effective epimorphisms. -/
theorem Functor.preservesEffectiveEpis_of_regular [Regular C] (F : C ⥤ D)
    [PreservesColimitsOfShape WalkingParallelPair F] : F.PreservesEffectiveEpis :=
  Functor.PreservesEffectiveEpis.of_preservesCoequalizers F

/-- Out of a `Regular` category `C`, any conservative functor `F : C ⥤ D` that preserves pullbacks
and coequalizers reflects effective epimorphisms. -/
theorem Functor.reflectsEffectiveEpis_of_regular [Regular C] (F : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan F] [PreservesColimitsOfShape WalkingParallelPair F]
    [F.ReflectsIsomorphisms] : F.ReflectsEffectiveEpis where
  reflects {_ _} f hf := by
    have : HasCoequalizer (pullback.fst f f) (pullback.snd f f) :=
      Regular.hasCoequalizer_of_isKernelPair (IsKernelPair.of_hasPullback f)
    have : ReflectsColimit (parallelPair (pullback.fst f f) (pullback.snd f f)) F :=
      reflectsColimit_of_reflectsIsomorphisms _ F
    exact effectiveEpi_of_map_of_reflectsCoequalizer F f hf

/-- When `F : C ⥤ D` both preserves and reflects effective epimorphisms, `F.map f` is an effective
epimorphism if and only if `f` is. -/
@[grind =]
theorem Functor.effectiveEpi_map_iff (F : C ⥤ D) [F.PreservesEffectiveEpis]
    [F.ReflectsEffectiveEpis] {X B : C} (f : X ⟶ B) :
    EffectiveEpi (F.map f) ↔ EffectiveEpi f :=
  ⟨fun hf ↦ F.effectiveEpi_of_map f hf, fun _ ↦ inferInstance⟩

/-- For a conservative functor `F : C ⥤ D` out of a `Regular` category `C` preserving pullbacks and
coequalizers, `F.map f` is an effective epimorphism if and only if `f` is. -/
theorem Functor.effectiveEpi_map_iff_of_regular [Regular C] (F : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan F] [PreservesColimitsOfShape WalkingParallelPair F]
    [F.ReflectsIsomorphisms] {X B : C} (f : X ⟶ B) :
    EffectiveEpi (F.map f) ↔ EffectiveEpi f := by
  have := Functor.preservesEffectiveEpis_of_regular F
  have := Functor.reflectsEffectiveEpis_of_regular F
  exact Functor.effectiveEpi_map_iff F f

end ColimitCriteria

/-! ### 4. Automatic reflection for fully faithful functors with `EffectivelyEnough` -/

section FullyFaithfulEffectivelyEnough

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Auxiliary compatibility lemma for
`PaperLib.CategoryTheory.Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough`: a
family `fun a ↦ F.map (e a)` coequalizes relations coequalized by `fun a ↦ F.map (π a)` whenever
`e` coequalizes relations coequalized by `π` in `C`. -/
lemma Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough_aux
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.EffectivelyEnough]
    {α : Type w} {B W : C} (X : α → C) (π : (a : α) → X a ⟶ B) (e : (a : α) → X a ⟶ W)
    (h : ∀ {Z : C} (a₁ a₂ : α) (g₁ : Z ⟶ X a₁) (g₂ : Z ⟶ X a₂),
      g₁ ≫ π a₁ = g₂ ≫ π a₂ → g₁ ≫ e a₁ = g₂ ≫ e a₂)
    {Z : D} (a₁ a₂ : α) (g₁ : Z ⟶ F.obj (X a₁)) (g₂ : Z ⟶ F.obj (X a₂))
    (hg : g₁ ≫ F.map (π a₁) = g₂ ≫ F.map (π a₂)) :
    g₁ ≫ F.map (e a₁) = g₂ ≫ F.map (e a₂) := by
  let pZ := (EffectivelyEnough.presentation (F := F) Z).some
  have : Epi pZ.f := @epi_of_effectiveEpi _ _ _ _ pZ.f pZ.effectiveEpi
  rw [← cancel_epi pZ.f, ← Category.assoc, ← Category.assoc]
  have hpre : F.preimage (pZ.f ≫ g₁) ≫ π a₁ = F.preimage (pZ.f ≫ g₂) ≫ π a₂ :=
    F.map_injective (by simp [Category.assoc, hg])
  have he := h a₁ a₂ (F.preimage (pZ.f ≫ g₁)) (F.preimage (pZ.f ≫ g₂)) hpre
  simpa [Category.assoc] using congrArg (fun k ↦ F.map k) he

/-- Every fully faithful functor `F : C ⥤ D` satisfying `F.EffectivelyEnough` reflects explicit
`EffectiveEpiFamilyStruct` data from `(fun a ↦ F.obj (X a), fun a ↦ F.map (π a))` back to `(X, π)`,
by testing compatibility in `D` against effective presentations from `C`. -/
@[expose]
noncomputable def Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.EffectivelyEnough]
    {α : Type w} {B : C} (X : α → C) (π : (a : α) → X a ⟶ B)
    [EffectiveEpiFamily (fun a ↦ F.obj (X a)) (fun a ↦ F.map (π a))] :
    EffectiveEpiFamilyStruct X π where
  desc {_} e h := F.preimage <|
    EffectiveEpiFamily.desc (fun a ↦ F.obj (X a)) (fun a ↦ F.map (π a))
      (fun a ↦ F.map (e a))
      (Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough_aux F X π e h)
  fac {_} e h a := F.map_injective <| by
    rw [F.map_comp, F.map_preimage]
    exact EffectiveEpiFamily.fac (fun a ↦ F.obj (X a)) (fun a ↦ F.map (π a))
      (fun a ↦ F.map (e a))
      (Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough_aux F X π e h) a
  uniq {_} e h m hm := F.map_injective <| by
    rw [F.map_preimage]
    refine EffectiveEpiFamily.uniq (fun a ↦ F.obj (X a)) (fun a ↦ F.map (π a))
      (fun a ↦ F.map (e a))
      (Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough_aux F X π e h)
      (F.map m) fun a ↦ ?_
    rw [← F.map_comp, hm a]

/-- Definitional formula for the descended morphism of
`PaperLib.CategoryTheory.Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough`. -/
lemma Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough_desc
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.EffectivelyEnough]
    {α : Type w} {B W : C} (X : α → C) (π : (a : α) → X a ⟶ B)
    [EffectiveEpiFamily (fun a ↦ F.obj (X a)) (fun a ↦ F.map (π a))]
    (e : (a : α) → X a ⟶ W)
    (h : ∀ {Z : C} (a₁ a₂ : α) (g₁ : Z ⟶ X a₁) (g₂ : Z ⟶ X a₂),
      g₁ ≫ π a₁ = g₂ ≫ π a₂ → g₁ ≫ e a₁ = g₂ ≫ e a₂) :
    (Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough F X π).desc e h =
      F.preimage (EffectiveEpiFamily.desc (fun a ↦ F.obj (X a)) (fun a ↦ F.map (π a))
        (fun a ↦ F.map (e a))
        (Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough_aux F X π e h)) :=
  rfl

/-- Applying `F.map` to the descended morphism of
`PaperLib.CategoryTheory.Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough` recovers
the descended morphism `EffectiveEpiFamily.desc` in `D`. -/
@[simp, grind =]
lemma Functor.map_effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough_desc
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.EffectivelyEnough]
    {α : Type w} {B W : C} (X : α → C) (π : (a : α) → X a ⟶ B)
    [EffectiveEpiFamily (fun a ↦ F.obj (X a)) (fun a ↦ F.map (π a))]
    (e : (a : α) → X a ⟶ W)
    (h : ∀ {Z : C} (a₁ a₂ : α) (g₁ : Z ⟶ X a₁) (g₂ : Z ⟶ X a₂),
      g₁ ≫ π a₁ = g₂ ≫ π a₂ → g₁ ≫ e a₁ = g₂ ≫ e a₂) :
    F.map ((Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough F X π).desc e h) =
      EffectiveEpiFamily.desc (fun a ↦ F.obj (X a)) (fun a ↦ F.map (π a))
        (fun a ↦ F.map (e a))
        (Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough_aux F X π e h) :=
  F.map_preimage _

/-- Every fully faithful functor `F : C ⥤ D` satisfying `F.EffectivelyEnough` automatically
reflects `Type w`-indexed effective epimorphic families. -/
theorem Functor.reflectsEffectiveEpiFamilies_of_full_of_faithful_of_effectivelyEnough
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.EffectivelyEnough] :
    F.ReflectsEffectiveEpiFamilies.{w} where
  reflects X π hF :=
    let _ := hF
    ⟨⟨Functor.effectiveEpiFamilyStructOfFullyFaithfulEffectivelyEnough F X π⟩⟩

/-- Every fully faithful functor `F : C ⥤ D` satisfying `F.EffectivelyEnough` automatically
reflects finite effective epimorphic families. -/
theorem Functor.reflectsFiniteEffectiveEpiFamilies_of_full_of_faithful_of_effectivelyEnough
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.EffectivelyEnough] :
    F.ReflectsFiniteEffectiveEpiFamilies := by
  have := Functor.reflectsEffectiveEpiFamilies_of_full_of_faithful_of_effectivelyEnough.{0} F
  infer_instance

/-- Every fully faithful functor `F : C ⥤ D` satisfying `F.EffectivelyEnough` automatically
reflects effective epimorphisms. -/
theorem Functor.reflectsEffectiveEpis_of_full_of_faithful_of_effectivelyEnough
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.EffectivelyEnough] :
    F.ReflectsEffectiveEpis := by
  have := Functor.reflectsFiniteEffectiveEpiFamilies_of_full_of_faithful_of_effectivelyEnough F
  infer_instance

/-- Strengthened form of `CategoryTheory.Functor.reflects_preregular` omitting the redundant
`[F.ReflectsEffectiveEpis]` assumption: any fully faithful `EffectivelyEnough` functor `F : C ⥤ D`
into a `Preregular` category `D` that preserves effective epimorphisms forces `Preregular C`. -/
theorem Functor.reflects_preregular_of_preservesEffectiveEpis
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.EffectivelyEnough] [F.PreservesEffectiveEpis]
    [Preregular D] : Preregular C := by
  have := Functor.reflectsEffectiveEpis_of_full_of_faithful_of_effectivelyEnough F
  exact F.reflects_preregular

/-- Strengthened form of `CategoryTheory.Functor.reflects_precoherent` omitting the redundant
`[F.ReflectsFiniteEffectiveEpiFamilies]` assumption: any fully faithful `EffectivelyEnough` functor
`F : C ⥤ D` into a `Precoherent` category `D` that preserves finite effective epimorphic families
forces `Precoherent C`. -/
theorem Functor.reflects_precoherent_of_preservesFiniteEffectiveEpiFamilies
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.EffectivelyEnough]
    [F.PreservesFiniteEffectiveEpiFamilies] [Precoherent D] : Precoherent C := by
  have := Functor.reflectsFiniteEffectiveEpiFamilies_of_full_of_faithful_of_effectivelyEnough F
  exact F.reflects_precoherent

end FullyFaithfulEffectivelyEnough

/-! ### 5. Slice (`Over S`), coslice (`Under S`), and `[Nontrivial]` separation witnesses -/

namespace Over

universe w v u

variable {C : Type u} [Category.{v} C]

/-- Auxiliary compatibility lemma for `Over.effectiveEpiFamilyStructOfLeft`: a family of slice
morphisms compatible with relations in `Over S` induces an underlying family compatible with
relations in `C`. -/
lemma effectiveEpiFamilyStructOfLeft_aux {S : C} {α : Type w} {B W : Over S}
    (X : α → Over S) (π : (a : α) → X a ⟶ B) (e : (a : α) → X a ⟶ W)
    (he : ∀ {Z : Over S} (a₁ a₂ : α) (g₁ : Z ⟶ X a₁) (g₂ : Z ⟶ X a₂),
      g₁ ≫ π a₁ = g₂ ≫ π a₂ → g₁ ≫ e a₁ = g₂ ≫ e a₂)
    {Z : C} (a₁ a₂ : α) (g₁ : Z ⟶ (X a₁).left) (g₂ : Z ⟶ (X a₂).left)
    (hg : g₁ ≫ (π a₁).left = g₂ ≫ (π a₂).left) :
    g₁ ≫ (e a₁).left = g₂ ≫ (e a₂).left := by
  have hw : g₂ ≫ (X a₂).hom = g₁ ≫ (X a₁).hom := by
    rw [← Over.w (π a₂), ← Over.w (π a₁), ← Category.assoc, ← Category.assoc, hg]
  let φ₁ : Over.mk (g₁ ≫ (X a₁).hom) ⟶ X a₁ := Over.homMk g₁ rfl
  let φ₂ : Over.mk (g₁ ≫ (X a₁).hom) ⟶ X a₂ := Over.homMk g₂ hw
  have hφ : φ₁ ≫ π a₁ = φ₂ ≫ π a₂ := by
    ext
    simpa [φ₁, φ₂] using hg
  simpa [φ₁, φ₂] using congrArg Over.Hom.left (he a₁ a₂ φ₁ φ₂ hφ)

/-- Family generalization of `CategoryTheory.Over.effectiveEpi_of_effectiveEpi_left`: a family
`π : (a : α) → X a ⟶ B` in `Over S` carries an explicit `EffectiveEpiFamilyStruct` whenever its
underlying family `fun a ↦ (π a).left` in `C` is effective epimorphic, with zero limit assumptions
on `C`. -/
@[expose]
noncomputable def effectiveEpiFamilyStructOfLeft {S : C} {α : Type w} {B : Over S}
    (X : α → Over S) (π : (a : α) → X a ⟶ B)
    [EffectiveEpiFamily (fun a ↦ (X a).left) (fun a ↦ (π a).left)] :
    EffectiveEpiFamilyStruct X π where
  desc {W} e he := Over.homMk
    (EffectiveEpiFamily.desc (fun a ↦ (X a).left) (fun a ↦ (π a).left)
      (fun a ↦ (e a).left) (effectiveEpiFamilyStructOfLeft_aux X π e he))
    (EffectiveEpiFamily.hom_ext (fun a ↦ (X a).left) (fun a ↦ (π a).left) _ _ fun a ↦ by
      rw [← Category.assoc,
        EffectiveEpiFamily.fac (fun a ↦ (X a).left) (fun a ↦ (π a).left)
          (fun a ↦ (e a).left) (effectiveEpiFamilyStructOfLeft_aux X π e he) a,
        Over.w, Over.w])
  fac {W} e he a := Over.OverMorphism.ext <|
    EffectiveEpiFamily.fac (fun a ↦ (X a).left) (fun a ↦ (π a).left)
      (fun a ↦ (e a).left) (effectiveEpiFamilyStructOfLeft_aux X π e he) a
  uniq {W} e he m hm := Over.OverMorphism.ext <|
    EffectiveEpiFamily.uniq (fun a ↦ (X a).left) (fun a ↦ (π a).left)
      (fun a ↦ (e a).left) (effectiveEpiFamilyStructOfLeft_aux X π e he) m.left
      (fun a ↦ congrArg Over.Hom.left (hm a))

/-- The underlying morphism of `(Over.effectiveEpiFamilyStructOfLeft X π).desc e he` is the
descended morphism of the underlying family in `C`. -/
@[simp, grind =]
lemma effectiveEpiFamilyStructOfLeft_desc_left {S : C} {α : Type w} {B W : Over S}
    (X : α → Over S) (π : (a : α) → X a ⟶ B)
    [EffectiveEpiFamily (fun a ↦ (X a).left) (fun a ↦ (π a).left)]
    (e : (a : α) → X a ⟶ W)
    (he : ∀ {Z : Over S} (a₁ a₂ : α) (g₁ : Z ⟶ X a₁) (g₂ : Z ⟶ X a₂),
      g₁ ≫ π a₁ = g₂ ≫ π a₂ → g₁ ≫ e a₁ = g₂ ≫ e a₂) :
    ((effectiveEpiFamilyStructOfLeft X π).desc e he).left =
      EffectiveEpiFamily.desc (fun a ↦ (X a).left) (fun a ↦ (π a).left)
        (fun a ↦ (e a).left) (effectiveEpiFamilyStructOfLeft_aux X π e he) :=
  rfl

/-- A family of morphisms in `Over S` is effective epimorphic whenever its underlying family in `C`
is effective epimorphic, with zero limit assumptions on `C`. -/
theorem effectiveEpiFamily_of_left {S : C} {α : Type w} {B : Over S}
    (X : α → Over S) (π : (a : α) → X a ⟶ B)
    [EffectiveEpiFamily (fun a ↦ (X a).left) (fun a ↦ (π a).left)] :
    EffectiveEpiFamily X π :=
  ⟨⟨effectiveEpiFamilyStructOfLeft X π⟩⟩

end Over

section OverForgetReflects

universe w v u

variable {C : Type u} [Category.{v} C]

/-- For every object `S : C`, the slice forgetful functor `Over.forget S : Over S ⥤ C` reflects
arbitrary `Type w`-indexed effective epimorphic families without any limit assumptions on `C`. -/
theorem Over.instReflectsEffectiveEpiFamiliesForget (S : C) :
    (Over.forget S).ReflectsEffectiveEpiFamilies.{w} where
  reflects X π h :=
    let _ : EffectiveEpiFamily (fun a ↦ (X a).left) (fun a ↦ (π a).left) := h
    Over.effectiveEpiFamily_of_left X π

attribute [scoped instance] Over.instReflectsEffectiveEpiFamiliesForget

end OverForgetReflects

namespace Over

open scoped PaperLib.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C]

/-- When `C` has binary products, `Over.forget S : Over S ⥤ C` is left adjoint to `Over.star S`
(`Over.forgetAdjStar S`) and therefore preserves arbitrary `Type w`-indexed effective epimorphic
families. -/
theorem preservesEffectiveEpiFamilies_forget [HasBinaryProducts C] (S : C) :
    (Over.forget S).PreservesEffectiveEpiFamilies.{w} :=
  Adjunction.preservesEffectiveEpiFamilies (_root_.CategoryTheory.Over.forgetAdjStar S)

/-- When `C` has binary products, a morphism `f : X ⟶ Y` in `Over S` is an effective epimorphism
if and only if its underlying morphism `f.left` in `C` is an effective epimorphism. -/
@[grind =]
theorem effectiveEpi_iff_left [HasBinaryProducts C] {S : C} {X Y : Over S} (f : X ⟶ Y) :
    EffectiveEpi f ↔ EffectiveEpi f.left :=
  ⟨fun _ ↦ inferInstanceAs (EffectiveEpi ((Over.forget S).map f)), fun _ ↦ inferInstance⟩

/-- When `C` has binary products, a family `π : (a : α) → X a ⟶ B` in `Over S` is effective
epimorphic if and only if its underlying family `fun a ↦ (π a).left` in `C` is effective
epimorphic. -/
@[grind =]
theorem effectiveEpiFamily_iff_left [HasBinaryProducts C] {S : C} {α : Type w} {B : Over S}
    (X : α → Over S) (π : (a : α) → X a ⟶ B) :
    EffectiveEpiFamily X π ↔ EffectiveEpiFamily (fun a ↦ (X a).left) (fun a ↦ (π a).left) :=
  ⟨fun _ ↦ inferInstanceAs
      (EffectiveEpiFamily (fun a ↦ (Over.forget S).obj (X a))
        (fun a ↦ (Over.forget S).map (π a))),
    fun _ ↦ effectiveEpiFamily_of_left X π⟩

/-- When `C` admits pullbacks along `q : S' ⟶ S`, slice postcomposition
`Over.map q : Over S' ⥤ Over S` is left adjoint to `Over.pullback q` (`Over.mapPullbackAdj q`) and
hence preserves arbitrary `Type w`-indexed effective epimorphic families. -/
theorem preservesEffectiveEpiFamilies_map {S' S : C} (q : S' ⟶ S) [HasPullbacksAlong q] :
    (Over.map q).PreservesEffectiveEpiFamilies.{w} :=
  Adjunction.preservesEffectiveEpiFamilies (_root_.CategoryTheory.Over.mapPullbackAdj q)

end Over

namespace Under

universe w v u

variable {C : Type u} [Category.{v} C]

/-- When `C` admits pushouts along `q : S ⟶ S'`, coslice cobase-change
`Under.pushout q : Under S ⥤ Under S'` is left adjoint to `Under.map q` (`Under.mapPushoutAdj q`)
and hence preserves arbitrary `Type w`-indexed effective epimorphic families. -/
theorem preservesEffectiveEpiFamilies_pushout {S S' : C} (q : S ⟶ S') [HasPushoutsAlong q] :
    (Under.pushout q).PreservesEffectiveEpiFamilies.{w} :=
  Adjunction.preservesEffectiveEpiFamilies (_root_.CategoryTheory.Under.mapPushoutAdj q)

end Under

section SeparationWitnesses

private def trivialActionFunctor (G : Type 0) [Monoid G] : Type 0 ⥤ Action (Type 0) G where
  obj X := Action.trivial G X
  map f := { hom := f, comm _ := rfl }

private def fixedPointsFunctor (G : Type 0) [Monoid G] : Action (Type 0) G ⥤ Type 0 where
  obj M := { x : M.V // ∀ g : G, M.ρ g x = x }
  map f := TypeCat.ofHom fun x ↦ ⟨f.hom x.1, fun g ↦
    (Action.hom_comm_apply f g x.1).symm.trans (congrArg f.hom (x.2 g))⟩

private def trivialFixedPointsAdj (G : Type 0) [Monoid G] :
    trivialActionFunctor G ⊣ fixedPointsFunctor G :=
  Adjunction.mkOfHomEquiv
    { homEquiv X M :=
        { toFun φ := TypeCat.ofHom fun x ↦ ⟨φ.hom x, fun g ↦ (Action.hom_comm_apply φ g x).symm⟩
          invFun ψ :=
            { hom := TypeCat.ofHom fun x ↦ (ψ x).1
              comm g := ConcreteCategory.hom_ext _ _ fun x ↦ ((ψ x).2 g).symm }
          left_inv φ := by ext x; rfl
          right_inv ψ := by ext x; rfl }
      homEquiv_naturality_left_symm _ _ := by ext x; rfl
      homEquiv_naturality_right _ _ := by ext x; rfl }

private lemma effectiveEpi_types_iff_surjective {X Y : Type 0} (f : X ⟶ Y) :
    EffectiveEpi f ↔ Function.Surjective f := by
  rw [effectiveEpi_iff_effectiveEpiFamily]
  refine (CategoryTheory.Types.effectiveEpiFamily_iff
    (fun (_ : Unit) ↦ X) (fun (_ : Unit) ↦ f)).trans ?_
  exact ⟨fun h y ↦ let ⟨_, x, hx⟩ := h y; ⟨x, hx⟩, fun h y ↦ ⟨(), h y⟩⟩

private lemma bool_ne_punit : (Bool : Type 0) ≠ PUnit := fun h ↦ by
  let e : Bool ≅ PUnit := eqToIso h
  have ht : e.hom true = e.hom false := Subsingleton.elim _ _
  have htf : true = false := by
    calc
      true = (e.hom ≫ e.inv) true := by simp
      _ = e.inv (e.hom true) := rfl
      _ = e.inv (e.hom false) := congrArg e.inv ht
      _ = (e.hom ≫ e.inv) false := rfl
      _ = false := by simp
  exact Bool.noConfusion htf

/-- Negative separation witness for `Functor.PreservesEffectiveEpis`: unlike left adjoints, a right
adjoint between `[Nontrivial]` categories need not preserve effective epimorphisms. Specifically,
the fixed-points functor `Action (Type 0) (Multiplicative (ZMod 2)) ⥤ Type 0` (right adjoint to
the trivial-action functor) sends the surjective equivariant map
`Action.leftRegular G ⟶ Action.trivial G PUnit` (`EffectiveEpi`) to a map from the empty fixed-point
type into `PUnit` (`¬ EffectiveEpi`). -/
theorem exists_rightAdjoint_not_preservesEffectiveEpis :
    ∃ (C D : Type 1) (_ : LargeCategory C) (_ : LargeCategory D)
      (_ : Nontrivial C) (_ : Nontrivial D) (R : C ⥤ D) (_ : R.IsRightAdjoint)
      (X Y : C) (f : X ⟶ Y),
      EffectiveEpi f ∧ ¬ EffectiveEpi (R.map f) ∧ ¬ R.PreservesEffectiveEpis := by
  let G := Multiplicative (ZMod 2)
  let R : Action (Type 0) G ⥤ Type 0 := fixedPointsFunctor G
  have hAdj : R.IsRightAdjoint := (trivialFixedPointsAdj G).isRightAdjoint
  have hNtD : Nontrivial (Type 0) := ⟨Bool, PUnit, bool_ne_punit⟩
  have hNtC : Nontrivial (Action (Type 0) G) :=
    ⟨Action.trivial G Bool, Action.trivial G PUnit, fun h ↦ bool_ne_punit (congrArg Action.V h)⟩
  let f : Action.leftRegular G ⟶ Action.trivial G PUnit :=
    { hom := TypeCat.ofHom fun _ ↦ PUnit.unit
      comm _ := rfl }
  have hf : EffectiveEpi f := by
    rw [effectiveEpi_iff_effectiveEpiFamily]
    refine (Action.effectiveEpiFamily_iff
      (fun (_ : Unit) ↦ Action.leftRegular G) (fun (_ : Unit) ↦ f)).mpr ?_
    exact fun ⟨⟩ ↦ ⟨(), (1 : G), rfl⟩
  have hNotRf : ¬ EffectiveEpi (R.map f) := fun hRf ↦ by
    have hSurj : Function.Surjective (R.map f) := (effectiveEpi_types_iff_surjective _).mp hRf
    obtain ⟨⟨x, hx⟩, _⟩ := hSurj ⟨PUnit.unit, fun _ ↦ rfl⟩
    let x' : G := x
    let g0 : G := Multiplicative.ofAdd (1 : ZMod 2)
    have hmove : g0 * x' = x' := (Action.ofMulAction_apply g0 x').symm.trans (hx g0)
    have hg0 : g0 = 1 := mul_right_cancel (hmove.trans (one_mul x').symm)
    exact one_ne_zero (congrArg Multiplicative.toAdd hg0)
  exact ⟨Action (Type 0) G, Type 0, inferInstance, inferInstance, hNtC, hNtD, R, hAdj,
    Action.leftRegular G, Action.trivial G PUnit, f, hf, hNotRf,
    fun hPres ↦ hNotRf (@Functor.map_effectiveEpi _ _ _ _ R hPres _ _ f hf)⟩

/-- Negative separation witness for `Functor.ReflectsEffectiveEpis`: the constant functor
`(Functor.const (Type 0)).obj PUnit : Type 0 ⥤ Type 0` sends the non-surjective constant map
`fun _ ↦ true : Bool ⟶ Bool` (`¬ EffectiveEpi` on `[Nontrivial] Bool`) to `𝟙 PUnit`
(`EffectiveEpi`), hence does not reflect effective epimorphisms. -/
theorem exists_functor_not_reflectsEffectiveEpis :
    ∃ (F : Type 0 ⥤ Type 0) (X Y : Type 0) (_ : Nontrivial X) (_ : Nontrivial Y) (f : X ⟶ Y),
      EffectiveEpi (F.map f) ∧ ¬ EffectiveEpi f ∧ ¬ F.ReflectsEffectiveEpis := by
  let F : Type 0 ⥤ Type 0 := (Functor.const (Type 0)).obj PUnit
  let f : Bool ⟶ Bool := TypeCat.ofHom fun _ ↦ true
  have hMap : EffectiveEpi (F.map f) := by
    change EffectiveEpi (𝟙 PUnit)
    infer_instance
  have hNot : ¬ EffectiveEpi f := fun hf ↦ by
    obtain ⟨_, hx⟩ := (effectiveEpi_types_iff_surjective f).mp hf false
    exact Bool.noConfusion hx
  exact ⟨F, Bool, Bool, inferInstance, inferInstance, f, hMap, hNot,
    fun hRefl ↦ hNot (@Functor.effectiveEpi_of_map _ _ _ _ F hRefl _ _ f hMap)⟩

end SeparationWitnesses

end CategoryTheory

end PaperLib
