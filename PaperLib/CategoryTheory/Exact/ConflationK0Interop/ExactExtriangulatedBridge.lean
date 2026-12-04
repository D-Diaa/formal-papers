module

public import PaperLib.CategoryTheory.Extriangulated.ExactStructureBridge
public import TauCeti.CategoryTheory.Exact.Conflation

import PaperLib.CategoryTheory.Extriangulated.Defs
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.ZMod.Basic
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.BaseChange
import TauCeti.CategoryTheory.Exact.ExactStructure
import TauCeti.CategoryTheory.Exact.Functor
import TauCeti.CategoryTheory.Exact.Split
import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum
import TauCeti.CategoryTheory.Exact.YonedaExt.Basic

/-!
# Interoperability Between Quillen Conflation Categories and Extriangulated Categories

This module bridges Quillen exact structures (`TauCeti.ExactStructure`), conflation categories
(`TauCeti.ConflationClass.ConflationCategory`), conflation-exact and conflation-reflecting functors
(`TauCeti.ExactStructure.IsConflationExact`, `TauCeti.ExactStructure.ReflectsConflations`), and
admissible base/cobase change with Nakaoka–Palu extriangulated structures
(`CategoryTheory.ExtriangulatedStructure.ofExactStructure` and `ofAbelian`).

## Main declarations

- `CategoryTheory.ConflationK0Interop.conflation_iff_extriangulatedRealizes`: a short complex `S`
  is an `E`-conflation iff `⟨S.X₂, S.f, S.g⟩` realizes some extension class in
  `ExtriangulatedStructure.ofExactStructure E`.
- `CategoryTheory.ConflationK0Interop.ext1OfConflation`,
  `CategoryTheory.ConflationK0Interop.realizes_ext1OfConflation`,
  `CategoryTheory.ConflationK0Interop.realizes_eq_ext1OfConflation_iff`,
  `CategoryTheory.ConflationK0Interop.realizes_zero_iff_nonempty_splitting`: canonical Yoneda
  extension class of a conflation, uniqueness of realizing classes, and characterization of
  split realizations.
- `CategoryTheory.ConflationK0Interop.conflationCategoryToETriangle`,
  `CategoryTheory.ConflationK0Interop.eTriangleToConflationCategory`,
  `CategoryTheory.ConflationK0Interop.conflationCategoryEquivETriangle`: equivalence of categories
  `E.ConflationCategory ≌ (ExtriangulatedStructure.ofExactStructure E).ETriangle`, together with
  its `@[simp]` API, isomorphism correspondence, and abelian specialization
  `abelianConflationCategoryEquivETriangle`.
- `CategoryTheory.ConflationK0Interop.isConflationExact_iff_map_extriangulatedIsConflation`,
  `CategoryTheory.ConflationK0Interop.isConflationExact_iff_map_extriangulatedRealizes`,
  `CategoryTheory.ConflationK0Interop.reflectsConflations_iff_reflects_extriangulatedIsConflation`,
  `CategoryTheory.ConflationK0Interop.extriangulatedIsConflation_map_iff`,
  `CategoryTheory.ConflationK0Interop.conflationExactMapETriangleFunctor`,
  `CategoryTheory.ConflationK0Interop.ext1MapOfConflationExact`: functoriality of `ETriangle`,
  `Realizes`, inflations, deflations, and Yoneda `Ext¹` under conflation-exact and
  conflation-reflecting functors.
- `CategoryTheory.ConflationK0Interop.realizes_pushforward_cobaseChange`,
  `CategoryTheory.ConflationK0Interop.realizes_pullback_baseChange`,
  `CategoryTheory.ConflationK0Interop.extriangulatedIsConflation_cobaseChange`,
  `CategoryTheory.ConflationK0Interop.extriangulatedIsConflation_baseChange`: compatibility of
  pushouts/pullbacks of conflations with `pushforward`/`pullback` on `Realizes`, composition
  stability of inflations and deflations, and specialization to `TauCeti.ExactStructure.split C`.
- Non-degenerate non-split and split witnesses in `ModuleCat.{0} ℤ` and functor witnesses.
-/

public section

namespace CategoryTheory.ConflationK0Interop

open CategoryTheory.Limits

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

section ConflationsAndRealizations

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A short complex `S` is a conflation for `E` if and only if there exists an extension class
`δ ∈ E(S.X₃, S.X₁)` realized by `⟨S.X₂, S.f, S.g⟩` in
`ExtriangulatedStructure.ofExactStructure E`. -/
theorem conflation_iff_extriangulatedRealizes (E : TauCeti.ExactStructure C) (S : ShortComplex C) :
    E.Conflation S ↔
      ∃ δ : ((ExtriangulatedStructure.ofExactStructure E).E.obj (Opposite.op S.X₃)).obj S.X₁,
        (ExtriangulatedStructure.ofExactStructure E).Realizes δ ⟨S.X₂, S.f, S.g⟩ :=
  (ExtriangulatedStructure.ofExactStructure_isConflation_shortComplex_iff E S).symm

/-- Explicit-morphism characterization: `ShortComplex.mk f g h` is an `E`-conflation if and only
if `⟨B, f, g⟩` realizes some extension class in `ExtriangulatedStructure.ofExactStructure E`. -/
theorem conflation_mk_iff_extriangulatedRealizes (E : TauCeti.ExactStructure C)
    {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (h : f ≫ g = 0) :
    E.Conflation (ShortComplex.mk f g h) ↔
      ∃ δ : ((ExtriangulatedStructure.ofExactStructure E).E.obj (Opposite.op D)).obj A,
        (ExtriangulatedStructure.ofExactStructure E).Realizes δ ⟨B, f, g⟩ :=
  conflation_iff_extriangulatedRealizes E (ShortComplex.mk f g h)

/-- Extriangulated conflations in `ExtriangulatedStructure.ofExactStructure E` coincide with
`E`-conflations of short complexes. -/
theorem extriangulatedIsConflation_iff_conflation (E : TauCeti.ExactStructure C)
    (S : ShortComplex C) :
    (ExtriangulatedStructure.ofExactStructure E).IsConflation S.f S.g ↔ E.Conflation S :=
  ExtriangulatedStructure.ofExactStructure_isConflation_shortComplex_iff E S

/-- Explicit-morphism form of `extriangulatedIsConflation_iff_conflation`. -/
theorem extriangulatedIsConflation_mk_iff (E : TauCeti.ExactStructure C)
    {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    (ExtriangulatedStructure.ofExactStructure E).IsConflation f g ↔
      ∃ h : f ≫ g = 0, E.Conflation (ShortComplex.mk f g h) :=
  ExtriangulatedStructure.ofExactStructure_isConflation_iff E f g

/-- The `E`-extension associated to a conflation `S`. -/
@[expose] def extensionOfConflation (E : TauCeti.ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) : E.Extension S.X₃ S.X₁ :=
  ⟨S.X₂, S.f, S.g, S.zero, hS⟩

@[simp] theorem extensionOfConflation_obj (E : TauCeti.ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) : (extensionOfConflation E hS).obj = S.X₂ := rfl

@[simp] theorem extensionOfConflation_f (E : TauCeti.ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) : (extensionOfConflation E hS).f = S.f := rfl

@[simp] theorem extensionOfConflation_g (E : TauCeti.ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) : (extensionOfConflation E hS).g = S.g := rfl

/-- The canonical Yoneda extension class `ext1OfConflation E hS` realized by a conflation `S`. -/
@[expose] def ext1OfConflation (E : TauCeti.ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) : E.Ext1 S.X₃ S.X₁ :=
  TauCeti.ExactStructure.Ext1.mk (extensionOfConflation E hS)

theorem ext1OfConflation_def (E : TauCeti.ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) :
    ext1OfConflation E hS = TauCeti.ExactStructure.Ext1.mk (extensionOfConflation E hS) := rfl

/-- A conflation `S` realizes its canonical Yoneda extension class `ext1OfConflation E hS`. -/
theorem realizes_ext1OfConflation (E : TauCeti.ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) :
    (ExtriangulatedStructure.ofExactStructure E).Realizes
      (ext1OfConflation E hS) ⟨S.X₂, S.f, S.g⟩ :=
  ExtriangulatedStructure.ofExactStructure_realizes_mk E (extensionOfConflation E hS)

/-- For a conflation `S`, an extension class `δ` is realized by `⟨S.X₂, S.f, S.g⟩` if and only if
`δ = ext1OfConflation E hS`. -/
theorem realizes_eq_ext1OfConflation_iff (E : TauCeti.ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S)
    (δ : ((ExtriangulatedStructure.ofExactStructure E).E.obj (Opposite.op S.X₃)).obj S.X₁) :
    (ExtriangulatedStructure.ofExactStructure E).Realizes δ ⟨S.X₂, S.f, S.g⟩ ↔
      δ = ext1OfConflation E hS := by
  refine (ExtriangulatedStructure.ofExactStructure_realizes_iff E (δ : E.Ext1 S.X₃ S.X₁)
    S.f S.g).trans ⟨?_, ?_⟩
  · rintro ⟨_, _, rfl⟩; rfl
  · rintro rfl; exact ⟨S.zero, hS, rfl⟩

/-- Uniqueness of the extension class realized by a three-term sequence in
`ExtriangulatedStructure.ofExactStructure E`. -/
theorem realizes_unique (E : TauCeti.ExactStructure C) {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    {δ₁ δ₂ : ((ExtriangulatedStructure.ofExactStructure E).E.obj (Opposite.op D)).obj A}
    (h₁ : (ExtriangulatedStructure.ofExactStructure E).Realizes δ₁ ⟨B, f, g⟩)
    (h₂ : (ExtriangulatedStructure.ofExactStructure E).Realizes δ₂ ⟨B, f, g⟩) : δ₁ = δ₂ := by
  obtain ⟨_, hc, rfl⟩ :=
    (ExtriangulatedStructure.ofExactStructure_realizes_iff E (δ₁ : E.Ext1 D A) f g).mp h₁
  exact ((realizes_eq_ext1OfConflation_iff E hc δ₂).mp h₂).symm

/-- Two conflations with the same outer terms have equal `ext1OfConflation` classes if and only if
they are isomorphic over the identity on the outer terms. -/
theorem ext1OfConflation_eq_iff (E : TauCeti.ExactStructure C)
    {A B₁ B₂ D : C} {f₁ : A ⟶ B₁} {g₁ : B₁ ⟶ D} {h₁ : f₁ ≫ g₁ = 0}
    {f₂ : A ⟶ B₂} {g₂ : B₂ ⟶ D} {h₂ : f₂ ≫ g₂ = 0}
    (hc₁ : E.Conflation (ShortComplex.mk f₁ g₁ h₁))
    (hc₂ : E.Conflation (ShortComplex.mk f₂ g₂ h₂)) :
    ext1OfConflation E hc₁ = ext1OfConflation E hc₂ ↔
      ∃ φ : B₁ ≅ B₂, f₁ ≫ φ.hom = f₂ ∧ φ.hom ≫ g₂ = g₁ := by
  rw [ext1OfConflation_def, ext1OfConflation_def, TauCeti.ExactStructure.Ext1.mk_eq_mk_iff,
    TauCeti.ExactStructure.Extension.rel_iff]
  rfl

/-- A short complex `S` realizes `0` in `ExtriangulatedStructure.ofExactStructure E` if and only
if `S` splits. -/
theorem realizes_zero_iff_nonempty_splitting (E : TauCeti.ExactStructure C) (S : ShortComplex C) :
    (ExtriangulatedStructure.ofExactStructure E).Realizes
      (0 : ((ExtriangulatedStructure.ofExactStructure E).E.obj (Opposite.op S.X₃)).obj S.X₁)
      ⟨S.X₂, S.f, S.g⟩ ↔ Nonempty S.Splitting := by
  refine ⟨fun h0 ↦ ?_, fun ⟨sp⟩ ↦ sp.realizes_zero (ExtriangulatedStructure.ofExactStructure E)⟩
  obtain ⟨h, hc, heq⟩ :=
    (ExtriangulatedStructure.ofExactStructure_realizes_iff E (0 : E.Ext1 S.X₃ S.X₁) S.f S.g).mp h0
  have hrel : (⟨S.X₂, S.f, S.g, h, hc⟩ : E.Extension S.X₃ S.X₁).Rel
      (TauCeti.ExactStructure.Extension.trivial E S.X₃ S.X₁) :=
    (TauCeti.ExactStructure.Ext1.mk_eq_mk_iff _ _).mp
      (heq.trans TauCeti.ExactStructure.Ext1.zero_def)
  obtain ⟨φ, hφ₁, hφ₂⟩ := (TauCeti.ExactStructure.Extension.rel_iff _ _).mp hrel
  dsimp at hφ₁ hφ₂
  refine ⟨⟨φ.hom ≫ biprod.fst, biprod.inr ≫ φ.inv, by simp [reassoc_of% hφ₁],
    by simp [← hφ₂], ?_⟩⟩
  have ht := congrArg (fun ψ ↦ φ.hom ≫ ψ ≫ φ.inv) (biprod.total (X := S.X₁) (Y := S.X₃))
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc] at ht
  rw [← Category.assoc φ.hom biprod.fst, ← Category.assoc φ.hom biprod.snd, hφ₂,
    Category.id_comp, φ.hom_inv_id] at ht
  have hfst : biprod.inl ≫ φ.inv = S.f := by
    rw [← hφ₁, Category.assoc, φ.hom_inv_id, Category.comp_id]
  rwa [hfst] at ht

/-- The canonical extension class `ext1OfConflation E hS` vanishes if and only if `S` splits. -/
theorem ext1OfConflation_eq_zero_iff (E : TauCeti.ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) :
    ext1OfConflation E hS = 0 ↔ Nonempty S.Splitting :=
  eq_comm.trans ((realizes_eq_ext1OfConflation_iff E hS 0).symm.trans
    (realizes_zero_iff_nonempty_splitting E S))

/-- Any morphism `φ : S ⟶ T` in `E.ConflationCategory` automatically induces a morphism of
`𝔼`-extensions `(φ.hom.τ₁, φ.hom.τ₃)` via
`TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk`. -/
theorem isExtMorphism_of_conflationHom {E : TauCeti.ExactStructure C}
    {S T : E.ConflationCategory} (φ : S ⟶ T) :
    (ExtriangulatedStructure.ofExactStructure E).IsExtMorphism
      (ext1OfConflation E S.property) (ext1OfConflation E T.property) φ.hom.τ₁ φ.hom.τ₃ := by
  change (ext1OfConflation E S.property).pushout φ.hom.τ₁ =
    (ext1OfConflation E T.property).pullback φ.hom.τ₃
  rw [ext1OfConflation_def, ext1OfConflation_def]
  exact TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk
    φ.hom.τ₂ φ.hom.comm₁₂.symm φ.hom.comm₂₃

/-- The functor from `E.ConflationCategory` to
`(ExtriangulatedStructure.ofExactStructure E).ETriangle` assigning to each conflation `S` its
canonical Yoneda class `ext1OfConflation E S.property`. -/
@[expose] noncomputable def conflationCategoryToETriangle (E : TauCeti.ExactStructure C) :
    E.ConflationCategory ⥤ (ExtriangulatedStructure.ofExactStructure E).ETriangle where
  obj S :=
    { obj₁ := S.obj.X₁, obj₂ := S.obj.X₂, obj₃ := S.obj.X₃
      hom₁ := S.obj.f, hom₂ := S.obj.g
      ext := ext1OfConflation E S.property
      realizes := realizes_ext1OfConflation E S.property }
  map φ :=
    { hom₁ := φ.hom.τ₁, hom₂ := φ.hom.τ₂, hom₃ := φ.hom.τ₃
      comm₁₂ := φ.hom.comm₁₂.symm, comm₂₃ := φ.hom.comm₂₃
      isExtMorphism := isExtMorphism_of_conflationHom φ }
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

@[simp] theorem conflationCategoryToETriangle_obj_obj₁ (E : TauCeti.ExactStructure C)
    (S : E.ConflationCategory) : ((conflationCategoryToETriangle E).obj S).obj₁ = S.obj.X₁ := rfl

@[simp] theorem conflationCategoryToETriangle_obj_obj₂ (E : TauCeti.ExactStructure C)
    (S : E.ConflationCategory) : ((conflationCategoryToETriangle E).obj S).obj₂ = S.obj.X₂ := rfl

@[simp] theorem conflationCategoryToETriangle_obj_obj₃ (E : TauCeti.ExactStructure C)
    (S : E.ConflationCategory) : ((conflationCategoryToETriangle E).obj S).obj₃ = S.obj.X₃ := rfl

@[simp] theorem conflationCategoryToETriangle_obj_hom₁ (E : TauCeti.ExactStructure C)
    (S : E.ConflationCategory) : ((conflationCategoryToETriangle E).obj S).hom₁ = S.obj.f := rfl

@[simp] theorem conflationCategoryToETriangle_obj_hom₂ (E : TauCeti.ExactStructure C)
    (S : E.ConflationCategory) : ((conflationCategoryToETriangle E).obj S).hom₂ = S.obj.g := rfl

@[simp] theorem conflationCategoryToETriangle_obj_ext (E : TauCeti.ExactStructure C)
    (S : E.ConflationCategory) :
    ((conflationCategoryToETriangle E).obj S).ext = ext1OfConflation E S.property := rfl

@[simp] theorem conflationCategoryToETriangle_map_hom₁ (E : TauCeti.ExactStructure C)
    {S T : E.ConflationCategory} (φ : S ⟶ T) :
    ((conflationCategoryToETriangle E).map φ).hom₁ = φ.hom.τ₁ := rfl

@[simp] theorem conflationCategoryToETriangle_map_hom₂ (E : TauCeti.ExactStructure C)
    {S T : E.ConflationCategory} (φ : S ⟶ T) :
    ((conflationCategoryToETriangle E).map φ).hom₂ = φ.hom.τ₂ := rfl

@[simp] theorem conflationCategoryToETriangle_map_hom₃ (E : TauCeti.ExactStructure C)
    {S T : E.ConflationCategory} (φ : S ⟶ T) :
    ((conflationCategoryToETriangle E).map φ).hom₃ = φ.hom.τ₃ := rfl

/-- The underlying short complex of an `𝔼`-triangle in `ExtriangulatedStructure.ofExactStructure E`
is an `E`-conflation. -/
theorem conflation_of_eTriangle {E : TauCeti.ExactStructure C}
    (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    E.Conflation (ShortComplex.mk T.hom₁ T.hom₂
      ((ExtriangulatedStructure.ofExactStructure E).comp_eq_zero_of_realizes T.realizes)) :=
  ((ExtriangulatedStructure.ofExactStructure_isConflation_iff E T.hom₁ T.hom₂).mp
    T.isConflation).2

/-- The functor from `(ExtriangulatedStructure.ofExactStructure E).ETriangle` to
`E.ConflationCategory` forgetting the `𝔼`-extension class and keeping the underlying conflation. -/
@[expose] noncomputable def eTriangleToConflationCategory (E : TauCeti.ExactStructure C) :
    (ExtriangulatedStructure.ofExactStructure E).ETriangle ⥤ E.ConflationCategory where
  obj T :=
    ⟨ShortComplex.mk T.hom₁ T.hom₂
        ((ExtriangulatedStructure.ofExactStructure E).comp_eq_zero_of_realizes T.realizes),
      conflation_of_eTriangle T⟩
  map ψ :=
    TauCeti.ConflationClass.ConflationCategory.homMk ψ.hom₁ ψ.hom₂ ψ.hom₃ ψ.comm₁₂.symm ψ.comm₂₃
  map_id _ := by apply ObjectProperty.hom_ext; ext <;> simp
  map_comp _ _ := by apply ObjectProperty.hom_ext; ext <;> simp

@[simp] theorem eTriangleToConflationCategory_obj_obj_X₁ (E : TauCeti.ExactStructure C)
    (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((eTriangleToConflationCategory E).obj T).obj.X₁ = T.obj₁ := rfl

@[simp] theorem eTriangleToConflationCategory_obj_obj_X₂ (E : TauCeti.ExactStructure C)
    (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((eTriangleToConflationCategory E).obj T).obj.X₂ = T.obj₂ := rfl

@[simp] theorem eTriangleToConflationCategory_obj_obj_X₃ (E : TauCeti.ExactStructure C)
    (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((eTriangleToConflationCategory E).obj T).obj.X₃ = T.obj₃ := rfl

@[simp] theorem eTriangleToConflationCategory_obj_obj_f (E : TauCeti.ExactStructure C)
    (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((eTriangleToConflationCategory E).obj T).obj.f = T.hom₁ := rfl

@[simp] theorem eTriangleToConflationCategory_obj_obj_g (E : TauCeti.ExactStructure C)
    (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((eTriangleToConflationCategory E).obj T).obj.g = T.hom₂ := rfl

@[simp] theorem eTriangleToConflationCategory_map_hom_τ₁ (E : TauCeti.ExactStructure C)
    {T T' : (ExtriangulatedStructure.ofExactStructure E).ETriangle} (ψ : T ⟶ T') :
    ((eTriangleToConflationCategory E).map ψ).hom.τ₁ = ψ.hom₁ :=
  TauCeti.ConflationClass.ConflationCategory.homMk_hom_τ₁ _ _ _ _ _

@[simp] theorem eTriangleToConflationCategory_map_hom_τ₂ (E : TauCeti.ExactStructure C)
    {T T' : (ExtriangulatedStructure.ofExactStructure E).ETriangle} (ψ : T ⟶ T') :
    ((eTriangleToConflationCategory E).map ψ).hom.τ₂ = ψ.hom₂ :=
  TauCeti.ConflationClass.ConflationCategory.homMk_hom_τ₂ _ _ _ _ _

@[simp] theorem eTriangleToConflationCategory_map_hom_τ₃ (E : TauCeti.ExactStructure C)
    {T T' : (ExtriangulatedStructure.ofExactStructure E).ETriangle} (ψ : T ⟶ T') :
    ((eTriangleToConflationCategory E).map ψ).hom.τ₃ = ψ.hom₃ :=
  TauCeti.ConflationClass.ConflationCategory.homMk_hom_τ₃ _ _ _ _ _

@[simp] theorem eTriangle_isoMk_hom_hom₁ {S : ExtriangulatedStructure.{w} C} {T T' : S.ETriangle}
    (e₁ : T.obj₁ ≅ T'.obj₁) (e₂ : T.obj₂ ≅ T'.obj₂) (e₃ : T.obj₃ ≅ T'.obj₃)
    (h₁₂ : T.hom₁ ≫ e₂.hom = e₁.hom ≫ T'.hom₁) (h₂₃ : e₂.hom ≫ T'.hom₂ = T.hom₂ ≫ e₃.hom)
    (hδ : S.IsExtMorphism T.ext T'.ext e₁.hom e₃.hom) :
    (ExtriangulatedStructure.ETriangle.isoMk e₁ e₂ e₃ h₁₂ h₂₃ hδ).hom.hom₁ = e₁.hom := rfl

@[simp] theorem eTriangle_isoMk_hom_hom₂ {S : ExtriangulatedStructure.{w} C} {T T' : S.ETriangle}
    (e₁ : T.obj₁ ≅ T'.obj₁) (e₂ : T.obj₂ ≅ T'.obj₂) (e₃ : T.obj₃ ≅ T'.obj₃)
    (h₁₂ : T.hom₁ ≫ e₂.hom = e₁.hom ≫ T'.hom₁) (h₂₃ : e₂.hom ≫ T'.hom₂ = T.hom₂ ≫ e₃.hom)
    (hδ : S.IsExtMorphism T.ext T'.ext e₁.hom e₃.hom) :
    (ExtriangulatedStructure.ETriangle.isoMk e₁ e₂ e₃ h₁₂ h₂₃ hδ).hom.hom₂ = e₂.hom := rfl

@[simp] theorem eTriangle_isoMk_hom_hom₃ {S : ExtriangulatedStructure.{w} C} {T T' : S.ETriangle}
    (e₁ : T.obj₁ ≅ T'.obj₁) (e₂ : T.obj₂ ≅ T'.obj₂) (e₃ : T.obj₃ ≅ T'.obj₃)
    (h₁₂ : T.hom₁ ≫ e₂.hom = e₁.hom ≫ T'.hom₁) (h₂₃ : e₂.hom ≫ T'.hom₂ = T.hom₂ ≫ e₃.hom)
    (hδ : S.IsExtMorphism T.ext T'.ext e₁.hom e₃.hom) :
    (ExtriangulatedStructure.ETriangle.isoMk e₁ e₂ e₃ h₁₂ h₂₃ hδ).hom.hom₃ = e₃.hom := rfl

@[simp] theorem eTriangle_isoMk_inv_hom₁ {S : ExtriangulatedStructure.{w} C} {T T' : S.ETriangle}
    (e₁ : T.obj₁ ≅ T'.obj₁) (e₂ : T.obj₂ ≅ T'.obj₂) (e₃ : T.obj₃ ≅ T'.obj₃)
    (h₁₂ : T.hom₁ ≫ e₂.hom = e₁.hom ≫ T'.hom₁) (h₂₃ : e₂.hom ≫ T'.hom₂ = T.hom₂ ≫ e₃.hom)
    (hδ : S.IsExtMorphism T.ext T'.ext e₁.hom e₃.hom) :
    (ExtriangulatedStructure.ETriangle.isoMk e₁ e₂ e₃ h₁₂ h₂₃ hδ).inv.hom₁ = e₁.inv := rfl

@[simp] theorem eTriangle_isoMk_inv_hom₂ {S : ExtriangulatedStructure.{w} C} {T T' : S.ETriangle}
    (e₁ : T.obj₁ ≅ T'.obj₁) (e₂ : T.obj₂ ≅ T'.obj₂) (e₃ : T.obj₃ ≅ T'.obj₃)
    (h₁₂ : T.hom₁ ≫ e₂.hom = e₁.hom ≫ T'.hom₁) (h₂₃ : e₂.hom ≫ T'.hom₂ = T.hom₂ ≫ e₃.hom)
    (hδ : S.IsExtMorphism T.ext T'.ext e₁.hom e₃.hom) :
    (ExtriangulatedStructure.ETriangle.isoMk e₁ e₂ e₃ h₁₂ h₂₃ hδ).inv.hom₂ = e₂.inv := rfl

@[simp] theorem eTriangle_isoMk_inv_hom₃ {S : ExtriangulatedStructure.{w} C} {T T' : S.ETriangle}
    (e₁ : T.obj₁ ≅ T'.obj₁) (e₂ : T.obj₂ ≅ T'.obj₂) (e₃ : T.obj₃ ≅ T'.obj₃)
    (h₁₂ : T.hom₁ ≫ e₂.hom = e₁.hom ≫ T'.hom₁) (h₂₃ : e₂.hom ≫ T'.hom₂ = T.hom₂ ≫ e₃.hom)
    (hδ : S.IsExtMorphism T.ext T'.ext e₁.hom e₃.hom) :
    (ExtriangulatedStructure.ETriangle.isoMk e₁ e₂ e₃ h₁₂ h₂₃ hδ).inv.hom₃ = e₃.inv := rfl

/-- The category of conflations `E.ConflationCategory` is equivalent to the category of
`𝔼`-triangles `(ExtriangulatedStructure.ofExactStructure E).ETriangle`. -/
@[expose] noncomputable def conflationCategoryEquivETriangle (E : TauCeti.ExactStructure C) :
    E.ConflationCategory ≌ (ExtriangulatedStructure.ofExactStructure E).ETriangle where
  functor := conflationCategoryToETriangle E
  inverse := eTriangleToConflationCategory E
  unitIso := NatIso.ofComponents
    (fun S ↦ TauCeti.ConflationClass.ConflationCategory.isoMk
      (eqToIso (by rfl : ((𝟭 E.ConflationCategory).obj S).obj.X₁ =
        ((conflationCategoryToETriangle E ⋙ eTriangleToConflationCategory E).obj S).obj.X₁))
      (eqToIso (by rfl : ((𝟭 E.ConflationCategory).obj S).obj.X₂ =
        ((conflationCategoryToETriangle E ⋙ eTriangleToConflationCategory E).obj S).obj.X₂))
      (eqToIso (by rfl : ((𝟭 E.ConflationCategory).obj S).obj.X₃ =
        ((conflationCategoryToETriangle E ⋙ eTriangleToConflationCategory E).obj S).obj.X₃))
      (by erw [eqToIso.hom, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)
      (by erw [eqToIso.hom, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl))
    (fun φ ↦ by
      apply ObjectProperty.hom_ext
      apply ShortComplex.hom_ext <;>
        · simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
            ObjectProperty.FullSubcategory.comp_hom, ShortComplex.comp_τ₁, ShortComplex.comp_τ₂,
            ShortComplex.comp_τ₃, TauCeti.ConflationClass.ConflationCategory.isoMk_hom_hom_τ₁,
            TauCeti.ConflationClass.ConflationCategory.isoMk_hom_hom_τ₂,
            TauCeti.ConflationClass.ConflationCategory.isoMk_hom_hom_τ₃,
            eTriangleToConflationCategory_map_hom_τ₁, eTriangleToConflationCategory_map_hom_τ₂,
            eTriangleToConflationCategory_map_hom_τ₃, conflationCategoryToETriangle_map_hom₁,
            conflationCategoryToETriangle_map_hom₂, conflationCategoryToETriangle_map_hom₃,
            eqToIso.hom]
          erw [eqToHom_refl, Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents
    (fun T ↦ ExtriangulatedStructure.ETriangle.isoMk
      (eqToIso (by rfl : ((eTriangleToConflationCategory E ⋙
        conflationCategoryToETriangle E).obj T).obj₁ = T.obj₁))
      (eqToIso (by rfl : ((eTriangleToConflationCategory E ⋙
        conflationCategoryToETriangle E).obj T).obj₂ = T.obj₂))
      (eqToIso (by rfl : ((eTriangleToConflationCategory E ⋙
        conflationCategoryToETriangle E).obj T).obj₃ = T.obj₃))
      (by erw [eqToIso.hom, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)
      (by erw [eqToIso.hom, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)
      (by
        let δ : E.Ext1 T.obj₃ T.obj₁ := T.ext
        change (ext1OfConflation E (conflation_of_eTriangle T)).pushout (𝟙 T.obj₁) =
          δ.pullback (𝟙 T.obj₃)
        rw [TauCeti.ExactStructure.Ext1.pushout_id, TauCeti.ExactStructure.Ext1.pullback_id]
        exact ((realizes_eq_ext1OfConflation_iff E (conflation_of_eTriangle T) T.ext).mp
          T.realizes).symm))
    (fun ψ ↦ by
      ext <;>
        · simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map,
            ExtriangulatedStructure.ETriangle.comp_hom₁,
              ExtriangulatedStructure.ETriangle.comp_hom₂,
            ExtriangulatedStructure.ETriangle.comp_hom₃, eTriangle_isoMk_hom_hom₁,
            eTriangle_isoMk_hom_hom₂, eTriangle_isoMk_hom_hom₃,
            conflationCategoryToETriangle_map_hom₁, conflationCategoryToETriangle_map_hom₂,
            conflationCategoryToETriangle_map_hom₃, eTriangleToConflationCategory_map_hom_τ₁,
            eTriangleToConflationCategory_map_hom_τ₂, eTriangleToConflationCategory_map_hom_τ₃,
            eqToIso.hom]
          erw [eqToHom_refl, Category.comp_id, Category.id_comp])
  functor_unitIso_comp S := by
    ext <;>
      · simp only [Functor.id_obj, Functor.comp_obj, ExtriangulatedStructure.ETriangle.comp_hom₁,
          ExtriangulatedStructure.ETriangle.comp_hom₂, ExtriangulatedStructure.ETriangle.comp_hom₃,
          ExtriangulatedStructure.ETriangle.id_hom₁, ExtriangulatedStructure.ETriangle.id_hom₂,
          ExtriangulatedStructure.ETriangle.id_hom₃, NatIso.ofComponents_hom_app,
          conflationCategoryToETriangle_map_hom₁, conflationCategoryToETriangle_map_hom₂,
          conflationCategoryToETriangle_map_hom₃,
          TauCeti.ConflationClass.ConflationCategory.isoMk_hom_hom_τ₁,
          TauCeti.ConflationClass.ConflationCategory.isoMk_hom_hom_τ₂,
          TauCeti.ConflationClass.ConflationCategory.isoMk_hom_hom_τ₃,
          eTriangle_isoMk_hom_hom₁, eTriangle_isoMk_hom_hom₂, eTriangle_isoMk_hom_hom₃,
          eqToIso.hom]
        erw [eqToHom_refl, Category.comp_id]; rfl

@[simp] theorem conflationCategoryEquivETriangle_functor (E : TauCeti.ExactStructure C) :
    (conflationCategoryEquivETriangle E).functor = conflationCategoryToETriangle E := rfl

@[simp] theorem conflationCategoryEquivETriangle_inverse (E : TauCeti.ExactStructure C) :
    (conflationCategoryEquivETriangle E).inverse = eTriangleToConflationCategory E := rfl

@[simp] theorem conflationCategoryEquivETriangle_unitIso_hom_app_hom_τ₁
    (E : TauCeti.ExactStructure C) (S : E.ConflationCategory) :
    ((conflationCategoryEquivETriangle E).unitIso.hom.app S).hom.τ₁ = 𝟙 S.obj.X₁ := by
  dsimp only [conflationCategoryEquivETriangle]
  rw [NatIso.ofComponents_hom_app _ _,
    TauCeti.ConflationClass.ConflationCategory.isoMk_hom_hom_τ₁ _ _ _ _ _, eqToIso.hom]
  erw [eqToHom_refl]; rfl

@[simp] theorem conflationCategoryEquivETriangle_unitIso_hom_app_hom_τ₂
    (E : TauCeti.ExactStructure C) (S : E.ConflationCategory) :
    ((conflationCategoryEquivETriangle E).unitIso.hom.app S).hom.τ₂ = 𝟙 S.obj.X₂ := by
  dsimp only [conflationCategoryEquivETriangle]
  rw [NatIso.ofComponents_hom_app _ _,
    TauCeti.ConflationClass.ConflationCategory.isoMk_hom_hom_τ₂ _ _ _ _ _, eqToIso.hom]
  erw [eqToHom_refl]; rfl

@[simp] theorem conflationCategoryEquivETriangle_unitIso_hom_app_hom_τ₃
    (E : TauCeti.ExactStructure C) (S : E.ConflationCategory) :
    ((conflationCategoryEquivETriangle E).unitIso.hom.app S).hom.τ₃ = 𝟙 S.obj.X₃ := by
  dsimp only [conflationCategoryEquivETriangle]
  rw [NatIso.ofComponents_hom_app _ _,
    TauCeti.ConflationClass.ConflationCategory.isoMk_hom_hom_τ₃ _ _ _ _ _, eqToIso.hom]
  erw [eqToHom_refl]; rfl

@[simp] theorem conflationCategoryEquivETriangle_unitIso_inv_app_hom_τ₁
    (E : TauCeti.ExactStructure C) (S : E.ConflationCategory) :
    ((conflationCategoryEquivETriangle E).unitIso.inv.app S).hom.τ₁ = 𝟙 S.obj.X₁ := by
  dsimp only [conflationCategoryEquivETriangle]
  rw [NatIso.ofComponents_inv_app _ _,
    TauCeti.ConflationClass.ConflationCategory.isoMk_inv_hom_τ₁ _ _ _ _ _, eqToIso.inv]
  erw [eqToHom_refl]; rfl

@[simp] theorem conflationCategoryEquivETriangle_unitIso_inv_app_hom_τ₂
    (E : TauCeti.ExactStructure C) (S : E.ConflationCategory) :
    ((conflationCategoryEquivETriangle E).unitIso.inv.app S).hom.τ₂ = 𝟙 S.obj.X₂ := by
  dsimp only [conflationCategoryEquivETriangle]
  rw [NatIso.ofComponents_inv_app _ _,
    TauCeti.ConflationClass.ConflationCategory.isoMk_inv_hom_τ₂ _ _ _ _ _, eqToIso.inv]
  erw [eqToHom_refl]; rfl

@[simp] theorem conflationCategoryEquivETriangle_unitIso_inv_app_hom_τ₃
    (E : TauCeti.ExactStructure C) (S : E.ConflationCategory) :
    ((conflationCategoryEquivETriangle E).unitIso.inv.app S).hom.τ₃ = 𝟙 S.obj.X₃ := by
  dsimp only [conflationCategoryEquivETriangle]
  rw [NatIso.ofComponents_inv_app _ _,
    TauCeti.ConflationClass.ConflationCategory.isoMk_inv_hom_τ₃ _ _ _ _ _, eqToIso.inv]
  erw [eqToHom_refl]; rfl

@[simp] theorem conflationCategoryEquivETriangle_counitIso_hom_app_hom₁
    (E : TauCeti.ExactStructure C) (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((conflationCategoryEquivETriangle E).counitIso.hom.app T).hom₁ = 𝟙 T.obj₁ := by
  dsimp only [conflationCategoryEquivETriangle]
  rw [NatIso.ofComponents_hom_app _ _, eTriangle_isoMk_hom_hom₁ _ _ _ _ _ _, eqToIso.hom]
  erw [eqToHom_refl]; rfl

@[simp] theorem conflationCategoryEquivETriangle_counitIso_hom_app_hom₂
    (E : TauCeti.ExactStructure C) (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((conflationCategoryEquivETriangle E).counitIso.hom.app T).hom₂ = 𝟙 T.obj₂ := by
  dsimp only [conflationCategoryEquivETriangle]
  rw [NatIso.ofComponents_hom_app _ _, eTriangle_isoMk_hom_hom₂ _ _ _ _ _ _, eqToIso.hom]
  erw [eqToHom_refl]; rfl

@[simp] theorem conflationCategoryEquivETriangle_counitIso_hom_app_hom₃
    (E : TauCeti.ExactStructure C) (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((conflationCategoryEquivETriangle E).counitIso.hom.app T).hom₃ = 𝟙 T.obj₃ := by
  dsimp only [conflationCategoryEquivETriangle]
  rw [NatIso.ofComponents_hom_app _ _, eTriangle_isoMk_hom_hom₃ _ _ _ _ _ _, eqToIso.hom]
  erw [eqToHom_refl]; rfl

@[simp] theorem conflationCategoryEquivETriangle_counitIso_inv_app_hom₁
    (E : TauCeti.ExactStructure C) (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((conflationCategoryEquivETriangle E).counitIso.inv.app T).hom₁ = 𝟙 T.obj₁ := by
  dsimp only [conflationCategoryEquivETriangle]
  rw [NatIso.ofComponents_inv_app _ _, eTriangle_isoMk_inv_hom₁ _ _ _ _ _ _, eqToIso.inv]
  erw [eqToHom_refl]; rfl

@[simp] theorem conflationCategoryEquivETriangle_counitIso_inv_app_hom₂
    (E : TauCeti.ExactStructure C) (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((conflationCategoryEquivETriangle E).counitIso.inv.app T).hom₂ = 𝟙 T.obj₂ := by
  dsimp only [conflationCategoryEquivETriangle]
  rw [NatIso.ofComponents_inv_app _ _, eTriangle_isoMk_inv_hom₂ _ _ _ _ _ _, eqToIso.inv]
  erw [eqToHom_refl]; rfl

@[simp] theorem conflationCategoryEquivETriangle_counitIso_inv_app_hom₃
    (E : TauCeti.ExactStructure C) (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((conflationCategoryEquivETriangle E).counitIso.inv.app T).hom₃ = 𝟙 T.obj₃ := by
  dsimp only [conflationCategoryEquivETriangle]
  rw [NatIso.ofComponents_inv_app _ _, eTriangle_isoMk_inv_hom₃ _ _ _ _ _ _, eqToIso.inv]
  erw [eqToHom_refl]; rfl

/-- A morphism of conflations `φ` maps to an isomorphism of `𝔼`-triangles under
`conflationCategoryToETriangle E` if and only if `φ` is an isomorphism in `E.ConflationCategory`. -/
theorem conflationCategoryToETriangle_map_isIso_iff (E : TauCeti.ExactStructure C)
    {S T : E.ConflationCategory} (φ : S ⟶ T) :
    IsIso ((conflationCategoryToETriangle E).map φ) ↔ IsIso φ := by
  rw [ExtriangulatedStructure.ETriangle.isIso_iff,
    TauCeti.ConflationClass.ConflationCategory.isIso_iff]
  rfl

/-- A morphism `ψ` of `𝔼`-triangles maps to an isomorphism of conflations under
`eTriangleToConflationCategory E` if and only if `ψ` is an isomorphism in `ETriangle`. -/
theorem eTriangleToConflationCategory_map_isIso_iff (E : TauCeti.ExactStructure C)
    {T T' : (ExtriangulatedStructure.ofExactStructure E).ETriangle} (ψ : T ⟶ T') :
    IsIso ((eTriangleToConflationCategory E).map ψ) ↔ IsIso ψ := by
  rw [TauCeti.ConflationClass.ConflationCategory.isIso_iff,
    ExtriangulatedStructure.ETriangle.isIso_iff]
  simp only [eTriangleToConflationCategory_map_hom_τ₁,
    eTriangleToConflationCategory_map_hom_τ₂, eTriangleToConflationCategory_map_hom_τ₃]
  exact Iff.rfl

section AbelianSpecialization

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- In an abelian category `A`, a short complex `S` is short exact if and only if `⟨S.X₂, S.f, S.g⟩`
realizes some extension class in `ExtriangulatedStructure.ofAbelian A`. -/
theorem shortExact_iff_ofAbelian_realizes (S : ShortComplex A) :
    S.ShortExact ↔
      ∃ δ : ((ExtriangulatedStructure.ofAbelian A).E.obj (Opposite.op S.X₃)).obj S.X₁,
        (ExtriangulatedStructure.ofAbelian A).Realizes δ ⟨S.X₂, S.f, S.g⟩ := by
  rw [← TauCeti.ExactStructure.abelian_conflation, ExtriangulatedStructure.ofAbelian_def]
  exact conflation_iff_extriangulatedRealizes (TauCeti.ExactStructure.abelian A) S

/-- In an abelian category `A`, a short complex `S` realizes `0` in
`ExtriangulatedStructure.ofAbelian A` if and only if `S` splits. -/
theorem ofAbelian_realizes_zero_iff_nonempty_splitting (S : ShortComplex A) :
    (ExtriangulatedStructure.ofAbelian A).Realizes
      (0 : ((ExtriangulatedStructure.ofAbelian A).E.obj (Opposite.op S.X₃)).obj S.X₁)
      ⟨S.X₂, S.f, S.g⟩ ↔ Nonempty S.Splitting := by
  rw [ExtriangulatedStructure.ofAbelian_def]
  exact realizes_zero_iff_nonempty_splitting (TauCeti.ExactStructure.abelian A) S

end AbelianSpecialization

/-- Equivalence between the category of conflations (short exact sequences) of an abelian category
`A` and the category of `𝔼`-triangles `(ExtriangulatedStructure.ofAbelian A).ETriangle`. -/
@[expose] noncomputable def abelianConflationCategoryEquivETriangle
    (A : Type u) [Category.{v} A] [Abelian A] :
    (TauCeti.ExactStructure.abelian A).ConflationCategory ≌
      (ExtriangulatedStructure.ofAbelian A).ETriangle :=
  conflationCategoryEquivETriangle (TauCeti.ExactStructure.abelian A)

end ConflationsAndRealizations

section ConflationExactFunctors

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
variable {K : Type u₃} [Category.{v₃} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]

/-- An additive functor `F : C ⥤ D` is conflation-exact from `E` to `E'` if and only if it maps
extriangulated conflations of `ofExactStructure E` to extriangulated conflations of
`ofExactStructure E'`. -/
theorem isConflationExact_iff_map_extriangulatedIsConflation
    (E : TauCeti.ExactStructure C) (E' : TauCeti.ExactStructure D) (F : C ⥤ D) [F.Additive] :
    E.IsConflationExact E' F ↔
      ∀ {S : ShortComplex C},
        (ExtriangulatedStructure.ofExactStructure E).IsConflation S.f S.g →
          (ExtriangulatedStructure.ofExactStructure E').IsConflation (F.map S.f) (F.map S.g) := by
  refine ⟨fun hF S hS ↦ ?_, fun hF ↦ ⟨fun {S} hS ↦ ?_⟩⟩
  · rw [extriangulatedIsConflation_iff_conflation] at hS
    exact (extriangulatedIsConflation_iff_conflation E' (S.map F)).mpr (hF.map_conflation hS)
  · exact (extriangulatedIsConflation_iff_conflation E' (S.map F)).mp
      (hF ((extriangulatedIsConflation_iff_conflation E S).mpr hS))

/-- An additive functor `F : C ⥤ D` is conflation-exact from `E` to `E'` if and only if it
preserves extriangulated realizations up to existence of a target extension class. -/
theorem isConflationExact_iff_map_extriangulatedRealizes
    (E : TauCeti.ExactStructure C) (E' : TauCeti.ExactStructure D) (F : C ⥤ D) [F.Additive] :
    E.IsConflationExact E' F ↔
      ∀ {A B C₀ : C} {f : A ⟶ B} {g : B ⟶ C₀}
        (δ : ((ExtriangulatedStructure.ofExactStructure E).E.obj (Opposite.op C₀)).obj A),
        (ExtriangulatedStructure.ofExactStructure E).Realizes δ ⟨B, f, g⟩ →
          ∃ δ' : ((ExtriangulatedStructure.ofExactStructure E').E.obj
            (Opposite.op (F.obj C₀))).obj (F.obj A),
            (ExtriangulatedStructure.ofExactStructure E').Realizes
              δ' ⟨F.obj B, F.map f, F.map g⟩ := by
  rw [isConflationExact_iff_map_extriangulatedIsConflation]
  refine ⟨fun hF A B C₀ f g δ hδ ↦ ?_, fun hF S ⟨δ, hδ⟩ ↦ hF δ hδ⟩
  obtain ⟨h, hc, _⟩ := (ExtriangulatedStructure.ofExactStructure_realizes_iff E δ f g).mp hδ
  exact hF ((extriangulatedIsConflation_iff_conflation E (ShortComplex.mk f g h)).mpr hc)

/-- An additive functor `F : C ⥤ D` reflects conflations from `E` to `E'` if and only if it
reflects extriangulated conflations between `ofExactStructure E` and `ofExactStructure E'`. -/
theorem reflectsConflations_iff_reflects_extriangulatedIsConflation
    (E : TauCeti.ExactStructure C) (E' : TauCeti.ExactStructure D) (F : C ⥤ D) [F.Additive] :
    E.ReflectsConflations E' F ↔
      ∀ {S : ShortComplex C},
        (ExtriangulatedStructure.ofExactStructure E').IsConflation (F.map S.f) (F.map S.g) →
          (ExtriangulatedStructure.ofExactStructure E).IsConflation S.f S.g := by
  refine ⟨fun hF S hS ↦ ?_, fun hF ↦ ⟨fun {S} hS ↦ ?_⟩⟩
  · rw [extriangulatedIsConflation_iff_conflation]
    exact hF.reflects_conflation ((extriangulatedIsConflation_iff_conflation E' (S.map F)).mp hS)
  · exact (extriangulatedIsConflation_iff_conflation E S).mp
      (hF ((extriangulatedIsConflation_iff_conflation E' (S.map F)).mpr hS))

/-- An additive functor `F : C ⥤ D` reflects conflations from `E` to `E'` if and only if every
short complex whose `F`-image realizes a target extension class also realizes a source extension
class. -/
theorem reflectsConflations_iff_reflects_extriangulatedRealizes
    (E : TauCeti.ExactStructure C) (E' : TauCeti.ExactStructure D) (F : C ⥤ D) [F.Additive] :
    E.ReflectsConflations E' F ↔
      ∀ {S : ShortComplex C}
        (δ' : ((ExtriangulatedStructure.ofExactStructure E').E.obj
          (Opposite.op (F.obj S.X₃))).obj (F.obj S.X₁)),
        (ExtriangulatedStructure.ofExactStructure E').Realizes
          δ' ⟨F.obj S.X₂, F.map S.f, F.map S.g⟩ →
          ∃ δ : ((ExtriangulatedStructure.ofExactStructure E).E.obj (Opposite.op S.X₃)).obj S.X₁,
            (ExtriangulatedStructure.ofExactStructure E).Realizes δ ⟨S.X₂, S.f, S.g⟩ := by
  rw [reflectsConflations_iff_reflects_extriangulatedIsConflation]
  exact ⟨fun hF S δ' hδ' ↦ hF ⟨δ', hδ'⟩, fun hF S ⟨δ', hδ'⟩ ↦ hF δ' hδ'⟩

/-- If `F` is both conflation-exact and conflation-reflecting, then `F.map S.f, F.map S.g` is an
extriangulated conflation if and only if `S.f, S.g` is an extriangulated conflation. -/
theorem extriangulatedIsConflation_map_iff {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (hF' : E.ReflectsConflations E' F) (S : ShortComplex C) :
    (ExtriangulatedStructure.ofExactStructure E').IsConflation (F.map S.f) (F.map S.g) ↔
      (ExtriangulatedStructure.ofExactStructure E).IsConflation S.f S.g :=
  ⟨(reflectsConflations_iff_reflects_extriangulatedIsConflation E E' F).mp hF',
    (isConflationExact_iff_map_extriangulatedIsConflation E E' F).mp hF⟩

/-- A conflation-exact functor preserves extriangulated inflations. -/
theorem map_extriangulatedIsInflation {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) {X Y : C} {i : X ⟶ Y}
    (hi : (ExtriangulatedStructure.ofExactStructure E).IsInflation i) :
    (ExtriangulatedStructure.ofExactStructure E').IsInflation (F.map i) := by
  rw [ExtriangulatedStructure.ofExactStructure_isInflation_iff] at hi ⊢
  exact hF.map_isInflation hi

/-- A conflation-exact functor preserves extriangulated deflations. -/
theorem map_extriangulatedIsDeflation {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) {Y Z : C} {p : Y ⟶ Z}
    (hp : (ExtriangulatedStructure.ofExactStructure E).IsDeflation p) :
    (ExtriangulatedStructure.ofExactStructure E').IsDeflation (F.map p) := by
  rw [ExtriangulatedStructure.ofExactStructure_isDeflation_iff] at hp ⊢
  exact hF.map_isDeflation hp

/-- Image of an `E`-extension `e` under a conflation-exact functor `F`. -/
@[expose] def extensionMapOfConflationExact
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {Z X : C} (e : E.Extension Z X) : E'.Extension (F.obj Z) (F.obj X) where
  obj := F.obj e.obj
  f := F.map e.f
  g := F.map e.g
  zero := by rw [← F.map_comp, e.zero, F.map_zero]
  conflation := hF.map_conflation e.conflation

@[simp] theorem extensionMapOfConflationExact_obj {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {Z X : C} (e : E.Extension Z X) : (extensionMapOfConflationExact hF e).obj = F.obj e.obj := rfl

@[simp] theorem extensionMapOfConflationExact_f {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {Z X : C} (e : E.Extension Z X) : (extensionMapOfConflationExact hF e).f = F.map e.f := rfl

@[simp] theorem extensionMapOfConflationExact_g {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {Z X : C} (e : E.Extension Z X) : (extensionMapOfConflationExact hF e).g = F.map e.g := rfl

/-- Mapping extensions along a conflation-exact functor preserves Yoneda equivalence. -/
theorem extensionMapOfConflationExact_rel {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {Z X : C} {e₁ e₂ : E.Extension Z X} (h : e₁.Rel e₂) :
    (extensionMapOfConflationExact hF e₁).Rel (extensionMapOfConflationExact hF e₂) := by
  obtain ⟨φ, h₁, h₂⟩ := (TauCeti.ExactStructure.Extension.rel_def e₁ e₂).mp h
  exact (TauCeti.ExactStructure.Extension.rel_def _ _).mpr
    ⟨F.map φ, by simp [← F.map_comp, h₁], by simp [← F.map_comp, h₂]⟩

/-- The induced map on Yoneda `Ext¹` along a conflation-exact functor `F`. -/
@[expose] def ext1MapOfConflationExact {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (Z X : C) : E.Ext1 Z X → E'.Ext1 (F.obj Z) (F.obj X) :=
  TauCeti.ExactStructure.Ext1.lift
    (fun e ↦ TauCeti.ExactStructure.Ext1.mk (extensionMapOfConflationExact hF e))
    (fun _ _ h ↦ (TauCeti.ExactStructure.Ext1.mk_eq_mk_iff _ _).mpr
      (extensionMapOfConflationExact_rel hF h))

@[simp] theorem ext1MapOfConflationExact_mk {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {Z X : C} (e : E.Extension Z X) :
    ext1MapOfConflationExact hF Z X (TauCeti.ExactStructure.Ext1.mk e) =
      TauCeti.ExactStructure.Ext1.mk (extensionMapOfConflationExact hF e) :=
  TauCeti.ExactStructure.Ext1.lift_mk _ _ e

/-- The induced map `ext1MapOfConflationExact` preserves the split class `0`. -/
@[simp] theorem ext1MapOfConflationExact_zero {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (Z X : C) : ext1MapOfConflationExact hF Z X 0 = 0 := by
  rw [TauCeti.ExactStructure.Ext1.zero_def, ext1MapOfConflationExact_mk,
    TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitMono]
  exact IsSplitMono.mk' ⟨F.map biprod.fst, by simp [← F.map_comp]⟩

/-- The induced map `ext1MapOfConflationExact` commutes with covariant cobase change (`pushout`). -/
@[simp] theorem ext1MapOfConflationExact_pushout {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {Z X X' : C} (v : X ⟶ X') (ξ : E.Ext1 Z X) :
    ext1MapOfConflationExact hF Z X' (ξ.pushout v) =
      (ext1MapOfConflationExact hF Z X ξ).pushout (F.map v) := by
  induction ξ using TauCeti.ExactStructure.Ext1.induction with
  | h e =>
    rw [TauCeti.ExactStructure.Ext1.pushout_mk, ext1MapOfConflationExact_mk,
      ext1MapOfConflationExact_mk, TauCeti.ExactStructure.Ext1.pushout_mk,
      TauCeti.ExactStructure.Ext1.mk_eq_mk_iff]
    refine (TauCeti.ExactStructure.Extension.pushout_rel (F.map (e.pushoutInl v)) ?_ ?_).symm
    · dsimp only [extensionMapOfConflationExact]
      rw [← F.map_comp, ← F.map_comp, TauCeti.ExactStructure.Extension.f_pushoutInl]
    · dsimp only [extensionMapOfConflationExact]
      rw [← F.map_comp, TauCeti.ExactStructure.Extension.pushoutInl_pushout_g]

/-- The induced map `ext1MapOfConflationExact` commutes with contravariant base change
(`pullback`). -/
@[simp] theorem ext1MapOfConflationExact_pullback {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {Z' Z X : C} (u : Z' ⟶ Z) (ξ : E.Ext1 Z X) :
    ext1MapOfConflationExact hF Z' X (ξ.pullback u) =
      (ext1MapOfConflationExact hF Z X ξ).pullback (F.map u) := by
  induction ξ using TauCeti.ExactStructure.Ext1.induction with
  | h e =>
    rw [TauCeti.ExactStructure.Ext1.pullback_mk, ext1MapOfConflationExact_mk,
      ext1MapOfConflationExact_mk, TauCeti.ExactStructure.Ext1.pullback_mk,
      TauCeti.ExactStructure.Ext1.mk_eq_mk_iff]
    refine TauCeti.ExactStructure.Extension.rel_pullback (F.map (e.pullbackFst u)) ?_ ?_
    · dsimp only [extensionMapOfConflationExact]
      rw [← F.map_comp, TauCeti.ExactStructure.Extension.pullback_f_pullbackFst]
    · dsimp only [extensionMapOfConflationExact]
      rw [← F.map_comp, ← F.map_comp, TauCeti.ExactStructure.Extension.pullbackFst_g]

private noncomputable def additiveMapBiprod (F : C ⥤ D) [F.Additive] (X Y : C) :
    F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by
    ext <;> simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.lift_fst, biprod.lift_snd, ← F.map_comp, biprod.inl_fst, biprod.inl_snd,
      biprod.inr_fst, biprod.inr_snd, F.map_id, F.map_zero, Category.comp_id]

private theorem ext1MapOfConflationExact_biprod_pushout
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {Z₁ X₁ Z₂ X₂ : C} (ξ₁ : E.Ext1 Z₁ X₁) (ξ₂ : E.Ext1 Z₂ X₂) :
    (ext1MapOfConflationExact hF (Z₁ ⊞ Z₂) (X₁ ⊞ X₂) (ξ₁.biprod ξ₂)).pushout
        (additiveMapBiprod F X₁ X₂).hom =
      ((ext1MapOfConflationExact hF Z₁ X₁ ξ₁).biprod
        (ext1MapOfConflationExact hF Z₂ X₂ ξ₂)).pullback (additiveMapBiprod F Z₁ Z₂).hom := by
  induction ξ₁ using TauCeti.ExactStructure.Ext1.induction with
  | h e₁ =>
    induction ξ₂ using TauCeti.ExactStructure.Ext1.induction with
    | h e₂ =>
      rw [TauCeti.ExactStructure.Ext1.biprod_mk, ext1MapOfConflationExact_mk,
        ext1MapOfConflationExact_mk, ext1MapOfConflationExact_mk,
        TauCeti.ExactStructure.Ext1.biprod_mk]
      have hmapf : ∀ {Y : D} (k : F.obj (e₁.obj ⊞ e₂.obj) ⟶ Y),
          (extensionMapOfConflationExact hF (e₁.biprod e₂)).f ≫ k =
            F.map (biprod.map e₁.f e₂.f) ≫ k := by
        intro Y k; dsimp only [extensionMapOfConflationExact]
        erw [TauCeti.ExactStructure.Extension.biprod_f]; rfl
      have hmapf' : ∀ {Y : D} (k : Y ⟶ (F.obj X₁ ⊞ F.obj X₂)),
          k ≫ ((extensionMapOfConflationExact hF e₁).biprod
            (extensionMapOfConflationExact hF e₂)).f =
          k ≫ biprod.map (F.map e₁.f) (F.map e₂.f) := by
        intro Y k; erw [TauCeti.ExactStructure.Extension.biprod_f]; rfl
      have hmapg : ∀ {Y : D} (k : F.obj (Z₁ ⊞ Z₂) ⟶ Y),
          (extensionMapOfConflationExact hF (e₁.biprod e₂)).g ≫ k =
            F.map (biprod.map e₁.g e₂.g) ≫ k := by
        intro Y k; dsimp only [extensionMapOfConflationExact]
        erw [TauCeti.ExactStructure.Extension.biprod_g]; rfl
      have hmapg' : ∀ {Y : D} (k : Y ⟶ (F.obj e₁.obj ⊞ F.obj e₂.obj)),
          k ≫ ((extensionMapOfConflationExact hF e₁).biprod
            (extensionMapOfConflationExact hF e₂)).g =
          k ≫ biprod.map (F.map e₁.g) (F.map e₂.g) := by
        intro Y k; erw [TauCeti.ExactStructure.Extension.biprod_g]; rfl
      have h₁ : (extensionMapOfConflationExact hF (e₁.biprod e₂)).f ≫
          (additiveMapBiprod F e₁.obj e₂.obj).hom = (additiveMapBiprod F X₁ X₂).hom ≫
          ((extensionMapOfConflationExact hF e₁).biprod
            (extensionMapOfConflationExact hF e₂)).f := by
        rw [hmapf, hmapf']
        apply biprod.hom_ext <;>
          · dsimp only [additiveMapBiprod]
            simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.map_fst,
              biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, ← F.map_comp]
      have h₂ : (additiveMapBiprod F e₁.obj e₂.obj).hom ≫
          ((extensionMapOfConflationExact hF e₁).biprod
            (extensionMapOfConflationExact hF e₂)).g =
          (extensionMapOfConflationExact hF (e₁.biprod e₂)).g ≫
            (additiveMapBiprod F Z₁ Z₂).hom := by
        rw [hmapg, hmapg']
        apply biprod.hom_ext <;>
          · dsimp only [additiveMapBiprod]
            simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.map_fst,
              biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, ← F.map_comp]
      exact TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk
        (additiveMapBiprod F e₁.obj e₂.obj).hom h₁ h₂

/-- The induced map `ext1MapOfConflationExact` preserves the Baer sum. -/
@[simp] theorem ext1MapOfConflationExact_add {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (Z X : C) (ξ₁ ξ₂ : E.Ext1 Z X) :
    ext1MapOfConflationExact hF Z X (ξ₁ + ξ₂) =
      ext1MapOfConflationExact hF Z X ξ₁ + ext1MapOfConflationExact hF Z X ξ₂ := by
  rw [TauCeti.ExactStructure.Ext1.add_def, ext1MapOfConflationExact_pullback,
    ext1MapOfConflationExact_pushout, TauCeti.ExactStructure.Ext1.add_def]
  have hdesc : F.map (biprod.desc (𝟙 X) (𝟙 X)) =
      (additiveMapBiprod F X X).hom ≫ biprod.desc (𝟙 (F.obj X)) (𝟙 (F.obj X)) := by
    rw [additiveMapBiprod, biprod.lift_desc, Category.comp_id, Category.comp_id, ← F.map_add]
    congr 1; ext <;> simp
  have hlift : F.map (biprod.lift (𝟙 Z) (𝟙 Z)) =
      biprod.lift (𝟙 (F.obj Z)) (𝟙 (F.obj Z)) ≫ (additiveMapBiprod F Z Z).inv := by
    rw [additiveMapBiprod, biprod.lift_desc, Category.id_comp, Category.id_comp, ← F.map_add]
    congr 1; ext <;> simp
  rw [hdesc, hlift, ← TauCeti.ExactStructure.Ext1.pushout_pushout,
    ext1MapOfConflationExact_biprod_pushout, ← TauCeti.ExactStructure.Ext1.pushout_pullback,
    TauCeti.ExactStructure.Ext1.pullback_pullback, Category.assoc,
    (additiveMapBiprod F Z Z).inv_hom_id, Category.comp_id]

/-- The induced additive homomorphism on Yoneda `Ext¹` along a conflation-exact functor `F`. -/
@[expose] noncomputable def ext1AddMonoidHomOfConflationExact
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (Z X : C) : E.Ext1 Z X →+ E'.Ext1 (F.obj Z) (F.obj X) where
  toFun := ext1MapOfConflationExact hF Z X
  map_zero' := ext1MapOfConflationExact_zero hF Z X
  map_add' := ext1MapOfConflationExact_add hF Z X

@[simp] theorem ext1AddMonoidHomOfConflationExact_apply {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (Z X : C) (ξ : E.Ext1 Z X) :
    ext1AddMonoidHomOfConflationExact hF Z X ξ = ext1MapOfConflationExact hF Z X ξ := rfl

/-- Applying `ext1MapOfConflationExact` to `ext1OfConflation E hS` yields
`ext1OfConflation E' (hF.map_conflation hS)`. -/
theorem ext1MapOfConflationExact_ext1OfConflation {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {S : ShortComplex C} (hS : E.Conflation S) :
    ext1MapOfConflationExact hF S.X₃ S.X₁ (ext1OfConflation E hS) =
      ext1OfConflation E' (hF.map_conflation hS) :=
  ext1MapOfConflationExact_mk hF (extensionOfConflation E hS)

/-- `ext1MapOfConflationExact` commutes with `Realizes` in
`ExtriangulatedStructure.ofExactStructure`. -/
theorem realizes_ext1MapOfConflationExact {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {D₀ A B : C} {f : A ⟶ B} {g : B ⟶ D₀}
    {δ : ((ExtriangulatedStructure.ofExactStructure E).E.obj (Opposite.op D₀)).obj A}
    (hδ : (ExtriangulatedStructure.ofExactStructure E).Realizes δ ⟨B, f, g⟩) :
    (ExtriangulatedStructure.ofExactStructure E').Realizes
      (ext1MapOfConflationExact hF D₀ A δ) ⟨F.obj B, F.map f, F.map g⟩ := by
  obtain ⟨h, hc, rfl⟩ :=
    (ExtriangulatedStructure.ofExactStructure_realizes_iff E (δ : E.Ext1 D₀ A) f g).mp hδ
  rw [ext1MapOfConflationExact_mk]
  exact realizes_ext1OfConflation E' (hF.map_conflation hc)

@[simp] theorem ext1MapOfConflationExact_id (E : TauCeti.ExactStructure C) (Z X : C)
    (ξ : E.Ext1 Z X) :
    ext1MapOfConflationExact (TauCeti.ExactStructure.IsConflationExact.id (E := E)) Z X ξ =
      ξ := by
  induction ξ using TauCeti.ExactStructure.Ext1.induction with
  | h e =>
    rw [ext1MapOfConflationExact_mk, TauCeti.ExactStructure.Ext1.mk_eq_mk_iff]
    exact TauCeti.ExactStructure.Extension.Rel.refl e

theorem ext1MapOfConflationExact_comp {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {E'' : TauCeti.ExactStructure K}
    {F : C ⥤ D} {H : D ⥤ K} [F.Additive] [H.Additive]
    (hF : E.IsConflationExact E' F) (hH : E'.IsConflationExact E'' H) (Z X : C) (ξ : E.Ext1 Z X) :
    ext1MapOfConflationExact (hF.comp hH) Z X ξ =
      ext1MapOfConflationExact hH (F.obj Z) (F.obj X) (ext1MapOfConflationExact hF Z X ξ) := by
  induction ξ using TauCeti.ExactStructure.Ext1.induction with
  | h e =>
    rw [ext1MapOfConflationExact_mk, ext1MapOfConflationExact_mk, ext1MapOfConflationExact_mk]
    rfl

/-- A conflation-exact functor `F` preserves morphisms of `𝔼`-extensions. -/
theorem isExtMorphism_ext1MapOfConflationExact {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {Z₁ X₁ Z₂ X₂ : C} (δ₁ : E.Ext1 Z₁ X₁) (δ₂ : E.Ext1 Z₂ X₂) (a : X₁ ⟶ X₂) (c : Z₁ ⟶ Z₂)
    (h : (ExtriangulatedStructure.ofExactStructure E).IsExtMorphism δ₁ δ₂ a c) :
    (ExtriangulatedStructure.ofExactStructure E').IsExtMorphism
      (ext1MapOfConflationExact hF Z₁ X₁ δ₁) (ext1MapOfConflationExact hF Z₂ X₂ δ₂)
      (F.map a) (F.map c) := by
  change δ₁.pushout a = δ₂.pullback c at h
  change (ext1MapOfConflationExact hF Z₁ X₁ δ₁).pushout (F.map a) =
    (ext1MapOfConflationExact hF Z₂ X₂ δ₂).pullback (F.map c)
  rw [← ext1MapOfConflationExact_pushout, ← ext1MapOfConflationExact_pullback, h]

/-- The functor on `𝔼`-triangles induced by a conflation-exact functor `F`. -/
@[expose] noncomputable def conflationExactMapETriangleFunctor
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) :
    (ExtriangulatedStructure.ofExactStructure E).ETriangle ⥤
      (ExtriangulatedStructure.ofExactStructure E').ETriangle where
  obj T :=
    { obj₁ := F.obj T.obj₁, obj₂ := F.obj T.obj₂, obj₃ := F.obj T.obj₃
      hom₁ := F.map T.hom₁, hom₂ := F.map T.hom₂
      ext := ext1MapOfConflationExact hF T.obj₃ T.obj₁ T.ext
      realizes := realizes_ext1MapOfConflationExact hF T.realizes }
  map {T₁ T₂} φ :=
    { hom₁ := F.map φ.hom₁, hom₂ := F.map φ.hom₂, hom₃ := F.map φ.hom₃
      comm₁₂ := by rw [← F.map_comp, φ.comm₁₂, F.map_comp]
      comm₂₃ := by rw [← F.map_comp, φ.comm₂₃, F.map_comp]
      isExtMorphism := isExtMorphism_ext1MapOfConflationExact hF
        T₁.ext T₂.ext φ.hom₁ φ.hom₃ φ.isExtMorphism }
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

@[simp] theorem conflationExactMapETriangleFunctor_obj_obj₁ {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((conflationExactMapETriangleFunctor hF).obj T).obj₁ = F.obj T.obj₁ := rfl

@[simp] theorem conflationExactMapETriangleFunctor_obj_obj₂ {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((conflationExactMapETriangleFunctor hF).obj T).obj₂ = F.obj T.obj₂ := rfl

@[simp] theorem conflationExactMapETriangleFunctor_obj_obj₃ {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((conflationExactMapETriangleFunctor hF).obj T).obj₃ = F.obj T.obj₃ := rfl

@[simp] theorem conflationExactMapETriangleFunctor_obj_hom₁ {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((conflationExactMapETriangleFunctor hF).obj T).hom₁ = F.map T.hom₁ := rfl

@[simp] theorem conflationExactMapETriangleFunctor_obj_hom₂ {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((conflationExactMapETriangleFunctor hF).obj T).hom₂ = F.map T.hom₂ := rfl

@[simp] theorem conflationExactMapETriangleFunctor_obj_ext {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (T : (ExtriangulatedStructure.ofExactStructure E).ETriangle) :
    ((conflationExactMapETriangleFunctor hF).obj T).ext =
      ext1MapOfConflationExact hF T.obj₃ T.obj₁ T.ext := rfl

@[simp] theorem conflationExactMapETriangleFunctor_map_hom₁ {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {T T' : (ExtriangulatedStructure.ofExactStructure E).ETriangle} (φ : T ⟶ T') :
    ((conflationExactMapETriangleFunctor hF).map φ).hom₁ = F.map φ.hom₁ := rfl

@[simp] theorem conflationExactMapETriangleFunctor_map_hom₂ {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {T T' : (ExtriangulatedStructure.ofExactStructure E).ETriangle} (φ : T ⟶ T') :
    ((conflationExactMapETriangleFunctor hF).map φ).hom₂ = F.map φ.hom₂ := rfl

@[simp] theorem conflationExactMapETriangleFunctor_map_hom₃ {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {T T' : (ExtriangulatedStructure.ofExactStructure E).ETriangle} (φ : T ⟶ T') :
    ((conflationExactMapETriangleFunctor hF).map φ).hom₃ = F.map φ.hom₃ := rfl

private theorem conflationCategoryToETriangleMapNatIso_isExtMorphism
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) (S : E.ConflationCategory)
    (h₁ : ((TauCeti.ExactStructure.ConflationCategory.map hF).obj S).obj.X₁ = F.obj S.obj.X₁)
    (h₂ : ((TauCeti.ExactStructure.ConflationCategory.map hF).obj S).obj.X₂ = F.obj S.obj.X₂)
    (h₃ : ((TauCeti.ExactStructure.ConflationCategory.map hF).obj S).obj.X₃ = F.obj S.obj.X₃) :
    (ExtriangulatedStructure.ofExactStructure E').IsExtMorphism
      (ext1OfConflation E' ((TauCeti.ExactStructure.ConflationCategory.map hF).obj S).property)
      (ext1MapOfConflationExact hF S.obj.X₃ S.obj.X₁ (ext1OfConflation E S.property))
      (eqToHom h₁) (eqToHom h₃) := by
  rw [ext1MapOfConflationExact_ext1OfConflation]
  let T' : E'.ConflationCategory := ⟨S.obj.map F, hF.map_conflation S.property⟩
  let ψ : (TauCeti.ExactStructure.ConflationCategory.map hF).obj S ⟶ T' :=
    TauCeti.ConflationClass.ConflationCategory.homMk
      (eqToHom h₁) (eqToHom h₂) (eqToHom h₃) (by dsimp [T']; simp) (by dsimp [T']; simp)
  simpa [ψ] using isExtMorphism_of_conflationHom ψ

/-- Natural isomorphism identifying the `ETriangle` action of `ConflationCategory.map hF`
with `conflationExactMapETriangleFunctor hF`. -/
noncomputable def conflationCategoryToETriangleMapNatIso
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) :
    TauCeti.ExactStructure.ConflationCategory.map hF ⋙ conflationCategoryToETriangle E' ≅
      conflationCategoryToETriangle E ⋙ conflationExactMapETriangleFunctor hF :=
  NatIso.ofComponents
    (fun S ↦ ExtriangulatedStructure.ETriangle.isoMk
      (eqToIso (TauCeti.ConflationClass.ConflationCategory.map_obj_obj_X₁ F _ S))
      (eqToIso (TauCeti.ConflationClass.ConflationCategory.map_obj_obj_X₂ F _ S))
      (eqToIso (TauCeti.ConflationClass.ConflationCategory.map_obj_obj_X₃ F _ S))
      (by simp [conflationCategoryToETriangle, conflationExactMapETriangleFunctor])
      (by simp [conflationCategoryToETriangle, conflationExactMapETriangleFunctor])
      (conflationCategoryToETriangleMapNatIso_isExtMorphism hF S
        (TauCeti.ConflationClass.ConflationCategory.map_obj_obj_X₁ F _ S)
        (TauCeti.ConflationClass.ConflationCategory.map_obj_obj_X₂ F _ S)
        (TauCeti.ConflationClass.ConflationCategory.map_obj_obj_X₃ F _ S)))
    (fun φ ↦ by ext <;> simp [conflationCategoryToETriangle, conflationExactMapETriangleFunctor])

/-- Natural isomorphism identifying `conflationExactMapETriangleFunctor hF` with
`TauCeti.ExactStructure.ConflationCategory.map hF` under `eTriangleToConflationCategory`. -/
noncomputable def eTriangleToConflationCategoryMapNatIso
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) :
    conflationExactMapETriangleFunctor hF ⋙ eTriangleToConflationCategory E' ≅
      eTriangleToConflationCategory E ⋙ TauCeti.ExactStructure.ConflationCategory.map hF :=
  (Functor.isoWhiskerRight (conflationCategoryEquivETriangle E).counitIso.symm
      (conflationExactMapETriangleFunctor hF ⋙ eTriangleToConflationCategory E')) ≪≫
    Functor.isoWhiskerLeft (eTriangleToConflationCategory E)
      (Functor.isoWhiskerRight (conflationCategoryToETriangleMapNatIso hF).symm
        (eTriangleToConflationCategory E')) ≪≫
    Functor.isoWhiskerLeft
      (eTriangleToConflationCategory E ⋙ TauCeti.ExactStructure.ConflationCategory.map hF)
      (conflationCategoryEquivETriangle E').unitIso.symm

end ConflationExactFunctors

section BaseChangeAndSplit

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Cobase change of a conflation `S` along a pushout square `sq : IsPushout S.f u v w` realizes
the covariant pushforward `(ofExactStructure E).pushforward u δ`. -/
theorem realizes_pushforward_cobaseChange (E : TauCeti.ExactStructure C) (S : ShortComplex C)
    {δ : ((ExtriangulatedStructure.ofExactStructure E).E.obj (Opposite.op S.X₃)).obj S.X₁}
    (hδ : (ExtriangulatedStructure.ofExactStructure E).Realizes δ ⟨S.X₂, S.f, S.g⟩)
    {X' Q : C} {u : S.X₁ ⟶ X'} {v : S.X₂ ⟶ Q} {w : X' ⟶ Q} (sq : IsPushout S.f u v w) :
    (ExtriangulatedStructure.ofExactStructure E).Realizes
      ((ExtriangulatedStructure.ofExactStructure E).pushforward u δ)
      ⟨Q, w, TauCeti.cobaseChangeπ S sq⟩ := by
  obtain ⟨h, hc, rfl⟩ :=
    (ExtriangulatedStructure.ofExactStructure_realizes_iff E δ S.f S.g).mp hδ
  have hcob : E.Conflation (TauCeti.cobaseChange S sq) := E.conflation_cobaseChange hc sq
  rw [TauCeti.cobaseChange_def] at hcob
  let e : E.Extension S.X₃ S.X₁ := ⟨S.X₂, S.f, S.g, h, hc⟩
  let e' : E.Extension S.X₃ X' :=
    ⟨Q, w, TauCeti.cobaseChangeπ S sq, TauCeti.inr_cobaseChangeπ S sq, hcob⟩
  have hmk := TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk
    (e := e) (e' := e') (a := u) (c := 𝟙 S.X₃) v sq.w (by simp [e, e'])
  rw [TauCeti.ExactStructure.Ext1.pullback_id] at hmk
  rw [ExtriangulatedStructure.ofExactStructure_pushforward_apply, hmk]
  exact ExtriangulatedStructure.ofExactStructure_realizes_mk E e'

/-- Base change of a conflation `S` along a pullback square `sq : IsPullback v w S.g u` realizes
the contravariant pullback `(ofExactStructure E).pullback u δ`. -/
theorem realizes_pullback_baseChange (E : TauCeti.ExactStructure C) (S : ShortComplex C)
    {δ : ((ExtriangulatedStructure.ofExactStructure E).E.obj (Opposite.op S.X₃)).obj S.X₁}
    (hδ : (ExtriangulatedStructure.ofExactStructure E).Realizes δ ⟨S.X₂, S.f, S.g⟩)
    {Z' Q : C} {u : Z' ⟶ S.X₃} {v : Q ⟶ S.X₂} {w : Q ⟶ Z'} (sq : IsPullback v w S.g u) :
    (ExtriangulatedStructure.ofExactStructure E).Realizes
      ((ExtriangulatedStructure.ofExactStructure E).pullback u δ)
      ⟨Q, TauCeti.baseChangeι S sq, w⟩ := by
  obtain ⟨h, hc, rfl⟩ :=
    (ExtriangulatedStructure.ofExactStructure_realizes_iff E δ S.f S.g).mp hδ
  have hbase : E.Conflation (TauCeti.baseChange S sq) := E.conflation_baseChange hc sq
  rw [TauCeti.baseChange_def] at hbase
  let e : E.Extension S.X₃ S.X₁ := ⟨S.X₂, S.f, S.g, h, hc⟩
  let e' : E.Extension Z' S.X₁ :=
    ⟨Q, TauCeti.baseChangeι S sq, w, TauCeti.baseChangeι_snd S sq, hbase⟩
  have hmk := TauCeti.ExactStructure.Ext1.pushout_mk_eq_pullback_mk
    (e := e') (e' := e) (a := 𝟙 S.X₁) (c := u) v (by simp [e, e']) sq.w
  rw [TauCeti.ExactStructure.Ext1.pushout_id] at hmk
  rw [ExtriangulatedStructure.ofExactStructure_pullback_apply, ← hmk]
  exact ExtriangulatedStructure.ofExactStructure_realizes_mk E e'

/-- Cobase change of an extriangulated conflation along any pushout square is an extriangulated
conflation. -/
theorem extriangulatedIsConflation_cobaseChange (E : TauCeti.ExactStructure C) (S : ShortComplex C)
    (hS : (ExtriangulatedStructure.ofExactStructure E).IsConflation S.f S.g)
    {X' Q : C} {u : S.X₁ ⟶ X'} {v : S.X₂ ⟶ Q} {w : X' ⟶ Q} (sq : IsPushout S.f u v w) :
    (ExtriangulatedStructure.ofExactStructure E).IsConflation w (TauCeti.cobaseChangeπ S sq) :=
  ⟨_, realizes_pushforward_cobaseChange E S hS.choose_spec sq⟩

/-- Base change of an extriangulated conflation along any pullback square is an extriangulated
conflation. -/
theorem extriangulatedIsConflation_baseChange (E : TauCeti.ExactStructure C) (S : ShortComplex C)
    (hS : (ExtriangulatedStructure.ofExactStructure E).IsConflation S.f S.g)
    {Z' Q : C} {u : Z' ⟶ S.X₃} {v : Q ⟶ S.X₂} {w : Q ⟶ Z'} (sq : IsPullback v w S.g u) :
    (ExtriangulatedStructure.ofExactStructure E).IsConflation (TauCeti.baseChangeι S sq) w :=
  ⟨_, realizes_pullback_baseChange E S hS.choose_spec sq⟩

/-- Pushout of an extriangulated inflation in `ofExactStructure E` along an arbitrary morphism is
again an extriangulated inflation. -/
theorem extriangulatedIsInflation_of_isPushout (E : TauCeti.ExactStructure C)
    {A B A' Q : C} {i : A ⟶ B} {f : A ⟶ A'} {g : B ⟶ Q} {j : A' ⟶ Q}
    (hi : (ExtriangulatedStructure.ofExactStructure E).IsInflation i) (sq : IsPushout i f g j) :
    (ExtriangulatedStructure.ofExactStructure E).IsInflation j := by
  obtain ⟨Z, p, hp⟩ := hi
  exact ⟨Z, TauCeti.cobaseChangeπ (ShortComplex.mk i p
    ((ExtriangulatedStructure.ofExactStructure E).comp_eq_zero_of_realizes hp.choose_spec)) sq,
    extriangulatedIsConflation_cobaseChange E _ hp sq⟩

/-- Pullback of an extriangulated deflation in `ofExactStructure E` along an arbitrary morphism is
again an extriangulated deflation. -/
theorem extriangulatedIsDeflation_of_isPullback (E : TauCeti.ExactStructure C)
    {B Z Z' Q : C} {p : B ⟶ Z} {f : Z' ⟶ Z} {g : Q ⟶ B} {q : Q ⟶ Z'}
    (hp : (ExtriangulatedStructure.ofExactStructure E).IsDeflation p) (sq : IsPullback g q p f) :
    (ExtriangulatedStructure.ofExactStructure E).IsDeflation q := by
  obtain ⟨A, i, hi⟩ := hp
  exact ⟨A, TauCeti.baseChangeι (ShortComplex.mk i p
    ((ExtriangulatedStructure.ofExactStructure E).comp_eq_zero_of_realizes hi.choose_spec)) sq,
    extriangulatedIsConflation_baseChange E _ hi sq⟩

/-- Extriangulated inflations in `ExtriangulatedStructure.ofExactStructure E` are closed under
composition. -/
theorem extriangulatedIsInflation_comp (E : TauCeti.ExactStructure C) {X Y Z : C}
    {i : X ⟶ Y} {j : Y ⟶ Z} (hi : (ExtriangulatedStructure.ofExactStructure E).IsInflation i)
    (hj : (ExtriangulatedStructure.ofExactStructure E).IsInflation j) :
    (ExtriangulatedStructure.ofExactStructure E).IsInflation (i ≫ j) := by
  rw [ExtriangulatedStructure.ofExactStructure_isInflation_iff] at hi hj ⊢
  exact E.isInflation_comp i j hi hj

/-- Extriangulated deflations in `ExtriangulatedStructure.ofExactStructure E` are closed under
composition. -/
theorem extriangulatedIsDeflation_comp (E : TauCeti.ExactStructure C) {X Y Z : C}
    {p : X ⟶ Y} {q : Y ⟶ Z} (hp : (ExtriangulatedStructure.ofExactStructure E).IsDeflation p)
    (hq : (ExtriangulatedStructure.ofExactStructure E).IsDeflation q) :
    (ExtriangulatedStructure.ofExactStructure E).IsDeflation (p ≫ q) := by
  rw [ExtriangulatedStructure.ofExactStructure_isDeflation_iff] at hp hq ⊢
  exact E.isDeflation_comp p q hp hq

end BaseChangeAndSplit

section SplitSpecialization

/-- For the split exact structure `TauCeti.ExactStructure.split C`, every `Ext¹` group is a
subsingleton. -/
theorem subsingleton_ofExactStructure_split_ext (C : Type u) [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] (Z X : C) :
    Subsingleton (((ExtriangulatedStructure.ofExactStructure
      (TauCeti.ExactStructure.split C)).E.obj (Opposite.op Z)).obj X) :=
  inferInstanceAs (Subsingleton ((TauCeti.ExactStructure.split C).Ext1 Z X))

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Every extension class in `ExtriangulatedStructure.ofExactStructure (ExactStructure.split C)`
equals `0`. -/
theorem ofExactStructure_split_ext_eq_zero {Z X : C}
    (δ : ((ExtriangulatedStructure.ofExactStructure
      (TauCeti.ExactStructure.split C)).E.obj (Opposite.op Z)).obj X) : δ = 0 :=
  @Subsingleton.elim _ (subsingleton_ofExactStructure_split_ext C Z X) δ 0

/-- Every realization in `ExtriangulatedStructure.ofExactStructure (ExactStructure.split C)` is
a split short complex. -/
theorem ofExactStructure_split_realizes_iff {Z X B : C}
    (δ : ((ExtriangulatedStructure.ofExactStructure
      (TauCeti.ExactStructure.split C)).E.obj (Opposite.op Z)).obj X)
    (f : X ⟶ B) (g : B ⟶ Z) :
    (ExtriangulatedStructure.ofExactStructure (TauCeti.ExactStructure.split C)).Realizes
      δ ⟨B, f, g⟩ ↔ ∃ h : f ≫ g = 0, Nonempty (ShortComplex.mk f g h).Splitting := by
  rw [ofExactStructure_split_ext_eq_zero δ]
  refine ⟨fun h0 ↦ ?_, fun ⟨h, hsp⟩ ↦ (realizes_zero_iff_nonempty_splitting
    (TauCeti.ExactStructure.split C) (ShortComplex.mk f g h)).mpr hsp⟩
  have hcomp := (ExtriangulatedStructure.ofExactStructure
    (TauCeti.ExactStructure.split C)).comp_eq_zero_of_realizes h0
  exact ⟨hcomp, (realizes_zero_iff_nonempty_splitting
    (TauCeti.ExactStructure.split C) (ShortComplex.mk f g hcomp)).mp h0⟩

/-- Extriangulated conflations of `ofExactStructure (ExactStructure.split C)` are precisely split
short complexes. -/
theorem ofExactStructure_split_isConflation_iff {X B Z : C} (f : X ⟶ B) (g : B ⟶ Z) :
    (ExtriangulatedStructure.ofExactStructure (TauCeti.ExactStructure.split C)).IsConflation
      f g ↔ ∃ h : f ≫ g = 0, Nonempty (ShortComplex.mk f g h).Splitting := by
  rw [extriangulatedIsConflation_mk_iff]
  simp only [TauCeti.ExactStructure.split_conflation]

/-- Extriangulated inflations of `ofExactStructure (ExactStructure.split C)` are biproduct
inclusions up to isomorphism. -/
theorem ofExactStructure_split_isInflation_iff {X Y : C} (i : X ⟶ Y) :
    (ExtriangulatedStructure.ofExactStructure (TauCeti.ExactStructure.split C)).IsInflation i ↔
      ∃ (Z : C) (e : Y ≅ X ⊞ Z), i ≫ e.hom = biprod.inl := by
  rw [ExtriangulatedStructure.ofExactStructure_isInflation_iff]
  exact TauCeti.ExactStructure.split_isInflation_iff i

/-- Extriangulated deflations of `ofExactStructure (ExactStructure.split C)` are biproduct
projections up to isomorphism. -/
theorem ofExactStructure_split_isDeflation_iff {Y Z : C} (p : Y ⟶ Z) :
    (ExtriangulatedStructure.ofExactStructure (TauCeti.ExactStructure.split C)).IsDeflation p ↔
      ∃ (X : C) (e : Y ≅ X ⊞ Z), e.inv ≫ p = biprod.snd := by
  rw [ExtriangulatedStructure.ofExactStructure_isDeflation_iff]
  exact TauCeti.ExactStructure.split_isDeflation_iff p

end SplitSpecialization

section Witnesses

private noncomputable def intMulTwoHom : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := (2 : ℤ) • 𝟙 _

private noncomputable def intModTwoProj : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

private lemma intMulTwoHom_comp_intModTwoProj : intMulTwoHom ≫ intModTwoProj = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_)
  change ((2 * n : ℤ) : ZMod 2) = 0
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [Int.cast_mul, Int.cast_ofNat, h2, zero_mul]

private lemma mono_intMulTwoHom : Mono intMulTwoHom := by
  refine ⟨fun {X} u v h ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)⟩
  exact Int.eq_of_mul_eq_mul_left (by decide)
    (congrArg (fun φ : X ⟶ ModuleCat.of ℤ ℤ ↦ φ x) h)

private lemma epi_intModTwoProj : Epi intModTwoProj := by
  refine ⟨fun {X} u v h ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)⟩
  obtain ⟨n, rfl⟩ := @ZMod.intCast_surjective 2 z
  simpa [intModTwoProj] using congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ X ↦ φ n) h

private lemma not_isSplitMono_intMulTwoHom : ¬ IsSplitMono intMulTwoHom := by
  rintro ⟨⟨r, hr⟩⟩
  have h1 := congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ φ (1 : ℤ)) hr
  change r ((2 : ℤ) • (1 : ℤ)) = (1 : ℤ) at h1
  rw [map_zsmul] at h1
  lia

private noncomputable def intMulTwoIsCokernel :
    IsColimit (CokernelCofork.ofπ intModTwoProj intMulTwoHom_comp_intModTwoProj) := by
  have := epi_intModTwoProj
  refine CokernelCofork.IsColimit.ofπ' intModTwoProj intMulTwoHom_comp_intModTwoProj fun k hk ↦ ?_
  have hk2 : k.hom.toAddMonoidHom 2 = 0 :=
    congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ _ ↦ φ (1 : ℤ)) hk
  let f : ZMod 2 →+ _ := ZMod.lift 2 ⟨k.hom.toAddMonoidHom, hk2⟩
  refine ⟨ModuleCat.ofHom
    { toFun := f, map_add' := f.map_add
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        exact (f.map_zsmul r x).trans (int_smul_eq_zsmul _ r (f x)).symm },
    ModuleCat.hom_ext (LinearMap.ext fun n ↦
      ZMod.lift_coe (n := 2) ⟨k.hom.toAddMonoidHom, hk2⟩ n)⟩

private lemma intMulTwoShortExact :
    (ShortComplex.mk intMulTwoHom intModTwoProj intMulTwoHom_comp_intModTwoProj).ShortExact := by
  have := mono_intMulTwoHom; have := epi_intModTwoProj
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.mk intMulTwoHom intModTwoProj
      intMulTwoHom_comp_intModTwoProj).exact_of_g_is_cokernel intMulTwoIsCokernel)
    inferInstance inferInstance

/-- Non-split conflation `0 → ℤ → ℤ → ℤ/2ℤ → 0` in `ModuleCat.{0} ℤ`. -/
noncomputable def intMulTwoConflation :
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).ConflationCategory :=
  ⟨ShortComplex.mk intMulTwoHom intModTwoProj intMulTwoHom_comp_intModTwoProj,
    (TauCeti.ExactStructure.abelian_conflation _).mpr intMulTwoShortExact⟩

/-- All three terms of `intMulTwoConflation` are nontrivial `ℤ`-modules. -/
theorem intMulTwoConflation_nontrivial :
    Nontrivial intMulTwoConflation.obj.X₁ ∧ Nontrivial intMulTwoConflation.obj.X₂ ∧
      Nontrivial intMulTwoConflation.obj.X₃ :=
  ⟨inferInstanceAs (Nontrivial (ModuleCat.of ℤ ℤ)),
    inferInstanceAs (Nontrivial (ModuleCat.of ℤ ℤ)),
    inferInstanceAs (Nontrivial (ModuleCat.of ℤ (ZMod 2)))⟩

/-- Under `conflationCategoryEquivETriangle`, `intMulTwoConflation` maps to an `𝔼`-triangle
with nonzero extension class `ext ≠ 0`. -/
theorem intMulTwoConflation_toETriangle_ext_ne_zero :
    ((conflationCategoryEquivETriangle
      (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))).functor.obj
      intMulTwoConflation).ext ≠ 0 := by
  intro hz
  dsimp only [conflationCategoryEquivETriangle, conflationCategoryToETriangle] at hz
  obtain ⟨sp⟩ := (ext1OfConflation_eq_zero_iff
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)) intMulTwoConflation.property).mp hz
  exact not_isSplitMono_intMulTwoHom ⟨⟨sp.r, sp.f_r⟩⟩

/-- Split conflation `0 → ℤ → ℤ ⊞ ℤ → ℤ → 0` in `ModuleCat.{0} ℤ`. -/
noncomputable def intSplitConflation :
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).ConflationCategory :=
  ⟨TauCeti.biprodShortComplex (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ),
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).conflation_biprodShortComplex _ _⟩

/-- All three terms of `intSplitConflation` are nontrivial `ℤ`-modules. -/
theorem intSplitConflation_nontrivial :
    Nontrivial intSplitConflation.obj.X₁ ∧ Nontrivial intSplitConflation.obj.X₂ ∧
      Nontrivial intSplitConflation.obj.X₃ := by
  let Z := ModuleCat.of ℤ ℤ
  refine ⟨inferInstanceAs (Nontrivial Z),
    ⟨⟨(biprod.inl : Z ⟶ Z ⊞ Z) (1 : ℤ), 0, fun h ↦ ?_⟩⟩, inferInstanceAs (Nontrivial Z)⟩
  have h1 : ((biprod.inl : Z ⟶ Z ⊞ Z) ≫ biprod.fst) (1 : ℤ) = 0 := by
    rw [ModuleCat.comp_apply]; exact (congrArg (biprod.fst : Z ⊞ Z ⟶ Z) h).trans (map_zero _)
  rw [biprod.inl_fst] at h1
  exact one_ne_zero h1

/-- Under `conflationCategoryEquivETriangle`, `intSplitConflation` maps to an `𝔼`-triangle with
vanishing extension class `ext = 0`. -/
theorem intSplitConflation_toETriangle_ext_eq_zero :
    ((conflationCategoryEquivETriangle
      (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))).functor.obj
      intSplitConflation).ext = 0 := by
  dsimp only [conflationCategoryEquivETriangle, conflationCategoryToETriangle]
  exact (ext1OfConflation_eq_zero_iff (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))
    intSplitConflation.property).mpr
    ⟨⟨biprod.fst, biprod.inr, biprod.inl_fst, biprod.inr_snd, biprod.total⟩⟩

/-- Combined non-vacuity witness in `ModuleCat.{0} ℤ` exhibiting nontrivial objects in
`ConflationCategory` mapping to `𝔼`-triangles with `ext ≠ 0` and `ext = 0`, together with a
conflation-exact and conflation-reflecting functor preserving the nontrivial extension class. -/
theorem exists_nonSplit_and_split_conflation_witness :
    ∃ (E : TauCeti.ExactStructure (ModuleCat.{0} ℤ))
      (S_nonsplit S_split : E.ConflationCategory)
      (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) (_ : F.Additive),
      Nontrivial S_nonsplit.obj.X₁ ∧ Nontrivial S_nonsplit.obj.X₂ ∧ Nontrivial S_nonsplit.obj.X₃ ∧
      Nontrivial S_split.obj.X₁ ∧ Nontrivial S_split.obj.X₂ ∧ Nontrivial S_split.obj.X₃ ∧
      ((conflationCategoryEquivETriangle E).functor.obj S_nonsplit).ext ≠ 0 ∧
      ((conflationCategoryEquivETriangle E).functor.obj S_split).ext = 0 ∧
      E.IsConflationExact E F ∧ E.ReflectsConflations E F ∧
      ((conflationExactMapETriangleFunctor
        (TauCeti.ExactStructure.IsConflationExact.id (E := E))).obj
        ((conflationCategoryEquivETriangle E).functor.obj S_nonsplit)).ext ≠ 0 := by
  refine ⟨TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ),
    intMulTwoConflation, intSplitConflation, 𝟭 (ModuleCat.{0} ℤ), inferInstance,
    intMulTwoConflation_nontrivial.1, intMulTwoConflation_nontrivial.2.1,
    intMulTwoConflation_nontrivial.2.2, intSplitConflation_nontrivial.1,
    intSplitConflation_nontrivial.2.1, intSplitConflation_nontrivial.2.2,
    intMulTwoConflation_toETriangle_ext_ne_zero, intSplitConflation_toETriangle_ext_eq_zero,
    TauCeti.ExactStructure.IsConflationExact.id, TauCeti.ExactStructure.ReflectsConflations.id, ?_⟩
  dsimp only [conflationCategoryEquivETriangle, conflationCategoryToETriangle]
  rw [conflationExactMapETriangleFunctor_obj_ext, ext1MapOfConflationExact_id]
  exact intMulTwoConflation_toETriangle_ext_ne_zero

end Witnesses

end CategoryTheory.ConflationK0Interop
