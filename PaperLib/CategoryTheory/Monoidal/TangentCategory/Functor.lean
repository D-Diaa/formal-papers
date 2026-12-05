/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.Basic

/-!
# Tangent Functors and Tangent Natural Transformations

This module formalizes **tangent functors** (lax, strong, strict, and Cartesian), their
composition, and **tangent natural transformations** following Rosický (1984) and
Cockett–Cruttwell (2014).

## Main declarations

* `CategoryTheory.TangentFunctor`: lax tangent functors `(F, α)` between tangent categories, with
  induced fibered-square comparison `CategoryTheory.TangentFunctor.α₂`, compatibility
  `CategoryTheory.TangentFunctor.map_μ` with `μ`, identity `CategoryTheory.TangentFunctor.id`,
  composition `CategoryTheory.TangentFunctor.comp`, and the canonical tangent endofunctor
  `CategoryTheory.TangentFunctor.ofTangent`.
* `CategoryTheory.IsStrongTangentFunctor`, `CategoryTheory.IsStrictTangentFunctor`,
  `CategoryTheory.IsCartesianTangentFunctor`: strong, strict, and Cartesian tangent functors,
  including closure under identity and composition, strength of
  `CategoryTheory.TangentFunctor.ofTangent`, and invertibility of `α₂` for strong tangent
  functors.
* `CategoryTheory.TangentNatTrans`,
  `CategoryTheory.TangentNatTrans.instCategoryTangentFunctor`: tangent natural transformations and
  the category structure on `TangentFunctor C D`.

## References

* J. Rosický, *Abstract tangent functors*, Diagrammes 12 (1984), JR1–JR11.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Appl. Categ. Structures 22 (2014), 331–417.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Limits hiding prodComparison prodComparison_fst prodComparison_snd
  prodComparison_fst_assoc prodComparison_snd_assoc terminalComparison

/-- A *(lax) tangent functor* `(F, α) : C ⥤ D` between tangent categories. -/
@[ext]
structure TangentFunctor (C : Type u₁) [Category.{v₁} C] [TangentCategory C]
    (D : Type u₂) [Category.{v₂} D] [TangentCategory D] where
  /-- The underlying functor `C ⥤ D`. -/
  toFunctor : C ⥤ D
  /-- The distributive law natural transformation `T ⋙ F ⟶ F ⋙ T'`. -/
  α : TangentCategory.T (C := C) ⋙ toFunctor ⟶ toFunctor ⋙ TangentCategory.T (C := D)
  /-- Compatibility of `α` with the bundle projection `p`. -/
  map_proj : ∀ X : C,
    α.app X ≫ TangentCategory.p.app (toFunctor.obj X) = toFunctor.map (TangentCategory.p.app X)
  /-- Compatibility of `α` with the zero section `zero`. -/
  map_zero : ∀ X : C, toFunctor.map (TangentCategory.zero.app X) ≫ α.app X =
    TangentCategory.zero.app (toFunctor.obj X)
  /-- Compatibility of `α` with fiberwise addition `add`. -/
  map_add : ∀ X : C, toFunctor.map (TangentCategory.add.app X) ≫ α.app X =
    (TangentCategory.isPullback_T₂ (toFunctor.obj X)).lift
      (toFunctor.map (TangentCategory.π₀.app X) ≫ α.app X)
      (toFunctor.map (TangentCategory.π₁.app X) ≫ α.app X)
      (by rw [Category.assoc, map_proj, ← toFunctor.map_comp, (TangentCategory.isPullback_T₂ X).w,
        toFunctor.map_comp, ← map_proj, Category.assoc]) ≫
      TangentCategory.add.app (toFunctor.obj X)
  /-- Compatibility of `α` with the vertical lift `ℓ`. -/
  map_ℓ : ∀ X : C, toFunctor.map (TangentCategory.ℓ.app X) ≫
    α.app (TangentCategory.T.obj X) ≫ TangentCategory.T.map (α.app X) =
      α.app X ≫ TangentCategory.ℓ.app (toFunctor.obj X)
  /-- Compatibility of `α` with the canonical flip `c`. -/
  map_c : ∀ X : C, toFunctor.map (TangentCategory.c.app X) ≫
    α.app (TangentCategory.T.obj X) ≫ TangentCategory.T.map (α.app X) =
      α.app (TangentCategory.T.obj X) ≫ TangentCategory.T.map (α.app X) ≫
        TangentCategory.c.app (toFunctor.obj X)

namespace TangentFunctor

open TangentCategory

attribute [reassoc] map_proj map_zero map_ℓ map_c

section API

variable {C : Type u₁} [Category.{v₁} C] [TangentCategory C]
  {D : Type u₂} [Category.{v₂} D] [TangentCategory D] (F : TangentFunctor C D)

/-- The induced comparison morphism `F(T₂ X) ⟶ T₂'(F X)` on fibered squares. -/
noncomputable def α₂ (X : C) : F.toFunctor.obj (T₂.obj X) ⟶ T₂.obj (F.toFunctor.obj X) :=
  (isPullback_T₂ (F.toFunctor.obj X)).lift
    (F.toFunctor.map (π₀.app X) ≫ F.α.app X) (F.toFunctor.map (π₁.app X) ≫ F.α.app X)
    (by rw [Category.assoc, F.map_proj, ← F.toFunctor.map_comp, (isPullback_T₂ X).w,
      F.toFunctor.map_comp, ← F.map_proj, Category.assoc])

theorem α₂_def (X : C) :
    F.α₂ X = (isPullback_T₂ (F.toFunctor.obj X)).lift
      (F.toFunctor.map (π₀.app X) ≫ F.α.app X) (F.toFunctor.map (π₁.app X) ≫ F.α.app X)
      (by rw [Category.assoc, F.map_proj, ← F.toFunctor.map_comp, (isPullback_T₂ X).w,
        F.toFunctor.map_comp, ← F.map_proj, Category.assoc]) := by rfl

@[reassoc (attr := simp)] theorem α₂_π₀ (X : C) :
    F.α₂ X ≫ π₀.app (F.toFunctor.obj X) = F.toFunctor.map (π₀.app X) ≫ F.α.app X :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)] theorem α₂_π₁ (X : C) :
    F.α₂ X ≫ π₁.app (F.toFunctor.obj X) = F.toFunctor.map (π₁.app X) ≫ F.α.app X :=
  IsPullback.lift_snd _ _ _ _

@[reassoc] theorem α₂_natural {X Y : C} (f : X ⟶ Y) :
    F.toFunctor.map (T₂.map f) ≫ F.α₂ Y = F.α₂ X ≫ T₂.map (F.toFunctor.map f) := by
  have hα := F.α.naturality f; dsimp at hα
  apply (isPullback_T₂ (F.toFunctor.obj Y)).hom_ext <;>
    simp only [Category.assoc, α₂_π₀, α₂_π₁, π₀.naturality, π₁.naturality] <;>
    simp only [← F.toFunctor.map_comp_assoc, π₀.naturality, π₁.naturality,
      F.toFunctor.map_comp_assoc, α₂_π₀_assoc, α₂_π₁_assoc, hα]

@[reassoc] theorem map_add_eq (X : C) :
    F.toFunctor.map (add.app X) ≫ F.α.app X = F.α₂ X ≫ add.app (F.toFunctor.obj X) :=
  (F.map_add X).trans (by rw [α₂_def])

/-- Every tangent functor commutes with the universal lift morphism `μ`. -/
@[reassoc] theorem map_μ (X : C) :
    F.toFunctor.map (μ X) ≫ F.α.app (T.obj X) ≫ T.map (F.α.app X) =
      F.α₂ X ≫ μ (F.toFunctor.obj X) := by
  rw [μ_def, μ_def, F.toFunctor.map_comp, Category.assoc]
  have hnat := F.α.naturality (add.app X); dsimp at hnat
  rw [reassoc_of% hnat, ← T.map_comp, F.map_add_eq, T.map_comp]
  simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
  apply (preserves_T₂_one (F.toFunctor.obj X)).hom_ext
  · have h0 := (F.α.naturality (π₀.app X)).symm; have hz := (zero.naturality (F.α.app X)).symm
    dsimp at h0 hz
    simp only [Category.assoc, IsPullback.lift_fst, F.α₂_π₀_assoc]
    rw [← T.map_comp, F.α₂_π₀, T.map_comp, reassoc_of% h0, ← F.toFunctor.map_comp_assoc,
      IsPullback.lift_fst, F.toFunctor.map_comp_assoc, reassoc_of% (F.map_zero (T.obj X)), hz]
  · have h1 := (F.α.naturality (π₁.app X)).symm; dsimp at h1
    simp only [Category.assoc, IsPullback.lift_snd, F.α₂_π₁_assoc]
    rw [← T.map_comp, F.α₂_π₁, T.map_comp, reassoc_of% h1, ← F.toFunctor.map_comp_assoc,
      IsPullback.lift_snd, F.toFunctor.map_comp_assoc, F.map_ℓ]

end API

section IdComp

variable (C : Type u₁) [Category.{v₁} C] [TangentCategory C]

/-- The identity tangent functor on a tangent category `C`. -/
@[expose] def id : TangentFunctor C C where
  toFunctor := 𝟭 C
  α := { app := fun X ↦ 𝟙 (T.obj X) }
  map_proj _ := by simp
  map_zero _ := by simp
  map_add X := by
    have h : (isPullback_T₂ X).lift ((𝟭 C).map (π₀.app X) ≫ 𝟙 (T.obj X))
        ((𝟭 C).map (π₁.app X) ≫ 𝟙 (T.obj X)) (by simp [(isPullback_T₂ X).w]) = 𝟙 (T₂.obj X) := by
      apply (isPullback_T₂ X).hom_ext <;> simp
    rw [h]; simp
  map_ℓ _ := by simp
  map_c _ := by simp

theorem id_def :
    id C =
      { toFunctor := 𝟭 C, α := (id C).α, map_proj := (id C).map_proj,
        map_zero := (id C).map_zero, map_add := (id C).map_add,
        map_ℓ := (id C).map_ℓ, map_c := (id C).map_c } := rfl

@[simp] theorem id_toFunctor : (id C).toFunctor = 𝟭 C := rfl

@[simp] theorem id_α_app (X : C) : (id C).α.app X = 𝟙 (T.obj X) := rfl

@[simp] theorem id_α₂ (X : C) : (id C).α₂ X = 𝟙 (T₂.obj X) := by
  have h0 := (id C).α₂_π₀ X; have h1 := (id C).α₂_π₁ X
  dsimp only [id, Functor.id_obj, Functor.id_map] at h0 h1 ⊢
  apply (isPullback_T₂ X).hom_ext <;> simp [h0, h1]

variable {C} {D : Type u₂} [Category.{v₂} D] [TangentCategory D]
  {E : Type u₃} [Category.{v₃} E] [TangentCategory E]

/-- Composition of tangent functors `F : TangentFunctor C D` and `G : TangentFunctor D E`. -/
@[expose] def comp (F : TangentFunctor C D) (G : TangentFunctor D E) : TangentFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  α :=
    { app := fun X ↦ G.toFunctor.map (F.α.app X) ≫ G.α.app (F.toFunctor.obj X)
      naturality := fun X Y f ↦ by
        simp only [Functor.comp_obj, Functor.comp_map, ← G.toFunctor.map_comp_assoc]
        have hF := F.α.naturality f; have hG := G.α.naturality (F.toFunctor.map f)
        dsimp at hF hG; rw [hF, G.toFunctor.map_comp, Category.assoc, hG, Category.assoc] }
  map_proj X := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, G.map_proj,
      ← G.toFunctor.map_comp, F.map_proj]
  map_zero X := by
    simp only [Functor.comp_obj, Functor.comp_map, ← G.toFunctor.map_comp_assoc, F.map_zero,
      G.map_zero]
  map_add X := by
    simp only [Functor.comp_obj, Functor.comp_map]
    rw [← Category.assoc, ← G.toFunctor.map_comp, F.map_add_eq, G.toFunctor.map_comp,
      Category.assoc, G.map_add_eq, ← Category.assoc]
    congr 1; apply (isPullback_T₂ (G.toFunctor.obj (F.toFunctor.obj X))).hom_ext
    · simp only [Category.assoc, IsPullback.lift_fst, α₂_π₀]
      rw [← G.toFunctor.map_comp_assoc, F.α₂_π₀, G.toFunctor.map_comp_assoc]
    · simp only [Category.assoc, IsPullback.lift_snd, α₂_π₁]
      rw [← G.toFunctor.map_comp_assoc, F.α₂_π₁, G.toFunctor.map_comp_assoc]
  map_ℓ X := by
    have hG := (G.α.naturality (F.α.app X)).symm; dsimp at hG
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [T.map_comp, reassoc_of% hG, ← G.toFunctor.map_comp_assoc, ← G.toFunctor.map_comp_assoc,
      Category.assoc, F.map_ℓ, G.toFunctor.map_comp_assoc, G.map_ℓ]
  map_c X := by
    have hG := (G.α.naturality (F.α.app X)).symm; dsimp at hG
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [Category.assoc, T.map_comp, reassoc_of% hG, ← G.toFunctor.map_comp_assoc,
      ← G.toFunctor.map_comp_assoc, Category.assoc, F.map_c, G.toFunctor.map_comp_assoc,
      G.toFunctor.map_comp_assoc, G.map_c]
    simp only [Category.assoc]; congr 1; rw [← reassoc_of% hG]

theorem comp_def (F : TangentFunctor C D) (G : TangentFunctor D E) :
    F.comp G =
      { toFunctor := F.toFunctor ⋙ G.toFunctor, α := (F.comp G).α,
        map_proj := (F.comp G).map_proj, map_zero := (F.comp G).map_zero,
        map_add := (F.comp G).map_add, map_ℓ := (F.comp G).map_ℓ,
        map_c := (F.comp G).map_c } := rfl

@[simp] theorem comp_toFunctor (F : TangentFunctor C D) (G : TangentFunctor D E) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

@[simp] theorem comp_α_app (F : TangentFunctor C D) (G : TangentFunctor D E) (X : C) :
    (F.comp G).α.app X = G.toFunctor.map (F.α.app X) ≫ G.α.app (F.toFunctor.obj X) := rfl

@[simp] theorem comp_α₂ (F : TangentFunctor C D) (G : TangentFunctor D E) (X : C) :
    (F.comp G).α₂ X = G.toFunctor.map (F.α₂ X) ≫ G.α₂ (F.toFunctor.obj X) := by
  have h0 := (F.comp G).α₂_π₀ X; have h1 := (F.comp G).α₂_π₁ X
  dsimp only [comp, Functor.comp_obj, Functor.comp_map] at h0 h1 ⊢
  apply (isPullback_T₂ (G.toFunctor.obj (F.toFunctor.obj X))).hom_ext
  · rw [h0, Category.assoc, α₂_π₀]; simp only [← Category.assoc, ← Functor.map_comp, F.α₂_π₀]
  · rw [h1, Category.assoc, α₂_π₁]; simp only [← Category.assoc, ← Functor.map_comp, F.α₂_π₁]

end IdComp

section OfTangent

/-- The canonical tangent endofunctor `(T, c) : C ⥤ C` on any tangent category `C`. -/
@[expose] def ofTangent (C : Type u₁) [Category.{v₁} C] [TangentCategory C] :
    TangentFunctor C C where
  toFunctor := T
  α := c
  map_proj X := c_proj_snd X
  map_zero X := map_zero_c X
  map_add X := add_c X
  map_ℓ X := c_ℓ X
  map_c X := c_yang_baxter X

theorem ofTangent_def (C : Type u₁) [Category.{v₁} C] [TangentCategory C] :
    ofTangent C =
      { toFunctor := T, α := c, map_proj := c_proj_snd, map_zero := map_zero_c,
        map_add := add_c, map_ℓ := c_ℓ, map_c := c_yang_baxter } := rfl

@[simp] theorem ofTangent_toFunctor (C : Type u₁) [Category.{v₁} C] [TangentCategory C] :
    (ofTangent C).toFunctor = T := rfl

@[simp] theorem ofTangent_α (C : Type u₁) [Category.{v₁} C] [TangentCategory C] :
    (ofTangent C).α = c := rfl

end OfTangent

end TangentFunctor

/-- A tangent functor `(F, α)` is *strong* if `α` is a natural isomorphism and `F` preserves all
finite tangent pullbacks `T_n` and the universal lift pullback `μ`. -/
class IsStrongTangentFunctor {C : Type u₁} [Category.{v₁} C] [TangentCategory C]
    {D : Type u₂} [Category.{v₂} D] [TangentCategory D] (F : TangentFunctor C D) : Prop where
  /-- The distributive law `F.α` is a natural isomorphism. -/
  isIso_α : IsIso F.α
  /-- `F.toFunctor` preserves all `n`-fold fibered tangent pullbacks. -/
  preservesWidePullback : ∀ (n : ℕ) (X : C), PreservesLimit
    (WidePullbackShape.wideCospan X (fun _ : Fin n ↦ TangentCategory.T.obj X)
      (fun _ ↦ TangentCategory.p.app X)) F.toFunctor
  /-- `F.toFunctor` preserves the universal lift pullback square `μ`. -/
  preserves_μ : ∀ X : C, PreservesLimit
    (cospan (TangentCategory.T.map (TangentCategory.p.app X)) (TangentCategory.zero.app X))
    F.toFunctor

namespace IsStrongTangentFunctor

open TangentCategory
open PaperLib.CategoryTheory.Functor (iter iterOneIso)

attribute [instance] isIso_α preservesWidePullback preserves_μ

section

variable {C : Type u₁} [Category.{v₁} C] [TangentCategory C]
  {D : Type u₂} [Category.{v₂} D] [TangentCategory D]
  {F : TangentFunctor C D} [IsStrongTangentFunctor F]

/-- Each component `F.α.app X` of a strong tangent functor is an isomorphism. -/
instance instIsIsoAlphaApp (X : C) : IsIso (F.α.app X) := NatIso.isIso_app_of_isIso F.α X

variable (F) in
/-- For a strong tangent functor `F`, the induced comparison `F.α₂ X` is an isomorphism. -/
instance isIso_α₂ (X : C) : IsIso (F.α₂ X) := by
  have : PreservesLimit (WidePullbackShape.wideCospan ((𝟭 C).obj X)
      (fun _ : Fin 2 ↦ T.obj X) (fun _ ↦ p.app X)) F.toFunctor :=
    preservesWidePullback 2 X
  have hF := isPullback_map_of_preservesWidePullback F.toFunctor (isPullback_T₂ X)
  have hinv : inv (F.α.app X) ≫ F.toFunctor.map (p.app X) = p.app (F.toFunctor.obj X) := by
    rw [IsIso.inv_comp_eq, F.map_proj]
  refine ⟨⟨hF.lift (π₀.app (F.toFunctor.obj X) ≫ inv (F.α.app X))
    (π₁.app (F.toFunctor.obj X) ≫ inv (F.α.app X))
    (by rw [Category.assoc, hinv, (isPullback_T₂ (F.toFunctor.obj X)).w, ← hinv,
      Category.assoc]), ?_, ?_⟩⟩
  · apply hF.hom_ext <;> [rw [Category.assoc, hF.lift_fst, Category.id_comp, F.α₂_π₀_assoc];
      rw [Category.assoc, hF.lift_snd, Category.id_comp, F.α₂_π₁_assoc]] <;> simp
  · apply (isPullback_T₂ (F.toFunctor.obj X)).hom_ext <;>
      [rw [Category.assoc, F.α₂_π₀, Category.id_comp, IsPullback.lift_fst_assoc];
       rw [Category.assoc, F.α₂_π₁, Category.id_comp, IsPullback.lift_snd_assoc]] <;> simp

variable (F) in
/-- A strong tangent functor preserves the universal lift pullback square `μ X`. -/
theorem map_isPullback_μ (X : C) :
    IsPullback (F.toFunctor.map (μ X)) (F.toFunctor.map (π₀.app X ≫ p.app X))
      (F.toFunctor.map (T.map (p.app X))) (F.toFunctor.map (zero.app X)) :=
  (isPullback_μ_zero X).map F.toFunctor

end

/-- The identity tangent functor is strong. -/
instance instId (C : Type u₁) [Category.{v₁} C] [TangentCategory C] :
    IsStrongTangentFunctor (TangentFunctor.id C) where
  isIso_α :=
    let _ : ∀ X : C, IsIso ((TangentFunctor.id C).α.app X) := fun X ↦ by
      dsimp only [TangentFunctor.id_α_app]
      exact IsIso.id _
    NatIso.isIso_of_isIso_app _
  preservesWidePullback _ _ := by rw [TangentFunctor.id_toFunctor]; infer_instance
  preserves_μ _ := by rw [TangentFunctor.id_toFunctor]; infer_instance

/-- Strong tangent functors are closed under composition. -/
instance instComp {C : Type u₁} [Category.{v₁} C] [TangentCategory C]
    {D : Type u₂} [Category.{v₂} D] [TangentCategory D]
    {E : Type u₃} [Category.{v₃} E] [TangentCategory E]
    (F : TangentFunctor C D) (G : TangentFunctor D E)
    [IsStrongTangentFunctor F] [IsStrongTangentFunctor G] :
    IsStrongTangentFunctor (F.comp G) where
  isIso_α :=
    let _ : ∀ X : C, IsIso ((F.comp G).α.app X) := fun X ↦ by
      rw [TangentFunctor.comp_α_app]; have := instIsIsoAlphaApp (F := F) X
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (G.toFunctor.map_isIso _) (instIsIsoAlphaApp _)
    NatIso.isIso_of_isIso_app _
  preservesWidePullback n X := by
    let diagF : WidePullbackShape.wideCospan (F.toFunctor.obj X)
          (fun _ : Fin n ↦ T.obj (F.toFunctor.obj X)) (fun _ ↦ p.app (F.toFunctor.obj X)) ≅
        WidePullbackShape.wideCospan X (fun _ : Fin n ↦ T.obj X) (fun _ ↦ p.app X) ⋙
          F.toFunctor :=
      WidePullbackShape.functorExt (Iso.refl _) (fun _ ↦ (asIso (F.α.app X)).symm)
        (fun _ ↦ by dsimp; rw [Category.comp_id, eq_comm, IsIso.inv_comp_eq, F.map_proj])
    have := preservesLimit_of_iso_diagram G.toFunctor diagF
    rw [TangentFunctor.comp_toFunctor]; infer_instance
  preserves_μ X := by
    let e : cospan (T.map (p.app X)) (zero.app X) ⋙ F.toFunctor ≅
        cospan (T.map (p.app (F.toFunctor.obj X))) (zero.app (F.toFunctor.obj X)) :=
      cospanIsoMk (asIso (F.α.app X))
        (asIso (F.α.app (T.obj X)) ≪≫ T.mapIso (asIso (F.α.app X)))
        (Iso.refl _) (by have h := F.α.naturality (p.app X); dsimp at h ⊢
                         rw [h, Category.assoc, ← T.map_comp, F.map_proj])
        (by dsimp; simp [F.map_zero])
    have := preservesLimit_of_iso_diagram G.toFunctor e.symm
    rw [TangentFunctor.comp_toFunctor]; infer_instance

/-- The canonical tangent endofunctor `(T, c)` is a strong tangent functor. -/
instance instOfTangent (C : Type u₁) [Category.{v₁} C] [TangentCategory C] :
    IsStrongTangentFunctor (TangentFunctor.ofTangent C) where
  isIso_α :=
    let _ : ∀ X : C, IsIso ((TangentFunctor.ofTangent C).α.app X) := fun X ↦
      ⟨⟨c.app X, c_c X, c_c X⟩⟩
    NatIso.isIso_of_isIso_app _
  preservesWidePullback n X := by
    have : PreservesLimit (WidePullbackShape.wideCospan X (fun _ : Fin n ↦ T.obj X)
        (fun _ ↦ p.app X)) (iter T 1) := TangentCategory.preservesWidePullback n 1 X
    rw [TangentFunctor.ofTangent_toFunctor]
    exact preservesLimit_of_natIso _ (iterOneIso T)
  preserves_μ X := by
    have h1 := isPullback_μ_iter (C := C) 1 X
    have hiter : PreservesLimit (cospan (T.map (p.app X)) (zero.app X)) (iter T 1) :=
      preservesLimit_of_preserves_limit_cone (isPullback_μ_zero X).isLimit
        ((isLimitMapConePullbackConeEquiv (iter T 1) (isPullback_μ_zero X).w).symm h1.isLimit)
    rw [TangentFunctor.ofTangent_toFunctor]
    exact preservesLimit_of_natIso _ (iterOneIso T)

end IsStrongTangentFunctor

/-- A tangent functor `(F, α)` is *strict* if it is strong and `F.toFunctor` commutes strictly
on objects with `T` with `α.app X = eqToHom _`. -/
class IsStrictTangentFunctor {C : Type u₁} [Category.{v₁} C] [TangentCategory C]
    {D : Type u₂} [Category.{v₂} D] [TangentCategory D] (F : TangentFunctor C D) : Prop
    extends IsStrongTangentFunctor F where
  /-- Strict commutation `F(T X) = T'(F X)` on objects. -/
  strict_obj : ∀ X : C, F.toFunctor.obj (TangentCategory.T.obj X) =
    TangentCategory.T.obj (F.toFunctor.obj X)
  /-- `F.α.app X` is the equality morphism `eqToHom (strict_obj X)`. -/
  strict_α : ∀ X : C, F.α.app X = eqToHom (strict_obj X)

namespace IsStrictTangentFunctor

/-- The identity tangent functor is strict. -/
instance instId (C : Type u₁) [Category.{v₁} C] [TangentCategory C] :
    IsStrictTangentFunctor (TangentFunctor.id C) where
  strict_obj _ := rfl
  strict_α _ := rfl

/-- Strict tangent functors are closed under composition. -/
instance instComp {C : Type u₁} [Category.{v₁} C] [TangentCategory C]
    {D : Type u₂} [Category.{v₂} D] [TangentCategory D]
    {E : Type u₃} [Category.{v₃} E] [TangentCategory E]
    (F : TangentFunctor C D) (G : TangentFunctor D E)
    [IsStrictTangentFunctor F] [IsStrictTangentFunctor G] :
    IsStrictTangentFunctor (F.comp G) where
  strict_obj X := by
    dsimp only [TangentFunctor.comp, Functor.comp_obj]; rw [strict_obj, strict_obj]
  strict_α X := by
    dsimp only [TangentFunctor.comp, Functor.comp_obj]
    simp only [strict_α, eqToHom_map, eqToHom_trans]

end IsStrictTangentFunctor

/-- A tangent functor between Cartesian tangent categories is *Cartesian* if its underlying
functor preserves finite products. -/
class IsCartesianTangentFunctor {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    [TangentCategory C] [CartesianTangentCategory C]
    {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]
    [TangentCategory D] [CartesianTangentCategory D] (F : TangentFunctor C D) : Prop where
  /-- `F.toFunctor` preserves finite products. -/
  preservesFiniteProducts : PreservesFiniteProducts F.toFunctor

namespace IsCartesianTangentFunctor

open MonoidalCategory CartesianMonoidalCategory TangentCategory

attribute [instance] preservesFiniteProducts

section

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [TangentCategory C]
  [CartesianTangentCategory C] {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]
  [TangentCategory D] [CartesianTangentCategory D] (F : TangentFunctor C D)

omit [CartesianTangentCategory C] [CartesianTangentCategory D] in
@[reassoc] theorem α_prodComparison (X Y : C) :
    F.α.app (X ⊗ Y) ≫ T.map (prodComparison F.toFunctor X Y) ≫
        prodComparison T (F.toFunctor.obj X) (F.toFunctor.obj Y) =
      F.toFunctor.map (prodComparison T X Y) ≫
        prodComparison F.toFunctor (T.obj X) (T.obj Y) ≫ (F.α.app X ⊗ₘ F.α.app Y) := by
  dsimp; apply hom_ext
  · have h := F.α.naturality (fst X Y); dsimp at h
    simp only [Category.assoc, prodComparison_fst, tensorHom_fst]
    rw [← T.map_comp, prodComparison_fst, ← h, ← prodComparison_fst, F.toFunctor.map_comp_assoc,
      ← prodComparison_fst_assoc]
  · have h := F.α.naturality (snd X Y); dsimp at h
    simp only [Category.assoc, prodComparison_snd, tensorHom_snd]
    rw [← T.map_comp, prodComparison_snd, ← h, ← prodComparison_snd, F.toFunctor.map_comp_assoc,
      ← prodComparison_snd_assoc]

omit [CartesianTangentCategory C] [CartesianTangentCategory D] in
theorem α_terminalComparison :
    F.α.app (𝟙_ C) ≫ T.map (terminalComparison F.toFunctor) ≫ terminalComparison T =
      F.toFunctor.map (terminalComparison T) ≫ terminalComparison F.toFunctor := toUnit_unique _ _

end

/-- The identity tangent functor on a Cartesian tangent category is Cartesian. -/
instance instId (C : Type u₁) [Category.{v₁} C] [CartesianMonoidalCategory C]
    [TangentCategory C] [CartesianTangentCategory C] :
    IsCartesianTangentFunctor (TangentFunctor.id C) where
  preservesFiniteProducts := by rw [TangentFunctor.id_toFunctor]; infer_instance

/-- Cartesian tangent functors are closed under composition. -/
instance instComp {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    [TangentCategory C] [CartesianTangentCategory C] {D : Type u₂} [Category.{v₂} D]
    [CartesianMonoidalCategory D] [TangentCategory D] [CartesianTangentCategory D]
    {E : Type u₃} [Category.{v₃} E] [CartesianMonoidalCategory E]
    [TangentCategory E] [CartesianTangentCategory E] (F : TangentFunctor C D)
    (G : TangentFunctor D E) [IsCartesianTangentFunctor F] [IsCartesianTangentFunctor G] :
    IsCartesianTangentFunctor (F.comp G) where
  preservesFiniteProducts := by rw [TangentFunctor.comp_toFunctor]; infer_instance

end IsCartesianTangentFunctor

/-- A *tangent natural transformation* `γ : F ⟶ G` between tangent functors. -/
@[ext] structure TangentNatTrans {C : Type u₁} [Category.{v₁} C] [TangentCategory C]
    {D : Type u₂} [Category.{v₂} D] [TangentCategory D] (F G : TangentFunctor C D) where
  /-- The underlying natural transformation `F.toFunctor ⟶ G.toFunctor`. -/
  toNatTrans : F.toFunctor ⟶ G.toFunctor
  /-- Naturality of `toNatTrans` with respect to the distributive laws `F.α` and `G.α`. -/
  naturality_α : ∀ X : C, toNatTrans.app (TangentCategory.T.obj X) ≫ G.α.app X =
    F.α.app X ≫ TangentCategory.T.map (toNatTrans.app X)

namespace TangentNatTrans

attribute [reassoc (attr := simp)] naturality_α

section Category

variable {C : Type u₁} [Category.{v₁} C] [TangentCategory C]
  {D : Type u₂} [Category.{v₂} D] [TangentCategory D]

/-- Category structure on `TangentFunctor C D`. -/
instance instCategoryTangentFunctor : Category (TangentFunctor C D) where
  Hom := TangentNatTrans
  id F := { toNatTrans := 𝟙 F.toFunctor, naturality_α := fun _ ↦ by simp }
  comp γ δ := { toNatTrans := γ.toNatTrans ≫ δ.toNatTrans, naturality_α := fun _ ↦ by simp }
  id_comp _ := TangentNatTrans.ext (Category.id_comp _)
  comp_id _ := TangentNatTrans.ext (Category.comp_id _)
  assoc _ _ _ := TangentNatTrans.ext (Category.assoc _ _ _)

theorem id_def (F : TangentFunctor C D) :
    (𝟙 F : TangentNatTrans F F) =
      { toNatTrans := 𝟙 F.toFunctor,
        naturality_α := (𝟙 F : TangentNatTrans F F).naturality_α } := rfl

theorem comp_def {F G H : TangentFunctor C D} (γ : F ⟶ G) (δ : G ⟶ H) :
    (γ ≫ δ : TangentNatTrans F H) =
      { toNatTrans := γ.toNatTrans ≫ δ.toNatTrans,
        naturality_α := (γ ≫ δ).naturality_α } := rfl

@[simp] theorem id_toNatTrans (F : TangentFunctor C D) :
    (𝟙 F : TangentNatTrans F F).toNatTrans = 𝟙 F.toFunctor := rfl

@[simp] theorem comp_toNatTrans {F G H : TangentFunctor C D} (γ : F ⟶ G) (δ : G ⟶ H) :
    (γ ≫ δ).toNatTrans = γ.toNatTrans ≫ δ.toNatTrans := rfl

end Category

end TangentNatTrans

end CategoryTheory
