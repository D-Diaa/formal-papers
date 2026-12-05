module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Monoidal.Action.Modification
public import PaperLib.CategoryTheory.Enriched.Monoidal

import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Reassoc
import TauCeti.CategoryTheory.Enriched.NaturalTransformation
import TauCeti.CategoryTheory.Enriched.TensorProduct
import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
import TauCeti.CategoryTheory.Monoidal.Action.Pseudofunctor
import TauCeti.CategoryTheory.Monoidal.Action.StrongTrans

/-!
# Monoidal Action Pseudofunctor and Enriched Monoidal Interoperability Bridge
Interoperability bridge between categorical monoid actions (`MonoidalLeftAction (Discrete M) C`),
their pseudofunctorial realization (`LocallyDiscrete (SingleObj M) ⥤ᵖ Cat`) with strong
transformations and modifications, and `V`-enriched (symmetric) monoidal categories
(`EnrichedMonoidalCategory V C`, `EnrichedSymmetricMonoidalCategory V C`). All proofs rely only on
standard Lean axioms.

## Source correspondence
References: G. Janelidze and G. M. Kelly, *A note on actions of a monoidal category*,
Theory Appl. Categ. 9 (2001), 61–91; G. M. Kelly, *Basic Concepts of Enriched Category Theory*,
Cambridge Univ. Press, 1982, Ch. 1.
All labels refer to `PseudofunctorEnrichedBridge.tex`:
- `\label{def:maei-equivariant-functor}`: `EquivariantFunctor`, `EquivariantFunctor.Hom`,
  `EquivariantFunctor.forget`, `EquivariantFunctor.mkIso`, `EquivariantFunctor.idObj`,
  `EquivariantFunctor.compObj`.
- `\label{lem:maei-mod-id-vcomp}`: `modificationEquiv_id`, `modificationEquiv_vcomp`,
  `modificationEquiv_symm_id`, `modificationEquiv_symm_vcomp`, `modificationEquiv_id_vcomp_simp`.
- `\label{prop:maei-mod-hcomp}`: `strongTransIso_refl`, `strongTransIso_trans`,
  `strongTransIso_symm`, `modificationEquiv_whiskerLeft_compat`,
  `modificationEquiv_whiskerRight_compat`, `modificationEquiv_hcomp_compat`,
  `modificationEquiv_id_strongTransIdIso`.
- `\label{thm:maei-2equiv}`: `equivariantFunctorEquivStrongTrans`,
  `pseudofunctorEquiv_modification_2equiv`.
- `\label{def:maei-pullback-action}`: `pullbackMonoidalLeftAction`,
  `enrichedPullbackMonoidalLeftAction`, `pullbackLeftLinear`, `isLeftLinear_pullback`.
- `\label{thm:maei-self-action-tensor}`: `eTensorHom_enrichedTensorProd_comp`,
  `selfAction_enrichedTensorProd_homTo`, `selfAction_enrichedTensorProd_compat`,
  `eCoyoneda_selfAction_enrichedTensorProd`, `eHomFunctor_selfAction_enrichedTensorProd`,
  `enrichedNatTransYonedaTensorProd`, `enrichedNatTransYonedaTensorProd_map`.
- `\label{thm:maei-const-left-right}`: `enrichedConstLeftForgetIsoActionLeft`,
  `enrichedConstRightForgetIsoTensorRight`, `enrichedConstRightLeftLinear`,
  `enrichedConstLeftLeftLinear`, `enrichedConstRightMap`, `enrichedConstLeftMap`,
  `enrichedConstLeftIsoRight`, `enrichedConstRightUnitIso`, `enrichedConstLeftUnitIso`,
  `enrichedConstLeftRight_leftLinear`, `enrichedConstRightModification`.
- `\label{prop:maei-witnesses}`: `boolProdFunctor`, `boolFlipNatTrans`,
  `boolFlipNatTrans_involutive`, `modificationEquiv_boolFlip_ne_id`,
  `typeEnrichedSymmetricMonoidalCategory`, `typeConstRight_μₗ_eval`,
  `typeConstRight_δₗ_eval`, `typeConstLeft_μₗ_eval`, `typeConstLeft_μₗ_nontrivial`.
-/

public section

namespace CategoryTheory.MonoidalActionEnrichedInterop
open MonoidalCategory (MonoidalLeftAction)
open MonoidalCategory.MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open MonoidalCategory in
@[instance_reducible]
private def leftLinearOfIso {C : Type*} [Category* C] [MonoidalCategory C]
    {D D' : Type*} [Category* D] [Category* D']
    [MonoidalLeftAction C D] [MonoidalLeftAction C D'] (F : D ⥤ D')
    (μ : ∀ (c : C) (d : D), c ⊙ₗ F.obj d ⟶ F.obj (c ⊙ₗ d))
    (δ : ∀ (c : C) (d : D), F.obj (c ⊙ₗ d) ⟶ c ⊙ₗ F.obj d)
    (hμδ : ∀ c d, μ c d ≫ δ c d = 𝟙 _) (hδμ : ∀ c d, δ c d ≫ μ c d = 𝟙 _)
    (hnatL : ∀ {c c' : C} (f : c ⟶ c') (d : D), f ⊵ₗ F.obj d ≫ μ c' d = μ c d ≫ F.map (f ⊵ₗ d))
    (hnatR : ∀ (c : C) {d d' : D} (f : d ⟶ d'),
      c ⊴ₗ F.map f ≫ μ c d' = μ c d ≫ F.map (c ⊴ₗ f))
    (hassoc : ∀ (c c' : C) (d : D),
      μ (c ⊗ c') d ≫ F.map (αₗ c c' d).hom =
        (αₗ c c' (F.obj d)).hom ≫ c ⊴ₗ μ c' d ≫ μ c (c' ⊙ₗ d))
    (hunit : ∀ d : D, (λₗ (F.obj d)).hom = μ (𝟙_ C) d ≫ F.map (λₗ d).hom) :
    F.LeftLinear C where
  μₗ := μ; δₗ := δ
  μₗ_naturality_left := hnatL; μₗ_naturality_right := hnatR
  μₗ_associativity := hassoc; μₗ_unitality := hunit
  δₗ_naturality_left f d := by
    have h := (δ _ d ≫= (hnatL f d).symm) =≫ δ _ d
    simp only [Category.assoc] at h
    rw [hμδ, Category.comp_id, ← Category.assoc, hδμ, Category.id_comp] at h; exact h
  δₗ_naturality_right c _ _ f := by
    have h := (δ c _ ≫= (hnatR c f).symm) =≫ δ c _
    simp only [Category.assoc] at h
    rw [hμδ, Category.comp_id, ← Category.assoc, hδμ, Category.id_comp] at h; exact h
  δₗ_associativity c c' d := by
    have : Epi (μ (c ⊗ c') d) := ⟨fun _ _ h ↦ by
      have h' := δ (c ⊗ c') d ≫= h
      rw [← Category.assoc, ← Category.assoc, hδμ, Category.id_comp, Category.id_comp] at h'
      exact h'⟩
    rw [← cancel_epi (μ (c ⊗ c') d), ← Category.assoc, hμδ, Category.id_comp,
      ← Category.assoc, hassoc c c' d, Category.assoc, Category.assoc,
      ← Category.assoc (μ c (c' ⊙ₗ d)), hμδ, Category.id_comp,
      ← actionHomRight_comp, hμδ, actionHomRight_id, Category.comp_id]
  δₗ_unitality_inv d := by
    have h := (λₗ[C] (F.obj d)).inv ≫= hunit d
    rw [Iso.inv_hom_id, ← Category.assoc] at h
    have h2 : (λₗ[C] (F.obj d)).inv ≫ μ (𝟙_ C) d = F.map (λₗ[C] d).inv := by
      rw [← cancel_mono (F.map (λₗ[C] d).hom), Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
        Functor.map_id]
      simpa only [Category.assoc] using h.symm
    have h3 := h2 =≫ δ (𝟙_ C) d
    rw [Category.assoc, hμδ, Category.comp_id] at h3; exact h3
  μₗ_comp_δₗ := hμδ; δₗ_comp_μₗ := hδμ

/-! ### Section 1: Category of Equivariant Functors & 2-Categorical Hom-Category Equivalence -/

section EquivariantCategory
open Bicategory
open scoped Pseudofunctor.StrongTrans
universe w v u
/-- An equivariant functor between categories equipped with left actions of `Discrete M`. -/
structure EquivariantFunctor (M : Type u) [Monoid M] (C D : Type w)
    [Category.{v} C] [Category.{v} D]
    [MonoidalLeftAction (Discrete M) C] [MonoidalLeftAction (Discrete M) D] where
  /-- The underlying functor `C ⥤ D`. -/
  functor : C ⥤ D
  /-- The left-linear structure witnessing equivariance under `Discrete M`. -/
  [leftLinear : functor.LeftLinear (Discrete M)]
attribute [instance] EquivariantFunctor.leftLinear

namespace EquivariantFunctor
variable {M : Type u} [Monoid M] {C D E : Type w}
  [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [MonoidalLeftAction (Discrete M) C] [MonoidalLeftAction (Discrete M) D]
  [MonoidalLeftAction (Discrete M) E]
/-- An equivariant natural transformation between equivariant functors. -/
@[ext]
structure Hom (F₁ F₂ : EquivariantFunctor M C D) where
  /-- The underlying natural transformation. -/
  hom : F₁.functor ⟶ F₂.functor
  /-- Left-linearity of the underlying natural transformation. -/
  [isLeftLinear : NatTrans.IsLeftLinear hom (Discrete M)]
attribute [instance] EquivariantFunctor.Hom.isLeftLinear
/-- Category structure on `EquivariantFunctor M C D`. -/
instance : Category.{max v w} (EquivariantFunctor M C D) where
  Hom F₁ F₂ := Hom F₁ F₂
  id F := ⟨𝟙 F.functor⟩
  comp τ τ' := ⟨τ.hom ≫ τ'.hom⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Extensionality for morphisms in `EquivariantFunctor M C D`. -/
@[ext] lemma hom_ext {F₁ F₂ : EquivariantFunctor M C D} {τ₁ τ₂ : F₁ ⟶ F₂}
    (h : τ₁.hom = τ₂.hom) : τ₁ = τ₂ := Hom.ext h

/-- Underlying natural transformation of an identity morphism. -/
@[simp] lemma id_hom (F : EquivariantFunctor M C D) : (𝟙 F : F ⟶ F).hom = 𝟙 F.functor := rfl

/-- Underlying natural transformation of a composite morphism. -/
@[simp] lemma comp_hom {F₁ F₂ F₃ : EquivariantFunctor M C D} (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃) :
    (τ ≫ τ').hom = τ.hom ≫ τ'.hom := rfl

/-- Construct an isomorphism in `EquivariantFunctor M C D` from a left-linear natural iso. -/
def mkIso {F₁ F₂ : EquivariantFunctor M C D} (e : F₁.functor ≅ F₂.functor)
    [NatTrans.IsLeftLinear e.hom (Discrete M)] : F₁ ≅ F₂ where
  hom := ⟨e.hom⟩; inv := ⟨e.inv⟩
  hom_inv_id := hom_ext e.hom_inv_id; inv_hom_id := hom_ext e.inv_hom_id

/-- Forward underlying natural transformation of `mkIso`. -/
@[simp] lemma mkIso_hom_hom {F₁ F₂ : EquivariantFunctor M C D} (e : F₁.functor ≅ F₂.functor)
    [NatTrans.IsLeftLinear e.hom (Discrete M)] : (mkIso e).hom.hom = e.hom := by dsimp only [mkIso]

/-- Inverse underlying natural transformation of `mkIso`. -/
@[simp] lemma mkIso_inv_hom {F₁ F₂ : EquivariantFunctor M C D} (e : F₁.functor ≅ F₂.functor)
    [NatTrans.IsLeftLinear e.hom (Discrete M)] : (mkIso e).inv.hom = e.inv := by dsimp only [mkIso]

variable (M C D) in
/-- Forgetful functor from equivariant functors to ordinary functors. -/
@[expose] def forget : EquivariantFunctor M C D ⥤ (C ⥤ D) where
  obj F := F.functor; map τ := τ.hom

/-- Object action of `EquivariantFunctor.forget`. -/
@[simp] lemma forget_obj (F : EquivariantFunctor M C D) : (forget M C D).obj F = F.functor := rfl

/-- Morphism action of `EquivariantFunctor.forget`. -/
@[simp] lemma forget_map {F₁ F₂ : EquivariantFunctor M C D} (τ : F₁ ⟶ F₂) :
    (forget M C D).map τ = τ.hom := rfl

/-- `EquivariantFunctor.forget` is faithful. -/
instance : (forget M C D).Faithful where map_injective h := hom_ext h

/-- `EquivariantFunctor.forget` reflects isomorphisms. -/
instance : (forget M C D).ReflectsIsomorphisms where
  reflects {F₁ F₂} τ hτ := by
    have : IsIso τ.hom := hτ
    let e : F₁.functor ≅ F₂.functor := asIso τ.hom
    have _ : NatTrans.IsLeftLinear e.hom (Discrete M) := τ.isLeftLinear
    exact ⟨⟨⟨e.inv⟩, hom_ext e.hom_inv_id, hom_ext e.inv_hom_id⟩⟩

variable (M C) in
/-- Identity equivariant endofunctor on `C`. -/
def idObj : EquivariantFunctor M C C := ⟨𝟭 C⟩

/-- Underlying functor of `idObj`. -/
@[simp] lemma idObj_functor : (idObj M C).functor = 𝟭 C := by dsimp only [idObj]

/-- Composition of equivariant functors. -/
def compObj (F : EquivariantFunctor M C D) (G : EquivariantFunctor M D E) :
    EquivariantFunctor M C E := ⟨F.functor ⋙ G.functor⟩

/-- Underlying functor of `compObj`. -/
@[simp] lemma compObj_functor (F : EquivariantFunctor M C D) (G : EquivariantFunctor M D E) :
    (compObj F G).functor = F.functor ⋙ G.functor := by dsimp only [compObj]
end EquivariantFunctor

section ModificationCompat
variable {M : Type u} [Monoid M] {C D E : Type w}
  [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [MonoidalLeftAction (Discrete M) C] [MonoidalLeftAction (Discrete M) D]
  [MonoidalLeftAction (Discrete M) E]

section ModIdVcomp
variable {F₁ F₂ F₃ : C ⥤ D} [Functor.LeftLinear F₁ (Discrete M)]
  [Functor.LeftLinear F₂ (Discrete M)] [Functor.LeftLinear F₃ (Discrete M)]
variable (M F₁) in
/-- `modificationEquiv` sends the identity equivariant transformation to `Modification.id`. -/
lemma modificationEquiv_id :
    modificationEquiv M F₁ F₁ ⟨𝟙 F₁, inferInstance⟩ =
      Pseudofunctor.StrongTrans.Modification.id (strongTrans M F₁) := by simp

variable (M F₁ F₂ F₃) in
/-- `modificationEquiv` sends vertical composition to vertical composition of modifications. -/
lemma modificationEquiv_vcomp
    (τ : {τ : F₁ ⟶ F₂ // NatTrans.IsLeftLinear τ (Discrete M)})
    (τ' : {τ' : F₂ ⟶ F₃ // NatTrans.IsLeftLinear τ' (Discrete M)}) :
    modificationEquiv M F₁ F₃ ⟨τ.1 ≫ τ'.1, let _ := τ.2; let _ := τ'.2; inferInstance⟩ =
      (modificationEquiv M F₁ F₂ τ).vcomp (modificationEquiv M F₂ F₃ τ') := by
  have _ := τ.2; have _ := τ'.2; simp

variable (M F₁) in
/-- `(modificationEquiv ...).symm` sends `Modification.id` to `𝟙`. -/
@[simp] lemma modificationEquiv_symm_id :
    (modificationEquiv M F₁ F₁).symm
        (Pseudofunctor.StrongTrans.Modification.id (strongTrans M F₁)) =
      ⟨𝟙 F₁, inferInstance⟩ := by ext : 1; simp

variable (M F₁ F₂ F₃) in
/-- `(modificationEquiv ...).symm` preserves vertical composition. -/
@[simp] lemma modificationEquiv_symm_vcomp
    (Γ : Pseudofunctor.StrongTrans.Modification (strongTrans M F₁) (strongTrans M F₂))
    (Δ : Pseudofunctor.StrongTrans.Modification (strongTrans M F₂) (strongTrans M F₃)) :
    (modificationEquiv M F₁ F₃).symm (Γ.vcomp Δ) =
      ⟨((modificationEquiv M F₁ F₂).symm Γ).1 ≫ ((modificationEquiv M F₂ F₃).symm Δ).1,
        let _ := ((modificationEquiv M F₁ F₂).symm Γ).2
        let _ := ((modificationEquiv M F₂ F₃).symm Δ).2
        inferInstance⟩ := by ext : 1; simp

variable (M F₁ F₂ F₃) in
/-- Bundled compatibility of `MonoidalLeftAction.modificationEquiv` and its inverse with identities
and vertical composition. -/
theorem modificationEquiv_id_vcomp_simp
    (τ : {τ : F₁ ⟶ F₂ // NatTrans.IsLeftLinear τ (Discrete M)})
    (τ' : {τ' : F₂ ⟶ F₃ // NatTrans.IsLeftLinear τ' (Discrete M)}) :
    modificationEquiv M F₁ F₁ ⟨𝟙 F₁, inferInstance⟩ =
        Pseudofunctor.StrongTrans.Modification.id (strongTrans M F₁) ∧
      modificationEquiv M F₁ F₃
          ⟨τ.1 ≫ τ'.1, let _ := τ.2; let _ := τ'.2; inferInstance⟩ =
        (modificationEquiv M F₁ F₂ τ).vcomp (modificationEquiv M F₂ F₃ τ') ∧
      (modificationEquiv M F₁ F₁).symm
          (Pseudofunctor.StrongTrans.Modification.id (strongTrans M F₁)) =
        ⟨𝟙 F₁, inferInstance⟩ ∧
      (modificationEquiv M F₁ F₃).symm
          ((modificationEquiv M F₁ F₂ τ).vcomp (modificationEquiv M F₂ F₃ τ')) =
        ⟨τ.1 ≫ τ'.1, let _ := τ.2; let _ := τ'.2; inferInstance⟩ := by
  refine ⟨modificationEquiv_id M F₁, modificationEquiv_vcomp M F₁ F₂ F₃ τ τ',
    modificationEquiv_symm_id M F₁, ?_⟩
  ext : 1; have _ := τ.2; have _ := τ'.2; simp

variable (M F₁) in
/-- `strongTransIso` sends `Iso.refl` to `Iso.refl`. -/
@[simp] lemma strongTransIso_refl :
    let _ : NatTrans.IsLeftLinear (Iso.refl F₁).hom (Discrete M) :=
      inferInstanceAs (NatTrans.IsLeftLinear (𝟙 F₁) (Discrete M))
    strongTransIso M (Iso.refl F₁) =
      Iso.refl (C := pseudofunctor M C ⟶ pseudofunctor M D) (strongTrans M F₁) := by
  intro _; apply Iso.ext; apply Pseudofunctor.StrongTrans.homCategory.ext
  rintro ⟨⟨⟩⟩; apply Cat.Hom₂.ext; simp

variable (M) in
/-- `strongTransIso` preserves composition of natural isomorphisms. -/
@[simp] lemma strongTransIso_trans (e₁ : F₁ ≅ F₂) (e₂ : F₂ ≅ F₃)
    [NatTrans.IsLeftLinear e₁.hom (Discrete M)] [NatTrans.IsLeftLinear e₂.hom (Discrete M)] :
    let _ : NatTrans.IsLeftLinear (e₁ ≪≫ e₂).hom (Discrete M) :=
      inferInstanceAs (NatTrans.IsLeftLinear (e₁.hom ≫ e₂.hom) (Discrete M))
    strongTransIso M (e₁ ≪≫ e₂) = strongTransIso M e₁ ≪≫ strongTransIso M e₂ := by
  intro _; apply Iso.ext; apply Pseudofunctor.StrongTrans.homCategory.ext
  rintro ⟨⟨⟩⟩; apply Cat.Hom₂.ext; simp

variable (M) in
/-- `strongTransIso` preserves inverses of natural isomorphisms. -/
@[simp] lemma strongTransIso_symm (e : F₁ ≅ F₂) [NatTrans.IsLeftLinear e.hom (Discrete M)] :
    let _ : NatTrans.IsLeftLinear e.symm.hom (Discrete M) :=
      inferInstanceAs (NatTrans.IsLeftLinear e.inv (Discrete M))
    strongTransIso M e.symm = (strongTransIso M e).symm := by
  intro _; apply Iso.ext; apply Pseudofunctor.StrongTrans.homCategory.ext
  rintro ⟨⟨⟩⟩; apply Cat.Hom₂.ext; simp; rfl
end ModIdVcomp

variable (M) in
/-- Left whiskering compatibility of `modification` with `strongTransCompIso`. -/
theorem modificationEquiv_whiskerLeft_compat (F : C ⥤ D) [Functor.LeftLinear F (Discrete M)]
    {G₁ G₂ : D ⥤ E} [Functor.LeftLinear G₁ (Discrete M)] [Functor.LeftLinear G₂ (Discrete M)]
    (τ' : G₁ ⟶ G₂) [NatTrans.IsLeftLinear τ' (Discrete M)] :
    (strongTransCompIso M F G₁).hom ≫
        Pseudofunctor.StrongTrans.whiskerLeft (strongTrans M F)
          (Pseudofunctor.StrongTrans.Hom.of (modification M τ')) ≫
        (strongTransCompIso M F G₂).inv =
      Pseudofunctor.StrongTrans.Hom.of (modification M (Functor.whiskerLeft F τ')) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext; rintro ⟨⟨⟩⟩; apply Cat.Hom₂.ext
  rw [modification_app_toNatTrans]
  change ((strongTransCompIso M F G₁).hom.as.app _).toNatTrans ≫
      ((strongTrans M F).app _ ◁ (modification M τ').app _).toNatTrans ≫
      ((strongTransCompIso M F G₂).inv.as.app _).toNatTrans = F.whiskerLeft τ'
  rw [strongTransCompIso_hom_as_app_toNatTrans, strongTransCompIso_inv_as_app_toNatTrans,
    Cat.whiskerLeft_toNatTrans, modification_app_toNatTrans]
  change 𝟙 (F ⋙ G₁) ≫ F.whiskerLeft τ' ≫ 𝟙 (F ⋙ G₂) = F.whiskerLeft τ'; simp

variable (M) in
/-- Right whiskering compatibility of `modification` with `strongTransCompIso`. -/
theorem modificationEquiv_whiskerRight_compat
    {F₁ F₂ : C ⥤ D} [Functor.LeftLinear F₁ (Discrete M)] [Functor.LeftLinear F₂ (Discrete M)]
    (G : D ⥤ E) [Functor.LeftLinear G (Discrete M)]
    (τ : F₁ ⟶ F₂) [NatTrans.IsLeftLinear τ (Discrete M)] :
    (strongTransCompIso M F₁ G).hom ≫
        Pseudofunctor.StrongTrans.whiskerRight
          (Pseudofunctor.StrongTrans.Hom.of (modification M τ)) (strongTrans M G) ≫
        (strongTransCompIso M F₂ G).inv =
      Pseudofunctor.StrongTrans.Hom.of (modification M (Functor.whiskerRight τ G)) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext; rintro ⟨⟨⟩⟩; apply Cat.Hom₂.ext
  rw [modification_app_toNatTrans]
  change ((strongTransCompIso M F₁ G).hom.as.app _).toNatTrans ≫
      ((modification M τ).app _ ▷ (strongTrans M G).app _).toNatTrans ≫
      ((strongTransCompIso M F₂ G).inv.as.app _).toNatTrans = Functor.whiskerRight τ G
  rw [strongTransCompIso_hom_as_app_toNatTrans, strongTransCompIso_inv_as_app_toNatTrans,
    Cat.whiskerRight_toNatTrans, modification_app_toNatTrans]
  change 𝟙 (F₁ ⋙ G) ≫ Functor.whiskerRight τ G ≫ 𝟙 (F₂ ⋙ G) = Functor.whiskerRight τ G; simp

variable (M) in
/-- Horizontal composition compatibility of `modification` with `strongTransCompIso`. -/
theorem modificationEquiv_hcomp_compat
    {F₁ F₂ : C ⥤ D} [Functor.LeftLinear F₁ (Discrete M)] [Functor.LeftLinear F₂ (Discrete M)]
    {G₁ G₂ : D ⥤ E} [Functor.LeftLinear G₁ (Discrete M)] [Functor.LeftLinear G₂ (Discrete M)]
    (τ : F₁ ⟶ F₂) [NatTrans.IsLeftLinear τ (Discrete M)]
    (τ' : G₁ ⟶ G₂) [NatTrans.IsLeftLinear τ' (Discrete M)] :
    (strongTransCompIso M F₁ G₁).hom ≫
        (Pseudofunctor.StrongTrans.whiskerRight
            (Pseudofunctor.StrongTrans.Hom.of (modification M τ)) (strongTrans M G₁) ≫
          Pseudofunctor.StrongTrans.whiskerLeft (strongTrans M F₂)
            (Pseudofunctor.StrongTrans.Hom.of (modification M τ'))) ≫
        (strongTransCompIso M F₂ G₂).inv =
      Pseudofunctor.StrongTrans.Hom.of (modification M (τ ◫ τ')) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext; rintro ⟨⟨⟩⟩; apply Cat.Hom₂.ext
  rw [modification_app_toNatTrans]
  change ((strongTransCompIso M F₁ G₁).hom.as.app _).toNatTrans ≫
      (((modification M τ).app _ ▷ (strongTrans M G₁).app _).toNatTrans ≫
        ((strongTrans M F₂).app _ ◁ (modification M τ').app _).toNatTrans) ≫
      ((strongTransCompIso M F₂ G₂).inv.as.app _).toNatTrans = τ ◫ τ'
  rw [strongTransCompIso_hom_as_app_toNatTrans, strongTransCompIso_inv_as_app_toNatTrans,
    Cat.whiskerRight_toNatTrans, Cat.whiskerLeft_toNatTrans, modification_app_toNatTrans,
    modification_app_toNatTrans]
  change 𝟙 (F₁ ⋙ G₁) ≫ (Functor.whiskerRight τ G₁ ≫ F₂.whiskerLeft τ') ≫ 𝟙 (F₂ ⋙ G₂) = τ ◫ τ'
  ext X; simp

variable (M) in
/-- Identity compatibility with `strongTransIdIso`. -/
lemma modificationEquiv_id_strongTransIdIso :
    (strongTransIdIso M (C := C)).hom ≫
        𝟙 (𝟙 (pseudofunctor M C)) ≫ (strongTransIdIso M (C := C)).inv =
      Pseudofunctor.StrongTrans.Hom.of (modification M (𝟙 (𝟭 C))) := by
  rw [Category.id_comp, Iso.hom_inv_id]
  apply Pseudofunctor.StrongTrans.homCategory.ext; rintro ⟨⟨⟩⟩; apply Cat.Hom₂.ext; ext X; simp
end ModificationCompat

section TwoEquiv
variable (M : Type u) [Monoid M]
/-- Equivalence between `EquivariantFunctor M C D` and the hom-category
`pseudofunctor M C ⟶ pseudofunctor M D` of strong transformations and modifications. -/
@[expose]
def equivariantFunctorEquivStrongTrans (C D : Type w) [Category.{v} C] [Category.{v} D]
    [MonoidalLeftAction (Discrete M) C] [MonoidalLeftAction (Discrete M) D] :
    EquivariantFunctor M C D ≌ (pseudofunctor M C ⟶ pseudofunctor M D) where
  functor :=
    { obj := fun F ↦ strongTrans M F.functor
      map := fun τ ↦ Pseudofunctor.StrongTrans.Hom.of (modification M τ.hom)
      map_id := fun _ ↦ Pseudofunctor.StrongTrans.homCategory.ext fun _ ↦ Cat.Hom₂.ext (by simp)
      map_comp := fun _ _ ↦
        Pseudofunctor.StrongTrans.homCategory.ext fun _ ↦ Cat.Hom₂.ext (by simp) }
  inverse :=
    let eH := fun η : pseudofunctor M C ⟶ pseudofunctor M D ↦
      eqToHom (C := pseudofunctor M C ⟶ pseudofunctor M D) (strongTrans_functorOfStrongTrans η)
    let eH' := fun η : pseudofunctor M C ⟶ pseudofunctor M D ↦
      eqToHom (C := pseudofunctor M C ⟶ pseudofunctor M D)
        (strongTrans_functorOfStrongTrans η).symm
    { obj := fun η ↦ ⟨functorOfStrongTrans η⟩
      map := fun {η θ} Γ ↦ { hom := natTransOfModification (eH η ≫ Γ ≫ eH' θ).as }
      map_id := fun η ↦ by
        apply EquivariantFunctor.hom_ext
        have h : eH η ≫ 𝟙 η ≫ eH' η = 𝟙 _ := by simp [eH, eH']
        dsimp only [EquivariantFunctor.id_hom]; rw [h]; exact natTransOfModification_id
      map_comp := fun {η θ ξ} Γ Δ ↦ by
        apply EquivariantFunctor.hom_ext
        have h : eH η ≫ (Γ ≫ Δ) ≫ eH' ξ = (eH η ≫ Γ ≫ eH' θ) ≫ (eH θ ≫ Δ ≫ eH' ξ) := by
          simp [eH, eH']
        dsimp only [EquivariantFunctor.comp_hom]; rw [h]; exact natTransOfModification_vcomp _ _ }
  unitIso := NatIso.ofComponents
    (fun F ↦
      let _ : NatTrans.IsLeftLinear (F₁ := F.functor)
          (F₂ := functorOfStrongTrans (strongTrans M F.functor)) (Iso.refl F.functor).hom
          (Discrete M) :=
        { μₗ_comp_app := fun m X ↦ by
            rw [functorOfStrongTrans_μₗ, strongTrans_naturality_inv_toNatTrans_app]
            change μₗ F.functor m X ≫ 𝟙 _ = m ⊴ₗ 𝟙 _ ≫ μₗ F.functor m X; simp }
      EquivariantFunctor.mkIso (F₁ := F) (F₂ := ⟨functorOfStrongTrans (strongTrans M F.functor)⟩)
        (Iso.refl F.functor))
    (fun {F₁ F₂} τ ↦ by
      apply EquivariantFunctor.hom_ext; ext X
      simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
        EquivariantFunctor.comp_hom, NatTrans.comp_app, natTransOfModification_app]
      have heq : ∀ {η θ : pseudofunctor M C ⟶ pseudofunctor M D} (h : η = θ)
          (a : LocallyDiscrete (SingleObj M)) (x : C),
          ((eqToHom (C := pseudofunctor M C ⟶ pseudofunctor M D) h).as.app a).toNatTrans.app x =
            eqToHom (by cases h; rfl) := fun h a x ↦ by subst h; simp; rfl
      change τ.hom.app X ≫ 𝟙 _ = 𝟙 _ ≫
        (((eqToHom (C := pseudofunctor M C ⟶ pseudofunctor M D)
            (strongTrans_functorOfStrongTrans (strongTrans M F₁.functor))).as.app _).toNatTrans.app
              X ≫ ((modification M τ.hom).app _).toNatTrans.app X ≫
          ((eqToHom (C := pseudofunctor M C ⟶ pseudofunctor M D)
            (strongTrans_functorOfStrongTrans (strongTrans M F₂.functor)).symm).as.app
            _).toNatTrans.app X)
      rw [heq, heq, modification_app_toNatTrans]
      change τ.hom.app X ≫ 𝟙 _ = 𝟙 _ ≫ (eqToHom rfl ≫ τ.hom.app X ≫ eqToHom rfl); simp)
  counitIso := NatIso.ofComponents
    (fun η ↦ eqToIso (C := pseudofunctor M C ⟶ pseudofunctor M D)
      (strongTrans_functorOfStrongTrans η))
    (fun {η θ} Γ ↦ by
      dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map, eqToIso.hom]
      have hmod : Pseudofunctor.StrongTrans.Hom.of (modification M (natTransOfModification
            (eqToHom (C := pseudofunctor M C ⟶ pseudofunctor M D)
                (strongTrans_functorOfStrongTrans η) ≫ Γ ≫
              eqToHom (C := pseudofunctor M C ⟶ pseudofunctor M D)
                (strongTrans_functorOfStrongTrans θ).symm).as)) =
          eqToHom (C := pseudofunctor M C ⟶ pseudofunctor M D)
              (strongTrans_functorOfStrongTrans η) ≫ Γ ≫
            eqToHom (C := pseudofunctor M C ⟶ pseudofunctor M D)
              (strongTrans_functorOfStrongTrans θ).symm := by
        apply Pseudofunctor.StrongTrans.homCategory.ext; rintro ⟨⟨⟩⟩
        apply Cat.Hom₂.ext; ext X; simp
      rw [hmod]; simp)
  functor_unitIso_comp F := by
    dsimp only [NatIso.ofComponents, EquivariantFunctor.mkIso, Iso.refl, eqToIso]
    apply Pseudofunctor.StrongTrans.homCategory.ext; rintro ⟨⟨⟩⟩; apply Cat.Hom₂.ext; ext X
    have heq : ∀ {η θ : pseudofunctor M C ⟶ pseudofunctor M D} (h : η = θ)
        (a : LocallyDiscrete (SingleObj M)) (x : C),
        ((eqToHom (C := pseudofunctor M C ⟶ pseudofunctor M D) h).as.app a).toNatTrans.app x =
          eqToHom (by cases h; rfl) := fun h a x ↦ by subst h; simp; rfl
    let ι : F.functor ⟶ functorOfStrongTrans (strongTrans M F.functor) := 𝟙 F.functor
    let _ : NatTrans.IsLeftLinear ι (Discrete M) :=
      { μₗ_comp_app := fun m x ↦ by
          rw [functorOfStrongTrans_μₗ, strongTrans_naturality_inv_toNatTrans_app]
          change μₗ F.functor m x ≫ 𝟙 _ = m ⊴ₗ 𝟙 _ ≫ μₗ F.functor m x; simp }
    have h1 := heq (strongTrans_functorOfStrongTrans (strongTrans M F.functor)) ⟨SingleObj.star M⟩ X
    have h2 : ((modification M ι).app ⟨SingleObj.star M⟩).toNatTrans.app X = 𝟙 (F.functor.obj X) :=
      congrArg (fun α : F.functor ⟶ functorOfStrongTrans (strongTrans M F.functor) ↦ α.app X)
        (modification_app_toNatTrans (M := M) ι ⟨SingleObj.star M⟩)
    change ((modification M ι).app ⟨SingleObj.star M⟩).toNatTrans.app X ≫
        ((eqToHom (C := pseudofunctor M C ⟶ pseudofunctor M D)
          (strongTrans_functorOfStrongTrans (strongTrans M F.functor))).as.app
          ⟨SingleObj.star M⟩).toNatTrans.app X = 𝟙 (F.functor.obj X)
    rw [h1, h2]; change 𝟙 (F.functor.obj X) ≫ eqToHom rfl = 𝟙 (F.functor.obj X); simp

/-- Object action of `(equivariantFunctorEquivStrongTrans M C D).functor`. -/
@[simp] lemma equivariantFunctorEquivStrongTrans_functor_obj {C D : Type w}
    [Category.{v} C] [Category.{v} D] [MonoidalLeftAction (Discrete M) C]
    [MonoidalLeftAction (Discrete M) D] (F : EquivariantFunctor M C D) :
    (equivariantFunctorEquivStrongTrans M C D).functor.obj F = strongTrans M F.functor := rfl

/-- Morphism action of `(equivariantFunctorEquivStrongTrans M C D).functor`. -/
@[simp] lemma equivariantFunctorEquivStrongTrans_functor_map {C D : Type w}
    [Category.{v} C] [Category.{v} D] [MonoidalLeftAction (Discrete M) C]
    [MonoidalLeftAction (Discrete M) D] {F₁ F₂ : EquivariantFunctor M C D} (τ : F₁ ⟶ F₂) :
    ((equivariantFunctorEquivStrongTrans M C D).functor.map τ).as.app ⟨SingleObj.star M⟩ =
      Cat.Hom₂.ofNatTrans τ.hom := by
  dsimp [equivariantFunctorEquivStrongTrans]; apply Cat.Hom₂.ext; simp; rfl

/-- Object action of `(equivariantFunctorEquivStrongTrans M C D).inverse`. -/
@[simp] lemma equivariantFunctorEquivStrongTrans_inverse_obj {C D : Type w}
    [Category.{v} C] [Category.{v} D] [MonoidalLeftAction (Discrete M) C]
    [MonoidalLeftAction (Discrete M) D] (η : pseudofunctor M C ⟶ pseudofunctor M D) :
    ((equivariantFunctorEquivStrongTrans M C D).inverse.obj η).functor =
      functorOfStrongTrans η := rfl

private def homCategoryEquivOfEq {P₁ P₂ Q₁ Q₂ : LocallyDiscrete (SingleObj M) ⥤ᵖ Cat.{v, w}}
    (hP : P₁ = P₂) (hQ : Q₁ = Q₂) : (P₁ ⟶ Q₁) ≌ (P₂ ⟶ Q₂) := by
  subst hP; subst hQ; exact Equivalence.refl

/-- Full 2-level equivalence upgrading `pseudofunctorEquiv`, `strongTransEquiv`, and
`modificationEquiv`: for arbitrary pseudofunctors `P Q : LocallyDiscrete (SingleObj M) ⥤ᵖ Cat`,
the category of equivariant functors between `(P.obj ⟨.star M⟩, P.monoidalLeftAction)` and
`(Q.obj ⟨.star M⟩, Q.monoidalLeftAction)` is equivalent to the hom-category `P ⟶ Q`. -/
def pseudofunctorEquivModification2Equiv
    (P Q : LocallyDiscrete (SingleObj M) ⥤ᵖ Cat.{v, w}) :
    @EquivariantFunctor M _ (P.obj ⟨SingleObj.star M⟩) (Q.obj ⟨SingleObj.star M⟩) _ _
      P.monoidalLeftAction Q.monoidalLeftAction ≌ (P ⟶ Q) :=
  let _ := P.monoidalLeftAction; let _ := Q.monoidalLeftAction
  (equivariantFunctorEquivStrongTrans M (P.obj ⟨SingleObj.star M⟩) (Q.obj ⟨SingleObj.star M⟩)).trans
    (homCategoryEquivOfEq M P.pseudofunctor_monoidalLeftAction Q.pseudofunctor_monoidalLeftAction)

/-- Two-categorical equivalence theorem upgrading `pseudofunctorEquiv` on objects and
`modificationEquiv` on 2-morphisms: `pseudofunctorEquiv M` is bijective and, for any
pseudofunctors `P Q : LocallyDiscrete (SingleObj M) ⥤ᵖ Cat`, the category of equivariant functors
between their induced `Discrete M`-actions is equivalent to the hom-category `P ⟶ Q`. -/
theorem pseudofunctorEquiv_modification_2equiv
    (P Q : LocallyDiscrete (SingleObj M) ⥤ᵖ Cat.{v, w}) :
    Function.Bijective (pseudofunctorEquiv.{w, v, u} M) ∧
      Nonempty (@EquivariantFunctor M _ (P.obj ⟨SingleObj.star M⟩) (Q.obj ⟨SingleObj.star M⟩) _ _
        P.monoidalLeftAction Q.monoidalLeftAction ≌ (P ⟶ Q)) :=
  ⟨(pseudofunctorEquiv M).bijective, ⟨pseudofunctorEquivModification2Equiv M P Q⟩⟩
end TwoEquiv
end EquivariantCategory

/-! ### Section 2: Pullback Monoidal Actions & Enriched Tensor-Product Compatibility -/

section PullbackAction
open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
universe u₀ v₀ u₁ v₁ u₂ v₂
variable {C₀ : Type u₀} [Category.{v₀} C₀] [MonoidalCategory C₀]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
/-- Restrict (pull back) a left action `MonoidalLeftAction C D` along a monoidal functor
`Φ : C₀ ⥤ C`. -/
@[expose, instance_reducible]
def pullbackMonoidalLeftAction (Φ : C₀ ⥤ C) [Φ.Monoidal] : MonoidalLeftAction C₀ D where
  actionObj c₀ d := Φ.obj c₀ ⊙ₗ d
  actionHomLeft f d := Φ.map f ⊵ₗ d
  actionHomRight c₀ _ _ f := Φ.obj c₀ ⊴ₗ f
  actionHom f g := Φ.map f ⊙ₗₘ g
  actionAssocIso c₀ c₁ d :=
    { hom := δ Φ c₀ c₁ ⊵ₗ d ≫ (αₗ (Φ.obj c₀) (Φ.obj c₁) d).hom
      inv := (αₗ (Φ.obj c₀) (Φ.obj c₁) d).inv ≫ μ Φ c₀ c₁ ⊵ₗ d
      hom_inv_id := by simp [← comp_actionHomLeft]
      inv_hom_id := by simp [← comp_actionHomLeft_assoc] }
  actionUnitIso d :=
    { hom := η Φ ⊵ₗ d ≫ (λₗ d).hom
      inv := (λₗ d).inv ≫ ε Φ ⊵ₗ d
      hom_inv_id := by simp [← comp_actionHomLeft]
      inv_hom_id := by simp [← comp_actionHomLeft_assoc] }
  actionHom_def f g := actionHom_def (Φ.map f) g
  actionHomRight_id c₀ d := actionHomRight_id (Φ.obj c₀) d
  id_actionHomLeft c₀ d := by simp
  actionHom_comp f₁ f₂ g₁ g₂ := by simp
  actionAssocIso_hom_naturality {c₁ c₂ c₃ c₄ d₁ d₂} f g h := by
    dsimp only
    calc (Φ.map (f ⊗ₘ g) ⊙ₗₘ h) ≫ δ Φ c₂ c₄ ⊵ₗ d₂ ≫ (αₗ (Φ.obj c₂) (Φ.obj c₄) d₂).hom
        = (Φ.map (f ⊗ₘ g) ⊵ₗ d₁ ≫ Φ.obj (c₂ ⊗ c₄) ⊴ₗ h) ≫ δ Φ c₂ c₄ ⊵ₗ d₂ ≫
            (αₗ (Φ.obj c₂) (Φ.obj c₄) d₂).hom := by rw [actionHom_def]
      _ = ((Φ.map (f ⊗ₘ g) ≫ δ Φ c₂ c₄) ⊵ₗ d₁) ≫ ((Φ.obj c₂ ⊗ Φ.obj c₄) ⊴ₗ h) ≫
            (αₗ (Φ.obj c₂) (Φ.obj c₄) d₂).hom := by
          simp only [comp_actionHomLeft, Category.assoc, action_exchange_assoc]
      _ = ((δ Φ c₁ c₃ ≫ (Φ.map f ⊗ₘ Φ.map g)) ⊵ₗ d₁) ≫ ((Φ.obj c₂ ⊗ Φ.obj c₄) ⊴ₗ h) ≫
            (αₗ (Φ.obj c₂) (Φ.obj c₄) d₂).hom := by rw [Functor.OplaxMonoidal.δ_natural]
      _ = δ Φ c₁ c₃ ⊵ₗ d₁ ≫ (((Φ.map f ⊗ₘ Φ.map g) ⊙ₗₘ h) ≫
            (αₗ (Φ.obj c₂) (Φ.obj c₄) d₂).hom) := by
          simp only [comp_actionHomLeft, actionHom_def, Category.assoc]
      _ = (δ Φ c₁ c₃ ⊵ₗ d₁ ≫ (αₗ (Φ.obj c₁) (Φ.obj c₃) d₁).hom) ≫
            (Φ.map f ⊙ₗₘ Φ.map g ⊙ₗₘ h) := by rw [actionAssocIso_hom_naturality, Category.assoc]
  actionUnitIso_hom_naturality f := by
    dsimp only; rw [Category.assoc, actionUnitIso_hom_naturality, ← action_exchange_assoc]
  whiskerLeft_actionHomLeft c₀ {c₁ c₂} f d := by
    dsimp only; rw [Functor.Monoidal.map_whiskerLeft, comp_actionHomLeft, comp_actionHomLeft,
      whiskerLeft_actionHomLeft]; simp only [Category.assoc]
  whiskerRight_actionHomLeft {c₁ c₂} c₃ f d := by
    dsimp only; rw [Functor.Monoidal.map_whiskerRight, comp_actionHomLeft, comp_actionHomLeft,
      whiskerRight_actionHomLeft]; simp only [Category.assoc]
  associator_actionHom c₁ c₂ c₃ d := by
    dsimp only
    have hδ' := congrArg (· ⊵ₗ d) (Functor.OplaxMonoidal.associativity Φ c₁ c₂ c₃)
    simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
      Category.assoc] at hδ'
    have h1 := hδ' =≫ (αₗ (Φ.obj c₁) (Φ.obj c₂ ⊗ Φ.obj c₃) d).hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h1
    simp only [actionHomRight_comp, Category.assoc]
    rw [← Category.assoc _ _ (Φ.obj c₁ ⊴ₗ (αₗ (Φ.obj c₂) (Φ.obj c₃) d).hom),
      ← Category.assoc _ _ (Φ.obj c₁ ⊴ₗ (αₗ (Φ.obj c₂) (Φ.obj c₃) d).hom),
      ← Category.assoc _ _ (Φ.obj c₁ ⊴ₗ (αₗ (Φ.obj c₂) (Φ.obj c₃) d).hom), ← h1]
    simp only [Category.assoc, associator_actionHom, Iso.inv_hom_id_assoc]
  leftUnitor_actionHom c₀ d := by
    dsimp only
    have hη' := congrArg (· ⊵ₗ d) (Functor.OplaxMonoidal.left_unitality_hom Φ c₀)
    simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, leftUnitor_actionHom,
      Category.assoc, Iso.inv_hom_id_assoc] at hη'
    simpa only [Category.assoc] using hη'.symm
  rightUnitor_actionHom c₀ d := by
    dsimp only
    have hη' := congrArg (· ⊵ₗ d) (Functor.OplaxMonoidal.right_unitality_hom Φ c₀)
    simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, rightUnitor_actionHom,
      Category.assoc, Iso.inv_hom_id_assoc] at hη'
    simpa only [actionHomRight_comp, Category.assoc] using hη'.symm

/-- Object action formula for `pullbackMonoidalLeftAction`. -/
@[simp] lemma pullbackMonoidalLeftAction_actionObj (Φ : C₀ ⥤ C) [Φ.Monoidal] (c₀ : C₀) (d : D) :
    let _ := pullbackMonoidalLeftAction (D := D) Φ; c₀ ⊙ₗ d = Φ.obj c₀ ⊙ₗ d := by intro _; rfl

/-- Left morphism action formula for `pullbackMonoidalLeftAction`. -/
@[simp] lemma pullbackMonoidalLeftAction_actionHomLeft (Φ : C₀ ⥤ C) [Φ.Monoidal]
    {c₀ c₁ : C₀} (f : c₀ ⟶ c₁) (d : D) :
    let _ := pullbackMonoidalLeftAction (D := D) Φ; f ⊵ₗ d = Φ.map f ⊵ₗ d := by intro _; rfl

/-- Right morphism action formula for `pullbackMonoidalLeftAction`. -/
@[simp] lemma pullbackMonoidalLeftAction_actionHomRight (Φ : C₀ ⥤ C) [Φ.Monoidal]
    (c₀ : C₀) {d₁ d₂ : D} (f : d₁ ⟶ d₂) :
    let _ := pullbackMonoidalLeftAction (D := D) Φ; c₀ ⊴ₗ f = Φ.obj c₀ ⊴ₗ f := by intro _; rfl

/-- Associator forward formula for `pullbackMonoidalLeftAction`. -/
@[simp] lemma pullbackMonoidalLeftAction_actionAssocIso_hom (Φ : C₀ ⥤ C) [Φ.Monoidal]
    (c₀ c₁ : C₀) (d : D) :
    let _ := pullbackMonoidalLeftAction (D := D) Φ
    (αₗ c₀ c₁ d).hom = δ Φ c₀ c₁ ⊵ₗ d ≫ (αₗ (Φ.obj c₀) (Φ.obj c₁) d).hom := by intro _; rfl

/-- Unitor forward formula for `pullbackMonoidalLeftAction`. -/
@[simp] lemma pullbackMonoidalLeftAction_actionUnitIso_hom (Φ : C₀ ⥤ C) [Φ.Monoidal] (d : D) :
    let _ := pullbackMonoidalLeftAction (D := D) Φ
    (MonoidalLeftAction.actionUnitIso (C := C₀) d).hom =
      η Φ ⊵ₗ d ≫ (MonoidalLeftAction.actionUnitIso (C := C) d).hom := by intro _; rfl

/-- Restrict a left-linear functor `F : D ⥤ D'` along a monoidal functor `Φ : C₀ ⥤ C`. -/
@[instance_reducible]
def pullbackLeftLinear {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
    (Φ : C₀ ⥤ C) [Φ.Monoidal] (F : D ⥤ D') [F.LeftLinear C] :
    let _ := pullbackMonoidalLeftAction (D := D) Φ
    let _ := pullbackMonoidalLeftAction (D := D') Φ
    F.LeftLinear C₀ :=
  let _ := pullbackMonoidalLeftAction (D := D) Φ
  let _ := pullbackMonoidalLeftAction (D := D') Φ
  leftLinearOfIso F
    (fun c₀ d ↦ μₗ F (Φ.obj c₀) d) (fun c₀ d ↦ δₗ F (Φ.obj c₀) d)
    (fun c₀ d ↦ μₗ_comp_δₗ F (Φ.obj c₀) d) (fun c₀ d ↦ δₗ_comp_μₗ F (Φ.obj c₀) d)
    (fun f d ↦ μₗ_naturality_left F (Φ.map f) d)
    (fun c₀ _ _ f ↦ μₗ_naturality_right F (Φ.obj c₀) f)
    (fun c₀ c₁ d ↦ by
      change μₗ F (Φ.obj (c₀ ⊗ c₁)) d ≫
          F.map (δ Φ c₀ c₁ ⊵ₗ d ≫ (αₗ (Φ.obj c₀) (Φ.obj c₁) d).hom) =
        (δ Φ c₀ c₁ ⊵ₗ F.obj d ≫ (αₗ (Φ.obj c₀) (Φ.obj c₁) (F.obj d)).hom) ≫
          Φ.obj c₀ ⊴ₗ μₗ F (Φ.obj c₁) d ≫ μₗ F (Φ.obj c₀) (Φ.obj c₁ ⊙ₗ d)
      rw [Functor.map_comp, ← μₗ_naturality_left_assoc, μₗ_associativity, Category.assoc])
    (fun d ↦ by
      change η Φ ⊵ₗ F.obj d ≫ (λₗ[C] (F.obj d)).hom =
        μₗ F (Φ.obj (𝟙_ C₀)) d ≫ F.map (η Φ ⊵ₗ d ≫ (λₗ[C] d).hom)
      rw [Functor.map_comp, ← μₗ_naturality_left_assoc, ← μₗ_unitality])

/-- A left-linear natural transformation remains left-linear under pullback along `Φ`. -/
lemma isLeftLinear_pullback {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
    (Φ : C₀ ⥤ C) [Φ.Monoidal] {F₁ F₂ : D ⥤ D'}
    [Functor.LeftLinear F₁ C] [Functor.LeftLinear F₂ C]
    (τ : F₁ ⟶ F₂) [NatTrans.IsLeftLinear τ C] :
    let _ := pullbackMonoidalLeftAction (D := D) Φ
    let _ := pullbackMonoidalLeftAction (D := D') Φ
    let _ := pullbackLeftLinear (D := D) (D' := D') Φ F₁
    let _ := pullbackLeftLinear (D := D) (D' := D') Φ F₂
    NatTrans.IsLeftLinear τ C₀ := by
  intro _ _ _ _; exact { μₗ_comp_app :=
    fun c₀ d ↦ NatTrans.IsLeftLinear.μₗ_comp_app τ (Φ.obj c₀) d }

/-- Any monoidal functor `Φ : Discrete M ⥤ ForgetEnrichment V C` induces a `Discrete M`-action
on `ForgetEnrichment V C` by pulling back `selfLeftAction`. -/
@[expose, instance_reducible]
noncomputable def enrichedPullbackMonoidalLeftAction
    (M : Type*) [Monoid M] (V : Type*) [Category* V] [MonoidalCategory V] [SymmetricCategory V]
    {C : Type*} [EnrichedCategory V C] [EnrichedMonoidalCategory V C]
    (Φ : Discrete M ⥤ ForgetEnrichment V C) [Φ.Monoidal] :
    MonoidalLeftAction (Discrete M) (ForgetEnrichment V C) :=
  pullbackMonoidalLeftAction (D := ForgetEnrichment V C) Φ
end PullbackAction

section EnrichedTensorProdCompat
open MonoidalCategory BraidedCategory SymmetricCategory Opposite
universe w v u
variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
variable {C : Type u} [EnrichedCategory V C] [EnrichedMonoidalCategory V C]
/-- `eTensorHom` post-composed with `F₁.map` and `F₂.map` factors through
`(F₁.tensorProd F₂).comp V EnrichedMonoidalCategory.tensorObj`. -/
lemma eTensorHom_enrichedTensorProd_comp
    (F₁ F₂ : EnrichedFunctor V C C) {X₁ Y₁ X₂ Y₂ : C} {A₁ A₂ : V}
    (u₁ : A₁ ⟶ (X₁ ⟶[V] Y₁)) (u₂ : A₂ ⟶ (X₂ ⟶[V] Y₂)) :
    eTensorHom V (u₁ ≫ F₁.map X₁ Y₁) (u₂ ≫ F₂.map X₂ Y₂) =
      (u₁ ⊗ₘ u₂) ≫
        ((F₁.tensorProd F₂).comp V (EnrichedMonoidalCategory.tensorObj (V := V))).map
          (X₁, X₂) (Y₁, Y₂) := by
  rw [eTensorHom_def, ← tensorHom_comp_tensorHom_assoc]; rfl

/-- Applying `ForgetEnrichment.homTo` to `F₁.forget.map f ⊙ₗₘ F₂.forget.map g`. -/
lemma selfAction_enrichedTensorProd_homTo
    (F₁ F₂ : EnrichedFunctor V C C) {X₁ Y₁ X₂ Y₂ : C}
    (f : ForgetEnrichment.of V X₁ ⟶ ForgetEnrichment.of V Y₁)
    (g : ForgetEnrichment.of V X₂ ⟶ ForgetEnrichment.of V Y₂) :
    ForgetEnrichment.homTo V (F₁.forget.map f ⊙ₗₘ F₂.forget.map g) =
      (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g) ≫
        ((F₁.tensorProd F₂).comp V (EnrichedMonoidalCategory.tensorObj (V := V))).map
          (X₁, X₂) (Y₁, Y₂) :=
  congrArg ((λ_ (𝟙_ V)).inv ≫ ·)
    (eTensorHom_enrichedTensorProd_comp F₁ F₂
      (ForgetEnrichment.homTo V f) (ForgetEnrichment.homTo V g))

/-- Compatibility between `selfLeftAction` on `ForgetEnrichment V C` and the enriched functor
tensor product `(F₁.tensorProd F₂).comp V EnrichedMonoidalCategory.tensorObj`. -/
theorem selfAction_enrichedTensorProd_compat
    (F₁ F₂ : EnrichedFunctor V C C) {X₁ Y₁ X₂ Y₂ : C}
    (f : ForgetEnrichment.of V X₁ ⟶ ForgetEnrichment.of V Y₁)
    (g : ForgetEnrichment.of V X₂ ⟶ ForgetEnrichment.of V Y₂) :
    ((F₁.tensorProd F₂).comp V (EnrichedMonoidalCategory.tensorObj (V := V))).forget.map
        (ForgetEnrichment.homOf V (C := C × C) (X := (X₁, X₂)) (Y := (Y₁, Y₂))
          ((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g))) =
      F₁.forget.map f ⊙ₗₘ F₂.forget.map g := by
  have h := selfAction_enrichedTensorProd_homTo F₁ F₂ f g
  apply congrArg (ForgetEnrichment.homOf V)
  change ((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g)) ≫
      ((F₁.tensorProd F₂).comp V (EnrichedMonoidalCategory.tensorObj (V := V))).map
        (X₁, X₂) (Y₁, Y₂) = ForgetEnrichment.homTo V (F₁.forget.map f ⊙ₗₘ F₂.forget.map g)
  rw [Category.assoc, h]

/-- Enriched coyoneda compatibility with `selfAction_enrichedTensorProd_compat`. -/
lemma eCoyoneda_selfAction_enrichedTensorProd
    (F₁ F₂ : EnrichedFunctor V C C) (A : ForgetEnrichment V C) {X₁ Y₁ X₂ Y₂ : C}
    (f : ForgetEnrichment.of V X₁ ⟶ ForgetEnrichment.of V Y₁)
    (g : ForgetEnrichment.of V X₂ ⟶ ForgetEnrichment.of V Y₂) :
    (eCoyoneda V A).map
        (((F₁.tensorProd F₂).comp V (EnrichedMonoidalCategory.tensorObj (V := V))).forget.map
          (ForgetEnrichment.homOf V (C := C × C) (X := (X₁, X₂)) (Y := (Y₁, Y₂))
            ((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g)))) =
      (eCoyoneda V A).map (F₁.forget.map f ⊙ₗₘ F₂.forget.map g) :=
  congrArg (eCoyoneda V A).map (selfAction_enrichedTensorProd_compat F₁ F₂ f g)

/-- Enriched hom-bifunctor compatibility with `selfAction_enrichedTensorProd_compat`. -/
lemma eHomFunctor_selfAction_enrichedTensorProd
    (F₁ F₂ : EnrichedFunctor V C C) {X₁ Y₁ X₂ Y₂ : C}
    (f : ForgetEnrichment.of V X₁ ⟶ ForgetEnrichment.of V Y₁)
    (g : ForgetEnrichment.of V X₂ ⟶ ForgetEnrichment.of V Y₂) (B : ForgetEnrichment V C) :
    ((eHomFunctor V (ForgetEnrichment V C)).map
        (((F₁.tensorProd F₂).comp V (EnrichedMonoidalCategory.tensorObj (V := V))).forget.map
          (ForgetEnrichment.homOf V (C := C × C) (X := (X₁, X₂)) (Y := (Y₁, Y₂))
            ((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g)))).op).app
        B =
      ((eHomFunctor V (ForgetEnrichment V C)).map
        (F₁.forget.map f ⊙ₗₘ F₂.forget.map g).op).app B := by
  rw [selfAction_enrichedTensorProd_compat]; rfl

/-- Tensor product of graded natural transformations in `enrichedNatTransYoneda`, composed with
`EnrichedMonoidalCategory.tensorObj`. -/
def enrichedNatTransYonedaTensorProd
    {F₁ G₁ F₂ G₂ : EnrichedFunctor V C C} {A₁ A₂ : V}
    (σ₁ : (enrichedNatTransYoneda F₁ G₁).obj (op A₁))
    (σ₂ : (enrichedNatTransYoneda F₂ G₂).obj (op A₂)) :
    (enrichedNatTransYoneda
      ((F₁.tensorProd F₂).comp V (EnrichedMonoidalCategory.tensorObj (V := V)))
      ((G₁.tensorProd G₂).comp V (EnrichedMonoidalCategory.tensorObj (V := V)))).obj
      (op (A₁ ⊗ A₂)) where
  app X := eTensorHom V (σ₁.app X.1) (σ₂.app X.2)
  naturality X Y := by
    let T := EnrichedMonoidalCategory.tensorObj (V := V) (C := C)
    let H₁ := X.1 ⟶[V] Y.1; let H₂ := X.2 ⟶[V] Y.2
    let s₁X : A₁ ⟶ (F₁.obj X.1 ⟶[V] G₁.obj X.1) := σ₁.app X.1
    let s₁Y : A₁ ⟶ (F₁.obj Y.1 ⟶[V] G₁.obj Y.1) := σ₁.app Y.1
    let s₂X : A₂ ⟶ (F₂.obj X.2 ⟶[V] G₂.obj X.2) := σ₂.app X.2
    let s₂Y : A₂ ⟶ (F₂.obj Y.2 ⟶[V] G₂.obj Y.2) := σ₂.app Y.2
    change (β_ (A₁ ⊗ A₂) (H₁ ⊗ H₂)).hom ≫
        (((F₁.map X.1 Y.1 ⊗ₘ F₂.map X.2 Y.2) ≫ T.map (F₁.obj X.1, F₂.obj X.2)
            (F₁.obj Y.1, F₂.obj Y.2)) ⊗ₘ
          ((s₁Y ⊗ₘ s₂Y) ≫ T.map (F₁.obj Y.1, F₂.obj Y.2) (G₁.obj Y.1, G₂.obj Y.2))) ≫
        eComp V (T.obj (F₁.obj X.1, F₂.obj X.2)) (T.obj (F₁.obj Y.1, F₂.obj Y.2))
          (T.obj (G₁.obj Y.1, G₂.obj Y.2)) =
      (((s₁X ⊗ₘ s₂X) ≫ T.map (F₁.obj X.1, F₂.obj X.2) (G₁.obj X.1, G₂.obj X.2)) ⊗ₘ
        ((G₁.map X.1 Y.1 ⊗ₘ G₂.map X.2 Y.2) ≫ T.map (G₁.obj X.1, G₂.obj X.2)
          (G₁.obj Y.1, G₂.obj Y.2))) ≫
      eComp V (T.obj (F₁.obj X.1, F₂.obj X.2)) (T.obj (G₁.obj X.1, G₂.obj X.2))
        (T.obj (G₁.obj Y.1, G₂.obj Y.2))
    have hcomp := T.map_comp (F₁.obj X.1, F₂.obj X.2) (F₁.obj Y.1, F₂.obj Y.2)
      (G₁.obj Y.1, G₂.obj Y.2)
    have hcomp' := T.map_comp (F₁.obj X.1, F₂.obj X.2) (G₁.obj X.1, G₂.obj X.2)
      (G₁.obj Y.1, G₂.obj Y.2)
    rw [TauCeti.eComp_tensor_eq] at hcomp hcomp'
    rw [← tensorHom_comp_tensorHom_assoc, ← hcomp, ← tensorHom_comp_tensorHom_assoc, ← hcomp']
    have hnat1 : (β_ A₁ H₁).hom ≫ (F₁.map X.1 Y.1 ⊗ₘ s₁Y) ≫
        eComp V (F₁.obj X.1) (F₁.obj Y.1) (G₁.obj Y.1) =
      (s₁X ⊗ₘ G₁.map X.1 Y.1) ≫ eComp V (F₁.obj X.1) (G₁.obj X.1) (G₁.obj Y.1) :=
      σ₁.naturality X.1 Y.1
    have hnat2 : (β_ A₂ H₂).hom ≫ (F₂.map X.2 Y.2 ⊗ₘ s₂Y) ≫
        eComp V (F₂.obj X.2) (F₂.obj Y.2) (G₂.obj Y.2) =
      (s₂X ⊗ₘ G₂.map X.2 Y.2) ≫ eComp V (F₂.obj X.2) (G₂.obj X.2) (G₂.obj Y.2) :=
      σ₂.naturality X.2 Y.2
    have hswap : (β_ (A₁ ⊗ A₂) (H₁ ⊗ H₂)).hom ≫ tensorμ H₁ H₂ A₁ A₂ =
        tensorμ A₁ A₂ H₁ H₂ ≫ ((β_ A₁ H₁).hom ⊗ₘ (β_ A₂ H₂).hom) := by
      simp only [tensorμ, braiding_tensor_left_hom, braiding_tensor_right_hom, tensorHom_def,
        SymmetricCategory.braiding_swap_eq_inv_braiding H₂ A₁, Category.assoc]
      monoidal
      simp only [Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
        id_whiskerRight, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc,
        ← comp_whiskerRight_assoc, whiskerLeft_id]
    have hmid : (β_ (A₁ ⊗ A₂) (H₁ ⊗ H₂)).hom ≫
          ((F₁.map X.1 Y.1 ⊗ₘ F₂.map X.2 Y.2) ⊗ₘ (s₁Y ⊗ₘ s₂Y)) ≫
          tensorμ _ _ _ _ ≫ (eComp V (F₁.obj X.1) (F₁.obj Y.1) (G₁.obj Y.1) ⊗ₘ
            eComp V (F₂.obj X.2) (F₂.obj Y.2) (G₂.obj Y.2)) =
        ((s₁X ⊗ₘ s₂X) ⊗ₘ (G₁.map X.1 Y.1 ⊗ₘ G₂.map X.2 Y.2)) ≫
          tensorμ _ _ _ _ ≫ (eComp V (F₁.obj X.1) (G₁.obj X.1) (G₁.obj Y.1) ⊗ₘ
            eComp V (F₂.obj X.2) (G₂.obj X.2) (G₂.obj Y.2)) := by
      rw [tensorμ_natural_assoc, tensorμ_natural_assoc, ← Category.assoc _ (tensorμ _ _ _ _),
        hswap, Category.assoc]
      congr 1
      rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp only [Category.assoc, hnat1, hnat2]
    have hfinal := hmid =≫ T.map (F₁.obj X.1, F₂.obj X.2) (G₁.obj Y.1, G₂.obj Y.2)
    simp only [Category.assoc] at hfinal ⊢; exact hfinal

/-- Naturality of `enrichedNatTransYonedaTensorProd` in `Vᵒᵖ`. -/
lemma enrichedNatTransYonedaTensorProd_map
    {F₁ G₁ F₂ G₂ : EnrichedFunctor V C C} {A₁ B₁ A₂ B₂ : V}
    (u₁ : B₁ ⟶ A₁) (u₂ : B₂ ⟶ A₂)
    (σ₁ : (enrichedNatTransYoneda F₁ G₁).obj (op A₁))
    (σ₂ : (enrichedNatTransYoneda F₂ G₂).obj (op A₂)) :
    enrichedNatTransYonedaTensorProd
        ((enrichedNatTransYoneda F₁ G₁).map u₁.op σ₁)
        ((enrichedNatTransYoneda F₂ G₂).map u₂.op σ₂) =
      (enrichedNatTransYoneda
        ((F₁.tensorProd F₂).comp V (EnrichedMonoidalCategory.tensorObj (V := V)))
        ((G₁.tensorProd G₂).comp V (EnrichedMonoidalCategory.tensorObj (V := V)))).map
        (u₁ ⊗ₘ u₂).op (enrichedNatTransYonedaTensorProd σ₁ σ₂) := by
  apply GradedNatTrans.ext; funext X; exact eTensorHom_comp V u₁ (σ₁.app X.1) u₂ (σ₂.app X.2)
end EnrichedTensorProdCompat

/-! ### Section 3: Left-Linearity of Enriched `constLeft` and `constRight` Endofunctors -/

section EnrichedConstLinear
open MonoidalCategory BraidedCategory SymmetricCategory
universe w v u
variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
variable {C : Type u} [EnrichedCategory V C]

section MonoidalConst
variable [EnrichedMonoidalCategory V C]
private lemma enrichedConstLeft_forget_map_eq (I : C) {X Y : ForgetEnrichment V C} (f : X ⟶ Y) :
    (EnrichedFunctor.leftUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget.map
        f = ForgetEnrichment.of V I ◁ f := by
  apply congrArg (ForgetEnrichment.homOf V)
  change ForgetEnrichment.homTo V f ≫
      ((λ_ (ForgetEnrichment.to V X ⟶[V] ForgetEnrichment.to V Y)).inv ≫
        (eId V I ▷ (ForgetEnrichment.to V X ⟶[V] ForgetEnrichment.to V Y))) ≫
      (EnrichedMonoidalCategory.tensorObj (V := V)).map
        (I, ForgetEnrichment.to V X) (I, ForgetEnrichment.to V Y) =
    (λ_ (𝟙_ V)).inv ≫
      (ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V I)) ⊗ₘ ForgetEnrichment.homTo V f) ≫
      (EnrichedMonoidalCategory.tensorObj (V := V)).map
        (I, ForgetEnrichment.to V X) (I, ForgetEnrichment.to V Y)
  rw [ForgetEnrichment.homTo_id]; simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, ← Category.assoc ((𝟙_ V) ◁ ForgetEnrichment.homTo V f)]
  congr 2; rw [tensorHom_def']; rfl

private lemma enrichedConstRight_forget_map_eq (I : C) {X Y : ForgetEnrichment V C} (f : X ⟶ Y) :
    (EnrichedFunctor.rightUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget.map
        f = f ▷ ForgetEnrichment.of V I := by
  apply congrArg (ForgetEnrichment.homOf V)
  change ForgetEnrichment.homTo V f ≫
      ((ρ_ (ForgetEnrichment.to V X ⟶[V] ForgetEnrichment.to V Y)).inv ≫
        ((ForgetEnrichment.to V X ⟶[V] ForgetEnrichment.to V Y) ◁ eId V I)) ≫
      (EnrichedMonoidalCategory.tensorObj (V := V)).map
        (ForgetEnrichment.to V X, I) (ForgetEnrichment.to V Y, I) =
    (λ_ (𝟙_ V)).inv ≫
      (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V I))) ≫
      (EnrichedMonoidalCategory.tensorObj (V := V)).map
        (ForgetEnrichment.to V X, I) (ForgetEnrichment.to V Y, I)
  rw [ForgetEnrichment.homTo_id]; simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, unitors_inv_equal,
    ← Category.assoc (ForgetEnrichment.homTo V f ▷ 𝟙_ V)]
  congr 2; rw [← tensorHom_def]; rfl

/-- Natural isomorphism identifying `((constLeft V I).comp V tensorObj).forget` with
`MonoidalLeftAction.actionLeft (ForgetEnrichment V C) (ForgetEnrichment.of V I)`. -/
noncomputable def enrichedConstLeftForgetIsoActionLeft (I : C) :
    ((EnrichedFunctor.constLeft V I).comp V
        (EnrichedMonoidalCategory.tensorObj (V := V))).forget ≅
      MonoidalLeftAction.actionLeft (ForgetEnrichment V C) (ForgetEnrichment.of V I) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    change (EnrichedFunctor.leftUnitorObj V _ I).forget.map f ≫ 𝟙 _ =
      𝟙 _ ≫ (ForgetEnrichment.of V I ◁ f)
    rw [Category.comp_id, Category.id_comp, enrichedConstLeft_forget_map_eq])

/-- Forward component of `enrichedConstLeftForgetIsoActionLeft`. -/
@[simp] lemma enrichedConstLeftForgetIsoActionLeft_hom_app (I : C) (X : ForgetEnrichment V C) :
    (enrichedConstLeftForgetIsoActionLeft V I).hom.app X = 𝟙 (ForgetEnrichment.of V I ⊗ X) := by
  dsimp only [enrichedConstLeftForgetIsoActionLeft, NatIso.ofComponents, Iso.refl]; rfl

/-- Natural isomorphism identifying `((constRight V I).comp V tensorObj).forget` with
`tensorRight (ForgetEnrichment.of V I)`. -/
noncomputable def enrichedConstRightForgetIsoTensorRight (I : C) :
    ((EnrichedFunctor.constRight V I).comp V
        (EnrichedMonoidalCategory.tensorObj (V := V))).forget ≅
      tensorRight (ForgetEnrichment.of V I) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    change (EnrichedFunctor.rightUnitorObj V _ I).forget.map f ≫ 𝟙 _ =
      𝟙 _ ≫ (f ▷ ForgetEnrichment.of V I)
    rw [Category.comp_id, Category.id_comp, enrichedConstRight_forget_map_eq])

/-- Forward component of `enrichedConstRightForgetIsoTensorRight`. -/
@[simp] lemma enrichedConstRightForgetIsoTensorRight_hom_app (I : C) (X : ForgetEnrichment V C) :
    (enrichedConstRightForgetIsoTensorRight V I).hom.app X =
      𝟙 (X ⊗ ForgetEnrichment.of V I) := by
  dsimp only [enrichedConstRightForgetIsoTensorRight, NatIso.ofComponents, Iso.refl]; rfl

/-- Left-linear structure on `((constRight V I).comp V tensorObj).forget` with lax lineator
`μₗ A X = (α_ A X (of V I)).inv` and oplax lineator `δₗ A X = (α_ A X (of V I)).hom`. -/
@[instance_reducible]
noncomputable def enrichedConstRightLeftLinear (I : C) :
    (((EnrichedFunctor.constRight V I).comp V
        (EnrichedMonoidalCategory.tensorObj (V := V))).forget).LeftLinear
      (ForgetEnrichment V C) :=
  leftLinearOfIso
    (EnrichedFunctor.rightUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget
    (fun A X ↦ (α_ A X (ForgetEnrichment.of V I)).inv)
    (fun A X ↦ (α_ A X (ForgetEnrichment.of V I)).hom)
    (fun A X ↦ (α_ A X (ForgetEnrichment.of V I)).inv_hom_id)
    (fun A X ↦ (α_ A X (ForgetEnrichment.of V I)).hom_inv_id)
    (fun f X ↦ by
      rw [enrichedConstRight_forget_map_eq]
      exact associator_inv_naturality_left f X (ForgetEnrichment.of V I))
    (fun A _ _ f ↦ by
      rw [enrichedConstRight_forget_map_eq, enrichedConstRight_forget_map_eq]
      exact associator_inv_naturality_middle A f (ForgetEnrichment.of V I))
    (fun A B X ↦ by
      rw [enrichedConstRight_forget_map_eq]
      change (α_ (A ⊗ B) X _).inv ≫ ((α_ A B X).hom ▷ _) =
        (α_ A B _).hom ≫ (A ◁ (α_ B X _).inv) ≫ (α_ A (B ⊗ X) _).inv
      monoidal)
    (fun X ↦ by
      rw [enrichedConstRight_forget_map_eq]
      change (λ_ (X ⊗ _)).hom = (α_ (𝟙_ _) X _).inv ≫ ((λ_ X).hom ▷ _)
      monoidal)

/-- Lax lineator formula for `enrichedConstRightLeftLinear`. -/
@[simp] lemma enrichedConstRightLeftLinear_μₗ (I : C) (A X : ForgetEnrichment V C) :
    let _ := enrichedConstRightLeftLinear V I
    μₗ (EnrichedFunctor.rightUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget
        A X = (α_ A X (ForgetEnrichment.of V I)).inv := by intro _; exact rfl

/-- Oplax lineator formula for `enrichedConstRightLeftLinear`. -/
@[simp] lemma enrichedConstRightLeftLinear_δₗ (I : C) (A X : ForgetEnrichment V C) :
    let _ := enrichedConstRightLeftLinear V I
    δₗ (EnrichedFunctor.rightUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget
        A X = (α_ A X (ForgetEnrichment.of V I)).hom := by intro _; exact rfl

/-- Natural transformation between `constRight` endofunctors induced by `f : of V I ⟶ of V J`. -/
noncomputable def enrichedConstRightMap {I J : C}
    (f : ForgetEnrichment.of V I ⟶ ForgetEnrichment.of V J) :
    (EnrichedFunctor.rightUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget ⟶
      (EnrichedFunctor.rightUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) J).forget
    where
  app X := X ◁ f
  naturality _ _ g := by
    rw [enrichedConstRight_forget_map_eq, enrichedConstRight_forget_map_eq]
    exact (whisker_exchange g f).symm

/-- Component formula for `enrichedConstRightMap`. -/
@[simp] lemma enrichedConstRightMap_app {I J : C}
    (f : ForgetEnrichment.of V I ⟶ ForgetEnrichment.of V J) (X : ForgetEnrichment V C) :
    (enrichedConstRightMap V f).app X = X ◁ f := by dsimp only [enrichedConstRightMap]

/-- `enrichedConstRightMap` preserves identities. -/
@[simp] lemma enrichedConstRightMap_id (I : C) :
    enrichedConstRightMap V (𝟙 (ForgetEnrichment.of V I)) = 𝟙 _ := by
  ext X; exact whiskerLeft_id X (ForgetEnrichment.of V I)

/-- `enrichedConstRightMap` preserves composition. -/
@[simp] lemma enrichedConstRightMap_comp {I J K : C}
    (f : ForgetEnrichment.of V I ⟶ ForgetEnrichment.of V J)
    (g : ForgetEnrichment.of V J ⟶ ForgetEnrichment.of V K) :
    enrichedConstRightMap V (f ≫ g) =
      enrichedConstRightMap V f ≫ enrichedConstRightMap V g := by
  ext X; exact whiskerLeft_comp X f g

/-- `enrichedConstRightMap V f` is left-linear. -/
lemma isLeftLinear_enrichedConstRightMap {I J : C}
    (f : ForgetEnrichment.of V I ⟶ ForgetEnrichment.of V J) :
    let _ := enrichedConstRightLeftLinear V I; let _ := enrichedConstRightLeftLinear V J
    NatTrans.IsLeftLinear (enrichedConstRightMap V f) (ForgetEnrichment V C) := by
  intro _ _; refine { μₗ_comp_app := fun A X ↦ ?_ }
  rw [enrichedConstRightLeftLinear_μₗ, enrichedConstRightLeftLinear_μₗ,
    enrichedConstRightMap_app, enrichedConstRightMap_app]
  exact (associator_inv_naturality_right A X f).symm

/-- Natural transformation between `constLeft` endofunctors induced by `f : of V I ⟶ of V J`. -/
noncomputable def enrichedConstLeftMap {I J : C}
    (f : ForgetEnrichment.of V I ⟶ ForgetEnrichment.of V J) :
    (EnrichedFunctor.leftUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget ⟶
      (EnrichedFunctor.leftUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) J).forget
    where
  app X := f ▷ X
  naturality _ _ g := by
    rw [enrichedConstLeft_forget_map_eq, enrichedConstLeft_forget_map_eq]
    exact whisker_exchange f g

/-- Component formula for `enrichedConstLeftMap`. -/
@[simp] lemma enrichedConstLeftMap_app {I J : C}
    (f : ForgetEnrichment.of V I ⟶ ForgetEnrichment.of V J) (X : ForgetEnrichment V C) :
    (enrichedConstLeftMap V f).app X = f ▷ X := by dsimp only [enrichedConstLeftMap]

variable (C) in
/-- Natural isomorphism identifying `constRight` at `tensorUnit` with `𝟭 (ForgetEnrichment V C)`. -/
noncomputable def enrichedConstRightUnitIso :
    (EnrichedFunctor.rightUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V))
        (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))).forget ≅
      𝟭 (ForgetEnrichment V C) :=
  NatIso.ofComponents (fun X ↦ ρ_ X) (fun f ↦ by
    rw [enrichedConstRight_forget_map_eq]; exact rightUnitor_naturality f)

variable (C) in
/-- `enrichedConstRightUnitIso` is left-linear. -/
lemma isLeftLinear_enrichedConstRightUnitIso :
    let _ := enrichedConstRightLeftLinear V (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))
    NatTrans.IsLeftLinear (enrichedConstRightUnitIso V C).hom (ForgetEnrichment V C) := by
  intro _; refine { μₗ_comp_app := fun A X ↦ ?_ }
  rw [enrichedConstRightLeftLinear_μₗ]
  change (α_ A X (𝟙_ (ForgetEnrichment V C))).inv ≫ (ρ_ (A ⊗ X)).hom = (A ◁ (ρ_ X).hom) ≫ 𝟙 _
  monoidal

variable (C) in
/-- Natural isomorphism identifying `constLeft` at `tensorUnit` with `𝟭 (ForgetEnrichment V C)`. -/
noncomputable def enrichedConstLeftUnitIso :
    (EnrichedFunctor.leftUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V))
        (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))).forget ≅
      𝟭 (ForgetEnrichment V C) :=
  NatIso.ofComponents (fun X ↦ λ_ X) (fun f ↦ by
    rw [enrichedConstLeft_forget_map_eq]; exact leftUnitor_naturality f)

/-- Restrict `enrichedConstRightLeftLinear` along `Φ : Discrete M ⥤ ForgetEnrichment V C`. -/
@[instance_reducible]
noncomputable def enrichedConstRightPullbackLeftLinear {M : Type*} [Monoid M]
    (Φ : Discrete M ⥤ ForgetEnrichment V C) [Φ.Monoidal] (I : C) :
    let _ := enrichedPullbackMonoidalLeftAction M V Φ
    (EnrichedFunctor.rightUnitorObj V
      (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget.LeftLinear (Discrete M) :=
  let _ := enrichedConstRightLeftLinear V I
  pullbackLeftLinear (D := ForgetEnrichment V C) (D' := ForgetEnrichment V C) Φ
    (EnrichedFunctor.rightUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget

private lemma isLeftLinear_enrichedConstRightMap_pullback {M : Type*} [Monoid M]
    (Φ : Discrete M ⥤ ForgetEnrichment V C) [Φ.Monoidal]
    {I J : C} (f : ForgetEnrichment.of V I ⟶ ForgetEnrichment.of V J) :
    let _ := enrichedPullbackMonoidalLeftAction M V Φ
    let _ := enrichedConstRightPullbackLeftLinear V Φ I
    let _ := enrichedConstRightPullbackLeftLinear V Φ J
    NatTrans.IsLeftLinear (enrichedConstRightMap V f) (Discrete M) := by
  intro _ _ _
  let _ := enrichedConstRightLeftLinear V I; let _ := enrichedConstRightLeftLinear V J
  have _ := isLeftLinear_enrichedConstRightMap V f
  exact isLeftLinear_pullback (D := ForgetEnrichment V C) (D' := ForgetEnrichment V C) Φ
    (enrichedConstRightMap V f)

/-- Every `f : of V I ⟶ of V J` induces a `Modification` via `modificationEquiv`. -/
noncomputable def enrichedConstRightModification {M : Type u} [Monoid M]
    (Φ : Discrete M ⥤ ForgetEnrichment V C) [Φ.Monoidal]
    {I J : C} (f : ForgetEnrichment.of V I ⟶ ForgetEnrichment.of V J) :
    let _ := enrichedPullbackMonoidalLeftAction M V Φ
    let _ := enrichedConstRightPullbackLeftLinear V Φ I
    let _ := enrichedConstRightPullbackLeftLinear V Φ J
    Pseudofunctor.StrongTrans.Modification
      (strongTrans M (EnrichedFunctor.rightUnitorObj V
        (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget)
      (strongTrans M (EnrichedFunctor.rightUnitorObj V
        (EnrichedMonoidalCategory.tensorObj (V := V)) J).forget) :=
  let _ := enrichedPullbackMonoidalLeftAction M V Φ
  let _ := enrichedConstRightPullbackLeftLinear V Φ I
  let _ := enrichedConstRightPullbackLeftLinear V Φ J
  modificationEquiv M _ _
    ⟨enrichedConstRightMap V f, isLeftLinear_enrichedConstRightMap_pullback V Φ f⟩

/-- `enrichedConstRightModification` preserves identities. -/
lemma enrichedConstRightModification_id {M : Type u} [Monoid M]
    (Φ : Discrete M ⥤ ForgetEnrichment V C) [Φ.Monoidal] (I : C) :
    let _ := enrichedPullbackMonoidalLeftAction M V Φ
    let _ := enrichedConstRightPullbackLeftLinear V Φ I
    enrichedConstRightModification V Φ (𝟙 (ForgetEnrichment.of V I)) =
      Pseudofunctor.StrongTrans.Modification.id
        (strongTrans M (EnrichedFunctor.rightUnitorObj V
          (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget) := by
  intro _ _; apply Pseudofunctor.StrongTrans.Modification.ext; funext a; apply Cat.Hom₂.ext
  dsimp only [enrichedConstRightModification]
  rw [modificationEquiv_apply, modification_app_toNatTrans]; exact enrichedConstRightMap_id V I

/-- `enrichedConstRightModification` preserves composition. -/
lemma enrichedConstRightModification_comp {M : Type u} [Monoid M]
    (Φ : Discrete M ⥤ ForgetEnrichment V C) [Φ.Monoidal] {I J K : C}
    (f : ForgetEnrichment.of V I ⟶ ForgetEnrichment.of V J)
    (g : ForgetEnrichment.of V J ⟶ ForgetEnrichment.of V K) :
    let _ := enrichedPullbackMonoidalLeftAction M V Φ
    let _ := enrichedConstRightPullbackLeftLinear V Φ I
    let _ := enrichedConstRightPullbackLeftLinear V Φ J
    let _ := enrichedConstRightPullbackLeftLinear V Φ K
    enrichedConstRightModification V Φ (f ≫ g) =
      (enrichedConstRightModification V Φ f).vcomp (enrichedConstRightModification V Φ g) := by
  intro _ _ _ _
  have _ := isLeftLinear_enrichedConstRightMap_pullback V Φ (f ≫ g)
  have _ := isLeftLinear_enrichedConstRightMap_pullback V Φ f
  have _ := isLeftLinear_enrichedConstRightMap_pullback V Φ g
  apply Pseudofunctor.StrongTrans.Modification.ext; funext a; apply Cat.Hom₂.ext
  dsimp only [enrichedConstRightModification]
  rw [modificationEquiv_apply, modificationEquiv_apply, modificationEquiv_apply]
  change ((modification M (enrichedConstRightMap V (f ≫ g))).app a).toNatTrans =
    ((modification M (enrichedConstRightMap V f)).app a).toNatTrans ≫
      ((modification M (enrichedConstRightMap V g)).app a).toNatTrans
  rw [modification_app_toNatTrans, modification_app_toNatTrans, modification_app_toNatTrans,
    enrichedConstRightMap_comp]; rfl
end MonoidalConst

section SymmetricConst
variable [EnrichedSymmetricMonoidalCategory V C]
private lemma constLeft_μₗ_assoc (I : C) (A B X : ForgetEnrichment V C) :
    let oI := ForgetEnrichment.of V I
    ((α_ (A ⊗ B) oI X).inv ≫ ((β_ (A ⊗ B) oI).hom ▷ X) ≫ (α_ oI (A ⊗ B) X).hom) ≫
      (oI ◁ (α_ A B X).hom) =
    (α_ A B (oI ⊗ X)).hom ≫
      (A ◁ ((α_ B oI X).inv ≫ ((β_ B oI).hom ▷ X) ≫ (α_ oI B X).hom)) ≫
      (α_ A oI (B ⊗ X)).inv ≫ ((β_ A oI).hom ▷ (B ⊗ X)) ≫ (α_ oI A (B ⊗ X)).hom := by
  intro oI; rw [braiding_tensor_left_hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  have h1 : (α_ A B (oI ⊗ X)).hom ≫ (A ◁ (α_ B oI X).inv) =
    (α_ (A ⊗ B) oI X).inv ≫ ((α_ A B oI).hom ▷ X) ≫ (α_ A (B ⊗ oI) X).hom := by monoidal
  have h2 := (associator_naturality_middle A (β_ B oI).hom X).symm
  have h3 : (α_ A (oI ⊗ B) X).hom ≫ (A ◁ (α_ oI B X).hom) ≫ (α_ A oI (B ⊗ X)).inv =
    ((α_ A oI B).inv ▷ X) ≫ (α_ (A ⊗ oI) B X).hom := by monoidal
  have h4 := (associator_naturality_left (β_ A oI).hom B X).symm
  have h5 : (α_ (oI ⊗ A) B X).hom ≫ (α_ oI A (B ⊗ X)).hom =
    ((α_ oI A B).hom ▷ X) ≫ (α_ oI (A ⊗ B) X).hom ≫ (oI ◁ (α_ A B X).hom) := by monoidal
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5]

/-- Left-linear structure on `((constLeft V I).comp V tensorObj).forget` in a symmetric
enriched monoidal category. -/
@[instance_reducible]
noncomputable def enrichedConstLeftLeftLinear (I : C) :
    (((EnrichedFunctor.constLeft V I).comp V
        (EnrichedMonoidalCategory.tensorObj (V := V))).forget).LeftLinear
      (ForgetEnrichment V C) :=
  let oI := ForgetEnrichment.of V I
  leftLinearOfIso
    (EnrichedFunctor.leftUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget
    (fun A X ↦ (α_ A oI X).inv ≫ ((β_ A oI).hom ▷ X) ≫ (α_ oI A X).hom)
    (fun A X ↦ (α_ oI A X).inv ≫ ((β_ oI A).hom ▷ X) ≫ (α_ A oI X).hom)
    (fun A X ↦ by
      change ((α_ A oI X).inv ≫ ((β_ A oI).hom ▷ X) ≫ (α_ oI A X).hom) ≫
          ((α_ oI A X).inv ≫ ((β_ oI A).hom ▷ X) ≫ (α_ A oI X).hom) = 𝟙 (A ⊗ oI ⊗ X)
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, Iso.inv_hom_id])
    (fun A X ↦ by
      change ((α_ oI A X).inv ≫ ((β_ oI A).hom ▷ X) ≫ (α_ A oI X).hom) ≫
          ((α_ A oI X).inv ≫ ((β_ A oI).hom ▷ X) ≫ (α_ oI A X).hom) = 𝟙 (oI ⊗ A ⊗ X)
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, Iso.inv_hom_id])
    (fun {A B} f X ↦ by
      rw [enrichedConstLeft_forget_map_eq]
      change (f ▷ (oI ⊗ X)) ≫ ((α_ B oI X).inv ≫ ((β_ B oI).hom ▷ X) ≫ (α_ oI B X).hom) =
        ((α_ A oI X).inv ≫ ((β_ A oI).hom ▷ X) ≫ (α_ oI A X).hom) ≫ (oI ◁ (f ▷ X))
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
        braiding_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle]
      simp only [Category.assoc])
    (fun A {X Y} f ↦ by
      rw [enrichedConstLeft_forget_map_eq, enrichedConstLeft_forget_map_eq]
      change (A ◁ (oI ◁ f)) ≫ ((α_ A oI Y).inv ≫ ((β_ A oI).hom ▷ Y) ≫ (α_ oI A Y).hom) =
        ((α_ A oI X).inv ≫ ((β_ A oI).hom ▷ X) ≫ (α_ oI A X).hom) ≫ (oI ◁ (A ◁ f))
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right]; simp only [Category.assoc])
    (fun A B X ↦ by rw [enrichedConstLeft_forget_map_eq]; exact constLeft_μₗ_assoc V I A B X)
    (fun X ↦ by
      rw [enrichedConstLeft_forget_map_eq]
      change (λ_ (oI ⊗ X)).hom =
        ((α_ (𝟙_ _) oI X).inv ≫ ((β_ (𝟙_ _) oI).hom ▷ X) ≫ (α_ oI (𝟙_ _) X).hom) ≫ (oI ◁ (λ_ X).hom)
      rw [braiding_tensorUnit_left]; monoidal)

/-- Lax lineator formula for `enrichedConstLeftLeftLinear`. -/
@[simp] lemma enrichedConstLeftLeftLinear_μₗ (I : C) (A X : ForgetEnrichment V C) :
    let _ := enrichedConstLeftLeftLinear V I
    μₗ (EnrichedFunctor.leftUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget
        A X =
      (α_ A (ForgetEnrichment.of V I) X).inv ≫
        ((β_ A (ForgetEnrichment.of V I)).hom ▷ X) ≫ (α_ (ForgetEnrichment.of V I) A X).hom := by
  intro _; exact rfl

/-- Oplax lineator formula for `enrichedConstLeftLeftLinear`. -/
@[simp] lemma enrichedConstLeftLeftLinear_δₗ (I : C) (A X : ForgetEnrichment V C) :
    let _ := enrichedConstLeftLeftLinear V I
    δₗ (EnrichedFunctor.leftUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget
        A X =
      (α_ (ForgetEnrichment.of V I) A X).inv ≫
        ((β_ (ForgetEnrichment.of V I) A).hom ▷ X) ≫ (α_ A (ForgetEnrichment.of V I) X).hom := by
  intro _; exact rfl

/-- `enrichedConstLeftMap V f` is left-linear. -/
lemma isLeftLinear_enrichedConstLeftMap {I J : C}
    (f : ForgetEnrichment.of V I ⟶ ForgetEnrichment.of V J) :
    let _ := enrichedConstLeftLeftLinear V I; let _ := enrichedConstLeftLeftLinear V J
    NatTrans.IsLeftLinear (enrichedConstLeftMap V f) (ForgetEnrichment V C) := by
  intro _ _; refine { μₗ_comp_app := fun A X ↦ ?_ }
  rw [enrichedConstLeftLeftLinear_μₗ, enrichedConstLeftLeftLinear_μₗ,
    enrichedConstLeftMap_app, enrichedConstLeftMap_app]
  change ((α_ A _ X).inv ≫ ((β_ A _).hom ▷ X) ≫ (α_ _ A X).hom) ≫ (f ▷ (A ⊗ X)) = (A ◁ (f ▷ X)) ≫ _
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left]
  simp only [Category.assoc]

/-- Braiding isomorphism comparing `constLeft` and `constRight` endofunctors. -/
noncomputable def enrichedConstLeftIsoRight (I : C) :
    (EnrichedFunctor.leftUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget ≅
      (EnrichedFunctor.rightUnitorObj V (EnrichedMonoidalCategory.tensorObj (V := V)) I).forget :=
  NatIso.ofComponents (fun X ↦ β_ (ForgetEnrichment.of V I) X) (fun f ↦ by
    rw [enrichedConstLeft_forget_map_eq, enrichedConstRight_forget_map_eq]
    exact braiding_naturality_right (ForgetEnrichment.of V I) f)

/-- Component formula for `enrichedConstLeftIsoRight`. -/
@[simp] lemma enrichedConstLeftIsoRight_hom_app (I : C) (X : ForgetEnrichment V C) :
    (enrichedConstLeftIsoRight V I).hom.app X = (β_ (ForgetEnrichment.of V I) X).hom := by
  dsimp only [enrichedConstLeftIsoRight, NatIso.ofComponents]

/-- `enrichedConstLeftIsoRight V I` is left-linear. -/
lemma isLeftLinear_enrichedConstLeftIsoRight (I : C) :
    let _ := enrichedConstLeftLeftLinear V I; let _ := enrichedConstRightLeftLinear V I
    NatTrans.IsLeftLinear (enrichedConstLeftIsoRight V I).hom (ForgetEnrichment V C) := by
  intro _ _; refine { μₗ_comp_app := fun A X ↦ ?_ }
  rw [enrichedConstLeftLeftLinear_μₗ, enrichedConstRightLeftLinear_μₗ,
    enrichedConstLeftIsoRight_hom_app, enrichedConstLeftIsoRight_hom_app]
  change ((α_ A _ X).inv ≫ ((β_ A _).hom ▷ X) ≫ (α_ _ A X).hom) ≫
      (β_ (ForgetEnrichment.of V I) (A ⊗ X)).hom =
    (A ◁ (β_ (ForgetEnrichment.of V I) X).hom) ≫ (α_ A X (ForgetEnrichment.of V I)).inv
  rw [← cancel_mono (α_ A X (ForgetEnrichment.of V I)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [BraidedCategory.hexagon_forward, ← comp_whiskerRight_assoc,
    SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]

variable (C) in
/-- `enrichedConstLeftUnitIso` is left-linear. -/
lemma isLeftLinear_enrichedConstLeftUnitIso :
    let _ := enrichedConstLeftLeftLinear V (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))
    NatTrans.IsLeftLinear (enrichedConstLeftUnitIso V C).hom (ForgetEnrichment V C) := by
  intro _; refine { μₗ_comp_app := fun A X ↦ ?_ }
  rw [enrichedConstLeftLeftLinear_μₗ]
  change ((α_ A (𝟙_ _) X).inv ≫ ((β_ A (𝟙_ _)).hom ▷ X) ≫ (α_ (𝟙_ _) A X).hom) ≫ (λ_ (A ⊗ X)).hom =
    (A ◁ (λ_ X).hom) ≫ 𝟙 _
  rw [braiding_tensorUnit_right]; monoidal

/-- Full left-linearity coherence theorem connecting the `constLeft` and `constRight`
endofunctors of an enriched symmetric monoidal category. -/
theorem enrichedConstLeftRight_leftLinear {I J : C}
    (f : ForgetEnrichment.of V I ⟶ ForgetEnrichment.of V J) :
    (let _ := enrichedConstRightLeftLinear V I; let _ := enrichedConstRightLeftLinear V J
     NatTrans.IsLeftLinear (enrichedConstRightMap V f) (ForgetEnrichment V C)) ∧
    (let _ := enrichedConstLeftLeftLinear V I; let _ := enrichedConstLeftLeftLinear V J
     NatTrans.IsLeftLinear (enrichedConstLeftMap V f) (ForgetEnrichment V C)) ∧
    (let _ := enrichedConstLeftLeftLinear V I; let _ := enrichedConstRightLeftLinear V I
     NatTrans.IsLeftLinear (enrichedConstLeftIsoRight V I).hom (ForgetEnrichment V C)) ∧
    (let _ := enrichedConstRightLeftLinear V
       (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))
     NatTrans.IsLeftLinear (enrichedConstRightUnitIso V C).hom (ForgetEnrichment V C)) ∧
    (let _ := enrichedConstLeftLeftLinear V
       (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))
     NatTrans.IsLeftLinear (enrichedConstLeftUnitIso V C).hom (ForgetEnrichment V C)) :=
  ⟨isLeftLinear_enrichedConstRightMap V f, isLeftLinear_enrichedConstLeftMap V f,
   isLeftLinear_enrichedConstLeftIsoRight V I, isLeftLinear_enrichedConstRightUnitIso V C,
   isLeftLinear_enrichedConstLeftUnitIso V C⟩
end SymmetricConst

end EnrichedConstLinear

/-! ### Section 4: Concrete Non-Degenerate Non-Vacuity Witnesses -/

section ConcreteWitnesses
open MonoidalCategory BraidedCategory SymmetricCategory
/-- Endofunctor `X ↦ Bool × X` on `Type 0` used as a non-identity equivariant functor witness. -/
@[expose] def boolProdFunctor : Type 0 ⥤ Type 0 where
  obj X := Bool × X; map f := ↾fun p ↦ (p.1, f p.2)

/-- Left-linear structure on `boolProdFunctor` for the trivial `Multiplicative ℤ`-action. -/
@[instance_reducible]
def boolProdFunctorLeftLinear :
    let _ : MonoidalLeftAction (Discrete (Multiplicative ℤ)) (Type 0) :=
      (TauCeti.trivialAction (Multiplicative ℤ) (Cat.of (Type 0))).monoidalLeftAction
    boolProdFunctor.LeftLinear (Discrete (Multiplicative ℤ)) :=
  let _ : MonoidalLeftAction (Discrete (Multiplicative ℤ)) (Type 0) :=
    (TauCeti.trivialAction (Multiplicative ℤ) (Cat.of (Type 0))).monoidalLeftAction
  leftLinearOfIso boolProdFunctor (fun _ X ↦ 𝟙 (Bool × X)) (fun _ X ↦ 𝟙 (Bool × X))
    (fun _ _ ↦ Category.id_comp _) (fun _ _ ↦ Category.id_comp _)
    (fun f _ ↦ by obtain rfl := Discrete.ext (Discrete.eq_of_hom f); ext ⟨_, _⟩; rfl)
    (fun _ _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ _ ↦ by ext ⟨_, _⟩; rfl) (fun _ ↦ by ext ⟨_, _⟩; rfl)

/-- Non-identity involutive natural transformation `(b, x) ↦ (!b, x)` on `boolProdFunctor`. -/
@[expose] def boolFlipNatTrans : boolProdFunctor ⟶ boolProdFunctor where
  app _ := ↾fun p ↦ (!p.1, p.2)

/-- `boolFlipNatTrans` is involutive. -/
theorem boolFlipNatTrans_involutive : boolFlipNatTrans ≫ boolFlipNatTrans = 𝟙 boolProdFunctor := by
  ext X ⟨b, x⟩; change (!(!b), x) = (b, x); simp

/-- `boolFlipNatTrans` is left-linear for the trivial `Multiplicative ℤ`-action on `Type 0`. -/
lemma isLeftLinear_boolFlipNatTrans :
    let _ : MonoidalLeftAction (Discrete (Multiplicative ℤ)) (Type 0) :=
      (TauCeti.trivialAction (Multiplicative ℤ) (Cat.of (Type 0))).monoidalLeftAction
    let _ := boolProdFunctorLeftLinear
    NatTrans.IsLeftLinear boolFlipNatTrans (Discrete (Multiplicative ℤ)) := by
  intro _ _; exact { μₗ_comp_app := fun _ _ ↦ by ext ⟨_, _⟩; rfl }

/-- Witness 1 (non-vacuity of `modificationEquiv`): on `Type 0` with the trivial action of
`Multiplicative ℤ`, `boolFlipNatTrans` maps to a non-identity modification. -/
theorem modificationEquiv_boolFlip_ne_id :
    let _ : MonoidalLeftAction (Discrete (Multiplicative ℤ)) (Type 0) :=
      (TauCeti.trivialAction (Multiplicative ℤ) (Cat.of (Type 0))).monoidalLeftAction
    let _ := boolProdFunctorLeftLinear
    modificationEquiv (Multiplicative ℤ) boolProdFunctor boolProdFunctor
        ⟨boolFlipNatTrans, isLeftLinear_boolFlipNatTrans⟩ ≠
      Pseudofunctor.StrongTrans.Modification.id
        (strongTrans (Multiplicative ℤ) boolProdFunctor) := by
  intro _ _ h
  have h1 := congrArg (fun Γ : Pseudofunctor.StrongTrans.Modification
      (strongTrans (Multiplicative ℤ) boolProdFunctor)
      (strongTrans (Multiplicative ℤ) boolProdFunctor) ↦
    (natTransOfModification Γ).app PUnit (true, PUnit.unit)) h
  rw [modificationEquiv_apply, natTransOfModification_modification,
    natTransOfModification_id] at h1
  have h2 : (false, PUnit.unit) = (true, PUnit.unit) := h1; cases h2

/-- Underlying function `X → Y` of a morphism in `ForgetEnrichment (Type 0) (Type 0)`. -/
@[expose] def typeForgetFun {X Y : Type 0} :
    let _ := enrichedCategoryTypeOfCategory (Type 0)
    (ForgetEnrichment.of (Type 0) X ⟶ ForgetEnrichment.of (Type 0) Y) → X → Y :=
  let _ := enrichedCategoryTypeOfCategory (Type 0)
  fun m x ↦ (show X ⟶ Y from ForgetEnrichment.homTo (Type 0) m PUnit.unit) x

/-- Extensionality for morphisms in `ForgetEnrichment (Type 0) (Type 0)`. -/
lemma typeHom_eq {X Y : Type 0} :
    let _ := enrichedCategoryTypeOfCategory (Type 0)
    ∀ {f g : ForgetEnrichment.of (Type 0) X ⟶ ForgetEnrichment.of (Type 0) Y},
      (∀ x : X, typeForgetFun f x = typeForgetFun g x) → f = g := by
  intro _ f g h
  have h' : (ForgetEnrichment.homTo (Type 0) f : 𝟙_ (Type 0) ⟶ (X ⟶ Y)) =
      ForgetEnrichment.homTo (Type 0) g :=
    ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦ ConcreteCategory.hom_ext _ _ h
  exact congrArg (ForgetEnrichment.homOf (Type 0)) h'

/-- Product enriched functor `(Type 0 × Type 0) ⥤ Type 0` for the self-enrichment of `Type 0`. -/
@[expose] def typeTensorEnrichedFunctor :
    let _ := enrichedCategoryTypeOfCategory (Type 0)
    EnrichedFunctor (Type 0) (Type 0 × Type 0) (Type 0) :=
  let _ := enrichedCategoryTypeOfCategory (Type 0)
  { obj := fun p ↦ p.1 × p.2
    map := fun X Y ↦ (↾fun (fg : (X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)) ↦
        ↾fun (x : X.1 × X.2) ↦ (fg.1 x.1, fg.2 x.2) :
      ((X.1 ⟶ Y.1) ⊗ (X.2 ⟶ Y.2)) ⟶ (X.1 × X.2 ⟶ Y.1 × Y.2))
    map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    map_comp := fun _ _ _ ↦
      ConcreteCategory.hom_ext _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }

/-- Concrete `EnrichedSymmetricMonoidalCategory (Type 0) (Type 0)` with product `X × Y` and unit
`PUnit`. -/
@[expose, instance_reducible]
def typeEnrichedSymmetricMonoidalCategory :
    let _ := enrichedCategoryTypeOfCategory (Type 0)
    EnrichedSymmetricMonoidalCategory (Type 0) (Type 0) :=
  let _ := enrichedCategoryTypeOfCategory (Type 0)
  { tensorObj := typeTensorEnrichedFunctor
    tensorUnit := PUnit
    associator :=
      { app := fun X ↦ (↾fun (_ : PUnit) ↦ ↾fun (p : (X.1.1 × X.1.2) × X.2) ↦
            (p.1.1, (p.1.2, p.2)) :
          𝟙_ (Type 0) ⟶ ((X.1.1 × X.1.2) × X.2 ⟶ X.1.1 × (X.1.2 × X.2)))
        naturality := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟩, ⟨⟨_, _⟩, _⟩⟩ ↦
          ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
    leftUnitor :=
      { app := fun X ↦ (↾fun (_ : PUnit) ↦ ↾fun (p : PUnit × X) ↦ p.2 :
          𝟙_ (Type 0) ⟶ (PUnit × X ⟶ X))
        naturality := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟩, _⟩ ↦
          ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
    rightUnitor :=
      { app := fun X ↦ (↾fun (_ : PUnit) ↦ ↾fun (p : X × PUnit) ↦ p.1 :
          𝟙_ (Type 0) ⟶ (X × PUnit ⟶ X))
        naturality := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟩, _⟩ ↦
          ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
    isIso_associator := fun X Y Z ↦
      ⟨⟨ForgetEnrichment.homOf (Type 0) (↾fun (_ : PUnit) ↦ ↾fun (p : X × (Y × Z)) ↦
          ((p.1, p.2.1), p.2.2) : 𝟙_ (Type 0) ⟶ (X × (Y × Z) ⟶ (X × Y) × Z)),
        typeHom_eq fun _ ↦ rfl, typeHom_eq fun _ ↦ rfl⟩⟩
    isIso_leftUnitor := fun X ↦
      ⟨⟨ForgetEnrichment.homOf (Type 0) (↾fun (_ : PUnit) ↦ ↾fun (x : X) ↦ (PUnit.unit, x) :
          𝟙_ (Type 0) ⟶ (X ⟶ PUnit × X)),
        typeHom_eq fun _ ↦ rfl, typeHom_eq fun _ ↦ rfl⟩⟩
    isIso_rightUnitor := fun X ↦
      ⟨⟨ForgetEnrichment.homOf (Type 0) (↾fun (_ : PUnit) ↦ ↾fun (x : X) ↦ (x, PUnit.unit) :
          𝟙_ (Type 0) ⟶ (X ⟶ X × PUnit)),
        typeHom_eq fun _ ↦ rfl, typeHom_eq fun _ ↦ rfl⟩⟩
    pentagon := fun _ _ _ _ ↦ typeHom_eq fun _ ↦ rfl
    triangle := fun _ _ ↦ typeHom_eq fun _ ↦ rfl
    braiding :=
      { app := fun X ↦ (↾fun (_ : PUnit) ↦ ↾fun (p : X.1 × X.2) ↦ (p.2, p.1) :
          𝟙_ (Type 0) ⟶ (X.1 × X.2 ⟶ X.2 × X.1))
        naturality := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟩, ⟨_, _⟩⟩ ↦
          ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
    isIso_braiding := fun X Y ↦
      ⟨⟨ForgetEnrichment.homOf (Type 0) (↾fun (_ : PUnit) ↦ ↾fun (p : Y × X) ↦ (p.2, p.1) :
          𝟙_ (Type 0) ⟶ (Y × X ⟶ X × Y)),
        typeHom_eq fun _ ↦ rfl, typeHom_eq fun _ ↦ rfl⟩⟩
    hexagon_forward := fun _ _ _ ↦ typeHom_eq fun _ ↦ rfl
    symmetry := fun _ _ ↦ typeHom_eq fun _ ↦ rfl }

/-- Concrete evaluation of `δₗ` for `enrichedConstRightLeftLinear` at `I = A = X = Bool`. -/
theorem typeConstRight_δₗ_eval :
    let _ := enrichedCategoryTypeOfCategory (Type 0)
    let _ := typeEnrichedSymmetricMonoidalCategory
    let _ := enrichedConstRightLeftLinear (Type 0) Bool
    typeForgetFun (δₗ (EnrichedFunctor.rightUnitorObj (Type 0)
        (EnrichedMonoidalCategory.tensorObj (V := Type 0)) Bool).forget
        (ForgetEnrichment.of (Type 0) Bool) (ForgetEnrichment.of (Type 0) Bool))
      ((true, false), true) = (true, (false, true)) := by
  intro _ _ _; rw [enrichedConstRightLeftLinear_δₗ]; rfl

/-- Concrete evaluation of `μₗ` for `enrichedConstRightLeftLinear` at `I = A = X = Bool`. -/
theorem typeConstRight_μₗ_eval :
    let _ := enrichedCategoryTypeOfCategory (Type 0)
    let _ := typeEnrichedSymmetricMonoidalCategory
    let _ := enrichedConstRightLeftLinear (Type 0) Bool
    typeForgetFun (μₗ (EnrichedFunctor.rightUnitorObj (Type 0)
        (EnrichedMonoidalCategory.tensorObj (V := Type 0)) Bool).forget
        (ForgetEnrichment.of (Type 0) Bool) (ForgetEnrichment.of (Type 0) Bool))
      (true, (false, true)) = ((true, false), true) := by
  intro _ _ _
  let B := ForgetEnrichment.of (Type 0) Bool
  have h := congrArg (fun m ↦ typeForgetFun m ((true, false), true))
    (δₗ_comp_μₗ (EnrichedFunctor.rightUnitorObj (Type 0)
      (EnrichedMonoidalCategory.tensorObj (V := Type 0)) Bool).forget B B)
  have h1 : typeForgetFun (μₗ (EnrichedFunctor.rightUnitorObj (Type 0)
        (EnrichedMonoidalCategory.tensorObj (V := Type 0)) Bool).forget B B)
      (typeForgetFun (δₗ (EnrichedFunctor.rightUnitorObj (Type 0)
        (EnrichedMonoidalCategory.tensorObj (V := Type 0)) Bool).forget B B)
        ((true, false), true)) = ((true, false), true) := h
  have hδ := typeConstRight_δₗ_eval; rwa [hδ] at h1

/-- Concrete evaluation of `μₗ` for `enrichedConstLeftLeftLinear` at `I = A = X = Bool`,
swapping `(true, false)` to `(false, true)`. -/
theorem typeConstLeft_μₗ_eval :
    let _ := enrichedCategoryTypeOfCategory (Type 0)
    let _ := typeEnrichedSymmetricMonoidalCategory
    let _ := enrichedConstLeftLeftLinear (Type 0) Bool
    typeForgetFun (μₗ (EnrichedFunctor.leftUnitorObj (Type 0)
        (EnrichedMonoidalCategory.tensorObj (V := Type 0)) Bool).forget
        (ForgetEnrichment.of (Type 0) Bool) (ForgetEnrichment.of (Type 0) Bool))
      (true, (false, true)) = (false, (true, true)) := by
  intro _ _ _; let B := ForgetEnrichment.of (Type 0) Bool
  rw [enrichedConstLeftLeftLinear_μₗ]
  have hμ : typeForgetFun (α_ B B B).inv (true, (false, true)) = ((true, false), true) := by
    have h0 := typeConstRight_μₗ_eval; dsimp only at h0
    rwa [enrichedConstRightLeftLinear_μₗ] at h0
  change typeForgetFun (α_ B B B).hom
      (typeForgetFun ((β_ B B).hom ▷ B) (typeForgetFun (α_ B B B).inv (true, (false, true)))) =
    (false, (true, true))
  rw [hμ]; rfl

/-- Witness 2 (non-triviality of `enrichedConstLeftLeftLinear`): at `I = A = X = Bool` in
`typeEnrichedSymmetricMonoidalCategory`, the lax lineator `μₗ` is genuinely non-identity. -/
theorem typeConstLeft_μₗ_nontrivial :
    let _ := enrichedCategoryTypeOfCategory (Type 0)
    let _ := typeEnrichedSymmetricMonoidalCategory
    let _ := enrichedConstLeftLeftLinear (Type 0) Bool
    μₗ (EnrichedFunctor.leftUnitorObj (Type 0)
        (EnrichedMonoidalCategory.tensorObj (V := Type 0)) Bool).forget
        (ForgetEnrichment.of (Type 0) Bool) (ForgetEnrichment.of (Type 0) Bool) ≠ 𝟙 _ := by
  intro _ _ _ h
  have h1 := congrArg (fun m ↦ typeForgetFun m (true, (false, true))) h
  have h2 := typeConstLeft_μₗ_eval
  have h3 : (false, (true, true)) = (true, (false, true)) := h2.symm.trans h1; cases h3
end ConcreteWitnesses

end CategoryTheory.MonoidalActionEnrichedInterop
