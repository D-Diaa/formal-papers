module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.Order.Fin.Basic

/-!
# Categorical Envelopes, Refinements, and Nodal Decompositions

This module develops categorical extensions and envelopes of objects relative to two morphism
properties (realizing morphisms `Ω` and test morphisms `Φ`), their opposite-category duals
(enrichments and refinements), inside/outside generation and morphism-separation invariance
theorems, bimorphisms, and three-stage nodal decompositions `f = coim ≫ red ≫ im` into a strong
epimorphism, a bimorphism, and a strong monomorphism.

## Main declarations

* `CategoryTheory.MorphismProperty.GoesFrom`, `CategoryTheory.MorphismProperty.GoesFromObj`,
  `CategoryTheory.MorphismProperty.GoesTo`, `CategoryTheory.MorphismProperty.GoesToObj`:
  incidence predicates asserting that a morphism property emits or receives morphisms on an object
  property or individual object.
* `CategoryTheory.MorphismProperty.IsRelativeExtension`,
  `CategoryTheory.MorphismProperty.IsRelativeEnvelope`,
  `CategoryTheory.MorphismProperty.IsExtension`,
  `CategoryTheory.MorphismProperty.IsEnvelope`,
  `CategoryTheory.MorphismProperty.EnvelopeObj`: categorical extensions and envelopes, together
  with uniqueness up to unique isomorphism (`IsEnvelope.uniqueIso`).
* `CategoryTheory.MorphismProperty.GeneratesInside`,
  `CategoryTheory.MorphismProperty.SeparatesOutside`,
  `CategoryTheory.MorphismProperty.IsRightIdeal`,
  `CategoryTheory.MorphismProperty.IsLeftIdeal`: invariance of envelopes under inside generation
  along epimorphic realizing classes and automatic monomorphicity under outside separation.
* `CategoryTheory.MorphismProperty.IsEnrichment`,
  `CategoryTheory.MorphismProperty.IsRefinement`,
  `CategoryTheory.MorphismProperty.RefinementObj`: opposite-category dual theory of enrichments
  and refinements (`isEnrichment_iff_op`, `isRefinement_iff_op`, `IsRefinement.uniqueIso`).
* `CategoryTheory.MorphismProperty.bimorphisms`,
  `CategoryTheory.NodalDecomposition`, `CategoryTheory.HasNodalDecomposition`: bimorphism class
  and three-factor nodal decomposition `coim ≫ red ≫ im` with canonical uniqueness up to unique
  isomorphism (`NodalDecomposition.coimIso`, `NodalDecomposition.imIso`) and non-trivial `Fin 2`
  witness `nodalDecompositionFin2ZeroToOne`.
-/

public section

universe v v' u u'

namespace CategoryTheory

namespace MorphismProperty

section Incidence

variable {C : Type u} [Category.{v} C]

/-- A morphism property `Φ` **goes from** an object property `L` if every object satisfying `L` is
the domain of at least one morphism in `Φ`. -/
def GoesFrom (Φ : MorphismProperty C) (L : ObjectProperty C) : Prop :=
  ∀ ⦃X : C⦄, L X → ∃ (Y : C) (φ : X ⟶ Y), Φ φ

/-- Definitional unfolding of `MorphismProperty.GoesFrom`. -/
theorem goesFrom_def (Φ : MorphismProperty C) (L : ObjectProperty C) :
    Φ.GoesFrom L = ∀ ⦃X : C⦄, L X → ∃ (Y : C) (φ : X ⟶ Y), Φ φ := by rfl

/-- Characterization of `MorphismProperty.GoesFrom`. -/
@[simp, grind =]
theorem goesFrom_iff {Φ : MorphismProperty C} {L : ObjectProperty C} :
    Φ.GoesFrom L ↔ ∀ ⦃X : C⦄, L X → ∃ (Y : C) (φ : X ⟶ Y), Φ φ := Iff.rfl

/-- A morphism property `Φ` **goes from** an object `X` if `X` is the domain of at least one
morphism in `Φ`. -/
def GoesFromObj (Φ : MorphismProperty C) (X : C) : Prop :=
  ∃ (Y : C) (φ : X ⟶ Y), Φ φ

/-- Definitional unfolding of `MorphismProperty.GoesFromObj`. -/
theorem goesFromObj_def (Φ : MorphismProperty C) (X : C) :
    Φ.GoesFromObj X = ∃ (Y : C) (φ : X ⟶ Y), Φ φ := by rfl

/-- Characterization of `MorphismProperty.GoesFromObj`. -/
@[simp, grind =]
theorem goesFromObj_iff {Φ : MorphismProperty C} {X : C} :
    Φ.GoesFromObj X ↔ ∃ (Y : C) (φ : X ⟶ Y), Φ φ := Iff.rfl

/-- A morphism property `Φ` **goes to** an object property `L` if every object satisfying `L` is
the codomain of at least one morphism in `Φ`. -/
def GoesTo (Φ : MorphismProperty C) (L : ObjectProperty C) : Prop :=
  ∀ ⦃Y : C⦄, L Y → ∃ (X : C) (φ : X ⟶ Y), Φ φ

/-- Definitional unfolding of `MorphismProperty.GoesTo`. -/
theorem goesTo_def (Φ : MorphismProperty C) (L : ObjectProperty C) :
    Φ.GoesTo L = ∀ ⦃Y : C⦄, L Y → ∃ (X : C) (φ : X ⟶ Y), Φ φ := by rfl

/-- Characterization of `MorphismProperty.GoesTo`. -/
@[simp, grind =]
theorem goesTo_iff {Φ : MorphismProperty C} {L : ObjectProperty C} :
    Φ.GoesTo L ↔ ∀ ⦃Y : C⦄, L Y → ∃ (X : C) (φ : X ⟶ Y), Φ φ := Iff.rfl

/-- A morphism property `Φ` **goes to** an object `Y` if `Y` is the codomain of at least one
morphism in `Φ`. -/
def GoesToObj (Φ : MorphismProperty C) (Y : C) : Prop :=
  ∃ (X : C) (φ : X ⟶ Y), Φ φ

/-- Definitional unfolding of `MorphismProperty.GoesToObj`. -/
theorem goesToObj_def (Φ : MorphismProperty C) (Y : C) :
    Φ.GoesToObj Y = ∃ (X : C) (φ : X ⟶ Y), Φ φ := by rfl

/-- Characterization of `MorphismProperty.GoesToObj`. -/
@[simp, grind =]
theorem goesToObj_iff {Φ : MorphismProperty C} {Y : C} :
    Φ.GoesToObj Y ↔ ∃ (X : C) (φ : X ⟶ Y), Φ φ := Iff.rfl

/-- Monotonicity of `GoesFrom` in the morphism property and antitonicity in the object property. -/
theorem GoesFrom.mono {Φ Ψ : MorphismProperty C} {L M : ObjectProperty C}
    (hΦΨ : Φ ≤ Ψ) (hML : M ≤ L) (h : Φ.GoesFrom L) : Ψ.GoesFrom M :=
  fun _ hX ↦ let ⟨Y, φ, hφ⟩ := h (hML _ hX); ⟨Y, φ, hΦΨ _ hφ⟩

/-- Monotonicity of `GoesTo` in the morphism property and antitonicity in the object property. -/
theorem GoesTo.mono {Φ Ψ : MorphismProperty C} {L M : ObjectProperty C}
    (hΦΨ : Φ ≤ Ψ) (hML : M ≤ L) (h : Φ.GoesTo L) : Ψ.GoesTo M :=
  fun _ hY ↦ let ⟨X, φ, hφ⟩ := h (hML _ hY); ⟨X, φ, hΦΨ _ hφ⟩

end Incidence

section RelativeEnvelopes

variable {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T]

/-- A morphism `σ : X ⟶ F.obj X'` is an **extension** of `X` over `F : T ⥤ C` in the realizing
class `Ω` relative to the test class `Φ` if `Ω σ` holds and every test morphism `φ : X ⟶ F.obj B`
in `Φ` factors uniquely as `σ ≫ F.map φ' = φ`. -/
def IsRelativeExtension (F : T ⥤ C) (Ω Φ : MorphismProperty C) {X : C} {X' : T}
    (σ : X ⟶ F.obj X') : Prop :=
  Ω σ ∧ ∀ ⦃B : T⦄ ⦃φ : X ⟶ F.obj B⦄, Φ φ → ∃! φ' : X' ⟶ B, σ ≫ F.map φ' = φ

/-- Definitional unfolding of `MorphismProperty.IsRelativeExtension`. -/
theorem isRelativeExtension_def (F : T ⥤ C) (Ω Φ : MorphismProperty C) {X : C} {X' : T}
    (σ : X ⟶ F.obj X') :
    IsRelativeExtension F Ω Φ σ =
      (Ω σ ∧ ∀ ⦃B : T⦄ ⦃φ : X ⟶ F.obj B⦄, Φ φ → ∃! φ' : X' ⟶ B, σ ≫ F.map φ' = φ) := by rfl

/-- Characterization of `MorphismProperty.IsRelativeExtension`. -/
@[simp, grind =]
theorem isRelativeExtension_iff {F : T ⥤ C} {Ω Φ : MorphismProperty C} {X : C} {X' : T}
    {σ : X ⟶ F.obj X'} :
    IsRelativeExtension F Ω Φ σ ↔
      Ω σ ∧ ∀ ⦃B : T⦄ ⦃φ : X ⟶ F.obj B⦄, Φ φ → ∃! φ' : X' ⟶ B, σ ≫ F.map φ' = φ := Iff.rfl

/-- A relative extension `ρ : X ⟶ F.obj E` is a **relative envelope** of `X` over `F : T ⥤ C` in
`Ω` relative to `Φ` if it is terminal among all relative extensions of `X`. -/
def IsRelativeEnvelope (F : T ⥤ C) (Ω Φ : MorphismProperty C) {X : C} {E : T}
    (ρ : X ⟶ F.obj E) : Prop :=
  IsRelativeExtension F Ω Φ ρ ∧
    ∀ ⦃X' : T⦄ ⦃σ : X ⟶ F.obj X'⦄, IsRelativeExtension F Ω Φ σ →
      ∃! υ : X' ⟶ E, σ ≫ F.map υ = ρ

/-- Definitional unfolding of `MorphismProperty.IsRelativeEnvelope`. -/
theorem isRelativeEnvelope_def (F : T ⥤ C) (Ω Φ : MorphismProperty C) {X : C} {E : T}
    (ρ : X ⟶ F.obj E) :
    IsRelativeEnvelope F Ω Φ ρ =
      (IsRelativeExtension F Ω Φ ρ ∧
        ∀ ⦃X' : T⦄ ⦃σ : X ⟶ F.obj X'⦄, IsRelativeExtension F Ω Φ σ →
          ∃! υ : X' ⟶ E, σ ≫ F.map υ = ρ) := by rfl

/-- Characterization of `MorphismProperty.IsRelativeEnvelope`. -/
@[simp, grind =]
theorem isRelativeEnvelope_iff {F : T ⥤ C} {Ω Φ : MorphismProperty C} {X : C} {E : T}
    {ρ : X ⟶ F.obj E} :
    IsRelativeEnvelope F Ω Φ ρ ↔
      IsRelativeExtension F Ω Φ ρ ∧
        ∀ ⦃X' : T⦄ ⦃σ : X ⟶ F.obj X'⦄, IsRelativeExtension F Ω Φ σ →
          ∃! υ : X' ⟶ E, σ ≫ F.map υ = ρ := Iff.rfl

end RelativeEnvelopes

section Envelopes

variable {C : Type u} [Category.{v} C]

/-- A morphism `σ : X ⟶ X'` in `C` is an **extension** of `X` in `Ω` relative to `Φ` if `Ω σ`
holds and every test morphism `φ : X ⟶ B` in `Φ` factors uniquely through `σ`. -/
def IsExtension (Ω Φ : MorphismProperty C) {X X' : C} (σ : X ⟶ X') : Prop :=
  Ω σ ∧ ∀ ⦃B : C⦄ ⦃φ : X ⟶ B⦄, Φ φ → ∃! φ' : X' ⟶ B, σ ≫ φ' = φ

/-- Definitional unfolding of `MorphismProperty.IsExtension`. -/
theorem isExtension_def (Ω Φ : MorphismProperty C) {X X' : C} (σ : X ⟶ X') :
    IsExtension Ω Φ σ = (Ω σ ∧ ∀ ⦃B : C⦄ ⦃φ : X ⟶ B⦄, Φ φ → ∃! φ' : X' ⟶ B, σ ≫ φ' = φ) := by rfl

/-- Characterization of `MorphismProperty.IsExtension`. -/
@[simp, grind =]
theorem isExtension_iff {Ω Φ : MorphismProperty C} {X X' : C} {σ : X ⟶ X'} :
    IsExtension Ω Φ σ ↔ Ω σ ∧ ∀ ⦃B : C⦄ ⦃φ : X ⟶ B⦄, Φ φ → ∃! φ' : X' ⟶ B, σ ≫ φ' = φ :=
  Iff.rfl

/-- An extension `ρ : X ⟶ E` is an **envelope** of `X` in `Ω` relative to `Φ` if for every
extension `σ : X ⟶ X'` of `X` in `Ω` relative to `Φ` there exists a unique morphism `υ : X' ⟶ E`
satisfying `σ ≫ υ = ρ`. -/
def IsEnvelope (Ω Φ : MorphismProperty C) {X E : C} (ρ : X ⟶ E) : Prop :=
  IsExtension Ω Φ ρ ∧ ∀ ⦃X' : C⦄ ⦃σ : X ⟶ X'⦄, IsExtension Ω Φ σ → ∃! υ : X' ⟶ E, σ ≫ υ = ρ

/-- Definitional unfolding of `MorphismProperty.IsEnvelope`. -/
theorem isEnvelope_def (Ω Φ : MorphismProperty C) {X E : C} (ρ : X ⟶ E) :
    IsEnvelope Ω Φ ρ =
      (IsExtension Ω Φ ρ ∧
        ∀ ⦃X' : C⦄ ⦃σ : X ⟶ X'⦄, IsExtension Ω Φ σ → ∃! υ : X' ⟶ E, σ ≫ υ = ρ) := by rfl

/-- Characterization of `MorphismProperty.IsEnvelope`. -/
@[simp, grind =]
theorem isEnvelope_iff {Ω Φ : MorphismProperty C} {X E : C} {ρ : X ⟶ E} :
    IsEnvelope Ω Φ ρ ↔
      IsExtension Ω Φ ρ ∧
        ∀ ⦃X' : C⦄ ⦃σ : X ⟶ X'⦄, IsExtension Ω Φ σ → ∃! υ : X' ⟶ E, σ ≫ υ = ρ := Iff.rfl

/-- Relative extensions along the identity functor `𝟭 C` coincide with `IsExtension`. -/
theorem isRelativeExtension_id_iff {Ω Φ : MorphismProperty C} {X X' : C} {σ : X ⟶ X'} :
    IsRelativeExtension (𝟭 C) Ω Φ σ ↔ IsExtension Ω Φ σ := Iff.rfl

/-- Relative envelopes along the identity functor `𝟭 C` coincide with `IsEnvelope`. -/
theorem isRelativeEnvelope_id_iff {Ω Φ : MorphismProperty C} {X E : C} {ρ : X ⟶ E} :
    IsRelativeEnvelope (𝟭 C) Ω Φ ρ ↔ IsEnvelope Ω Φ ρ := Iff.rfl

/-- Bundled envelope object `(E, ρ : X ⟶ E)` of `X` in `Ω` relative to `Φ`. -/
structure EnvelopeObj (Ω Φ : MorphismProperty C) (X : C) where
  /-- The underlying envelope object `Env_Φ^Ω X`. -/
  obj : C
  /-- The universal envelope morphism `env_Φ^Ω X : X ⟶ obj`. -/
  hom : X ⟶ obj
  /-- Proof that `hom` is an envelope of `X` in `Ω` relative to `Φ`. -/
  isEnvelope : IsEnvelope Ω Φ hom

/-- Every extension relative to `Φ` belongs to the realizing class `Ω`. -/
theorem IsExtension.mem {Ω Φ : MorphismProperty C} {X X' : C} {σ : X ⟶ X'}
    (hσ : IsExtension Ω Φ σ) : Ω σ := hσ.1

/-- Canonical lift of a test morphism `φ : X ⟶ B` in `Φ` along an extension `σ : X ⟶ X'`. -/
noncomputable def IsExtension.lift {Ω Φ : MorphismProperty C} {X X' B : C} {σ : X ⟶ X'}
    (hσ : IsExtension Ω Φ σ) {φ : X ⟶ B} (hφ : Φ φ) : X' ⟶ B :=
  (hσ.2 hφ).choose

/-- Factorization identity `σ ≫ hσ.lift hφ = φ` for the canonical extension lift. -/
@[simp, reassoc]
theorem IsExtension.fac {Ω Φ : MorphismProperty C} {X X' B : C} {σ : X ⟶ X'}
    (hσ : IsExtension Ω Φ σ) {φ : X ⟶ B} (hφ : Φ φ) :
    σ ≫ hσ.lift hφ = φ :=
  (hσ.2 hφ).choose_spec.1

/-- Uniqueness of the factorization of a test morphism along an extension. -/
theorem IsExtension.uniq {Ω Φ : MorphismProperty C} {X X' B : C} {σ : X ⟶ X'}
    (hσ : IsExtension Ω Φ σ) {φ : X ⟶ B} (hφ : Φ φ) {ψ : X' ⟶ B} (hψ : σ ≫ ψ = φ) :
    ψ = hσ.lift hφ :=
  (hσ.2 hφ).choose_spec.2 ψ hψ

/-- Canonical comparison morphism `X' ⟶ E` from any extension `σ : X ⟶ X'` to an envelope
`ρ : X ⟶ E`. -/
noncomputable def IsEnvelope.desc {Ω Φ : MorphismProperty C} {X E X' : C} {ρ : X ⟶ E}
    (hρ : IsEnvelope Ω Φ ρ) {σ : X ⟶ X'} (hσ : IsExtension Ω Φ σ) : X' ⟶ E :=
  (hρ.2 hσ).choose

/-- Factorization identity `σ ≫ hρ.desc hσ = ρ` for the envelope comparison morphism. -/
@[simp, reassoc]
theorem IsEnvelope.fac {Ω Φ : MorphismProperty C} {X E X' : C} {ρ : X ⟶ E}
    (hρ : IsEnvelope Ω Φ ρ) {σ : X ⟶ X'} (hσ : IsExtension Ω Φ σ) :
    σ ≫ hρ.desc hσ = ρ :=
  (hρ.2 hσ).choose_spec.1

/-- Uniqueness of the comparison morphism into an envelope. -/
theorem IsEnvelope.uniq {Ω Φ : MorphismProperty C} {X E X' : C} {ρ : X ⟶ E}
    (hρ : IsEnvelope Ω Φ ρ) {σ : X ⟶ X'} (hσ : IsExtension Ω Φ σ) {υ : X' ⟶ E}
    (hυ : σ ≫ υ = ρ) : υ = hρ.desc hσ :=
  (hρ.2 hσ).choose_spec.2 υ hυ

/-- Endomorphism rigidity on an envelope: the only endomorphism `υ : E ⟶ E` fixing `ρ` is `𝟙 E`. -/
theorem IsEnvelope.eq_id {Ω Φ : MorphismProperty C} {X E : C} {ρ : X ⟶ E}
    (hρ : IsEnvelope Ω Φ ρ) {υ : E ⟶ E} (hυ : ρ ≫ υ = ρ) : υ = 𝟙 E :=
  (hρ.uniq hρ.1 hυ).trans (hρ.uniq hρ.1 (Category.comp_id ρ)).symm

/-- **Uniqueness of envelopes up to unique isomorphism**: any two envelopes `ρ₁ : X ⟶ E₁` and
`ρ₂ : X ⟶ E₂` of the same object in `Ω` relative to `Φ` are canonically isomorphic under `X`. -/
noncomputable def IsEnvelope.uniqueIso {Ω Φ : MorphismProperty C} {X E₁ E₂ : C}
    {ρ₁ : X ⟶ E₁} {ρ₂ : X ⟶ E₂} (h₁ : IsEnvelope Ω Φ ρ₁) (h₂ : IsEnvelope Ω Φ ρ₂) :
    E₁ ≅ E₂ where
  hom := h₂.desc h₁.1
  inv := h₁.desc h₂.1
  hom_inv_id := h₁.eq_id (by rw [← Category.assoc, h₂.fac h₁.1, h₁.fac h₂.1])
  inv_hom_id := h₂.eq_id (by rw [← Category.assoc, h₁.fac h₂.1, h₂.fac h₁.1])

/-- Forward triangle identity `ρ₁ ≫ (h₁.uniqueIso h₂).hom = ρ₂`. -/
@[simp, reassoc]
theorem IsEnvelope.uniqueIso_hom_fac {Ω Φ : MorphismProperty C} {X E₁ E₂ : C}
    {ρ₁ : X ⟶ E₁} {ρ₂ : X ⟶ E₂} (h₁ : IsEnvelope Ω Φ ρ₁) (h₂ : IsEnvelope Ω Φ ρ₂) :
    ρ₁ ≫ (h₁.uniqueIso h₂).hom = ρ₂ :=
  h₂.fac h₁.1

/-- Inverse triangle identity `ρ₂ ≫ (h₁.uniqueIso h₂).inv = ρ₁`. -/
@[simp, reassoc]
theorem IsEnvelope.uniqueIso_inv_fac {Ω Φ : MorphismProperty C} {X E₁ E₂ : C}
    {ρ₁ : X ⟶ E₁} {ρ₂ : X ⟶ E₂} (h₁ : IsEnvelope Ω Φ ρ₁) (h₂ : IsEnvelope Ω Φ ρ₂) :
    ρ₂ ≫ (h₁.uniqueIso h₂).inv = ρ₁ :=
  h₁.fac h₂.1

/-- If `𝟙 X` lies in both `Ω` and `Φ`, then `𝟙 X : X ⟶ X` is already an envelope of `X` in `Ω`
relative to `Φ`. -/
theorem isEnvelope_id_of_mem {Ω Φ : MorphismProperty C} {X : C}
    (hΩ : Ω (𝟙 X)) (hΦ : Φ (𝟙 X)) : IsEnvelope Ω Φ (𝟙 X) := by
  have hext : IsExtension Ω Φ (𝟙 X) :=
    ⟨hΩ, fun _ φ _ ↦ ⟨φ, Category.id_comp φ, fun ψ hψ ↦ by simpa using hψ⟩⟩
  refine ⟨hext, fun X' σ hσ ↦ ⟨hσ.lift hΦ, hσ.fac hΦ, fun υ hυ ↦ hσ.uniq hΦ hυ⟩⟩

/-- A morphism property `Φ` is **generated from inside** by `Ψ` (`Ψ ⊆ Φ ⊆ Mor(C) ∘ Ψ`) if `Ψ ≤ Φ`
and every `φ` in `Φ` factors as `ψ ≫ α` for some `ψ` in `Ψ`. -/
def GeneratesInside (Ψ Φ : MorphismProperty C) : Prop :=
  Ψ ≤ Φ ∧ ∀ ⦃X Y : C⦄ ⦃φ : X ⟶ Y⦄, Φ φ → ∃ (Z : C) (ψ : X ⟶ Z) (α : Z ⟶ Y), Ψ ψ ∧ ψ ≫ α = φ

/-- Characterization of `MorphismProperty.GeneratesInside`. -/
@[simp, grind =]
theorem generatesInside_iff {Ψ Φ : MorphismProperty C} :
    GeneratesInside Ψ Φ ↔
      Ψ ≤ Φ ∧ ∀ ⦃X Y : C⦄ ⦃φ : X ⟶ Y⦄, Φ φ →
        ∃ (Z : C) (ψ : X ⟶ Z) (α : Z ⟶ Y), Ψ ψ ∧ ψ ≫ α = φ := Iff.rfl

/-- **Inside generation invariance for extensions**: when `Ψ` generates `Φ` from inside and `Ω`
consists of epimorphisms, extensions in `Ω` relative to `Ψ` coincide with extensions relative to
`Φ`. -/
theorem GeneratesInside.isExtension_iff {Ψ Φ Ω : MorphismProperty C}
    (hgen : GeneratesInside Ψ Φ) (hΩ : Ω ≤ epimorphisms C) {X X' : C} {σ : X ⟶ X'} :
    IsExtension Ω Ψ σ ↔ IsExtension Ω Φ σ := by
  refine ⟨fun hσ ↦ ⟨hσ.1, fun B φ hφ ↦ ?_⟩, fun hσ ↦ ⟨hσ.1, fun B ψ hψ ↦ hσ.2 (hgen.1 _ hψ)⟩⟩
  obtain ⟨Z, ψ, α, hψ, rfl⟩ := hgen.2 hφ
  have hepi : Epi σ := (epimorphisms.iff σ).mp (hΩ _ hσ.1)
  refine ⟨hσ.lift hψ ≫ α, by dsimp only; rw [← Category.assoc, hσ.fac hψ], fun ξ hξ ↦ ?_⟩
  exact (cancel_epi σ).mp (by dsimp only at hξ; rw [hξ, ← Category.assoc, hσ.fac hψ])

/-- **Inside generation invariance for envelopes**: when `Ψ` generates `Φ` from inside and `Ω`
consists of epimorphisms, envelopes in `Ω` relative to `Ψ` coincide with envelopes relative to
`Φ`. -/
theorem GeneratesInside.isEnvelope_iff {Ψ Φ Ω : MorphismProperty C}
    (hgen : GeneratesInside Ψ Φ) (hΩ : Ω ≤ epimorphisms C) {X E : C} {ρ : X ⟶ E} :
    IsEnvelope Ω Ψ ρ ↔ IsEnvelope Ω Φ ρ := by
  simp only [IsEnvelope, hgen.isExtension_iff hΩ]

/-- A morphism property `Φ` **separates morphisms from outside** if distinct parallel morphisms
`α ≠ β : T ⟶ X` are distinguished by postcomposition with some `φ : X ⟶ M` in `Φ`. -/
def SeparatesOutside (Φ : MorphismProperty C) : Prop :=
  ∀ ⦃T X : C⦄ ⦃α β : T ⟶ X⦄, α ≠ β → ∃ (M : C) (φ : X ⟶ M), Φ φ ∧ α ≫ φ ≠ β ≫ φ

/-- Characterization of `MorphismProperty.SeparatesOutside`. -/
@[simp, grind =]
theorem separatesOutside_iff {Φ : MorphismProperty C} :
    SeparatesOutside Φ ↔
      ∀ ⦃T X : C⦄ ⦃α β : T ⟶ X⦄, α ≠ β → ∃ (M : C) (φ : X ⟶ M), Φ φ ∧ α ≫ φ ≠ β ≫ φ :=
  Iff.rfl

/-- **Outside separation forces monomorphicity**: if `Φ` separates morphisms from outside, every
extension relative to `Φ` is a monomorphism. -/
theorem SeparatesOutside.mono_of_isExtension {Ω Φ : MorphismProperty C}
    (hsep : SeparatesOutside Φ) {X X' : C} {σ : X ⟶ X'} (hσ : IsExtension Ω Φ σ) :
    Mono σ := by
  refine ⟨fun {T} α β hαβ ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨M, φ, hφ, hneq⟩ := hsep hne
  apply hneq
  rw [← hσ.fac hφ, ← Category.assoc, hαβ, Category.assoc]

/-- If `Φ` separates morphisms from outside, envelopes in `Ω` coincide with envelopes in
`Ω ⊓ monomorphisms C`. -/
theorem SeparatesOutside.isEnvelope_inf_monomorphisms_iff {Ω Φ : MorphismProperty C}
    (hsep : SeparatesOutside Φ) {X E : C} {ρ : X ⟶ E} :
    IsEnvelope (Ω ⊓ monomorphisms C) Φ ρ ↔ IsEnvelope Ω Φ ρ := by
  have hext : ∀ {Y : C} {σ : X ⟶ Y},
      IsExtension (Ω ⊓ monomorphisms C) Φ σ ↔ IsExtension Ω Φ σ :=
    fun {Y σ} ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩,
      fun h ↦ ⟨⟨h.1, (monomorphisms.iff σ).mpr (hsep.mono_of_isExtension h)⟩, h.2⟩⟩
  simp only [IsEnvelope, hext]

/-- A morphism property `Φ` is a **right ideal** (`Φ ∘ Mor(C) ⊆ Φ`) if precomposing any morphism in
`Φ` with an arbitrary morphism stays in `Φ`. -/
def IsRightIdeal (Φ : MorphismProperty C) : Prop :=
  ∀ ⦃X Y Z : C⦄ (α : X ⟶ Y) ⦃φ : Y ⟶ Z⦄, Φ φ → Φ (α ≫ φ)

/-- Characterization of `MorphismProperty.IsRightIdeal`. -/
@[simp, grind =]
theorem isRightIdeal_iff {Φ : MorphismProperty C} :
    IsRightIdeal Φ ↔ ∀ ⦃X Y Z : C⦄ (α : X ⟶ Y) ⦃φ : Y ⟶ Z⦄, Φ φ → Φ (α ≫ φ) := Iff.rfl

/-- A morphism property `Φ` is a **left ideal** (`Mor(C) ∘ Φ ⊆ Φ`) if postcomposing any morphism in
`Φ` with an arbitrary morphism stays in `Φ`. -/
def IsLeftIdeal (Φ : MorphismProperty C) : Prop :=
  ∀ ⦃X Y Z : C⦄ ⦃φ : X ⟶ Y⦄, Φ φ → (β : Y ⟶ Z) → Φ (φ ≫ β)

/-- Characterization of `MorphismProperty.IsLeftIdeal`. -/
@[simp, grind =]
theorem isLeftIdeal_iff {Φ : MorphismProperty C} :
    IsLeftIdeal Φ ↔ ∀ ⦃X Y Z : C⦄ ⦃φ : X ⟶ Y⦄, Φ φ → (β : Y ⟶ Z) → Φ (φ ≫ β) := Iff.rfl

end Envelopes

section Refinements

variable {C : Type u} [Category.{v} C]

/-- A morphism `σ : X' ⟶ X` is an **enrichment** of `X` in `Γ` relative to `Φ` if `Γ σ` holds and
every incoming test morphism `φ : B ⟶ X` in `Φ` lifts uniquely along `σ` (`φ' ≫ σ = φ`). -/
def IsEnrichment (Γ Φ : MorphismProperty C) {X' X : C} (σ : X' ⟶ X) : Prop :=
  Γ σ ∧ ∀ ⦃B : C⦄ ⦃φ : B ⟶ X⦄, Φ φ → ∃! φ' : B ⟶ X', φ' ≫ σ = φ

/-- Definitional unfolding of `MorphismProperty.IsEnrichment`. -/
theorem isEnrichment_def (Γ Φ : MorphismProperty C) {X' X : C} (σ : X' ⟶ X) :
    IsEnrichment Γ Φ σ =
      (Γ σ ∧ ∀ ⦃B : C⦄ ⦃φ : B ⟶ X⦄, Φ φ → ∃! φ' : B ⟶ X', φ' ≫ σ = φ) := by rfl

/-- Characterization of `MorphismProperty.IsEnrichment`. -/
@[simp, grind =]
theorem isEnrichment_iff {Γ Φ : MorphismProperty C} {X' X : C} {σ : X' ⟶ X} :
    IsEnrichment Γ Φ σ ↔ Γ σ ∧ ∀ ⦃B : C⦄ ⦃φ : B ⟶ X⦄, Φ φ → ∃! φ' : B ⟶ X', φ' ≫ σ = φ :=
  Iff.rfl

/-- An enrichment `ρ : R ⟶ X` is a **refinement** of `X` in `Γ` relative to `Φ` if for every
enrichment `σ : X' ⟶ X` there exists a unique `υ : R ⟶ X'` with `υ ≫ σ = ρ`. -/
def IsRefinement (Γ Φ : MorphismProperty C) {R X : C} (ρ : R ⟶ X) : Prop :=
  IsEnrichment Γ Φ ρ ∧ ∀ ⦃X' : C⦄ ⦃σ : X' ⟶ X⦄, IsEnrichment Γ Φ σ → ∃! υ : R ⟶ X', υ ≫ σ = ρ

/-- Definitional unfolding of `MorphismProperty.IsRefinement`. -/
theorem isRefinement_def (Γ Φ : MorphismProperty C) {R X : C} (ρ : R ⟶ X) :
    IsRefinement Γ Φ ρ =
      (IsEnrichment Γ Φ ρ ∧
        ∀ ⦃X' : C⦄ ⦃σ : X' ⟶ X⦄, IsEnrichment Γ Φ σ → ∃! υ : R ⟶ X', υ ≫ σ = ρ) := by rfl

/-- Characterization of `MorphismProperty.IsRefinement`. -/
@[simp, grind =]
theorem isRefinement_iff {Γ Φ : MorphismProperty C} {R X : C} {ρ : R ⟶ X} :
    IsRefinement Γ Φ ρ ↔
      IsEnrichment Γ Φ ρ ∧
        ∀ ⦃X' : C⦄ ⦃σ : X' ⟶ X⦄, IsEnrichment Γ Φ σ → ∃! υ : R ⟶ X', υ ≫ σ = ρ := Iff.rfl

/-- Bundled refinement object `(R, ρ : R ⟶ X)` of `X` in `Γ` relative to `Φ`. -/
structure RefinementObj (Γ Φ : MorphismProperty C) (X : C) where
  /-- The underlying refinement object `Ref_Φ^Γ X`. -/
  obj : C
  /-- The universal refinement morphism `ref_Φ^Γ X : obj ⟶ X`. -/
  hom : obj ⟶ X
  /-- Proof that `hom` is a refinement of `X` in `Γ` relative to `Φ`. -/
  isRefinement : IsRefinement Γ Φ hom

/-- **Opposite-category duality between enrichments and extensions**. -/
theorem isEnrichment_iff_op {Γ Φ : MorphismProperty C} {X' X : C} {σ : X' ⟶ X} :
    IsEnrichment Γ Φ σ ↔ IsExtension Γ.op Φ.op σ.op := by
  refine ⟨fun ⟨hΓ, hlift⟩ ↦ ⟨hΓ, fun B φ hφ ↦ ?_⟩, fun ⟨hΓ, hlift⟩ ↦ ⟨hΓ, fun B φ hφ ↦ ?_⟩⟩
  · obtain ⟨ψ, hψ, huniq⟩ := hlift hφ
    refine ⟨ψ.op, Quiver.Hom.unop_inj hψ, fun ξ hξ ↦ ?_⟩
    exact Quiver.Hom.unop_inj (huniq ξ.unop (congrArg Quiver.Hom.unop hξ))
  · obtain ⟨ψ, hψ, huniq⟩ := hlift (show Φ.op φ.op from hφ)
    refine ⟨ψ.unop, congrArg Quiver.Hom.unop hψ, fun ξ hξ ↦ ?_⟩
    exact congrArg Quiver.Hom.unop (huniq ξ.op (Quiver.Hom.unop_inj hξ))

/-- **Opposite-category duality between refinements and envelopes**. -/
theorem isRefinement_iff_op {Γ Φ : MorphismProperty C} {R X : C} {ρ : R ⟶ X} :
    IsRefinement Γ Φ ρ ↔ IsEnvelope Γ.op Φ.op ρ.op := by
  refine ⟨fun ⟨hρ, hdesc⟩ ↦ ⟨isEnrichment_iff_op.mp hρ, fun X' σ hσ ↦ ?_⟩,
    fun ⟨hρ, hdesc⟩ ↦ ⟨isEnrichment_iff_op.mpr hρ, fun X' σ hσ ↦ ?_⟩⟩
  · have hσ' : IsEnrichment Γ Φ σ.unop := isEnrichment_iff_op.mpr hσ
    obtain ⟨υ, hυ, huniq⟩ := hdesc hσ'
    refine ⟨υ.op, Quiver.Hom.unop_inj hυ, fun ξ hξ ↦ ?_⟩
    exact Quiver.Hom.unop_inj (huniq ξ.unop (congrArg Quiver.Hom.unop hξ))
  · obtain ⟨υ, hυ, huniq⟩ := hdesc (isEnrichment_iff_op.mp hσ)
    refine ⟨υ.unop, congrArg Quiver.Hom.unop hυ, fun ξ hξ ↦ ?_⟩
    exact congrArg Quiver.Hom.unop (huniq ξ.op (Quiver.Hom.unop_inj hξ))

/-- **Uniqueness of refinements up to unique isomorphism**: any two refinements `ρ₁ : R₁ ⟶ X` and
`ρ₂ : R₂ ⟶ X` of the same object are canonically isomorphic over `X`. -/
noncomputable def IsRefinement.uniqueIso {Γ Φ : MorphismProperty C} {R₁ R₂ X : C}
    {ρ₁ : R₁ ⟶ X} {ρ₂ : R₂ ⟶ X} (h₁ : IsRefinement Γ Φ ρ₁) (h₂ : IsRefinement Γ Φ ρ₂) :
    R₁ ≅ R₂ :=
  ((isRefinement_iff_op.mp h₂).uniqueIso (isRefinement_iff_op.mp h₁)).unop

/-- Forward triangle identity `(h₁.uniqueIso h₂).hom ≫ ρ₂ = ρ₁` for refinements. -/
@[simp, reassoc]
theorem IsRefinement.uniqueIso_hom_fac {Γ Φ : MorphismProperty C} {R₁ R₂ X : C}
    {ρ₁ : R₁ ⟶ X} {ρ₂ : R₂ ⟶ X} (h₁ : IsRefinement Γ Φ ρ₁) (h₂ : IsRefinement Γ Φ ρ₂) :
    (h₁.uniqueIso h₂).hom ≫ ρ₂ = ρ₁ :=
  congrArg Quiver.Hom.unop
    ((isRefinement_iff_op.mp h₂).uniqueIso_hom_fac (isRefinement_iff_op.mp h₁))

/-- Inverse triangle identity `(h₁.uniqueIso h₂).inv ≫ ρ₁ = ρ₂` for refinements. -/
@[simp, reassoc]
theorem IsRefinement.uniqueIso_inv_fac {Γ Φ : MorphismProperty C} {R₁ R₂ X : C}
    {ρ₁ : R₁ ⟶ X} {ρ₂ : R₂ ⟶ X} (h₁ : IsRefinement Γ Φ ρ₁) (h₂ : IsRefinement Γ Φ ρ₂) :
    (h₁.uniqueIso h₂).inv ≫ ρ₁ = ρ₂ :=
  congrArg Quiver.Hom.unop
    ((isRefinement_iff_op.mp h₂).uniqueIso_inv_fac (isRefinement_iff_op.mp h₁))

end Refinements

section Bimorphisms

variable (C : Type u) [Category.{v} C]

/-- The morphism property of **bimorphisms** (`Mono f ∧ Epi f`) in a category `C`. -/
def bimorphisms : MorphismProperty C := monomorphisms C ⊓ epimorphisms C

/-- Definitional unfolding of `MorphismProperty.bimorphisms`. -/
theorem bimorphisms_def : bimorphisms C = monomorphisms C ⊓ epimorphisms C := by rfl

/-- Membership characterization for `MorphismProperty.bimorphisms`. -/
@[simp, grind =]
theorem bimorphisms_iff {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    bimorphisms C f ↔ Mono f ∧ Epi f := by
  simp [bimorphisms]

end Bimorphisms

end MorphismProperty

section NodalDecomposition

variable {C : Type u} [Category.{v} C]

/-- A **nodal decomposition** of a morphism `f : X ⟶ Y` factors `f` as `coim ≫ red ≫ im` where
`coim` is a strong epimorphism, `red` is a bimorphism (`Epi` and `Mono`), and `im` is a strong
monomorphism. -/
structure NodalDecomposition {X Y : C} (f : X ⟶ Y) where
  /-- The nodal coimage object `Coim_∞ f`. -/
  coimObj : C
  /-- The nodal image object `Im_∞ f`. -/
  imObj : C
  /-- The strong epimorphism `coim_∞ f : X ⟶ coimObj`. -/
  coim : X ⟶ coimObj
  /-- The reduced bimorphism `red_∞ f : coimObj ⟶ imObj`. -/
  red : coimObj ⟶ imObj
  /-- The strong monomorphism `im_∞ f : imObj ⟶ Y`. -/
  im : imObj ⟶ Y
  /-- `coim` is a strong epimorphism. -/
  strongEpi_coim : StrongEpi coim := by infer_instance
  /-- `red` is an epimorphism. -/
  epi_red : Epi red := by infer_instance
  /-- `red` is a monomorphism. -/
  mono_red : Mono red := by infer_instance
  /-- `im` is a strong monomorphism. -/
  strongMono_im : StrongMono im := by infer_instance
  /-- Three-factor nodal factorization `coim ≫ red ≫ im = f`. -/
  fac : coim ≫ red ≫ im = f

attribute [instance] NodalDecomposition.strongEpi_coim NodalDecomposition.epi_red
  NodalDecomposition.mono_red NodalDecomposition.strongMono_im
attribute [simp, reassoc] NodalDecomposition.fac

/-- A category `C` **has nodal decompositions** if every morphism in `C` admits at least one
`NodalDecomposition`. -/
class HasNodalDecomposition (C : Type u) [Category.{v} C] : Prop where
  /-- Existence of a nodal decomposition for every morphism. -/
  nonempty_nodalDecomposition : ∀ {X Y : C} (f : X ⟶ Y), Nonempty (NodalDecomposition f)

/-- **Uniqueness of the nodal coimage up to canonical isomorphism**: for any two nodal
decompositions `d₁, d₂` of `f : X ⟶ Y`, `d₁.coimObj ≅ d₂.coimObj` compatibly with `coim`. -/
noncomputable def NodalDecomposition.coimIso {X Y : C} {f : X ⟶ Y}
    (d₁ d₂ : NodalDecomposition f) : d₁.coimObj ≅ d₂.coimObj := by
  have hm₁ : Mono (d₁.red ≫ d₁.im) := mono_comp d₁.red d₁.im
  have hm₂ : Mono (d₂.red ≫ d₂.im) := mono_comp d₂.red d₂.im
  let sq₁₂ : CommSq d₂.coim d₁.coim (d₂.red ≫ d₂.im) (d₁.red ≫ d₁.im) :=
    ⟨by rw [d₂.fac, d₁.fac]⟩
  let sq₂₁ : CommSq d₁.coim d₂.coim (d₁.red ≫ d₁.im) (d₂.red ≫ d₂.im) :=
    ⟨by rw [d₁.fac, d₂.fac]⟩
  exact
    { hom := sq₁₂.lift
      inv := sq₂₁.lift
      hom_inv_id := (cancel_epi d₁.coim).mp (by simp)
      inv_hom_id := (cancel_epi d₂.coim).mp (by simp) }

/-- Compatibility `d₁.coim ≫ (d₁.coimIso d₂).hom = d₂.coim`. -/
@[simp, reassoc]
theorem NodalDecomposition.coim_coimIso_hom {X Y : C} {f : X ⟶ Y}
    (d₁ d₂ : NodalDecomposition f) :
    d₁.coim ≫ (d₁.coimIso d₂).hom = d₂.coim := by
  simp [NodalDecomposition.coimIso]

/-- **Uniqueness of the nodal image up to canonical isomorphism**: for any two nodal
decompositions `d₁, d₂` of `f : X ⟶ Y`, `d₁.imObj ≅ d₂.imObj` compatibly with `im`. -/
noncomputable def NodalDecomposition.imIso {X Y : C} {f : X ⟶ Y}
    (d₁ d₂ : NodalDecomposition f) : d₁.imObj ≅ d₂.imObj := by
  have he₁ : Epi (d₁.coim ≫ d₁.red) := epi_comp d₁.coim d₁.red
  have he₂ : Epi (d₂.coim ≫ d₂.red) := epi_comp d₂.coim d₂.red
  let sq₁₂ : CommSq (d₂.coim ≫ d₂.red) (d₁.coim ≫ d₁.red) d₂.im d₁.im :=
    ⟨by rw [Category.assoc, Category.assoc, d₂.fac, d₁.fac]⟩
  let sq₂₁ : CommSq (d₁.coim ≫ d₁.red) (d₂.coim ≫ d₂.red) d₁.im d₂.im :=
    ⟨by rw [Category.assoc, Category.assoc, d₁.fac, d₂.fac]⟩
  exact
    { hom := sq₁₂.lift
      inv := sq₂₁.lift
      hom_inv_id := (cancel_mono d₁.im).mp (by simp)
      inv_hom_id := (cancel_mono d₂.im).mp (by simp) }

/-- Compatibility `(d₁.imIso d₂).hom ≫ d₂.im = d₁.im`. -/
@[simp, reassoc]
theorem NodalDecomposition.imIso_hom_im {X Y : C} {f : X ⟶ Y}
    (d₁ d₂ : NodalDecomposition f) :
    (d₁.imIso d₂).hom ≫ d₂.im = d₁.im := by
  simp [NodalDecomposition.imIso]

/-- Non-trivial nodal decomposition of the arrow `(0 : Fin 2) ⟶ (1 : Fin 2)` in the thin preorder
category `Fin 2`, where `coim` and `im` are identities while `red` is a non-invertible
bimorphism. -/
def nodalDecompositionFin2ZeroToOne :
    NodalDecomposition (homOfLE (by decide : (0 : Fin 2) ≤ 1)) where
  coimObj := 0
  imObj := 1
  coim := 𝟙 0
  red := homOfLE (by decide : (0 : Fin 2) ≤ 1)
  im := 𝟙 1
  epi_red := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  mono_red := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  fac := by simp

/-- In `nodalDecompositionFin2ZeroToOne`, the reduced bimorphism `red` is genuinely not an
isomorphism, witnessing that `NodalDecomposition` does not collapse to two-factor `(StrongEpi,
Mono)` or `(Epi, StrongMono)` factorizations in non-balanced categories. -/
theorem not_isIso_red_nodalDecompositionFin2ZeroToOne :
    ¬ IsIso nodalDecompositionFin2ZeroToOne.red := by
  rintro ⟨⟨g, _, _⟩⟩
  have hle : (1 : Fin 2) ≤ 0 := leOfHom g
  omega

end NodalDecomposition

end CategoryTheory
