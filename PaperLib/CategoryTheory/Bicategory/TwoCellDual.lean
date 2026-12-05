module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Fin.Basic

/-!
# Two-Cell Dual Bicategories, Reflections, Coreflections, and Strict Lali/Rari Adjunctions

This module constructs the 2-cell dual bicategory `CategoryTheory.Bicategory.TwoCellOp B` (`Bᶜᵒ`)
obtained by reversing 2-morphisms while preserving objects and 1-morphisms, proves that `TwoCellOp`
preserves strictness (`Bicategory.Strict`), and develops the general 2-categorical theory of
reflections, coreflections, adjoint equivalences, and strict identity-counit / identity-unit
adjunctions (`lali`, `rari`, `rali`, `lari`) together with their fourfold dualities across `B`,
`Bᵒᵖ`, `Bᶜᵒ`, and `(Bᶜᵒ)ᵒᵖ`:

1. **Two-cell dual bicategory (`CategoryTheory.Bicategory.TwoCellOp`)**:
   reverses 2-cells while preserving 1-cell composition order, preserves `Bicategory.Strict`, and
   satisfies a strict involutive round-trip isomorphism (`doubleTo`, `doubleFrom`).
2. **Reflections, coreflections, and adjoint equivalences (`Bicategory.Adjunction.IsReflection`,
   `IsCoreflection`, `IsAdjointEquivalence`, `IsReflector`, `IsReflectionInclusion`,
   `IsCoreflector`, `IsCoreflectionInclusion`, `IsEquivalenceInverse`)**:
   defined in arbitrary bicategories, bridged to `Bicategory.Equivalence`, and transported across
   1-cell opposite `Bᵒᵖ` and 2-cell dual `TwoCellOp B`.
3. **Strict identity-counit and identity-unit adjunctions (`HasIdCounit`, `HasIdUnit`, `IsLali`,
   `IsRari`, `IsRali`, `IsLari`)**:
   defined in strict 2-categories (`[Bicategory.Strict B]`), shown to refine reflections and
   coreflections, shown to satisfy the fourfold `op`/`co`/`coop` duality table, and witnessed on
   nontrivial finite ordinal categories in `Cat`.

## Main declarations

* `CategoryTheory.Bicategory.TwoCellOp`, `CategoryTheory.Bicategory.TwoCellOp.instBicategory`,
  `CategoryTheory.Bicategory.TwoCellOp.instStrict`: 2-cell dual bicategory `Bᶜᵒ` and strictness.
* `CategoryTheory.Bicategory.Adjunction.IsReflection`,
  `CategoryTheory.Bicategory.Adjunction.IsCoreflection`,
  `CategoryTheory.Bicategory.Adjunction.IsAdjointEquivalence`,
  `CategoryTheory.Bicategory.IsReflector`, `CategoryTheory.Bicategory.IsReflectionInclusion`,
  `CategoryTheory.Bicategory.IsCoreflector`, `CategoryTheory.Bicategory.IsCoreflectionInclusion`,
  `CategoryTheory.Bicategory.IsEquivalenceInverse`: reflections, coreflections, and equivalences.
* `CategoryTheory.Bicategory.Adjunction.HasIdCounit`,
  `CategoryTheory.Bicategory.Adjunction.HasIdUnit`,
  `CategoryTheory.Bicategory.IsLali`, `CategoryTheory.Bicategory.IsRari`,
  `CategoryTheory.Bicategory.IsRali`, `CategoryTheory.Bicategory.IsLari`: strict `lali`, `rari`,
  `rali`, and `lari` 1-morphisms and their `op`/`co`/`coop` dualities.
-/

@[expose] public section

universe w v u

open Bicategory.Opposite
open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory Opposite

namespace CategoryTheory.Bicategory

/-- Object wrapper for the 2-cell dual bicategory `TwoCellOp B` (`Bᶜᵒ`), which has the same objects
and 1-morphisms as `B` (preserving 1-morphism composition direction) and reversed 2-morphisms. -/
@[ext]
structure TwoCellOp (B : Type u) where
  /-- Wrap an object of `B` as an object of `TwoCellOp B`. -/
  mk ::
  /-- Underlying object in `B`. -/
  as : B

namespace TwoCellOp

@[simp]
lemma mk_as {B : Type u} (a : TwoCellOp B) : mk a.as = a := rfl

section BicategoryInstance

variable {B : Type u} [Bicategory.{w, v} B]

/-- 1-morphism wrapper in `TwoCellOp B` around a 1-morphism `a.as ⟶ b.as` in `B`. -/
@[ext]
structure Hom₁ (a b : TwoCellOp B) where
  /-- Wrap `f : a.as ⟶ b.as` as a 1-morphism in `TwoCellOp B`. -/
  of ::
  /-- Underlying 1-morphism in `B`. -/
  unco : a.as ⟶ b.as

/-- `CategoryStruct` on `TwoCellOp B` preserving 1-morphism composition direction. -/
instance instCategoryStruct : CategoryStruct (TwoCellOp B) where
  Hom := Hom₁
  id a := ⟨𝟙 a.as⟩
  comp f g := ⟨f.unco ≫ g.unco⟩

@[simp] lemma id_unco (a : TwoCellOp B) : (𝟙 a : a ⟶ a).unco = 𝟙 a.as := rfl

@[simp] lemma comp_unco {a b c : TwoCellOp B} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).unco = f.unco ≫ g.unco := rfl

/-- 2-morphism wrapper in `TwoCellOp B` from `f` to `g`, reversing a 2-morphism `g.unco ⟶ f.unco`
in `B`. -/
@[ext]
structure Hom₂ {a b : TwoCellOp B} (f g : a ⟶ b) where
  /-- Wrap `η : g.unco ⟶ f.unco` as a 2-morphism `f ⟶ g` in `TwoCellOp B`. -/
  of₂ ::
  /-- Underlying reversed 2-morphism in `B`. -/
  unco₂ : g.unco ⟶ f.unco

/-- Hom-category on `a ⟶ b` in `TwoCellOp B` with reversed 2-morphisms of `B`. -/
instance instCategoryHom (a b : TwoCellOp B) : Category.{w} (a ⟶ b) where
  Hom := Hom₂
  id f := ⟨𝟙 f.unco⟩
  comp η θ := ⟨θ.unco₂ ≫ η.unco₂⟩
  id_comp η := Hom₂.ext (Category.comp_id η.unco₂)
  comp_id η := Hom₂.ext (Category.id_comp η.unco₂)
  assoc η θ κ := Hom₂.ext (Category.assoc κ.unco₂ θ.unco₂ η.unco₂).symm

@[simp] lemma id_unco₂ {a b : TwoCellOp B} (f : a ⟶ b) :
    (𝟙 f : f ⟶ f).unco₂ = 𝟙 f.unco := rfl

@[simp] lemma comp_unco₂ {a b : TwoCellOp B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).unco₂ = θ.unco₂ ≫ η.unco₂ := rfl

/-- Bicategory structure on `TwoCellOp B` (`Bᶜᵒ`) preserving 1-morphism composition direction and
reversing 2-morphisms. -/
instance instBicategory : Bicategory.{w, v} (TwoCellOp B) where
  toCategoryStruct := instCategoryStruct
  homCategory := instCategoryHom
  whiskerLeft {_ _ _} f {_ _} η := ⟨f.unco ◁ η.unco₂⟩
  whiskerRight {_ _ _} {_ _} η h := ⟨η.unco₂ ▷ h.unco⟩
  associator {_ _ _ _} f g h :=
    { hom := ⟨(α_ f.unco g.unco h.unco).inv⟩
      inv := ⟨(α_ f.unco g.unco h.unco).hom⟩
      hom_inv_id := Hom₂.ext (Iso.hom_inv_id (α_ f.unco g.unco h.unco))
      inv_hom_id := Hom₂.ext (Iso.inv_hom_id (α_ f.unco g.unco h.unco)) }
  leftUnitor {_ _} f :=
    { hom := ⟨(λ_ f.unco).inv⟩
      inv := ⟨(λ_ f.unco).hom⟩
      hom_inv_id := Hom₂.ext (Iso.hom_inv_id (λ_ f.unco))
      inv_hom_id := Hom₂.ext (Iso.inv_hom_id (λ_ f.unco)) }
  rightUnitor {_ _} f :=
    { hom := ⟨(ρ_ f.unco).inv⟩
      inv := ⟨(ρ_ f.unco).hom⟩
      hom_inv_id := Hom₂.ext (Iso.hom_inv_id (ρ_ f.unco))
      inv_hom_id := Hom₂.ext (Iso.inv_hom_id (ρ_ f.unco)) }
  whiskerLeft_id {_ _ _} f g := Hom₂.ext (Bicategory.whiskerLeft_id f.unco g.unco)
  whiskerLeft_comp {_ _ _} f {_ _ _} η θ :=
    Hom₂.ext (Bicategory.whiskerLeft_comp f.unco θ.unco₂ η.unco₂)
  id_whiskerLeft {_ _} {_ _} η := Hom₂.ext <| by
    simp only [id_unco, comp_unco₂, Bicategory.id_whiskerLeft, Category.assoc]
  comp_whiskerLeft {_ _ _ _} f g {_ _} η := Hom₂.ext <| by
    simp only [comp_unco, comp_unco₂, Bicategory.comp_whiskerLeft, Category.assoc]
  id_whiskerRight {_ _ _} f g := Hom₂.ext (Bicategory.id_whiskerRight f.unco g.unco)
  comp_whiskerRight {_ _ _} {_ _ _} η θ h :=
    Hom₂.ext (Bicategory.comp_whiskerRight θ.unco₂ η.unco₂ h.unco)
  whiskerRight_id {_ _} {_ _} η := Hom₂.ext <| by
    simp only [id_unco, comp_unco₂, Bicategory.whiskerRight_id, Category.assoc]
  whiskerRight_comp {_ _ _ _} {_ _} η g h := Hom₂.ext <| by
    simp only [comp_unco, comp_unco₂, Bicategory.whiskerRight_comp, Category.assoc]
  whisker_assoc {_ _ _ _} f {_ _} η h := Hom₂.ext <| by
    simp only [comp_unco₂, Bicategory.whisker_assoc, Category.assoc]
  whisker_exchange {_ _ _} {_ _} {_ _} η θ := Hom₂.ext <| by
    simp only [comp_unco₂]
    exact (Bicategory.whisker_exchange η.unco₂ θ.unco₂).symm
  pentagon {_ _ _ _ _} f g h i := Hom₂.ext <| by
    simp only [comp_unco, comp_unco₂, Category.assoc, Bicategory.pentagon_inv]
  triangle {_ b _} f g := Hom₂.ext <| by
    simp only [id_unco, comp_unco₂]
    rw [← cancel_mono ((α_ f.unco (𝟙 b.as) g.unco).hom ≫ f.unco ◁ (λ_ g.unco).hom)]
    calc
      (f.unco ◁ (λ_ g.unco).inv ≫ (α_ f.unco (𝟙 b.as) g.unco).inv) ≫
          ((α_ f.unco (𝟙 b.as) g.unco).hom ≫ f.unco ◁ (λ_ g.unco).hom)
        = 𝟙 _ := by simp
      _ = (ρ_ f.unco).inv ▷ g.unco ≫ (ρ_ f.unco).hom ▷ g.unco := by
        rw [← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight]
      _ = (ρ_ f.unco).inv ▷ g.unco ≫
          ((α_ f.unco (𝟙 b.as) g.unco).hom ≫ f.unco ◁ (λ_ g.unco).hom) := by
        rw [Bicategory.triangle]

/-- Wrap `f : a ⟶ b` in `B` as a 1-morphism `mk a ⟶ mk b` in `TwoCellOp B`. -/
abbrev ofHom {a b : B} (f : a ⟶ b) : mk a ⟶ mk b := ⟨f⟩

/-- Extract the underlying 1-morphism `a.as ⟶ b.as` in `B` from `f : a ⟶ b` in `TwoCellOp B`. -/
abbrev toHom {a b : TwoCellOp B} (f : a ⟶ b) : a.as ⟶ b.as := f.unco

/-- Wrap a reversed 2-morphism `η : g ⟶ f` in `B` as `ofHom f ⟶ ofHom g` in `TwoCellOp B`. -/
abbrev ofHom₂ {a b : B} {f g : a ⟶ b} (η : g ⟶ f) : ofHom f ⟶ ofHom g := ⟨η⟩

/-- Extract the underlying reversed 2-morphism `toHom g ⟶ toHom f` in `B` from `η : f ⟶ g`. -/
abbrev toHom₂ {a b : TwoCellOp B} {f g : a ⟶ b} (η : f ⟶ g) : toHom g ⟶ toHom f := η.unco₂

@[simp] lemma whiskerLeft_unco₂ {a b c : TwoCellOp B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (f ◁ η).unco₂ = f.unco ◁ η.unco₂ := rfl

@[simp] lemma whiskerRight_unco₂ {a b c : TwoCellOp B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (η ▷ h).unco₂ = η.unco₂ ▷ h.unco := rfl

@[simp] lemma associator_hom_unco₂ {a b c d : TwoCellOp B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom.unco₂ = (α_ f.unco g.unco h.unco).inv := rfl

@[simp] lemma associator_inv_unco₂ {a b c d : TwoCellOp B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv.unco₂ = (α_ f.unco g.unco h.unco).hom := rfl

@[simp] lemma leftUnitor_hom_unco₂ {a b : TwoCellOp B} (f : a ⟶ b) :
    (λ_ f).hom.unco₂ = (λ_ f.unco).inv := rfl

@[simp] lemma leftUnitor_inv_unco₂ {a b : TwoCellOp B} (f : a ⟶ b) :
    (λ_ f).inv.unco₂ = (λ_ f.unco).hom := rfl

@[simp] lemma rightUnitor_hom_unco₂ {a b : TwoCellOp B} (f : a ⟶ b) :
    (ρ_ f).hom.unco₂ = (ρ_ f.unco).inv := rfl

@[simp] lemma rightUnitor_inv_unco₂ {a b : TwoCellOp B} (f : a ⟶ b) :
    (ρ_ f).inv.unco₂ = (ρ_ f.unco).hom := rfl

lemma eqToHom_unco₂ {a b : TwoCellOp B} {f g : a ⟶ b} (h : f = g) :
    (eqToHom h).unco₂ = eqToHom (congrArg Hom₁.unco h.symm) := by
  cases h; rfl

lemma hom₁_ext {a b : TwoCellOp B} {f g : a ⟶ b} (h : f.unco = g.unco) : f = g :=
  Hom₁.ext h

/-- If `B` is a strict bicategory (a strict 2-category), then `TwoCellOp B` (`Bᶜᵒ`) is also
strict. -/
instance instStrict [Bicategory.Strict B] : Bicategory.Strict (TwoCellOp B) where
  id_comp f := hom₁_ext (Strict.id_comp f.unco)
  comp_id f := hom₁_ext (Strict.comp_id f.unco)
  assoc f g h := hom₁_ext (Strict.assoc f.unco g.unco h.unco)
  leftUnitor_eqToIso f := by
    apply Iso.ext
    apply Hom₂.ext
    change (λ_ f.unco).inv = (eqToHom (hom₁_ext (Strict.id_comp f.unco))).unco₂
    rw [Strict.leftUnitor_eqToIso, eqToIso.inv, eqToHom_unco₂]
  rightUnitor_eqToIso f := by
    apply Iso.ext
    apply Hom₂.ext
    change (ρ_ f.unco).inv = (eqToHom (hom₁_ext (Strict.comp_id f.unco))).unco₂
    rw [Strict.rightUnitor_eqToIso, eqToIso.inv, eqToHom_unco₂]
  associator_eqToIso f g h := by
    apply Iso.ext
    apply Hom₂.ext
    change (α_ f.unco g.unco h.unco).inv =
      (eqToHom (hom₁_ext (Strict.assoc f.unco g.unco h.unco))).unco₂
    rw [Strict.associator_eqToIso, eqToIso.inv, eqToHom_unco₂]

end BicategoryInstance

/-- Canonical strict pseudofunctor `B → TwoCellOp (TwoCellOp B)` witnessing `(Bᶜᵒ)ᶜᵒ ≅ B`. -/
def doubleTo (B : Type u) [Bicategory.{w, v} B] :
    StrictPseudofunctor B (TwoCellOp (TwoCellOp B)) :=
  StrictPseudofunctor.mk'
    { obj := fun a ↦ mk (mk a)
      map := fun f ↦ ofHom (ofHom f)
      map₂ := fun η ↦ ofHom₂ (ofHom₂ η)
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun _ _ ↦ rfl
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := by
        intro _ _ _ _ _ _ _
        apply Hom₂.ext; apply Hom₂.ext; simp
      map₂_whisker_right := by
        intro _ _ _ _ _ _ _
        apply Hom₂.ext; apply Hom₂.ext; simp
      map₂_left_unitor := by
        intro _ _ _
        apply Hom₂.ext; apply Hom₂.ext; simp
      map₂_right_unitor := by
        intro _ _ _
        apply Hom₂.ext; apply Hom₂.ext; simp
      map₂_associator := by
        intro _ _ _ _ _ _ _
        apply Hom₂.ext; apply Hom₂.ext; simp }

/-- Canonical strict pseudofunctor `TwoCellOp (TwoCellOp B) → B` inverse to `doubleTo B`. -/
def doubleFrom (B : Type u) [Bicategory.{w, v} B] :
    StrictPseudofunctor (TwoCellOp (TwoCellOp B)) B :=
  StrictPseudofunctor.mk'
    { obj := fun a ↦ a.as.as
      map := fun f ↦ toHom (toHom f)
      map₂ := fun η ↦ toHom₂ (toHom₂ η)
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun _ _ ↦ rfl
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := by intro _ _ _ _ _ _ _; simp
      map₂_whisker_right := by intro _ _ _ _ _ _ _; simp
      map₂_left_unitor := by intro _ _ _; simp
      map₂_right_unitor := by intro _ _ _; simp
      map₂_associator := by intro _ _ _ _ _ _ _; simp }

end TwoCellOp

lemma hom2_ext_strict {B : Type u} [Bicategory.{w, v} B] {a b : Bᵒᵖ} {f g : a ⟶ b}
    {η θ : f ⟶ g} (h : η.unop2 = θ.unop2) : η = θ := by
  cases η; cases θ; cases h; rfl

lemma unop2_eqToHom {B : Type u} [Bicategory.{w, v} B]
    {a b : Bᵒᵖ} {f g : a ⟶ b} (h : f = g) :
    (eqToHom h).unop2 = eqToHom (congrArg Quiver.Hom.unop h) := by
  cases h; rfl

/-- Scoped `Bicategory.Strict` instance on the 1-cell opposite bicategory `Bᵒᵖ` of a strict
bicategory `B`. -/
scoped instance instStrictOpposite {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] :
    Bicategory.Strict Bᵒᵖ where
  id_comp f := congrArg Quiver.Hom.op (Strict.comp_id f.unop)
  comp_id f := congrArg Quiver.Hom.op (Strict.id_comp f.unop)
  assoc f g h := congrArg Quiver.Hom.op (Strict.assoc h.unop g.unop f.unop).symm
  leftUnitor_eqToIso f := by
    apply Iso.ext
    apply hom2_ext_strict
    change (ρ_ f.unop).hom = (eqToHom (congrArg Quiver.Hom.op (Strict.comp_id f.unop))).unop2
    rw [Strict.rightUnitor_eqToIso, eqToIso.hom, unop2_eqToHom]
  rightUnitor_eqToIso f := by
    apply Iso.ext
    apply hom2_ext_strict
    change (λ_ f.unop).hom = (eqToHom (congrArg Quiver.Hom.op (Strict.id_comp f.unop))).unop2
    rw [Strict.leftUnitor_eqToIso, eqToIso.hom, unop2_eqToHom]
  associator_eqToIso f g h := by
    apply Iso.ext
    apply hom2_ext_strict
    change (α_ h.unop g.unop f.unop).inv =
      (eqToHom (congrArg Quiver.Hom.op (Strict.assoc h.unop g.unop f.unop).symm)).unop2
    rw [Strict.associator_eqToIso, eqToIso.inv, unop2_eqToHom]

/-! ### Reflections, Coreflections, Adjoint Equivalences, and Strict `lali`/`rari`/`rali`/`lari` -/

section ReflectionsAndLali

variable {B : Type u} [Bicategory.{w, v} B]

lemma hom2_ext_op {a b : Bᵒᵖ} {f g : a ⟶ b} {η θ : f ⟶ g}
    (h : η.unop2 = θ.unop2) : η = θ := by
  cases η; cases θ; cases h; rfl

namespace Adjunction

/-- An adjunction `adj : f ⊣ u` in a bicategory `B` is a *reflection* if its counit
`adj.counit : u ≫ f ⟶ 𝟙 b` is invertible. -/
def IsReflection {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) : Prop :=
  IsIso adj.counit

@[simp]
lemma isReflection_iff {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) :
    adj.IsReflection ↔ IsIso adj.counit := Iff.rfl

/-- An adjunction `adj : f ⊣ u` in a bicategory `B` is a *coreflection* if its unit
`adj.unit : 𝟙 a ⟶ f ≫ u` is invertible. -/
def IsCoreflection {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) : Prop :=
  IsIso adj.unit

@[simp]
lemma isCoreflection_iff {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) :
    adj.IsCoreflection ↔ IsIso adj.unit := Iff.rfl

/-- An adjunction `adj : f ⊣ u` in a bicategory `B` is an *adjoint equivalence* if both its unit
and its counit are invertible. -/
def IsAdjointEquivalence {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) : Prop :=
  IsIso adj.unit ∧ IsIso adj.counit

@[simp]
lemma isAdjointEquivalence_iff {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) :
    adj.IsAdjointEquivalence ↔ IsIso adj.unit ∧ IsIso adj.counit := Iff.rfl

lemma IsAdjointEquivalence.isReflection {a b : B} {f : a ⟶ b} {u : b ⟶ a} {adj : f ⊣ u}
    (h : adj.IsAdjointEquivalence) : adj.IsReflection := h.2

lemma IsAdjointEquivalence.isCoreflection {a b : B} {f : a ⟶ b} {u : b ⟶ a} {adj : f ⊣ u}
    (h : adj.IsAdjointEquivalence) : adj.IsCoreflection := h.1

/-- Promote an adjunction satisfying `IsAdjointEquivalence` to a `Bicategory.Equivalence`. -/
noncomputable def toEquivalence {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u)
    (h : adj.IsAdjointEquivalence) : a ≌ b :=
  have _ : IsIso adj.unit := h.1
  have _ : IsIso adj.counit := h.2
  { hom := f
    inv := u
    unit := asIso adj.unit
    counit := asIso adj.counit
    left_triangle := by ext; exact adj.left_triangle }

/-- Transport an adjunction `f ⊣ u` in `B` to `u.op ⊣ f.op` in the 1-cell dual `Bᵒᵖ`, keeping
`unit` and `counit` and swapping the left and right triangle identities. -/
def toOp {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) :
    (u.op : Opposite.op a ⟶ Opposite.op b) ⊣ f.op where
  unit := op2 adj.unit
  counit := op2 adj.counit
  left_triangle := hom2_ext_op <| by
    simpa [leftZigzag, rightZigzag, bicategoricalComp] using adj.right_triangle
  right_triangle := hom2_ext_op <| by
    simpa [leftZigzag, rightZigzag, bicategoricalComp] using adj.left_triangle

/-- Transport an adjunction `u ⊣ f` in `Bᵒᵖ` back to `f.unop ⊣ u.unop` in `B`. -/
def ofOp {a b : Bᵒᵖ} {u : a ⟶ b} {f : b ⟶ a} (adj : u ⊣ f) :
    f.unop ⊣ u.unop where
  unit := adj.unit.unop2
  counit := adj.counit.unop2
  left_triangle := by
    have h := congrArg Hom2.unop2 adj.right_triangle
    simpa [leftZigzag, rightZigzag, bicategoricalComp] using h
  right_triangle := by
    have h := congrArg Hom2.unop2 adj.left_triangle
    simpa [leftZigzag, rightZigzag, bicategoricalComp] using h

/-- Transport an adjunction `f ⊣ u` in `B` to `ofHom u ⊣ ofHom f` in the 2-cell dual
`TwoCellOp B`, exchanging the roles of `unit` and `counit`. -/
def toTwoCellOp {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) :
    TwoCellOp.ofHom u ⊣ TwoCellOp.ofHom f where
  unit := TwoCellOp.ofHom₂ adj.counit
  counit := TwoCellOp.ofHom₂ adj.unit
  left_triangle := TwoCellOp.Hom₂.ext <| by
    simpa [leftZigzag, rightZigzag, bicategoricalComp, Category.assoc] using adj.right_triangle
  right_triangle := TwoCellOp.Hom₂.ext <| by
    simpa [leftZigzag, rightZigzag, bicategoricalComp, Category.assoc] using adj.left_triangle

/-- Transport an adjunction `u ⊣ f` in `TwoCellOp B` back to `toHom f ⊣ toHom u` in `B`. -/
def ofTwoCellOp {a b : TwoCellOp B} {u : a ⟶ b} {f : b ⟶ a} (adj : u ⊣ f) :
    TwoCellOp.toHom f ⊣ TwoCellOp.toHom u where
  unit := TwoCellOp.toHom₂ adj.counit
  counit := TwoCellOp.toHom₂ adj.unit
  left_triangle := by
    have h := congrArg TwoCellOp.Hom₂.unco₂ adj.right_triangle
    simpa [leftZigzag, rightZigzag, bicategoricalComp, Category.assoc] using h
  right_triangle := by
    have h := congrArg TwoCellOp.Hom₂.unco₂ adj.left_triangle
    simpa [leftZigzag, rightZigzag, bicategoricalComp, Category.assoc] using h

lemma isReflection_toOp_iff {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) :
    adj.toOp.IsReflection ↔ adj.IsReflection := by
  simp only [IsReflection, toOp]
  constructor
  · rintro ⟨⟨inv₂, h1, h2⟩⟩
    exact ⟨⟨inv₂.unop2, congrArg Hom2.unop2 h1, congrArg Hom2.unop2 h2⟩⟩
  · rintro ⟨⟨inv₂, h1, h2⟩⟩
    exact ⟨⟨op2 inv₂, hom2_ext_op h1, hom2_ext_op h2⟩⟩

lemma isCoreflection_toOp_iff {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) :
    adj.toOp.IsCoreflection ↔ adj.IsCoreflection := by
  simp only [IsCoreflection, toOp]
  constructor
  · rintro ⟨⟨inv₂, h1, h2⟩⟩
    exact ⟨⟨inv₂.unop2, congrArg Hom2.unop2 h1, congrArg Hom2.unop2 h2⟩⟩
  · rintro ⟨⟨inv₂, h1, h2⟩⟩
    exact ⟨⟨op2 inv₂, hom2_ext_op h1, hom2_ext_op h2⟩⟩

lemma isCoreflection_toTwoCellOp_iff {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) :
    adj.toTwoCellOp.IsCoreflection ↔ adj.IsReflection := by
  simp only [IsCoreflection, IsReflection, toTwoCellOp]
  constructor
  · rintro ⟨⟨inv₂, h1, h2⟩⟩
    exact ⟨⟨inv₂.unco₂, congrArg TwoCellOp.Hom₂.unco₂ h2, congrArg TwoCellOp.Hom₂.unco₂ h1⟩⟩
  · rintro ⟨⟨inv₂, h1, h2⟩⟩
    exact ⟨⟨⟨inv₂⟩, TwoCellOp.Hom₂.ext h2, TwoCellOp.Hom₂.ext h1⟩⟩

lemma isReflection_toTwoCellOp_iff {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) :
    adj.toTwoCellOp.IsReflection ↔ adj.IsCoreflection := by
  simp only [IsCoreflection, IsReflection, toTwoCellOp]
  constructor
  · rintro ⟨⟨inv₂, h1, h2⟩⟩
    exact ⟨⟨inv₂.unco₂, congrArg TwoCellOp.Hom₂.unco₂ h2, congrArg TwoCellOp.Hom₂.unco₂ h1⟩⟩
  · rintro ⟨⟨inv₂, h1, h2⟩⟩
    exact ⟨⟨⟨inv₂⟩, TwoCellOp.Hom₂.ext h2, TwoCellOp.Hom₂.ext h1⟩⟩

/-- An adjunction `adj : f ⊣ u` has *identity counit* if `u ≫ f = 𝟙 b` and
`adj.counit = eqToHom h`. -/
def HasIdCounit {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) : Prop :=
  ∃ h : u ≫ f = 𝟙 b, adj.counit = eqToHom h

@[simp]
lemma hasIdCounit_iff {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) :
    adj.HasIdCounit ↔ ∃ h : u ≫ f = 𝟙 b, adj.counit = eqToHom h := Iff.rfl

/-- An adjunction `adj : f ⊣ u` has *identity unit* if `𝟙 a = f ≫ u` and
`adj.unit = eqToHom h`. -/
def HasIdUnit {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) : Prop :=
  ∃ h : 𝟙 a = f ≫ u, adj.unit = eqToHom h

@[simp]
lemma hasIdUnit_iff {a b : B} {f : a ⟶ b} {u : b ⟶ a} (adj : f ⊣ u) :
    adj.HasIdUnit ↔ ∃ h : 𝟙 a = f ≫ u, adj.unit = eqToHom h := Iff.rfl

lemma HasIdCounit.isReflection {a b : B} {f : a ⟶ b} {u : b ⟶ a}
    {adj : f ⊣ u} (h : adj.HasIdCounit) : adj.IsReflection := by
  rcases h with ⟨_, hc⟩
  rw [IsReflection, hc]
  infer_instance

lemma HasIdUnit.isCoreflection {a b : B} {f : a ⟶ b} {u : b ⟶ a}
    {adj : f ⊣ u} (h : adj.HasIdUnit) : adj.IsCoreflection := by
  rcases h with ⟨_, hu⟩
  rw [IsCoreflection, hu]
  infer_instance

end Adjunction

/-- Every `Bicategory.Equivalence` induces an adjunction satisfying `IsAdjointEquivalence`. -/
lemma Equivalence.isAdjointEquivalence_adj {a b : B} (e : a ≌ b) :
    e.adj.IsAdjointEquivalence := by
  refine ⟨?_, ?_⟩
  · change IsIso e.unit.hom
    infer_instance
  · change IsIso e.counit.hom
    infer_instance

/-- A 1-morphism `f : a ⟶ b` in a bicategory `B` is a *reflector* if it admits a right adjoint
`u : b ⟶ a` forming a reflection (`IsIso adj.counit`). -/
def IsReflector {a b : B} (f : a ⟶ b) : Prop :=
  ∃ (u : b ⟶ a) (adj : f ⊣ u), adj.IsReflection

@[simp]
lemma isReflector_iff {a b : B} (f : a ⟶ b) :
    IsReflector f ↔ ∃ (u : b ⟶ a) (adj : f ⊣ u), IsIso adj.counit := Iff.rfl

/-- A 1-morphism `u : b ⟶ a` in a bicategory `B` is a *reflection-inclusion* if it admits a left
adjoint `f : a ⟶ b` forming a reflection (`IsIso adj.counit`). -/
def IsReflectionInclusion {a b : B} (u : b ⟶ a) : Prop :=
  ∃ (f : a ⟶ b) (adj : f ⊣ u), adj.IsReflection

@[simp]
lemma isReflectionInclusion_iff {a b : B} (u : b ⟶ a) :
    IsReflectionInclusion u ↔ ∃ (f : a ⟶ b) (adj : f ⊣ u), IsIso adj.counit := Iff.rfl

/-- A 1-morphism `u : b ⟶ a` in a bicategory `B` is a *coreflector* if it admits a left adjoint
`f : a ⟶ b` forming a coreflection (`IsIso adj.unit`). -/
def IsCoreflector {a b : B} (u : b ⟶ a) : Prop :=
  ∃ (f : a ⟶ b) (adj : f ⊣ u), adj.IsCoreflection

@[simp]
lemma isCoreflector_iff {a b : B} (u : b ⟶ a) :
    IsCoreflector u ↔ ∃ (f : a ⟶ b) (adj : f ⊣ u), IsIso adj.unit := Iff.rfl

/-- A 1-morphism `f : a ⟶ b` in a bicategory `B` is a *coreflection-inclusion* if it admits a right
adjoint `u : b ⟶ a` forming a coreflection (`IsIso adj.unit`). -/
def IsCoreflectionInclusion {a b : B} (f : a ⟶ b) : Prop :=
  ∃ (u : b ⟶ a) (adj : f ⊣ u), adj.IsCoreflection

@[simp]
lemma isCoreflectionInclusion_iff {a b : B} (f : a ⟶ b) :
    IsCoreflectionInclusion f ↔ ∃ (u : b ⟶ a) (adj : f ⊣ u), IsIso adj.unit := Iff.rfl

/-- A 1-morphism `f : a ⟶ b` is an *equivalence inverse* to `u : b ⟶ a` if there is an adjoint
equivalence `adj : f ⊣ u` (`IsIso adj.unit ∧ IsIso adj.counit`). -/
def IsEquivalenceInverse {a b : B} (f : a ⟶ b) (u : b ⟶ a) : Prop :=
  ∃ adj : f ⊣ u, adj.IsAdjointEquivalence

@[simp]
lemma isEquivalenceInverse_iff {a b : B} (f : a ⟶ b) (u : b ⟶ a) :
    IsEquivalenceInverse f u ↔ ∃ adj : f ⊣ u, IsIso adj.unit ∧ IsIso adj.counit := Iff.rfl

/-- A 1-morphism `f : a ⟶ b` is a *lali* (left adjoint-left inverse) if `f ⊣ u` for some
`u : b ⟶ a` with `u ≫ f = 𝟙 b` and identity counit. -/
def IsLali {a b : B} (f : a ⟶ b) : Prop :=
  ∃ (u : b ⟶ a) (adj : f ⊣ u), adj.HasIdCounit

@[simp]
lemma isLali_iff {a b : B} (f : a ⟶ b) :
    IsLali f ↔ ∃ (u : b ⟶ a) (adj : f ⊣ u) (h : u ≫ f = 𝟙 b), adj.counit = eqToHom h := Iff.rfl

/-- A 1-morphism `u : b ⟶ a` is a *rari* (right adjoint-right inverse) if `f ⊣ u` for some
`f : a ⟶ b` with `u ≫ f = 𝟙 b` and identity counit. -/
def IsRari {a b : B} (u : b ⟶ a) : Prop :=
  ∃ (f : a ⟶ b) (adj : f ⊣ u), adj.HasIdCounit

@[simp]
lemma isRari_iff {a b : B} (u : b ⟶ a) :
    IsRari u ↔ ∃ (f : a ⟶ b) (adj : f ⊣ u) (h : u ≫ f = 𝟙 b), adj.counit = eqToHom h := Iff.rfl

/-- A 1-morphism `u : b ⟶ a` is a *rali* (right adjoint-left inverse) if `f ⊣ u` for some
`f : a ⟶ b` with `𝟙 a = f ≫ u` and identity unit. -/
def IsRali {a b : B} (u : b ⟶ a) : Prop :=
  ∃ (f : a ⟶ b) (adj : f ⊣ u), adj.HasIdUnit

@[simp]
lemma isRali_iff {a b : B} (u : b ⟶ a) :
    IsRali u ↔ ∃ (f : a ⟶ b) (adj : f ⊣ u) (h : 𝟙 a = f ≫ u), adj.unit = eqToHom h := Iff.rfl

/-- A 1-morphism `f : a ⟶ b` is a *lari* (left adjoint-right inverse) if `f ⊣ u` for some
`u : b ⟶ a` with `𝟙 a = f ≫ u` and identity unit. -/
def IsLari {a b : B} (f : a ⟶ b) : Prop :=
  ∃ (u : b ⟶ a) (adj : f ⊣ u), adj.HasIdUnit

@[simp]
lemma isLari_iff {a b : B} (f : a ⟶ b) :
    IsLari f ↔ ∃ (f' : b ⟶ a) (adj : f ⊣ f') (h : 𝟙 a = f ≫ f'), adj.unit = eqToHom h := Iff.rfl

lemma IsLali.isReflector {a b : B} {f : a ⟶ b} (h : IsLali f) :
    IsReflector f := by
  rcases h with ⟨u, adj, hc⟩
  exact ⟨u, adj, hc.isReflection⟩

lemma IsRari.isReflectionInclusion {a b : B} {u : b ⟶ a} (h : IsRari u) :
    IsReflectionInclusion u := by
  rcases h with ⟨f, adj, hc⟩
  exact ⟨f, adj, hc.isReflection⟩

lemma IsRali.isCoreflector {a b : B} {u : b ⟶ a} (h : IsRali u) :
    IsCoreflector u := by
  rcases h with ⟨f, adj, hu⟩
  exact ⟨f, adj, hu.isCoreflection⟩

lemma IsLari.isCoreflectionInclusion {a b : B} {f : a ⟶ b} (h : IsLari f) :
    IsCoreflectionInclusion f := by
  rcases h with ⟨u, adj, hu⟩
  exact ⟨u, adj, hu.isCoreflection⟩

/-! ### Fourfold `op` / `co` / `coop` Dualities -/

/-- A 1-morphism `f` in `B` is a reflector if and only if `f.op` is a reflection-inclusion in
`Bᵒᵖ`. -/
theorem isReflector_iff_op_isReflectionInclusion {a b : B} (f : a ⟶ b) :
    IsReflector f ↔ IsReflectionInclusion (f.op : Opposite.op b ⟶ Opposite.op a) := by
  constructor
  · rintro ⟨u, adj, h⟩
    exact ⟨u.op, adj.toOp, (adj.isReflection_toOp_iff).mpr h⟩
  · rintro ⟨u, adj, h⟩
    refine ⟨u.unop, adj.ofOp, ?_⟩
    have hop : adj.ofOp.toOp = adj := by ext <;> exact hom2_ext_op rfl
    rw [← adj.ofOp.isReflection_toOp_iff, hop]
    exact h

/-- A 1-morphism `f` in `B` is a reflector if and only if `TwoCellOp.ofHom f` is a coreflector in
`TwoCellOp B` (`Bᶜᵒ`). -/
theorem isReflector_iff_twoCellOp_isCoreflector {a b : B} (f : a ⟶ b) :
    IsReflector f ↔ IsCoreflector (TwoCellOp.ofHom f) := by
  constructor
  · rintro ⟨u, adj, h⟩
    exact ⟨TwoCellOp.ofHom u, adj.toTwoCellOp, (adj.isCoreflection_toTwoCellOp_iff).mpr h⟩
  · rintro ⟨u, adj, ⟨⟨inv₂, h1, h2⟩⟩⟩
    exact ⟨TwoCellOp.toHom u, adj.ofTwoCellOp,
      ⟨⟨inv₂.unco₂, congrArg TwoCellOp.Hom₂.unco₂ h2, congrArg TwoCellOp.Hom₂.unco₂ h1⟩⟩⟩

/-- A 1-morphism `f` in `B` is a reflector if and only if `(TwoCellOp.ofHom f).op` is a
coreflection-inclusion in `(TwoCellOp B)ᵒᵖ` (`Bᶜᵒᵒᵖ`). -/
theorem isReflector_iff_twoCellOp_op_isCoreflectionInclusion {a b : B} (f : a ⟶ b) :
    IsReflector f ↔ IsCoreflectionInclusion ((TwoCellOp.ofHom f).op :
      Opposite.op (TwoCellOp.mk b) ⟶ Opposite.op (TwoCellOp.mk a)) := by
  rw [isReflector_iff_twoCellOp_isCoreflector]
  constructor
  · rintro ⟨u, adj, h⟩
    exact ⟨u.op, adj.toOp, (adj.isCoreflection_toOp_iff).mpr h⟩
  · rintro ⟨u, adj, ⟨⟨inv₂, h1, h2⟩⟩⟩
    exact ⟨u.unop, adj.ofOp,
      ⟨⟨inv₂.unop2, congrArg Hom2.unop2 h1, congrArg Hom2.unop2 h2⟩⟩⟩

section StrictDualities

/-- A 1-morphism `f` in `B` is a `lali` if and only if `f.op` is a `rari` in `Bᵒᵖ`. -/
theorem isLali_iff_op_isRari {a b : B} (f : a ⟶ b) :
    IsLali f ↔ IsRari (f.op : Opposite.op b ⟶ Opposite.op a) := by
  constructor
  · rintro ⟨u, adj, huf, hc⟩
    have hfu : f.op ≫ u.op = 𝟙 (Opposite.op b) := congrArg Quiver.Hom.op huf
    refine ⟨u.op, adj.toOp, hfu, hom2_ext_op ?_⟩
    change adj.counit = (eqToHom hfu).unop2
    rw [hc, unop2_eqToHom]
  · rintro ⟨u, adj, hfu, hc⟩
    have huf : u.unop ≫ f = 𝟙 b := congrArg Quiver.Hom.unop hfu
    refine ⟨u.unop, adj.ofOp, huf, ?_⟩
    change adj.counit.unop2 = eqToHom huf
    rw [hc, unop2_eqToHom]

/-- A 1-morphism `f` in `B` is a `lali` if and only if `TwoCellOp.ofHom f` is a `rali` in
`TwoCellOp B` (`Bᶜᵒ`). -/
theorem isLali_iff_twoCellOp_isRali {a b : B} (f : a ⟶ b) :
    IsLali f ↔ IsRali (TwoCellOp.ofHom f) := by
  constructor
  · rintro ⟨u, adj, huf, hc⟩
    have hco : 𝟙 (TwoCellOp.mk b) = TwoCellOp.ofHom u ≫ TwoCellOp.ofHom f :=
      TwoCellOp.Hom₁.ext huf.symm
    refine ⟨TwoCellOp.ofHom u, adj.toTwoCellOp, hco, TwoCellOp.Hom₂.ext ?_⟩
    change adj.counit = (eqToHom hco).unco₂
    rw [hc, TwoCellOp.eqToHom_unco₂]
  · rintro ⟨u, adj, hco, hu⟩
    have huf : TwoCellOp.toHom u ≫ f = 𝟙 b := (congrArg TwoCellOp.Hom₁.unco hco).symm
    refine ⟨TwoCellOp.toHom u, adj.ofTwoCellOp, huf, ?_⟩
    change adj.unit.unco₂ = eqToHom huf
    rw [hu, TwoCellOp.eqToHom_unco₂]

/-- A 1-morphism `f` in `B` is a `lali` if and only if `(TwoCellOp.ofHom f).op` is a `lari` in
`(TwoCellOp B)ᵒᵖ` (`Bᶜᵒᵒᵖ`). -/
theorem isLali_iff_twoCellOp_op_isLari {a b : B} (f : a ⟶ b) :
    IsLali f ↔ IsLari ((TwoCellOp.ofHom f).op :
      Opposite.op (TwoCellOp.mk b) ⟶ Opposite.op (TwoCellOp.mk a)) := by
  rw [isLali_iff_twoCellOp_isRali]
  constructor
  · rintro ⟨u, adj, hco, hu⟩
    have hop : 𝟙 (Opposite.op (TwoCellOp.mk b)) = (TwoCellOp.ofHom f).op ≫ u.op :=
      congrArg Quiver.Hom.op hco
    refine ⟨u.op, adj.toOp, hop, hom2_ext_op ?_⟩
    change adj.unit = (eqToHom hop).unop2
    rw [hu, unop2_eqToHom]
  · rintro ⟨u, adj, hop, hu⟩
    have hco : 𝟙 (TwoCellOp.mk b) = u.unop ≫ TwoCellOp.ofHom f :=
      congrArg Quiver.Hom.unop hop
    refine ⟨u.unop, adj.ofOp, hco, ?_⟩
    change adj.unit.unop2 = eqToHom hco
    rw [hu, unop2_eqToHom]

end StrictDualities

/-! ### Non-Degenerate Witnesses in `Cat` -/

private def fin2ToUnit : Fin 2 ⥤ Discrete PUnit.{1} :=
  (Functor.const (Fin 2)).obj ⟨PUnit.unit⟩

private def unitToFin2Zero : Discrete PUnit.{1} ⥤ Fin 2 :=
  (Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)

private def unitToFin2One : Discrete PUnit.{1} ⥤ Fin 2 :=
  (Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2)

private def unitZeroAdjFin2 : unitToFin2Zero ⊣ fin2ToUnit where
  unit := { app := fun _ ↦ 𝟙 _ }
  counit := { app := fun i ↦ homOfLE (Fin.zero_le i) }

private def fin2AdjUnitOne : fin2ToUnit ⊣ unitToFin2One where
  unit := { app := fun i ↦ homOfLE (Fin.le_last i) }
  counit := { app := fun _ ↦ 𝟙 _ }

/-- On `Cat.{0, 0}`, the walking arrow category `Fin 2` admits a strict `lali`
`Cat.of (Fin 2) ⟶ Cat.of (Discrete PUnit)` that is not a coreflection-inclusion (hence not an
equivalence), with right adjoint `unitToFin2One` (`IsRari`), and a distinct left adjoint
`unitToFin2Zero` (`IsLari`) whose right adjoint `fin2ToUnit` is simultaneously `IsRali`. -/
theorem exists_nontrivial_cat_lali_rari_lari :
    ∃ (A B : Cat.{0, 0}) (p : A ⟶ B) (i₀ i₁ : B ⟶ A),
      i₀ ≠ i₁ ∧ IsLali p ∧ IsRali p ∧ IsRari i₁ ∧ IsLari i₀ ∧ ¬ IsCoreflectionInclusion p := by
  refine ⟨Cat.of (Fin 2), Cat.of (Discrete PUnit.{1}),
    fin2ToUnit.toCatHom, unitToFin2Zero.toCatHom, unitToFin2One.toCatHom, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : unitToFin2Zero.obj ⟨PUnit.unit⟩ = unitToFin2One.obj ⟨PUnit.unit⟩ :=
      congrArg (fun F : Cat.of (Discrete PUnit.{1}) ⟶ Cat.of (Fin 2) ↦
        F.toFunctor.obj ⟨PUnit.unit⟩) h
    exact Fin.zero_ne_one h0
  · exact ⟨unitToFin2One.toCatHom, fin2AdjUnitOne.toCat, rfl, rfl⟩
  · exact ⟨unitToFin2Zero.toCatHom, unitZeroAdjFin2.toCat, rfl, rfl⟩
  · exact ⟨fin2ToUnit.toCatHom, fin2AdjUnitOne.toCat, rfl, rfl⟩
  · exact ⟨fin2ToUnit.toCatHom, unitZeroAdjFin2.toCat, rfl, rfl⟩
  · rintro ⟨q, adj, hunit⟩
    rcases hunit with ⟨inv₂, _, h2⟩
    let η : 𝟭 (Fin 2) ⟶ fin2ToUnit ⋙ q.toFunctor := adj.unit.toNatTrans
    let ηInv : fin2ToUnit ⋙ q.toFunctor ⟶ 𝟭 (Fin 2) := inv₂.toNatTrans
    have h10 : (1 : Fin 2) ⟶ (0 : Fin 2) :=
      η.app (1 : Fin 2) ≫ ηInv.app (0 : Fin 2)
    exact Nat.not_succ_le_zero 0 (leOfHom h10)

end ReflectionsAndLali

end CategoryTheory.Bicategory
