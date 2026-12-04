module

public import PaperLib.CategoryTheory.Dagger.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Dagger Monoidal, Braided, Symmetric, and Compact Closed Categories

This module develops monoidal, braided, symmetric, and compact closed structures on dagger
categories (`DaggerCategory`), together with their opposite-category duality, relational
realization `RelProd` (the category of sets and relations under Cartesian product), and a
non-monoidal separation witness showing that arbitrary monoidal and dagger structures on the same
category need not satisfy dagger-monoidal coherence.

## Main declarations

- `CategoryTheory.DaggerCategory.IsDaggerProj`: self-adjoint idempotent endomorphisms
  (`isDaggerProj_def`, `isDaggerProj_iff`, `IsDaggerProj.tensorHom`).
- `CategoryTheory.DaggerMonoidalCategory`: compatibility of dagger with tensor products and
  unitarity of the associator and left/right unitors.
- `CategoryTheory.DaggerBraidedCategory`: unitarity of the braiding in a braided dagger monoidal
  category, with symmetric specialization and `braiding_hom_dagger_eq_swap`.
- `CategoryTheory.DaggerCompactClosed`: compatibility `(η_ X Xᘁ)† = (β_ X Xᘁ).hom ≫ ε_ X Xᘁ`
  between dagger, braiding, and duality pairings in a symmetric right-rigid dagger category.
- `CategoryTheory.DaggerMonoidalCategory.instOpposite`,
  `CategoryTheory.DaggerBraidedCategory.instOpposite`: opposite-category duality instances.
- `CategoryTheory.RelProd`: concrete dagger compact closed category of types and binary relations
  under Cartesian product (`RelProd.instDaggerCompactClosed`).
- `CategoryTheory.SingleObjIntTwisted.not_daggerMonoidal_singleObjIntTwisted`: concrete separation
  witness on `SingleObjIntTwisted` where `DaggerCategory` and `MonoidalCategory` coexist without
  `DaggerMonoidalCategory`.
-/

@[expose] public section

namespace CategoryTheory

open MonoidalCategory BraidedCategory DaggerCategory ExactPairing

universe v u

section DaggerProjections

variable {C : Type u} [DaggerCategory.{v} C]

/-- An endomorphism `p : X ⟶ X` in a dagger category is a *dagger projection* if it is
self-adjoint (`p† = p`) and idempotent (`p ≫ p = p`). -/
structure DaggerCategory.IsDaggerProj {X : C} (p : X ⟶ X) : Prop where
  /-- The endomorphism is self-adjoint (`p† = p`). -/
  selfAdjoint : IsSelfAdjoint p
  /-- The endomorphism is idempotent (`p ≫ p = p`). -/
  idem : p ≫ p = p

/-- Definitional characterization of `DaggerCategory.IsDaggerProj`. -/
lemma DaggerCategory.isDaggerProj_def {X : C} (p : X ⟶ X) :
    IsDaggerProj p ↔ p† = p ∧ p ≫ p = p :=
  ⟨fun h ↦ ⟨h.selfAdjoint, h.idem⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Equational characterization of `DaggerCategory.IsDaggerProj`. -/
@[simp, grind =]
lemma DaggerCategory.isDaggerProj_iff {X : C} (p : X ⟶ X) :
    IsDaggerProj p ↔ p† = p ∧ p ≫ p = p :=
  isDaggerProj_def p

end DaggerProjections

section DaggerMonoidal

/-- A monoidal dagger category has a dagger preserving tensor products (`(f ⊗ₘ g)† = f† ⊗ₘ g†`)
and unitary associators and unitors. -/
class DaggerMonoidalCategory (C : Type u) [DaggerCategory.{v} C] [MonoidalCategory C] :
    Prop where
  /-- Dagger commutes with the monoidal tensor product of morphisms. -/
  tensorHom_dagger {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) : (f ⊗ₘ g)† = f† ⊗ₘ g†
  /-- Every associator isomorphism is unitary. -/
  unitary_associator (X Y Z : C) : IsUnitary (α_ X Y Z).hom
  /-- Every left unitor isomorphism is unitary. -/
  unitary_leftUnitor (X : C) : IsUnitary (λ_ X).hom
  /-- Every right unitor isomorphism is unitary. -/
  unitary_rightUnitor (X : C) : IsUnitary (ρ_ X).hom

attribute [simp] DaggerMonoidalCategory.tensorHom_dagger

variable {C : Type u} [DaggerCategory.{v} C] [MonoidalCategory C] [DaggerMonoidalCategory C]

lemma whiskerLeft_dagger (X : C) {Y Z : C} (f : Y ⟶ Z) : (X ◁ f)† = X ◁ f† := by
  rw [← MonoidalCategory.id_tensorHom, DaggerMonoidalCategory.tensorHom_dagger, dagger_id,
    MonoidalCategory.id_tensorHom]

lemma whiskerRight_dagger {X Y : C} (f : X ⟶ Y) (Z : C) : (f ▷ Z)† = f† ▷ Z := by
  rw [← MonoidalCategory.tensorHom_id, DaggerMonoidalCategory.tensorHom_dagger, dagger_id,
    MonoidalCategory.tensorHom_id]

attribute [simp] whiskerLeft_dagger whiskerRight_dagger

lemma associator_inv_eq_dagger (X Y Z : C) : (α_ X Y Z).inv = (α_ X Y Z).hom† :=
  (Iso.inv_ext' (DaggerMonoidalCategory.unitary_associator X Y Z).1).symm

lemma leftUnitor_inv_eq_dagger (X : C) : (λ_ X).inv = (λ_ X).hom† :=
  (Iso.inv_ext' (DaggerMonoidalCategory.unitary_leftUnitor X).1).symm

lemma rightUnitor_inv_eq_dagger (X : C) : (ρ_ X).inv = (ρ_ X).hom† :=
  (Iso.inv_ext' (DaggerMonoidalCategory.unitary_rightUnitor X).1).symm

lemma DaggerCategory.IsUnitary.tensorHom {W X Y Z : C} {u : W ⟶ X} {v : Y ⟶ Z}
    (hu : IsUnitary u) (hv : IsUnitary v) : IsUnitary (u ⊗ₘ v) :=
  ⟨by rw [DaggerMonoidalCategory.tensorHom_dagger, MonoidalCategory.tensorHom_comp_tensorHom,
        hu.1, hv.1, MonoidalCategory.id_tensorHom_id],
   by rw [DaggerMonoidalCategory.tensorHom_dagger, MonoidalCategory.tensorHom_comp_tensorHom,
        hu.2, hv.2, MonoidalCategory.id_tensorHom_id]⟩

lemma DaggerCategory.IsUnitary.whiskerLeft (X : C) {Y Z : C} {u : Y ⟶ Z} (hu : IsUnitary u) :
    IsUnitary (X ◁ u) := by
  rw [← MonoidalCategory.id_tensorHom]
  exact (IsUnitary.id X).tensorHom hu

lemma DaggerCategory.IsUnitary.whiskerRight {X Y : C} {u : X ⟶ Y} (hu : IsUnitary u) (Z : C) :
    IsUnitary (u ▷ Z) := by
  rw [← MonoidalCategory.tensorHom_id]
  exact hu.tensorHom (IsUnitary.id Z)

lemma DaggerCategory.IsSelfAdjoint.tensorHom {X Y : C} {f : X ⟶ X} {g : Y ⟶ Y}
    (hf : IsSelfAdjoint f) (hg : IsSelfAdjoint g) : IsSelfAdjoint (f ⊗ₘ g) := by
  rw [isSelfAdjoint_iff, DaggerMonoidalCategory.tensorHom_dagger, hf, hg]

lemma DaggerCategory.IsDaggerProj.tensorHom {X Y : C} {p : X ⟶ X} {q : Y ⟶ Y}
    (hp : IsDaggerProj p) (hq : IsDaggerProj q) : IsDaggerProj (p ⊗ₘ q) where
  selfAdjoint := DaggerCategory.IsSelfAdjoint.tensorHom hp.selfAdjoint hq.selfAdjoint
  idem := by rw [MonoidalCategory.tensorHom_comp_tensorHom, hp.idem, hq.idem]

end DaggerMonoidal

section DaggerBraided

/-- A braided dagger monoidal category is a dagger monoidal category equipped with a unitary
braiding isomorphism. -/
class DaggerBraidedCategory (C : Type u) [DaggerCategory.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : Prop extends DaggerMonoidalCategory C where
  /-- Every braiding isomorphism is unitary. -/
  unitary_braiding (X Y : C) : IsUnitary (β_ X Y).hom

lemma braiding_inv_eq_dagger {C : Type u} [DaggerCategory.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [DaggerBraidedCategory C] (X Y : C) :
    (β_ X Y).inv = (β_ X Y).hom† :=
  (Iso.inv_ext' (DaggerBraidedCategory.unitary_braiding X Y).1).symm

lemma braiding_hom_dagger_eq_swap {C : Type u} [DaggerCategory.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [DaggerBraidedCategory C] (X Y : C) :
    (β_ X Y).hom† = (β_ Y X).hom := by
  rw [← braiding_inv_eq_dagger, SymmetricCategory.braiding_swap_eq_inv_braiding]

end DaggerBraided

section DaggerCompactClosed

/-- A dagger compact closed category is a symmetric right-rigid dagger braided category in which
the dagger of each coevaluation equals the composition of the braiding with the evaluation:
`(η_ X Xᘁ)† = (β_ X Xᘁ).hom ≫ ε_ X Xᘁ`. -/
class DaggerCompactClosed (C : Type u) [DaggerCategory.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [RightRigidCategory C] : Prop extends DaggerBraidedCategory C where
  /-- Compatibility between coevaluation, braiding, and evaluation under dagger. -/
  dagger_coevaluation (X : C) : (η_ X Xᘁ)† = (β_ X Xᘁ).hom ≫ ε_ X Xᘁ

variable {C : Type u} [DaggerCategory.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C] [DaggerCompactClosed C]

lemma evaluation_eq_braiding_comp_dagger_coevaluation (X : C) :
    ε_ X Xᘁ = (β_ Xᘁ X).hom ≫ (η_ X Xᘁ)† := by
  rw [DaggerCompactClosed.dagger_coevaluation, SymmetricCategory.symmetry_assoc]

lemma dagger_evaluation (X : C) : (ε_ X Xᘁ)† = η_ X Xᘁ ≫ (β_ X Xᘁ).hom := by
  rw [evaluation_eq_braiding_comp_dagger_coevaluation, dagger_comp, dagger_dagger,
    braiding_hom_dagger_eq_swap]

end DaggerCompactClosed

section Opposite

instance DaggerMonoidalCategory.instOpposite {C : Type u} [DaggerCategory.{v} C]
    [MonoidalCategory C] [DaggerMonoidalCategory C] : DaggerMonoidalCategory Cᵒᵖ where
  tensorHom_dagger f g :=
    Quiver.Hom.unop_inj (DaggerMonoidalCategory.tensorHom_dagger f.unop g.unop)
  unitary_associator X Y Z := by
    refine ⟨Quiver.Hom.unop_inj ?_, Quiver.Hom.unop_inj ?_⟩
    · simp only [unop_comp, Opposite.unop_dagger, unop_hom_associator, unop_id]
      rw [associator_inv_eq_dagger, dagger_dagger]
      exact (DaggerMonoidalCategory.unitary_associator X.unop Y.unop Z.unop).1
    · simp only [unop_comp, Opposite.unop_dagger, unop_hom_associator, unop_id]
      rw [associator_inv_eq_dagger, dagger_dagger]
      exact (DaggerMonoidalCategory.unitary_associator X.unop Y.unop Z.unop).2
  unitary_leftUnitor X := by
    refine ⟨Quiver.Hom.unop_inj ?_, Quiver.Hom.unop_inj ?_⟩
    · simp only [unop_comp, Opposite.unop_dagger, unop_hom_leftUnitor, unop_id]
      rw [leftUnitor_inv_eq_dagger, dagger_dagger]
      exact (DaggerMonoidalCategory.unitary_leftUnitor X.unop).1
    · simp only [unop_comp, Opposite.unop_dagger, unop_hom_leftUnitor, unop_id]
      rw [leftUnitor_inv_eq_dagger, dagger_dagger]
      exact (DaggerMonoidalCategory.unitary_leftUnitor X.unop).2
  unitary_rightUnitor X := by
    refine ⟨Quiver.Hom.unop_inj ?_, Quiver.Hom.unop_inj ?_⟩
    · simp only [unop_comp, Opposite.unop_dagger, unop_hom_rightUnitor, unop_id]
      rw [rightUnitor_inv_eq_dagger, dagger_dagger]
      exact (DaggerMonoidalCategory.unitary_rightUnitor X.unop).1
    · simp only [unop_comp, Opposite.unop_dagger, unop_hom_rightUnitor, unop_id]
      rw [rightUnitor_inv_eq_dagger, dagger_dagger]
      exact (DaggerMonoidalCategory.unitary_rightUnitor X.unop).2

instance DaggerBraidedCategory.instOpposite {C : Type u} [DaggerCategory.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [DaggerBraidedCategory C] :
    DaggerBraidedCategory Cᵒᵖ where
  unitary_braiding X Y := by
    refine ⟨Quiver.Hom.unop_inj ?_, Quiver.Hom.unop_inj ?_⟩
    · change (β_ Y.unop X.unop).hom† ≫ (β_ Y.unop X.unop).hom = _
      exact (DaggerBraidedCategory.unitary_braiding Y.unop X.unop).2
    · change (β_ Y.unop X.unop).hom ≫ (β_ Y.unop X.unop).hom† = _
      exact (DaggerBraidedCategory.unitary_braiding Y.unop X.unop).1

end Opposite

section RelProd

/-- Types with binary relations as morphisms and Cartesian product as symmetric monoidal tensor,
providing a canonical non-degenerate dagger compact closed category. -/
@[ext]
structure RelProd : Type (u + 1) where
  /-- Underlying type. -/
  as : Type u

namespace RelProd

instance : Category.{u, u + 1} RelProd.{u} where
  Hom X Y := RelCat.Hom X.as Y.as
  id _ := .ofRel .id
  comp r s := .ofRel (r.rel.comp s.rel)
  id_comp _ := RelCat.Hom.ext _ _ (SetRel.id_comp _)
  comp_id _ := RelCat.Hom.ext _ _ (SetRel.comp_id _)
  assoc _ _ _ := RelCat.Hom.ext _ _ (SetRel.comp_assoc _ _ _)

@[ext]
lemma hom_ext {X Y : RelProd.{u}} {r s : X ⟶ Y} (h : r.rel = s.rel) : r = s :=
  RelCat.Hom.ext r s h

lemma hom_ext_mem {X Y : RelProd.{u}} {r s : X ⟶ Y}
    (h : ∀ x : X.as, ∀ y : Y.as, (x, y) ∈ r.rel ↔ (x, y) ∈ s.rel) : r = s :=
  RelCat.Hom.ext r s (Set.ext (fun ⟨x, y⟩ ↦ h x y))

@[simp]
lemma id_rel (X : RelProd.{u}) : (𝟙 X : X ⟶ X).rel = .id := rfl

@[simp]
lemma comp_rel {X Y Z : RelProd.{u}} (r : X ⟶ Y) (s : Y ⟶ Z) :
    (r ≫ s).rel = r.rel.comp s.rel := rfl

lemma mem_comp_iff {X Y Z : RelProd.{u}} {r : X ⟶ Y} {s : Y ⟶ Z} {x : X.as} {z : Z.as} :
    (x, z) ∈ (r ≫ s).rel ↔ ∃ y, (x, y) ∈ r.rel ∧ (y, z) ∈ s.rel :=
  Iff.rfl

instance : DaggerCategory RelProd.{u} where
  dagger r := .ofRel r.rel.inv
  dagger_id _ := hom_ext_mem fun _ _ ↦ ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  dagger_comp _ _ := hom_ext_mem fun _ _ ↦
    ⟨fun ⟨y, hxy, hyz⟩ ↦ ⟨y, hyz, hxy⟩, fun ⟨y, hzy, hyx⟩ ↦ ⟨y, hyx, hzy⟩⟩
  dagger_dagger _ := hom_ext rfl

@[simp]
lemma dagger_rel {X Y : RelProd.{u}} (r : X ⟶ Y) : (r†).rel = r.rel.inv := rfl

/-- Tensor product of relations in `RelProd`. -/
def relTensor {W X Y Z : RelProd.{u}} (r : W ⟶ X) (s : Y ⟶ Z) :
    (⟨W.as × Y.as⟩ : RelProd.{u}) ⟶ ⟨X.as × Z.as⟩ :=
  .ofRel {p | (p.1.1, p.2.1) ∈ r.rel ∧ (p.1.2, p.2.2) ∈ s.rel}

/-- Relational morphism corresponding to the graph of a function `f : A → B`. -/
def relGraph {A B : Type u} (f : A → B) : (⟨A⟩ : RelProd.{u}) ⟶ ⟨B⟩ :=
  .ofRel {p | p.2 = f p.1}

@[simp]
lemma mem_relGraph_iff {A B : Type u} {f : A → B} {a : A} {b : B} :
    (a, b) ∈ (relGraph f).rel ↔ b = f a :=
  Iff.rfl

/-- Relational graph isomorphism induced by a type equivalence `e : A ≃ B`. -/
def relGraphIso {A B : Type u} (e : A ≃ B) : (⟨A⟩ : RelProd.{u}) ≅ ⟨B⟩ where
  hom := relGraph e
  inv := relGraph e.symm
  hom_inv_id := hom_ext_mem fun a a' ↦
    ⟨fun ⟨b, hb1, hb2⟩ ↦ by
      rw [mem_relGraph_iff] at hb1 hb2
      change a = a'
      rw [hb2, hb1, Equiv.symm_apply_apply],
      fun h ↦ by
        change a = a' at h
        subst h
        exact ⟨e a, rfl, (Equiv.symm_apply_apply e a).symm⟩⟩
  inv_hom_id := hom_ext_mem fun b b' ↦
    ⟨fun ⟨a, ha1, ha2⟩ ↦ by
      rw [mem_relGraph_iff] at ha1 ha2
      change b = b'
      rw [ha2, ha1, Equiv.apply_symm_apply],
      fun h ↦ by
        change b = b' at h
        subst h
        exact ⟨e.symm b, rfl, (Equiv.apply_symm_apply e b).symm⟩⟩

@[simp]
lemma relGraph_comp_relGraph {A B C : Type u} (f : A → B) (g : B → C) :
    relGraph f ≫ relGraph g = relGraph (g ∘ f) :=
  hom_ext_mem fun a c ↦
    ⟨fun ⟨_, hb, hc⟩ ↦ by
      rw [mem_relGraph_iff] at hb hc ⊢
      rw [hc, hb]; rfl,
      fun h ↦ ⟨f a, rfl, h⟩⟩

@[simp]
lemma relGraph_tensor {A B C D : Type u} (f : A → B) (g : C → D) :
    relTensor (relGraph f) (relGraph g) = relGraph (_root_.Prod.map f g) :=
  hom_ext_mem fun _ _ ↦
    ⟨fun ⟨hb, hd⟩ ↦ _root_.Prod.ext hb hd,
      fun h ↦ ⟨congrArg _root_.Prod.fst h, congrArg _root_.Prod.snd h⟩⟩

lemma relGraph_id (A : Type u) :
    relGraph (fun a : A ↦ a) = 𝟙 (⟨A⟩ : RelProd.{u}) :=
  hom_ext_mem fun _ _ ↦ eq_comm

lemma relGraph_id_obj (X : RelProd.{u}) :
    relGraph (_root_.id : X.as → X.as) = 𝟙 X :=
  hom_ext_mem fun _ _ ↦ eq_comm

instance : MonoidalCategoryStruct RelProd.{u} where
  tensorObj X Y := ⟨X.as × Y.as⟩
  whiskerLeft X {_ _} s := relTensor (𝟙 X) s
  whiskerRight r Y := relTensor r (𝟙 Y)
  tensorHom := relTensor
  tensorUnit := ⟨PUnit⟩
  associator X Y Z := relGraphIso (Equiv.prodAssoc X.as Y.as Z.as)
  leftUnitor X := relGraphIso (Equiv.punitProd X.as)
  rightUnitor X := relGraphIso (Equiv.prodPUnit X.as)

@[simp]
lemma tensorObj_as (X Y : RelProd.{u}) : (X ⊗ Y).as = (X.as × Y.as) := rfl

@[simp]
lemma tensorUnit_as : (𝟙_ RelProd.{u}).as = PUnit := rfl

@[simp]
lemma tensorHom_mem {W X Y Z : RelProd.{u}} (r : W ⟶ X) (s : Y ⟶ Z)
    (p : (W ⊗ Y).as × (X ⊗ Z).as) :
    p ∈ (r ⊗ₘ s).rel ↔ (p.1.1, p.2.1) ∈ r.rel ∧ (p.1.2, p.2.2) ∈ s.rel :=
  Iff.rfl

lemma mem_id_iff {X : RelProd.{u}} {x y : X.as} :
    (x, y) ∈ (𝟙 X : X ⟶ X).rel ↔ x = y :=
  Iff.rfl

lemma mem_tensor_iff {W X Y Z : RelProd.{u}} {r : W ⟶ X} {s : Y ⟶ Z}
    {a : W.as} {b : Y.as} {c : X.as} {d : Z.as} :
    ((a, b), (c, d)) ∈ (r ⊗ₘ s).rel ↔ (a, c) ∈ r.rel ∧ (b, d) ∈ s.rel :=
  Iff.rfl

instance instMonoidalCategory : MonoidalCategory RelProd.{u} :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y ↦ hom_ext_mem fun p q ↦ by
      change (p.1, q.1) ∈ (𝟙 X : X ⟶ X).rel ∧ (p.2, q.2) ∈ (𝟙 Y : Y ⟶ Y).rel ↔
        (p, q) ∈ (𝟙 (X ⊗ Y) : (X ⊗ Y) ⟶ (X ⊗ Y)).rel
      rw [mem_id_iff, mem_id_iff, mem_id_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ _root_.Prod.ext h1 h2,
        fun h ↦ ⟨congrArg _root_.Prod.fst h, congrArg _root_.Prod.snd h⟩⟩)
    (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _} _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ hom_ext_mem fun _ _ ↦ by
      constructor
      · rintro ⟨m, ⟨hf₁, hf₂⟩, ⟨hg₁, hg₂⟩⟩
        exact ⟨⟨m.1, hf₁, hg₁⟩, ⟨m.2, hf₂, hg₂⟩⟩
      · rintro ⟨⟨x₁, hf₁, hg₁⟩, ⟨x₂, hf₂, hg₂⟩⟩
        exact ⟨(x₁, x₂), ⟨hf₁, hf₂⟩, ⟨hg₁, hg₂⟩⟩)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ hom_ext_mem fun p q ↦ by
      constructor
      · rintro ⟨m, ⟨⟨hf₁, hf₂⟩, hf₃⟩, h⟩
        have h1 : q.1 = m.1.1 := congrArg _root_.Prod.fst h
        have h2 : q.2.1 = m.1.2 := congrArg (fun z ↦ z.2.1) h
        have h3 : q.2.2 = m.2 := congrArg (fun z ↦ z.2.2) h
        exact ⟨(p.1.1, (p.1.2, p.2)), rfl,
          ⟨h1 ▸ hf₁, ⟨h2 ▸ hf₂, h3 ▸ hf₃⟩⟩⟩
      · rintro ⟨m, h, ⟨hf₁, ⟨hf₂, hf₃⟩⟩⟩
        have h1 : m.1 = p.1.1 := congrArg _root_.Prod.fst h
        have h2 : m.2.1 = p.1.2 := congrArg (fun z ↦ z.2.1) h
        have h3 : m.2.2 = p.2 := congrArg (fun z ↦ z.2.2) h
        exact ⟨((q.1, q.2.1), q.2.2),
          ⟨⟨h1 ▸ hf₁, h2 ▸ hf₂⟩, h3 ▸ hf₃⟩, rfl⟩)
    (leftUnitor_naturality := fun {X Y} f ↦ hom_ext_mem fun p q ↦ by
      constructor
      · rintro ⟨m, ⟨hu, hx⟩, h⟩
        change q = m.2 at h
        rw [h]
        exact ⟨p.2, rfl, hx⟩
      · rintro ⟨x', h, hx⟩
        change x' = p.2 at h
        exact ⟨(PUnit.unit, q), ⟨rfl, h ▸ hx⟩, rfl⟩)
    (rightUnitor_naturality := fun {X Y} f ↦ hom_ext_mem fun p q ↦ by
      constructor
      · rintro ⟨m, ⟨hx, hu⟩, h⟩
        change q = m.1 at h
        rw [h]
        exact ⟨p.1, rfl, hx⟩
      · rintro ⟨x', h, hx⟩
        change x' = p.1 at h
        exact ⟨(q, PUnit.unit), ⟨h ▸ hx, rfl⟩, rfl⟩)
    (pentagon := fun W X Y Z ↦ by
      have hidZ : (𝟙 Z : Z ⟶ Z) = relGraph (_root_.id : Z.as → Z.as) := (relGraph_id_obj Z).symm
      have hidW : (𝟙 W : W ⟶ W) = relGraph (_root_.id : W.as → W.as) := (relGraph_id_obj W).symm
      change relTensor (relGraph (Equiv.prodAssoc W.as X.as Y.as)) (𝟙 Z) ≫
        relGraph (Equiv.prodAssoc W.as (X.as × Y.as) Z.as) ≫
        relTensor (𝟙 W) (relGraph (Equiv.prodAssoc X.as Y.as Z.as)) =
        relGraph (Equiv.prodAssoc (W.as × X.as) Y.as Z.as) ≫
        relGraph (Equiv.prodAssoc W.as X.as (Y.as × Z.as))
      rw [hidZ, hidW, relGraph_tensor, relGraph_tensor, relGraph_comp_relGraph,
        relGraph_comp_relGraph, relGraph_comp_relGraph]
      rfl)
    (triangle := fun X Y ↦ by
      have hidX : (𝟙 X : X ⟶ X) = relGraph (_root_.id : X.as → X.as) := (relGraph_id_obj X).symm
      have hidY : (𝟙 Y : Y ⟶ Y) = relGraph (_root_.id : Y.as → Y.as) := (relGraph_id_obj Y).symm
      change relGraph (Equiv.prodAssoc X.as PUnit Y.as) ≫
        relTensor (𝟙 X) (relGraph (Equiv.punitProd Y.as)) =
        relTensor (relGraph (Equiv.prodPUnit X.as)) (𝟙 Y)
      rw [hidX, hidY, relGraph_tensor, relGraph_tensor, relGraph_comp_relGraph]
      rfl)

instance instSymmetricCategory : SymmetricCategory RelProd.{u} where
  braiding X Y := relGraphIso (Equiv.prodComm X.as Y.as)
  braiding_naturality_right X {_ _} f := hom_ext_mem fun p q ↦ by
    constructor
    · rintro ⟨m, ⟨hx, hf⟩, h⟩
      have hx' : p.1 = m.1 := hx
      have h1 : q.1 = m.2 := congrArg _root_.Prod.fst h
      have h2 : q.2 = m.1 := congrArg _root_.Prod.snd h
      have hpx : q.2 = p.1 := h2.trans hx'.symm
      exact ⟨(p.2, p.1), rfl, ⟨h1 ▸ hf, hpx.symm⟩⟩
    · rintro ⟨m, h, ⟨hf, hx⟩⟩
      have hx' : m.2 = q.2 := hx
      have h1 : m.1 = p.2 := congrArg _root_.Prod.fst h
      have h2 : m.2 = p.1 := congrArg _root_.Prod.snd h
      have hpq : p.1 = q.2 := h2.symm.trans hx'
      exact ⟨(q.2, q.1), ⟨hpq, h1 ▸ hf⟩, rfl⟩
  braiding_naturality_left {_ _} f Z := hom_ext_mem fun p q ↦ by
    constructor
    · rintro ⟨m, ⟨hf, hz⟩, h⟩
      have hz' : p.2 = m.2 := hz
      have h1 : q.1 = m.2 := congrArg _root_.Prod.fst h
      have h2 : q.2 = m.1 := congrArg _root_.Prod.snd h
      exact ⟨(p.2, p.1), rfl, ⟨hz'.trans h1.symm, h2 ▸ hf⟩⟩
    · rintro ⟨m, h, ⟨hz, hf⟩⟩
      have hz' : m.1 = q.1 := hz
      have h1 : m.1 = p.2 := congrArg _root_.Prod.fst h
      have h2 : m.2 = p.1 := congrArg _root_.Prod.snd h
      exact ⟨(q.2, q.1), ⟨h2 ▸ hf, h1.symm.trans hz'⟩, rfl⟩
  hexagon_forward X Y Z := by
    have hidZ : (𝟙 Z : Z ⟶ Z) = relGraph (_root_.id : Z.as → Z.as) := (relGraph_id_obj Z).symm
    have hidY : (𝟙 Y : Y ⟶ Y) = relGraph (_root_.id : Y.as → Y.as) := (relGraph_id_obj Y).symm
    change relGraph (Equiv.prodAssoc X.as Y.as Z.as) ≫
      relGraph (Equiv.prodComm X.as (Y.as × Z.as)) ≫
      relGraph (Equiv.prodAssoc Y.as Z.as X.as) =
      relTensor (relGraph (Equiv.prodComm X.as Y.as)) (𝟙 Z) ≫
      relGraph (Equiv.prodAssoc Y.as X.as Z.as) ≫
      relTensor (𝟙 Y) (relGraph (Equiv.prodComm X.as Z.as))
    rw [hidZ, hidY, relGraph_tensor, relGraph_tensor, relGraph_comp_relGraph,
      relGraph_comp_relGraph, relGraph_comp_relGraph, relGraph_comp_relGraph]
    rfl
  hexagon_reverse X Y Z := by
    have hidX : (𝟙 X : X ⟶ X) = relGraph (_root_.id : X.as → X.as) := (relGraph_id_obj X).symm
    have hidY : (𝟙 Y : Y ⟶ Y) = relGraph (_root_.id : Y.as → Y.as) := (relGraph_id_obj Y).symm
    change relGraph (Equiv.prodAssoc X.as Y.as Z.as).symm ≫
      relGraph (Equiv.prodComm (X.as × Y.as) Z.as) ≫
      relGraph (Equiv.prodAssoc Z.as X.as Y.as).symm =
      relTensor (𝟙 X) (relGraph (Equiv.prodComm Y.as Z.as)) ≫
      relGraph (Equiv.prodAssoc X.as Z.as Y.as).symm ≫
      relTensor (relGraph (Equiv.prodComm X.as Z.as)) (𝟙 Y)
    rw [hidX, hidY, relGraph_tensor, relGraph_tensor, relGraph_comp_relGraph,
      relGraph_comp_relGraph, relGraph_comp_relGraph, relGraph_comp_relGraph]
    rfl
  symmetry X Y := by
    change relGraph (Equiv.prodComm X.as Y.as) ≫ relGraph (Equiv.prodComm Y.as X.as) =
      𝟙 (X ⊗ Y)
    rw [relGraph_comp_relGraph]
    exact hom_ext_mem fun _ _ ↦ eq_comm

lemma relGraphIso_hom_isUnitary {A B : Type u} (e : A ≃ B) :
    IsUnitary (relGraphIso e).hom := by
  refine ⟨hom_ext_mem fun a a' ↦ ?_, hom_ext_mem fun b b' ↦ ?_⟩
  · refine ⟨fun ⟨b, hb1, hb2⟩ ↦ ?_, fun h ↦ ?_⟩
    · change b = e a at hb1
      change b = e a' at hb2
      exact e.injective (hb1.symm.trans hb2)
    · rw [mem_id_iff] at h
      subst h
      exact ⟨e a, rfl, rfl⟩
  · refine ⟨fun ⟨a, ha1, ha2⟩ ↦ ?_, fun h ↦ ?_⟩
    · change b = e a at ha1
      change b' = e a at ha2
      change b = b'
      rw [ha1, ha2]
    · rw [mem_id_iff] at h
      subst h
      exact ⟨e.symm b, (Equiv.apply_symm_apply e b).symm, (Equiv.apply_symm_apply e b).symm⟩

instance instExactPairing (X : RelProd.{u}) : ExactPairing X X where
  coevaluation' := .ofRel {p | p.2.1 = p.2.2}
  evaluation' := .ofRel {p | p.1.1 = p.1.2}
  coevaluation_evaluation' := hom_ext_mem fun p q ↦ by
    constructor
    · rintro ⟨m1, ⟨hx, hη⟩, ⟨m2, hα, ⟨hε, hy⟩⟩⟩
      change p.1 = m1.1 at hx
      change m1.2.1 = m1.2.2 at hη
      change m2 = ((m1.1, m1.2.1), m1.2.2) at hα
      change m2.1.1 = m2.1.2 at hε
      change m2.2 = q.2 at hy
      have hx' : p.1 = m2.1.1 := by rw [hx, hα]
      have hη' : m2.1.2 = m2.2 := by rw [hα]; exact hη
      exact ⟨p.1, rfl,
        _root_.Prod.ext (Subsingleton.elim _ _) (hy.symm.trans (hx'.trans (hε.trans hη')).symm)⟩
    · rintro ⟨x', hρ, hlam⟩
      have hρ' : x' = p.1 := hρ
      have hlam2 : q.2 = x' := congrArg _root_.Prod.snd hlam
      exact ⟨(p.1, (p.1, p.1)), ⟨rfl, rfl⟩,
        ⟨((p.1, p.1), p.1), rfl, ⟨rfl, (hlam2.trans hρ').symm⟩⟩⟩
  evaluation_coevaluation' := hom_ext_mem fun p q ↦ by
    constructor
    · rintro ⟨m1, ⟨hη, hx⟩, ⟨m2, hα, ⟨hx', hε⟩⟩⟩
      change m1.1.1 = m1.1.2 at hη
      change p.2 = m1.2 at hx
      change m2 = (m1.1.1, (m1.1.2, m1.2)) at hα
      change m2.1 = q.1 at hx'
      change m2.2.1 = m2.2.2 at hε
      have hp' : m2.2.2 = p.2 := by rw [hα]; exact hx.symm
      have hη' : m2.1 = m2.2.1 := by rw [hα]; exact hη
      exact ⟨p.2, rfl, _root_.Prod.ext (hx'.symm.trans (hη'.trans (hε.trans hp')))
        (Subsingleton.elim _ _)⟩
    · rintro ⟨x', hlam, hρ⟩
      have hlam' : x' = p.2 := hlam
      have hρ1 : q.1 = x' := congrArg _root_.Prod.fst hρ
      exact ⟨((p.2, p.2), p.2), ⟨rfl, rfl⟩,
        ⟨(p.2, (p.2, p.2)), rfl, ⟨(hρ1.trans hlam').symm, rfl⟩⟩⟩

noncomputable instance instHasRightDual (X : RelProd.{u}) : HasRightDual X where
  rightDual := X

noncomputable instance instRightRigidCategory : RightRigidCategory RelProd.{u} where

instance instDaggerCompactClosed : DaggerCompactClosed RelProd.{u} where
  tensorHom_dagger _ _ := hom_ext_mem fun _ _ ↦ Iff.rfl
  unitary_associator X Y Z := relGraphIso_hom_isUnitary (Equiv.prodAssoc X.as Y.as Z.as)
  unitary_leftUnitor X := relGraphIso_hom_isUnitary (Equiv.punitProd X.as)
  unitary_rightUnitor X := relGraphIso_hom_isUnitary (Equiv.prodPUnit X.as)
  unitary_braiding X Y := relGraphIso_hom_isUnitary (Equiv.prodComm X.as Y.as)
  dagger_coevaluation X := hom_ext_mem fun p _ ↦ by
    constructor
    · intro h
      refine ⟨(p.2, p.1), rfl, Eq.symm h⟩
    · rintro ⟨y, hb, hε⟩
      exact (congrArg _root_.Prod.snd hb).symm.trans
        ((Eq.symm hε).trans (congrArg _root_.Prod.fst hb))

/-- `RelProd` possesses non-unitary morphisms (such as the empty relation on `Bool`), showing it is
not a groupoid. -/
theorem exists_nonUnitary_relProd :
    ∃ (r : (⟨Bool⟩ : RelProd.{0}) ⟶ ⟨Bool⟩), ¬ IsUnitary r := by
  let X : RelProd.{0} := ⟨Bool⟩
  refine ⟨.ofRel ∅, fun h ↦ ?_⟩
  have hmem : (false, false) ∈ (𝟙 X : X ⟶ X).rel := rfl
  rw [← h.1] at hmem
  rcases hmem with ⟨_, hf, _⟩
  exact hf

end RelProd

end RelProd

section SeparationWitness

/-- Single-object category on `ℤ` (additive groupoid / commutative monoid under addition), used to
show that `DaggerCategory` and `MonoidalCategory` on a category need not form a
`DaggerMonoidalCategory`. -/
inductive SingleObjIntTwisted : Type
  | star : SingleObjIntTwisted
  deriving DecidableEq

namespace SingleObjIntTwisted

instance : Category SingleObjIntTwisted where
  Hom _ _ := ℤ
  id _ := 0
  comp a b := a + b
  id_comp := Int.zero_add
  comp_id := Int.add_zero
  assoc := Int.add_assoc

instance : DaggerCategory SingleObjIntTwisted where
  dagger a := a
  dagger_id _ := rfl
  dagger_comp _ _ := Int.add_comm _ _
  dagger_dagger _ := rfl

/-- Endomorphism isomorphism on `SingleObjIntTwisted.star` induced by `k : ℤ`. -/
def addIso (k : ℤ) : SingleObjIntTwisted.star ≅ SingleObjIntTwisted.star where
  hom := k
  inv := -k
  hom_inv_id := Int.add_right_neg k
  inv_hom_id := Int.add_left_neg k

/-- Extract the underlying integer from a morphism in `SingleObjIntTwisted`. -/
def homToInt {X Y : SingleObjIntTwisted} (f : X ⟶ Y) : ℤ := f

instance : MonoidalCategoryStruct SingleObjIntTwisted where
  tensorObj X _ := X
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom {X₁ Y₁ X₂ Y₂} f g :=
    by cases X₁; cases Y₁; cases X₂; cases Y₂; exact homToInt f + homToInt g
  tensorUnit := .star
  associator _ _ _ := Iso.refl _
  leftUnitor _ := addIso 1
  rightUnitor _ := addIso 1

@[simp]
lemma homToInt_id (X : SingleObjIntTwisted) : homToInt (𝟙 X) = 0 := rfl

@[simp]
lemma homToInt_comp {X Y Z : SingleObjIntTwisted} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homToInt (f ≫ g) = homToInt f + homToInt g := rfl

@[simp]
lemma homToInt_tensorHom {X₁ Y₁ X₂ Y₂ : SingleObjIntTwisted} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    homToInt (f ⊗ₘ g) = homToInt f + homToInt g := by
  cases X₁; cases Y₁; cases X₂; cases Y₂; rfl

@[simp]
lemma homToInt_whiskerLeft (X : SingleObjIntTwisted) {Y Z : SingleObjIntTwisted} (f : Y ⟶ Z) :
    homToInt (X ◁ f) = homToInt f := rfl

@[simp]
lemma homToInt_whiskerRight {X Y : SingleObjIntTwisted} (f : X ⟶ Y) (Z : SingleObjIntTwisted) :
    homToInt (f ▷ Z) = homToInt f := rfl

@[simp]
lemma homToInt_associator_hom (X Y Z : SingleObjIntTwisted) :
    homToInt (α_ X Y Z).hom = 0 := rfl

@[simp]
lemma homToInt_leftUnitor_hom (X : SingleObjIntTwisted) :
    homToInt (λ_ X).hom = 1 := rfl

@[simp]
lemma homToInt_rightUnitor_hom (X : SingleObjIntTwisted) :
    homToInt (ρ_ X).hom = 1 := rfl

@[ext]
lemma hom_ext {X Y : SingleObjIntTwisted} {f g : X ⟶ Y}
    (h : homToInt f = homToInt g) : f = g := h

instance : MonoidalCategory SingleObjIntTwisted :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y ↦ hom_ext (by simp))
    (id_tensorHom := fun X {Y₁ Y₂} f ↦ hom_ext (by simp))
    (tensorHom_id := fun {X₁ X₂} f Y ↦ hom_ext (by simp))
    (tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ ↦
      hom_ext (by simp; omega))
    (associator_naturality := fun f₁ f₂ f₃ ↦ hom_ext (by simp; omega))
    (leftUnitor_naturality := fun f ↦ hom_ext (by simp; omega))
    (rightUnitor_naturality := fun f ↦ hom_ext (by simp; omega))
    (pentagon := fun W X Y Z ↦ hom_ext (by simp))
    (triangle := fun X Y ↦ hom_ext (by simp))

/-- `SingleObjIntTwisted` carries valid `DaggerCategory` and `MonoidalCategory` structures yet
admits no `DaggerMonoidalCategory` structure because `λ_ star` is not unitary (`1 + 1 ≠ 0`). -/
theorem not_daggerMonoidal_singleObjIntTwisted :
    IsEmpty (DaggerMonoidalCategory SingleObjIntTwisted) where
  false h := by
    have hu := (h.unitary_leftUnitor .star).1
    have hi : homToInt ((λ_ SingleObjIntTwisted.star).hom ≫
        (λ_ SingleObjIntTwisted.star).hom†) = homToInt (𝟙 (𝟙_ SingleObjIntTwisted ⊗ .star)) :=
      congrArg homToInt hu
    change (1 : ℤ) + 1 = 0 at hi
    omega

end SingleObjIntTwisted

end SeparationWitness

end CategoryTheory
