module

public import PaperLib.CategoryTheory.Enriched.Poset.Basic
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Poset-Enriched Categories, Functor Categories, and the Yoneda Embedding

This module develops categories enriched over symmetric monoidal posets (`SymMonPoset`) and
symmetric monoidal closed complete lattices (`SymMonClosedPoset`), including the bridge to
Mathlib's `CategoryTheory.EnrichedCategory`, poset-enriched functors, full faithfulness,
isomorphisms, the canonical $2$-categorical functor preorder and strict $2$-category structure,
opposite categories, self-enrichment, functor $V$-categories, and the enriched Yoneda and
co-Yoneda embeddings.

## Main declarations

* **Poset-enriched categories and `EnrichedCategory` bridge**: `CategoryTheory.PosetEnriched.PCat`,
  `CategoryTheory.PosetEnriched.PCat.toPreorder`,
  `CategoryTheory.PosetEnriched.PCat.toEnrichedCategory`,
  `CategoryTheory.PosetEnriched.PCat.ofEnrichedCategory`,
  `CategoryTheory.PosetEnriched.enrichedCategoryEquiv`.
* **Functors, isomorphisms, and category structure**: `CategoryTheory.PosetEnriched.PFunctor`,
  `CategoryTheory.PosetEnriched.PFunctor.id`, `CategoryTheory.PosetEnriched.PFunctor.comp`,
  `CategoryTheory.PosetEnriched.PFunctor.toEnrichedFunctor`,
  `CategoryTheory.PosetEnriched.PFunctor.ofEnrichedFunctor`,
  `CategoryTheory.PosetEnriched.pfunctorEquivEnrichedFunctor`,
  `CategoryTheory.PosetEnriched.instCategoryPCat`,
  `CategoryTheory.PosetEnriched.PFunctor.IsFullyFaithful`,
  `CategoryTheory.PosetEnriched.PIso`, `CategoryTheory.PosetEnriched.PCat.isoEquivPIso`,
  `CategoryTheory.PosetEnriched.PFunctor.IsIso`,
  `CategoryTheory.PosetEnriched.PFunctor.isIso_iff_isFullyFaithful_and_bijective`,
  `CategoryTheory.PosetEnriched.PIso.ofFullyFaithfulEquiv`,
  `CategoryTheory.PosetEnriched.PCat.isIso_iff_isFullyFaithful_and_bijective`.
* **Canonical functor preorder and strict $2$-category**:
  `CategoryTheory.PosetEnriched.PFunctor.CanLe`,
  `CategoryTheory.PosetEnriched.PFunctor.instPreorder`,
  `CategoryTheory.PosetEnriched.PFunctor.CanLe.comp`,
  `CategoryTheory.PosetEnriched.nonempty_enrichedNatTrans_iff_canLe`,
  `CategoryTheory.PosetEnriched.PCat₂`,
  `CategoryTheory.PosetEnriched.instBicategoryPCat₂`,
  `CategoryTheory.PosetEnriched.instStrictBicategoryPCat₂`,
  `CategoryTheory.PosetEnriched.PCat₂.nonempty_twoHom_iff_canLe`.
* **Opposites and self-enrichment**: `CategoryTheory.PosetEnriched.PCat.op`,
  `CategoryTheory.PosetEnriched.PFunctor.op`, `CategoryTheory.PosetEnriched.PIso.op`,
  `CategoryTheory.PosetEnriched.SymMonClosedPoset.selfCat`,
  `CategoryTheory.PosetEnriched.Presheaf`, `CategoryTheory.PosetEnriched.Copresheaf`,
  `CategoryTheory.PosetEnriched.yonedaObj`, `CategoryTheory.PosetEnriched.coYonedaObj`.
* **Functor $V$-categories and Yoneda embeddings**: `CategoryTheory.PosetEnriched.PCat.funCat`,
  `CategoryTheory.PosetEnriched.PFunctor.precompFunctor`,
  `CategoryTheory.PosetEnriched.PFunctor.postcompFunctor`,
  `CategoryTheory.PosetEnriched.PIso.funCatCongr`,
  `CategoryTheory.PosetEnriched.presheafCat`, `CategoryTheory.PosetEnriched.opCopresheafCat`,
  `CategoryTheory.PosetEnriched.yoneda_hom_eq`, `CategoryTheory.PosetEnriched.coYoneda_hom_eq`,
  `CategoryTheory.PosetEnriched.yoneda`, `CategoryTheory.PosetEnriched.yoneda_isFullyFaithful`,
  `CategoryTheory.PosetEnriched.coYoneda`, `CategoryTheory.PosetEnriched.coYoneda_isFullyFaithful`.
* **Canonical benchmark examples**: `CategoryTheory.PosetEnriched.boolTwoCat`,
  `CategoryTheory.PosetEnriched.boolDiscCat`, `CategoryTheory.PosetEnriched.extIntTwoCat`,
  `CategoryTheory.PosetEnriched.extIntDiscCat`.
-/

@[expose] public section

universe u v v₁ v₂ v₃ v₄

namespace CategoryTheory.PosetEnriched

open CategoryTheory OrderDual

/-! ### 1. Poset-enriched categories and bridge to `EnrichedCategory` -/

section PosetCategories
variable {V : Type u} [PartialOrder V]

/-- A `V`-enriched category over a symmetric monoidal poset `(V, S)`, consisting of an object
type `Ob`, hom-objects `hom : Ob → Ob → V`, composition inequalities
`S.tensor (hom a b) (hom b c) ≤ hom a c`, and identity inequalities `S.unit ≤ hom a a`. -/
structure PCat (S : SymMonPoset V) : Type (max u (v + 1)) where
  /-- The type of objects of the poset-enriched category. -/
  Ob : Type v
  /-- The hom-object `hom a b : V` from `a` to `b`. -/
  hom : Ob → Ob → V
  /-- The composition inequality `hom a b ⊗ hom b c ≤ hom a c`. -/
  comp_le : ∀ a b c : Ob, S.tensor (hom a b) (hom b c) ≤ hom a c
  /-- The identity inequality `e ≤ hom a a`. -/
  id_le : ∀ a : Ob, S.unit ≤ hom a a

namespace PCat
variable {S : SymMonPoset V}

/-- Transitivity of the `S.unit`-graded relation `S.unit ≤ A.hom a b` in `A`. -/
theorem unit_le_trans (A : PCat.{u, v} S) {a b c : A.Ob}
    (hab : S.unit ≤ A.hom a b) (hbc : S.unit ≤ A.hom b c) : S.unit ≤ A.hom a c :=
  ((S.unit_tensor S.unit).symm.le.trans (S.tensor_mono hab hbc)).trans (A.comp_le a b c)

/-- The underlying preorder on `A.Ob` defined by `a ≤ b ↔ S.unit ≤ A.hom a b` (not registered
as an instance so object types such as `V` or `PFunctor` keep their canonical orderings). -/
@[implicit_reducible] def toPreorder (A : PCat.{u, v} S) : Preorder A.Ob where
  le a b := S.unit ≤ A.hom a b; le_refl := A.id_le; le_trans _ _ _ := A.unit_le_trans

/-- Characterization of the underlying preorder `A.toPreorder` via `S.unit ≤ A.hom a b`. -/
theorem toPreorder_le_iff (A : PCat.{u, v} S) (a b : A.Ob) :
    @LE.le _ A.toPreorder.toLE a b ↔ S.unit ≤ A.hom a b := Iff.rfl

/-- View `A : PCat S` as a Mathlib `EnrichedCategory V A.Ob` over `(V, S.toMonoidalCategory)`. -/
@[implicit_reducible] def toEnrichedCategory (A : PCat.{u, v} S) :
    let _ := S.toMonoidalCategory; EnrichedCategory V A.Ob :=
  let _ := S.toMonoidalCategory
  { Hom := A.hom, id := fun a ↦ homOfLE (A.id_le a), comp := fun a b c ↦ homOfLE (A.comp_le a b c)
    id_comp := fun _ _ ↦ Subsingleton.elim _ _, comp_id := fun _ _ ↦ Subsingleton.elim _ _
    assoc := fun _ _ _ _ ↦ Subsingleton.elim _ _ }

/-- The enriched hom-object in `A.toEnrichedCategory` agrees with `A.hom`. -/
theorem toEnrichedCategory_Hom (A : PCat.{u, v} S) (a b : A.Ob) :
    let _ := S.toMonoidalCategory; let _ := A.toEnrichedCategory; (a ⟶[V] b) = A.hom a b := rfl

/-- Recover a `PCat S` from a Mathlib `EnrichedCategory V α` structure on `α : Type v`. -/
def ofEnrichedCategory (S : SymMonPoset V) (α : Type v)
    (E : let _ := S.toMonoidalCategory; EnrichedCategory V α) : PCat.{u, v} S where
  Ob := α; hom := E.Hom; comp_le a b c := (E.comp a b c).le; id_le a := (E.id a).le

/-- The object type of `PCat.ofEnrichedCategory S α E` is `α`. -/
@[simp] theorem ofEnrichedCategory_Ob (S : SymMonPoset V) (α : Type v)
    (E : let _ := S.toMonoidalCategory; EnrichedCategory V α) :
    (ofEnrichedCategory S α E).Ob = α := rfl

/-- The hom-object of `PCat.ofEnrichedCategory S α E` agrees with `E.Hom`. -/
@[simp] theorem ofEnrichedCategory_hom (S : SymMonPoset V) (α : Type v)
    (E : let _ := S.toMonoidalCategory; EnrichedCategory V α) (a b : α) :
    (ofEnrichedCategory S α E).hom a b = E.Hom a b := rfl

/-- Converting a `PCat S` to `EnrichedCategory` and back recovers the original `PCat S`. -/
@[simp] theorem ofEnrichedCategory_toEnrichedCategory (A : PCat.{u, v} S) :
    ofEnrichedCategory S A.Ob A.toEnrichedCategory = A := by cases A; rfl

/-- Converting an `EnrichedCategory V α` to `PCat S` and back recovers the original structure. -/
@[simp] theorem toEnrichedCategory_ofEnrichedCategory (S : SymMonPoset V) (α : Type v)
    (E : let _ := S.toMonoidalCategory; EnrichedCategory V α) :
    (ofEnrichedCategory S α E).toEnrichedCategory = E := by
  let _ := S.toMonoidalCategory; cases E; dsimp [toEnrichedCategory, ofEnrichedCategory]; congr
end PCat

/-- Canonical equivalence between Mathlib `EnrichedCategory V α` structures (relative to
`S.toMonoidalCategory`) and hom-object assignments `α → α → V` satisfying composition and
identity inequalities. -/
def enrichedCategoryEquiv (S : SymMonPoset V) (α : Type v) :
    (let _ := S.toMonoidalCategory; EnrichedCategory V α) ≃
      { hom : α → α → V //
        (∀ a b c : α, S.tensor (hom a b) (hom b c) ≤ hom a c) ∧
        (∀ a : α, S.unit ≤ hom a a) } where
  toFun E := ⟨E.Hom, fun a b c ↦ (E.comp a b c).le, fun a ↦ (E.id a).le⟩
  invFun h :=
    let _ := S.toMonoidalCategory
    { Hom := h.1, id := fun a ↦ homOfLE (h.2.2 a), comp := fun a b c ↦ homOfLE (h.2.1 a b c)
      id_comp := fun _ _ ↦ Subsingleton.elim _ _, comp_id := fun _ _ ↦ Subsingleton.elim _ _
      assoc := fun _ _ _ _ ↦ Subsingleton.elim _ _ }
  left_inv E := PCat.toEnrichedCategory_ofEnrichedCategory S α E; right_inv h := by cases h; rfl

/-- Evaluation of `enrichedCategoryEquiv` on the underlying hom assignment. -/
@[simp] theorem enrichedCategoryEquiv_apply (S : SymMonPoset V) (α : Type v)
    (E : let _ := S.toMonoidalCategory; EnrichedCategory V α) :
    (enrichedCategoryEquiv S α E).1 = E.Hom := rfl

/-- Evaluation of the inverse of `enrichedCategoryEquiv` on hom-objects. -/
@[simp] theorem enrichedCategoryEquiv_symm_apply_Hom (S : SymMonPoset V) (α : Type v)
    (h : { hom : α → α → V //
      (∀ a b c : α, S.tensor (hom a b) (hom b c) ≤ hom a c) ∧ (∀ a : α, S.unit ≤ hom a a) }) :
    (let _ := S.toMonoidalCategory; ((enrichedCategoryEquiv S α).symm h).Hom) = h.1 := rfl

end PosetCategories

/-! ### 2. Poset-enriched functors, full faithfulness, isomorphisms, and `Category (PCat S)` -/

section FunctorsAndIsos
variable {V : Type u} [PartialOrder V] {S : SymMonPoset V}

/-- A `V`-functor `F : PFunctor A B` between poset-enriched categories `A` and `B` consists of an
object map `obj : A.Ob → B.Ob` satisfying `A.hom a a' ≤ B.hom (obj a) (obj a')`. -/
@[ext] structure PFunctor (A : PCat.{u, v₁} S) (B : PCat.{u, v₂} S) : Type (max v₁ v₂) where
  /-- The action of the poset-enriched functor on objects. -/
  obj : A.Ob → B.Ob
  /-- Monotonicity of the functor on hom-objects: `A.hom a a' ≤ B.hom (obj a) (obj a')`. -/
  map_le : ∀ a a' : A.Ob, A.hom a a' ≤ B.hom (obj a) (obj a')

namespace PFunctor

/-- The identity poset-enriched functor `PFunctor.id A : PFunctor A A`. -/
def id (A : PCat.{u, v₁} S) : PFunctor A A where obj a := a; map_le _ _ := le_rfl

/-- Composition of poset-enriched functors in diagrammatic (Mathlib categorical) order:
`(F.comp G).obj a = G.obj (F.obj a)`. -/
def comp {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} {C : PCat.{u, v₃} S}
    (F : PFunctor A B) (G : PFunctor B C) : PFunctor A C where
  obj a := G.obj (F.obj a)
  map_le a a' := (F.map_le a a').trans (G.map_le (F.obj a) (F.obj a'))

/-- The identity `PFunctor` fixes every object. -/
@[simp] theorem id_obj (A : PCat.{u, v₁} S) (a : A.Ob) : (PFunctor.id A).obj a = a := rfl

/-- Composition of `PFunctor`s acts on objects by `(F.comp G).obj a = G.obj (F.obj a)`. -/
@[simp] theorem comp_obj {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} {C : PCat.{u, v₃} S}
    (F : PFunctor A B) (G : PFunctor B C) (a : A.Ob) : (F.comp G).obj a = G.obj (F.obj a) := rfl

/-- Associativity of `PFunctor` composition. -/
@[simp] theorem comp_assoc {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S}
    {C : PCat.{u, v₃} S} {D : PCat.{u, v₄} S}
    (F : PFunctor A B) (G : PFunctor B C) (H : PFunctor C D) :
    (F.comp G).comp H = F.comp (G.comp H) := rfl

section
variable {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S}

/-- Function coercion (`FunLike`) instance for poset-enriched functors. -/
instance : FunLike (PFunctor A B) A.Ob B.Ob where
  coe F := F.obj; coe_injective _ _ h := PFunctor.ext h

/-- Coercing a `PFunctor` to a function agrees with its `obj` field. -/
@[simp] theorem coe_apply (F : PFunctor A B) (a : A.Ob) : F a = F.obj a := rfl

/-- Projection `.obj` on `PFunctor.mk`. -/
@[simp] theorem mk_obj (f : A.Ob → B.Ob) (h : ∀ a a' : A.Ob, A.hom a a' ≤ B.hom (f a) (f a')) :
    (PFunctor.mk f h).obj = f := rfl

/-- Left unit law for `PFunctor` composition. -/
@[simp] theorem id_comp (F : PFunctor A B) : (PFunctor.id A).comp F = F := rfl

/-- Right unit law for `PFunctor` composition. -/
@[simp] theorem comp_id (F : PFunctor A B) : F.comp (PFunctor.id B) = F := rfl

/-- Convert a `PFunctor A B` into a Mathlib `EnrichedFunctor V A.Ob B.Ob`. -/
def toEnrichedFunctor (F : PFunctor A B) :
    let _ := S.toMonoidalCategory; let _ := A.toEnrichedCategory
    let _ := B.toEnrichedCategory; EnrichedFunctor V A.Ob B.Ob :=
  let _ := S.toMonoidalCategory; let _ := A.toEnrichedCategory; let _ := B.toEnrichedCategory
  { obj := F.obj, map := fun a a' ↦ homOfLE (F.map_le a a')
    map_id := fun _ ↦ Subsingleton.elim _ _, map_comp := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- Recover a `PFunctor A B` from a Mathlib `EnrichedFunctor V A.Ob B.Ob`. -/
def ofEnrichedFunctor
    (F : let _ := S.toMonoidalCategory; let _ := A.toEnrichedCategory
      let _ := B.toEnrichedCategory; EnrichedFunctor V A.Ob B.Ob) : PFunctor A B :=
  let _ := S.toMonoidalCategory; let _ := A.toEnrichedCategory; let _ := B.toEnrichedCategory
  { obj := F.obj, map_le := fun a a' ↦ (F.map a a').le }
end
end PFunctor

/-- Canonical equivalence between `PFunctor A B` and Mathlib's `EnrichedFunctor V A.Ob B.Ob`. -/
def pfunctorEquivEnrichedFunctor (A : PCat.{u, v₁} S) (B : PCat.{u, v₂} S) :
    PFunctor A B ≃ (let _ := S.toMonoidalCategory; let _ := A.toEnrichedCategory
      let _ := B.toEnrichedCategory; EnrichedFunctor V A.Ob B.Ob) where
  toFun := PFunctor.toEnrichedFunctor; invFun := PFunctor.ofEnrichedFunctor
  left_inv F := by cases F; rfl
  right_inv F := by
    let _ := S.toMonoidalCategory; let _ := A.toEnrichedCategory; let _ := B.toEnrichedCategory
    exact EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

/-- Evaluation of `pfunctorEquivEnrichedFunctor` on objects. -/
@[simp] theorem pfunctorEquivEnrichedFunctor_apply_obj {A : PCat.{u, v₁} S}
    {B : PCat.{u, v₂} S} (F : PFunctor A B) (a : A.Ob) :
    let _ := S.toMonoidalCategory; let _ := A.toEnrichedCategory; let _ := B.toEnrichedCategory
    (pfunctorEquivEnrichedFunctor A B F).obj a = F.obj a := rfl

/-- Evaluation of the inverse of `pfunctorEquivEnrichedFunctor` on objects. -/
@[simp] theorem pfunctorEquivEnrichedFunctor_symm_apply_obj {A : PCat.{u, v₁} S}
    {B : PCat.{u, v₂} S} (F : let _ := S.toMonoidalCategory; let _ := A.toEnrichedCategory
      let _ := B.toEnrichedCategory; EnrichedFunctor V A.Ob B.Ob) (a : A.Ob) :
    let _ := S.toMonoidalCategory; let _ := A.toEnrichedCategory; let _ := B.toEnrichedCategory
    ((pfunctorEquivEnrichedFunctor A B).symm F).obj a = F.obj a := rfl

/-- The category of poset-enriched categories in a fixed object universe `Type v` over `(V, S)`. -/
instance instCategoryPCat (S : SymMonPoset V) :
    Category.{v, max u (v + 1)} (PCat.{u, v} S) where
  Hom A B := PFunctor A B; id := PFunctor.id; comp := PFunctor.comp
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

namespace PCat
/-- The identity morphism in `Category (PCat.{u, v} S)` acts as the identity on objects. -/
@[simp] theorem id_obj {A : PCat.{u, v} S} (a : A.Ob) : (𝟙 A : A ⟶ A).obj a = a := rfl

/-- Composition in `Category (PCat.{u, v} S)` acts by `(F ≫ G).obj a = G.obj (F.obj a)`. -/
@[simp] theorem comp_obj {A B C : PCat.{u, v} S} (F : A ⟶ B) (G : B ⟶ C) (a : A.Ob) :
    (F ≫ G).obj a = G.obj (F.obj a) := rfl

/-- Two morphisms in `Category (PCat.{u, v} S)` are equal iff they agree on all objects. -/
@[ext] theorem hom_ext {A B : PCat.{u, v} S} {F G : A ⟶ B}
    (h : ∀ a : A.Ob, F.obj a = G.obj a) : F = G := PFunctor.ext (funext h)
end PCat

namespace PFunctor
/-- A poset-enriched functor `F : PFunctor A B` is fully faithful if
`A.hom a a' = B.hom (F.obj a) (F.obj a')` for all `a, a' : A.Ob`. -/
def IsFullyFaithful {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} (F : PFunctor A B) : Prop :=
  ∀ a a' : A.Ob, A.hom a a' = B.hom (F.obj a) (F.obj a')

/-- Unfolding lemma for `PFunctor.IsFullyFaithful`. -/
theorem isFullyFaithful_def {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} (F : PFunctor A B) :
    F.IsFullyFaithful = ∀ a a' : A.Ob, A.hom a a' = B.hom (F.obj a) (F.obj a') := rfl

/-- Characterization of `PFunctor.IsFullyFaithful`. -/
theorem isFullyFaithful_iff {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S}
    (F : PFunctor A B) :
    F.IsFullyFaithful ↔ ∀ a a' : A.Ob, A.hom a a' = B.hom (F.obj a) (F.obj a') := Iff.rfl

/-- Hom-object equality `B.hom (F.obj a) (F.obj a') = A.hom a a'` for fully faithful `F`. -/
theorem IsFullyFaithful.hom_eq {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} {F : PFunctor A B}
    (hF : F.IsFullyFaithful) (a a' : A.Ob) : B.hom (F.obj a) (F.obj a') = A.hom a a' :=
  (hF a a').symm

/-- The identity poset-enriched functor is fully faithful. -/
theorem IsFullyFaithful.id (A : PCat.{u, v₁} S) : (PFunctor.id A).IsFullyFaithful :=
  fun _ _ ↦ rfl

/-- The composition of two fully faithful poset-enriched functors is fully faithful. -/
theorem IsFullyFaithful.comp {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} {C : PCat.{u, v₃} S}
    {F : PFunctor A B} {G : PFunctor B C}
    (hF : F.IsFullyFaithful) (hG : G.IsFullyFaithful) : (F.comp G).IsFullyFaithful :=
  fun a a' ↦ (hF a a').trans (hG (F.obj a) (F.obj a'))
end PFunctor

/-- A poset-enriched isomorphism `PIso A B` between `A : PCat.{u, v₁} S` and
`B : PCat.{u, v₂} S` consists of mutually inverse functors `hom : PFunctor A B` and
`inv : PFunctor B A`. -/
@[ext] structure PIso (A : PCat.{u, v₁} S) (B : PCat.{u, v₂} S) : Type (max v₁ v₂) where
  /-- The forward poset-enriched functor. -/
  hom : PFunctor A B
  /-- The inverse poset-enriched functor. -/
  inv : PFunctor B A
  /-- Left inverse identity `hom.comp inv = PFunctor.id A`. -/
  hom_inv_id : hom.comp inv = PFunctor.id A
  /-- Right inverse identity `inv.comp hom = PFunctor.id B`. -/
  inv_hom_id : inv.comp hom = PFunctor.id B

namespace PIso
/-- Reflexive poset-enriched isomorphism `PIso A A`. -/
@[simps] def refl (A : PCat.{u, v₁} S) : PIso A A where
  hom := PFunctor.id A; inv := PFunctor.id A; hom_inv_id := rfl; inv_hom_id := rfl

/-- Transitivity of poset-enriched isomorphisms. -/
@[simps] def trans {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} {C : PCat.{u, v₃} S}
    (e₁ : PIso A B) (e₂ : PIso B C) : PIso A C where
  hom := e₁.hom.comp e₂.hom; inv := e₂.inv.comp e₁.inv
  hom_inv_id := by
    rw [PFunctor.comp_assoc, ← PFunctor.comp_assoc e₂.hom, e₂.hom_inv_id, PFunctor.id_comp,
      e₁.hom_inv_id]
  inv_hom_id := by
    rw [PFunctor.comp_assoc, ← PFunctor.comp_assoc e₁.inv, e₁.inv_hom_id, PFunctor.id_comp,
      e₂.inv_hom_id]

section
variable {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S}

/-- Any two `PIso A B` with the same `hom` functor are equal. -/
theorem ext_hom {e₁ e₂ : PIso A B} (h : e₁.hom = e₂.hom) : e₁ = e₂ := by
  refine PIso.ext h ?_
  calc e₁.inv = (PFunctor.id B).comp e₁.inv := rfl
    _ = (e₂.inv.comp e₂.hom).comp e₁.inv := by rw [e₂.inv_hom_id]
    _ = e₂.inv.comp (e₁.hom.comp e₁.inv) := by rw [PFunctor.comp_assoc, h]
    _ = e₂.inv := by rw [e₁.hom_inv_id]; rfl

/-- Pointwise left inverse evaluation `(e.inv.obj (e.hom.obj a)) = a`. -/
@[simp] theorem hom_inv_id_obj (e : PIso A B) (a : A.Ob) : e.inv.obj (e.hom.obj a) = a :=
  congrArg (fun F : PFunctor A A ↦ F.obj a) e.hom_inv_id

/-- Pointwise right inverse evaluation `(e.hom.obj (e.inv.obj b)) = b`. -/
@[simp] theorem inv_hom_id_obj (e : PIso A B) (b : B.Ob) : e.hom.obj (e.inv.obj b) = b :=
  congrArg (fun F : PFunctor B B ↦ F.obj b) e.inv_hom_id

/-- Symmetry of poset-enriched isomorphisms. -/
@[simps] def symm (e : PIso A B) : PIso B A where
  hom := e.inv; inv := e.hom; hom_inv_id := e.inv_hom_id; inv_hom_id := e.hom_inv_id

/-- The underlying bijection on object types induced by a `PIso A B`. -/
@[simps] def toEquiv (e : PIso A B) : A.Ob ≃ B.Ob where
  toFun := e.hom.obj; invFun := e.inv.obj
  left_inv := e.hom_inv_id_obj; right_inv := e.inv_hom_id_obj

/-- The forward functor of a `PIso` is fully faithful. -/
theorem hom_isFullyFaithful (e : PIso A B) : e.hom.IsFullyFaithful := fun a a' ↦ by
  refine le_antisymm (e.hom.map_le a a') ?_
  calc B.hom (e.hom.obj a) (e.hom.obj a')
    _ ≤ A.hom (e.inv.obj (e.hom.obj a)) (e.inv.obj (e.hom.obj a')) := e.inv.map_le _ _
    _ = A.hom a a' := by rw [e.hom_inv_id_obj a, e.hom_inv_id_obj a']

/-- The inverse functor of a `PIso` is fully faithful. -/
theorem inv_isFullyFaithful (e : PIso A B) : e.inv.IsFullyFaithful := e.symm.hom_isFullyFaithful
end
end PIso

/-- Canonical equivalence between categorical isomorphisms `A ≅ B` in `Category (PCat.{u, v} S)`
and `PIso A B`. -/
@[simps] def PCat.isoEquivPIso (A B : PCat.{u, v} S) : (A ≅ B) ≃ PIso A B where
  toFun e := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  invFun e := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  left_inv _ := rfl; right_inv _ := rfl

namespace PFunctor
/-- A poset-enriched functor `F : PFunctor A B` is a `V`-isomorphism if it admits a two-sided
inverse `G : PFunctor B A` satisfying `F.comp G = PFunctor.id A` and `G.comp F = PFunctor.id B`. -/
def IsIso {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} (F : PFunctor A B) : Prop :=
  ∃ G : PFunctor B A, F.comp G = PFunctor.id A ∧ G.comp F = PFunctor.id B

/-- Unfolding lemma for `PFunctor.IsIso`. -/
theorem isIso_def {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} (F : PFunctor A B) :
    F.IsIso = (∃ G : PFunctor B A, F.comp G = PFunctor.id A ∧ G.comp F = PFunctor.id B) := rfl

/-- Characterization of `PFunctor.IsIso`. -/
theorem isIso_iff {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} (F : PFunctor A B) :
    F.IsIso ↔ ∃ G : PFunctor B A, F.comp G = PFunctor.id A ∧ G.comp F = PFunctor.id B := Iff.rfl

/-- The identity poset-enriched functor is an isomorphism. -/
theorem IsIso.id (A : PCat.{u, v₁} S) : (PFunctor.id A).IsIso := ⟨PFunctor.id A, rfl, rfl⟩

/-- The composition of two poset-enriched isomorphisms is an isomorphism. -/
theorem IsIso.comp {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} {C : PCat.{u, v₃} S}
    {F : PFunctor A B} {G : PFunctor B C} (hF : F.IsIso) (hG : G.IsIso) : (F.comp G).IsIso := by
  rcases hF with ⟨F', hFF', hF'F⟩; rcases hG with ⟨G', hGG', hG'G⟩
  exact ⟨G'.comp F', by rw [comp_assoc, ← comp_assoc G, hGG', id_comp, hFF'],
    by rw [comp_assoc, ← comp_assoc F', hF'F, id_comp, hG'G]⟩

/-- A poset-enriched functor is a `V`-isomorphism iff it is fully faithful and bijective on
objects. -/
theorem isIso_iff_isFullyFaithful_and_bijective {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S}
    (F : PFunctor A B) : F.IsIso ↔ F.IsFullyFaithful ∧ Function.Bijective F.obj := by
  constructor
  · rintro ⟨G, hFG, hGF⟩
    refine ⟨(⟨F, G, hFG, hGF⟩ : PIso A B).hom_isFullyFaithful,
      Function.bijective_iff_has_inverse.mpr ⟨G.obj,
        fun a ↦ congrArg (fun K : PFunctor A A ↦ K.obj a) hFG,
        fun b ↦ congrArg (fun K : PFunctor B B ↦ K.obj b) hGF⟩⟩
  · rintro ⟨hff, hbij⟩
    let e : A.Ob ≃ B.Ob := Equiv.ofBijective F.obj hbij
    refine ⟨{ obj := e.symm, map_le := fun b b' ↦ ?_ }, by ext a; exact e.symm_apply_apply a,
      by ext b; exact e.apply_symm_apply b⟩
    have hmap : B.hom (F.obj (e.symm b)) (F.obj (e.symm b')) ≤ A.hom (e.symm b) (e.symm b') :=
      (hff (e.symm b) (e.symm b')).ge
    have hb : F.obj (e.symm b) = b := e.apply_symm_apply b
    have hb' : F.obj (e.symm b') = b' := e.apply_symm_apply b'
    rwa [hb, hb'] at hmap
end PFunctor

namespace PIso
section
variable {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S}
/-- Forward functor of a `PIso` satisfies `PFunctor.IsIso`. -/
theorem isIso_hom (e : PIso A B) : e.hom.IsIso := ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- Inverse functor of a `PIso` satisfies `PFunctor.IsIso`. -/
theorem isIso_inv (e : PIso A B) : e.inv.IsIso := e.symm.isIso_hom

/-- Construct an explicit `PIso A B` from a fully faithful `PFunctor A B` and an equivalence
`e : A.Ob ≃ B.Ob` agreeing pointwise with `F.obj`. -/
def ofFullyFaithfulEquiv (F : PFunctor A B) (hff : F.IsFullyFaithful) (e : A.Ob ≃ B.Ob)
    (he : ∀ a : A.Ob, e a = F.obj a) : PIso A B where
  hom := F
  inv :=
    { obj := e.symm
      map_le := fun b b' ↦ by
        have h1 : B.hom b b' = B.hom (F.obj (e.symm b)) (F.obj (e.symm b')) := by
          rw [← he (e.symm b), ← he (e.symm b'), e.apply_symm_apply, e.apply_symm_apply]
        rw [h1, hff.hom_eq] }
  hom_inv_id := by ext a; change e.symm (F.obj a) = a; rw [← he a, e.symm_apply_apply]
  inv_hom_id := by ext b; change F.obj (e.symm b) = b; rw [← he (e.symm b), e.apply_symm_apply]

/-- The forward functor of `PIso.ofFullyFaithfulEquiv` is `F`. -/
@[simp] theorem ofFullyFaithfulEquiv_hom (F : PFunctor A B) (hff : F.IsFullyFaithful)
    (e : A.Ob ≃ B.Ob) (he : ∀ a : A.Ob, e a = F.obj a) :
    (ofFullyFaithfulEquiv F hff e he).hom = F := rfl

/-- The inverse object map of `PIso.ofFullyFaithfulEquiv` is `e.symm`. -/
@[simp] theorem ofFullyFaithfulEquiv_inv_obj (F : PFunctor A B) (hff : F.IsFullyFaithful)
    (e : A.Ob ≃ B.Ob) (he : ∀ a : A.Ob, e a = F.obj a) (b : B.Ob) :
    (ofFullyFaithfulEquiv F hff e he).inv.obj b = e.symm b := rfl

/-- The underlying equivalence of `PIso.ofFullyFaithfulEquiv` agrees with `e`. -/
@[simp] theorem ofFullyFaithfulEquiv_toEquiv (F : PFunctor A B) (hff : F.IsFullyFaithful)
    (e : A.Ob ≃ B.Ob) (he : ∀ a : A.Ob, e a = F.obj a) :
    (ofFullyFaithfulEquiv F hff e he).toEquiv = e := Equiv.ext fun a ↦ (he a).symm
end
end PIso

/-- Categorical isomorphism in `Category (PCat.{u, v} S)` coincides with `PFunctor.IsIso`. -/
theorem PCat.isIso_iff_pFunctor_isIso {A B : PCat.{u, v} S} (F : A ⟶ B) :
    CategoryTheory.IsIso F ↔ PFunctor.IsIso F := ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- In `Category (PCat.{u, v} S)`, a morphism `F : A ⟶ B` is a categorical isomorphism if and
only if it is fully faithful and bijective on objects. -/
theorem PCat.isIso_iff_isFullyFaithful_and_bijective {A B : PCat.{u, v} S} (F : A ⟶ B) :
    CategoryTheory.IsIso F ↔ PFunctor.IsFullyFaithful F ∧ Function.Bijective F.obj :=
  (PCat.isIso_iff_pFunctor_isIso F).trans (PFunctor.isIso_iff_isFullyFaithful_and_bijective F)

end FunctorsAndIsos

/-! ### 3. Canonical ordering on parallel `V`-functors and strict $2$-category `PCat₂` -/

section CanonicalOrdering
variable {V : Type u} [PartialOrder V] {S : SymMonPoset V}

namespace PFunctor
section
variable {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S}
/-- The canonical $2$-categorical ordering `F ⇒ G` on parallel poset-enriched functors
`F, G : PFunctor A B`, defined by `∀ a : A.Ob, S.unit ≤ B.hom (F.obj a) (G.obj a)`. -/
def CanLe (F G : PFunctor A B) : Prop := ∀ a : A.Ob, S.unit ≤ B.hom (F.obj a) (G.obj a)

/-- Unfolding lemma for `PFunctor.CanLe`. -/
theorem canLe_def (F G : PFunctor A B) :
    F.CanLe G = ∀ a : A.Ob, S.unit ≤ B.hom (F.obj a) (G.obj a) := rfl

/-- Characterization of `PFunctor.CanLe`. -/
theorem canLe_iff (F G : PFunctor A B) :
    F.CanLe G ↔ ∀ a : A.Ob, S.unit ≤ B.hom (F.obj a) (G.obj a) := Iff.rfl

/-- Reflexivity of `PFunctor.CanLe`. -/
theorem CanLe.refl (F : PFunctor A B) : F.CanLe F := fun a ↦ B.id_le (F.obj a)

/-- Transitivity of `PFunctor.CanLe`. -/
theorem CanLe.trans {F G H : PFunctor A B} (hFG : F.CanLe G) (hGH : G.CanLe H) : F.CanLe H :=
  fun a ↦ B.unit_le_trans (hFG a) (hGH a)

/-- The canonical preorder on parallel poset-enriched functors `PFunctor A B`. -/
instance instPreorder : Preorder (PFunctor A B) where
  le := CanLe; le_refl := CanLe.refl; le_trans _ _ _ := CanLe.trans

/-- Equivalence between `F ≤ G` in `Preorder (PFunctor A B)` and `F.CanLe G`. -/
theorem le_iff_canLe (F G : PFunctor A B) : F ≤ G ↔ F.CanLe G := Iff.rfl

/-- Pointwise characterization of `F ≤ G` in `Preorder (PFunctor A B)`. -/
theorem le_iff (F G : PFunctor A B) :
    F ≤ G ↔ ∀ a : A.Ob, S.unit ≤ B.hom (F.obj a) (G.obj a) := Iff.rfl
end

section
variable {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} {C : PCat.{u, v₃} S}
/-- Horizontal composition monotonicity for `CanLe`. -/
theorem CanLe.comp {F G : PFunctor A B} {H K : PFunctor B C}
    (hFG : F.CanLe G) (hHK : H.CanLe K) : (F.comp H).CanLe (G.comp K) := fun a ↦
  C.unit_le_trans ((hFG a).trans (H.map_le (F.obj a) (G.obj a))) (hHK (G.obj a))

/-- Left whiskering preserves `CanLe`. -/
theorem CanLe.whiskerLeft (F : PFunctor A B) {H K : PFunctor B C} (hHK : H.CanLe K) :
    (F.comp H).CanLe (F.comp K) := (CanLe.refl F).comp hHK

/-- Right whiskering preserves `CanLe`. -/
theorem CanLe.whiskerRight {F G : PFunctor A B} (hFG : F.CanLe G) (H : PFunctor B C) :
    (F.comp H).CanLe (G.comp H) := hFG.comp (CanLe.refl H)

/-- Horizontal composition monotonicity for `≤` on `PFunctor`. -/
theorem comp_mono {F G : PFunctor A B} {H K : PFunctor B C} (hFG : F ≤ G) (hHK : H ≤ K) :
    F.comp H ≤ G.comp K := hFG.comp hHK

/-- Left whiskering monotonicity for `≤` on `PFunctor`. -/
theorem whiskerLeft_le (F : PFunctor A B) {H K : PFunctor B C} (hHK : H ≤ K) :
    F.comp H ≤ F.comp K := CanLe.whiskerLeft F hHK

/-- Right whiskering monotonicity for `≤` on `PFunctor`. -/
theorem whiskerRight_le {F G : PFunctor A B} (hFG : F ≤ G) (H : PFunctor B C) :
    F.comp H ≤ G.comp H := CanLe.whiskerRight hFG H
end
end PFunctor

/-- Existence of a Mathlib `EnrichedNatTrans` between `F.toEnrichedFunctor` and
`G.toEnrichedFunctor` is equivalent to `F.CanLe G`. -/
theorem nonempty_enrichedNatTrans_iff_canLe {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S}
    (F G : PFunctor A B) :
    (let _ := S.toMonoidalCategory; let _ := A.toEnrichedCategory
     let _ := B.toEnrichedCategory
     Nonempty (EnrichedNatTrans F.toEnrichedFunctor G.toEnrichedFunctor)) ↔ F.CanLe G := by
  let _ := S.toMonoidalCategory; let _ := A.toEnrichedCategory; let _ := B.toEnrichedCategory
  constructor
  · rintro ⟨τ⟩ a; exact (τ.out.app (ForgetEnrichment.of V a)).le
  · intro h
    let τ : F.toEnrichedFunctor.forget ⟶ G.toEnrichedFunctor.forget :=
      { app := fun x ↦ ForgetEnrichment.homOf (C := B.Ob) V (homOfLE (h (ForgetEnrichment.to V x)))
        naturality := fun _ _ _ ↦ by
          apply_fun ForgetEnrichment.homTo V; · exact Subsingleton.elim _ _
          · intro _ _ huv; exact huv }
    exact ⟨⟨τ⟩⟩

/-- Bundled object wrapper equipping poset-enriched categories over `(V, S)` in object universe
`Type v` with their canonical strict $2$-category (`Bicategory` + `Bicategory.Strict`) structure,
avoiding any `CategoryStruct` diamond with the $1$-category `PCat.{u, v} S`. -/
@[ext]
structure PCat₂ (S : SymMonPoset V) : Type (max u (v + 1)) where
  /-- Construct an object of `PCat₂ S` from a `PCat.{u, v} S`. -/
  of ::
  /-- Underlying poset-enriched category. -/
  toPCat : PCat.{u, v} S

/-- Canonical bijection between `PCat₂.{u, v} S` and `PCat.{u, v} S`. -/
@[simps]
def PCat₂.equiv (S : SymMonPoset V) : PCat₂.{u, v} S ≃ PCat.{u, v} S where
  toFun := PCat₂.toPCat
  invFun := PCat₂.of
  left_inv _ := rfl
  right_inv _ := rfl

/-- The strict $2$-category (`Bicategory`) of poset-enriched categories over `(V, S)`, with
$1$-morphisms `PFunctor A.toPCat B.toPCat` and $2$-morphisms induced by `PFunctor.CanLe`. -/
instance instBicategoryPCat₂ (S : SymMonPoset V) :
    Bicategory.{v, v} (PCat₂.{u, v} S) where
  Hom A B := PFunctor A.toPCat B.toPCat
  id A := PFunctor.id A.toPCat
  comp := PFunctor.comp
  homCategory A B := Preorder.smallCategory (PFunctor A.toPCat B.toPCat)
  whiskerLeft F _ _ η := homOfLE (PFunctor.CanLe.whiskerLeft F η.le)
  whiskerRight η H := homOfLE (PFunctor.CanLe.whiskerRight η.le H)
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  whiskerLeft_comp := by intros; exact Subsingleton.elim _ _
  id_whiskerLeft := by intros; exact Subsingleton.elim _ _
  comp_whiskerLeft := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  comp_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerRight_id := by intros; exact Subsingleton.elim _ _
  whiskerRight_comp := by intros; exact Subsingleton.elim _ _
  whisker_assoc := by intros; exact Subsingleton.elim _ _
  whisker_exchange := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

/-- `PCat₂.{u, v} S` is a strict $2$-category (`Bicategory.Strict`). -/
instance instStrictBicategoryPCat₂ (S : SymMonPoset V) :
    Bicategory.Strict (PCat₂.{u, v} S) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- Existence of a $2$-morphism `F ⟶ G` in `PCat₂.{u, v} S` coincides with `PFunctor.CanLe F G`. -/
@[simp]
theorem PCat₂.nonempty_twoHom_iff_canLe {A B : PCat₂.{u, v} S} (F G : A ⟶ B) :
    Nonempty (F ⟶ G) ↔ PFunctor.CanLe (F : PFunctor A.toPCat B.toPCat) G :=
  ⟨fun ⟨η⟩ ↦ @leOfHom (PFunctor A.toPCat B.toPCat) _ F G η,
   fun h ↦ ⟨@homOfLE (PFunctor A.toPCat B.toPCat) _ F G h⟩⟩

end CanonicalOrdering

/-! ### 4. Opposite `V`-categories -/

section OppositeCategories
variable {V : Type u} [PartialOrder V] {S : SymMonPoset V}

namespace PCat
/-- The opposite `V`-category `A.op`, keeping `A.Ob` and reversing hom-objects `A.hom b a`. -/
def op (A : PCat.{u, v} S) : PCat.{u, v} S where
  Ob := A.Ob; hom a b := A.hom b a
  comp_le a b c := by rw [S.tensor_comm]; exact A.comp_le c b a
  id_le := A.id_le

/-- The object type of `A.op` is `A.Ob`. -/
@[simp] theorem op_Ob (A : PCat.{u, v} S) : A.op.Ob = A.Ob := rfl

/-- The hom-objects of `A.op` are reversed: `A.op.hom a b = A.hom b a`. -/
@[simp] theorem op_hom (A : PCat.{u, v} S) (a b : A.Ob) : A.op.hom a b = A.hom b a := rfl

/-- Taking the opposite `V`-category twice is the identity on the nose. -/
@[simp] theorem op_op (A : PCat.{u, v} S) : A.op.op = A := by cases A; rfl
end PCat

namespace PFunctor
/-- The opposite `V`-functor `F.op : PFunctor A.op B.op` induced by `F : PFunctor A B`. -/
@[simps] def op {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} (F : PFunctor A B) :
    PFunctor A.op B.op where
  obj := F.obj; map_le a a' := F.map_le a' a

/-- Opposite of the identity `PFunctor`. -/
@[simp] theorem op_id (A : PCat.{u, v₁} S) : (PFunctor.id A).op = PFunctor.id A.op := rfl

/-- Opposite of a composite `PFunctor`. -/
@[simp] theorem op_comp {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} {C : PCat.{u, v₃} S}
    (F : PFunctor A B) (G : PFunctor B C) : (F.comp G).op = F.op.comp G.op := rfl
section
variable {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S}
/-- Taking the opposite of a `PFunctor` twice recovers `F`. -/
theorem op_op (F : PFunctor A B) : F.op.op = F := rfl

/-- Opposite preserves full faithfulness of `PFunctor`s. -/
theorem op_isFullyFaithful_iff (F : PFunctor A B) : F.op.IsFullyFaithful ↔ F.IsFullyFaithful :=
  ⟨fun h a a' ↦ h a' a, fun h a a' ↦ h a' a⟩

/-- Opposite preserves `PFunctor.IsIso`. -/
theorem op_isIso_iff (F : PFunctor A B) : F.op.IsIso ↔ F.IsIso := by
  simp only [isIso_iff_isFullyFaithful_and_bijective, op_isFullyFaithful_iff]; rfl

/-- Taking opposite `V`-functors reverses `CanLe`: `G.op.CanLe F.op ↔ F.CanLe G`. -/
theorem op_canLe_iff (F G : PFunctor A B) : G.op.CanLe F.op ↔ F.CanLe G := Iff.rfl
end
end PFunctor

/-- The opposite poset-enriched isomorphism `e.op : PIso A.op B.op`. -/
@[simps] def PIso.op {A : PCat.{u, v₁} S} {B : PCat.{u, v₂} S} (e : PIso A B) :
    PIso A.op B.op where
  hom := e.hom.op; inv := e.inv.op
  hom_inv_id := congrArg PFunctor.op e.hom_inv_id
  inv_hom_id := congrArg PFunctor.op e.inv_hom_id

end OppositeCategories

/-! ### 5. Self-enrichment, presheaves, copresheaves, and representable functors -/

section SelfEnrichment
variable {V : Type u} [PartialOrder V]

/-- The canonical self-enrichment `S.selfCat : PCat S.toSymMonPoset` of a symmetric monoidal
closed poset `S`, with objects `V` and hom-objects `S.ihom x y`. -/
def SymMonClosedPoset.selfCat (S : SymMonClosedPoset V) : PCat.{u, u} S.toSymMonPoset where
  Ob := V; hom x y := S.ihom x y
  comp_le x y z := by rw [S.tensor_comm, S.tensor_le_iff_le_ihom]; exact S.comp_le x y z
  id_le x := S.unit_le_ihom_self x

/-- The object type of `S.selfCat` is `V`. -/
@[simp] theorem selfCat_Ob (S : SymMonClosedPoset V) : S.selfCat.Ob = V := rfl

/-- The hom-object of `S.selfCat` from `x` to `y` is `S.ihom x y`. -/
@[simp] theorem selfCat_hom (S : SymMonClosedPoset V) (x y : V) :
    S.selfCat.hom x y = S.ihom x y := rfl

/-- The underlying preorder of `S.selfCat` coincides with the partial order on `V`. -/
theorem selfCat_unit_le_hom_iff (S : SymMonClosedPoset V) (x y : V) :
    S.unit ≤ S.selfCat.hom x y ↔ x ≤ y := S.toSymClosedPoset.unit_le_ihom_iff

/-- For parallel `V`-functors `F, G : PFunctor A S.selfCat`, `F.CanLe G` is pointwise `≤`. -/
theorem selfCat_canLe_iff (S : SymMonClosedPoset V) {A : PCat.{u, v} S.toSymMonPoset}
    (F G : PFunctor A S.selfCat) : F.CanLe G ↔ ∀ a : A.Ob, @LE.le V _ (F.obj a) (G.obj a) := by
  simp only [PFunctor.canLe_iff]
  exact forall_congr' fun a ↦ selfCat_unit_le_hom_iff S (F.obj a) (G.obj a)

/-- For parallel `V`-functors `F, G : PFunctor A S.selfCat`, `F ≤ G` is pointwise `≤`. -/
theorem selfCat_le_iff (S : SymMonClosedPoset V) {A : PCat.{u, v} S.toSymMonPoset}
    (F G : PFunctor A S.selfCat) : F ≤ G ↔ ∀ a : A.Ob, @LE.le V _ (F.obj a) (G.obj a) :=
  selfCat_canLe_iff S F G

/-- A presheaf on `A : PCat S.toSymMonPoset` is a `V`-functor `A.op → S.selfCat`. -/
abbrev Presheaf (S : SymMonClosedPoset V) (A : PCat.{u, v} S.toSymMonPoset) : Type (max v u) :=
  PFunctor A.op S.selfCat

/-- A copresheaf on `A : PCat S.toSymMonPoset` is a `V`-functor `A → S.selfCat`. -/
abbrev Copresheaf (S : SymMonClosedPoset V) (A : PCat.{u, v} S.toSymMonPoset) : Type (max v u) :=
  PFunctor A S.selfCat

/-- Characterization of presheaf functoriality via `S.tensor (A.hom a' a) (P.obj a) ≤ P.obj a'`. -/
theorem presheaf_map_le_iff (S : SymMonClosedPoset V) {A : PCat.{u, v} S.toSymMonPoset}
    (P : Presheaf S A) (a a' : A.Ob) :
    (A.hom a' a ≤ S.ihom (P.obj a) (P.obj a')) ↔ S.tensor (A.hom a' a) (P.obj a) ≤ P.obj a' :=
  (S.tensor_le_iff_le_ihom _ _ _).symm

/-- Characterization of copresheaf functoriality via
`S.tensor (Q.obj a) (A.hom a a') ≤ Q.obj a'`. -/
theorem copresheaf_map_le_iff (S : SymMonClosedPoset V) {A : PCat.{u, v} S.toSymMonPoset}
    (Q : Copresheaf S A) (a a' : A.Ob) :
    (A.hom a a' ≤ S.ihom (Q.obj a) (Q.obj a')) ↔ S.tensor (Q.obj a) (A.hom a a') ≤ Q.obj a' :=
  (S.tensor_le_iff_le_ihom' _ _ _).symm

/-- The representable presheaf `A.hom (-, b) : A.op → S.selfCat` associated to `b : A.Ob`. -/
def yonedaObj (S : SymMonClosedPoset V) (A : PCat.{u, v} S.toSymMonPoset) (b : A.Ob) :
    Presheaf S A where
  obj a := A.hom a b
  map_le a a' := by
    change A.hom a' a ≤ S.ihom (A.hom a b) (A.hom a' b)
    rw [← S.tensor_le_iff_le_ihom]; exact A.comp_le a' a b

/-- Evaluation of the representable presheaf `yonedaObj S A b` on an object `a : A.Ob`. -/
@[simp] theorem yonedaObj_obj (S : SymMonClosedPoset V) (A : PCat.{u, v} S.toSymMonPoset)
    (b a : A.Ob) : ((yonedaObj S A b).obj a : V) = A.hom a b := rfl

/-- The representable copresheaf `A.hom (a, -) : A → S.selfCat` associated to `a : A.Ob`. -/
def coYonedaObj (S : SymMonClosedPoset V) (A : PCat.{u, v} S.toSymMonPoset) (a : A.Ob) :
    Copresheaf S A where
  obj b := A.hom a b
  map_le b b' := by
    change A.hom b b' ≤ S.ihom (A.hom a b) (A.hom a b')
    rw [← S.tensor_le_iff_le_ihom, S.tensor_comm]; exact A.comp_le a b b'

/-- Evaluation of the representable copresheaf `coYonedaObj S A a` on an object `b : A.Ob`. -/
@[simp] theorem coYonedaObj_obj (S : SymMonClosedPoset V) (A : PCat.{u, v} S.toSymMonPoset)
    (a b : A.Ob) : ((coYonedaObj S A a).obj b : V) = A.hom a b := rfl

end SelfEnrichment

/-! ### 6. Functor `V`-categories and the enriched Yoneda and co-Yoneda embeddings -/

section FunctorCategoryAndYoneda
variable {V : Type u} [CompleteLattice V]

namespace PCat
variable {S : SymMonPoset V}
/-- The functor `V`-category `Fun(A, B)` of poset-enriched functors `PFunctor A B`, with
hom-objects given by `⨅ a : A.Ob, B.hom (F.obj a) (G.obj a)` in `V`. -/
def funCat (A : PCat.{u, v₁} S) (B : PCat.{u, v₂} S) : PCat.{u, max v₁ v₂} S where
  Ob := PFunctor A B
  hom F G := ⨅ a : A.Ob, B.hom (F.obj a) (G.obj a)
  comp_le F G H := le_iInf fun a ↦
    (S.tensor_mono (iInf_le (fun x ↦ B.hom (F.obj x) (G.obj x)) a)
      (iInf_le (fun x ↦ B.hom (G.obj x) (H.obj x)) a)).trans (B.comp_le _ _ _)
  id_le F := le_iInf fun a ↦ B.id_le (F.obj a)

/-- The object type of `A.funCat B` is `PFunctor A B`. -/
@[simp] theorem funCat_Ob (A : PCat.{u, v₁} S) (B : PCat.{u, v₂} S) :
    (A.funCat B).Ob = PFunctor A B := rfl

/-- The hom-object in `A.funCat B` from `F` to `G` is `⨅ a : A.Ob, B.hom (F.obj a) (G.obj a)`. -/
@[simp] theorem funCat_hom (A : PCat.{u, v₁} S) (B : PCat.{u, v₂} S) (F G : PFunctor A B) :
    (A.funCat B).hom F G = ⨅ a : A.Ob, B.hom (F.obj a) (G.obj a) := rfl

/-- The underlying preorder of `A.funCat B` coincides with `PFunctor.CanLe`. -/
theorem funCat_unit_le_hom_iff (A : PCat.{u, v₁} S) (B : PCat.{u, v₂} S) (F G : PFunctor A B) :
    S.unit ≤ (A.funCat B).hom F G ↔ F.CanLe G := by
  simp only [funCat_hom, le_iInf_iff, PFunctor.canLe_iff]
end PCat

namespace PFunctor
variable {S : SymMonPoset V}

/-- Precomposition along `F : PFunctor A' A` defines `(A.funCat B) → (A'.funCat B)`. -/
def precompFunctor {A' : PCat.{u, v₁} S} {A : PCat.{u, v₂} S} (F : PFunctor A' A)
    (B : PCat.{u, v₃} S) : PFunctor (A.funCat B) (A'.funCat B) where
  obj G := F.comp G
  map_le G H := by
    simp only [PCat.funCat_hom]
    exact le_iInf fun a' ↦ iInf_le (fun a ↦ B.hom (G.obj a) (H.obj a)) (F.obj a')

/-- Evaluation of `precompFunctor F B` on `G`. -/
@[simp] theorem precompFunctor_obj {A' : PCat.{u, v₁} S} {A : PCat.{u, v₂} S} (F : PFunctor A' A)
    (B : PCat.{u, v₃} S) (G : PFunctor A B) : (precompFunctor F B).obj G = F.comp G := rfl

/-- Precomposition by the identity is the identity on `A.funCat B`. -/
@[simp] theorem precompFunctor_id (A : PCat.{u, v₁} S) (B : PCat.{u, v₂} S) :
    precompFunctor (PFunctor.id A) B = PFunctor.id (A.funCat B) := rfl

/-- Contravariant functoriality of `precompFunctor`. -/
@[simp] theorem precompFunctor_comp {A'' : PCat.{u, v₁} S} {A' : PCat.{u, v₂} S}
    {A : PCat.{u, v₃} S} (F : PFunctor A'' A') (G : PFunctor A' A) (B : PCat.{u, v₄} S) :
    precompFunctor (F.comp G) B = (precompFunctor G B).comp (precompFunctor F B) := rfl

/-- Precomposition along a functor surjective on objects is fully faithful. -/
theorem precompFunctor_isFullyFaithful_of_surjective {A' : PCat.{u, v₁} S}
    {A : PCat.{u, v₂} S} {F : PFunctor A' A} (hsurj : Function.Surjective F.obj)
    (B : PCat.{u, v₃} S) : (precompFunctor F B).IsFullyFaithful := fun G H ↦ by
  refine le_antisymm ((precompFunctor F B).map_le G H) ?_
  change ⨅ a' : A'.Ob, B.hom (G.obj (F.obj a')) (H.obj (F.obj a')) ≤
    ⨅ a : A.Ob, B.hom (G.obj a) (H.obj a)
  refine le_iInf fun a ↦ ?_; obtain ⟨a', rfl⟩ := hsurj a
  exact iInf_le (fun x ↦ B.hom (G.obj (F.obj x)) (H.obj (F.obj x))) a'

/-- Monotonicity of `precompFunctor` with respect to `CanLe`. -/
theorem precompFunctor_mono {A' : PCat.{u, v₁} S} {A : PCat.{u, v₂} S} {F F' : PFunctor A' A}
    (hFF' : F.CanLe F') (B : PCat.{u, v₃} S) :
    (precompFunctor F B).CanLe (precompFunctor F' B) := fun G ↦ by
  change S.unit ≤ (A'.funCat B).hom (F.comp G) (F'.comp G)
  rw [PCat.funCat_unit_le_hom_iff]; exact hFF'.whiskerRight G

/-- Postcomposition along `G : PFunctor B B'` defines `(A.funCat B) → (A.funCat B')`. -/
def postcompFunctor (A : PCat.{u, v₁} S) {B : PCat.{u, v₂} S} {B' : PCat.{u, v₃} S}
    (G : PFunctor B B') : PFunctor (A.funCat B) (A.funCat B') where
  obj F := F.comp G
  map_le F H := by
    simp only [PCat.funCat_hom]
    exact le_iInf fun a ↦
      (iInf_le (fun x ↦ B.hom (F.obj x) (H.obj x)) a).trans (G.map_le (F.obj a) (H.obj a))

/-- Evaluation of `postcompFunctor A G` on `F`. -/
@[simp] theorem postcompFunctor_obj (A : PCat.{u, v₁} S) {B : PCat.{u, v₂} S}
    {B' : PCat.{u, v₃} S} (G : PFunctor B B') (F : PFunctor A B) :
    (postcompFunctor A G).obj F = F.comp G := rfl

/-- Postcomposition by the identity is the identity on `A.funCat B`. -/
@[simp] theorem postcompFunctor_id (A : PCat.{u, v₁} S) (B : PCat.{u, v₂} S) :
    postcompFunctor A (PFunctor.id B) = PFunctor.id (A.funCat B) := rfl

/-- Functoriality of `postcompFunctor`. -/
@[simp] theorem postcompFunctor_comp (A : PCat.{u, v₁} S) {B : PCat.{u, v₂} S}
    {B' : PCat.{u, v₃} S} {B'' : PCat.{u, v₄} S} (G : PFunctor B B') (H : PFunctor B' B'') :
    postcompFunctor A (G.comp H) = (postcompFunctor A G).comp (postcompFunctor A H) := rfl

/-- Postcomposition along a fully faithful functor is fully faithful. -/
theorem postcompFunctor_isFullyFaithful (A : PCat.{u, v₁} S) {B : PCat.{u, v₂} S}
    {B' : PCat.{u, v₃} S} {G : PFunctor B B'} (hG : G.IsFullyFaithful) :
    (postcompFunctor A G).IsFullyFaithful := fun F H ↦ by
  change ⨅ a : A.Ob, B.hom (F.obj a) (H.obj a) =
    ⨅ a : A.Ob, B'.hom (G.obj (F.obj a)) (G.obj (H.obj a))
  exact iInf_congr fun a ↦ hG (F.obj a) (H.obj a)

/-- Monotonicity of `postcompFunctor` with respect to `CanLe`. -/
theorem postcompFunctor_mono (A : PCat.{u, v₁} S) {B : PCat.{u, v₂} S} {B' : PCat.{u, v₃} S}
    {G G' : PFunctor B B'} (hGG' : G.CanLe G') :
    (postcompFunctor A G).CanLe (postcompFunctor A G') := fun F ↦ by
  change S.unit ≤ (A.funCat B').hom (F.comp G) (F.comp G')
  rw [PCat.funCat_unit_le_hom_iff]; exact hGG'.whiskerLeft F

end PFunctor

/-- Functoriality of `PCat.funCat` on poset-enriched isomorphisms `PIso`. -/
def PIso.funCatCongr {S : SymMonPoset V} {A : PCat.{u, v₁} S} {A' : PCat.{u, v₂} S}
    {B : PCat.{u, v₃} S} {B' : PCat.{u, v₄} S} (e₁ : PIso A A') (e₂ : PIso B B') :
    PIso (A.funCat B) (A'.funCat B') where
  hom := (PFunctor.precompFunctor e₁.inv B).comp (PFunctor.postcompFunctor A' e₂.hom)
  inv := (PFunctor.precompFunctor e₁.hom B').comp (PFunctor.postcompFunctor A e₂.inv)
  hom_inv_id := by
    ext F; refine PFunctor.ext (funext fun a ↦ ?_)
    change e₂.inv.obj (e₂.hom.obj (F.obj (e₁.inv.obj (e₁.hom.obj a)))) = F.obj a
    rw [e₁.hom_inv_id_obj, e₂.hom_inv_id_obj]
  inv_hom_id := by
    ext G; refine PFunctor.ext (funext fun a' ↦ ?_)
    change e₂.hom.obj (e₂.inv.obj (G.obj (e₁.hom.obj (e₁.inv.obj a')))) = G.obj a'
    rw [e₁.inv_hom_id_obj, e₂.inv_hom_id_obj]

/-- Evaluation of `(PIso.funCatCongr e₁ e₂).hom` on `F : PFunctor A B`. -/
@[simp] theorem PIso.funCatCongr_hom_obj {S : SymMonPoset V} {A : PCat.{u, v₁} S}
    {A' : PCat.{u, v₂} S} {B : PCat.{u, v₃} S} {B' : PCat.{u, v₄} S}
    (e₁ : PIso A A') (e₂ : PIso B B') (F : PFunctor A B) :
    (PIso.funCatCongr e₁ e₂).hom.obj F = (e₁.inv.comp F).comp e₂.hom := rfl

/-- Evaluation of `(PIso.funCatCongr e₁ e₂).inv` on `G : PFunctor A' B'`. -/
@[simp] theorem PIso.funCatCongr_inv_obj {S : SymMonPoset V} {A : PCat.{u, v₁} S}
    {A' : PCat.{u, v₂} S} {B : PCat.{u, v₃} S} {B' : PCat.{u, v₄} S}
    (e₁ : PIso A A') (e₂ : PIso B B') (G : PFunctor A' B') :
    (PIso.funCatCongr e₁ e₂).inv.obj G = (e₁.hom.comp G).comp e₂.inv := rfl

/-- The presheaf `V`-category `Fun(A.op, S.selfCat)` on `A`. -/
abbrev presheafCat (S : SymMonClosedPoset V) (A : PCat.{u, v} S.toSymMonPoset) :
    PCat.{u, max v u} S.toSymMonPoset := A.op.funCat S.selfCat

/-- The op-copresheaf `V`-category `(Fun(A, S.selfCat)).op` on `A`. -/
abbrev opCopresheafCat (S : SymMonClosedPoset V) (A : PCat.{u, v} S.toSymMonPoset) :
    PCat.{u, max v u} S.toSymMonPoset := (A.funCat S.selfCat).op

section Yoneda
variable (S : SymMonClosedPoset V) (A : PCat.{u, v} S.toSymMonPoset)

/-- Explicit infimum formula for hom-objects in `presheafCat S A`. -/
theorem presheafCat_hom (P Q : Presheaf S A) :
    (presheafCat S A).hom P Q = ⨅ a : A.Ob, S.ihom (P.obj a) (Q.obj a) := rfl

/-- Explicit infimum formula for hom-objects in `opCopresheafCat S A`. -/
theorem opCopresheafCat_hom (Q R : Copresheaf S A) :
    (opCopresheafCat S A).hom Q R = ⨅ a : A.Ob, S.ihom (R.obj a) (Q.obj a) := rfl

/-- The enriched Yoneda lemma for poset-enriched categories: for every `b : A.Ob` and
presheaf `P : Presheaf S A`, `(presheafCat S A).hom (yonedaObj S A b) P = P.obj b`. -/
theorem yoneda_hom_eq (b : A.Ob) (P : Presheaf S A) :
    (presheafCat S A).hom (yonedaObj S A b) P = P.obj b := by
  rw [presheafCat_hom]
  refine le_antisymm ?_ (le_iInf fun a ↦ (S.le_ihom_comm _ _ _).mpr (P.map_le b a))
  rw [← S.toSymClosedPoset.ihom_unit (P.obj b)]
  exact (iInf_le (fun a : A.Ob ↦ S.ihom ((yonedaObj S A b).obj a) (P.obj a)) b).trans
    (S.ihom_mono_left (P.obj b) (A.id_le b))

/-- The enriched co-Yoneda lemma for poset-enriched categories: for every `a : A.Ob` and
copresheaf `Q : Copresheaf S A`, `(opCopresheafCat S A).hom Q (coYonedaObj S A a) = Q.obj a`. -/
theorem coYoneda_hom_eq (a : A.Ob) (Q : Copresheaf S A) :
    (opCopresheafCat S A).hom Q (coYonedaObj S A a) = Q.obj a := by
  rw [opCopresheafCat_hom]
  refine le_antisymm ?_ (le_iInf fun b ↦ (S.le_ihom_comm _ _ _).mpr (Q.map_le a b))
  rw [← S.toSymClosedPoset.ihom_unit (Q.obj a)]
  exact (iInf_le (fun b : A.Ob ↦ S.ihom ((coYonedaObj S A a).obj b) (Q.obj b)) a).trans
    (S.ihom_mono_left (Q.obj a) (A.id_le a))

/-- The enriched Yoneda embedding `yoneda S A : PFunctor A (presheafCat S A)` sending
`b : A.Ob` to `yonedaObj S A b`. -/
def yoneda : PFunctor A (presheafCat S A) where
  obj := yonedaObj S A; map_le a b := (yoneda_hom_eq S A a (yonedaObj S A b)).ge

/-- Evaluation of `yoneda S A` on objects. -/
@[simp] theorem yoneda_obj (b : A.Ob) : (yoneda S A).obj b = yonedaObj S A b := rfl

/-- The enriched Yoneda embedding `yoneda S A` is fully faithful. -/
theorem yoneda_isFullyFaithful : (yoneda S A).IsFullyFaithful :=
  fun a b ↦ (yoneda_hom_eq S A a (yonedaObj S A b)).symm

/-- The enriched co-Yoneda embedding `coYoneda S A : PFunctor A (opCopresheafCat S A)` sending
`a : A.Ob` to `coYonedaObj S A a`. -/
def coYoneda : PFunctor A (opCopresheafCat S A) where
  obj := coYonedaObj S A; map_le a b := (coYoneda_hom_eq S A b (coYonedaObj S A a)).ge

/-- Evaluation of `coYoneda S A` on objects. -/
@[simp] theorem coYoneda_obj (a : A.Ob) : (coYoneda S A).obj a = coYonedaObj S A a := rfl

/-- The enriched co-Yoneda embedding `coYoneda S A` is fully faithful. -/
theorem coYoneda_isFullyFaithful : (coYoneda S A).IsFullyFaithful :=
  fun a b ↦ (coYoneda_hom_eq S A b (coYonedaObj S A a)).symm

/-- If the underlying preorder of `A` is antisymmetric (skeletal), then `yoneda S A` is
injective on objects. -/
theorem yoneda_obj_injective_of_antisymm
    (hanti : ∀ a b : A.Ob, S.unit ≤ A.hom a b → S.unit ≤ A.hom b a → a = b) :
    Function.Injective (yoneda S A).obj := by
  intro a b h
  have h1 : A.hom a a = A.hom a b := by
    simpa [yoneda_obj] using congrArg (fun P : Presheaf S A ↦ (P.obj a : V)) h
  have h2 : A.hom b a = A.hom b b := by
    simpa [yoneda_obj] using congrArg (fun P : Presheaf S A ↦ (P.obj b : V)) h
  exact hanti a b ((A.id_le a).trans_eq h1) ((A.id_le b).trans_eq h2.symm)

end Yoneda
end FunctorCategoryAndYoneda

/-! ### 7. Canonical benchmark examples over `boolSMC` and `extIntSMC` -/

section Benchmarks

/-- Two-object non-discrete poset-enriched category over `boolSMC` representing `false ≤ true`. -/
def boolTwoCat : PCat.{0, 0} boolSMC.toSymMonPoset where
  Ob := Bool; hom a b := !a || b
  comp_le a b c := by cases a <;> cases b <;> cases c <;> decide
  id_le a := by cases a <;> decide

/-- Discrete two-object poset-enriched category over `boolSMC` (`hom a b := a == b`). -/
def boolDiscCat : PCat.{0, 0} boolSMC.toSymMonPoset where
  Ob := Bool; hom a b := a == b
  comp_le a b c := by cases a <;> cases b <;> cases c <;> decide
  id_le a := by cases a <;> decide

/-- Full faithfulness of `yoneda` and `coYoneda` and sample hom values on `boolTwoCat`. -/
theorem boolTwoCat_yoneda_sample :
    (yoneda boolSMC boolTwoCat).IsFullyFaithful ∧
    (coYoneda boolSMC boolTwoCat).IsFullyFaithful ∧
    boolTwoCat.hom false true = true ∧ boolTwoCat.hom true false = false ∧
    (presheafCat boolSMC boolTwoCat).hom
      (yonedaObj boolSMC boolTwoCat (false : boolTwoCat.Ob))
      (yonedaObj boolSMC boolTwoCat (true : boolTwoCat.Ob)) = true ∧
    (presheafCat boolSMC boolTwoCat).hom
      (yonedaObj boolSMC boolTwoCat (true : boolTwoCat.Ob))
      (yonedaObj boolSMC boolTwoCat (false : boolTwoCat.Ob)) = false :=
  ⟨yoneda_isFullyFaithful boolSMC boolTwoCat, coYoneda_isFullyFaithful boolSMC boolTwoCat,
    rfl, rfl, (yoneda_hom_eq boolSMC boolTwoCat false _).trans rfl,
    (yoneda_hom_eq boolSMC boolTwoCat true _).trans rfl⟩

/-- The negation map `Bool.not` induces a `PIso` between `boolTwoCat` and `boolTwoCat.op`. -/
def boolTwoCatIsoOp : PIso boolTwoCat boolTwoCat.op :=
  PIso.ofFullyFaithfulEquiv
    { obj := Bool.not, map_le := fun a b ↦ by cases a <;> cases b <;> decide }
    (fun a b ↦ by cases a <;> cases b <;> decide)
    (Equiv.mk Bool.not Bool.not Bool.not_not Bool.not_not) (fun _ ↦ rfl)

/-- Sharpness of full faithfulness in `isIso_iff_isFullyFaithful_and_bijective`: the identity
map `boolDiscCat → boolTwoCat` is bijective on objects yet is not a categorical isomorphism. -/
theorem boolDiscToTwo_bijective_and_not_isIso :
    let F : boolDiscCat ⟶ boolTwoCat :=
      ({ obj := id, map_le := fun a b ↦ by cases a <;> cases b <;> decide } :
        PFunctor boolDiscCat boolTwoCat)
    Function.Bijective F.obj ∧ ¬ CategoryTheory.IsIso F := by
  intro F; refine ⟨Function.bijective_id, fun hIso ↦ ?_⟩
  exact absurd (((PCat.isIso_iff_isFullyFaithful_and_bijective F).mp hIso).1 false true)
    (by decide)

/-- Explicit weight matrix for `extIntTwoCat` on `Fin 2`. -/
def extIntTwoHom : Fin 2 → Fin 2 → (WithTop (WithBot ℤ))ᵒᵈ
  | 0, 0 => toDual (((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))
  | 0, 1 => toDual (((-2 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))
  | 1, 0 => toDual (((5 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))
  | 1, 1 => toDual (((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))

/-- Asymmetric two-object poset-enriched category over `extIntSMC` with weights `d(0, 1) = -2`,
`d(1, 0) = 5`, `d(0, 0) = d(1, 1) = 0`. -/
noncomputable def extIntTwoCat : PCat.{0, 0} extIntSMC.toSymMonPoset where
  Ob := Fin 2; hom := extIntTwoHom
  comp_le a b c := by
    change toDual (ofDual (extIntTwoHom a b) + ofDual (extIntTwoHom b c)) ≤ extIntTwoHom a c
    revert a b c; decide
  id_le a := by change toDual (0 : WithTop (WithBot ℤ)) ≤ extIntTwoHom a a; revert a; decide

/-- Full faithfulness of `yoneda` and `coYoneda` and sample hom values on `extIntTwoCat`. -/
theorem extIntTwoCat_yoneda_sample :
    (yoneda extIntSMC extIntTwoCat).IsFullyFaithful ∧
    (coYoneda extIntSMC extIntTwoCat).IsFullyFaithful ∧
    (presheafCat extIntSMC extIntTwoCat).hom
      (yonedaObj extIntSMC extIntTwoCat ((0 : Fin 2) : extIntTwoCat.Ob))
      (yonedaObj extIntSMC extIntTwoCat ((1 : Fin 2) : extIntTwoCat.Ob)) =
      toDual (((-2 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ∧
    (opCopresheafCat extIntSMC extIntTwoCat).hom
      (coYonedaObj extIntSMC extIntTwoCat ((1 : Fin 2) : extIntTwoCat.Ob))
      (coYonedaObj extIntSMC extIntTwoCat ((0 : Fin 2) : extIntTwoCat.Ob)) =
      toDual (((5 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) :=
  ⟨yoneda_isFullyFaithful extIntSMC extIntTwoCat,
    coYoneda_isFullyFaithful extIntSMC extIntTwoCat,
    (yoneda_hom_eq extIntSMC extIntTwoCat (0 : Fin 2) _).trans rfl,
    (coYoneda_hom_eq extIntSMC extIntTwoCat (0 : Fin 2) _).trans rfl⟩

/-- Swapping `0` and `1` (`Fin.rev`) induces a `PIso` between `extIntTwoCat` and
`extIntTwoCat.op`, giving a categorical isomorphism in `PCat extIntSMC.toSymMonPoset`. -/
noncomputable def extIntTwoCatIsoOp : PIso extIntTwoCat extIntTwoCat.op :=
  PIso.ofFullyFaithfulEquiv
    { obj := Fin.rev
      map_le := fun a b ↦ by
        revert a b; change ∀ a b : Fin 2, extIntTwoHom a b ≤ extIntTwoHom (Fin.rev b) (Fin.rev a)
        decide }
    (fun a b ↦ by
      revert a b; change ∀ a b : Fin 2, extIntTwoHom a b = extIntTwoHom (Fin.rev b) (Fin.rev a)
      decide)
    (Equiv.mk Fin.rev Fin.rev Fin.rev_rev Fin.rev_rev) (fun _ ↦ rfl)

/-- The forward functor of `extIntTwoCatIsoOp` is a categorical isomorphism. -/
theorem extIntTwoCatIsoOp_isIso :
    CategoryTheory.IsIso (X := extIntTwoCat) (Y := extIntTwoCat.op) extIntTwoCatIsoOp.hom := by
  rw [PCat.isIso_iff_isFullyFaithful_and_bijective]
  exact ⟨extIntTwoCatIsoOp.hom_isFullyFaithful, extIntTwoCatIsoOp.toEquiv.bijective⟩

/-- Discrete two-object poset-enriched category over `extIntSMC` (`0` on diagonal, `+∞` off
diagonal). -/
noncomputable def extIntDiscCat : PCat.{0, 0} extIntSMC.toSymMonPoset where
  Ob := Fin 2; hom a b := if a = b then toDual 0 else toDual ⊤
  comp_le a b c := by
    change toDual (ofDual (if a = b then toDual 0 else toDual ⊤) +
      ofDual (if b = c then toDual 0 else toDual ⊤)) ≤ if a = c then toDual 0 else toDual ⊤
    revert a b c; decide
  id_le a := by change toDual (0 : WithTop (WithBot ℤ)) ≤ if a = a then toDual 0 else toDual ⊤; simp

/-- Sharpness of `isIso_iff_isFullyFaithful_and_bijective` on `extIntTwoCat`: the inclusion
`extIntDiscCat → extIntTwoCat` is bijective on objects yet not fully faithful, hence not an
isomorphism. -/
theorem extIntDiscToTwo_bijective_and_not_isIso :
    let F : extIntDiscCat ⟶ extIntTwoCat :=
      ({ obj := id
         map_le := fun a b ↦ by
           revert a b
           change ∀ a b : Fin 2, (if a = b then toDual 0 else toDual ⊤) ≤ extIntTwoHom a b
           decide } : PFunctor extIntDiscCat extIntTwoCat)
    Function.Bijective F.obj ∧ ¬ F.IsFullyFaithful ∧ ¬ CategoryTheory.IsIso F := by
  intro F
  have hnff : ¬ F.IsFullyFaithful := fun h ↦ by
    have heq := congrArg (fun x : (WithTop (WithBot ℤ))ᵒᵈ ↦ ofDual x)
      (h ((0 : Fin 2) : extIntDiscCat.Ob) ((1 : Fin 2) : extIntDiscCat.Ob))
    change (⊤ : WithTop (WithBot ℤ)) = (((-2 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) at heq
    exact WithTop.top_ne_coe heq
  exact ⟨Function.bijective_id, hnff, fun hIso ↦
    hnff ((PCat.isIso_iff_isFullyFaithful_and_bijective F).mp hIso).1⟩

end Benchmarks

end CategoryTheory.PosetEnriched
