module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.TFAE

/-!
# Idempotent Monads, Six-Way Characterization, and Local-Subcategory Equivalence

This module develops `PaperLib`'s foundational categorical doctrine of idempotent monads on an
arbitrary category `C`:

1. **Definitions and `T`-local objects**:
   `CategoryTheory.Monad.IsIdempotent`, `CategoryTheory.Monad.isLocalObj`,
   `CategoryTheory.Monad.LocalSubcategory`, and closure of `T`-local objects under isomorphisms.
2. **Six-way equivalence**:
   `CategoryTheory.Monad.isIdempotent_tfae` characterizing idempotence via natural/componentwise
   invertibility of `T.μ`, invertibility of `T.η.app (T.obj X)` and `T.map (T.η.app X)`,
   coincidence `T.η.app (T.obj X) = T.map (T.η.app X)`, and full faithfulness of `T.forget`,
   together with explicit inverse formulas (`CategoryTheory.Monad.μAppIso`,
   `CategoryTheory.Monad.inv_μ_app_eq_η_app`, `CategoryTheory.Monad.inv_μ_app_eq_map_η`) and
   reflectivity of `T.forget`.
3. **Algebras and `T`-local subcategory equivalence**:
   carrier-wise uniqueness of `T`-algebras (`CategoryTheory.Monad.Algebra.ext_of_isIdempotent`,
   `CategoryTheory.Monad.existsUnique_algebra_iff_isLocalObj`), equivalence
   `T.Algebra ≌ T.LocalSubcategory` over `C` (`CategoryTheory.Monad.algebraEquivLocalSubcategory`),
   modal reflector `CategoryTheory.Monad.localReflector`, reflective adjunction
   `CategoryTheory.Monad.localReflectorAdjunction`, essential-image characterization
   (`CategoryTheory.Monad.essImage_forget_iff_isLocalObj`), and the reflective-to-monad bridge
   (`CategoryTheory.Adjunction.isIdempotent_toMonad`,
   `CategoryTheory.Adjunction.isLocalObj_toMonad_iff_essImage`).

## Main declarations

- `CategoryTheory.Monad.IsIdempotent`, `CategoryTheory.Monad.isIdempotent_iff`,
  `CategoryTheory.Monad.isLocalObj`, `CategoryTheory.Monad.LocalSubcategory`,
  `CategoryTheory.Monad.isIdempotent_tfae`, `CategoryTheory.Monad.μAppIso`,
  `CategoryTheory.Monad.Algebra.a_comp_η_app`, `CategoryTheory.Monad.Algebra.ext_of_isIdempotent`,
  `CategoryTheory.Monad.algebraOfIsLocal`, `CategoryTheory.Monad.algebraEquivLocalSubcategory`,
  `CategoryTheory.Monad.localReflector`, `CategoryTheory.Monad.localReflectorAdjunction`,
  `CategoryTheory.Monad.isIdempotent_iff_forall_algebra_isIso_unit_app`,
  `CategoryTheory.Monad.existsUnique_algebra_iff_isLocalObj`,
  `CategoryTheory.Monad.essImage_forget_iff_isLocalObj`,
  `CategoryTheory.Adjunction.isIdempotent_toMonad`,
  `CategoryTheory.Adjunction.isLocalObj_toMonad_iff_essImage`.
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂ v u

namespace Monad

section Definitions

variable {C : Type u} [Category.{v} C]

/-- A monad `T` on a category `C` is idempotent if its multiplication natural transformation
`T.μ : (T : C ⥤ C) ⋙ T ⟶ T` is an isomorphism. -/
class IsIdempotent (T : Monad C) : Prop where
  /-- Multiplication `T.μ` is a natural isomorphism. -/
  isIso_μ : IsIso T.μ := by infer_instance

/-- For an idempotent monad `T`, the multiplication natural transformation `T.μ` is an
isomorphism. -/
instance instIsIsoμOfIsIdempotent (T : Monad C) [T.IsIdempotent] : IsIso T.μ :=
  IsIdempotent.isIso_μ

/-- For an idempotent monad `T`, every component `T.μ.app X : T.obj (T.obj X) ⟶ T.obj X` is an
isomorphism. -/
instance instIsIsoμAppOfIsIdempotent (T : Monad C) [T.IsIdempotent] (X : C) :
    IsIso (T.μ.app X) :=
  inferInstance

/-- A monad `T` is idempotent if and only if its multiplication `T.μ` is a natural isomorphism. -/
@[simp, grind =]
theorem isIdempotent_iff (T : Monad C) : T.IsIdempotent ↔ IsIso T.μ :=
  ⟨fun h ↦ h.isIso_μ, fun h ↦ ⟨h⟩⟩

/-- The object property of `T`-local (or modal) objects in `C`, consisting of those objects `X`
whose unit component `T.η.app X : X ⟶ T.obj X` is an isomorphism. -/
def isLocalObj (T : Monad C) : ObjectProperty C :=
  fun X ↦ IsIso (T.η.app X)

/-- Definitional unfolding of `Monad.isLocalObj`. -/
lemma isLocalObj_def (T : Monad C) : T.isLocalObj = fun X ↦ IsIso (T.η.app X) := rfl

/-- An object `X` is `T`-local if and only if its unit component `T.η.app X` is an isomorphism. -/
@[simp, grind =]
lemma isLocalObj_iff (T : Monad C) (X : C) : T.isLocalObj X ↔ IsIso (T.η.app X) := Iff.rfl

/-- The property of being `T`-local is closed under isomorphisms in `C`. -/
instance instIsClosedUnderIsomorphismsIsLocalObj (T : Monad C) :
    T.isLocalObj.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    rw [isLocalObj_iff] at hX ⊢
    have hnat : T.η.app Y = e.inv ≫ T.η.app X ≫ T.map e.hom := by
      have h := T.η.naturality e.hom
      dsimp at h
      rw [← h, Iso.inv_hom_id_assoc]
    rw [hnat]
    infer_instance

/-- Two isomorphic objects of `C` are simultaneously `T`-local. -/
theorem isLocalObj_iff_of_iso (T : Monad C) {X Y : C} (e : X ≅ Y) :
    T.isLocalObj X ↔ T.isLocalObj Y :=
  T.isLocalObj.prop_iff_of_iso e

/-- The full subcategory `C^T_loc` of `C` spanned by the `T`-local objects, with canonical fully
faithful inclusion `T.isLocalObj.ι : T.LocalSubcategory ⥤ C`. -/
abbrev LocalSubcategory (T : Monad C) : Type u :=
  T.isLocalObj.FullSubcategory

/-- For every object `Y` of `T.LocalSubcategory`, the unit component `T.η.app Y.obj` is an
isomorphism in `C`. -/
instance instIsIsoηAppOfLocalSubcategory {T : Monad C} (Y : T.LocalSubcategory) :
    IsIso (T.η.app Y.obj) :=
  (T.isLocalObj_iff Y.obj).mp Y.property

end Definitions

section SixWayEquivalence

variable {C : Type u} [Category.{v} C]

/-- For an idempotent monad `T`, the unit at `T.obj X` is an isomorphism for every `X : C`
(equivalently, every `T.obj X` is `T`-local). -/
instance instIsIsoηAppObj (T : Monad C) [T.IsIdempotent] (X : C) :
    IsIso (T.η.app (T.obj X)) :=
  isIso_of_comp_hom_eq_id (T.μ.app X) (T.left_unit X)

/-- Every free image `T.obj X` of an idempotent monad `T` is `T`-local. -/
theorem isLocalObj_obj (T : Monad C) [T.IsIdempotent] (X : C) :
    T.isLocalObj (T.obj X) :=
  (T.isLocalObj_iff (T.obj X)).mpr inferInstance

/-- For an idempotent monad `T`, the whiskered units `T.η.app (T.obj X)` and `T.map (T.η.app X)`
coincide for every `X : C`. -/
theorem η_app_obj_eq_map_η (T : Monad C) [T.IsIdempotent] (X : C) :
    T.η.app (T.obj X) = T.map (T.η.app X) :=
  (T.map_unit_app X).symm

/-- For an idempotent monad `T`, the mapped unit `T.map (T.η.app X)` is an isomorphism for every
`X : C`. -/
instance instIsIsoMapηApp (T : Monad C) [T.IsIdempotent] (X : C) :
    IsIso (T.map (T.η.app X)) := by
  rw [← T.η_app_obj_eq_map_η X]
  infer_instance

/-- The bundled component isomorphism `T.obj (T.obj X) ≅ T.obj X` of an idempotent monad `T`,
with forward morphism `T.μ.app X` and explicit inverse `T.η.app (T.obj X)`. -/
@[simps]
def μAppIso (T : Monad C) [T.IsIdempotent] (X : C) : T.obj (T.obj X) ≅ T.obj X where
  hom := T.μ.app X
  inv := T.η.app (T.obj X)
  hom_inv_id := by
    rw [← cancel_mono (T.μ.app X), Category.assoc, T.left_unit,
      Category.comp_id, Category.id_comp]
  inv_hom_id := T.left_unit X

/-- Definitional characterization of `Monad.μAppIso`. -/
lemma μAppIso_def (T : Monad C) [T.IsIdempotent] (X : C) :
    (T.μAppIso X).hom = T.μ.app X ∧ (T.μAppIso X).inv = T.η.app (T.obj X) :=
  ⟨rfl, rfl⟩

/-- For an idempotent monad `T`, the inverse of `T.μ.app X` is `T.η.app (T.obj X)`. -/
@[simp, grind =]
theorem inv_μ_app_eq_η_app (T : Monad C) [T.IsIdempotent] (X : C) :
    inv (T.μ.app X) = T.η.app (T.obj X) :=
  IsIso.inv_eq_of_inv_hom_id (T.left_unit X)

/-- For an idempotent monad `T`, the inverse of `T.μ.app X` also equals `T.map (T.η.app X)`. -/
theorem inv_μ_app_eq_map_η (T : Monad C) [T.IsIdempotent] (X : C) :
    inv (T.μ.app X) = T.map (T.η.app X) :=
  IsIso.inv_eq_of_inv_hom_id (T.right_unit X)

/-- A monad whose multiplication components `T.μ.app X` are all isomorphisms is idempotent. -/
theorem IsIdempotent.of_isIso_μ_app {T : Monad C} (h : ∀ X : C, IsIso (T.μ.app X)) :
    T.IsIdempotent :=
  ⟨NatIso.isIso_of_isIso_app T.μ⟩

/-- A monad for which `T.η.app (T.obj X)` is an isomorphism for every `X : C` is idempotent. -/
theorem IsIdempotent.of_isIso_η_app_obj {T : Monad C}
    (h : ∀ X : C, IsIso (T.η.app (T.obj X))) : T.IsIdempotent := by
  refine IsIdempotent.of_isIso_μ_app fun X ↦ ?_
  have := h X
  exact isIso_of_hom_comp_eq_id (T.η.app (T.obj X)) (T.left_unit X)

/-- A monad for which `T.map (T.η.app X)` is an isomorphism for every `X : C` is idempotent. -/
theorem IsIdempotent.of_isIso_map_η_app {T : Monad C}
    (h : ∀ X : C, IsIso (T.map (T.η.app X))) : T.IsIdempotent := by
  refine IsIdempotent.of_isIso_μ_app fun X ↦ ?_
  have := h X
  exact isIso_of_hom_comp_eq_id (T.map (T.η.app X)) (T.right_unit X)

/-- A monad satisfying `T.η.app (T.obj X) = T.map (T.η.app X)` for every `X : C` is idempotent. -/
theorem IsIdempotent.of_η_app_eq_map_η {T : Monad C}
    (h : ∀ X : C, T.η.app (T.obj X) = T.map (T.η.app X)) : T.IsIdempotent := by
  refine IsIdempotent.of_isIso_μ_app fun X ↦ ⟨⟨T.η.app (T.obj X), ?_, T.left_unit X⟩⟩
  calc
    T.μ.app X ≫ T.η.app (T.obj X)
        = T.η.app (T.obj (T.obj X)) ≫ T.map (T.μ.app X) := T.η.naturality (T.μ.app X)
    _ = T.map (T.η.app (T.obj X)) ≫ T.map (T.μ.app X) := by rw [h (T.obj X)]
    _ = T.toFunctor.map (T.η.app (T.obj X) ≫ T.μ.app X) := (T.toFunctor.map_comp _ _).symm
    _ = 𝟙 (T.obj (T.obj X)) := by rw [T.left_unit]; exact T.toFunctor.map_id (T.obj X)

/-- For an Eilenberg–Moore algebra `A` over an idempotent monad `T`, `A.a ≫ T.η.app A.A` is the
identity on `T.obj A.A`. -/
@[reassoc (attr := simp)]
theorem Algebra.a_comp_η_app {T : Monad C} [T.IsIdempotent] (A : T.Algebra) :
    A.a ≫ T.η.app A.A = 𝟙 (T.obj A.A) := by
  calc
    A.a ≫ T.η.app A.A = T.η.app (T.obj A.A) ≫ T.map A.a := T.η.naturality A.a
    _ = T.map (T.η.app A.A) ≫ T.map A.a := by rw [T.η_app_obj_eq_map_η A.A]
    _ = T.toFunctor.map (T.η.app A.A ≫ A.a) := (T.toFunctor.map_comp _ _).symm
    _ = 𝟙 (T.obj A.A) := by rw [A.unit]; exact T.toFunctor.map_id A.A

/-- Every Eilenberg–Moore algebra `A` over an idempotent monad `T` has invertible unit component
`T.η.app A.A`. -/
instance instIsIsoηAppAlgebra {T : Monad C} [T.IsIdempotent] (A : T.Algebra) :
    IsIso (T.η.app A.A) :=
  ⟨⟨A.a, A.unit, Algebra.a_comp_η_app A⟩⟩

/-- For an idempotent monad `T`, the Eilenberg–Moore forgetful functor `T.forget` is full: every
morphism between underlying carriers automatically intertwines the algebra structure maps. -/
instance instFullForget (T : Monad C) [T.IsIdempotent] : T.forget.Full where
  map_surjective {A B} g :=
    ⟨{ f := g
       h := by
         have hnat : (g : A.A ⟶ B.A) ≫ T.η.app B.A = T.η.app A.A ≫ T.map g := by
           simpa using T.η.naturality (g : A.A ⟶ B.A)
         calc
           T.map g ≫ B.a
               = (A.a ≫ T.η.app A.A) ≫ T.map g ≫ B.a := by
                   rw [Algebra.a_comp_η_app, Category.id_comp]
           _ = A.a ≫ (T.η.app A.A ≫ T.map g) ≫ B.a := by simp only [Category.assoc]
           _ = A.a ≫ (g ≫ T.η.app B.A) ≫ B.a := by rw [← hnat]
           _ = A.a ≫ g := by
                 rw [Category.assoc, B.unit]
                 exact congrArg (A.a ≫ ·) (Category.comp_id (g : A.A ⟶ B.A)) }, rfl⟩

/-- For an idempotent monad `T`, the Eilenberg–Moore forgetful functor `T.forget` is a reflective
inclusion with left adjoint `T.free`. -/
instance instReflectiveForget (T : Monad C) [T.IsIdempotent] : Reflective T.forget where
  L := T.free
  adj := T.adj

/-- A monad `T` whose Eilenberg–Moore forgetful functor `T.forget` is full is idempotent. -/
theorem IsIdempotent.of_full_forget {T : Monad C} [hfull : T.forget.Full] : T.IsIdempotent := by
  refine IsIdempotent.of_η_app_eq_map_η fun X ↦ ?_
  obtain ⟨φ, hφ⟩ := hfull.map_surjective
    (X := T.free.obj X) (Y := T.free.obj (T.obj X)) (T.η.app (T.obj X))
  have hlift : T.map (T.η.app (T.obj X)) ≫ T.μ.app (T.obj X) =
      T.μ.app X ≫ T.η.app (T.obj X) := by
    have hh := φ.h
    dsimp [Monad.free] at hφ hh
    rwa [hφ] at hh
  have hru : (T.map (T.η.app X) : T.obj X ⟶ T.obj (T.obj X)) ≫ T.μ.app X = 𝟙 (T.obj X) :=
    T.right_unit X
  have hrhs : T.map (T.η.app X) ≫ T.μ.app X ≫ T.η.app (T.obj X) = T.η.app (T.obj X) := by
    rw [← Category.assoc, hru]
    exact Category.id_comp _
  have hηnat : (T.η.app X : X ⟶ T.obj X) ≫ T.η.app (T.obj X) =
      T.η.app X ≫ T.map (T.η.app X) := by
    simpa using T.η.naturality (T.η.app X : X ⟶ T.obj X)
  have hμnat : T.map (T.map (T.η.app X)) ≫ T.μ.app (T.obj X) =
      T.μ.app X ≫ T.map (T.η.app X) :=
    T.μ.naturality (T.η.app X : X ⟶ T.obj X)
  have hlhs : T.map (T.η.app X) ≫ T.map (T.η.app (T.obj X)) ≫ T.μ.app (T.obj X) =
      T.map (T.η.app X) := by
    calc
      T.map (T.η.app X) ≫ T.map (T.η.app (T.obj X)) ≫ T.μ.app (T.obj X)
          = T.toFunctor.map ((T.η.app X : X ⟶ T.obj X) ≫ T.η.app (T.obj X)) ≫
              T.μ.app (T.obj X) := by
              rw [T.toFunctor.map_comp, Category.assoc]
      _ = T.toFunctor.map (T.η.app X ≫ T.map (T.η.app X)) ≫ T.μ.app (T.obj X) := by
            rw [hηnat]
      _ = T.map (T.η.app X) ≫ T.map (T.map (T.η.app X)) ≫ T.μ.app (T.obj X) := by
            rw [T.toFunctor.map_comp, Category.assoc]
      _ = T.map (T.η.app X) ≫ T.μ.app X ≫ T.map (T.η.app X) := by
            rw [hμnat]
      _ = T.map (T.η.app X) := by
            rw [← Category.assoc, hru]
            exact Category.id_comp _
  exact (hrhs.symm.trans (congrArg (T.map (T.η.app X) ≫ ·) hlift.symm)).trans hlhs

/-- Six-way equivalence characterizing idempotence of a monad `T : Monad C` via natural or
componentwise invertibility of `T.μ`, invertibility of `T.η.app (T.obj X)` or
`T.map (T.η.app X)`, coincidence `T.η.app (T.obj X) = T.map (T.η.app X)`, and full
faithfulness of `T.forget`. -/
theorem isIdempotent_tfae (T : Monad C) :
    List.TFAE
      [T.IsIdempotent,
       ∀ X : C, IsIso (T.μ.app X),
       ∀ X : C, IsIso (T.η.app (T.obj X)),
       ∀ X : C, IsIso (T.map (T.η.app X)),
       ∀ X : C, T.η.app (T.obj X) = T.map (T.η.app X),
       T.forget.Full ∧ T.forget.Faithful] := by
  tfae_have 1 → 2 := fun _ X ↦ inferInstance
  tfae_have 2 → 3 := fun h X ↦ by
    have := h X
    exact isIso_of_comp_hom_eq_id (T.μ.app X) (T.left_unit X)
  tfae_have 3 → 2 := fun h X ↦ by
    have := h X
    exact isIso_of_hom_comp_eq_id (T.η.app (T.obj X)) (T.left_unit X)
  tfae_have 2 → 4 := fun h X ↦ by
    have := h X
    exact isIso_of_comp_hom_eq_id (T.μ.app X) (T.right_unit X)
  tfae_have 4 → 2 := fun h X ↦ by
    have := h X
    exact isIso_of_hom_comp_eq_id (T.map (T.η.app X)) (T.right_unit X)
  tfae_have 2 → 5 := fun h X ↦ by
    have : T.IsIdempotent := IsIdempotent.of_isIso_μ_app h
    exact T.η_app_obj_eq_map_η X
  tfae_have 5 → 1 := fun h ↦ IsIdempotent.of_η_app_eq_map_η h
  tfae_have 1 → 6 := fun _ ↦ ⟨inferInstance, inferInstance⟩
  tfae_have 6 → 1 := fun ⟨hfull, _⟩ ↦ @IsIdempotent.of_full_forget C _ T hfull
  tfae_finish

end SixWayEquivalence

section LocalEquivalence

variable {C : Type u} [Category.{v} C]

/-- Every Eilenberg–Moore algebra `A` over an idempotent monad `T` has a `T`-local underlying
carrier `A.A`. -/
theorem Algebra.isLocalObj_A {T : Monad C} [T.IsIdempotent] (A : T.Algebra) :
    T.isLocalObj A.A :=
  (T.isLocalObj_iff A.A).mpr inferInstance

/-- The structure morphism `A.a` of an Eilenberg–Moore algebra over an idempotent monad `T` is
uniquely determined as `inv (T.η.app A.A)`. -/
theorem Algebra.a_eq_inv_η_app {T : Monad C} [T.IsIdempotent] (A : T.Algebra) :
    A.a = inv (T.η.app A.A) :=
  IsIso.eq_inv_of_hom_inv_id A.unit

/-- For an idempotent monad `T`, any two retractions `a₁, a₂ : T.obj X ⟶ X` of `T.η.app X`
are equal. -/
theorem retraction_η_app_unique (T : Monad C) [T.IsIdempotent] {X : C}
    {a₁ a₂ : T.obj X ⟶ X} (h₁ : T.η.app X ≫ a₁ = 𝟙 X)
    (h₂ : T.η.app X ≫ a₂ = 𝟙 X) : a₁ = a₂ := by
  have : IsSplitMono (T.η.app X) := ⟨⟨⟨a₁, h₁⟩⟩⟩
  have : IsIso (T.η.app X) := (T.isSplitMono_iff_isIso_unit X).mp this
  exact (cancel_epi (T.η.app X)).mp (h₁.trans h₂.symm)

/-- Strict uniqueness of Eilenberg–Moore algebra structures on a fixed carrier: for an idempotent
monad `T`, two `T`-algebras with equal underlying objects in `C` are equal. -/
theorem Algebra.ext_of_isIdempotent {T : Monad C} [T.IsIdempotent] {A₁ A₂ : T.Algebra}
    (h : A₁.A = A₂.A) : A₁ = A₂ := by
  rcases A₁ with ⟨X₁, a₁, u₁, assoc₁⟩
  rcases A₂ with ⟨X₂, a₂, u₂, assoc₂⟩
  dsimp at h
  subst h
  congr
  exact T.retraction_η_app_unique u₁ u₂

/-- Two Eilenberg–Moore algebras over an idempotent monad with equal carriers have equal structure
maps after transporting along `eqToHom`. -/
theorem Algebra.a_eq_of_A_eq {T : Monad C} [T.IsIdempotent] {A₁ A₂ : T.Algebra}
    (h : A₁.A = A₂.A) :
    A₁.a = T.map (eqToHom h) ≫ A₂.a ≫ eqToHom h.symm := by
  obtain rfl : A₁ = A₂ := Algebra.ext_of_isIdempotent h
  rw [eqToHom_refl, T.toFunctor.map_id, Category.id_comp, Category.comp_id]

/-- Canonical Eilenberg–Moore `T`-algebra structure `(X, (T.η.app X)⁻¹)` on any `T`-local
object `X` of an idempotent monad `T`. -/
@[simps, implicit_reducible]
noncomputable def algebraOfIsLocal (T : Monad C) [T.IsIdempotent] (X : C)
    [IsIso (T.η.app X)] : T.Algebra where
  A := X
  a := inv (T.η.app X)
  unit := IsIso.hom_inv_id (T.η.app X)
  assoc := by
    rw [← cancel_epi (T.η.app (T.obj X))]
    have h₁ : T.η.app (T.obj X) ≫ T.μ.app X ≫ inv (T.η.app X) = inv (T.η.app X) := by
      rw [← Category.assoc, T.left_unit]
      exact Category.id_comp _
    have h₂ : T.η.app (T.obj X) ≫ T.toFunctor.map (inv (T.η.app X)) ≫ inv (T.η.app X) =
        inv (T.η.app X) := by
      rw [← T.map_unit_app X, ← Category.assoc, ← T.toFunctor.map_comp, IsIso.hom_inv_id,
        T.toFunctor.map_id]
      exact Category.id_comp _
    exact h₁.trans h₂.symm

/-- Explicit characterization of the carrier and structure map of `Monad.algebraOfIsLocal`. -/
lemma algebraOfIsLocal_def (T : Monad C) [T.IsIdempotent] (X : C) [IsIso (T.η.app X)] :
    (T.algebraOfIsLocal X).A = X ∧ (T.algebraOfIsLocal X).a = inv (T.η.app X) :=
  ⟨rfl, rfl⟩

/-- For an idempotent monad `T`, an object `X : C` admits an Eilenberg–Moore `T`-algebra structure
if and only if `X` is `T`-local. -/
theorem exists_algebra_iff_isLocalObj (T : Monad C) [T.IsIdempotent] (X : C) :
    (∃ A : T.Algebra, A.A = X) ↔ T.isLocalObj X := by
  refine ⟨?_, fun hX ↦ ?_⟩
  · rintro ⟨A, rfl⟩
    exact Algebra.isLocalObj_A A
  · have : IsIso (T.η.app X) := (T.isLocalObj_iff X).mp hX
    exact ⟨T.algebraOfIsLocal X, rfl⟩

/-- The canonical functor from Eilenberg–Moore `T`-algebras to the `T`-local full subcategory
`T.LocalSubcategory`, sending `A ↦ ⟨A.A, ...⟩`. -/
@[simps, implicit_reducible]
def algebraToLocalSubcategory (T : Monad C) [T.IsIdempotent] :
    T.Algebra ⥤ T.LocalSubcategory where
  obj A := ⟨A.A, Algebra.isLocalObj_A A⟩
  map f := ObjectProperty.homMk f.f

/-- Explicit object formula for `Monad.algebraToLocalSubcategory`. -/
lemma algebraToLocalSubcategory_def (T : Monad C) [T.IsIdempotent] (A : T.Algebra) :
    (T.algebraToLocalSubcategory.obj A).obj = A.A := rfl

/-- The inverse functor from the `T`-local full subcategory `T.LocalSubcategory` to
Eilenberg–Moore `T`-algebras, equipping each `T`-local object `X` with `inv (T.η.app X.obj)`. -/
@[simps, implicit_reducible]
noncomputable def localSubcategoryToAlgebra (T : Monad C) [T.IsIdempotent] :
    T.LocalSubcategory ⥤ T.Algebra where
  obj X := T.algebraOfIsLocal X.obj
  map {X Y} f :=
    { f := f.hom
      h := by
        change T.map f.hom ≫ inv (T.η.app Y.obj) = inv (T.η.app X.obj) ≫ f.hom
        rw [IsIso.comp_inv_eq, Category.assoc]
        have hnat : f.hom ≫ T.η.app Y.obj = T.η.app X.obj ≫ T.map f.hom := by
          simpa using T.η.naturality f.hom
        rw [hnat, IsIso.inv_hom_id_assoc] }

/-- Explicit object formula for `Monad.localSubcategoryToAlgebra`. -/
lemma localSubcategoryToAlgebra_def (T : Monad C) [T.IsIdempotent] (X : T.LocalSubcategory) :
    T.localSubcategoryToAlgebra.obj X = T.algebraOfIsLocal X.obj := rfl

/-- Composing `T.algebraToLocalSubcategory` with the full-subcategory inclusion `T.isLocalObj.ι`
recovers `T.forget` strictly. -/
@[simp, grind =]
theorem algebraToLocalSubcategory_comp_ι (T : Monad C) [T.IsIdempotent] :
    T.algebraToLocalSubcategory ⋙ T.isLocalObj.ι = T.forget := rfl

/-- Composing `T.localSubcategoryToAlgebra` with `T.forget` recovers the full-subcategory
inclusion `T.isLocalObj.ι` strictly. -/
@[simp, grind =]
theorem localSubcategoryToAlgebra_comp_forget (T : Monad C) [T.IsIdempotent] :
    T.localSubcategoryToAlgebra ⋙ T.forget = T.isLocalObj.ι := rfl

/-- Categorical equivalence `T.Algebra ≌ T.LocalSubcategory` between Eilenberg–Moore
`T`-algebras and the full subcategory of `T`-local objects for an idempotent monad `T`. -/
@[simps!, implicit_reducible]
noncomputable def algebraEquivLocalSubcategory (T : Monad C) [T.IsIdempotent] :
    T.Algebra ≌ T.LocalSubcategory where
  functor := T.algebraToLocalSubcategory
  inverse := T.localSubcategoryToAlgebra
  unitIso := NatIso.ofComponents
    (fun A ↦ Monad.Algebra.isoMk (Iso.refl A.A) (by
      change T.toFunctor.map (𝟙 A.A) ≫ inv (T.η.app A.A) = A.a ≫ 𝟙 A.A
      rw [T.toFunctor.map_id, Category.id_comp, Category.comp_id, Algebra.a_eq_inv_η_app]))
    (fun _ ↦ by ext; simp)
  counitIso := NatIso.ofComponents
    (fun X ↦ T.isLocalObj.isoMk (Iso.refl X.obj))
    (fun _ ↦ by ext; simp)

/-- Explicit functor components of `Monad.algebraEquivLocalSubcategory`. -/
lemma algebraEquivLocalSubcategory_def (T : Monad C) [T.IsIdempotent] :
    T.algebraEquivLocalSubcategory.functor = T.algebraToLocalSubcategory ∧
      T.algebraEquivLocalSubcategory.inverse = T.localSubcategoryToAlgebra :=
  ⟨rfl, rfl⟩

/-- `Monad.algebraToLocalSubcategory` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceAlgebraToLocalSubcategory (T : Monad C)
    [T.IsIdempotent] : T.algebraToLocalSubcategory.IsEquivalence :=
  T.algebraEquivLocalSubcategory.isEquivalence_functor

/-- `Monad.localSubcategoryToAlgebra` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceLocalSubcategoryToAlgebra (T : Monad C)
    [T.IsIdempotent] : T.localSubcategoryToAlgebra.IsEquivalence :=
  T.algebraEquivLocalSubcategory.isEquivalence_inverse

/-- The modal reflector `C ⥤ T.LocalSubcategory` of an idempotent monad `T`, sending each object
`X : C` to the `T`-local object `⟨T.obj X, ...⟩`. -/
@[implicit_reducible]
def localReflector (T : Monad C) [T.IsIdempotent] : C ⥤ T.LocalSubcategory :=
  T.free ⋙ T.algebraToLocalSubcategory

/-- Definitional characterization of `Monad.localReflector`. -/
lemma localReflector_def (T : Monad C) [T.IsIdempotent] :
    T.localReflector = T.free ⋙ T.algebraToLocalSubcategory := rfl

/-- Underlying object in `C` of `T.localReflector.obj X`. -/
@[simp, grind =]
lemma localReflector_obj_obj (T : Monad C) [T.IsIdempotent] (X : C) :
    (T.localReflector.obj X).obj = T.obj X := rfl

/-- Underlying morphism in `C` of `T.localReflector.map f`. -/
@[simp, grind =]
lemma localReflector_map_hom (T : Monad C) [T.IsIdempotent] {X Y : C} (f : X ⟶ Y) :
    (T.localReflector.map f).hom = T.map f := rfl

/-- Composing `T.localReflector` with the canonical inclusion `T.isLocalObj.ι` recovers the
underlying endofunctor `(T : C ⥤ C)` strictly. -/
@[simp, grind =]
theorem localReflector_comp_ι (T : Monad C) [T.IsIdempotent] :
    T.localReflector ⋙ T.isLocalObj.ι = (T : C ⥤ C) := rfl

/-- The reflective adjunction `T.localReflector ⊣ T.isLocalObj.ι` between `C` and the `T`-local
full subcategory `T.LocalSubcategory`, with unit `T.η`. -/
noncomputable def localReflectorAdjunction (T : Monad C) [T.IsIdempotent] :
    T.localReflector ⊣ T.isLocalObj.ι :=
  T.adj.comp T.algebraEquivLocalSubcategory.toAdjunction

/-- Definitional characterization of `Monad.localReflectorAdjunction`. -/
lemma localReflectorAdjunction_def (T : Monad C) [T.IsIdempotent] :
    T.localReflectorAdjunction = T.adj.comp T.algebraEquivLocalSubcategory.toAdjunction := rfl

/-- The unit natural transformation of `Monad.localReflectorAdjunction` is strictly equal to
`T.η`. -/
@[simp, grind =]
theorem localReflectorAdjunction_unit (T : Monad C) [T.IsIdempotent] :
    T.localReflectorAdjunction.unit = T.η := by
  ext X
  rw [localReflectorAdjunction, Adjunction.comp_unit_app, Monad.adj_unit]
  change T.η.app X ≫ 𝟙 (T.obj X) = T.η.app X
  exact Category.comp_id (T.η.app X)

/-- Componentwise evaluation of the unit of `Monad.localReflectorAdjunction` at `X : C`. -/
lemma localReflectorAdjunction_unit_app (T : Monad C) [T.IsIdempotent] (X : C) :
    T.localReflectorAdjunction.unit.app X = T.η.app X := by
  rw [localReflectorAdjunction_unit]

/-- Underlying morphism in `C` of the counit component of `T.localReflectorAdjunction` at `Y`. -/
@[simp, grind =]
lemma localReflectorAdjunction_counit_app_hom (T : Monad C) [T.IsIdempotent]
    (Y : T.LocalSubcategory) :
    (T.localReflectorAdjunction.counit.app Y).hom = inv (T.η.app Y.obj) := by
  rw [localReflectorAdjunction, Adjunction.comp_counit_app,
    ObjectProperty.FullSubcategory.comp_hom]
  have hc₁ : (T.algebraEquivLocalSubcategory.functor.map
      (T.adj.counit.app (T.algebraEquivLocalSubcategory.inverse.obj Y))).hom =
      inv (T.η.app Y.obj) := by
    change (T.adj.counit.app (T.algebraOfIsLocal Y.obj)).f = inv (T.η.app Y.obj)
    simp only [Functor.comp_obj, Monad.forget_obj, Monad.free_obj_A, Functor.id_obj,
      Monad.adj_counit, algebraOfIsLocal_a]
  have hc₂ : (T.algebraEquivLocalSubcategory.toAdjunction.counit.app Y).hom = 𝟙 Y.obj := rfl
  exact (congrArg (· ≫ _) hc₁).trans ((congrArg (inv (T.η.app Y.obj) ≫ ·) hc₂).trans
    (Category.comp_id _))

/-- For an idempotent monad `T`, the canonical inclusion
`T.isLocalObj.ι : T.LocalSubcategory ⥤ C` is reflective with reflector `T.localReflector`. -/
noncomputable instance instReflectiveLocalSubcategory (T : Monad C) [T.IsIdempotent] :
    Reflective T.isLocalObj.ι where
  L := T.localReflector
  adj := T.localReflectorAdjunction

end LocalEquivalence

section MonadExtensions

variable {C : Type u₁} [Category.{v₁} C]

/-- A monad `T` is idempotent iff every multiplication component `T.μ.app X` is an isomorphism. -/
theorem isIdempotent_iff_forall_isIso_μ_app (T : Monad C) :
    T.IsIdempotent ↔ ∀ X : C, IsIso (T.μ.app X) :=
  (T.isIdempotent_iff).trans (NatTrans.isIso_iff_isIso_app T.μ)

/-- `T` is idempotent iff `T.η.app (T.obj X)` is an isomorphism for every `X : C`. -/
theorem isIdempotent_iff_forall_isIso_unit_app_obj (T : Monad C) :
    T.IsIdempotent ↔ ∀ X : C, IsIso (T.η.app (T.obj X)) :=
  ⟨fun _ _ ↦ inferInstance, IsIdempotent.of_isIso_η_app_obj⟩

/-- `T` is idempotent iff `T.map (T.η.app X)` is an isomorphism for every `X : C`. -/
theorem isIdempotent_iff_forall_isIso_map_unit_app (T : Monad C) :
    T.IsIdempotent ↔ ∀ X : C, IsIso (T.map (T.η.app X)) :=
  ⟨fun _ _ ↦ inferInstance, IsIdempotent.of_isIso_map_η_app⟩

/-- `T` is idempotent iff the Eilenberg–Moore forgetful functor `T.forget` is full. -/
theorem isIdempotent_iff_full_forget (T : Monad C) :
    T.IsIdempotent ↔ T.forget.Full :=
  ⟨fun _ ↦ inferInstance, fun h ↦ @IsIdempotent.of_full_forget C _ T h⟩

/-- `T` is idempotent iff `T.η.app A.A` is an isomorphism for every `T`-algebra `A`. -/
theorem isIdempotent_iff_forall_algebra_isIso_unit_app (T : Monad C) :
    T.IsIdempotent ↔ ∀ A : T.Algebra, IsIso (T.η.app A.A) :=
  ⟨fun _ _ ↦ inferInstance,
    fun h ↦ IsIdempotent.of_isIso_η_app_obj fun X ↦ h (T.free.obj X)⟩

/-- On an idempotent monad `T`, an object `X : C` admits a unique `T`-algebra structure morphism
`a : T.obj X ⟶ X` if and only if `X` is `T`-local (`IsIso (T.η.app X)`). -/
theorem existsUnique_algebra_iff_isLocalObj (T : Monad C) [T.IsIdempotent] (X : C) :
    (∃! a : T.obj X ⟶ X, T.η.app X ≫ a = 𝟙 X ∧ T.μ.app X ≫ a = T.map a ≫ a) ↔
      T.isLocalObj X := by
  rw [isLocalObj_iff]
  refine ⟨fun ⟨a, ⟨hu, hμ⟩, _⟩ ↦ instIsIsoηAppAlgebra (T := T) ⟨X, a, hu, hμ⟩, fun hIso ↦ ?_⟩
  refine ⟨inv (T.η.app X), ⟨(T.algebraOfIsLocal X).unit, (T.algebraOfIsLocal X).assoc⟩, ?_⟩
  rintro a ⟨hu, hμ⟩
  exact Algebra.a_eq_inv_η_app (T := T) ⟨X, a, hu, hμ⟩

/-- On an idempotent monad `T`, an object `X : C` lies in the essential image of `T.forget` if and
only if `X` is `T`-local (`T.isLocalObj X`). -/
theorem essImage_forget_iff_isLocalObj (T : Monad C) [T.IsIdempotent] (X : C) :
    T.forget.essImage X ↔ T.isLocalObj X :=
  ⟨fun ⟨A, ⟨e⟩⟩ ↦ T.isLocalObj.prop_of_iso e (Algebra.isLocalObj_A A),
   fun hX ↦ let _ : IsIso (T.η.app X) := (T.isLocalObj_iff X).mp hX
     ⟨T.algebraOfIsLocal X, ⟨Iso.refl X⟩⟩⟩

end MonadExtensions

end Monad

section ReflectiveToMonad

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- For any adjunction `adj : L ⊣ i` whose right adjoint `i : D ⥤ C` is full and faithful, the
induced monad `adj.toMonad` on `C` is idempotent. -/
theorem Adjunction.isIdempotent_toMonad {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i)
    [i.Full] [i.Faithful] : adj.toMonad.IsIdempotent := by
  refine Monad.IsIdempotent.of_isIso_μ_app fun X ↦ ?_
  change IsIso (i.map (adj.counit.app (L.obj X)))
  infer_instance

/-- Typeclass instance registering idempotence of `(reflectorAdjunction i).toMonad` for any
reflective inclusion `i : D ⥤ C`. -/
instance instIsIdempotentReflectorToMonad (i : D ⥤ C) [Reflective i] :
    (reflectorAdjunction i).toMonad.IsIdempotent :=
  (reflectorAdjunction i).isIdempotent_toMonad

/-- For any adjunction `adj : L ⊣ i` with fully faithful right adjoint `i : D ⥤ C`, an object
`X : C` is `adj.toMonad`-local if and only if `X` lies in the essential image of `i`. -/
theorem Adjunction.isLocalObj_toMonad_iff_essImage {L : C ⥤ D} {i : D ⥤ C} (adj : L ⊣ i)
    [i.Full] [i.Faithful] (X : C) :
    adj.toMonad.isLocalObj X ↔ i.essImage X := by
  rw [Monad.isLocalObj_iff, Adjunction.toMonad_η]
  exact adj.isIso_unit_app_iff_mem_essImage

/-- For a reflective functor `i : D ⥤ C`, an object `X : C` is local for
`(reflectorAdjunction i).toMonad` if and only if `X` belongs to `i.essImage`. -/
theorem isLocalObj_reflectorToMonad_iff_essImage (i : D ⥤ C) [Reflective i] (X : C) :
    (reflectorAdjunction i).toMonad.isLocalObj X ↔ i.essImage X :=
  (reflectorAdjunction i).isLocalObj_toMonad_iff_essImage X

end ReflectiveToMonad

end CategoryTheory
