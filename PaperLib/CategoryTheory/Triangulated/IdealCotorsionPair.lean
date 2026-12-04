module

public import PaperLib.CategoryTheory.Preadditive.PrecoveringIdeal
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import TauCeti.CategoryTheory.Exact.ExtensionClosed

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Almost Exact Structures, Phantom Orthogonality, and Ideal Cotorsion Pairs

This module develops Fu–Herzog–Breaz–Modoi ideal approximation theory in pretriangulated
categories: shifted biproduct maps (`biprodShiftMap`), almost exact structures
(`AlmostExactStructure`) on additive subcategories of a pretriangulated category, phantom
orthogonality (`rightOrthogonal`, `leftOrthogonal`) returning bundled `TauCeti.MorphismIdeal`s,
special precovers and special preenvelopes (`IsSpecialPrecover`, `IsSpecialPrecovering`,
`IsSpecialPreenvelope`, `IsSpecialPreenveloping`), ideal cotorsion pairs
(`IsIdealCotorsionPair`, `IsCompleteIdealCotorsionPair`), and the Salce–Fu–Herzog–Breaz–Modoi
completeness theorem, together with concrete positive and negative witnesses on
`DerivedCategory (ModuleCat.{0} ℚ)`.

## Main declarations

- `CategoryTheory.Triangulated.biprodShiftMap`, `biprodShiftMap_def`: shifted biproduct map
  `X₁ ⊞ X₂ ⟶ (Y₁ ⊞ Y₂)⟦(1 : ℤ)⟧` with projection, inclusion, and composition identities.
- `CategoryTheory.Triangulated.AlmostExactStructure`: bundled almost exact structure on an
  additive functor `ι : A ⥤ T`, with additive closure of phantoms and canonical constructors
  `AlmostExactStructure.allTriangles` and `AlmostExactStructure.ofExtensionClosed`.
- `CategoryTheory.Triangulated.rightOrthogonal`, `leftOrthogonal`: phantom orthogonal
  `TauCeti.MorphismIdeal`s forming an antitone Galois connection, sending joins/suprema to
  meets/infima, and sending diagonal biproduct maps into binary meets.
- `IsSpecialPrecover`, `IsSpecialPrecovering`, `IsSpecialPreenvelope`, `IsSpecialPreenveloping`,
  `IsIdealCotorsionPair`, `IsCompleteIdealCotorsionPair`: special approximations and (complete)
  ideal cotorsion pairs, ambient equivalence for `allTriangles`, and the
  Salce–Fu–Herzog–Breaz–Modoi completeness theorems (`leftOrthogonal_rightOrthogonal_eq`,
  `isCompleteIdealCotorsionPair`, `rightOrthogonal_leftOrthogonal_eq`, `isIdealCotorsionPair`).
- `bot_ne_top_morphismIdeal_derivedRat`, `isCompleteIdealCotorsionPair_derivedRat_bot_top`,
  `isCompleteIdealCotorsionPair_derivedRat_top_bot`,
  `exists_proper_ofExtensionClosed_derivedRat_heart`, and negative witnesses on
  `DerivedCategory (ModuleCat.{0} ℚ)`.
-/

@[expose] public section

universe v₁ u₁ v₂ u₂

namespace CategoryTheory.Triangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti
open TauCeti.MorphismIdeal
open scoped ZeroObject

/-- Additive functors preserve binary biproducts (local helper for `mapBiprod`). -/
local instance instPreservesBinaryBiproductsOfAdditive {C : Type*} [Category* C]
    [Preadditive C] {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    PreservesBinaryBiproducts F :=
  preservesBinaryBiproducts_of_preservesBiproducts F

/-! ### Shifted biproduct maps -/

section BiprodShiftMap

variable {T : Type u₂} [Category.{v₂} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- The **shifted biproduct map** `X₁ ⊞ X₂ ⟶ (Y₁ ⊞ Y₂)⟦(1 : ℤ)⟧` induced by morphisms
`φ₁ : X₁ ⟶ Y₁⟦(1 : ℤ)⟧` and `φ₂ : X₂ ⟶ Y₂⟦(1 : ℤ)⟧` via the canonical biproduct-preservation
isomorphism of `shiftFunctor T (1 : ℤ)`. -/
noncomputable def biprodShiftMap {X₁ X₂ Y₁ Y₂ : T}
    (φ₁ : X₁ ⟶ Y₁⟦(1 : ℤ)⟧) (φ₂ : X₂ ⟶ Y₂⟦(1 : ℤ)⟧) :
    X₁ ⊞ X₂ ⟶ (Y₁ ⊞ Y₂)⟦(1 : ℤ)⟧ :=
  biprod.map φ₁ φ₂ ≫ ((shiftFunctor T (1 : ℤ)).mapBiprod Y₁ Y₂).inv

/-- Definitional formula for `biprodShiftMap`. -/
theorem biprodShiftMap_def {X₁ X₂ Y₁ Y₂ : T}
    (φ₁ : X₁ ⟶ Y₁⟦(1 : ℤ)⟧) (φ₂ : X₂ ⟶ Y₂⟦(1 : ℤ)⟧) :
    biprodShiftMap φ₁ φ₂ =
      biprod.map φ₁ φ₂ ≫ ((shiftFunctor T (1 : ℤ)).mapBiprod Y₁ Y₂).inv := rfl

/-- Composing `biprodShiftMap φ₁ φ₂` with `biprod.fst⟦1⟧'` gives `biprod.fst ≫ φ₁`. -/
@[simp]
theorem biprodShiftMap_comp_shift_fst {X₁ X₂ Y₁ Y₂ : T}
    (φ₁ : X₁ ⟶ Y₁⟦(1 : ℤ)⟧) (φ₂ : X₂ ⟶ Y₂⟦(1 : ℤ)⟧) :
    biprodShiftMap φ₁ φ₂ ≫ (biprod.fst : Y₁ ⊞ Y₂ ⟶ Y₁)⟦(1 : ℤ)⟧' = biprod.fst ≫ φ₁ := by
  have hinv : ((shiftFunctor T (1 : ℤ)).mapBiprod Y₁ Y₂).inv ≫
      (biprod.fst : Y₁ ⊞ Y₂ ⟶ Y₁)⟦(1 : ℤ)⟧' = biprod.fst := by
    rw [Functor.mapBiprod_inv]
    apply biprod.hom_ext' <;> simp [← Functor.map_comp]
  rw [biprodShiftMap_def, Category.assoc, hinv, biprod.map_fst]

/-- Composing `biprodShiftMap φ₁ φ₂` with `biprod.snd⟦1⟧'` gives `biprod.snd ≫ φ₂`. -/
@[simp]
theorem biprodShiftMap_comp_shift_snd {X₁ X₂ Y₁ Y₂ : T}
    (φ₁ : X₁ ⟶ Y₁⟦(1 : ℤ)⟧) (φ₂ : X₂ ⟶ Y₂⟦(1 : ℤ)⟧) :
    biprodShiftMap φ₁ φ₂ ≫ (biprod.snd : Y₁ ⊞ Y₂ ⟶ Y₂)⟦(1 : ℤ)⟧' = biprod.snd ≫ φ₂ := by
  have hinv : ((shiftFunctor T (1 : ℤ)).mapBiprod Y₁ Y₂).inv ≫
      (biprod.snd : Y₁ ⊞ Y₂ ⟶ Y₂)⟦(1 : ℤ)⟧' = biprod.snd := by
    rw [Functor.mapBiprod_inv]
    apply biprod.hom_ext' <;> simp [← Functor.map_comp]
  rw [biprodShiftMap_def, Category.assoc, hinv, biprod.map_snd]

/-- Precomposing `biprodShiftMap φ₁ φ₂` with `biprod.inl` gives `φ₁ ≫ biprod.inl⟦1⟧'`. -/
@[simp]
theorem inl_comp_biprodShiftMap {X₁ X₂ Y₁ Y₂ : T}
    (φ₁ : X₁ ⟶ Y₁⟦(1 : ℤ)⟧) (φ₂ : X₂ ⟶ Y₂⟦(1 : ℤ)⟧) :
    biprod.inl ≫ biprodShiftMap φ₁ φ₂ = φ₁ ≫ (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂)⟦(1 : ℤ)⟧' := by
  rw [biprodShiftMap_def, biprod.inl_map_assoc, Functor.mapBiprod_inv, biprod.inl_desc]

/-- Precomposing `biprodShiftMap φ₁ φ₂` with `biprod.inr` gives `φ₂ ≫ biprod.inr⟦1⟧'`. -/
@[simp]
theorem inr_comp_biprodShiftMap {X₁ X₂ Y₁ Y₂ : T}
    (φ₁ : X₁ ⟶ Y₁⟦(1 : ℤ)⟧) (φ₂ : X₂ ⟶ Y₂⟦(1 : ℤ)⟧) :
    biprod.inr ≫ biprodShiftMap φ₁ φ₂ = φ₂ ≫ (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂)⟦(1 : ℤ)⟧' := by
  rw [biprodShiftMap_def, biprod.inr_map_assoc, Functor.mapBiprod_inv, biprod.inr_desc]

/-- The shifted biproduct map of two zero morphisms is zero. -/
@[simp]
theorem biprodShiftMap_zero (X₁ X₂ Y₁ Y₂ : T) :
    biprodShiftMap (0 : X₁ ⟶ Y₁⟦(1 : ℤ)⟧) (0 : X₂ ⟶ Y₂⟦(1 : ℤ)⟧) = 0 := by
  apply biprod.hom_ext' <;> simp

/-- Precomposing `biprodShiftMap φ₁ φ₂` with `biprod.map f₁ f₂` distributes componentwise. -/
theorem biprod_map_comp_biprodShiftMap {X₁' X₂' X₁ X₂ Y₁ Y₂ : T}
    (f₁ : X₁' ⟶ X₁) (f₂ : X₂' ⟶ X₂) (φ₁ : X₁ ⟶ Y₁⟦(1 : ℤ)⟧) (φ₂ : X₂ ⟶ Y₂⟦(1 : ℤ)⟧) :
    biprod.map f₁ f₂ ≫ biprodShiftMap φ₁ φ₂ = biprodShiftMap (f₁ ≫ φ₁) (f₂ ≫ φ₂) := by
  apply biprod.hom_ext' <;> simp

/-- Postcomposing `biprodShiftMap φ₁ φ₂` with `(biprod.map g₁ g₂)⟦1⟧'` distributes. -/
theorem biprodShiftMap_comp_shift_biprod_map {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : T}
    (φ₁ : X₁ ⟶ Y₁⟦(1 : ℤ)⟧) (φ₂ : X₂ ⟶ Y₂⟦(1 : ℤ)⟧) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    biprodShiftMap φ₁ φ₂ ≫ (biprod.map g₁ g₂)⟦(1 : ℤ)⟧' =
      biprodShiftMap (φ₁ ≫ g₁⟦(1 : ℤ)⟧') (φ₂ ≫ g₂⟦(1 : ℤ)⟧') := by
  apply biprod.hom_ext'
  · rw [← Category.assoc, inl_comp_biprodShiftMap, Category.assoc, ← Functor.map_comp,
      biprod.inl_map, Functor.map_comp, ← Category.assoc, inl_comp_biprodShiftMap]
  · rw [← Category.assoc, inr_comp_biprodShiftMap, Category.assoc, ← Functor.map_comp,
      biprod.inr_map, Functor.map_comp, ← Category.assoc, inr_comp_biprodShiftMap]

/-- Explicit sum decomposition of `biprodShiftMap φ₁ φ₂`. -/
theorem biprodShiftMap_eq_sum {X₁ X₂ Y₁ Y₂ : T}
    (φ₁ : X₁ ⟶ Y₁⟦(1 : ℤ)⟧) (φ₂ : X₂ ⟶ Y₂⟦(1 : ℤ)⟧) :
    biprodShiftMap φ₁ φ₂ =
      biprod.fst ≫ φ₁ ≫ (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂)⟦(1 : ℤ)⟧' +
        biprod.snd ≫ φ₂ ≫ (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂)⟦(1 : ℤ)⟧' := by
  apply biprod.hom_ext' <;> simp

end BiprodShiftMap

/-! ### Almost exact structures on additive subcategories -/

section AlmostExactStructure

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasBinaryBiproducts A]
variable {T : Type u₂} [Category.{v₂} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- An **almost exact structure** on an additive functor `ι : A ⥤ T` into a pretriangulated
category `T` consists of a class `triangles` of distinguished triangles in `T` together with a
two-sided biproduct-closed family of phantom morphisms `phantom X Y ⊆ (ι.obj X ⟶ (ι.obj Y)⟦1⟧)`
each of which arises as the connecting morphism of a triangle in `triangles` with vertices and
first two arrows lifted from `A`. -/
@[ext]
structure AlmostExactStructure (ι : A ⥤ T) [ι.Additive] where
  /-- Distinguished triangles belonging to the almost exact structure. -/
  triangles : Set (Triangle T)
  /-- Phantom morphisms `ι.obj X ⟶ (ι.obj Y)⟦(1 : ℤ)⟧` realized by `triangles`. -/
  phantom : ∀ (X Y : A), Set (ι.obj X ⟶ (ι.obj Y)⟦(1 : ℤ)⟧)
  /-- Every triangle in the almost exact structure is distinguished in `T`. -/
  triangles_subset_distTriang : triangles ⊆ distTriang T
  /-- Zero morphisms are phantom. -/
  zero_phantom (X Y : A) : (0 : ι.obj X ⟶ (ι.obj Y)⟦(1 : ℤ)⟧) ∈ phantom X Y
  /-- Phantom morphisms are closed under shifted binary biproducts along `ι`. -/
  biprod_phantom {X₁ X₂ Y₁ Y₂ : A}
      {φ₁ : ι.obj X₁ ⟶ (ι.obj Y₁)⟦(1 : ℤ)⟧} {φ₂ : ι.obj X₂ ⟶ (ι.obj Y₂)⟦(1 : ℤ)⟧} :
      φ₁ ∈ phantom X₁ Y₁ → φ₂ ∈ phantom X₂ Y₂ →
      (ι.mapBiprod X₁ X₂).hom ≫ biprodShiftMap φ₁ φ₂ ≫ (ι.mapBiprod Y₁ Y₂).inv⟦(1 : ℤ)⟧' ∈
        phantom (X₁ ⊞ X₂) (Y₁ ⊞ Y₂)
  /-- Phantom morphisms are closed under precomposition with `ι.map a`. -/
  comp_left_phantom {X' X Y : A} (a : X' ⟶ X) {φ : ι.obj X ⟶ (ι.obj Y)⟦(1 : ℤ)⟧} :
      φ ∈ phantom X Y → ι.map a ≫ φ ∈ phantom X' Y
  /-- Phantom morphisms are closed under postcomposition with `(ι.map b)⟦(1 : ℤ)⟧'`. -/
  comp_right_shift_phantom {X Y Y' : A} {φ : ι.obj X ⟶ (ι.obj Y)⟦(1 : ℤ)⟧} (b : Y ⟶ Y') :
      φ ∈ phantom X Y → φ ≫ (ι.map b)⟦(1 : ℤ)⟧' ∈ phantom X Y'
  /-- Every phantom morphism is the connecting morphism of a triangle in `triangles` lifted from
  `A`. -/
  exists_triangle_of_phantom {X Y : A} {φ : ι.obj X ⟶ (ι.obj Y)⟦(1 : ℤ)⟧} :
      φ ∈ phantom X Y →
      ∃ (P : A) (u : Y ⟶ P) (f : P ⟶ X), Triangle.mk (ι.map u) (ι.map f) φ ∈ triangles

namespace AlmostExactStructure

/-- For an almost exact structure on the identity functor `𝟭 T`, `biprod_phantom` simplifies to
membership of `biprodShiftMap φ₁ φ₂`. -/
theorem biprod_phantom_id (𝔄 : AlmostExactStructure (𝟭 T)) {X₁ X₂ Y₁ Y₂ : T}
    {φ₁ : X₁ ⟶ Y₁⟦(1 : ℤ)⟧} {φ₂ : X₂ ⟶ Y₂⟦(1 : ℤ)⟧}
    (h₁ : φ₁ ∈ 𝔄.phantom X₁ Y₁) (h₂ : φ₂ ∈ 𝔄.phantom X₂ Y₂) :
    biprodShiftMap φ₁ φ₂ ∈ 𝔄.phantom (X₁ ⊞ X₂) (Y₁ ⊞ Y₂) := by
  have h := 𝔄.biprod_phantom h₁ h₂
  have hhom : ((𝟭 T).mapBiprod X₁ X₂).hom = 𝟙 (X₁ ⊞ X₂) := by
    rw [Functor.mapBiprod_hom]
    apply biprod.hom_ext <;> simp
  have hinv : ((𝟭 T).mapBiprod Y₁ Y₂).inv = 𝟙 (Y₁ ⊞ Y₂) := by
    rw [Functor.mapBiprod_inv]
    apply biprod.hom_ext' <;> simp
  rw [hhom, hinv] at h
  simpa using h

/-- The phantom morphism set `𝔄.phantom X Y` is closed under addition. -/
theorem add_phantom {ι : A ⥤ T} [ι.Additive] (𝔄 : AlmostExactStructure ι) {X Y : A}
    {φ₁ φ₂ : ι.obj X ⟶ (ι.obj Y)⟦(1 : ℤ)⟧}
    (h₁ : φ₁ ∈ 𝔄.phantom X Y) (h₂ : φ₂ ∈ 𝔄.phantom X Y) :
    φ₁ + φ₂ ∈ 𝔄.phantom X Y := by
  have hb := 𝔄.comp_right_shift_phantom (biprod.desc (𝟙 Y) (𝟙 Y))
    (𝔄.comp_left_phantom (biprod.lift (𝟙 X) (𝟙 X)) (𝔄.biprod_phantom h₁ h₂))
  have heq :
      (ι.map (biprod.lift (𝟙 X) (𝟙 X)) ≫
        (ι.mapBiprod X X).hom ≫ biprodShiftMap φ₁ φ₂ ≫ (ι.mapBiprod Y Y).inv⟦(1 : ℤ)⟧') ≫
        (ι.map (biprod.desc (𝟙 Y) (𝟙 Y)))⟦(1 : ℤ)⟧' = φ₁ + φ₂ := by
    rw [Category.assoc, Category.assoc, ← Category.assoc (ι.map (biprod.lift (𝟙 X) (𝟙 X))),
      biprod.map_lift_mapBiprod, Category.assoc, ← Functor.map_comp,
      biprod.mapBiprod_inv_map_desc, biprodShiftMap_eq_sum]
    simp only [ι.map_id, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc, ← Functor.map_comp,
      biprod.inl_desc, biprod.inr_desc, Functor.map_id, Category.comp_id, Category.id_comp]
  rw [heq] at hb
  exact hb

/-- The phantom morphism set `𝔄.phantom X Y` is closed under negation. -/
theorem neg_phantom {ι : A ⥤ T} [ι.Additive] (𝔄 : AlmostExactStructure ι) {X Y : A}
    {φ : ι.obj X ⟶ (ι.obj Y)⟦(1 : ℤ)⟧} (hφ : φ ∈ 𝔄.phantom X Y) :
    -φ ∈ 𝔄.phantom X Y := by
  simpa [Functor.map_neg] using 𝔄.comp_left_phantom (-𝟙 X) hφ

/-- The phantom morphism set `𝔄.phantom X Y` is closed under subtraction. -/
theorem sub_phantom {ι : A ⥤ T} [ι.Additive] (𝔄 : AlmostExactStructure ι) {X Y : A}
    {φ₁ φ₂ : ι.obj X ⟶ (ι.obj Y)⟦(1 : ℤ)⟧}
    (h₁ : φ₁ ∈ 𝔄.phantom X Y) (h₂ : φ₂ ∈ 𝔄.phantom X Y) :
    φ₁ - φ₂ ∈ 𝔄.phantom X Y := by
  rw [sub_eq_add_neg]
  exact 𝔄.add_phantom h₁ (𝔄.neg_phantom h₂)

end AlmostExactStructure

end AlmostExactStructure

section Constructors

namespace AlmostExactStructure

/-- The canonical **ambient almost exact structure** on `T` (along `𝟭 T`), consisting of all
distinguished triangles of `T` and all shifted morphisms as phantoms. -/
def allTriangles (T : Type u₂) [Category.{v₂} T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] :
    AlmostExactStructure (𝟭 T) where
  triangles := distTriang T
  phantom _ _ := Set.univ
  triangles_subset_distTriang := Set.Subset.rfl
  zero_phantom _ _ := trivial
  biprod_phantom := fun _ _ ↦ trivial
  comp_left_phantom _ := fun _ ↦ trivial
  comp_right_shift_phantom _ := fun _ ↦ trivial
  exists_triangle_of_phantom {_ _ φ} _ := distinguished_cocone_triangle₂ φ

variable {T : Type u₂} [Category.{v₂} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- The triangles of `AlmostExactStructure.allTriangles T` are all distinguished triangles. -/
@[simp, grind =]
theorem allTriangles_triangles : (allTriangles T).triangles = distTriang T := rfl

/-- Every morphism `X ⟶ Y⟦(1 : ℤ)⟧` is phantom for `AlmostExactStructure.allTriangles T`. -/
@[simp, grind =]
theorem allTriangles_phantom (X Y : T) : (allTriangles T).phantom X Y = Set.univ := rfl

/-- The canonical almost exact structure on an extension-closed full subcategory `P.FullSubcategory`
of `T` closed under binary products, with `triangles` the distinguished triangles whose vertices
lie in `P` and `phantom` all shifted morphisms. -/
def ofExtensionClosed (P : ObjectProperty T) [P.IsClosedUnderBinaryProducts]
    (hext : ∀ {X Y Z : T} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk u v w ∈ distTriang T → P X → P Z → P Y) :
    AlmostExactStructure P.ι where
  triangles := {Δ ∈ distTriang T | P Δ.obj₁ ∧ P Δ.obj₂ ∧ P Δ.obj₃}
  phantom _ _ := Set.univ
  triangles_subset_distTriang _ h := h.1
  zero_phantom _ _ := trivial
  biprod_phantom := fun _ _ ↦ trivial
  comp_left_phantom _ := fun _ ↦ trivial
  comp_right_shift_phantom _ := fun _ ↦ trivial
  exists_triangle_of_phantom {X Y φ} _ := by
    obtain ⟨Z, u, f, htri⟩ := distinguished_cocone_triangle₂ φ
    have hZ : P Z := hext htri Y.property X.property
    exact ⟨⟨Z, hZ⟩, ObjectProperty.homMk u, ObjectProperty.homMk f, htri,
      Y.property, hZ, X.property⟩

/-- The triangles of `ofExtensionClosed P hext` are the distinguished triangles with vertices in
`P`. -/
@[simp, grind =]
theorem ofExtensionClosed_triangles (P : ObjectProperty T) [P.IsClosedUnderBinaryProducts]
    (hext : ∀ {X Y Z : T} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk u v w ∈ distTriang T → P X → P Z → P Y) :
    (ofExtensionClosed P hext).triangles = {Δ ∈ distTriang T | P Δ.obj₁ ∧ P Δ.obj₂ ∧ P Δ.obj₃} :=
  rfl

/-- Every morphism `X.obj ⟶ Y.obj⟦(1 : ℤ)⟧` is phantom for `ofExtensionClosed P hext`. -/
@[simp, grind =]
theorem ofExtensionClosed_phantom (P : ObjectProperty T) [P.IsClosedUnderBinaryProducts]
    (hext : ∀ {X Y Z : T} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk u v w ∈ distTriang T → P X → P Z → P Y)
    (X Y : P.FullSubcategory) :
    (ofExtensionClosed P hext).phantom X Y = Set.univ := rfl

end AlmostExactStructure

end Constructors

/-! ### Phantom orthogonals of morphism ideals -/

section PhantomOrthogonals

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasBinaryBiproducts A]
variable {T : Type u₂} [Category.{v₂} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
variable {ι : A ⥤ T} [ι.Additive]

/-- The **phantom right orthogonal** `rightOrthogonal 𝔄 I` of a two-sided morphism ideal `I` with
respect to an almost exact structure `𝔄`: the two-sided morphism ideal of morphisms `β : X ⟶ Y`
such that `ι.map α ≫ φ ≫ (ι.map β)⟦(1 : ℤ)⟧' = 0` for all `α ∈ I` and all phantoms `φ ∈ 𝔄.phantom`.
-/
def rightOrthogonal (𝔄 : AlmostExactStructure ι) (I : MorphismIdeal A) : MorphismIdeal A where
  hom X Y :=
    { carrier := {β | ∀ ⦃W Z : A⦄ (α : W ⟶ Z), α ∈ I.hom W Z →
        ∀ (φ : ι.obj Z ⟶ (ι.obj X)⟦(1 : ℤ)⟧), φ ∈ 𝔄.phantom Z X →
          ι.map α ≫ φ ≫ (ι.map β)⟦(1 : ℤ)⟧' = 0}
      zero_mem' := fun _ _ _ _ _ _ ↦ by simp
      add_mem' := fun {β₁ β₂} h₁ h₂ W Z α hα φ hφ ↦ by
        simp [Functor.map_add, h₁ α hα φ hφ, h₂ α hα φ hφ]
      neg_mem' := fun {β} hβ W Z α hα φ hφ ↦ by
        simp [Functor.map_neg, hβ α hα φ hφ] }
  comp_mem_left {X' X Y} f {β} hβ W Z α hα φ hφ := by
    rw [ι.map_comp, Functor.map_comp, ← Category.assoc φ]
    exact hβ α hα (φ ≫ (ι.map f)⟦(1 : ℤ)⟧') (𝔄.comp_right_shift_phantom f hφ)
  comp_mem_right {X Y Y'} {β} g hβ W Z α hα φ hφ := by
    rw [ι.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc,
      Category.assoc (ι.map α), hβ α hα φ hφ, zero_comp]

/-- The **phantom left orthogonal** `leftOrthogonal 𝔄 J` of a two-sided morphism ideal `J` with
respect to an almost exact structure `𝔄`: the two-sided morphism ideal of morphisms `α : W ⟶ Z`
such that `ι.map α ≫ φ ≫ (ι.map β)⟦(1 : ℤ)⟧' = 0` for all `β ∈ J` and all phantoms `φ ∈ 𝔄.phantom`.
-/
def leftOrthogonal (𝔄 : AlmostExactStructure ι) (J : MorphismIdeal A) : MorphismIdeal A where
  hom W Z :=
    { carrier := {α | ∀ ⦃X Y : A⦄ (β : X ⟶ Y), β ∈ J.hom X Y →
        ∀ (φ : ι.obj Z ⟶ (ι.obj X)⟦(1 : ℤ)⟧), φ ∈ 𝔄.phantom Z X →
          ι.map α ≫ φ ≫ (ι.map β)⟦(1 : ℤ)⟧' = 0}
      zero_mem' := fun _ _ _ _ _ _ ↦ by simp
      add_mem' := fun {α₁ α₂} h₁ h₂ X Y β hβ φ hφ ↦ by
        simp [Functor.map_add, h₁ β hβ φ hφ, h₂ β hβ φ hφ]
      neg_mem' := fun {α} hα X Y β hβ φ hφ ↦ by
        simp [Functor.map_neg, hα β hβ φ hφ] }
  comp_mem_left {W' W Z} f {α} hα X Y β hβ φ hφ := by
    rw [ι.map_comp, Category.assoc, hα β hβ φ hφ, comp_zero]
  comp_mem_right {W Z Z'} {α} g hα X Y β hβ φ hφ := by
    rw [ι.map_comp, Category.assoc, ← Category.assoc (ι.map g)]
    exact hα β hβ (ι.map g ≫ φ) (𝔄.comp_left_phantom g hφ)

/-- Membership criterion for the phantom right orthogonal `rightOrthogonal 𝔄 I`. -/
@[simp, grind =]
theorem mem_rightOrthogonal_hom_iff (𝔄 : AlmostExactStructure ι) (I : MorphismIdeal A)
    {X Y : A} (β : X ⟶ Y) :
    β ∈ (rightOrthogonal 𝔄 I).hom X Y ↔
      ∀ ⦃W Z : A⦄ (α : W ⟶ Z), α ∈ I.hom W Z →
        ∀ (φ : ι.obj Z ⟶ (ι.obj X)⟦(1 : ℤ)⟧), φ ∈ 𝔄.phantom Z X →
          ι.map α ≫ φ ≫ (ι.map β)⟦(1 : ℤ)⟧' = 0 := Iff.rfl

/-- Membership criterion for the phantom left orthogonal `leftOrthogonal 𝔄 J`. -/
@[simp, grind =]
theorem mem_leftOrthogonal_hom_iff (𝔄 : AlmostExactStructure ι) (J : MorphismIdeal A)
    {W Z : A} (α : W ⟶ Z) :
    α ∈ (leftOrthogonal 𝔄 J).hom W Z ↔
      ∀ ⦃X Y : A⦄ (β : X ⟶ Y), β ∈ J.hom X Y →
        ∀ (φ : ι.obj Z ⟶ (ι.obj X)⟦(1 : ℤ)⟧), φ ∈ 𝔄.phantom Z X →
          ι.map α ≫ φ ≫ (ι.map β)⟦(1 : ℤ)⟧' = 0 := Iff.rfl

/-- Antitone Galois connection between `leftOrthogonal 𝔄` and `rightOrthogonal 𝔄`. -/
theorem le_leftOrthogonal_iff_le_rightOrthogonal (𝔄 : AlmostExactStructure ι)
    {I J : MorphismIdeal A} : I ≤ leftOrthogonal 𝔄 J ↔ J ≤ rightOrthogonal 𝔄 I :=
  ⟨fun h _ _ β hβ _ _ α hα φ hφ ↦ (mem_leftOrthogonal_hom_iff 𝔄 J α).mp
    (le_def.mp h α hα) β hβ φ hφ,
   fun h _ _ α hα _ _ β hβ φ hφ ↦ (mem_rightOrthogonal_hom_iff 𝔄 I β).mp
    (le_def.mp h β hβ) α hα φ hφ⟩

/-- Every morphism ideal is contained in the left orthogonal of its right orthogonal. -/
theorem le_leftOrthogonal_rightOrthogonal (𝔄 : AlmostExactStructure ι) (I : MorphismIdeal A) :
    I ≤ leftOrthogonal 𝔄 (rightOrthogonal 𝔄 I) :=
  (le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mpr le_rfl

/-- Every morphism ideal is contained in the right orthogonal of its left orthogonal. -/
theorem le_rightOrthogonal_leftOrthogonal (𝔄 : AlmostExactStructure ι) (J : MorphismIdeal A) :
    J ≤ rightOrthogonal 𝔄 (leftOrthogonal 𝔄 J) :=
  (le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mp le_rfl

/-- `rightOrthogonal 𝔄` is order-reversing. -/
theorem rightOrthogonal_antitone (𝔄 : AlmostExactStructure ι) : Antitone (rightOrthogonal 𝔄) :=
  fun _ _ h ↦ (le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mp
    (h.trans (le_leftOrthogonal_rightOrthogonal 𝔄 _))

/-- `leftOrthogonal 𝔄` is order-reversing. -/
theorem leftOrthogonal_antitone (𝔄 : AlmostExactStructure ι) : Antitone (leftOrthogonal 𝔄) :=
  fun _ _ h ↦ (le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mpr
    (h.trans (le_rightOrthogonal_leftOrthogonal 𝔄 _))

/-- Triple-orthogonal absorption on the right: `({}^⊥(I^⊥))^⊥ = I^⊥`. -/
theorem rightOrthogonal_leftOrthogonal_rightOrthogonal (𝔄 : AlmostExactStructure ι)
    (I : MorphismIdeal A) :
    rightOrthogonal 𝔄 (leftOrthogonal 𝔄 (rightOrthogonal 𝔄 I)) = rightOrthogonal 𝔄 I :=
  le_antisymm (rightOrthogonal_antitone 𝔄 (le_leftOrthogonal_rightOrthogonal 𝔄 I))
    (le_rightOrthogonal_leftOrthogonal 𝔄 (rightOrthogonal 𝔄 I))

/-- Triple-orthogonal absorption on the left: `{}^⊥(({}^⊥ J)^⊥) = {}^⊥ J`. -/
theorem leftOrthogonal_rightOrthogonal_leftOrthogonal (𝔄 : AlmostExactStructure ι)
    (J : MorphismIdeal A) :
    leftOrthogonal 𝔄 (rightOrthogonal 𝔄 (leftOrthogonal 𝔄 J)) = leftOrthogonal 𝔄 J :=
  le_antisymm (leftOrthogonal_antitone 𝔄 (le_rightOrthogonal_leftOrthogonal 𝔄 J))
    (le_leftOrthogonal_rightOrthogonal 𝔄 (leftOrthogonal 𝔄 J))

/-- The phantom right orthogonal of the zero ideal `⊥` is `⊤`. -/
@[simp]
theorem rightOrthogonal_bot (𝔄 : AlmostExactStructure ι) : rightOrthogonal 𝔄 ⊥ = ⊤ :=
  top_unique fun _ _ _ _ _ _ α hα _ _ ↦ by rw [mem_bot.mp hα, ι.map_zero, zero_comp]

/-- The phantom left orthogonal of the zero ideal `⊥` is `⊤`. -/
@[simp]
theorem leftOrthogonal_bot (𝔄 : AlmostExactStructure ι) : leftOrthogonal 𝔄 ⊥ = ⊤ :=
  top_unique fun _ _ _ _ _ _ β hβ _ _ ↦ by
    rw [mem_bot.mp hβ, ι.map_zero, Functor.map_zero, comp_zero, comp_zero]

/-- For `AlmostExactStructure.allTriangles T`, the right orthogonal of `⊤` is `⊥`. -/
@[simp]
theorem rightOrthogonal_allTriangles_top :
    rightOrthogonal (AlmostExactStructure.allTriangles T) ⊤ = ⊥ := by
  refine bot_unique fun X Y β hβ ↦ mem_bot.mpr ?_
  have h := (mem_rightOrthogonal_hom_iff (AlmostExactStructure.allTriangles T) ⊤ β).mp hβ
    (𝟙 (X⟦(1 : ℤ)⟧)) (mem_top _) (𝟙 (X⟦(1 : ℤ)⟧)) trivial
  simp only [Functor.id_obj, Functor.id_map, Category.id_comp] at h
  exact (shiftFunctor T (1 : ℤ)).map_injective (by simpa using h)

/-- For `AlmostExactStructure.allTriangles T`, the left orthogonal of `⊤` is `⊥`. -/
@[simp]
theorem leftOrthogonal_allTriangles_top :
    leftOrthogonal (AlmostExactStructure.allTriangles T) ⊤ = ⊥ := by
  refine bot_unique fun W Z α hα ↦ mem_bot.mpr ?_
  let e : Z ≅ (Z⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ := ((shiftEquiv T (1 : ℤ)).counitIso.app Z).symm
  have h := (mem_leftOrthogonal_hom_iff (AlmostExactStructure.allTriangles T) ⊤ α).mp hα
    (𝟙 (Z⟦(-1 : ℤ)⟧)) (mem_top _) e.hom trivial
  simp only [Functor.id_obj, Functor.id_map, Functor.map_id, Category.comp_id] at h
  have h' : α ≫ e.hom ≫ e.inv = 0 ≫ e.inv := by rw [← Category.assoc, h]
  simpa using h'

/-- `rightOrthogonal 𝔄` converts binary joins into binary meets. -/
theorem rightOrthogonal_sup (𝔄 : AlmostExactStructure ι) (I₁ I₂ : MorphismIdeal A) :
    rightOrthogonal 𝔄 (I₁ ⊔ I₂) = rightOrthogonal 𝔄 I₁ ⊓ rightOrthogonal 𝔄 I₂ := by
  refine le_antisymm
    (le_inf (rightOrthogonal_antitone 𝔄 le_sup_left) (rightOrthogonal_antitone 𝔄 le_sup_right))
    ((le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mp ?_)
  exact sup_le
    ((le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mpr inf_le_left)
    ((le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mpr inf_le_right)

/-- `leftOrthogonal 𝔄` converts binary joins into binary meets. -/
theorem leftOrthogonal_sup (𝔄 : AlmostExactStructure ι) (J₁ J₂ : MorphismIdeal A) :
    leftOrthogonal 𝔄 (J₁ ⊔ J₂) = leftOrthogonal 𝔄 J₁ ⊓ leftOrthogonal 𝔄 J₂ := by
  refine le_antisymm
    (le_inf (leftOrthogonal_antitone 𝔄 le_sup_left) (leftOrthogonal_antitone 𝔄 le_sup_right))
    ((le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mpr ?_)
  exact sup_le
    ((le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mp inf_le_left)
    ((le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mp inf_le_right)

/-- `rightOrthogonal 𝔄` converts arbitrary suprema into infima. -/
theorem rightOrthogonal_sSup (𝔄 : AlmostExactStructure ι) (S : Set (MorphismIdeal A)) :
    rightOrthogonal 𝔄 (sSup S) = ⨅ I ∈ S, rightOrthogonal 𝔄 I := by
  refine le_antisymm (le_iInf₂ fun I hI ↦ rightOrthogonal_antitone 𝔄 (le_sSup hI))
    ((le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mp ?_)
  exact sSup_le fun I hI ↦
    (le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mpr (iInf₂_le I hI)

/-- `leftOrthogonal 𝔄` converts arbitrary suprema into infima. -/
theorem leftOrthogonal_sSup (𝔄 : AlmostExactStructure ι) (S : Set (MorphismIdeal A)) :
    leftOrthogonal 𝔄 (sSup S) = ⨅ J ∈ S, leftOrthogonal 𝔄 J := by
  refine le_antisymm (le_iInf₂ fun J hJ ↦ leftOrthogonal_antitone 𝔄 (le_sSup hJ))
    ((le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mpr ?_)
  exact sSup_le fun J hJ ↦
    (le_leftOrthogonal_iff_le_rightOrthogonal 𝔄).mp (iInf₂_le J hJ)

/-- The diagonal biproduct map `biprod.map j₁ j₂` of morphisms in `rightOrthogonal 𝔄 I₁` and
`rightOrthogonal 𝔄 I₂` belongs to `rightOrthogonal 𝔄 (I₁ ⊓ I₂)`. -/
theorem biprod_map_mem_rightOrthogonal_inf (𝔄 : AlmostExactStructure ι)
    {I₁ I₂ : MorphismIdeal A} {D₁ D₂ K₁ K₂ : A} {j₁ : D₁ ⟶ K₁} {j₂ : D₂ ⟶ K₂}
    (hj₁ : j₁ ∈ (rightOrthogonal 𝔄 I₁).hom D₁ K₁)
    (hj₂ : j₂ ∈ (rightOrthogonal 𝔄 I₂).hom D₂ K₂) :
    biprod.map j₁ j₂ ∈ (rightOrthogonal 𝔄 (I₁ ⊓ I₂)).hom (D₁ ⊞ D₂) (K₁ ⊞ K₂) :=
  (rightOrthogonal 𝔄 (I₁ ⊓ I₂)).biprod_map_mem
    (le_def.mp (rightOrthogonal_antitone 𝔄 inf_le_left) j₁ hj₁)
    (le_def.mp (rightOrthogonal_antitone 𝔄 inf_le_right) j₂ hj₂)

/-- The diagonal biproduct map `biprod.map i₁ i₂` of morphisms in `leftOrthogonal 𝔄 J₁` and
`leftOrthogonal 𝔄 J₂` belongs to `leftOrthogonal 𝔄 (J₁ ⊓ J₂)`. -/
theorem biprod_map_mem_leftOrthogonal_inf (𝔄 : AlmostExactStructure ι)
    {J₁ J₂ : MorphismIdeal A} {W₁ W₂ Z₁ Z₂ : A} {i₁ : W₁ ⟶ Z₁} {i₂ : W₂ ⟶ Z₂}
    (hi₁ : i₁ ∈ (leftOrthogonal 𝔄 J₁).hom W₁ Z₁)
    (hi₂ : i₂ ∈ (leftOrthogonal 𝔄 J₂).hom W₂ Z₂) :
    biprod.map i₁ i₂ ∈ (leftOrthogonal 𝔄 (J₁ ⊓ J₂)).hom (W₁ ⊞ W₂) (Z₁ ⊞ Z₂) :=
  (leftOrthogonal 𝔄 (J₁ ⊓ J₂)).biprod_map_mem
    (le_def.mp (leftOrthogonal_antitone 𝔄 inf_le_left) i₁ hi₁)
    (le_def.mp (leftOrthogonal_antitone 𝔄 inf_le_right) i₂ hi₂)

end PhantomOrthogonals

/-! ### Special precovers, special preenvelopes, and ideal cotorsion pairs -/

section IdealCotorsionPair

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasBinaryBiproducts A]
variable {T : Type u₂} [Category.{v₂} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
variable {ι : A ⥤ T} [ι.Additive]

/-- A morphism `i : B ⟶ X` is a **special `I`-precover** with respect to `𝔄` if `i ∈ I.hom B X`
and `i` fits into a triangle `ι.obj K ⟶ ι.obj B ⟶ ι.obj X ⟶ (ι.obj K)⟦1⟧` in `𝔄.triangles` whose
connecting morphism factors as `φ ≫ (ι.map j)⟦1⟧'` with `φ ∈ 𝔄.phantom X D` and
`j ∈ rightOrthogonal 𝔄 I`. -/
def IsSpecialPrecover (𝔄 : AlmostExactStructure ι) (I : MorphismIdeal A)
    {B X : A} (i : B ⟶ X) : Prop :=
  i ∈ I.hom B X ∧
    ∃ (K : A) (u : K ⟶ B) (g : ι.obj X ⟶ (ι.obj K)⟦(1 : ℤ)⟧),
      Triangle.mk (ι.map u) (ι.map i) g ∈ 𝔄.triangles ∧
      ∃ (D : A) (φ : ι.obj X ⟶ (ι.obj D)⟦(1 : ℤ)⟧) (j : D ⟶ K),
        φ ∈ 𝔄.phantom X D ∧ j ∈ (rightOrthogonal 𝔄 I).hom D K ∧
        g = φ ≫ (ι.map j)⟦(1 : ℤ)⟧'

/-- A two-sided morphism ideal `I` is **special precovering** with respect to `𝔄` if every object
`X : A` admits a special `I`-precover. -/
def IsSpecialPrecovering (𝔄 : AlmostExactStructure ι) (I : MorphismIdeal A) : Prop :=
  ∀ X : A, ∃ (B : A) (i : B ⟶ X), IsSpecialPrecover 𝔄 I i

/-- A morphism `j : X ⟶ B` is a **special `J`-preenvelope** with respect to `𝔄` if `j ∈ J.hom X B`
and `j` fits into a triangle `ι.obj X ⟶ ι.obj B ⟶ ι.obj C ⟶ (ι.obj X)⟦1⟧` in `𝔄.triangles` whose
connecting morphism factors as `ι.map i ≫ φ` with `i ∈ leftOrthogonal 𝔄 J` and
`φ ∈ 𝔄.phantom D X`. -/
def IsSpecialPreenvelope (𝔄 : AlmostExactStructure ι) (J : MorphismIdeal A)
    {X B : A} (j : X ⟶ B) : Prop :=
  j ∈ J.hom X B ∧
    ∃ (C : A) (v : B ⟶ C) (g : ι.obj C ⟶ (ι.obj X)⟦(1 : ℤ)⟧),
      Triangle.mk (ι.map j) (ι.map v) g ∈ 𝔄.triangles ∧
      ∃ (D : A) (i : C ⟶ D) (φ : ι.obj D ⟶ (ι.obj X)⟦(1 : ℤ)⟧),
        i ∈ (leftOrthogonal 𝔄 J).hom C D ∧ φ ∈ 𝔄.phantom D X ∧
        g = ι.map i ≫ φ

/-- A two-sided morphism ideal `J` is **special preenveloping** with respect to `𝔄` if every object
`X : A` admits a special `J`-preenvelope. -/
def IsSpecialPreenveloping (𝔄 : AlmostExactStructure ι) (J : MorphismIdeal A) : Prop :=
  ∀ X : A, ∃ (B : A) (j : X ⟶ B), IsSpecialPreenvelope 𝔄 J j

/-- A pair `(I, J)` of two-sided morphism ideals on `A` is an **ideal cotorsion pair** with respect
to `𝔄` if `I = leftOrthogonal 𝔄 J` and `J = rightOrthogonal 𝔄 I`. -/
def IsIdealCotorsionPair (𝔄 : AlmostExactStructure ι) (I J : MorphismIdeal A) : Prop :=
  I = leftOrthogonal 𝔄 J ∧ J = rightOrthogonal 𝔄 I

/-- A pair `(I, J)` of two-sided morphism ideals on `A` is a **complete ideal cotorsion pair** with
respect to `𝔄` if it is an ideal cotorsion pair and `I` is special precovering with respect to `𝔄`.
-/
def IsCompleteIdealCotorsionPair (𝔄 : AlmostExactStructure ι) (I J : MorphismIdeal A) : Prop :=
  IsIdealCotorsionPair 𝔄 I J ∧ IsSpecialPrecovering 𝔄 I

/-- Characterization of `IsSpecialPrecover 𝔄 I i`. -/
@[simp, grind =]
theorem isSpecialPrecover_iff (𝔄 : AlmostExactStructure ι) (I : MorphismIdeal A)
    {B X : A} (i : B ⟶ X) :
    IsSpecialPrecover 𝔄 I i ↔
      i ∈ I.hom B X ∧
        ∃ (K : A) (u : K ⟶ B) (g : ι.obj X ⟶ (ι.obj K)⟦(1 : ℤ)⟧),
          Triangle.mk (ι.map u) (ι.map i) g ∈ 𝔄.triangles ∧
          ∃ (D : A) (φ : ι.obj X ⟶ (ι.obj D)⟦(1 : ℤ)⟧) (j : D ⟶ K),
            φ ∈ 𝔄.phantom X D ∧ j ∈ (rightOrthogonal 𝔄 I).hom D K ∧
            g = φ ≫ (ι.map j)⟦(1 : ℤ)⟧' := Iff.rfl

/-- Characterization of `IsSpecialPrecovering 𝔄 I`. -/
@[simp, grind =]
theorem isSpecialPrecovering_iff (𝔄 : AlmostExactStructure ι) (I : MorphismIdeal A) :
    IsSpecialPrecovering 𝔄 I ↔ ∀ X : A, ∃ (B : A) (i : B ⟶ X), IsSpecialPrecover 𝔄 I i := Iff.rfl

/-- Characterization of `IsSpecialPreenvelope 𝔄 J j`. -/
@[simp, grind =]
theorem isSpecialPreenvelope_iff (𝔄 : AlmostExactStructure ι) (J : MorphismIdeal A)
    {X B : A} (j : X ⟶ B) :
    IsSpecialPreenvelope 𝔄 J j ↔
      j ∈ J.hom X B ∧
        ∃ (C : A) (v : B ⟶ C) (g : ι.obj C ⟶ (ι.obj X)⟦(1 : ℤ)⟧),
          Triangle.mk (ι.map j) (ι.map v) g ∈ 𝔄.triangles ∧
          ∃ (D : A) (i : C ⟶ D) (φ : ι.obj D ⟶ (ι.obj X)⟦(1 : ℤ)⟧),
            i ∈ (leftOrthogonal 𝔄 J).hom C D ∧ φ ∈ 𝔄.phantom D X ∧
            g = ι.map i ≫ φ := Iff.rfl

/-- Characterization of `IsSpecialPreenveloping 𝔄 J`. -/
@[simp, grind =]
theorem isSpecialPreenveloping_iff (𝔄 : AlmostExactStructure ι) (J : MorphismIdeal A) :
    IsSpecialPreenveloping 𝔄 J ↔ ∀ X : A, ∃ (B : A) (j : X ⟶ B), IsSpecialPreenvelope 𝔄 J j :=
  Iff.rfl

/-- Characterization of `IsIdealCotorsionPair 𝔄 I J`. -/
@[simp, grind =]
theorem isIdealCotorsionPair_iff (𝔄 : AlmostExactStructure ι) (I J : MorphismIdeal A) :
    IsIdealCotorsionPair 𝔄 I J ↔ I = leftOrthogonal 𝔄 J ∧ J = rightOrthogonal 𝔄 I := Iff.rfl

/-- Characterization of `IsCompleteIdealCotorsionPair 𝔄 I J`. -/
@[simp, grind =]
theorem isCompleteIdealCotorsionPair_iff (𝔄 : AlmostExactStructure ι) (I J : MorphismIdeal A) :
    IsCompleteIdealCotorsionPair 𝔄 I J ↔
      IsIdealCotorsionPair 𝔄 I J ∧ IsSpecialPrecovering 𝔄 I := Iff.rfl

/-- A special `I`-precover lies in `I`. -/
theorem IsSpecialPrecover.mem {𝔄 : AlmostExactStructure ι} {I : MorphismIdeal A}
    {B X : A} {i : B ⟶ X} (h : IsSpecialPrecover 𝔄 I i) : i ∈ I.hom B X := h.1

/-- A special `J`-preenvelope lies in `J`. -/
theorem IsSpecialPreenvelope.mem {𝔄 : AlmostExactStructure ι} {J : MorphismIdeal A}
    {X B : A} {j : X ⟶ B} (h : IsSpecialPreenvelope 𝔄 J j) : j ∈ J.hom X B := h.1

/-- In an ideal cotorsion pair `(I, J)`, every `α ∈ I` and `β ∈ J` are phantom-orthogonal along
every `φ ∈ 𝔄.phantom`. -/
theorem IsIdealCotorsionPair.orthogonal {𝔄 : AlmostExactStructure ι}
    {I J : MorphismIdeal A} (h : IsIdealCotorsionPair 𝔄 I J)
    {W Z X Y : A} {α : W ⟶ Z} {β : X ⟶ Y} (hα : α ∈ I.hom W Z) (hβ : β ∈ J.hom X Y)
    {φ : ι.obj Z ⟶ (ι.obj X)⟦(1 : ℤ)⟧} (hφ : φ ∈ 𝔄.phantom Z X) :
    ι.map α ≫ φ ≫ (ι.map β)⟦(1 : ℤ)⟧' = 0 := by
  rw [h.2] at hβ
  exact (mem_rightOrthogonal_hom_iff 𝔄 I β).mp hβ α hα φ hφ

section FullyFaithful

variable [ι.Full] [ι.Faithful]

omit [Preadditive A] [HasBinaryBiproducts A] [ι.Additive] in
private lemma exists_factor_of_distTriang_comp_shift_zero
    {X B C Y : A} {j : X ⟶ B} {v : B ⟶ C} {g : ι.obj C ⟶ (ι.obj X)⟦(1 : ℤ)⟧}
    (hdist : Triangle.mk (ι.map j) (ι.map v) g ∈ distTriang T)
    {f : X ⟶ Y} (hzero : g ≫ (ι.map f)⟦(1 : ℤ)⟧' = 0) :
    ∃ τ : B ⟶ Y, j ≫ τ = f := by
  have hrot := rot_of_distTriang _ (rot_of_distTriang _ hdist)
  obtain ⟨σ, hσ⟩ := Triangle.yoneda_exact₂ _ hrot ((ι.map f)⟦(1 : ℤ)⟧') hzero
  let σ' : (ι.obj B)⟦(1 : ℤ)⟧ ⟶ (ι.obj Y)⟦(1 : ℤ)⟧ := σ
  have hσ' : (-(ι.map j)⟦(1 : ℤ)⟧') ≫ σ' = (ι.map f)⟦(1 : ℤ)⟧' := hσ.symm
  have hshift : (ι.map j)⟦(1 : ℤ)⟧' ≫ (-σ') = (ι.map f)⟦(1 : ℤ)⟧' := by
    rw [Preadditive.comp_neg, ← Preadditive.neg_comp]
    exact hσ'
  let τ' : ι.obj B ⟶ ι.obj Y := (shiftFunctor T (1 : ℤ)).preimage (-σ')
  have hτ' : ι.map j ≫ τ' = ι.map f := (shiftFunctor T (1 : ℤ)).map_injective (by
    rw [Functor.map_comp]
    dsimp only [τ']
    rw [Functor.map_preimage]
    exact hshift)
  exact ⟨ι.preimage τ', ι.map_injective (by simpa using hτ')⟩

/-- Along a fully faithful additive functor `ι`, every special `I`-precover is an `I`-precover. -/
theorem IsSpecialPrecover.isPrecover {𝔄 : AlmostExactStructure ι} {I : MorphismIdeal A}
    {B X : A} {i : B ⟶ X} (h : IsSpecialPrecover 𝔄 I i) : I.IsPrecover i := by
  refine ⟨h.1, fun B' i' hi' ↦ ?_⟩
  obtain ⟨K, u, g, htri, D, φ, j, hφ, hj, rfl⟩ := h.2
  have hdist : Triangle.mk (ι.map u) (ι.map i) (φ ≫ (ι.map j)⟦(1 : ℤ)⟧') ∈ distTriang T :=
    𝔄.triangles_subset_distTriang htri
  have hzero : ι.map i' ≫ (φ ≫ (ι.map j)⟦(1 : ℤ)⟧') = 0 :=
    (mem_rightOrthogonal_hom_iff 𝔄 I j).mp hj i' hi' φ hφ
  obtain ⟨τ', hτ'⟩ := Triangle.coyoneda_exact₃ _ hdist (ι.map i') hzero
  exact ⟨ι.preimage τ', ι.map_injective (by simpa using hτ'.symm)⟩

/-- Along a fully faithful additive functor `ι`, every special precovering ideal is precovering. -/
theorem IsSpecialPrecovering.isPrecovering {𝔄 : AlmostExactStructure ι} {I : MorphismIdeal A}
    (h : IsSpecialPrecovering 𝔄 I) : I.IsPrecovering := fun X ↦ by
  obtain ⟨B, i, hi⟩ := h X
  exact ⟨B, i, hi.isPrecover⟩

/-- Along a fully faithful additive functor `ι`, every special `J`-preenvelope is a `J`-preenvelope.
-/
theorem IsSpecialPreenvelope.isPreenvelope {𝔄 : AlmostExactStructure ι} {J : MorphismIdeal A}
    {X B : A} {j : X ⟶ B} (h : IsSpecialPreenvelope 𝔄 J j) : J.IsPreenvelope j := by
  refine ⟨h.1, fun B' j' hj' ↦ ?_⟩
  obtain ⟨C, v, g, htri, D, i, φ, hi, hφ, rfl⟩ := h.2
  have hzero : (ι.map i ≫ φ) ≫ (ι.map j')⟦(1 : ℤ)⟧' = 0 := by
    rw [Category.assoc]
    exact (mem_leftOrthogonal_hom_iff 𝔄 J i).mp hi j' hj' φ hφ
  exact exists_factor_of_distTriang_comp_shift_zero (𝔄.triangles_subset_distTriang htri) hzero

/-- Along a fully faithful additive functor `ι`, every special preenveloping ideal is preenveloping.
-/
theorem IsSpecialPreenveloping.isPreenveloping {𝔄 : AlmostExactStructure ι} {J : MorphismIdeal A}
    (h : IsSpecialPreenveloping 𝔄 J) : J.IsPreenveloping := fun X ↦ by
  obtain ⟨B, j, hj⟩ := h X
  exact ⟨B, j, hj.isPreenvelope⟩

/-- **Salce–Fu–Herzog–Breaz–Modoi completeness**: if `I` is special precovering with respect to `𝔄`
along a fully faithful additive functor `ι`, then `leftOrthogonal 𝔄 (rightOrthogonal 𝔄 I) = I`. -/
theorem IsSpecialPrecovering.leftOrthogonal_rightOrthogonal_eq {𝔄 : AlmostExactStructure ι}
    {I : MorphismIdeal A} (hI : IsSpecialPrecovering 𝔄 I) :
    leftOrthogonal 𝔄 (rightOrthogonal 𝔄 I) = I := by
  refine le_antisymm ?_ (le_leftOrthogonal_rightOrthogonal 𝔄 I)
  intro W X α hα
  obtain ⟨B, i, hi_mem, K, u, g, htri, D, φ, j, hφ, hj, rfl⟩ := hI X
  have hdist : Triangle.mk (ι.map u) (ι.map i) (φ ≫ (ι.map j)⟦(1 : ℤ)⟧') ∈ distTriang T :=
    𝔄.triangles_subset_distTriang htri
  have hzero : ι.map α ≫ (φ ≫ (ι.map j)⟦(1 : ℤ)⟧') = 0 :=
    (mem_leftOrthogonal_hom_iff 𝔄 (rightOrthogonal 𝔄 I) α).mp hα j hj φ hφ
  obtain ⟨τ', hτ'⟩ := Triangle.coyoneda_exact₃ _ hdist (ι.map α) hzero
  have hfac : ι.preimage τ' ≫ i = α := ι.map_injective (by simpa using hτ'.symm)
  rw [← hfac]
  exact I.comp_mem_left (ι.preimage τ') hi_mem

/-- Every special precovering ideal `I` generates a complete ideal cotorsion pair
`(I, rightOrthogonal 𝔄 I)`. -/
theorem IsSpecialPrecovering.isCompleteIdealCotorsionPair {𝔄 : AlmostExactStructure ι}
    {I : MorphismIdeal A} (hI : IsSpecialPrecovering 𝔄 I) :
    IsCompleteIdealCotorsionPair 𝔄 I (rightOrthogonal 𝔄 I) :=
  ⟨⟨hI.leftOrthogonal_rightOrthogonal_eq.symm, rfl⟩, hI⟩

/-- Dual completeness: if `J` is special preenveloping with respect to `𝔄` along a fully faithful
additive functor `ι`, then `rightOrthogonal 𝔄 (leftOrthogonal 𝔄 J) = J`. -/
theorem IsSpecialPreenveloping.rightOrthogonal_leftOrthogonal_eq {𝔄 : AlmostExactStructure ι}
    {J : MorphismIdeal A} (hJ : IsSpecialPreenveloping 𝔄 J) :
    rightOrthogonal 𝔄 (leftOrthogonal 𝔄 J) = J := by
  refine le_antisymm ?_ (le_rightOrthogonal_leftOrthogonal 𝔄 J)
  intro X Y β hβ
  obtain ⟨B, j, hj_mem, C, v, g, htri, D, i, φ, hi, hφ, rfl⟩ := hJ X
  have hzero : (ι.map i ≫ φ) ≫ (ι.map β)⟦(1 : ℤ)⟧' = 0 := by
    rw [Category.assoc]
    exact (mem_rightOrthogonal_hom_iff 𝔄 (leftOrthogonal 𝔄 J) β).mp hβ i hi φ hφ
  obtain ⟨τ, hτ⟩ :=
    exists_factor_of_distTriang_comp_shift_zero (𝔄.triangles_subset_distTriang htri) hzero
  rw [← hτ]
  exact J.comp_mem_right τ hj_mem

/-- Every special preenveloping ideal `J` generates an ideal cotorsion pair
`(leftOrthogonal 𝔄 J, J)`. -/
theorem IsSpecialPreenveloping.isIdealCotorsionPair {𝔄 : AlmostExactStructure ι}
    {J : MorphismIdeal A} (hJ : IsSpecialPreenveloping 𝔄 J) :
    IsIdealCotorsionPair 𝔄 (leftOrthogonal 𝔄 J) J :=
  ⟨rfl, hJ.rightOrthogonal_leftOrthogonal_eq.symm⟩

end FullyFaithful

/-! ### Ambient equivalence for `AlmostExactStructure.allTriangles` -/

section AllTriangles

/-- For `AlmostExactStructure.allTriangles T`, special `I`-precovers coincide with `I`-precovers. -/
theorem isSpecialPrecover_allTriangles_iff (I : MorphismIdeal T) {B X : T} (i : B ⟶ X) :
    IsSpecialPrecover (AlmostExactStructure.allTriangles T) I i ↔ I.IsPrecover i := by
  refine ⟨fun h ↦ h.isPrecover, fun h ↦ ?_⟩
  obtain ⟨K, u, g, htri⟩ := distinguished_cocone_triangle₁ i
  let e : X ≅ (X⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ := ((shiftEquiv T (1 : ℤ)).counitIso.app X).symm
  let j : X⟦(-1 : ℤ)⟧ ⟶ K := (shiftFunctor T (1 : ℤ)).preimage (e.inv ≫ g)
  refine ⟨h.mem, K, u, g, htri, X⟦(-1 : ℤ)⟧, e.hom, j, trivial, ?_, by simp [j]⟩
  intro W Z α hα ψ _
  simp only [Functor.id_obj, Functor.id_map, j, Functor.map_preimage]
  obtain ⟨τ, hτ⟩ := h.exists_factor (I.comp_mem_right (ψ ≫ e.inv) hα)
  have hzero : i ≫ g = 0 := comp_distTriang_mor_zero₂₃ _ htri
  rw [← Category.assoc, ← Category.assoc, Category.assoc α, ← hτ, Category.assoc, hzero, comp_zero]

/-- For `AlmostExactStructure.allTriangles T`, special precovering coincides with precovering. -/
theorem isSpecialPrecovering_allTriangles_iff (I : MorphismIdeal T) :
    IsSpecialPrecovering (AlmostExactStructure.allTriangles T) I ↔ I.IsPrecovering := by
  simp only [isSpecialPrecovering_iff, isPrecovering_iff, isSpecialPrecover_allTriangles_iff]

/-- For `AlmostExactStructure.allTriangles T`, special `J`-preenvelopes coincide with
`J`-preenvelopes. -/
theorem isSpecialPreenvelope_allTriangles_iff (J : MorphismIdeal T) {X B : T} (j : X ⟶ B) :
    IsSpecialPreenvelope (AlmostExactStructure.allTriangles T) J j ↔ J.IsPreenvelope j := by
  refine ⟨fun h ↦ h.isPreenvelope, fun h ↦ ?_⟩
  obtain ⟨C, v, g, htri⟩ := distinguished_cocone_triangle j
  refine ⟨h.mem, C, v, g, htri, X⟦(1 : ℤ)⟧, g, 𝟙 (X⟦(1 : ℤ)⟧), ?_, trivial, by simp⟩
  intro Y Z β hβ ψ _
  simp only [Functor.id_obj, Functor.id_map]
  let ψ' : X ⟶ Y := (shiftFunctor T (1 : ℤ)).preimage ψ
  have hψ : ψ'⟦(1 : ℤ)⟧' = ψ := Functor.map_preimage _ _
  obtain ⟨τ, hτ⟩ := h.exists_factor (J.comp_mem_left ψ' hβ)
  have hshift : ψ ≫ β⟦(1 : ℤ)⟧' = j⟦(1 : ℤ)⟧' ≫ τ⟦(1 : ℤ)⟧' := by
    rw [← hψ, ← Functor.map_comp, ← hτ, Functor.map_comp]
  have hzero : g ≫ j⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ htri
  rw [hshift, ← Category.assoc, hzero, zero_comp]

/-- For `AlmostExactStructure.allTriangles T`, special preenveloping coincides with preenveloping.
-/
theorem isSpecialPreenveloping_allTriangles_iff (J : MorphismIdeal T) :
    IsSpecialPreenveloping (AlmostExactStructure.allTriangles T) J ↔ J.IsPreenveloping := by
  simp only [isSpecialPreenveloping_iff, isPreenveloping_iff, isSpecialPreenvelope_allTriangles_iff]

/-- `(⊥, ⊤)` is a complete ideal cotorsion pair for `AlmostExactStructure.allTriangles T`. -/
theorem isCompleteIdealCotorsionPair_allTriangles_bot_top :
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T) ⊥ ⊤ := by
  have hspec := (isSpecialPrecovering_allTriangles_iff (T := T) ⊥).mpr isPrecovering_bot
  simpa using hspec.isCompleteIdealCotorsionPair

/-- `(⊤, ⊥)` is a complete ideal cotorsion pair for `AlmostExactStructure.allTriangles T`. -/
theorem isCompleteIdealCotorsionPair_allTriangles_top_bot :
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T) ⊤ ⊥ := by
  have hspec := (isSpecialPrecovering_allTriangles_iff (T := T) ⊤).mpr isPrecovering_top
  simpa using hspec.isCompleteIdealCotorsionPair

end AllTriangles

end IdealCotorsionPair

/-! ### Concrete nontrivial positive and negative witnesses on `DerivedCategory (ModuleCat ℚ)` -/

section Witnesses

private lemma singleFunctor_rat_not_isZero [HasDerivedCategory (ModuleCat.{0} ℚ)] :
    ¬ IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) := by
  intro h
  have h1 : 𝟙 (ModuleCat.of ℚ ℚ) = 0 :=
    (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).map_injective
      ((CategoryTheory.Functor.map_id _ _).trans
        ((h.eq_of_src _ _).trans (CategoryTheory.Functor.map_zero _ _ _).symm))
  exact one_ne_zero (ConcreteCategory.congr_hom h1 (1 : ℚ))

/-- Non-degeneracy witness: `⊥ ≠ ⊤` in `MorphismIdeal (DerivedCategory (ModuleCat.{0} ℚ))`. -/
theorem bot_ne_top_morphismIdeal_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    (⊥ : MorphismIdeal (DerivedCategory (ModuleCat.{0} ℚ))) ≠ ⊤ := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  dsimp only; intro h
  let Q0 := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  have hmem : 𝟙 Q0 ∈ (⊥ : MorphismIdeal (DerivedCategory (ModuleCat.{0} ℚ))).hom Q0 Q0 := by
    rw [h]; exact mem_top _
  exact singleFunctor_rat_not_isZero ((IsZero.iff_id_eq_zero Q0).mpr (mem_bot.mp hmem))

/-- Positive witness: `(⊥, ⊤)` is a complete ideal cotorsion pair on `D(Mod_ℚ)`. -/
theorem isCompleteIdealCotorsionPair_derivedRat_bot_top :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles D) ⊥ ⊤ := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  exact isCompleteIdealCotorsionPair_allTriangles_bot_top

/-- Positive witness: `(⊤, ⊥)` is a complete ideal cotorsion pair on `D(Mod_ℚ)`. -/
theorem isCompleteIdealCotorsionPair_derivedRat_top_bot :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles D) ⊤ ⊥ := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  exact isCompleteIdealCotorsionPair_allTriangles_top_bot

/-- Positive witness for `ofExtensionClosed`: the heart `t.heart` on `D(Mod_ℚ)` is a proper,
nontrivial extension-closed subcategory closed under binary products carrying an induced almost
exact structure. -/
theorem exists_proper_ofExtensionClosed_derivedRat_heart :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let t : TStructure D := DerivedCategory.TStructure.t
    ∃ (_ : t.heart.IsClosedUnderBinaryProducts),
      Nonempty (AlmostExactStructure t.heart.ι) ∧
      (∃ X : D, t.heart X ∧ ¬ IsZero X) ∧ (∃ Y : D, ¬ t.heart Y) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let t : TStructure D := DerivedCategory.TStructure.t
  have hext : ∀ {X Y Z : D} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk u v w ∈ distTriang D → t.heart X → t.heart Z → t.heart Y := by
    intro X Y Z u v w htri hX hZ
    rw [t.mem_heart_iff] at hX hZ ⊢
    exact ⟨t.isLE₂ _ htri 0 hX.1 hZ.1, t.isGE₂ _ htri 0 hX.2 hZ.2⟩
  have hprod : t.heart.IsClosedUnderBinaryProducts :=
    t.heart.isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY ↦
      hext (binaryBiproductTriangle_distinguished X Y) hX hY
  let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  have hQ0_nz : ¬ IsZero Q0 := singleFunctor_rat_not_isZero
  have hQ0_heart : t.heart Q0 := (t.mem_heart_iff Q0).mpr ⟨inferInstance, inferInstance⟩
  have hshift_not_heart : ¬ t.heart (Q0⟦(-1 : ℤ)⟧) := by
    intro h
    rw [t.mem_heart_iff] at h
    have _ : t.IsLE (Q0⟦(-1 : ℤ)⟧) 0 := h.1
    have _ : t.IsGE (Q0⟦(-1 : ℤ)⟧) 1 := t.isGE_shift Q0 0 (-1) 1 (by lia)
    have hz : IsZero (Q0⟦(-1 : ℤ)⟧) := t.isZero (Q0⟦(-1 : ℤ)⟧) 0 1 (by lia)
    exact hQ0_nz ((Functor.map_isZero (shiftFunctor D (1 : ℤ)) hz).of_iso
      ((shiftEquiv D (1 : ℤ)).counitIso.app Q0).symm)
  exact ⟨hprod, ⟨AlmostExactStructure.ofExtensionClosed t.heart hext⟩,
    ⟨Q0, hQ0_heart, hQ0_nz⟩, ⟨Q0⟦(-1 : ℤ)⟧, hshift_not_heart⟩⟩

/-- Negative witness: `0 : Q0 ⟶ Q0` on `D(Mod_ℚ)` is not a special `⊤`-precover. -/
theorem not_isSpecialPrecover_zero_top_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    ¬ IsSpecialPrecover (AlmostExactStructure.allTriangles D) ⊤ (0 : Q0 ⟶ Q0) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  dsimp only; intro h
  let Q0 := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  obtain ⟨τ, hτ⟩ := h.isPrecover.exists_factor (mem_top (𝟙 Q0))
  rw [comp_zero] at hτ
  exact singleFunctor_rat_not_isZero ((IsZero.iff_id_eq_zero Q0).mpr hτ.symm)

/-- Negative witness: `0 : Q0 ⟶ Q0` on `D(Mod_ℚ)` is not a special `⊤`-preenvelope. -/
theorem not_isSpecialPreenvelope_zero_top_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    ¬ IsSpecialPreenvelope (AlmostExactStructure.allTriangles D) ⊤ (0 : Q0 ⟶ Q0) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  dsimp only; intro h
  let Q0 := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  obtain ⟨τ, hτ⟩ := h.isPreenvelope.exists_factor (mem_top (𝟙 Q0))
  rw [zero_comp] at hτ
  exact singleFunctor_rat_not_isZero ((IsZero.iff_id_eq_zero Q0).mpr hτ.symm)

/-- Negative witness: `(⊥, ⊥)` is not an ideal cotorsion pair on `D(Mod_ℚ)`. -/
theorem not_isIdealCotorsionPair_bot_bot_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    ¬ IsIdealCotorsionPair (AlmostExactStructure.allTriangles D) ⊥ ⊥ := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  dsimp only; intro h
  exact bot_ne_top_morphismIdeal_derivedRat (by simpa [rightOrthogonal_bot] using h.2)

/-- Negative witness: `(⊥, ⊥)` is not a complete ideal cotorsion pair on `D(Mod_ℚ)`. -/
theorem not_isCompleteIdealCotorsionPair_bot_bot_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    ¬ IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles D) ⊥ ⊥ := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  dsimp only
  exact fun h ↦ not_isIdealCotorsionPair_bot_bot_derivedRat h.1

end Witnesses

end CategoryTheory.Triangulated
