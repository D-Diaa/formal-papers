module

public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Semisimple
public import TauCeti.Algebra.Homology.Periodic.Triangulated
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.CategoryTheory.Triangulated.Prod
public import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

import TauCeti.Algebra.Homology.Split

/-!
# Tensor-Triangulated Categories, Balmer's Prime Spectrum, and Chromatic Type

Balmer's prime spectrum, closed support theory, and descending chromatic type-$n$ filtrations on
tensor-pretriangulated and tensor-triangulated categories:
1. `IsTensorPretriangulated`, `IsTensorTriangulated` (`CategoryTheory`), and product structures on
   $C_1 \times C_2$.
2. `IsLeftTensorIdeal`, `IsRightTensorIdeal`, `IsTensorIdeal`, `IsThickTensorIdeal`,
   `IsRadicalTensorIdeal`, and `IsPrimeThickIdeal` (`CategoryTheory.ObjectProperty`).
3. `BalmerSpectrum C`, `balmerSupport`, `balmerOpen`, `BalmerSpectrum.comap`, specialization order,
   $T_0$ separation, `IsChromaticType`, and `[Nontrivial]` witnesses on `PeriodicVectorCat K`.

## Main declarations

- `CategoryTheory.IsTensorPretriangulated`, `CategoryTheory.IsTensorTriangulated`.
- `CategoryTheory.ObjectProperty.IsLeftTensorIdeal`, `IsRightTensorIdeal`, `IsTensorIdeal`,
  `IsThickTensorIdeal`, `IsRadicalTensorIdeal`, `IsPrimeThickIdeal`.
- `CategoryTheory.BalmerSpectrum`, `balmerSupport`, `balmerOpen`, `BalmerSpectrum.comap`,
  `IsChromaticType`, `PeriodicVectorCat`.
-/

@[expose] public section

namespace CategoryTheory
open Category Limits MonoidalCategory Pretriangulated Triangulated ZeroObject
universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Tensor-Pretriangulated and Tensor-Triangulated Categories -/

section TensorPretriangulated
variable (C : Type u) [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorRight X).CommShift ℤ]
/-- A preadditive monoidal pretriangulated category `C` is *tensor-pretriangulated* if tensoring
is preadditive and both `tensorLeft X` and `tensorRight X` preserve distinguished triangles. -/
class IsTensorPretriangulated : Prop extends MonoidalPreadditive C where
  /-- Left tensoring `X ⊗ -` sends distinguished triangles to distinguished triangles. -/
  isTriangulated_tensorLeft : ∀ X : C, (tensorLeft X).IsTriangulated := by infer_instance
  /-- Right tensoring `- ⊗ X` sends distinguished triangles to distinguished triangles. -/
  isTriangulated_tensorRight : ∀ X : C, (tensorRight X).IsTriangulated := by infer_instance
attribute [instance] IsTensorPretriangulated.isTriangulated_tensorLeft
  IsTensorPretriangulated.isTriangulated_tensorRight
/-- Characterization of `IsTensorPretriangulated C` as preadditive tensoring with triangulated
left and right tensor functors. -/
@[simp, grind =] lemma isTensorPretriangulated_iff :
    IsTensorPretriangulated C ↔ MonoidalPreadditive C ∧
      (∀ X : C, (tensorLeft X).IsTriangulated) ∧ (∀ X : C, (tensorRight X).IsTriangulated) :=
  ⟨fun h ↦ ⟨h.toMonoidalPreadditive, h.isTriangulated_tensorLeft, h.isTriangulated_tensorRight⟩,
    fun ⟨_, hL, hR⟩ ↦ { isTriangulated_tensorLeft := hL, isTriangulated_tensorRight := hR }⟩

/-- A symmetric monoidal triangulated category `C` is *tensor-triangulated* if it is
tensor-pretriangulated. -/
class IsTensorTriangulated [IsTriangulated C] [SymmetricCategory C] : Prop
    extends IsTensorPretriangulated C

/-- Characterization of `IsTensorTriangulated C` as `IsTensorPretriangulated C` on a symmetric
monoidal triangulated category. -/
@[simp, grind =] lemma isTensorTriangulated_iff [IsTriangulated C] [SymmetricCategory C] :
    IsTensorTriangulated C ↔ IsTensorPretriangulated C :=
  ⟨fun h ↦ h.toIsTensorPretriangulated, fun h ↦ { toIsTensorPretriangulated := h }⟩
end TensorPretriangulated

section ZeroTensor
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
/-- Left tensoring `X ⊗ Z` with a zero object `Z` produces a zero object. -/
lemma isZero_tensorLeft (X : C) {Z : C} (hZ : IsZero Z) : IsZero (X ⊗ Z) :=
  (tensorLeft X).map_isZero hZ

/-- Right tensoring `Z ⊗ X` with a zero object `Z` produces a zero object. -/
lemma isZero_tensorRight {Z : C} (hZ : IsZero Z) (X : C) : IsZero (Z ⊗ X) :=
  (tensorRight X).map_isZero hZ
end ZeroTensor

section ProductStructures
variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
section MonoidalProjections
variable (C₁ C₂) [MonoidalCategory C₁] [MonoidalCategory C₂]
/-- `Prod.fst C₁ C₂ : C₁ × C₂ ⥤ C₁` is strict monoidal. -/
instance instMonoidalProdFst : (CategoryTheory.Prod.fst C₁ C₂).Monoidal :=
  Functor.CoreMonoidal.toMonoidal { εIso := Iso.refl _, μIso := fun _ _ ↦ Iso.refl _ }

/-- `Prod.snd C₁ C₂ : C₁ × C₂ ⥤ C₂` is strict monoidal. -/
instance instMonoidalProdSnd : (CategoryTheory.Prod.snd C₁ C₂).Monoidal :=
  Functor.CoreMonoidal.toMonoidal { εIso := Iso.refl _, μIso := fun _ _ ↦ Iso.refl _ }
end MonoidalProjections
section BraidedProd
variable [MonoidalCategory C₁] [MonoidalCategory C₂] [BraidedCategory C₁] [BraidedCategory C₂]
/-- Componentwise braiding on `C₁ × C₂`. -/
instance instBraidedCategoryProd : BraidedCategory (C₁ × C₂) where
  braiding X Y := (β_ X.1 Y.1).prod (β_ X.2 Y.2)
  braiding_naturality_right _ {_ _} _ := by ext <;> simp
  braiding_naturality_left {_ _} _ _ := by ext <;> simp
  hexagon_forward _ _ _ := by ext <;> simp
  hexagon_reverse _ _ _ := by ext <;> simp

/-- First component of the product braiding morphism `(β_ X Y).hom` on `C₁ × C₂`. -/
@[simp] lemma prod_braiding_hom_fst (X Y : C₁ × C₂) : ((β_ X Y).hom).1 = (β_ X.1 Y.1).hom := rfl

/-- Second component of the product braiding morphism `(β_ X Y).hom` on `C₁ × C₂`. -/
@[simp] lemma prod_braiding_hom_snd (X Y : C₁ × C₂) : ((β_ X Y).hom).2 = (β_ X.2 Y.2).hom := rfl
end BraidedProd
section SymmetricProd
variable [MonoidalCategory C₁] [MonoidalCategory C₂] [SymmetricCategory C₁] [SymmetricCategory C₂]
/-- Componentwise symmetric monoidal structure on `C₁ × C₂`. -/
instance instSymmetricCategoryProd : SymmetricCategory (C₁ × C₂) where
  symmetry _ _ := by ext <;> simp
end SymmetricProd
section MonoidalPreadditiveProd
variable [Preadditive C₁] [Preadditive C₂] [MonoidalCategory C₁] [MonoidalCategory C₂]
  [MonoidalPreadditive C₁] [MonoidalPreadditive C₂]
/-- Componentwise preadditivity of whiskering on `C₁ × C₂`. -/
instance instMonoidalPreadditiveProd : MonoidalPreadditive (C₁ × C₂) where
  whiskerLeft_zero := by intros; ext <;> simp
  zero_whiskerRight := by intros; ext <;> simp
  whiskerLeft_add := by intros; ext <;> simp
  add_whiskerRight := by intros; ext <;> simp
end MonoidalPreadditiveProd
section CommShiftTensorLeftProd
variable [HasShift C₁ ℤ] [HasShift C₂ ℤ] [MonoidalCategory C₁] [MonoidalCategory C₂]
  [∀ X₁ : C₁, (tensorLeft X₁).CommShift ℤ] [∀ X₂ : C₂, (tensorLeft X₂).CommShift ℤ]
/-- Componentwise `ℤ`-shift commutation for `tensorLeft X` on `C₁ × C₂`. -/
noncomputable instance instCommShiftTensorLeftProd (X : C₁ × C₂) : (tensorLeft X).CommShift ℤ :=
  inferInstanceAs (((tensorLeft X.1).prod (tensorLeft X.2)).CommShift ℤ)
end CommShiftTensorLeftProd
section CommShiftTensorRightProd
variable [HasShift C₁ ℤ] [HasShift C₂ ℤ] [MonoidalCategory C₁] [MonoidalCategory C₂]
  [∀ X₁ : C₁, (tensorRight X₁).CommShift ℤ] [∀ X₂ : C₂, (tensorRight X₂).CommShift ℤ]
/-- Componentwise `ℤ`-shift commutation for `tensorRight X` on `C₁ × C₂`. -/
noncomputable instance instCommShiftTensorRightProd (X : C₁ × C₂) : (tensorRight X).CommShift ℤ :=
  inferInstanceAs (((tensorRight X.1).prod (tensorRight X.2)).CommShift ℤ)
end CommShiftTensorRightProd
section TriangulatedProd
variable [HasZeroObject C₁] [Preadditive C₁] [HasShift C₁ ℤ]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₂] [Preadditive C₂] [HasShift C₂ ℤ]
  [∀ n : ℤ, (shiftFunctor C₂ n).Additive] [Pretriangulated C₂]
/-- The Cartesian product `C₁ × C₂` of triangulated categories satisfies the octahedral axiom. -/
instance instIsTriangulatedProd [IsTriangulated C₁] [IsTriangulated C₂] :
    IsTriangulated (C₁ × C₂) where
  octahedron_axiom {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃} comm
      {v₁₂ w₁₂} h₁₂ {v₂₃ w₂₃} h₂₃ {v₁₃ w₁₃} h₁₃ := by
    let o₁ := someOctahedron (congrArg _root_.Prod.fst comm) h₁₂.1 h₂₃.1 h₁₃.1
    let o₂ := someOctahedron (congrArg _root_.Prod.snd comm) h₁₂.2 h₂₃.2 h₁₃.2
    exact ⟨{
      m₁ := (o₁.m₁, o₂.m₁), m₃ := (o₁.m₃, o₂.m₃), comm₁ := Prod.hom_ext o₁.comm₁ o₂.comm₁
      comm₂ := Prod.hom_ext (by simpa using o₁.comm₂) (by simpa using o₂.comm₂)
      comm₃ := Prod.hom_ext o₁.comm₃ o₂.comm₃
      comm₄ := Prod.hom_ext (by simpa using o₁.comm₄) (by simpa using o₂.comm₄)
      mem := ⟨isomorphic_distinguished _ o₁.mem _
          (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)),
        isomorphic_distinguished _ o₂.mem _
          (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp))⟩
    }⟩
section TensorPretriangulatedProd
variable [MonoidalCategory C₁] [MonoidalCategory C₂]
  [∀ X₁ : C₁, (tensorLeft X₁).CommShift ℤ] [∀ X₁ : C₁, (tensorRight X₁).CommShift ℤ]
  [∀ X₂ : C₂, (tensorLeft X₂).CommShift ℤ] [∀ X₂ : C₂, (tensorRight X₂).CommShift ℤ]
/-- `C₁ × C₂` of tensor-pretriangulated categories is tensor-pretriangulated. -/
instance instIsTensorPretriangulatedProd
    [IsTensorPretriangulated C₁] [IsTensorPretriangulated C₂] :
    IsTensorPretriangulated (C₁ × C₂) where
  isTriangulated_tensorLeft X :=
    inferInstanceAs (((tensorLeft X.1).prod (tensorLeft X.2)).IsTriangulated)
  isTriangulated_tensorRight X :=
    inferInstanceAs (((tensorRight X.1).prod (tensorRight X.2)).IsTriangulated)

/-- `C₁ × C₂` of symmetric tensor-triangulated categories is tensor-triangulated. -/
instance instIsTensorTriangulatedProd [IsTriangulated C₁] [IsTriangulated C₂]
    [SymmetricCategory C₁] [SymmetricCategory C₂]
    [IsTensorTriangulated C₁] [IsTensorTriangulated C₂] : IsTensorTriangulated (C₁ × C₂) where
end TensorPretriangulatedProd
end TriangulatedProd
end ProductStructures

/-! ### 2. Thick, Radical, and Prime Tensor-Ideals -/

namespace ObjectProperty
section MonoidalIdeals
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
/-- An object property `P` on `C` is a *left tensor-ideal* (`TensorLE ⊤ P P`). -/
class IsLeftTensorIdeal (P : ObjectProperty C) : Prop extends TensorLE ⊤ P P

/-- Characterization of `P.IsLeftTensorIdeal` as closure under left tensoring by all objects. -/
@[simp, grind =] lemma isLeftTensorIdeal_iff (P : ObjectProperty C) :
    P.IsLeftTensorIdeal ↔ ∀ (X Y : C), P Y → P (X ⊗ Y) :=
  ⟨fun _ X _ hY ↦ prop_tensor (P₁ := ⊤) (X₁ := X) trivial hY,
    fun h ↦ { prop_tensor := fun X Y _ hY ↦ h X Y hY }⟩

/-- Left tensor absorption: if `P` is a left tensor-ideal and `P Y`, then `P (X ⊗ Y)`. -/
lemma prop_tensor_left (P : ObjectProperty C) [P.IsLeftTensorIdeal] (X : C) {Y : C} (hY : P Y) :
    P (X ⊗ Y) := prop_tensor (P₁ := ⊤) (X₁ := X) trivial hY

/-- An object property `P` on `C` is a *right tensor-ideal* (`TensorLE P ⊤ P`). -/
class IsRightTensorIdeal (P : ObjectProperty C) : Prop extends TensorLE P ⊤ P

/-- Characterization of `P.IsRightTensorIdeal` as closure under right tensoring by all objects. -/
@[simp, grind =] lemma isRightTensorIdeal_iff (P : ObjectProperty C) :
    P.IsRightTensorIdeal ↔ ∀ (X Y : C), P X → P (X ⊗ Y) :=
  ⟨fun _ _ Y hX ↦ prop_tensor (P₂ := ⊤) (X₂ := Y) hX trivial,
    fun h ↦ { prop_tensor := fun X Y hX _ ↦ h X Y hX }⟩

/-- Right tensor absorption: if `P` is a right tensor-ideal and `P X`, then `P (X ⊗ Y)`. -/
lemma prop_tensor_right (P : ObjectProperty C) [P.IsRightTensorIdeal] {X : C} (hX : P X) (Y : C) :
    P (X ⊗ Y) := prop_tensor (P₂ := ⊤) (X₂ := Y) hX trivial

/-- An object property `P` on `C` is a *two-sided tensor-ideal* if it is both left and right. -/
class IsTensorIdeal (P : ObjectProperty C) : Prop extends P.IsLeftTensorIdeal where
  /-- Right tensor absorption: `P X → P (X ⊗ Y)`. -/
  toIsRightTensorIdeal : P.IsRightTensorIdeal := by infer_instance
attribute [instance] IsTensorIdeal.toIsRightTensorIdeal
/-- Characterization of `P.IsTensorIdeal` as being both a left and a right tensor-ideal. -/
@[simp, grind =] lemma isTensorIdeal_iff (P : ObjectProperty C) :
    P.IsTensorIdeal ↔ P.IsLeftTensorIdeal ∧ P.IsRightTensorIdeal :=
  ⟨fun h ↦ ⟨h.toIsLeftTensorIdeal, h.toIsRightTensorIdeal⟩,
    fun ⟨hL, hR⟩ ↦ { toIsLeftTensorIdeal := hL, toIsRightTensorIdeal := hR }⟩

/-- Every left tensor-ideal is closed under internal tensor products `TensorLE P P P`. -/
instance instTensorLESelfOfIsLeftTensorIdeal (P : ObjectProperty C) [P.IsLeftTensorIdeal] :
    TensorLE P P P where prop_tensor X _ _ hY := P.prop_tensor_left X hY

/-- In a braided monoidal category, an isomorphism-closed `P` is left iff right tensor-ideal. -/
theorem isLeftTensorIdeal_iff_isRightTensorIdeal [BraidedCategory C] (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] : P.IsLeftTensorIdeal ↔ P.IsRightTensorIdeal := by
  rw [isLeftTensorIdeal_iff, isRightTensorIdeal_iff]
  exact ⟨fun h X Y hX ↦ P.prop_of_iso (β_ Y X) (h Y X hX),
    fun h X Y hY ↦ P.prop_of_iso (β_ Y X) (h Y X hY)⟩

/-- In a braided monoidal category, an isomorphism-closed left tensor-ideal is two-sided. -/
lemma IsLeftTensorIdeal.isTensorIdeal [BraidedCategory C] (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [h : P.IsLeftTensorIdeal] : P.IsTensorIdeal :=
  { toIsLeftTensorIdeal := h
    toIsRightTensorIdeal := (isLeftTensorIdeal_iff_isRightTensorIdeal P).1 h }

/-- In a braided monoidal category, an isomorphism-closed right tensor-ideal is two-sided. -/
lemma IsRightTensorIdeal.isTensorIdeal [BraidedCategory C] (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [h : P.IsRightTensorIdeal] : P.IsTensorIdeal :=
  { toIsLeftTensorIdeal := (isLeftTensorIdeal_iff_isRightTensorIdeal P).2 h
    toIsRightTensorIdeal := h }

/-- **Unit criterion for improperness**: `P = ⊤ ↔ P (𝟙_ C)` for an isomorphism-closed right
tensor-ideal `P`. -/
theorem eq_top_iff_mem_unit (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsRightTensorIdeal] : P = ⊤ ↔ P (𝟙_ C) :=
  ⟨fun h ↦ h ▸ trivial, fun h1 ↦ by
    ext X; exact ⟨fun _ ↦ trivial, fun _ ↦ P.prop_of_iso (λ_ X) (P.prop_tensor_right h1 X)⟩⟩

/-- **Unit criterion for properness**: `P ≠ ⊤ ↔ ¬ P (𝟙_ C)` for an isomorphism-closed right
tensor-ideal `P`. -/
theorem ne_top_iff_not_mem_unit (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsRightTensorIdeal] : P ≠ ⊤ ↔ ¬ P (𝟙_ C) := (eq_top_iff_mem_unit P).not

/-- `⊤` is a two-sided tensor-ideal. -/
instance instIsTensorIdealTop : (⊤ : ObjectProperty C).IsTensorIdeal where
  toIsLeftTensorIdeal := { prop_tensor := fun _ _ _ _ ↦ trivial }
  toIsRightTensorIdeal := { prop_tensor := fun _ _ _ _ ↦ trivial }

/-- Binary intersection of left tensor-ideals is a left tensor-ideal. -/
instance instIsLeftTensorIdealInf (P Q : ObjectProperty C)
    [P.IsLeftTensorIdeal] [Q.IsLeftTensorIdeal] : (P ⊓ Q).IsLeftTensorIdeal where
  prop_tensor X _ _ hY := ⟨P.prop_tensor_left X hY.1, Q.prop_tensor_left X hY.2⟩

/-- Binary intersection of right tensor-ideals is a right tensor-ideal. -/
instance instIsRightTensorIdealInf (P Q : ObjectProperty C)
    [P.IsRightTensorIdeal] [Q.IsRightTensorIdeal] : (P ⊓ Q).IsRightTensorIdeal where
  prop_tensor _ Y hX _ := ⟨P.prop_tensor_right hX.1 Y, Q.prop_tensor_right hX.2 Y⟩

/-- Binary intersection of two-sided tensor-ideals is a two-sided tensor-ideal. -/
instance instIsTensorIdealInf (P Q : ObjectProperty C)
    [P.IsTensorIdeal] [Q.IsTensorIdeal] : (P ⊓ Q).IsTensorIdeal where

/-- Arbitrary intersection of left tensor-ideals is a left tensor-ideal. -/
instance instIsLeftTensorIdealIInf {ι : Sort*} (P : ι → ObjectProperty C)
    [∀ i, (P i).IsLeftTensorIdeal] : (⨅ i, P i).IsLeftTensorIdeal where
  prop_tensor X _ _ hY := by
    rw [iInf_apply, iInf_Prop_eq] at hY ⊢; exact fun i ↦ (P i).prop_tensor_left X (hY i)

/-- Arbitrary intersection of right tensor-ideals is a right tensor-ideal. -/
instance instIsRightTensorIdealIInf {ι : Sort*} (P : ι → ObjectProperty C)
    [∀ i, (P i).IsRightTensorIdeal] : (⨅ i, P i).IsRightTensorIdeal where
  prop_tensor _ Y hX _ := by
    rw [iInf_apply, iInf_Prop_eq] at hX ⊢; exact fun i ↦ (P i).prop_tensor_right (hX i) Y

/-- Arbitrary intersection of two-sided tensor-ideals is a two-sided tensor-ideal. -/
instance instIsTensorIdealIInf {ι : Sort*} (P : ι → ObjectProperty C)
    [∀ i, (P i).IsTensorIdeal] : (⨅ i, P i).IsTensorIdeal where
end MonoidalIdeals

section TriangulatedBiprod
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
/-- A retract-closed triangulated subcategory contains `X ⊞ Y` iff it contains both `X` and `Y`. -/
lemma prop_biprod_iff (P : ObjectProperty C) [P.IsTriangulated] [P.IsStableUnderRetracts]
    {X Y : C} [HasBinaryBiproduct X Y] : P (X ⊞ Y) ↔ P X ∧ P Y :=
  ⟨fun h ↦ ⟨IsStableUnderRetracts.of_biprod_left P h, IsStableUnderRetracts.of_biprod_right P h⟩,
    fun ⟨hX, hY⟩ ↦ P.ext_of_isTriangulatedClosed₂ (binaryBiproductTriangle X Y)
      (binaryBiproductTriangle_distinguished X Y) hX hY⟩
end TriangulatedBiprod

section ThickRadicalPrimeIdeals
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
/-- An object property `P` on `C` is a *thick tensor-ideal* if it is a triangulated subcategory,
closed under retracts, and a two-sided tensor-ideal. -/
class IsThickTensorIdeal (P : ObjectProperty C) : Prop extends
    P.IsTriangulated, P.IsStableUnderRetracts, P.IsTensorIdeal

/-- Characterization of `P.IsThickTensorIdeal` as a retract-closed triangulated two-sided
tensor-ideal. -/
@[simp, grind =] lemma isThickTensorIdeal_iff (P : ObjectProperty C) :
    P.IsThickTensorIdeal ↔ P.IsTriangulated ∧ P.IsStableUnderRetracts ∧ P.IsTensorIdeal :=
  ⟨fun h ↦ ⟨h.toIsTriangulated, h.toIsStableUnderRetracts, h.toIsTensorIdeal⟩,
    fun ⟨hT, hR, hI⟩ ↦
      { toIsTriangulated := hT, toIsStableUnderRetracts := hR, toIsTensorIdeal := hI }⟩

/-- A thick tensor-ideal `P` is *radical* if `P (TauCeti.tensorPow X m) → P X` for all `m ≥ 1`. -/
class IsRadicalTensorIdeal (P : ObjectProperty C) : Prop extends P.IsThickTensorIdeal where
  /-- Membership of a positive tensor power `X^{\otimes m}` (`m ≥ 1`) in `P` implies `P X`. -/
  of_tensorPow {X : C} {m : ℕ} (hm : 1 ≤ m) : P (TauCeti.tensorPow X m) → P X

/-- Characterization of `P.IsRadicalTensorIdeal` as a thick tensor-ideal reflecting positive tensor
powers. -/
@[simp, grind =] lemma isRadicalTensorIdeal_iff (P : ObjectProperty C) :
    P.IsRadicalTensorIdeal ↔
      P.IsThickTensorIdeal ∧ ∀ (X : C) (m : ℕ), 1 ≤ m → P (TauCeti.tensorPow X m) → P X :=
  ⟨fun h ↦ ⟨h.toIsThickTensorIdeal, fun _ _ hm hXm ↦ h.of_tensorPow hm hXm⟩,
    fun ⟨hT, hpow⟩ ↦ { toIsThickTensorIdeal := hT, of_tensorPow := fun hm hXm ↦ hpow _ _ hm hXm }⟩

/-- In a radical thick tensor-ideal `P`, `P (TauCeti.tensorPow X m)` with `1 ≤ m` implies `P X`. -/
lemma prop_of_tensorPow (P : ObjectProperty C) [P.IsRadicalTensorIdeal] {X : C} {m : ℕ}
    (hm : 1 ≤ m) (hXm : P (TauCeti.tensorPow X m)) : P X := IsRadicalTensorIdeal.of_tensorPow hm hXm

/-- In a radical thick tensor-ideal `P`, `P (TauCeti.tensorPow X m)` holds iff `P X` for `m ≥ 1`. -/
lemma tensorPow_mem_iff (P : ObjectProperty C) [P.IsRadicalTensorIdeal] (X : C) {m : ℕ}
    (hm : 1 ≤ m) : P (TauCeti.tensorPow X m) ↔ P X :=
  ⟨P.prop_of_tensorPow hm, fun hX ↦ by
    cases m with | zero => omega | succ k => exact P.prop_tensor_right hX (TauCeti.tensorPow X k)⟩

/-- A thick tensor-ideal `P` is *prime* if `∃ W : C, ¬ P W` and `P (X ⊗ Y) → P X ∨ P Y`. -/
class IsPrimeThickIdeal (P : ObjectProperty C) : Prop extends P.IsThickTensorIdeal where
  /-- Existence of an object outside `P` (properness). -/
  exists_not_mem : ∃ W : C, ¬ P W
  /-- Prime tensor-product property: `P (X ⊗ Y)` implies `P X` or `P Y`. -/
  mem_or_mem_of_tensor {X Y : C} : P (X ⊗ Y) → P X ∨ P Y

/-- Characterization of `P.IsPrimeThickIdeal` as a proper thick tensor-ideal satisfying the prime
tensor-product property. -/
@[simp, grind =] lemma isPrimeThickIdeal_iff (P : ObjectProperty C) :
    P.IsPrimeThickIdeal ↔
      P.IsThickTensorIdeal ∧ (∃ W : C, ¬ P W) ∧ ∀ (X Y : C), P (X ⊗ Y) → P X ∨ P Y :=
  ⟨fun h ↦ ⟨h.toIsThickTensorIdeal, h.exists_not_mem, fun _ _ hXY ↦ h.mem_or_mem_of_tensor hXY⟩,
    fun ⟨hT, hne, hpr⟩ ↦
      { toIsThickTensorIdeal := hT, exists_not_mem := hne, mem_or_mem_of_tensor := hpr _ _ }⟩

/-- A prime thick tensor-ideal `P` contains `X ⊗ Y` if and only if it contains `X` or `Y`. -/
lemma prop_tensor_iff_of_isPrimeThickIdeal (P : ObjectProperty C) [P.IsPrimeThickIdeal]
    (X Y : C) : P (X ⊗ Y) ↔ P X ∨ P Y :=
  ⟨IsPrimeThickIdeal.mem_or_mem_of_tensor,
    fun h ↦ h.elim (fun hX ↦ P.prop_tensor_right hX Y) (fun hY ↦ P.prop_tensor_left X hY)⟩

/-- Every prime thick tensor-ideal is proper (`P ≠ ⊤`). -/
lemma IsPrimeThickIdeal.ne_top (P : ObjectProperty C) [P.IsPrimeThickIdeal] : P ≠ ⊤ := by
  obtain ⟨W, hW⟩ := IsPrimeThickIdeal.exists_not_mem (P := P); exact fun h ↦ hW (h ▸ trivial)

/-- Every prime thick tensor-ideal omits the monoidal unit `𝟙_ C`. -/
lemma IsPrimeThickIdeal.not_mem_unit (P : ObjectProperty C) [P.IsPrimeThickIdeal] : ¬ P (𝟙_ C) :=
  (ne_top_iff_not_mem_unit P).mp (IsPrimeThickIdeal.ne_top P)

/-- `⊤` is a thick tensor-ideal. -/
instance instIsThickTensorIdealTop : (⊤ : ObjectProperty C).IsThickTensorIdeal where
  toIsTriangulated := { exists_zero := ⟨0, isZero_zero C, trivial⟩
                        isStableUnderShiftBy := fun _ ↦ { le_shift := fun _ _ ↦ trivial }
                        toIsTriangulatedClosed₂ := .mk' fun _ _ _ _ ↦ trivial }

/-- `⊤` is a radical thick tensor-ideal. -/
instance instIsRadicalTensorIdealTop : (⊤ : ObjectProperty C).IsRadicalTensorIdeal where
  of_tensorPow _ _ := trivial

/-- `IsZero` in a tensor-pretriangulated category is a thick tensor-ideal. -/
instance instIsThickTensorIdealIsZero
    [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorRight X).CommShift ℤ]
    [IsTensorPretriangulated C] : ObjectProperty.IsThickTensorIdeal (IsZero (C := C)) where
  toIsLeftTensorIdeal := { prop_tensor := fun X _ _ hY ↦ isZero_tensorLeft X hY }
  toIsRightTensorIdeal := { prop_tensor := fun _ Y hX _ ↦ isZero_tensorRight hX Y }

/-- Binary intersection of thick tensor-ideals is a thick tensor-ideal. -/
instance instIsThickTensorIdealInf (P Q : ObjectProperty C)
    [P.IsThickTensorIdeal] [Q.IsThickTensorIdeal] : (P ⊓ Q).IsThickTensorIdeal where
  toIsStableUnderRetracts :=
    { of_retract := fun r h ↦ ⟨P.prop_of_retract r h.1, Q.prop_of_retract r h.2⟩ }

/-- Arbitrary intersection of thick tensor-ideals is a thick tensor-ideal. -/
instance instIsThickTensorIdealIInf {ι : Sort*} (P : ι → ObjectProperty C)
    [∀ i, (P i).IsThickTensorIdeal] : (⨅ i, P i).IsThickTensorIdeal where
  toIsTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, by
        rw [iInf_apply, iInf_Prop_eq]; exact fun i ↦ (P i).prop_zero⟩
      isStableUnderShiftBy := fun n ↦
        { le_shift := fun X hX ↦ by
            rw [prop_shift_iff]; rw [iInf_apply, iInf_Prop_eq] at hX ⊢
            exact fun i ↦ (P i).le_shift n X (hX i) }
      toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
        rw [iInf_apply, iInf_Prop_eq] at h₁ h₃ ⊢
        exact fun i ↦ (P i).ext_of_isTriangulatedClosed₂ T hT (h₁ i) (h₃ i) }

/-- Binary intersection of radical thick tensor-ideals is radical. -/
instance instIsRadicalTensorIdealInf (P Q : ObjectProperty C)
    [P.IsRadicalTensorIdeal] [Q.IsRadicalTensorIdeal] : (P ⊓ Q).IsRadicalTensorIdeal where
  of_tensorPow hm h := ⟨P.prop_of_tensorPow hm h.1, Q.prop_of_tensorPow hm h.2⟩

/-- Arbitrary intersection of radical thick tensor-ideals is radical. -/
instance instIsRadicalTensorIdealIInf {ι : Sort*} (P : ι → ObjectProperty C)
    [∀ i, (P i).IsRadicalTensorIdeal] : (⨅ i, P i).IsRadicalTensorIdeal where
  of_tensorPow hm h := by
    rw [iInf_apply, iInf_Prop_eq] at h ⊢; exact fun i ↦ (P i).prop_of_tensorPow hm (h i)
namespace IsPrimeThickIdeal
/-- **Radicality of prime thick tensor-ideals**: every prime thick tensor-ideal is radical. -/
instance isRadicalTensorIdeal (P : ObjectProperty C) [P.IsPrimeThickIdeal] :
    P.IsRadicalTensorIdeal where
  of_tensorPow {_ m} hm hXm := by
    induction m with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact P.prop_of_iso (ρ_ _) hXm
      | succ l =>
        exact (IsPrimeThickIdeal.mem_or_mem_of_tensor (P := P) hXm).elim id (ih (Nat.succ_pos l))
end IsPrimeThickIdeal
/-- **Square characterization of radical thick tensor-ideals**: `P` is radical iff
`∀ X : C, P (X ⊗ X) → P X`. -/
theorem isRadicalTensorIdeal_iff_tensor_self (P : ObjectProperty C) [P.IsThickTensorIdeal] :
    P.IsRadicalTensorIdeal ↔ ∀ X : C, P (X ⊗ X) → P X := by
  refine ⟨fun _ X hXX ↦ P.prop_of_tensorPow (by decide : 1 ≤ 2)
    (P.prop_of_iso (whiskerLeftIso X (ρ_ X)).symm hXX), fun hsq ↦ { of_tensorPow := ?_ }⟩
  have hpow2 : ∀ (r : ℕ) (X : C), P (TauCeti.tensorPow X (2 ^ r)) → P X := fun r ↦ by
    induction r with
    | zero => exact fun X hX ↦ P.prop_of_iso (ρ_ X) hX
    | succ r ih =>
      intro X hX
      have heq : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_two]
      exact ih X (hsq _ (P.prop_of_iso ((TauCeti.tensorPowAddIso X (2 ^ r) (2 ^ r) ≪≫
        eqToIso (congrArg (TauCeti.tensorPow X) heq)).symm) hX))
  intro X m _ hXm
  have hle : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  exact hpow2 m X (P.prop_of_iso (TauCeti.tensorPowAddIso X (2 ^ m - m) m ≪≫
    eqToIso (congrArg (TauCeti.tensorPow X) (Nat.add_sub_of_le hle)))
    (P.prop_tensor_left (TauCeti.tensorPow X (2 ^ m - m)) hXm))
end ThickRadicalPrimeIdeals

section InverseImage
variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
private noncomputable def mapTensorPowIso (F : C ⥤ D) [F.Monoidal] (X : C) :
    ∀ m : ℕ, F.obj (TauCeti.tensorPow X m) ≅ TauCeti.tensorPow (F.obj X) m
  | 0 => (Functor.Monoidal.εIso F).symm
  | m + 1 => (Functor.Monoidal.μIso F X (TauCeti.tensorPow X m)).symm ≪≫
      whiskerLeftIso (F.obj X) (mapTensorPowIso F X m)

/-- Strong monoidal pullback preserves left tensor-ideals. -/
instance instIsLeftTensorIdealInverseImage (R : ObjectProperty D) [R.IsClosedUnderIsomorphisms]
    [R.IsLeftTensorIdeal] (F : C ⥤ D) [F.Monoidal] : (R.inverseImage F).IsLeftTensorIdeal where
  prop_tensor X Y _ hY :=
    R.prop_of_iso (Functor.Monoidal.μIso F X Y) (R.prop_tensor_left (F.obj X) hY)

/-- Strong monoidal pullback preserves right tensor-ideals. -/
instance instIsRightTensorIdealInverseImage (R : ObjectProperty D) [R.IsClosedUnderIsomorphisms]
    [R.IsRightTensorIdeal] (F : C ⥤ D) [F.Monoidal] : (R.inverseImage F).IsRightTensorIdeal where
  prop_tensor X Y hX _ :=
    R.prop_of_iso (Functor.Monoidal.μIso F X Y) (R.prop_tensor_right hX (F.obj Y))

/-- Strong monoidal pullback preserves two-sided tensor-ideals. -/
instance instIsTensorIdealInverseImage (R : ObjectProperty D) [R.IsClosedUnderIsomorphisms]
    [R.IsTensorIdeal] (F : C ⥤ D) [F.Monoidal] : (R.inverseImage F).IsTensorIdeal where

/-- Strong monoidal triangulated pullback preserves thick tensor-ideals. -/
instance instIsThickTensorIdealInverseImage (R : ObjectProperty D) [R.IsThickTensorIdeal]
    (F : C ⥤ D) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated] :
    (R.inverseImage F).IsThickTensorIdeal where

/-- Strong monoidal triangulated pullback preserves radical thick tensor-ideals. -/
instance instIsRadicalTensorIdealInverseImage (R : ObjectProperty D) [R.IsRadicalTensorIdeal]
    (F : C ⥤ D) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated] :
    (R.inverseImage F).IsRadicalTensorIdeal where
  of_tensorPow {X m} hm hXm := R.prop_of_tensorPow hm (R.prop_of_iso (mapTensorPowIso F X m) hXm)

/-- Strong monoidal triangulated pullback preserves prime thick tensor-ideals. -/
instance instIsPrimeThickIdealInverseImage (R : ObjectProperty D) [R.IsPrimeThickIdeal]
    (F : C ⥤ D) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated] :
    (R.inverseImage F).IsPrimeThickIdeal where
  exists_not_mem := ⟨𝟙_ C, fun h1 ↦
    IsPrimeThickIdeal.not_mem_unit R (R.prop_of_iso (Functor.Monoidal.εIso F).symm h1)⟩
  mem_or_mem_of_tensor {X Y} hXY :=
    IsPrimeThickIdeal.mem_or_mem_of_tensor (P := R)
      (R.prop_of_iso (Functor.Monoidal.μIso F X Y).symm hXY)
end InverseImage

section ProductPrimeIdeals
variable {C₁ : Type u₁} [Category.{v₁} C₁] [HasZeroObject C₁] [Preadditive C₁] [HasShift C₁ ℤ]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁] [MonoidalCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [HasZeroObject C₂] [Preadditive C₂] [HasShift C₂ ℤ]
  [∀ n : ℤ, (shiftFunctor C₂ n).Additive] [Pretriangulated C₂] [MonoidalCategory C₂]
/-- Coordinate preimage `P₁.inverseImage (Prod.fst C₁ C₂)` of a prime thick tensor-ideal is
prime. -/
lemma isPrimeThickIdeal_inverseImage_fst (P₁ : ObjectProperty C₁) [P₁.IsPrimeThickIdeal] :
    (P₁.inverseImage (CategoryTheory.Prod.fst C₁ C₂)).IsPrimeThickIdeal := inferInstance

/-- Coordinate preimage `P₂.inverseImage (Prod.snd C₁ C₂)` of a prime thick tensor-ideal is
prime. -/
lemma isPrimeThickIdeal_inverseImage_snd (P₂ : ObjectProperty C₂) [P₂.IsPrimeThickIdeal] :
    (P₂.inverseImage (CategoryTheory.Prod.snd C₁ C₂)).IsPrimeThickIdeal := inferInstance

/-- Coordinate pullbacks of prime thick tensor-ideals along `Prod.fst` and `Prod.snd` are
distinct. -/
theorem inverseImage_fst_ne_inverseImage_snd (P₁ : ObjectProperty C₁) [P₁.IsPrimeThickIdeal]
    (P₂ : ObjectProperty C₂) [P₂.IsPrimeThickIdeal] :
    P₁.inverseImage (CategoryTheory.Prod.fst C₁ C₂) ≠
      P₂.inverseImage (CategoryTheory.Prod.snd C₁ C₂) := by
  intro h
  have h₁ : (P₁.inverseImage (CategoryTheory.Prod.fst C₁ C₂)) ((0 : C₁), 𝟙_ C₂) := P₁.prop_zero
  have h₂ : (P₂.inverseImage (CategoryTheory.Prod.snd C₁ C₂)) ((0 : C₁), 𝟙_ C₂) := h ▸ h₁
  exact IsPrimeThickIdeal.not_mem_unit P₂ h₂
end ProductPrimeIdeals
end ObjectProperty

/-! ### 3. Balmer Spectrum, Balmer Support, Specialization Order, and Functoriality -/

section BalmerSpectrum
variable (C : Type u) [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
/-- The *Balmer spectrum* $\mathrm{Spc}(C)$ of all prime thick tensor-ideals of `C`. -/
@[ext] structure BalmerSpectrum where
  /-- The underlying object property on `C`. -/
  carrier : ObjectProperty C
  /-- Proof that `carrier` is a prime thick tensor-ideal of `C`. -/
  isPrimeThickIdeal : carrier.IsPrimeThickIdeal := by infer_instance
attribute [instance] BalmerSpectrum.isPrimeThickIdeal
variable {C}
/-- The *Balmer support* $\mathrm{supp}(X) = \{\mathcal{P} \in \mathrm{Spc}(C) \mid X \notin
\mathcal{P}\}$ of `X : C`. -/
def balmerSupport (X : C) : Set (BalmerSpectrum C) := {P | ¬ P.carrier X}

/-- Definitional unfolding of `balmerSupport X`. -/
lemma balmerSupport_def (X : C) : balmerSupport X = {P : BalmerSpectrum C | ¬ P.carrier X} := rfl

/-- Membership criterion for `balmerSupport X`: `P ∈ balmerSupport X ↔ ¬ P.carrier X`. -/
@[simp, grind =] lemma mem_balmerSupport_iff (P : BalmerSpectrum C) (X : C) :
    P ∈ balmerSupport X ↔ ¬ P.carrier X := Iff.rfl

/-- The *open complement* $U(X) = \{\mathcal{P} \in \mathrm{Spc}(C) \mid X \in \mathcal{P}\}$ of
`balmerSupport X`. -/
def balmerOpen (X : C) : Set (BalmerSpectrum C) := {P | P.carrier X}

/-- Definitional unfolding of `balmerOpen X`. -/
lemma balmerOpen_def (X : C) : balmerOpen X = {P : BalmerSpectrum C | P.carrier X} := rfl

/-- Membership criterion for `balmerOpen X`: `P ∈ balmerOpen X ↔ P.carrier X`. -/
@[simp, grind =] lemma mem_balmerOpen_iff (P : BalmerSpectrum C) (X : C) :
    P ∈ balmerOpen X ↔ P.carrier X := Iff.rfl

/-- `balmerOpen X` is the set complement of `balmerSupport X` in `BalmerSpectrum C`. -/
lemma balmerOpen_eq_compl_balmerSupport (X : C) : balmerOpen X = (balmerSupport X)ᶜ := by
  ext P; simp

/-- `balmerSupport X` is the set complement of `balmerOpen X` in `BalmerSpectrum C`. -/
lemma balmerSupport_eq_compl_balmerOpen (X : C) : balmerSupport X = (balmerOpen X)ᶜ := by
  ext P; simp
namespace BalmerSpectrum
/-- The *Balmer topology* on `BalmerSpectrum C`, generated by `{balmerOpen X | X : C}`. -/
instance instTopologicalSpace : TopologicalSpace (BalmerSpectrum C) :=
  TopologicalSpace.generateFrom {U | ∃ X : C, U = balmerOpen X}
end BalmerSpectrum
/-- Every `balmerOpen X` is open in `BalmerSpectrum C`. -/
theorem isOpen_balmerOpen (X : C) : IsOpen (balmerOpen X) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨X, rfl⟩

/-- Every `balmerSupport X` is closed in `BalmerSpectrum C`. -/
theorem isClosed_balmerSupport (X : C) : IsClosed (balmerSupport X) := by
  rw [balmerSupport_eq_compl_balmerOpen]; exact (isOpen_balmerOpen X).isClosed_compl

/-- Every zero object has empty Balmer support. -/
theorem balmerSupport_of_isZero {X : C} (hX : IsZero X) :
    balmerSupport X = (∅ : Set (BalmerSpectrum C)) := by
  ext P; simpa using P.carrier.prop_of_isZero hX

/-- `0 : C` has empty Balmer support. -/
@[simp, grind =] theorem balmerSupport_zero : balmerSupport (0 : C) = ∅ :=
  balmerSupport_of_isZero (isZero_zero C)

/-- `𝟙_ C` has full Balmer support `Set.univ`. -/
@[simp, grind =] theorem balmerSupport_unit : balmerSupport (𝟙_ C) = Set.univ := by
  ext P; simpa using ObjectProperty.IsPrimeThickIdeal.not_mem_unit P.carrier

/-- Isomorphic objects have identical Balmer supports. -/
theorem balmerSupport_iso {X Y : C} (e : X ≅ Y) : balmerSupport X = balmerSupport Y := by
  ext P; exact not_congr (P.carrier.prop_iff_of_iso e)

/-- Shifting by `k : ℤ` preserves Balmer support. -/
@[simp, grind =] theorem balmerSupport_shift (X : C) (k : ℤ) :
    balmerSupport (X⟦k⟧) = balmerSupport X := by
  ext P; exact not_congr (P.carrier.prop_shift_iff_of_isStableUnderShift X k)

/-- `balmerSupport (X ⊞ Y) = balmerSupport X ∪ balmerSupport Y`. -/
@[simp, grind =] theorem balmerSupport_biprod (X Y : C) [HasBinaryBiproduct X Y] :
    balmerSupport (X ⊞ Y) = balmerSupport X ∪ balmerSupport Y := by
  ext P; simp only [mem_balmerSupport_iff, Set.mem_union, P.carrier.prop_biprod_iff, not_and_or]

/-- In any distinguished triangle `T`, `balmerSupport T.obj₂ ⊆ balmerSupport T.obj₁ ∪
balmerSupport T.obj₃`. -/
theorem balmerSupport_distTriang_subset (T : Triangle C) (hT : T ∈ distTriang C) :
    balmerSupport T.obj₂ ⊆ balmerSupport T.obj₁ ∪ balmerSupport T.obj₃ := by
  intro P hP; rw [Set.mem_union, mem_balmerSupport_iff, mem_balmerSupport_iff]
  by_contra! h; exact hP (P.carrier.ext_of_isTriangulatedClosed₂ T hT h.1 h.2)

/-- `balmerSupport (X ⊗ Y) = balmerSupport X ∩ balmerSupport Y`. -/
@[simp, grind =] theorem balmerSupport_tensor (X Y : C) :
    balmerSupport (X ⊗ Y) = balmerSupport X ∩ balmerSupport Y := by
  ext P; simp only [mem_balmerSupport_iff, Set.mem_inter_iff,
    P.carrier.prop_tensor_iff_of_isPrimeThickIdeal, not_or]

/-- For every `m ≥ 1`, `balmerSupport (TauCeti.tensorPow X m) = balmerSupport X`. -/
theorem balmerSupport_tensorPow (X : C) {m : ℕ} (hm : 1 ≤ m) :
    balmerSupport (TauCeti.tensorPow X m) = balmerSupport X := by
  ext P; exact not_congr (P.carrier.tensorPow_mem_iff X hm)

/-- Every zero object has full open complement `Set.univ` in `BalmerSpectrum C`. -/
theorem balmerOpen_of_isZero {X : C} (hX : IsZero X) :
    balmerOpen X = (Set.univ : Set (BalmerSpectrum C)) := by
  rw [balmerOpen_eq_compl_balmerSupport, balmerSupport_of_isZero hX, Set.compl_empty]

/-- `balmerOpen (0 : C) = Set.univ`. -/
@[simp, grind =] theorem balmerOpen_zero : balmerOpen (0 : C) = Set.univ :=
  balmerOpen_of_isZero (isZero_zero C)

/-- `balmerOpen (𝟙_ C) = ∅`. -/
@[simp, grind =] theorem balmerOpen_unit : balmerOpen (𝟙_ C) = ∅ := by
  rw [balmerOpen_eq_compl_balmerSupport, balmerSupport_unit, Set.compl_univ]

/-- Isomorphic objects have equal `balmerOpen` sets. -/
theorem balmerOpen_iso {X Y : C} (e : X ≅ Y) : balmerOpen X = balmerOpen Y := by
  rw [balmerOpen_eq_compl_balmerSupport, balmerOpen_eq_compl_balmerSupport, balmerSupport_iso e]

/-- `balmerOpen (X⟦k⟧) = balmerOpen X`. -/
@[simp, grind =] theorem balmerOpen_shift (X : C) (k : ℤ) : balmerOpen (X⟦k⟧) = balmerOpen X := by
  rw [balmerOpen_eq_compl_balmerSupport, balmerOpen_eq_compl_balmerSupport, balmerSupport_shift]

/-- `balmerOpen (X ⊗ Y) = balmerOpen X ∪ balmerOpen Y`. -/
@[simp, grind =] theorem balmerOpen_tensor (X Y : C) :
    balmerOpen (X ⊗ Y) = balmerOpen X ∪ balmerOpen Y := by
  rw [balmerOpen_eq_compl_balmerSupport, balmerSupport_tensor, Set.compl_inter,
    ← balmerOpen_eq_compl_balmerSupport, ← balmerOpen_eq_compl_balmerSupport]

/-- `balmerOpen (X ⊞ Y) = balmerOpen X ∩ balmerOpen Y`. -/
@[simp, grind =] theorem balmerOpen_biprod (X Y : C) [HasBinaryBiproduct X Y] :
    balmerOpen (X ⊞ Y) = balmerOpen X ∩ balmerOpen Y := by
  rw [balmerOpen_eq_compl_balmerSupport, balmerSupport_biprod, Set.compl_union,
    ← balmerOpen_eq_compl_balmerSupport, ← balmerOpen_eq_compl_balmerSupport]

namespace BalmerSpectrum
/-- When `C` has binary biproducts, `{U | ∃ X : C, U = balmerOpen X}` forms a topological basis for
`BalmerSpectrum C`. -/
theorem isTopologicalBasis_balmerOpen [HasBinaryBiproducts C] :
    TopologicalSpace.IsTopologicalBasis {U : Set (BalmerSpectrum C) | ∃ X : C, U = balmerOpen X} :=
  { exists_subset_inter := fun _ ⟨X₁, h₁⟩ _ ⟨X₂, h₂⟩ _ hP ↦
      ⟨balmerOpen (X₁ ⊞ X₂), ⟨X₁ ⊞ X₂, rfl⟩,
        (balmerOpen_biprod X₁ X₂).symm ▸ (h₁ ▸ h₂ ▸ hP),
        h₁ ▸ h₂ ▸ (balmerOpen_biprod X₁ X₂).subset⟩
    sUnion_eq := Set.eq_univ_of_forall fun _ ↦ ⟨balmerOpen (0 : C), ⟨0, rfl⟩, by simp⟩
    eq_generateFrom := rfl }

/-- **Specialization order on the Balmer spectrum**: `Q ∈ closure {P} ↔ Q.carrier ≤ P.carrier`. -/
theorem mem_closure_singleton_iff (P Q : BalmerSpectrum C) :
    Q ∈ closure ({P} : Set (BalmerSpectrum C)) ↔ Q.carrier ≤ P.carrier := by
  rw [mem_closure_iff]
  refine ⟨fun h X hQX ↦ ?_, fun hle V hV hQV ↦ ?_⟩
  · obtain ⟨R, hRU, hRP⟩ := h (balmerOpen X) (isOpen_balmerOpen X) hQX
    exact Set.mem_singleton_iff.mp hRP ▸ hRU
  · induction hV with
    | basic S hS => obtain ⟨X, rfl⟩ := hS; exact ⟨P, hle X hQV, rfl⟩
    | univ => exact ⟨P, trivial, rfl⟩
    | inter _ _ _ _ ihS ihT =>
      obtain ⟨x, hxS, hxP⟩ := ihS hQV.1; obtain ⟨y, hyT, hyP⟩ := ihT hQV.2
      exact ⟨P, ⟨Set.mem_singleton_iff.mp hxP ▸ hxS, Set.mem_singleton_iff.mp hyP ▸ hyT⟩, rfl⟩
    | sUnion _ _ ih =>
      obtain ⟨S, hS𝒜, hqS⟩ := hQV; obtain ⟨x, hpS, hxP⟩ := ih S hS𝒜 hqS
      exact ⟨x, ⟨S, hS𝒜, hpS⟩, hxP⟩

/-- `BalmerSpectrum C` satisfies the $T_0$ separation axiom (Kolmogorov space). -/
instance instT0Space : T0Space (BalmerSpectrum C) := by
  rw [t0Space_iff_or_notMem_closure]
  intro P Q hPQ; by_contra! h; rw [mem_closure_singleton_iff, mem_closure_singleton_iff] at h
  exact hPQ (BalmerSpectrum.ext (le_antisymm h.1 h.2))

section Functoriality
variable {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [HasZeroObject E] [Preadditive E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] [MonoidalCategory E]
/-- Contravariant functoriality $\mathrm{Spc}(F) : \mathrm{Spc}(D) \to \mathrm{Spc}(C)$ induced by
a strong monoidal triangulated functor `F : C ⥤ D`. -/
def comap (F : C ⥤ D) [Functor.Monoidal F] [Functor.CommShift F ℤ] [Functor.IsTriangulated F] :
    C(BalmerSpectrum D, BalmerSpectrum C) where
  toFun Q := ⟨Q.carrier.inverseImage F, inferInstance⟩
  continuous_toFun := continuous_generateFrom_iff.mpr fun _ ⟨X, hX⟩ ↦
    hX ▸ isOpen_balmerOpen (F.obj X)

/-- Definitional unfolding of `BalmerSpectrum.comap F`. -/
lemma comap_def (F : C ⥤ D) [Functor.Monoidal F] [Functor.CommShift F ℤ]
    [Functor.IsTriangulated F] :
    comap F = ⟨fun Q ↦ ⟨Q.carrier.inverseImage F, inferInstance⟩, (comap F).continuous_toFun⟩ :=
  rfl

/-- The underlying ideal of `comap F Q` is the inverse image `Q.carrier.inverseImage F`. -/
@[simp, grind =] lemma comap_apply (F : C ⥤ D) [Functor.Monoidal F] [Functor.CommShift F ℤ]
    [Functor.IsTriangulated F] (Q : BalmerSpectrum D) :
    (comap F Q).carrier = Q.carrier.inverseImage F := rfl

/-- Pointwise membership in `(comap F Q).carrier` is membership of `F.obj X` in `Q.carrier`. -/
@[simp, grind =] lemma comap_carrier_apply (F : C ⥤ D) [Functor.Monoidal F] [Functor.CommShift F ℤ]
    [Functor.IsTriangulated F] (Q : BalmerSpectrum D) (X : C) :
    (comap F Q).carrier X ↔ Q.carrier (F.obj X) := Iff.rfl

/-- `comap F ⁻¹' balmerSupport X = balmerSupport (F.obj X)`. -/
@[simp, grind =] theorem preimage_balmerSupport (F : C ⥤ D) [Functor.Monoidal F]
    [Functor.CommShift F ℤ] [Functor.IsTriangulated F] (X : C) :
    comap F ⁻¹' balmerSupport X = balmerSupport (F.obj X) := rfl

/-- `comap F ⁻¹' balmerOpen X = balmerOpen (F.obj X)`. -/
@[simp, grind =] theorem preimage_balmerOpen (F : C ⥤ D) [Functor.Monoidal F]
    [Functor.CommShift F ℤ] [Functor.IsTriangulated F] (X : C) :
    comap F ⁻¹' balmerOpen X = balmerOpen (F.obj X) := rfl

/-- `BalmerSpectrum.comap` sends `𝟭 C` to `ContinuousMap.id (BalmerSpectrum C)`. -/
@[simp, grind =] theorem comap_id : comap (𝟭 C) = ContinuousMap.id (BalmerSpectrum C) := by
  ext P X; rfl

/-- `BalmerSpectrum.comap` reverses functor composition. -/
@[simp, grind =] theorem comap_comp (F : C ⥤ D) [Functor.Monoidal F] [Functor.CommShift F ℤ]
    [Functor.IsTriangulated F] (G : D ⥤ E) [Functor.Monoidal G] [Functor.CommShift G ℤ]
    [Functor.IsTriangulated G] : comap (F ⋙ G) = (comap F).comp (comap G) := by ext R X; rfl
end Functoriality
end BalmerSpectrum
end BalmerSpectrum

/-! ### 4. Descending Filtrations and Chromatic Type -/

section ChromaticType
variable {C : Type u} [Category.{v} C]
/-- An object `X : C` has *chromatic type `n`* relative to `ℱ : ℕ → ObjectProperty C` if
`ℱ n X ∧ ¬ ℱ (n + 1) X`. -/
def IsChromaticType (ℱ : ℕ → ObjectProperty C) (n : ℕ) (X : C) : Prop := ℱ n X ∧ ¬ ℱ (n + 1) X

/-- Definitional unfolding of `IsChromaticType ℱ n X`. -/
lemma isChromaticType_def (ℱ : ℕ → ObjectProperty C) (n : ℕ) (X : C) :
    IsChromaticType ℱ n X = (ℱ n X ∧ ¬ ℱ (n + 1) X) := rfl

/-- Characterization of `IsChromaticType ℱ n X` as `ℱ n X ∧ ¬ ℱ (n + 1) X`. -/
@[grind =] lemma isChromaticType_iff (ℱ : ℕ → ObjectProperty C) (n : ℕ) (X : C) :
    IsChromaticType ℱ n X ↔ ℱ n X ∧ ¬ ℱ (n + 1) X := Iff.rfl

/-- **Uniqueness of chromatic type** along an antitone filtration `ℱ`. -/
theorem IsChromaticType.eq {ℱ : ℕ → ObjectProperty C} (hℱ : Antitone ℱ) {m n : ℕ} {X : C}
    (hm : IsChromaticType ℱ m X) (hn : IsChromaticType ℱ n X) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd (hℱ (Nat.succ_le_of_lt hlt) X hn.1) hm.2
  · rfl
  · exact absurd (hℱ (Nat.succ_le_of_lt hgt) X hm.1) hn.2

/-- Chromatic type transfers along isomorphisms when each filtration stage is isomorphism-closed. -/
lemma IsChromaticType.of_iso {ℱ : ℕ → ObjectProperty C}
    [∀ n, (ℱ n).IsClosedUnderIsomorphisms] {n : ℕ} {X Y : C} (e : X ≅ Y)
    (hX : IsChromaticType ℱ n X) : IsChromaticType ℱ n Y :=
  ⟨(ℱ n).prop_of_iso e hX.1, fun hY ↦ hX.2 ((ℱ (n + 1)).prop_of_iso e.symm hY)⟩

/-- Isomorphic objects have the same chromatic type when each stage is isomorphism-closed. -/
theorem isChromaticType_iff_of_iso {ℱ : ℕ → ObjectProperty C}
    [∀ n, (ℱ n).IsClosedUnderIsomorphisms] (n : ℕ) {X Y : C} (e : X ≅ Y) :
    IsChromaticType ℱ n X ↔ IsChromaticType ℱ n Y :=
  ⟨IsChromaticType.of_iso e, IsChromaticType.of_iso e.symm⟩

/-- Chromatic type is invariant under all `ℤ`-shifts when each stage is shift-stable and
isomorphism-closed. -/
@[simp, grind =] theorem isChromaticType_shift_iff [HasShift C ℤ] (ℱ : ℕ → ObjectProperty C)
    [∀ n, (ℱ n).IsStableUnderShift ℤ] [∀ n, (ℱ n).IsClosedUnderIsomorphisms]
    (n : ℕ) (X : C) (k : ℤ) : IsChromaticType ℱ n (X⟦k⟧) ↔ IsChromaticType ℱ n X := by
  simp only [isChromaticType_iff, ObjectProperty.prop_shift_iff_of_isStableUnderShift]

/-- No object in `⨅ k, ℱ k` has finite chromatic type. -/
theorem not_isChromaticType_of_mem_iInf {ℱ : ℕ → ObjectProperty C} {X : C}
    (hX : (⨅ k, ℱ k) X) (n : ℕ) : ¬ IsChromaticType ℱ n X := by
  rw [iInf_apply, iInf_Prop_eq] at hX; exact fun h ↦ h.2 (hX (n + 1))

/-- `0 : C` never has finite chromatic type when each stage contains zero and is
isomorphism-closed. -/
@[simp] theorem not_isChromaticType_zero [HasZeroObject C] (ℱ : ℕ → ObjectProperty C)
    [∀ n, (ℱ n).ContainsZero] [∀ n, (ℱ n).IsClosedUnderIsomorphisms] (n : ℕ) :
    ¬ IsChromaticType ℱ n (0 : C) := fun h ↦ h.2 (ℱ (n + 1)).prop_zero

/-- Left tensor absorption into stage `n`: if `Y ∈ ℱ n` for a left tensor-ideal `ℱ n`, then
`X ⊗ Y ∈ ℱ n`. -/
lemma mem_of_isChromaticType_tensor_left [MonoidalCategory C] {ℱ : ℕ → ObjectProperty C}
    {n : ℕ} [(ℱ n).IsLeftTensorIdeal] (X : C) {Y : C} (hY : ℱ n Y) :
    ℱ n (X ⊗ Y) := (ℱ n).prop_tensor_left X hY

/-- **Tensor absorption of chromatic type**: along an antitone filtration `ℱ` of left
tensor-ideals, if `Y ∈ ℱ n`, then `X ⊗ Y` cannot have chromatic type `k` for any `k < n`. -/
theorem not_isChromaticType_tensor_of_lt [MonoidalCategory C] {ℱ : ℕ → ObjectProperty C}
    (hℱ : Antitone ℱ) {n k : ℕ} [(ℱ n).IsLeftTensorIdeal] (X : C) {Y : C} (hY : ℱ n Y)
    (hk : k < n) : ¬ IsChromaticType ℱ k (X ⊗ Y) :=
  fun hkXY ↦ hkXY.2 (hℱ (Nat.succ_le_of_lt hk) _ ((ℱ n).prop_tensor_left X hY))

/-- **Extension bound on chromatic type**: in a distinguished triangle `T` with
`T.obj₁, T.obj₃ ∈ ℱ (n + 1)`, `T.obj₂` cannot have chromatic type `k` for any `k ≤ n`. -/
theorem not_isChromaticType_of_distTriang [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ d : ℤ, (shiftFunctor C d).Additive] [Pretriangulated C]
    {ℱ : ℕ → ObjectProperty C} (hℱ : Antitone ℱ)
    [∀ d, (ℱ d).IsClosedUnderIsomorphisms] [∀ d, (ℱ d).IsTriangulated]
    (T : Triangle C) (hT : T ∈ distTriang C) {n k : ℕ}
    (h₁ : ℱ (n + 1) T.obj₁) (h₃ : ℱ (n + 1) T.obj₃) (hk : k ≤ n) :
    ¬ IsChromaticType ℱ k T.obj₂ :=
  fun hkY ↦ hkY.2 (hℱ (Nat.succ_le_succ hk) _
    ((ℱ (n + 1)).ext_of_isTriangulatedClosed₂ T hT h₁ h₃))
end ChromaticType

/-! ### 5. Field Periodic Vector Spaces and Concrete Non-Vacuity Witnesses -/

section FieldPrimeCriterion
namespace ObjectProperty
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
/-- In a tensor-pretriangulated category `C` with `¬ IsZero (𝟙_ C)` where every nonzero object
admits a `ℤ`-shift `(𝟙_ C)⟦d⟧` of the monoidal unit as a retract, `IsZero` is prime. -/
theorem isPrimeThickIdeal_isZero_of_retract_shift_unit
    [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorRight X).CommShift ℤ]
    [IsTensorPretriangulated C] (hunit : ¬ IsZero (𝟙_ C))
    (hret : ∀ X : C, ¬ IsZero X → ∃ d : ℤ, Nonempty (Retract ((𝟙_ C)⟦d⟧) X)) :
    ObjectProperty.IsPrimeThickIdeal (IsZero (C := C)) where
  exists_not_mem := ⟨𝟙_ C, hunit⟩
  mem_or_mem_of_tensor {X Y} hXY := by
    by_contra! h; obtain ⟨d₁, ⟨r₁⟩⟩ := hret X h.1; obtain ⟨d₂, ⟨r₂⟩⟩ := hret Y h.2
    have rXY : Retract (((𝟙_ C)⟦d₁⟧) ⊗ ((𝟙_ C)⟦d₂⟧)) (X ⊗ Y) :=
      { i := r₁.i ⊗ₘ r₂.i, r := r₁.r ⊗ₘ r₂.r
        retract := by rw [tensorHom_comp_tensorHom, r₁.retract, r₂.retract, id_tensorHom_id] }
    have hz := ObjectProperty.prop_of_retract (IsZero (C := C)) rXY hXY
    have e₁ := ((tensorRight ((𝟙_ C)⟦d₂⟧)).commShiftIso d₁).app (𝟙_ C)
    have hz1 := (ObjectProperty.prop_shift_iff_of_isStableUnderShift (IsZero (C := C)) _ d₁).mp
      (hz.of_iso e₁.symm)
    exact hunit ((ObjectProperty.prop_shift_iff_of_isStableUnderShift (IsZero (C := C)) (𝟙_ C)
      d₂).mp (hz1.of_iso (λ_ ((𝟙_ C)⟦d₂⟧)).symm))

/-- Under the same retract-of-shifted-unit hypothesis, `IsZero` is the unique prime thick
tensor-ideal of `C`. -/
theorem eq_isZero_of_isPrimeThickIdeal_of_retract_shift_unit
    (hret : ∀ X : C, ¬ IsZero X → ∃ d : ℤ, Nonempty (Retract ((𝟙_ C)⟦d⟧) X))
    (P : ObjectProperty C) [P.IsPrimeThickIdeal] : P = IsZero (C := C) := by
  ext X; refine ⟨fun hPX ↦ ?_, fun h0 ↦ P.prop_of_isZero h0⟩
  by_contra hX; obtain ⟨d, ⟨r⟩⟩ := hret X hX
  exact IsPrimeThickIdeal.not_mem_unit P
    ((P.prop_shift_iff_of_isStableUnderShift (𝟙_ C) d).mp (P.prop_of_retract r hPX))
end ObjectProperty
end FieldPrimeCriterion

section PeriodicVectorCat
open HomologicalComplex TauCeti.PeriodicComplex
/-- One-periodic finite-dimensional vector spaces over a field `K`: `FGModuleCat.{0} K` equipped
with its symmetric monoidal structure, trivial `ℤ`-shift, and the triangulated structure
transported from `HomotopyCategory (FGModuleCat.{0} K) (ComplexShape.up (ZMod 1))`. -/
def PeriodicVectorCat (K : Type) [Field K] := FGModuleCat.{0} K

namespace PeriodicVectorCat
variable (K : Type) [Field K]
/-- Category structure on `PeriodicVectorCat K`. -/
noncomputable instance instCategory : Category (PeriodicVectorCat K) :=
  inferInstanceAs (Category (FGModuleCat.{0} K))

/-- Preadditive structure on `PeriodicVectorCat K`. -/
noncomputable instance instPreadditive : Preadditive (PeriodicVectorCat K) :=
  inferInstanceAs (Preadditive (FGModuleCat.{0} K))

/-- Zero-object structure on `PeriodicVectorCat K`. -/
noncomputable instance instHasZeroObject : HasZeroObject (PeriodicVectorCat K) :=
  inferInstanceAs (HasZeroObject (FGModuleCat.{0} K))

/-- Monoidal category structure on `PeriodicVectorCat K`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (PeriodicVectorCat K) :=
  inferInstanceAs (MonoidalCategory (FGModuleCat.{0} K))

/-- Symmetric monoidal structure on `PeriodicVectorCat K`. -/
noncomputable instance instSymmetricCategory : SymmetricCategory (PeriodicVectorCat K) :=
  inferInstanceAs (SymmetricCategory (FGModuleCat.{0} K))

/-- Preadditivity of tensoring on `PeriodicVectorCat K`. -/
instance instMonoidalPreadditive : MonoidalPreadditive (PeriodicVectorCat K) :=
  inferInstanceAs (MonoidalPreadditive (FGModuleCat.{0} K))

/-- Finite biproducts on `PeriodicVectorCat K`. -/
noncomputable instance instHasFiniteBiproducts : HasFiniteBiproducts (PeriodicVectorCat K) :=
  let _ : HasFiniteBiproducts (FGModuleCat.{0} K) := Abelian.hasFiniteBiproducts
  inferInstanceAs (HasFiniteBiproducts (FGModuleCat.{0} K))

/-- Finite products on `PeriodicVectorCat K`. -/
noncomputable instance instHasFiniteProducts : HasFiniteProducts (PeriodicVectorCat K) :=
  hasFiniteProducts_of_hasFiniteBiproducts (PeriodicVectorCat K)

/-- Trivial `ℤ`-shift on `PeriodicVectorCat K`. -/
noncomputable instance instHasShift : HasShift (PeriodicVectorCat K) ℤ :=
  hasShiftMk (PeriodicVectorCat K) ℤ
    { F := fun _ ↦ 𝟭 (PeriodicVectorCat K), zero := Iso.refl _, add := fun _ _ ↦ Iso.refl _ }

/-- The `ℤ`-shift on `PeriodicVectorCat K` acts as the identity on objects. -/
@[simp, grind =] lemma shift_obj (X : PeriodicVectorCat K) (n : ℤ) : X⟦n⟧ = X := rfl

/-- The `ℤ`-shift on `PeriodicVectorCat K` acts as the identity on morphisms. -/
@[simp, grind =] lemma shift_map {X Y : PeriodicVectorCat K} (f : X ⟶ Y) (n : ℤ) : f⟦n⟧' = f := rfl

/-- Forward component of `shiftFunctorZero` on `PeriodicVectorCat K`. -/
@[simp] lemma shiftZero_hom_app (X : PeriodicVectorCat K) :
    (shiftFunctorZero (PeriodicVectorCat K) ℤ).hom.app X = 𝟙 X := rfl

/-- Inverse component of `shiftFunctorZero` on `PeriodicVectorCat K`. -/
@[simp] lemma shiftZero_inv_app (X : PeriodicVectorCat K) :
    (shiftFunctorZero (PeriodicVectorCat K) ℤ).inv.app X = 𝟙 X := rfl

/-- Forward component of `shiftFunctorAdd` on `PeriodicVectorCat K`. -/
@[simp] lemma shiftAdd_hom_app (a b : ℤ) (X : PeriodicVectorCat K) :
    (shiftFunctorAdd (PeriodicVectorCat K) a b).hom.app X = 𝟙 X := rfl

/-- Inverse component of `shiftFunctorAdd` on `PeriodicVectorCat K`. -/
@[simp] lemma shiftAdd_inv_app (a b : ℤ) (X : PeriodicVectorCat K) :
    (shiftFunctorAdd (PeriodicVectorCat K) a b).inv.app X = 𝟙 X := rfl

/-- Additivity of the `ℤ`-shift on `PeriodicVectorCat K`. -/
instance instAdditiveShiftFunctor (n : ℤ) :
    (CategoryTheory.shiftFunctor (PeriodicVectorCat K) n).Additive :=
  inferInstanceAs (𝟭 (FGModuleCat.{0} K)).Additive

/-- Left tensoring on `PeriodicVectorCat K` commutes with the `ℤ`-shift. -/
noncomputable instance instCommShiftTensorLeft (X : PeriodicVectorCat K) :
    (tensorLeft X).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by ext Y; rw [Functor.CommShift.isoZero_hom_app]; simp
  commShiftIso_add _ _ := by ext Y; rw [Functor.CommShift.isoAdd_hom_app]; simp

/-- Right tensoring on `PeriodicVectorCat K` commutes with the `ℤ`-shift. -/
noncomputable instance instCommShiftTensorRight (X : PeriodicVectorCat K) :
    (tensorRight X).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by ext Y; rw [Functor.CommShift.isoZero_hom_app]; simp
  commShiftIso_add _ _ := by ext Y; rw [Functor.CommShift.isoAdd_hom_app]; simp

/-- View an object of `PeriodicVectorCat K` in `FGModuleCat K`. -/
abbrev asFG (X : PeriodicVectorCat K) : FGModuleCat.{0} K := X

/-- View an object of `FGModuleCat K` in `PeriodicVectorCat K`. -/
abbrev ofFG (X : FGModuleCat.{0} K) : PeriodicVectorCat K := X

private lemma isSplitEpi_fgMod {X Y : FGModuleCat.{0} K} (f : X ⟶ Y) [Epi f] : IsSplitEpi f := by
  have : IsSplitMono (kernel.ι f) := isSplitMono_of_mono (kernel.ι f)
  have hS : (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f) }
  let sp := ShortComplex.Splitting.ofExactOfRetraction _ hS.exact (retraction (kernel.ι f))
    (IsSplitMono.id _) inferInstance
  exact ⟨⟨sp.s, sp.s_g⟩⟩

/-- Embedding of `PeriodicVectorCat K` as zero-differential `1`-periodic complexes. -/
noncomputable def toPerComplex :
    PeriodicVectorCat K ⥤ CochainComplex (FGModuleCat.{0} K) (ZMod 1) where
  obj M := { X := fun _ ↦ asFG K M, d := fun _ _ ↦ 0, shape := fun _ _ _ ↦ rfl
             d_comp_d' := fun _ _ _ _ _ ↦ Limits.zero_comp }
  map {M N} φ := { f := fun _ ↦ (φ : asFG K M ⟶ asFG K N)
                   comm' := fun _ _ _ ↦ (Limits.comp_zero).trans Limits.zero_comp.symm }

/-- Additivity of `toPerComplex K`. -/
instance instAdditiveToPerComplex : (toPerComplex K).Additive where

/-- Shift compatibility of `toPerComplex K`. -/
noncomputable instance instCommShiftToPerComplex : (toPerComplex K).CommShift ℤ where
  commShiftIso _ := NatIso.ofComponents
    (fun M ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl (asFG K M))
      (fun _ _ _ ↦ by dsimp [toPerComplex]; simp))
    (fun _ ↦ by
      apply HomologicalComplex.Hom.ext; funext i
      dsimp [toPerComplex]; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  commShiftIso_zero := by
    apply Iso.ext; apply NatTrans.ext; funext M; apply HomologicalComplex.Hom.ext; funext i
    rw [Functor.CommShift.isoZero_hom_app]; dsimp [toPerComplex]
    simp only [XIsoOfEq, eqToIso_refl, Iso.refl_hom]; exact (Category.id_comp _).symm
  commShiftIso_add _ _ := by
    apply Iso.ext; apply NatTrans.ext; funext M; apply HomologicalComplex.Hom.ext; funext i
    rw [Functor.CommShift.isoAdd_hom_app]; dsimp [toPerComplex]
    simp only [XIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.comp_id]
    exact (Category.id_comp _).symm

/-- Equivalence functor from `PeriodicVectorCat K` to the `1`-periodic homotopy category. -/
noncomputable def toPerHomotopy :
    PeriodicVectorCat K ⥤ HomotopyCategory (FGModuleCat.{0} K) (ComplexShape.up (ZMod 1)) :=
  toPerComplex K ⋙ HomotopyCategory.quotient (FGModuleCat.{0} K) (ComplexShape.up (ZMod 1))

/-- `toPerHomotopy K` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceToPerHomotopy : (toPerHomotopy K).IsEquivalence where
  faithful := ⟨fun {M N} _ _ h ↦ by
    have hc := (HomotopyCategory.homotopyOfEq _ _ h).comm 0
    have hrel : (ComplexShape.up (ZMod 1)).Rel 0 0 := Subsingleton.elim _ _
    rw [dNext_eq _ hrel, prevD_eq _ hrel] at hc
    have hd₁ : ((toPerComplex K).obj M).d 0 0 = 0 := rfl
    have hd₂ : ((toPerComplex K).obj N).d 0 0 = 0 := rfl
    rw [hd₁, hd₂, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add] at hc; exact hc⟩
  full := ⟨fun {_ _} f ↦ by
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    refine ⟨g.f 0, (HomotopyCategory.quotient _ _).congr_map ?_⟩
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl⟩
  essSurj := ⟨fun Y ↦ by
    have (i : ZMod 1) : IsSplitMono (Y.as.iCycles i) := isSplitMono_of_mono _
    have (i : ZMod 1) : IsSplitEpi (Y.as.homologyπ i) := isSplitEpi_fgMod K _
    obtain ⟨L, hL, ⟨e⟩⟩ := Y.as.exists_homotopyEquiv_d_eq_zero
    have heq : (toPerComplex K).obj (ofFG K (L.X 0)) ≅ L :=
      HomologicalComplex.Hom.isoOfComponents
        (fun i ↦ eqToIso (congrArg L.X (Subsingleton.elim 0 i)))
        (fun _ _ _ ↦ by simp [toPerComplex, hL])
    exact ⟨ofFG K (L.X 0), ⟨(HomotopyCategory.quotient _ _).mapIso heq ≪≫
      (HomotopyCategory.isoOfHomotopyEquiv e).symm⟩⟩⟩

/-- Equivalence between `PeriodicVectorCat K` and the `1`-periodic homotopy category. -/
noncomputable def perEquiv :
    PeriodicVectorCat K ≌ HomotopyCategory (FGModuleCat.{0} K) (ComplexShape.up (ZMod 1)) :=
  (toPerHomotopy K).asEquivalence

/-- Shift compatibility of `(perEquiv K).inverse`. -/
noncomputable instance instCommShiftPerEquivInverse : (perEquiv K).inverse.CommShift ℤ := by
  have : (perEquiv K).functor.CommShift ℤ := by
    change (toPerHomotopy K).CommShift ℤ; dsimp [toPerHomotopy]; infer_instance
  exact (perEquiv K).commShiftInverse ℤ

/-- Additivity of `(perEquiv K).inverse`. -/
instance instAdditivePerEquivInverse : (perEquiv K).inverse.Additive := by
  have : (perEquiv K).functor.Additive := by
    change (toPerHomotopy K).Additive; dsimp [toPerHomotopy]; infer_instance
  exact (perEquiv K).inverse_additive

/-- Pretriangulated structure on `PeriodicVectorCat K`. -/
noncomputable instance instPretriangulated : Pretriangulated (PeriodicVectorCat K) :=
  Triangulated.Localization.pretriangulated (perEquiv K).inverse (MorphismProperty.isomorphisms _)

/-- Triangulated structure (octahedral axiom) on `PeriodicVectorCat K`. -/
instance instIsTriangulated : IsTriangulated (PeriodicVectorCat K) := by
  have : (perEquiv K).inverse.IsTriangulated :=
    Triangulated.Localization.isTriangulated_functor (perEquiv K).inverse
      (MorphismProperty.isomorphisms _)
  exact Triangulated.Localization.isTriangulated (perEquiv K).inverse
    (MorphismProperty.isomorphisms _)

private lemma exists_biproduct_unit (X : PeriodicVectorCat K) :
    ∃ d : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin d ↦ 𝟙_ (PeriodicVectorCat K)) := by
  let d := Module.finrank K (asFG K X).obj
  let F := forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)
  let _ : HasFiniteBiproducts (FGModuleCat.{0} K) := Abelian.hasFiniteBiproducts
  have e₁ : F.obj (asFG K X) ≅ ModuleCat.of K (Fin d → K) :=
    (Module.finBasis K (asFG K X).obj).equivFun.toModuleIso
  have e₂ : ModuleCat.of K (Fin d → K) ≅ ⨁ fun _ : Fin d ↦ ModuleCat.of K K :=
    (ModuleCat.biproductIsoPi fun _ : Fin d ↦ ModuleCat.of K K).symm
  have := preservesBiproduct_of_preservesProduct F (f := fun _ : Fin d ↦ FGModuleCat.of K K)
  exact ⟨d, ⟨F.preimageIso (e₁ ≪≫ e₂ ≪≫
    (F.mapBiproduct (fun _ : Fin d ↦ FGModuleCat.of K K)).symm)⟩⟩

private noncomputable def biproductUnitTensorIso {d : ℕ} {X : PeriodicVectorCat K}
    (eX : X ≅ ⨁ fun _ : Fin d ↦ 𝟙_ (PeriodicVectorCat K)) (Y : PeriodicVectorCat K) :
    X ⊗ Y ≅ ∏ᶜ (fun _ : Fin d ↦ Y) :=
  whiskerRightIso eX Y ≪≫
    rightDistributor (fun _ : Fin d ↦ 𝟙_ (PeriodicVectorCat K)) Y ≪≫
    biproduct.mapIso (fun _ ↦ λ_ Y) ≪≫ biproduct.isoProduct (fun _ : Fin d ↦ Y)

private lemma biproductUnitTensorIso_naturality {d : ℕ} {X Y₁ Y₂ : PeriodicVectorCat K}
    (eX : X ≅ ⨁ fun _ : Fin d ↦ 𝟙_ (PeriodicVectorCat K)) (g : Y₁ ⟶ Y₂) :
    X ◁ g ≫ (biproductUnitTensorIso K eX Y₂).hom =
      (biproductUnitTensorIso K eX Y₁).hom ≫ Limits.Pi.map (fun _ : Fin d ↦ g) := by
  apply Limits.Pi.hom_ext; intro j
  simp only [biproductUnitTensorIso, Iso.trans_hom, whiskerRightIso_hom, biproduct.mapIso_hom,
    biproduct.isoProduct_hom, Category.assoc, Pi.map_π, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
    biproduct.map_π, biproduct.map_π_assoc, rightDistributor_hom_comp_biproduct_π_assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- Left tensoring on `PeriodicVectorCat K` preserves distinguished triangles. -/
instance instIsTriangulatedTensorLeft (X : PeriodicVectorCat K) :
    (tensorLeft X).IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨d, ⟨eX⟩⟩ := exists_biproduct_unit K X
    have hcomm₃ : ((tensorLeft X).mapTriangle.obj T).mor₃ ≫
        (biproductUnitTensorIso K eX T.obj₁).hom⟦(1 : ℤ)⟧' =
        (biproductUnitTensorIso K eX T.obj₃).hom ≫
          (productTriangle (fun _ : Fin d ↦ T)).mor₃ := by
      rw [show ((tensorLeft X).mapTriangle.obj T).mor₃ = X ◁ T.mor₃ from Category.comp_id _,
        shift_map]
      refine (biproductUnitTensorIso_naturality K eX T.mor₃).trans ?_
      let pc := piComparison (CategoryTheory.shiftFunctor (PeriodicVectorCat K) (1 : ℤ))
        (fun _ : Fin d ↦ T.obj₁)
      have hpc : pc = 𝟙 _ := by apply Limits.Pi.hom_ext; intro j; simp [pc, piComparison]
      have hinv : inv pc = 𝟙 _ := by
        rw [← cancel_mono pc, IsIso.inv_hom_id, hpc, Category.id_comp]; rfl
      change _ = (biproductUnitTensorIso K eX T.obj₃).hom ≫
        Limits.Pi.map (fun _ : Fin d ↦ T.mor₃) ≫ inv pc
      rw [hinv, Category.comp_id]
    exact isomorphic_distinguished _
      (productTriangle_distinguished (fun _ : Fin d ↦ T) (fun _ ↦ hT)) _
      (Triangle.isoMk _ _ (biproductUnitTensorIso K eX T.obj₁)
        (biproductUnitTensorIso K eX T.obj₂) (biproductUnitTensorIso K eX T.obj₃)
        (biproductUnitTensorIso_naturality K eX T.mor₁)
        (biproductUnitTensorIso_naturality K eX T.mor₂) hcomm₃)

/-- Right tensoring on `PeriodicVectorCat K` preserves distinguished triangles. -/
instance instIsTriangulatedTensorRight (X : PeriodicVectorCat K) :
    (tensorRight X).IsTriangulated := by
  let e : tensorLeft X ≅ tensorRight X :=
    NatIso.ofComponents (fun Y ↦ β_ X Y) (fun f ↦ BraidedCategory.braiding_naturality_right X f)
  have : NatTrans.CommShift e.hom ℤ :=
    { shift_comm := fun _ ↦ by
        ext Y; exact (Category.id_comp (e.hom.app Y)).trans (Category.comp_id (e.hom.app Y)).symm }
  exact Functor.isTriangulated_of_iso e

/-- `PeriodicVectorCat K` is a tensor-pretriangulated category. -/
instance instIsTensorPretriangulated : IsTensorPretriangulated (PeriodicVectorCat K) where

/-- `PeriodicVectorCat K` is a symmetric tensor-triangulated category. -/
instance instIsTensorTriangulated : IsTensorTriangulated (PeriodicVectorCat K) where

/-- The monoidal unit `𝟙_ (PeriodicVectorCat K)` is nonzero. -/
theorem not_isZero_unit : ¬ IsZero (𝟙_ (PeriodicVectorCat K)) := by
  intro h0
  let F := forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)
  have hid : 𝟙 (ModuleCat.of K K) = 0 :=
    (F.map_isZero h0 : IsZero (F.obj (asFG K (𝟙_ (PeriodicVectorCat K))))).eq_of_src _ _
  have h1 : (1 : K) = 0 := by
    simpa using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hid) (1 : K)
  exact one_ne_zero h1

/-- `PeriodicVectorCat K` is nontrivial (`0 ≠ 𝟙_`). -/
instance instNontrivial : Nontrivial (PeriodicVectorCat K) :=
  ⟨0, 𝟙_ (PeriodicVectorCat K), fun h ↦ not_isZero_unit K (h ▸ Limits.isZero_zero _)⟩

/-- Every nonzero object of `PeriodicVectorCat K` admits the monoidal unit as a retract. -/
theorem retract_unit_of_not_isZero {X : PeriodicVectorCat K} (hX : ¬ IsZero X) :
    Nonempty (Retract (𝟙_ (PeriodicVectorCat K)) X) := by
  obtain ⟨d, ⟨eX⟩⟩ := exists_biproduct_unit K X
  cases d with
  | zero =>
    exfalso; apply hX; refine IsZero.of_iso ?_ eX
    rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext; intro j; exact Fin.elim0 j
  | succ d =>
    let uFam : Fin (d + 1) → PeriodicVectorCat K := fun _ ↦ 𝟙_ (PeriodicVectorCat K)
    exact ⟨Retract.trans { i := biproduct.ι uFam 0, r := biproduct.π uFam 0
                           retract := biproduct.ι_π_self uFam 0 } eX.symm.retract⟩

/-- The zero ideal `IsZero` is a prime thick tensor-ideal of `PeriodicVectorCat K`. -/
instance isPrimeThickIdeal_isZero :
    ObjectProperty.IsPrimeThickIdeal (IsZero (C := PeriodicVectorCat K)) :=
  ObjectProperty.isPrimeThickIdeal_isZero_of_retract_shift_unit
    (not_isZero_unit K) (fun _ hX ↦ ⟨0, retract_unit_of_not_isZero K hX⟩)

/-- `BalmerSpectrum (PeriodicVectorCat K)` is uniquely inhabited by `IsZero`. -/
@[instance_reducible]
noncomputable def uniqueBalmerSpectrum : Unique (BalmerSpectrum (PeriodicVectorCat K)) where
  default := ⟨IsZero (C := PeriodicVectorCat K), inferInstance⟩
  uniq P := BalmerSpectrum.ext <|
    ObjectProperty.eq_isZero_of_isPrimeThickIdeal_of_retract_shift_unit
      (fun _ hX ↦ ⟨0, retract_unit_of_not_isZero K hX⟩) P.carrier

/-- First coordinate prime point $\pi_1^{-1}(0)$ in the product Balmer spectrum. -/
def fstZeroPrime : BalmerSpectrum (PeriodicVectorCat K × PeriodicVectorCat K) :=
  ⟨ObjectProperty.inverseImage (IsZero (C := PeriodicVectorCat K)) (CategoryTheory.Prod.fst _ _),
    inferInstance⟩

/-- Second coordinate prime point $\pi_2^{-1}(0)$ in the product Balmer spectrum. -/
def sndZeroPrime : BalmerSpectrum (PeriodicVectorCat K × PeriodicVectorCat K) :=
  ⟨ObjectProperty.inverseImage (IsZero (C := PeriodicVectorCat K)) (CategoryTheory.Prod.snd _ _),
    inferInstance⟩

/-- `fstZeroPrime K` and `sndZeroPrime K` are distinct prime thick tensor-ideals. -/
theorem fstZeroPrime_ne_sndZeroPrime : fstZeroPrime K ≠ sndZeroPrime K :=
  fun h ↦ ObjectProperty.inverseImage_fst_ne_inverseImage_snd
    (IsZero (C := PeriodicVectorCat K)) (IsZero (C := PeriodicVectorCat K))
    (congrArg BalmerSpectrum.carrier h)

/-- `BalmerSpectrum (PeriodicVectorCat K × PeriodicVectorCat K)` is nontrivial. -/
instance instNontrivialBalmerSpectrumProd :
    Nontrivial (BalmerSpectrum (PeriodicVectorCat K × PeriodicVectorCat K)) :=
  ⟨fstZeroPrime K, sndZeroPrime K, fstZeroPrime_ne_sndZeroPrime K⟩

/-- The Balmer supports of `(𝟙_, 0)` and `(0, 𝟙_)` in the product category are distinct. -/
theorem balmerSupport_unit_zero_ne_zero_unit :
    balmerSupport ((𝟙_ (PeriodicVectorCat K), (0 : PeriodicVectorCat K)) :
      PeriodicVectorCat K × PeriodicVectorCat K) ≠
    balmerSupport (((0 : PeriodicVectorCat K), 𝟙_ (PeriodicVectorCat K)) :
      PeriodicVectorCat K × PeriodicVectorCat K) := by
  intro h
  have hmem : fstZeroPrime K ∈
      balmerSupport ((𝟙_ (PeriodicVectorCat K), (0 : PeriodicVectorCat K)) :
        PeriodicVectorCat K × PeriodicVectorCat K) := not_isZero_unit K
  rw [h] at hmem; exact hmem (Limits.isZero_zero (PeriodicVectorCat K))

/-- Negative witness: the improper thick tensor-ideal `⊤` on `PeriodicVectorCat K` is not prime. -/
theorem not_isPrimeThickIdeal_top :
    ¬ ObjectProperty.IsPrimeThickIdeal (⊤ : ObjectProperty (PeriodicVectorCat K)) :=
  fun h ↦ @ObjectProperty.IsPrimeThickIdeal.ne_top _ _ _ _ _ _ _ _ _ h rfl

/-- Negative witness: `IsZero` on `PeriodicVectorCat K × PeriodicVectorCat K` is not prime. -/
theorem not_isPrimeThickIdeal_isZero_prod :
    ¬ ObjectProperty.IsPrimeThickIdeal
      (IsZero (C := PeriodicVectorCat K × PeriodicVectorCat K)) := by
  intro h
  let e₁ : PeriodicVectorCat K × PeriodicVectorCat K :=
    (𝟙_ (PeriodicVectorCat K), (0 : PeriodicVectorCat K))
  let e₂ : PeriodicVectorCat K × PeriodicVectorCat K :=
    ((0 : PeriodicVectorCat K), 𝟙_ (PeriodicVectorCat K))
  have hprod : IsZero (e₁ ⊗ e₂) := by
    rw [IsZero.iff_id_eq_zero]; apply Prod.hom_ext
    · exact (isZero_tensorLeft (𝟙_ (PeriodicVectorCat K))
        (Limits.isZero_zero (PeriodicVectorCat K))).eq_of_src _ _
    · exact (isZero_tensorRight (Limits.isZero_zero (PeriodicVectorCat K))
        (𝟙_ (PeriodicVectorCat K))).eq_of_src _ _
  rcases @ObjectProperty.IsPrimeThickIdeal.mem_or_mem_of_tensor _ _ _ _ _ _ _ _ _ h e₁ e₂ hprod with
    h₁ | h₂
  · exact not_isZero_unit K ((CategoryTheory.Prod.fst _ _).map_isZero h₁)
  · exact not_isZero_unit K ((CategoryTheory.Prod.snd _ _).map_isZero h₂)

/-- Descending filtration $\mathcal{C}_0 = \top \supseteq \mathcal{C}_1 = \pi_1^{-1}(0) \supseteq
\mathcal{C}_2 = 0$ of thick tensor-ideals on `PeriodicVectorCat K × PeriodicVectorCat K`. -/
def chromaticFiltration : ℕ → ObjectProperty (PeriodicVectorCat K × PeriodicVectorCat K)
  | 0 => ⊤
  | 1 => ObjectProperty.inverseImage (IsZero (C := PeriodicVectorCat K))
      (CategoryTheory.Prod.fst _ _)
  | _ + 2 => IsZero (C := PeriodicVectorCat K × PeriodicVectorCat K)

/-- Each stage of `chromaticFiltration K` is a thick tensor-ideal. -/
instance instIsThickTensorIdealChromaticFiltration (n : ℕ) :
    (chromaticFiltration K n).IsThickTensorIdeal := by
  match n with
  | 0 => exact inferInstanceAs (ObjectProperty.IsThickTensorIdeal (⊤ : ObjectProperty _))
  | 1 =>
    exact inferInstanceAs ((ObjectProperty.inverseImage
      (IsZero (C := PeriodicVectorCat K)) _).IsThickTensorIdeal)
  | _ + 2 => exact inferInstanceAs (ObjectProperty.IsThickTensorIdeal (IsZero (C := _)))

/-- `chromaticFiltration K` is an antitone chain of object properties. -/
theorem antitone_chromaticFiltration : Antitone (chromaticFiltration K) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  match n with
  | 0 => exact fun _ _ ↦ trivial
  | 1 => exact fun _ hX ↦ (CategoryTheory.Prod.fst _ _).map_isZero hX
  | _ + 2 => exact le_rfl

/-- `(𝟙_, 0)` has chromatic type `0` relative to `chromaticFiltration K`. -/
theorem isChromaticType_zero_unit_zero :
    IsChromaticType (chromaticFiltration K) 0
      ((𝟙_ (PeriodicVectorCat K), (0 : PeriodicVectorCat K)) :
        PeriodicVectorCat K × PeriodicVectorCat K) :=
  ⟨trivial, not_isZero_unit K⟩

/-- `(0, 𝟙_)` has chromatic type `1` relative to `chromaticFiltration K`. -/
theorem isChromaticType_one_zero_unit :
    IsChromaticType (chromaticFiltration K) 1
      (((0 : PeriodicVectorCat K), 𝟙_ (PeriodicVectorCat K)) :
        PeriodicVectorCat K × PeriodicVectorCat K) :=
  ⟨Limits.isZero_zero (PeriodicVectorCat K),
    fun h0 ↦ not_isZero_unit K ((CategoryTheory.Prod.snd _ _).map_isZero h0)⟩

/-- Negative witness on `PeriodicVectorCat K × PeriodicVectorCat K`: the diagonal-support property
`fun X ↦ IsZero X.1 ↔ IsZero X.2` is not a left tensor-ideal (tensoring `(𝟙_, 𝟙_)` on the left with
`(𝟙_, 0)` leaves the property). -/
theorem not_isLeftTensorIdeal_diagSupport_prod :
    ¬ ObjectProperty.IsLeftTensorIdeal
      (fun X : PeriodicVectorCat K × PeriodicVectorCat K ↦ IsZero X.1 ↔ IsZero X.2) := by
  intro hL
  let e₁ : PeriodicVectorCat K × PeriodicVectorCat K :=
    (𝟙_ (PeriodicVectorCat K), (0 : PeriodicVectorCat K))
  have hmem : IsZero (e₁ ⊗ 𝟙_ (PeriodicVectorCat K × PeriodicVectorCat K)).1 ↔
      IsZero (e₁ ⊗ 𝟙_ (PeriodicVectorCat K × PeriodicVectorCat K)).2 :=
    ObjectProperty.prop_tensor_left
      (fun X : PeriodicVectorCat K × PeriodicVectorCat K ↦ IsZero X.1 ↔ IsZero X.2)
      e₁ Iff.rfl
  exact not_isZero_unit K <|
    ((ρ_ (𝟙_ (PeriodicVectorCat K))).isZero_iff).mp <|
      hmem.mpr (isZero_tensorRight (Limits.isZero_zero (PeriodicVectorCat K)) _)

/-- Negative witness on `PeriodicVectorCat K × PeriodicVectorCat K`: the diagonal-support property
`fun X ↦ IsZero X.1 ↔ IsZero X.2` is not a right tensor-ideal. -/
theorem not_isRightTensorIdeal_diagSupport_prod :
    ¬ ObjectProperty.IsRightTensorIdeal
      (fun X : PeriodicVectorCat K × PeriodicVectorCat K ↦ IsZero X.1 ↔ IsZero X.2) := by
  intro hR
  let e₁ : PeriodicVectorCat K × PeriodicVectorCat K :=
    (𝟙_ (PeriodicVectorCat K), (0 : PeriodicVectorCat K))
  have hmem : IsZero (𝟙_ (PeriodicVectorCat K × PeriodicVectorCat K) ⊗ e₁).1 ↔
      IsZero (𝟙_ (PeriodicVectorCat K × PeriodicVectorCat K) ⊗ e₁).2 :=
    ObjectProperty.prop_tensor_right
      (fun X : PeriodicVectorCat K × PeriodicVectorCat K ↦ IsZero X.1 ↔ IsZero X.2)
      Iff.rfl e₁
  exact not_isZero_unit K <|
    ((λ_ (𝟙_ (PeriodicVectorCat K))).isZero_iff).mp <|
      hmem.mpr (isZero_tensorLeft _ (Limits.isZero_zero (PeriodicVectorCat K)))

/-- Negative witness on `PeriodicVectorCat K × PeriodicVectorCat K`: the diagonal-support property
`fun X ↦ IsZero X.1 ↔ IsZero X.2` is not a two-sided tensor-ideal. -/
theorem not_isTensorIdeal_diagSupport_prod :
    ¬ ObjectProperty.IsTensorIdeal
      (fun X : PeriodicVectorCat K × PeriodicVectorCat K ↦ IsZero X.1 ↔ IsZero X.2) :=
  fun h ↦ not_isLeftTensorIdeal_diagSupport_prod K h.toIsLeftTensorIdeal

/-- On `PeriodicVectorCat K × PeriodicVectorCat K`, the union `fun X ↦ IsZero X.1 ∨ IsZero X.2`
of the two coordinate prime ideals is a two-sided tensor-ideal. -/
theorem isTensorIdeal_union_prod :
    ObjectProperty.IsTensorIdeal
      (fun X : PeriodicVectorCat K × PeriodicVectorCat K ↦ IsZero X.1 ∨ IsZero X.2) where
  prop_tensor X _ _ hY :=
    hY.elim (fun h₁ ↦ Or.inl (isZero_tensorLeft X.1 h₁))
      (fun h₂ ↦ Or.inr (isZero_tensorLeft X.2 h₂))
  toIsRightTensorIdeal :=
    { prop_tensor := fun _ Y hX _ ↦
        hX.elim (fun h₁ ↦ Or.inl (isZero_tensorRight h₁ Y.1))
          (fun h₂ ↦ Or.inr (isZero_tensorRight h₂ Y.2)) }

/-- Negative witness on `PeriodicVectorCat K × PeriodicVectorCat K`: although
`fun X ↦ IsZero X.1 ∨ IsZero X.2` is a two-sided tensor-ideal, it is not a thick tensor-ideal
because it contains `(𝟙_, 0)` and `(0, 𝟙_)` but not their biproduct `(𝟙_, 𝟙_)`. -/
theorem not_isThickTensorIdeal_union_prod :
    ¬ ObjectProperty.IsThickTensorIdeal
      (fun X : PeriodicVectorCat K × PeriodicVectorCat K ↦ IsZero X.1 ∨ IsZero X.2) := by
  intro hThick
  let P : ObjectProperty (PeriodicVectorCat K × PeriodicVectorCat K) :=
    fun X ↦ IsZero X.1 ∨ IsZero X.2
  have h1 : P (𝟙_ (PeriodicVectorCat K), (0 : PeriodicVectorCat K)) :=
    Or.inr (Limits.isZero_zero _)
  have h2 : P ((0 : PeriodicVectorCat K), 𝟙_ (PeriodicVectorCat K)) :=
    Or.inl (Limits.isZero_zero _)
  have hbip : P ((𝟙_ (PeriodicVectorCat K), (0 : PeriodicVectorCat K)) ⊞
      ((0 : PeriodicVectorCat K), 𝟙_ (PeriodicVectorCat K))) :=
    (P.prop_biprod_iff).mpr ⟨h1, h2⟩
  have hunit : P (𝟙_ (PeriodicVectorCat K), 𝟙_ (PeriodicVectorCat K)) :=
    P.prop_of_iso
      (CategoryTheory.prod.biprodComponentsIso
        (𝟙_ (PeriodicVectorCat K), 𝟙_ (PeriodicVectorCat K))) hbip
  exact hunit.elim (not_isZero_unit K) (not_isZero_unit K)

/-- Negative witness on `PeriodicVectorCat K × PeriodicVectorCat K`: the coordinate-ideal union
`fun X ↦ IsZero X.1 ∨ IsZero X.2` is not a radical thick tensor-ideal. -/
theorem not_isRadicalTensorIdeal_union_prod :
    ¬ ObjectProperty.IsRadicalTensorIdeal
      (fun X : PeriodicVectorCat K × PeriodicVectorCat K ↦ IsZero X.1 ∨ IsZero X.2) :=
  fun h ↦ not_isThickTensorIdeal_union_prod K h.toIsThickTensorIdeal
end PeriodicVectorCat
end PeriodicVectorCat
end CategoryTheory
