module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Shift.Basic

/-!
# Shift-Orthogonality, Acyclicity, and Ringel Tilting Criteria

Core definitions and closure properties for positive shift-orthogonality, standard and costandard
acyclicity, Ringel tilting objects, and their degree-`1` criteria in `ℤ`-shifted categories with
zero morphisms:

1. **Shift-orthogonality, acyclicity, and degree-`1` Ringel criteria**:
   `CategoryTheory.IsPosShiftOrthogonal`, `CategoryTheory.IsProperlyStratified`,
   `CategoryTheory.costandardAcyclic`, `CategoryTheory.standardAcyclic`,
   `CategoryTheory.ringelTilting`, `CategoryTheory.degOneStandardCriterion`,
   `CategoryTheory.degOneCostandardCriterion`, `CategoryTheory.degOneRingelTilting`, and the
   canonical order inclusions from all positive shift degrees to shift degree `1`.
2. **Closure under zero objects, isomorphisms, retracts, and biproducts**:
   zero-object membership, `Retract` stability, `ObjectProperty.IsStableUnderRetracts` and
   `ObjectProperty.IsClosedUnderIsomorphisms` instances, and binary and finite biproduct `iff`
   characterizations across all six object properties.

## Main declarations

- `CategoryTheory.IsPosShiftOrthogonal`, `CategoryTheory.IsProperlyStratified`,
  `CategoryTheory.costandardAcyclic`, `CategoryTheory.standardAcyclic`,
  `CategoryTheory.ringelTilting`, `CategoryTheory.degOneStandardCriterion`,
  `CategoryTheory.degOneCostandardCriterion`, `CategoryTheory.degOneRingelTilting`,
  `CategoryTheory.costandardAcyclic_le_degOneStandardCriterion`,
  `CategoryTheory.standardAcyclic_le_degOneCostandardCriterion`,
  `CategoryTheory.ringelTilting_le_degOneRingelTilting`.
- `CategoryTheory.costandardAcyclic_biprod_iff`, `CategoryTheory.standardAcyclic_biprod_iff`,
  `CategoryTheory.ringelTilting_biprod_iff`, `CategoryTheory.degOneStandardCriterion_biprod_iff`,
  `CategoryTheory.degOneCostandardCriterion_biprod_iff`,
  `CategoryTheory.degOneRingelTilting_biprod_iff`, and `*_biproduct_iff`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits ZeroObject

/-! ### 1. Shift-orthogonality, acyclicity, and Ringel tilting criteria -/

section CoreDefs

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] [HasShift C ℤ]

/-- Two objects `X, Y` in a `ℤ`-shifted category with zero morphisms are *positively
shift-orthogonal* if every morphism `f : X ⟶ Y⟦n⟧` vanishes for every integer `1 ≤ n`. -/
def IsPosShiftOrthogonal (X Y : C) : Prop :=
  ∀ (n : ℤ), 1 ≤ n → ∀ (f : X ⟶ Y⟦n⟧), f = 0

/-- Definitional unfolding of `CategoryTheory.IsPosShiftOrthogonal`. -/
theorem isPosShiftOrthogonal_def (X Y : C) :
    IsPosShiftOrthogonal X Y = (∀ (n : ℤ), 1 ≤ n → ∀ (f : X ⟶ Y⟦n⟧), f = 0) := rfl

/-- Characterization of `IsPosShiftOrthogonal X Y` as vanishing of all morphisms `X ⟶ Y⟦n⟧` for
integers `1 ≤ n`. -/
@[simp, grind =]
theorem isPosShiftOrthogonal_iff {X Y : C} :
    IsPosShiftOrthogonal X Y ↔ ∀ (n : ℤ), 1 ≤ n → ∀ (f : X ⟶ Y⟦n⟧), f = 0 := Iff.rfl

/-- Applying positive shift-orthogonality in shift degree `n ≥ 1`. -/
theorem IsPosShiftOrthogonal.eq_zero {X Y : C} (h : IsPosShiftOrthogonal X Y)
    {n : ℤ} (hn : 1 ≤ n) (f : X ⟶ Y⟦n⟧) : f = 0 := h n hn f

/-- Applying positive shift-orthogonality in shift degree `1`. -/
theorem IsPosShiftOrthogonal.eq_zero_one {X Y : C} (h : IsPosShiftOrthogonal X Y)
    (f : X ⟶ Y⟦(1 : ℤ)⟧) : f = 0 := h 1 le_rfl f

/-- A pair `(Delta, Nabla)` of object properties in a `ℤ`-shifted category with zero morphisms is
*properly stratified* (standard–costandard shift-orthogonal) if every `X` satisfying `Delta` and
`Y` satisfying `Nabla` are positively shift-orthogonal. -/
def IsProperlyStratified (Delta Nabla : ObjectProperty C) : Prop :=
  ∀ ⦃X Y : C⦄, Delta X → Nabla Y → IsPosShiftOrthogonal X Y

/-- Definitional unfolding of `CategoryTheory.IsProperlyStratified`. -/
theorem isProperlyStratified_def (Delta Nabla : ObjectProperty C) :
    IsProperlyStratified Delta Nabla =
      (∀ ⦃X Y : C⦄, Delta X → Nabla Y → IsPosShiftOrthogonal X Y) := rfl

/-- Characterization of `IsProperlyStratified Delta Nabla` via pairwise positive
shift-orthogonality. -/
@[simp, grind =]
theorem isProperlyStratified_iff {Delta Nabla : ObjectProperty C} :
    IsProperlyStratified Delta Nabla ↔
      ∀ ⦃X Y : C⦄, Delta X → Nabla Y → IsPosShiftOrthogonal X Y := Iff.rfl

/-- Relative to `Nabla : ObjectProperty C`, the class of *costandard-acyclic* objects consists of
all `M : C` that are positively shift-orthogonal to every `Y` satisfying `Nabla`. -/
def costandardAcyclic (Nabla : ObjectProperty C) : ObjectProperty C :=
  fun M ↦ ∀ ⦃Y : C⦄, Nabla Y → IsPosShiftOrthogonal M Y

/-- Definitional unfolding of `CategoryTheory.costandardAcyclic`. -/
theorem costandardAcyclic_def (Nabla : ObjectProperty C) :
    costandardAcyclic Nabla = fun M ↦ ∀ ⦃Y : C⦄, Nabla Y → IsPosShiftOrthogonal M Y := rfl

/-- Membership characterization of `costandardAcyclic Nabla`. -/
@[simp, grind =]
theorem prop_costandardAcyclic_iff {Nabla : ObjectProperty C} {M : C} :
    costandardAcyclic Nabla M ↔ ∀ ⦃Y : C⦄, Nabla Y → IsPosShiftOrthogonal M Y := Iff.rfl

/-- Proper stratification of `(Delta, Nabla)` is equivalent to `Delta ≤ costandardAcyclic Nabla`. -/
theorem isProperlyStratified_iff_le_costandardAcyclic {Delta Nabla : ObjectProperty C} :
    IsProperlyStratified Delta Nabla ↔ Delta ≤ costandardAcyclic Nabla :=
  ⟨fun h _ hX _ hY ↦ h hX hY, fun h _ _ hX hY ↦ h _ hX hY⟩

/-- Relative to `Delta : ObjectProperty C`, the class of *standard-acyclic* objects consists of all
`M : C` to which every `X` satisfying `Delta` is positively shift-orthogonal. -/
def standardAcyclic (Delta : ObjectProperty C) : ObjectProperty C :=
  fun M ↦ ∀ ⦃X : C⦄, Delta X → IsPosShiftOrthogonal X M

/-- Definitional unfolding of `CategoryTheory.standardAcyclic`. -/
theorem standardAcyclic_def (Delta : ObjectProperty C) :
    standardAcyclic Delta = fun M ↦ ∀ ⦃X : C⦄, Delta X → IsPosShiftOrthogonal X M := rfl

/-- Membership characterization of `standardAcyclic Delta`. -/
@[simp, grind =]
theorem prop_standardAcyclic_iff {Delta : ObjectProperty C} {M : C} :
    standardAcyclic Delta M ↔ ∀ ⦃X : C⦄, Delta X → IsPosShiftOrthogonal X M := Iff.rfl

/-- Proper stratification of `(Delta, Nabla)` is equivalent to `Nabla ≤ standardAcyclic Delta`. -/
theorem isProperlyStratified_iff_le_standardAcyclic {Delta Nabla : ObjectProperty C} :
    IsProperlyStratified Delta Nabla ↔ Nabla ≤ standardAcyclic Delta :=
  ⟨fun h _ hY _ hX ↦ h hX hY, fun h _ _ hX hY ↦ h _ hY hX⟩

/-- Relative to `(Delta, Nabla)`, the class of *Ringel tilting objects* is the intersection
`costandardAcyclic Nabla ⊓ standardAcyclic Delta`. -/
def ringelTilting (Delta Nabla : ObjectProperty C) : ObjectProperty C :=
  costandardAcyclic Nabla ⊓ standardAcyclic Delta

/-- Definitional unfolding of `CategoryTheory.ringelTilting`. -/
theorem ringelTilting_def (Delta Nabla : ObjectProperty C) :
    ringelTilting Delta Nabla = costandardAcyclic Nabla ⊓ standardAcyclic Delta := rfl

/-- Membership characterization of `ringelTilting Delta Nabla` as the conjunction of
`costandardAcyclic Nabla` and `standardAcyclic Delta`. -/
@[simp, grind =]
theorem prop_ringelTilting_iff {Delta Nabla : ObjectProperty C} {M : C} :
    ringelTilting Delta Nabla M ↔ costandardAcyclic Nabla M ∧ standardAcyclic Delta M := Iff.rfl

/-- Relative to `Nabla : ObjectProperty C`, the *degree-`1` standard criterion* holds for `M : C`
when every morphism `f : M ⟶ Y⟦1⟧` vanishes for all `Y` satisfying `Nabla`. -/
def degOneStandardCriterion (Nabla : ObjectProperty C) : ObjectProperty C :=
  fun M ↦ ∀ ⦃Y : C⦄, Nabla Y → ∀ (f : M ⟶ Y⟦(1 : ℤ)⟧), f = 0

/-- Definitional unfolding of `CategoryTheory.degOneStandardCriterion`. -/
theorem degOneStandardCriterion_def (Nabla : ObjectProperty C) :
    degOneStandardCriterion Nabla = fun M ↦ ∀ ⦃Y : C⦄, Nabla Y → ∀ (f : M ⟶ Y⟦(1 : ℤ)⟧), f = 0 :=
  rfl

/-- Membership characterization of `degOneStandardCriterion Nabla`. -/
@[simp, grind =]
theorem prop_degOneStandardCriterion_iff {Nabla : ObjectProperty C} {M : C} :
    degOneStandardCriterion Nabla M ↔ ∀ ⦃Y : C⦄, Nabla Y → ∀ (f : M ⟶ Y⟦(1 : ℤ)⟧), f = 0 := Iff.rfl

/-- Relative to `Delta : ObjectProperty C`, the *degree-`1` costandard criterion* holds for `M : C`
when every morphism `f : X ⟶ M⟦1⟧` vanishes for all `X` satisfying `Delta`. -/
def degOneCostandardCriterion (Delta : ObjectProperty C) : ObjectProperty C :=
  fun M ↦ ∀ ⦃X : C⦄, Delta X → ∀ (f : X ⟶ M⟦(1 : ℤ)⟧), f = 0

/-- Definitional unfolding of `CategoryTheory.degOneCostandardCriterion`. -/
theorem degOneCostandardCriterion_def (Delta : ObjectProperty C) :
    degOneCostandardCriterion Delta =
      fun M ↦ ∀ ⦃X : C⦄, Delta X → ∀ (f : X ⟶ M⟦(1 : ℤ)⟧), f = 0 := rfl

/-- Membership characterization of `degOneCostandardCriterion Delta`. -/
@[simp, grind =]
theorem prop_degOneCostandardCriterion_iff {Delta : ObjectProperty C} {M : C} :
    degOneCostandardCriterion Delta M ↔ ∀ ⦃X : C⦄, Delta X → ∀ (f : X ⟶ M⟦(1 : ℤ)⟧), f = 0 :=
  Iff.rfl

/-- Relative to `(Delta, Nabla)`, the *degree-`1` Ringel tilting criterion* is the intersection
`degOneStandardCriterion Nabla ⊓ degOneCostandardCriterion Delta`. -/
def degOneRingelTilting (Delta Nabla : ObjectProperty C) : ObjectProperty C :=
  degOneStandardCriterion Nabla ⊓ degOneCostandardCriterion Delta

/-- Definitional unfolding of `CategoryTheory.degOneRingelTilting`. -/
theorem degOneRingelTilting_def (Delta Nabla : ObjectProperty C) :
    degOneRingelTilting Delta Nabla =
      degOneStandardCriterion Nabla ⊓ degOneCostandardCriterion Delta := rfl

/-- Membership characterization of `degOneRingelTilting Delta Nabla` as the conjunction of
`degOneStandardCriterion Nabla` and `degOneCostandardCriterion Delta`. -/
@[simp, grind =]
theorem prop_degOneRingelTilting_iff {Delta Nabla : ObjectProperty C} {M : C} :
    degOneRingelTilting Delta Nabla M ↔
      degOneStandardCriterion Nabla M ∧ degOneCostandardCriterion Delta M := Iff.rfl

/-- Every costandard-acyclic object satisfies the degree-`1` standard criterion. -/
theorem costandardAcyclic_le_degOneStandardCriterion (Nabla : ObjectProperty C) :
    costandardAcyclic Nabla ≤ degOneStandardCriterion Nabla :=
  fun _ hM _ hY f ↦ (hM hY).eq_zero_one f

/-- Every standard-acyclic object satisfies the degree-`1` costandard criterion. -/
theorem standardAcyclic_le_degOneCostandardCriterion (Delta : ObjectProperty C) :
    standardAcyclic Delta ≤ degOneCostandardCriterion Delta :=
  fun _ hM _ hX f ↦ (hM hX).eq_zero_one f

/-- Every Ringel tilting object satisfies the degree-`1` Ringel tilting criterion. -/
theorem ringelTilting_le_degOneRingelTilting (Delta Nabla : ObjectProperty C) :
    ringelTilting Delta Nabla ≤ degOneRingelTilting Delta Nabla :=
  inf_le_inf (costandardAcyclic_le_degOneStandardCriterion Nabla)
    (standardAcyclic_le_degOneCostandardCriterion Delta)

end CoreDefs

/-! ### 2. Closure under zero objects, isomorphisms, retracts, and biproducts -/

private lemma eq_zero_of_retract_left {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]
    {M N W : C} (r : Retract M N) (hN : ∀ (g : N ⟶ W), g = 0) (f : M ⟶ W) : f = 0 := by
  rw [← Category.id_comp f, ← r.retract, Category.assoc, hN (r.r ≫ f), Limits.comp_zero]

section RetractAndZeroClosure

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] [HasShift C ℤ]

private lemma eq_zero_of_retract_shift_right {X M N : C} (r : Retract M N) (n : ℤ)
    (hN : ∀ (g : X ⟶ N⟦n⟧), g = 0) (f : X ⟶ M⟦n⟧) : f = 0 := by
  calc
    f = f ≫ 𝟙 (M⟦n⟧) := (Category.comp_id f).symm
    _ = f ≫ (shiftFunctor C n).map (𝟙 M) := by rw [(shiftFunctor C n).map_id]
    _ = f ≫ (shiftFunctor C n).map (r.i ≫ r.r) := by rw [r.retract]
    _ = (f ≫ (shiftFunctor C n).map r.i) ≫ (shiftFunctor C n).map r.r := by
      rw [Functor.map_comp, Category.assoc]
    _ = 0 ≫ (shiftFunctor C n).map r.r := by rw [hN (f ≫ (shiftFunctor C n).map r.i)]
    _ = 0 := Limits.zero_comp

/-- Positive shift-orthogonality descends along retracts in the left variable. -/
theorem IsPosShiftOrthogonal.of_retract_left {X X' Y : C} (r : Retract X X')
    (h : IsPosShiftOrthogonal X' Y) : IsPosShiftOrthogonal X Y :=
  fun n hn f ↦ eq_zero_of_retract_left r (h n hn) f

/-- Positive shift-orthogonality descends along retracts in the right variable. -/
theorem IsPosShiftOrthogonal.of_retract_right {X Y Y' : C} (r : Retract Y Y')
    (h : IsPosShiftOrthogonal X Y') : IsPosShiftOrthogonal X Y :=
  fun n hn f ↦ eq_zero_of_retract_shift_right r n (h n hn) f

/-- Positive shift-orthogonality is preserved along isomorphisms in both arguments. -/
theorem IsPosShiftOrthogonal.of_iso {X X' Y Y' : C} (e₁ : X ≅ X') (e₂ : Y ≅ Y')
    (h : IsPosShiftOrthogonal X Y) : IsPosShiftOrthogonal X' Y' :=
  (h.of_retract_left e₁.symm.retract).of_retract_right e₂.symm.retract

/-- Positive shift-orthogonality is invariant under isomorphisms in both arguments. -/
theorem isPosShiftOrthogonal_congr {X X' Y Y' : C} (e₁ : X ≅ X') (e₂ : Y ≅ Y') :
    IsPosShiftOrthogonal X Y ↔ IsPosShiftOrthogonal X' Y' :=
  ⟨fun h ↦ h.of_iso e₁ e₂, fun h ↦ h.of_iso e₁.symm e₂.symm⟩

/-- `costandardAcyclic Nabla` is closed under categorical retracts. -/
theorem costandardAcyclic_of_retract {Nabla : ObjectProperty C} {M N : C}
    (r : Retract M N) (hN : costandardAcyclic Nabla N) : costandardAcyclic Nabla M :=
  fun _ hY ↦ (hN hY).of_retract_left r

/-- `standardAcyclic Delta` is closed under categorical retracts. -/
theorem standardAcyclic_of_retract {Delta : ObjectProperty C} {M N : C}
    (r : Retract M N) (hN : standardAcyclic Delta N) : standardAcyclic Delta M :=
  fun _ hX ↦ (hN hX).of_retract_right r

/-- `ringelTilting Delta Nabla` is closed under categorical retracts. -/
theorem ringelTilting_of_retract {Delta Nabla : ObjectProperty C} {M N : C}
    (r : Retract M N) (hN : ringelTilting Delta Nabla N) : ringelTilting Delta Nabla M :=
  ⟨costandardAcyclic_of_retract r hN.1, standardAcyclic_of_retract r hN.2⟩

/-- `degOneStandardCriterion Nabla` is closed under categorical retracts. -/
theorem degOneStandardCriterion_of_retract {Nabla : ObjectProperty C} {M N : C}
    (r : Retract M N) (hN : degOneStandardCriterion Nabla N) : degOneStandardCriterion Nabla M :=
  fun _ hY f ↦ eq_zero_of_retract_left r (hN hY) f

/-- `degOneCostandardCriterion Delta` is closed under categorical retracts. -/
theorem degOneCostandardCriterion_of_retract {Delta : ObjectProperty C} {M N : C}
    (r : Retract M N) (hN : degOneCostandardCriterion Delta N) :
    degOneCostandardCriterion Delta M :=
  fun _ hX f ↦ eq_zero_of_retract_shift_right r 1 (hN hX) f

/-- `degOneRingelTilting Delta Nabla` is closed under categorical retracts. -/
theorem degOneRingelTilting_of_retract {Delta Nabla : ObjectProperty C} {M N : C}
    (r : Retract M N) (hN : degOneRingelTilting Delta Nabla N) :
    degOneRingelTilting Delta Nabla M :=
  ⟨degOneStandardCriterion_of_retract r hN.1, degOneCostandardCriterion_of_retract r hN.2⟩

/-- `costandardAcyclic Nabla` is stable under retracts. -/
instance instIsStableUnderRetractsCostandardAcyclic (Nabla : ObjectProperty C) :
    (costandardAcyclic Nabla).IsStableUnderRetracts := ⟨costandardAcyclic_of_retract⟩

/-- `standardAcyclic Delta` is stable under retracts. -/
instance instIsStableUnderRetractsStandardAcyclic (Delta : ObjectProperty C) :
    (standardAcyclic Delta).IsStableUnderRetracts := ⟨standardAcyclic_of_retract⟩

/-- `ringelTilting Delta Nabla` is stable under retracts. -/
instance instIsStableUnderRetractsRingelTilting (Delta Nabla : ObjectProperty C) :
    (ringelTilting Delta Nabla).IsStableUnderRetracts := ⟨ringelTilting_of_retract⟩

/-- `degOneStandardCriterion Nabla` is stable under retracts. -/
instance instIsStableUnderRetractsDegOneStandardCriterion (Nabla : ObjectProperty C) :
    (degOneStandardCriterion Nabla).IsStableUnderRetracts := ⟨degOneStandardCriterion_of_retract⟩

/-- `degOneCostandardCriterion Delta` is stable under retracts. -/
instance instIsStableUnderRetractsDegOneCostandardCriterion (Delta : ObjectProperty C) :
    (degOneCostandardCriterion Delta).IsStableUnderRetracts :=
  ⟨degOneCostandardCriterion_of_retract⟩

/-- `degOneRingelTilting Delta Nabla` is stable under retracts. -/
instance instIsStableUnderRetractsDegOneRingelTilting (Delta Nabla : ObjectProperty C) :
    (degOneRingelTilting Delta Nabla).IsStableUnderRetracts := ⟨degOneRingelTilting_of_retract⟩

/-- `costandardAcyclic Nabla` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsCostandardAcyclic (Nabla : ObjectProperty C) :
    (costandardAcyclic Nabla).IsClosedUnderIsomorphisms := inferInstance

/-- `standardAcyclic Delta` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsStandardAcyclic (Delta : ObjectProperty C) :
    (standardAcyclic Delta).IsClosedUnderIsomorphisms := inferInstance

/-- `ringelTilting Delta Nabla` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsRingelTilting (Delta Nabla : ObjectProperty C) :
    (ringelTilting Delta Nabla).IsClosedUnderIsomorphisms := inferInstance

/-- `degOneStandardCriterion Nabla` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsDegOneStandardCriterion (Nabla : ObjectProperty C) :
    (degOneStandardCriterion Nabla).IsClosedUnderIsomorphisms := inferInstance

/-- `degOneCostandardCriterion Delta` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsDegOneCostandardCriterion (Delta : ObjectProperty C) :
    (degOneCostandardCriterion Delta).IsClosedUnderIsomorphisms := inferInstance

/-- `degOneRingelTilting Delta Nabla` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsDegOneRingelTilting (Delta Nabla : ObjectProperty C) :
    (degOneRingelTilting Delta Nabla).IsClosedUnderIsomorphisms := inferInstance

/-- Every zero object is costandard-acyclic. -/
theorem costandardAcyclic_of_isZero {Nabla : ObjectProperty C} {Z : C}
    (hZ : Limits.IsZero Z) : costandardAcyclic Nabla Z :=
  fun _ _ _ _ f ↦ hZ.eq_of_src f 0

/-- Every zero object satisfies the degree-`1` standard criterion. -/
theorem degOneStandardCriterion_of_isZero {Nabla : ObjectProperty C} {Z : C}
    (hZ : Limits.IsZero Z) : degOneStandardCriterion Nabla Z :=
  fun _ _ f ↦ hZ.eq_of_src f 0

/-- Binary biproduct characterization of `costandardAcyclic Nabla`. -/
theorem costandardAcyclic_biprod_iff {Nabla : ObjectProperty C} {M₁ M₂ : C}
    [Limits.HasBinaryBiproduct M₁ M₂] :
    costandardAcyclic Nabla (M₁ ⊞ M₂) ↔
      costandardAcyclic Nabla M₁ ∧ costandardAcyclic Nabla M₂ :=
  ⟨fun h ↦ ⟨ObjectProperty.IsStableUnderRetracts.of_biprod_left _ h,
    ObjectProperty.IsStableUnderRetracts.of_biprod_right _ h⟩,
    fun ⟨h₁, h₂⟩ _ hY n hn f ↦ Limits.biprod.hom_ext' _ _
      (by simp [h₁ hY n hn (Limits.biprod.inl ≫ f)])
      (by simp [h₂ hY n hn (Limits.biprod.inr ≫ f)])⟩

/-- Binary biproduct characterization of `degOneStandardCriterion Nabla`. -/
theorem degOneStandardCriterion_biprod_iff {Nabla : ObjectProperty C} {M₁ M₂ : C}
    [Limits.HasBinaryBiproduct M₁ M₂] :
    degOneStandardCriterion Nabla (M₁ ⊞ M₂) ↔
      degOneStandardCriterion Nabla M₁ ∧ degOneStandardCriterion Nabla M₂ :=
  ⟨fun h ↦ ⟨ObjectProperty.IsStableUnderRetracts.of_biprod_left _ h,
    ObjectProperty.IsStableUnderRetracts.of_biprod_right _ h⟩,
    fun ⟨h₁, h₂⟩ _ hY f ↦ Limits.biprod.hom_ext' _ _
      (by simp [h₁ hY (Limits.biprod.inl ≫ f)])
      (by simp [h₂ hY (Limits.biprod.inr ≫ f)])⟩

/-- Indexed biproduct characterization of `costandardAcyclic Nabla`. -/
theorem costandardAcyclic_biproduct_iff {Nabla : ObjectProperty C} {J : Type*} (F : J → C)
    [Limits.HasBiproduct F] :
    costandardAcyclic Nabla (⨁ F) ↔ ∀ j, costandardAcyclic Nabla (F j) :=
  ⟨fun h j ↦ ObjectProperty.IsStableUnderRetracts.of_biproduct _ F h j,
    fun h _ hY n hn f ↦
      Limits.biproduct.hom_ext' _ _ fun j ↦ by simp [h j hY n hn (Limits.biproduct.ι F j ≫ f)]⟩

/-- Indexed biproduct characterization of `degOneStandardCriterion Nabla`. -/
theorem degOneStandardCriterion_biproduct_iff {Nabla : ObjectProperty C} {J : Type*} (F : J → C)
    [Limits.HasBiproduct F] :
    degOneStandardCriterion Nabla (⨁ F) ↔ ∀ j, degOneStandardCriterion Nabla (F j) :=
  ⟨fun h j ↦ ObjectProperty.IsStableUnderRetracts.of_biproduct _ F h j,
    fun h _ hY f ↦
      Limits.biproduct.hom_ext' _ _ fun j ↦ by simp [h j hY (Limits.biproduct.ι F j ≫ f)]⟩

section ShiftPreservesZero

variable [∀ (n : ℤ), (shiftFunctor C n).PreservesZeroMorphisms]

/-- When all shifts preserve zero morphisms, every zero object is standard-acyclic. -/
theorem standardAcyclic_of_isZero {Delta : ObjectProperty C} {Z : C}
    (hZ : Limits.IsZero Z) : standardAcyclic Delta Z :=
  fun _ _ n _ f ↦ ((shiftFunctor C n).map_isZero hZ).eq_of_tgt f 0

/-- When all shifts preserve zero morphisms, every zero object is a Ringel tilting object. -/
theorem ringelTilting_of_isZero {Delta Nabla : ObjectProperty C} {Z : C}
    (hZ : Limits.IsZero Z) : ringelTilting Delta Nabla Z :=
  ⟨costandardAcyclic_of_isZero hZ, standardAcyclic_of_isZero hZ⟩

/-- When all shifts preserve zero morphisms, every zero object satisfies the degree-`1` costandard
criterion. -/
theorem degOneCostandardCriterion_of_isZero {Delta : ObjectProperty C} {Z : C}
    (hZ : Limits.IsZero Z) : degOneCostandardCriterion Delta Z :=
  fun _ _ f ↦ ((shiftFunctor C (1 : ℤ)).map_isZero hZ).eq_of_tgt f 0

/-- When all shifts preserve zero morphisms, every zero object satisfies the degree-`1` Ringel
tilting criterion. -/
theorem degOneRingelTilting_of_isZero {Delta Nabla : ObjectProperty C} {Z : C}
    (hZ : Limits.IsZero Z) : degOneRingelTilting Delta Nabla Z :=
  ⟨degOneStandardCriterion_of_isZero hZ, degOneCostandardCriterion_of_isZero hZ⟩

end ShiftPreservesZero

section HasZeroObject

variable [Limits.HasZeroObject C]

/-- `costandardAcyclic Nabla` contains the zero object. -/
instance instContainsZeroCostandardAcyclic (Nabla : ObjectProperty C) :
    (costandardAcyclic Nabla).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero C, costandardAcyclic_of_isZero (Limits.isZero_zero C)⟩

/-- `degOneStandardCriterion Nabla` contains the zero object. -/
instance instContainsZeroDegOneStandardCriterion (Nabla : ObjectProperty C) :
    (degOneStandardCriterion Nabla).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero C, degOneStandardCriterion_of_isZero (Limits.isZero_zero C)⟩

section ShiftPreservesZeroObject

variable [∀ (n : ℤ), (shiftFunctor C n).PreservesZeroMorphisms]

/-- `standardAcyclic Delta` contains the zero object when shifts preserve zero morphisms. -/
instance instContainsZeroStandardAcyclic (Delta : ObjectProperty C) :
    (standardAcyclic Delta).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero C, standardAcyclic_of_isZero (Limits.isZero_zero C)⟩

/-- `ringelTilting Delta Nabla` contains the zero object when shifts preserve zero morphisms. -/
instance instContainsZeroRingelTilting (Delta Nabla : ObjectProperty C) :
    (ringelTilting Delta Nabla).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero C, ringelTilting_of_isZero (Limits.isZero_zero C)⟩

/-- `degOneCostandardCriterion Delta` contains the zero object when shifts preserve zero
morphisms. -/
instance instContainsZeroDegOneCostandardCriterion (Delta : ObjectProperty C) :
    (degOneCostandardCriterion Delta).ContainsZero where
  exists_zero :=
    ⟨0, Limits.isZero_zero C, degOneCostandardCriterion_of_isZero (Limits.isZero_zero C)⟩

/-- `degOneRingelTilting Delta Nabla` contains the zero object when shifts preserve zero
morphisms. -/
instance instContainsZeroDegOneRingelTilting (Delta Nabla : ObjectProperty C) :
    (degOneRingelTilting Delta Nabla).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero C, degOneRingelTilting_of_isZero (Limits.isZero_zero C)⟩

end ShiftPreservesZeroObject

end HasZeroObject

end RetractAndZeroClosure

section AdditiveBiproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive]

private lemma eq_zero_to_shift_biprod {X M₁ M₂ : C} [Limits.HasBinaryBiproduct M₁ M₂] (n : ℤ)
    (h₁ : ∀ (g : X ⟶ M₁⟦n⟧), g = 0) (h₂ : ∀ (g : X ⟶ M₂⟦n⟧), g = 0)
    (f : X ⟶ (M₁ ⊞ M₂)⟦n⟧) : f = 0 := by
  calc
    f = f ≫ 𝟙 ((M₁ ⊞ M₂)⟦n⟧) := (Category.comp_id f).symm
    _ = f ≫ (shiftFunctor C n).map (𝟙 (M₁ ⊞ M₂)) := by rw [(shiftFunctor C n).map_id]
    _ = f ≫ (shiftFunctor C n).map
          (Limits.biprod.fst ≫ Limits.biprod.inl + Limits.biprod.snd ≫ Limits.biprod.inr) := by
      rw [Limits.biprod.total]
    _ = (f ≫ (shiftFunctor C n).map Limits.biprod.fst) ≫ (shiftFunctor C n).map Limits.biprod.inl +
        (f ≫ (shiftFunctor C n).map Limits.biprod.snd) ≫
          (shiftFunctor C n).map Limits.biprod.inr := by
      rw [Functor.map_add, Preadditive.comp_add, Functor.map_comp, Functor.map_comp,
        Category.assoc, Category.assoc]
    _ = 0 := by simp [h₁ _, h₂ _]

private lemma eq_zero_to_shift_biproduct {J : Type*} [Finite J] (F : J → C)
    [Limits.HasBiproduct F] {X : C} (n : ℤ)
    (h : ∀ j (g : X ⟶ (F j)⟦n⟧), g = 0) (f : X ⟶ (⨁ F)⟦n⟧) : f = 0 := by
  cases nonempty_fintype J
  calc
    f = f ≫ 𝟙 ((⨁ F)⟦n⟧) := (Category.comp_id f).symm
    _ = f ≫ (shiftFunctor C n).map (𝟙 (⨁ F)) := by rw [(shiftFunctor C n).map_id]
    _ = f ≫ (shiftFunctor C n).map
          (∑ j : J, Limits.biproduct.π F j ≫ Limits.biproduct.ι F j) := by
      rw [Limits.biproduct.total]
    _ = ∑ j : J, (f ≫ (shiftFunctor C n).map (Limits.biproduct.π F j)) ≫
          (shiftFunctor C n).map (Limits.biproduct.ι F j) := by
      rw [Functor.map_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Functor.map_comp, Category.assoc]
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [h j _]

/-- Binary biproduct characterization of `standardAcyclic Delta` in a preadditive category with
additive shifts. -/
theorem standardAcyclic_biprod_iff {Delta : ObjectProperty C} {M₁ M₂ : C}
    [Limits.HasBinaryBiproduct M₁ M₂] :
    standardAcyclic Delta (M₁ ⊞ M₂) ↔ standardAcyclic Delta M₁ ∧ standardAcyclic Delta M₂ :=
  ⟨fun h ↦ ⟨ObjectProperty.IsStableUnderRetracts.of_biprod_left _ h,
    ObjectProperty.IsStableUnderRetracts.of_biprod_right _ h⟩,
    fun ⟨h₁, h₂⟩ _ hX n hn f ↦ eq_zero_to_shift_biprod n (h₁ hX n hn) (h₂ hX n hn) f⟩

/-- Binary biproduct characterization of `ringelTilting Delta Nabla` in a preadditive category with
additive shifts. -/
theorem ringelTilting_biprod_iff {Delta Nabla : ObjectProperty C} {M₁ M₂ : C}
    [Limits.HasBinaryBiproduct M₁ M₂] :
    ringelTilting Delta Nabla (M₁ ⊞ M₂) ↔
      ringelTilting Delta Nabla M₁ ∧ ringelTilting Delta Nabla M₂ := by
  rw [prop_ringelTilting_iff, prop_ringelTilting_iff, prop_ringelTilting_iff,
    costandardAcyclic_biprod_iff, standardAcyclic_biprod_iff]
  exact and_and_and_comm

/-- Binary biproduct characterization of `degOneCostandardCriterion Delta` in a preadditive category
with additive shifts. -/
theorem degOneCostandardCriterion_biprod_iff {Delta : ObjectProperty C} {M₁ M₂ : C}
    [Limits.HasBinaryBiproduct M₁ M₂] :
    degOneCostandardCriterion Delta (M₁ ⊞ M₂) ↔
      degOneCostandardCriterion Delta M₁ ∧ degOneCostandardCriterion Delta M₂ :=
  ⟨fun h ↦ ⟨ObjectProperty.IsStableUnderRetracts.of_biprod_left _ h,
    ObjectProperty.IsStableUnderRetracts.of_biprod_right _ h⟩,
    fun ⟨h₁, h₂⟩ _ hX f ↦ eq_zero_to_shift_biprod 1 (h₁ hX) (h₂ hX) f⟩

/-- Binary biproduct characterization of `degOneRingelTilting Delta Nabla` in a preadditive category
with additive shifts. -/
theorem degOneRingelTilting_biprod_iff {Delta Nabla : ObjectProperty C} {M₁ M₂ : C}
    [Limits.HasBinaryBiproduct M₁ M₂] :
    degOneRingelTilting Delta Nabla (M₁ ⊞ M₂) ↔
      degOneRingelTilting Delta Nabla M₁ ∧ degOneRingelTilting Delta Nabla M₂ := by
  rw [prop_degOneRingelTilting_iff, prop_degOneRingelTilting_iff, prop_degOneRingelTilting_iff,
    degOneStandardCriterion_biprod_iff, degOneCostandardCriterion_biprod_iff]
  exact and_and_and_comm

/-- Finite biproduct characterization of `standardAcyclic Delta` in a preadditive category with
additive shifts. -/
theorem standardAcyclic_biproduct_iff {Delta : ObjectProperty C} {J : Type*} [Finite J]
    (F : J → C) [Limits.HasBiproduct F] :
    standardAcyclic Delta (⨁ F) ↔ ∀ j, standardAcyclic Delta (F j) :=
  ⟨fun h j ↦ ObjectProperty.IsStableUnderRetracts.of_biproduct _ F h j,
    fun h _ hX n hn f ↦ eq_zero_to_shift_biproduct F n (fun j ↦ h j hX n hn) f⟩

/-- Finite biproduct characterization of `ringelTilting Delta Nabla` in a preadditive category with
additive shifts. -/
theorem ringelTilting_biproduct_iff {Delta Nabla : ObjectProperty C} {J : Type*} [Finite J]
    (F : J → C) [Limits.HasBiproduct F] :
    ringelTilting Delta Nabla (⨁ F) ↔ ∀ j, ringelTilting Delta Nabla (F j) := by
  rw [prop_ringelTilting_iff, costandardAcyclic_biproduct_iff, standardAcyclic_biproduct_iff,
    ← forall_and]
  rfl

/-- Finite biproduct characterization of `degOneCostandardCriterion Delta` in a preadditive category
with additive shifts. -/
theorem degOneCostandardCriterion_biproduct_iff {Delta : ObjectProperty C} {J : Type*} [Finite J]
    (F : J → C) [Limits.HasBiproduct F] :
    degOneCostandardCriterion Delta (⨁ F) ↔ ∀ j, degOneCostandardCriterion Delta (F j) :=
  ⟨fun h j ↦ ObjectProperty.IsStableUnderRetracts.of_biproduct _ F h j,
    fun h _ hX f ↦ eq_zero_to_shift_biproduct F 1 (fun j ↦ h j hX) f⟩

/-- Finite biproduct characterization of `degOneRingelTilting Delta Nabla` in a preadditive category
with additive shifts. -/
theorem degOneRingelTilting_biproduct_iff {Delta Nabla : ObjectProperty C} {J : Type*} [Finite J]
    (F : J → C) [Limits.HasBiproduct F] :
    degOneRingelTilting Delta Nabla (⨁ F) ↔ ∀ j, degOneRingelTilting Delta Nabla (F j) := by
  rw [prop_degOneRingelTilting_iff, degOneStandardCriterion_biproduct_iff,
    degOneCostandardCriterion_biproduct_iff, ← forall_and]
  rfl

end AdditiveBiproducts

end CategoryTheory
