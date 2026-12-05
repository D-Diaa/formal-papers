module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
public import TauCeti.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic

/-!
# Right, Left, and Positive `Ext`-Orthogonal Object Classes

This module develops right, left, and positive `Ext`-orthogonal object classes in abelian
categories with `Ext`-groups, together with their closure properties, degree-`0` identifications,
invariance under `TauCeti.additiveClosure`, and dimension-bounded quotient/subobject and shift
closures.

## Main declarations

* `CategoryTheory.ObjectProperty.extRightOrthogonal`, `posExtRightOrthogonal`,
  `posExtLeftOrthogonal`, `extRightOrthogonalObj`, `posExtRightOrthogonalObj`,
  `extLeftOrthogonalObj`, `posExtLeftOrthogonalObj`: right, left, and positive `Ext`-orthogonals.
* `CategoryTheory.ObjectProperty.extRightOrthogonal_zero_eq_rightOrthogonal`,
  `extLeftOrthogonal_zero_eq_leftOrthogonal`: degree-`0` identifications with `Hom`-orthogonals.
* `CategoryTheory.ObjectProperty.extRightOrthogonal_additiveClosure`,
  `extLeftOrthogonal_additiveClosure`, `posExtRightOrthogonal_additiveClosure`,
  `posExtLeftOrthogonal_additiveClosure`: invariance of `Ext`-orthogonals under
  `TauCeti.additiveClosure`.
* `CategoryTheory.ObjectProperty.extRightOrthogonal_X₃_of_shortExact_of_hasProjectiveDimensionLE`,
  `isClosedUnderQuotients_extRightOrthogonalObj_one`,
  `extLeftOrthogonal_X₁_of_shortExact_of_hasInjectiveDimensionLE`,
  `isClosedUnderSubobjects_extLeftOrthogonalObj_one`, `posExtRightOrthogonal_X₃_of_shortExact`,
  `posExtLeftOrthogonal_X₁_of_shortExact`: dimension-bounded quotient/subobject closure and
  unconditional cokernel/kernel shift closure.
-/

@[expose] public section

universe w v u

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

namespace CategoryTheory.ObjectProperty

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti ZeroObject

section ExtOrthogonal

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The degree-`n` right `Ext`-orthogonal $\mathcal{P}^{\perp_n}$ of `P : ObjectProperty C`. -/
def extRightOrthogonal (P : ObjectProperty C) (n : ℕ) : ObjectProperty C :=
  fun Y ↦ ∀ ⦃X : C⦄, P X → ∀ e : Ext.{w} X Y n, e = 0

/-- Definitional equation for `extRightOrthogonal`. -/
lemma extRightOrthogonal_def (P : ObjectProperty C) (n : ℕ) :
    P.extRightOrthogonal n = fun Y ↦ ∀ ⦃X : C⦄, P X → ∀ e : Ext.{w} X Y n, e = 0 := rfl

/-- Membership characterization for `P.extRightOrthogonal n`. -/
@[simp, grind =] lemma extRightOrthogonal_iff (P : ObjectProperty C) (n : ℕ) (Y : C) :
    P.extRightOrthogonal n Y ↔ ∀ ⦃X : C⦄, P X → ∀ e : Ext.{w} X Y n, e = 0 := Iff.rfl

/-- The positive right `Ext`-orthogonal $\mathcal{P}^{\perp_{>0}}$ of `P : ObjectProperty C`. -/
def posExtRightOrthogonal (P : ObjectProperty C) : ObjectProperty C :=
  fun Y ↦ ∀ (k : ℕ) ⦃X : C⦄, P X → ∀ e : Ext.{w} X Y (k + 1), e = 0

/-- Definitional equation for `posExtRightOrthogonal`. -/
lemma posExtRightOrthogonal_def (P : ObjectProperty C) :
    P.posExtRightOrthogonal = fun Y ↦ ∀ (k : ℕ) ⦃X : C⦄, P X → ∀ e : Ext.{w} X Y (k + 1), e = 0 :=
  rfl

/-- Membership characterization for `P.posExtRightOrthogonal`. -/
@[simp, grind =] lemma posExtRightOrthogonal_iff (P : ObjectProperty C) (Y : C) :
    P.posExtRightOrthogonal Y ↔ ∀ (k : ℕ) ⦃X : C⦄, P X → ∀ e : Ext.{w} X Y (k + 1), e = 0 := Iff.rfl

/-- `P.posExtRightOrthogonal` is the infimum of `P.extRightOrthogonal (k + 1)` over `k : ℕ`. -/
theorem posExtRightOrthogonal_eq_iInf (P : ObjectProperty C) :
    P.posExtRightOrthogonal = ⨅ k : ℕ, P.extRightOrthogonal (k + 1) := by ext Y; simp

/-- The positive left `Ext`-orthogonal ${}^{\perp_{>0}}\mathcal{P}$ of `P : ObjectProperty C`. -/
def posExtLeftOrthogonal (P : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∀ (k : ℕ) ⦃Y : C⦄, P Y → ∀ e : Ext.{w} X Y (k + 1), e = 0

/-- Definitional equation for `posExtLeftOrthogonal`. -/
lemma posExtLeftOrthogonal_def (P : ObjectProperty C) :
    P.posExtLeftOrthogonal =
      fun X ↦ ∀ (k : ℕ) ⦃Y : C⦄, P Y → ∀ e : Ext.{w} X Y (k + 1), e = 0 := rfl

/-- Membership characterization for `P.posExtLeftOrthogonal`. -/
@[simp, grind =] lemma posExtLeftOrthogonal_iff (P : ObjectProperty C) (X : C) :
    P.posExtLeftOrthogonal X ↔ ∀ (k : ℕ) ⦃Y : C⦄, P Y → ∀ e : Ext.{w} X Y (k + 1), e = 0 := Iff.rfl

/-- `P.posExtLeftOrthogonal` is the infimum of `P.extLeftOrthogonal (k + 1)` over `k : ℕ`. -/
theorem posExtLeftOrthogonal_eq_iInf (P : ObjectProperty C) :
    P.posExtLeftOrthogonal = ⨅ k : ℕ, P.extLeftOrthogonal (k + 1) := by
  ext X; simp [extLeftOrthogonal_iff]

section ClosureInstances

variable (P : ObjectProperty C) (n : ℕ)

/-- Every right `Ext`-orthogonal contains a zero object. -/
instance instContainsZeroExtRightOrthogonal : (P.extRightOrthogonal n).ContainsZero :=
  ⟨0, isZero_zero C, fun _ _ _ ↦ (subsingleton_ext_of_isZero_right _ (isZero_zero C) n).elim _ _⟩

/-- Every positive right `Ext`-orthogonal contains a zero object. -/
instance instContainsZeroPosExtRightOrthogonal : P.posExtRightOrthogonal.ContainsZero :=
  ⟨0, isZero_zero C, fun k _ _ _ ↦
    (subsingleton_ext_of_isZero_right _ (isZero_zero C) (k + 1)).elim _ _⟩

/-- Every positive left `Ext`-orthogonal contains a zero object. -/
instance instContainsZeroPosExtLeftOrthogonal : P.posExtLeftOrthogonal.ContainsZero :=
  ⟨0, isZero_zero C, fun k _ _ _ ↦
    (subsingleton_ext_of_isZero_left (isZero_zero C) _ (k + 1)).elim _ _⟩

/-- Every right `Ext`-orthogonal is stable under retracts. -/
instance instIsStableUnderRetractsExtRightOrthogonal :
    (P.extRightOrthogonal n).IsStableUnderRetracts where
  of_retract r hY₂ X hX e := by
    rw [← e.comp_mk₀_id, ← r.retract, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
      hY₂ hX (e.comp (Ext.mk₀ r.i) (add_zero n)), Ext.zero_comp]

/-- Every left `Ext`-orthogonal is stable under retracts. -/
instance instIsStableUnderRetractsExtLeftOrthogonal :
    (P.extLeftOrthogonal n).IsStableUnderRetracts where
  of_retract r hX₂ := by
    rw [extLeftOrthogonal_iff] at hX₂ ⊢; intro Y hY e
    rw [← e.mk₀_id_comp, ← r.retract, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      hX₂ hY ((Ext.mk₀ r.r).comp e (zero_add n)), Ext.comp_zero]

/-- Every positive right `Ext`-orthogonal is stable under retracts. -/
instance instIsStableUnderRetractsPosExtRightOrthogonal :
    P.posExtRightOrthogonal.IsStableUnderRetracts where
  of_retract r hY := by
    rw [posExtRightOrthogonal_eq_iInf] at hY ⊢; exact IsStableUnderRetracts.of_retract r hY

/-- Every positive left `Ext`-orthogonal is stable under retracts. -/
instance instIsStableUnderRetractsPosExtLeftOrthogonal :
    P.posExtLeftOrthogonal.IsStableUnderRetracts where
  of_retract r hX := by
    rw [posExtLeftOrthogonal_eq_iInf] at hX ⊢; exact IsStableUnderRetracts.of_retract r hX

/-- Every right `Ext`-orthogonal is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsExtRightOrthogonal :
    (P.extRightOrthogonal n).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ X hX e := by
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ X hS e (h₃ hX _); rw [h₁ hX y, Ext.zero_comp]

/-- Every left `Ext`-orthogonal is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsExtLeftOrthogonal :
    (P.extLeftOrthogonal n).IsClosedUnderExtensions :=
  (ExactStructure.isExtensionClosed_abelian_iff _).mp (P.isExtensionClosed_extLeftOrthogonal n)

/-- Every positive right `Ext`-orthogonal is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsPosExtRightOrthogonal :
    P.posExtRightOrthogonal.IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ k :=
    (P.extRightOrthogonal (k + 1)).prop_X₂_of_shortExact hS (h₁ k) (h₃ k)

/-- Every positive left `Ext`-orthogonal is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsPosExtLeftOrthogonal :
    P.posExtLeftOrthogonal.IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ k := extLeftOrthogonal_iff.mp
    ((P.extLeftOrthogonal (k + 1)).prop_X₂_of_shortExact hS
      (extLeftOrthogonal_iff.mpr (h₁ k)) (extLeftOrthogonal_iff.mpr (h₃ k)))

/-- Every right `Ext`-orthogonal is closed under binary products. -/
instance instIsClosedUnderBinaryProductsExtRightOrthogonal :
    (P.extRightOrthogonal n).IsClosedUnderBinaryProducts :=
  (P.extRightOrthogonal n).isClosedUnderBinaryProducts_of_prop_biprod fun _ _ h₁ h₂ ↦
    (P.extRightOrthogonal n).prop_biprod h₁ h₂

/-- Every positive right `Ext`-orthogonal is closed under binary products. -/
instance instIsClosedUnderBinaryProductsPosExtRightOrthogonal :
    P.posExtRightOrthogonal.IsClosedUnderBinaryProducts :=
  P.posExtRightOrthogonal.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ h₁ h₂ ↦
    P.posExtRightOrthogonal.prop_biprod h₁ h₂

/-- Every positive left `Ext`-orthogonal is closed under binary products. -/
instance instIsClosedUnderBinaryProductsPosExtLeftOrthogonal :
    P.posExtLeftOrthogonal.IsClosedUnderBinaryProducts :=
  P.posExtLeftOrthogonal.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ h₁ h₂ ↦
    P.posExtLeftOrthogonal.prop_biprod h₁ h₂

/-- Every right `Ext`-orthogonal is closed under finite products. -/
instance instIsClosedUnderFiniteProductsExtRightOrthogonal :
    (P.extRightOrthogonal n).IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

/-- Every left `Ext`-orthogonal is closed under finite products. -/
instance instIsClosedUnderFiniteProductsExtLeftOrthogonal :
    (P.extLeftOrthogonal n).IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

/-- Every positive right `Ext`-orthogonal is closed under finite products. -/
instance instIsClosedUnderFiniteProductsPosExtRightOrthogonal :
    P.posExtRightOrthogonal.IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

/-- Every positive left `Ext`-orthogonal is closed under finite products. -/
instance instIsClosedUnderFiniteProductsPosExtLeftOrthogonal :
    P.posExtLeftOrthogonal.IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

end ClosureInstances

/-- Single-object degree-`n` right `Ext`-orthogonal $T^{\perp_n} := \{T\}^{\perp_n}$. -/
def extRightOrthogonalObj (T : C) (n : ℕ) : ObjectProperty C := (singleton T).extRightOrthogonal n

/-- Definitional equation for `extRightOrthogonalObj`. -/
lemma extRightOrthogonalObj_def (T : C) (n : ℕ) :
    extRightOrthogonalObj T n = (singleton T).extRightOrthogonal n := rfl

/-- Membership characterization for `extRightOrthogonalObj T n`. -/
@[simp, grind =] lemma extRightOrthogonalObj_iff (T : C) (n : ℕ) (Y : C) :
    extRightOrthogonalObj T n Y ↔ ∀ e : Ext.{w} T Y n, e = 0 := by simp [extRightOrthogonalObj_def]

/-- `extRightOrthogonalObj T n` contains a zero object. -/
instance instContainsZeroExtRightOrthogonalObj (T : C) (n : ℕ) :
    (extRightOrthogonalObj.{w} T n).ContainsZero :=
  inferInstanceAs ((singleton T).extRightOrthogonal n).ContainsZero

/-- `extRightOrthogonalObj T n` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsExtRightOrthogonalObj (T : C) (n : ℕ) :
    (extRightOrthogonalObj.{w} T n).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((singleton T).extRightOrthogonal n).IsClosedUnderIsomorphisms

/-- `extRightOrthogonalObj T n` is stable under retracts. -/
instance instIsStableUnderRetractsExtRightOrthogonalObj (T : C) (n : ℕ) :
    (extRightOrthogonalObj.{w} T n).IsStableUnderRetracts :=
  inferInstanceAs ((singleton T).extRightOrthogonal n).IsStableUnderRetracts

/-- `extRightOrthogonalObj T n` is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsExtRightOrthogonalObj (T : C) (n : ℕ) :
    (extRightOrthogonalObj.{w} T n).IsClosedUnderExtensions :=
  inferInstanceAs ((singleton T).extRightOrthogonal n).IsClosedUnderExtensions

/-- `extRightOrthogonalObj T n` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsExtRightOrthogonalObj (T : C) (n : ℕ) :
    (extRightOrthogonalObj.{w} T n).IsClosedUnderBinaryProducts :=
  inferInstanceAs ((singleton T).extRightOrthogonal n).IsClosedUnderBinaryProducts

/-- `extRightOrthogonalObj T n` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsExtRightOrthogonalObj (T : C) (n : ℕ) :
    (extRightOrthogonalObj.{w} T n).IsClosedUnderFiniteProducts :=
  inferInstanceAs ((singleton T).extRightOrthogonal n).IsClosedUnderFiniteProducts

/-- Single-object positive right `Ext`-orthogonal $T^{\perp_{>0}} := \{T\}^{\perp_{>0}}$. -/
def posExtRightOrthogonalObj (T : C) : ObjectProperty C := (singleton T).posExtRightOrthogonal

/-- Definitional equation for `posExtRightOrthogonalObj`. -/
lemma posExtRightOrthogonalObj_def (T : C) :
    posExtRightOrthogonalObj T = (singleton T).posExtRightOrthogonal := rfl

/-- Membership characterization for `posExtRightOrthogonalObj T`. -/
@[simp, grind =] lemma posExtRightOrthogonalObj_iff (T : C) (Y : C) :
    posExtRightOrthogonalObj T Y ↔ ∀ (k : ℕ) (e : Ext.{w} T Y (k + 1)), e = 0 := by
  simp [posExtRightOrthogonalObj_def]

/-- `posExtRightOrthogonalObj T` contains a zero object. -/
instance instContainsZeroPosExtRightOrthogonalObj (T : C) :
    (posExtRightOrthogonalObj.{w} T).ContainsZero :=
  inferInstanceAs ((singleton T).posExtRightOrthogonal).ContainsZero

/-- `posExtRightOrthogonalObj T` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsPosExtRightOrthogonalObj (T : C) :
    (posExtRightOrthogonalObj.{w} T).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((singleton T).posExtRightOrthogonal).IsClosedUnderIsomorphisms

/-- `posExtRightOrthogonalObj T` is stable under retracts. -/
instance instIsStableUnderRetractsPosExtRightOrthogonalObj (T : C) :
    (posExtRightOrthogonalObj.{w} T).IsStableUnderRetracts :=
  inferInstanceAs ((singleton T).posExtRightOrthogonal).IsStableUnderRetracts

/-- `posExtRightOrthogonalObj T` is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsPosExtRightOrthogonalObj (T : C) :
    (posExtRightOrthogonalObj.{w} T).IsClosedUnderExtensions :=
  inferInstanceAs ((singleton T).posExtRightOrthogonal).IsClosedUnderExtensions

/-- `posExtRightOrthogonalObj T` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsPosExtRightOrthogonalObj (T : C) :
    (posExtRightOrthogonalObj.{w} T).IsClosedUnderBinaryProducts :=
  inferInstanceAs ((singleton T).posExtRightOrthogonal).IsClosedUnderBinaryProducts

/-- `posExtRightOrthogonalObj T` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsPosExtRightOrthogonalObj (T : C) :
    (posExtRightOrthogonalObj.{w} T).IsClosedUnderFiniteProducts :=
  inferInstanceAs ((singleton T).posExtRightOrthogonal).IsClosedUnderFiniteProducts

/-- Single-object degree-`n` left `Ext`-orthogonal ${}^{\perp_n}T := {}^{\perp_n}\{T\}$. -/
def extLeftOrthogonalObj (T : C) (n : ℕ) : ObjectProperty C := (singleton T).extLeftOrthogonal n

/-- Definitional equation for `extLeftOrthogonalObj`. -/
lemma extLeftOrthogonalObj_def (T : C) (n : ℕ) :
    extLeftOrthogonalObj T n = (singleton T).extLeftOrthogonal n := rfl

/-- Membership characterization for `extLeftOrthogonalObj T n`. -/
@[simp, grind =] lemma extLeftOrthogonalObj_iff (T : C) (n : ℕ) (X : C) :
    extLeftOrthogonalObj T n X ↔ ∀ e : Ext.{w} X T n, e = 0 := by
  simp [extLeftOrthogonalObj_def, extLeftOrthogonal_iff]

/-- `extLeftOrthogonalObj T n` contains a zero object. -/
instance instContainsZeroExtLeftOrthogonalObj (T : C) (n : ℕ) :
    (extLeftOrthogonalObj.{w} T n).ContainsZero :=
  inferInstanceAs ((singleton T).extLeftOrthogonal n).ContainsZero

/-- `extLeftOrthogonalObj T n` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsExtLeftOrthogonalObj (T : C) (n : ℕ) :
    (extLeftOrthogonalObj.{w} T n).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((singleton T).extLeftOrthogonal n).IsClosedUnderIsomorphisms

/-- `extLeftOrthogonalObj T n` is stable under retracts. -/
instance instIsStableUnderRetractsExtLeftOrthogonalObj (T : C) (n : ℕ) :
    (extLeftOrthogonalObj.{w} T n).IsStableUnderRetracts :=
  inferInstanceAs ((singleton T).extLeftOrthogonal n).IsStableUnderRetracts

/-- `extLeftOrthogonalObj T n` is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsExtLeftOrthogonalObj (T : C) (n : ℕ) :
    (extLeftOrthogonalObj.{w} T n).IsClosedUnderExtensions :=
  inferInstanceAs ((singleton T).extLeftOrthogonal n).IsClosedUnderExtensions

/-- `extLeftOrthogonalObj T n` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsExtLeftOrthogonalObj (T : C) (n : ℕ) :
    (extLeftOrthogonalObj.{w} T n).IsClosedUnderBinaryProducts :=
  inferInstanceAs ((singleton T).extLeftOrthogonal n).IsClosedUnderBinaryProducts

/-- `extLeftOrthogonalObj T n` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsExtLeftOrthogonalObj (T : C) (n : ℕ) :
    (extLeftOrthogonalObj.{w} T n).IsClosedUnderFiniteProducts :=
  inferInstanceAs ((singleton T).extLeftOrthogonal n).IsClosedUnderFiniteProducts

/-- Single-object positive left `Ext`-orthogonal ${}^{\perp_{>0}}T := {}^{\perp_{>0}}\{T\}$. -/
def posExtLeftOrthogonalObj (T : C) : ObjectProperty C := (singleton T).posExtLeftOrthogonal

/-- Definitional equation for `posExtLeftOrthogonalObj`. -/
lemma posExtLeftOrthogonalObj_def (T : C) :
    posExtLeftOrthogonalObj T = (singleton T).posExtLeftOrthogonal := rfl

/-- Membership characterization for `posExtLeftOrthogonalObj T`. -/
@[simp, grind =] lemma posExtLeftOrthogonalObj_iff (T : C) (X : C) :
    posExtLeftOrthogonalObj T X ↔ ∀ (k : ℕ) (e : Ext.{w} X T (k + 1)), e = 0 := by
  simp [posExtLeftOrthogonalObj_def]

/-- `posExtLeftOrthogonalObj T` contains a zero object. -/
instance instContainsZeroPosExtLeftOrthogonalObj (T : C) :
    (posExtLeftOrthogonalObj.{w} T).ContainsZero :=
  inferInstanceAs ((singleton T).posExtLeftOrthogonal).ContainsZero

/-- `posExtLeftOrthogonalObj T` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsPosExtLeftOrthogonalObj (T : C) :
    (posExtLeftOrthogonalObj.{w} T).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((singleton T).posExtLeftOrthogonal).IsClosedUnderIsomorphisms

/-- `posExtLeftOrthogonalObj T` is stable under retracts. -/
instance instIsStableUnderRetractsPosExtLeftOrthogonalObj (T : C) :
    (posExtLeftOrthogonalObj.{w} T).IsStableUnderRetracts :=
  inferInstanceAs ((singleton T).posExtLeftOrthogonal).IsStableUnderRetracts

/-- `posExtLeftOrthogonalObj T` is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsPosExtLeftOrthogonalObj (T : C) :
    (posExtLeftOrthogonalObj.{w} T).IsClosedUnderExtensions :=
  inferInstanceAs ((singleton T).posExtLeftOrthogonal).IsClosedUnderExtensions

/-- `posExtLeftOrthogonalObj T` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsPosExtLeftOrthogonalObj (T : C) :
    (posExtLeftOrthogonalObj.{w} T).IsClosedUnderBinaryProducts :=
  inferInstanceAs ((singleton T).posExtLeftOrthogonal).IsClosedUnderBinaryProducts

/-- `posExtLeftOrthogonalObj T` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsPosExtLeftOrthogonalObj (T : C) :
    (posExtLeftOrthogonalObj.{w} T).IsClosedUnderFiniteProducts :=
  inferInstanceAs ((singleton T).posExtLeftOrthogonal).IsClosedUnderFiniteProducts

/-- Every injective object belongs to `P.extRightOrthogonal (k + 1)` for all `k : ℕ`. -/
theorem extRightOrthogonal_of_injective (P : ObjectProperty C) (I : C) [Injective I] (k : ℕ) :
    P.extRightOrthogonal (k + 1) I := fun _ _ e ↦ Ext.eq_zero_of_injective e

/-- Every injective object belongs to `P.posExtRightOrthogonal`. -/
theorem posExtRightOrthogonal_of_injective (P : ObjectProperty C) (I : C) [Injective I] :
    P.posExtRightOrthogonal I := fun k ↦ P.extRightOrthogonal_of_injective I k

/-- Every projective object belongs to `P.posExtLeftOrthogonal`. -/
theorem posExtLeftOrthogonal_of_projective (P : ObjectProperty C) (Q : C) [Projective Q] :
    P.posExtLeftOrthogonal Q :=
  fun k ↦ extLeftOrthogonal_iff.mp (P.extLeftOrthogonal_of_projective Q k)

/-- Contravariance of `extRightOrthogonal` in `P`. -/
theorem extRightOrthogonal_anti {P Q : ObjectProperty C} (hPQ : P ≤ Q) (n : ℕ) :
    Q.extRightOrthogonal n ≤ P.extRightOrthogonal n := fun _ hY X hPX ↦ hY (hPQ X hPX)

/-- Contravariance of `posExtRightOrthogonal` in `P`. -/
theorem posExtRightOrthogonal_anti {P Q : ObjectProperty C} (hPQ : P ≤ Q) :
    Q.posExtRightOrthogonal ≤ P.posExtRightOrthogonal := fun _ hY k X hPX ↦ hY k (hPQ X hPX)

/-- Contravariance of `extLeftOrthogonal` in `P`. -/
theorem extLeftOrthogonal_anti {P Q : ObjectProperty C} (hPQ : P ≤ Q) (n : ℕ) :
    Q.extLeftOrthogonal n ≤ P.extLeftOrthogonal n :=
  fun _ hX ↦ extLeftOrthogonal_iff.mpr fun Y hPY ↦ (extLeftOrthogonal_iff.mp hX) (hPQ Y hPY)

/-- Contravariance of `posExtLeftOrthogonal` in `P`. -/
theorem posExtLeftOrthogonal_anti {P Q : ObjectProperty C} (hPQ : P ≤ Q) :
    Q.posExtLeftOrthogonal ≤ P.posExtLeftOrthogonal := fun _ hX k Y hPY ↦ hX k (hPQ Y hPY)

/-- In degree `0`, `P.extRightOrthogonal 0 = P.rightOrthogonal`. -/
theorem extRightOrthogonal_zero_eq_rightOrthogonal (P : ObjectProperty C) :
    P.extRightOrthogonal 0 = P.rightOrthogonal := by
  ext Y; simp only [extRightOrthogonal_iff, rightOrthogonal_iff]
  exact ⟨fun h X f hX ↦ Ext.addEquiv₀.symm.injective (by simpa using h hX (Ext.mk₀ f)),
    fun h X hX e ↦ Ext.addEquiv₀.injective (by rw [map_zero]; exact h (Ext.addEquiv₀ e) hX)⟩

/-- In degree `0`, `P.extLeftOrthogonal 0 = P.leftOrthogonal`. -/
theorem extLeftOrthogonal_zero_eq_leftOrthogonal (P : ObjectProperty C) :
    P.extLeftOrthogonal 0 = P.leftOrthogonal := by
  ext X; simp only [extLeftOrthogonal_iff, leftOrthogonal_iff]
  exact ⟨fun h Y f hY ↦ Ext.addEquiv₀.symm.injective (by simpa using h hY (Ext.mk₀ f)),
    fun h Y hY e ↦ Ext.addEquiv₀.injective (by rw [map_zero]; exact h (Ext.addEquiv₀ e) hY)⟩

/-- `TauCeti.additiveClosure T` has the same degree-`n` right `Ext`-orthogonal as `T`. -/
theorem extRightOrthogonal_additiveClosure (T : C) (n : ℕ) :
    (additiveClosure T).extRightOrthogonal n = extRightOrthogonalObj T n := by
  ext Y; simp only [extRightOrthogonal_iff, extRightOrthogonalObj_iff]
  exact ⟨fun h ↦ h (additiveClosure_self T), fun h X hX ↦ (extLeftOrthogonalObj_iff Y n X).mp
    (additiveClosure_le_iff.mpr ((extLeftOrthogonalObj_iff Y n T).mpr h) X hX)⟩

/-- `TauCeti.additiveClosure T` has the same degree-`n` left `Ext`-orthogonal as `T`. -/
theorem extLeftOrthogonal_additiveClosure (T : C) (n : ℕ) :
    (additiveClosure T).extLeftOrthogonal n = extLeftOrthogonalObj T n := by
  ext X; simp only [extLeftOrthogonal_iff, extLeftOrthogonalObj_iff]
  exact ⟨fun h ↦ h (additiveClosure_self T), fun h Y hY ↦ (extRightOrthogonalObj_iff X n Y).mp
    (additiveClosure_le_iff.mpr ((extRightOrthogonalObj_iff X n T).mpr h) Y hY)⟩

/-- `TauCeti.additiveClosure T` has the same positive right `Ext`-orthogonal as `T`. -/
theorem posExtRightOrthogonal_additiveClosure (T : C) :
    (additiveClosure T).posExtRightOrthogonal = posExtRightOrthogonalObj T := by
  rw [posExtRightOrthogonal_eq_iInf, posExtRightOrthogonalObj_def, posExtRightOrthogonal_eq_iInf]
  exact iInf_congr fun k ↦ extRightOrthogonal_additiveClosure T (k + 1)

/-- `TauCeti.additiveClosure T` has the same positive left `Ext`-orthogonal as `T`. -/
theorem posExtLeftOrthogonal_additiveClosure (T : C) :
    (additiveClosure T).posExtLeftOrthogonal = posExtLeftOrthogonalObj T := by
  rw [posExtLeftOrthogonal_eq_iInf, posExtLeftOrthogonalObj_def, posExtLeftOrthogonal_eq_iInf]
  exact iInf_congr fun k ↦ extLeftOrthogonal_additiveClosure T (k + 1)

/-- If every object satisfying `P` has projective dimension `≤ d`, then for `k ≥ d` and any short
exact sequence `S`, `P.extRightOrthogonal k S.X₂` implies `P.extRightOrthogonal k S.X₃`. -/
theorem extRightOrthogonal_X₃_of_shortExact_of_hasProjectiveDimensionLE
    {P : ObjectProperty C} {d k : ℕ} (hP : ∀ X, P X → HasProjectiveDimensionLE X d)
    {S : ShortComplex C} (hS : S.ShortExact) (hdk : d ≤ k)
    (h₂ : P.extRightOrthogonal k S.X₂) : P.extRightOrthogonal k S.X₃ := by
  intro X hX e; have := hP X hX
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ X hS e rfl
    (Ext.eq_zero_of_hasProjectiveDimensionLT _ (d + 1) (by lia))
  rw [h₂ hX y, Ext.zero_comp]

/-- When `HasProjectiveDimensionLE T 1`, `extRightOrthogonalObj T 1` is closed under quotients. -/
instance isClosedUnderQuotients_extRightOrthogonalObj_one (T : C)
    [HasProjectiveDimensionLE T 1] : (extRightOrthogonalObj T 1).IsClosedUnderQuotients where
  prop_of_epi g _ hY := extRightOrthogonal_X₃_of_shortExact_of_hasProjectiveDimensionLE
    (P := singleton T) (fun X hX ↦ by obtain rfl := (singleton_iff _ _).mp hX; infer_instance)
    (kernelSequence_shortExact g) le_rfl hY

/-- Dual kernel closure: if every object satisfying `P` has injective dimension `≤ d`, then for
`k ≥ d` and any short exact sequence `S`, `P.extLeftOrthogonal k S.X₂` implies
`P.extLeftOrthogonal k S.X₁`. -/
theorem extLeftOrthogonal_X₁_of_shortExact_of_hasInjectiveDimensionLE
    {P : ObjectProperty C} {d k : ℕ} (hP : ∀ Y, P Y → HasInjectiveDimensionLE Y d)
    {S : ShortComplex C} (hS : S.ShortExact) (hdk : d ≤ k)
    (h₂ : P.extLeftOrthogonal k S.X₂) : P.extLeftOrthogonal k S.X₁ := by
  rw [extLeftOrthogonal_iff] at h₂ ⊢; intro Y hY e; have := hP Y hY
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y e (Nat.add_comm 1 k)
    (Ext.eq_zero_of_hasInjectiveDimensionLT _ (d + 1) (by lia))
  rw [h₂ hY y, Ext.comp_zero]

/-- When `HasInjectiveDimensionLE C₀ 1`, `extLeftOrthogonalObj C₀ 1` is closed under subobjects. -/
instance isClosedUnderSubobjects_extLeftOrthogonalObj_one (C₀ : C)
    [HasInjectiveDimensionLE C₀ 1] : (extLeftOrthogonalObj C₀ 1).IsClosedUnderSubobjects where
  prop_of_mono f _ hY := extLeftOrthogonal_X₁_of_shortExact_of_hasInjectiveDimensionLE
    (P := singleton C₀) (fun Z hZ ↦ by obtain rfl := (singleton_iff _ _).mp hZ; infer_instance)
    (cokernelSequence_shortExact f) le_rfl hY

/-- Unconditional cokernel shift closure of `posExtRightOrthogonal` along short exact sequences. -/
theorem posExtRightOrthogonal_X₃_of_shortExact {P : ObjectProperty C} {S : ShortComplex C}
    (hS : S.ShortExact) (h₁ : P.posExtRightOrthogonal S.X₁)
    (h₂ : P.posExtRightOrthogonal S.X₂) : P.posExtRightOrthogonal S.X₃ := by
  intro k X hX e
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ X hS e rfl (h₁ (k + 1) hX _)
  rw [h₂ k hX y, Ext.zero_comp]

/-- Unconditional kernel shift closure of `posExtLeftOrthogonal` along short exact sequences. -/
theorem posExtLeftOrthogonal_X₁_of_shortExact {P : ObjectProperty C} {S : ShortComplex C}
    (hS : S.ShortExact) (h₂ : P.posExtLeftOrthogonal S.X₂)
    (h₃ : P.posExtLeftOrthogonal S.X₃) : P.posExtLeftOrthogonal S.X₁ := by
  intro k Y hY e
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y e (Nat.add_comm 1 (k + 1))
    (h₃ (k + 1) hY _)
  rw [h₂ k hY y, Ext.comp_zero]

end ExtOrthogonal

end CategoryTheory.ObjectProperty
