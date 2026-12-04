module

public import PaperLib.CategoryTheory.Localization.ObjectProperty.Approximation
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory

import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.ObjectProperty.ClosureShift
import TauCeti.CategoryTheory.Preadditive.EilenbergSwindle

/-!
# Suspended Subcategories, Finite Triangulated Resolutions, and Special Approximations

This module develops the theory of suspended and cosuspended object properties in a
pretriangulated category, finite triangulated resolutions and coresolutions (`triangResLE`,
`triangCoresLE`, `triangRes`, `triangCores`), Wei's shift-union theorem identifying the finite
coresolution hull of a suspended subcategory with its two-sided shift union and proving that it is
a triangulated subcategory without appealing to the octahedral axiom, subcategory-relative ordinary
and special approximations (`IsCovariantlyFiniteIn`, `IsContravariantlyFiniteIn`,
`IsSpeciallyCovariantlyFiniteIn`, `IsSpeciallyContravariantlyFiniteIn`), and Eilenberg's swindle
for intersections of suspended subcategories with retract-stable subcategories.

## Main declarations

- `PaperLib.CategoryTheory.ObjectProperty.IsSuspended`,
  `PaperLib.CategoryTheory.ObjectProperty.IsCosuspended`:
  suspended ($\mathcal{W}[1] \subseteq \mathcal{W}$) and cosuspended
  ($\mathcal{W}[-1] \subseteq \mathcal{W}$) object properties, cone/fiber closure
  (`IsSuspended.isTriangulatedClosed₃`, `IsCosuspended.isTriangulatedClosed₁`), iterated shifts,
  binary biproduct closure and summand cancellation (`IsSuspended.of_biprod_left`), and opposite
  duality (`isSuspended_op_iff`, `isCosuspended_op_iff`).
- `PaperLib.CategoryTheory.ObjectProperty.triangResLE`,
  `PaperLib.CategoryTheory.ObjectProperty.triangCoresLE`,
  `PaperLib.CategoryTheory.ObjectProperty.triangRes`,
  `PaperLib.CategoryTheory.ObjectProperty.triangCores`:
  finite triangulated resolutions $(\widehat{\mathcal{B}})_n, \widehat{\mathcal{B}}$ and
  coresolutions $(\widecheck{\mathcal{B}})_n, \widecheck{\mathcal{B}}$, finite-sequence
  characterizations (`triangResLE_iff_exists_seq`, `triangCoresLE_iff_exists_seq`), monotonicity,
  binary biproducts, one-sided shift steps, opposite duality, and inclusion in `triangEnvelope`.
- `PaperLib.CategoryTheory.ObjectProperty.triangCoresLE_iff_shift_of_isSuspended`,
  `PaperLib.CategoryTheory.ObjectProperty.triangCores_iff_exists_shift_int_of_isSuspended`,
  `PaperLib.CategoryTheory.ObjectProperty.triangCores_iff_exists_obj_shift_iso_of_isSuspended`,
  `PaperLib.CategoryTheory.ObjectProperty.instIsTriangulatedTriangCoresOfIsSuspended`:
  Wei's shift-union theorem for suspended subcategories and its cosuspended dual.
- `PaperLib.CategoryTheory.ObjectProperty.IsCovariantlyFiniteIn`,
  `PaperLib.CategoryTheory.ObjectProperty.IsContravariantlyFiniteIn`,
  `PaperLib.CategoryTheory.ObjectProperty.IsSpeciallyCovariantlyFiniteIn`,
  `PaperLib.CategoryTheory.ObjectProperty.IsSpeciallyContravariantlyFiniteIn`:
  subcategory-relative ordinary and special approximations with factorization and opposite duality.
- `PaperLib.CategoryTheory.ObjectProperty.isStableUnderRetracts_inf_of_isSuspended`:
  Eilenberg's swindle proving retract stability of $\mathcal{Y} \cap \mathcal{Q}$ when
  $\mathcal{Y}$ is suspended, $\mathcal{Q}$ is retract-stable, and $\mathcal{Y} \cap \mathcal{Q}$
  is closed under countable coproducts.

## References

- Maurice Auslander and Sverre O. Smalø, *Preprojective modules over Artin algebras*, J. Algebra
  **66** (1980), 61–122, `doi:10.1016/0021-8693(80)90113-1`.
- Maurice Auslander and Sverre O. Smalø, *Almost split sequences in subcategories*, J. Algebra
  **69** (1981), 426–454, `doi:10.1016/0021-8693(81)90214-3`.
- M. V. Bondarko, *Weight structures vs. t-structures; weight filtrations, spectral sequences,
  and complexes*, J. K-Theory **6** (2010), 387–504, `doi:10.1017/is010012005jkt083`.
- Amnon Neeman, *Triangulated Categories*, Annals of Mathematics Studies **148**, Princeton
  University Press (2001), `doi:10.1515/9781400837212`.
- David Pauksztello, *Compact corigid objects in triangulated categories and co-t-structures*,
  Cent. Eur. J. Math. **6** (2008), 25–42, `doi:10.2478/s11533-008-0003-2`.
- Jiaqun Wei, J. Pure Appl. Algebra **222** (2018), 2310–2322, Lemma 2.1.
-/

public section

namespace PaperLib.CategoryTheory.ObjectProperty

universe v u

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
  _root_.CategoryTheory.Preadditive _root_.CategoryTheory.Pretriangulated
  _root_.CategoryTheory.Pretriangulated.Opposite _root_.CategoryTheory.ObjectProperty
  ZeroObject Opposite

/-! ### Subcategory-relative ordinary approximations -/

section RelativeApproximation

variable {C : Type u} [Category.{v} C]

/-- An object property `A` is **covariantly finite in `B`** if every object satisfying `B` admits a
left `A`-approximation. -/
@[expose] def IsCovariantlyFiniteIn (A B : ObjectProperty C) : Prop :=
  ∀ ⦃X : C⦄, B X → ∃ (Y : C) (f : X ⟶ Y), IsLeftApproximation A f

/-- Propositional unfolding of `IsCovariantlyFiniteIn`. -/
lemma isCovariantlyFiniteIn_def (A B : ObjectProperty C) :
    IsCovariantlyFiniteIn A B =
      (∀ ⦃X : C⦄, B X → ∃ (Y : C) (f : X ⟶ Y), IsLeftApproximation A f) := rfl

@[grind =] lemma isCovariantlyFiniteIn_iff (A B : ObjectProperty C) :
    IsCovariantlyFiniteIn A B ↔
      ∀ ⦃X : C⦄, B X → ∃ (Y : C) (f : X ⟶ Y), IsLeftApproximation A f := Iff.rfl

/-- An object property `A` is covariantly finite in `⊤` iff it is covariantly finite on `C`. -/
@[simp, grind =] lemma isCovariantlyFiniteIn_top_iff (A : ObjectProperty C) :
    IsCovariantlyFiniteIn A ⊤ ↔ IsCovariantlyFinite A := by
  rw [isCovariantlyFiniteIn_iff, isCovariantlyFinite_iff]
  exact ⟨fun h X ↦ h trivial, fun h X _ ↦ h X⟩

/-- Restricting the ambient domain `B' ≤ B` preserves `IsCovariantlyFiniteIn`. -/
lemma IsCovariantlyFiniteIn.mono_right {A B B' : ObjectProperty C}
    (h : IsCovariantlyFiniteIn A B) (hBB' : B' ≤ B) : IsCovariantlyFiniteIn A B' :=
  fun _ hX ↦ h (hBB' _ hX)

/-- An object property `A` is **contravariantly finite in `B`** if every object satisfying `B`
admits a right `A`-approximation. -/
@[expose] def IsContravariantlyFiniteIn (A B : ObjectProperty C) : Prop :=
  ∀ ⦃X : C⦄, B X → ∃ (Y : C) (f : Y ⟶ X), IsRightApproximation A f

/-- Propositional unfolding of `IsContravariantlyFiniteIn`. -/
lemma isContravariantlyFiniteIn_def (A B : ObjectProperty C) :
    IsContravariantlyFiniteIn A B =
      (∀ ⦃X : C⦄, B X → ∃ (Y : C) (f : Y ⟶ X), IsRightApproximation A f) := rfl

@[grind =] lemma isContravariantlyFiniteIn_iff (A B : ObjectProperty C) :
    IsContravariantlyFiniteIn A B ↔
      ∀ ⦃X : C⦄, B X → ∃ (Y : C) (f : Y ⟶ X), IsRightApproximation A f := Iff.rfl

/-- An object property `A` is contravariantly finite in `⊤` iff it is contravariantly finite on
`C`. -/
@[simp, grind =]
lemma isContravariantlyFiniteIn_top_iff (A : ObjectProperty C) :
    IsContravariantlyFiniteIn A ⊤ ↔ IsContravariantlyFinite A := by
  rw [isContravariantlyFiniteIn_iff, isContravariantlyFinite_iff]
  exact ⟨fun h X ↦ h trivial, fun h X _ ↦ h X⟩

/-- Restricting the ambient domain `B' ≤ B` preserves `IsContravariantlyFiniteIn`. -/
lemma IsContravariantlyFiniteIn.mono_right {A B B' : ObjectProperty C}
    (h : IsContravariantlyFiniteIn A B) (hBB' : B' ≤ B) : IsContravariantlyFiniteIn A B' :=
  fun _ hX ↦ h (hBB' _ hX)

/-- Opposite-category duality between `IsCovariantlyFiniteIn` and `IsContravariantlyFiniteIn`. -/
@[simp, grind =]
theorem isCovariantlyFiniteIn_op_iff (A B : ObjectProperty C) :
    IsCovariantlyFiniteIn A.op B.op ↔ IsContravariantlyFiniteIn A B := by
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ ?_⟩
  · obtain ⟨Y, f, hf⟩ := h (X := op X) hX
    exact ⟨Y.unop, f.unop, (isRightApproximation_unop_iff A.op f).mpr hf⟩
  · obtain ⟨Y, f, hf⟩ := h (X := X.unop) hX
    exact ⟨op Y, f.op, (isLeftApproximation_op_iff A f).mpr hf⟩

/-- Opposite-category duality between `IsContravariantlyFiniteIn` and `IsCovariantlyFiniteIn`. -/
@[simp, grind =]
theorem isContravariantlyFiniteIn_op_iff (A B : ObjectProperty C) :
    IsContravariantlyFiniteIn A.op B.op ↔ IsCovariantlyFiniteIn A B := by
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ ?_⟩
  · obtain ⟨Y, f, hf⟩ := h (X := op X) hX
    exact ⟨Y.unop, f.unop, (isLeftApproximation_unop_iff A.op f).mpr hf⟩
  · obtain ⟨Y, f, hf⟩ := h (X := X.unop) hX
    exact ⟨op Y, f.op, (isRightApproximation_op_iff A f).mpr hf⟩

end RelativeApproximation

/-! ### Suspended and cosuspended subcategories -/

section Suspended

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Shifting an object property preserves `IsStableUnderRetracts`. -/
scoped instance instIsStableUnderRetractsShift (P : ObjectProperty D) [P.IsStableUnderRetracts]
    (a : ℤ) : (P.shift a).IsStableUnderRetracts where
  of_retract r hY := P.prop_of_retract (r.map (shiftFunctor D a)) hY

/-- Shifting an object property that contains zero and is closed under isomorphisms preserves
`ContainsZero`. -/
scoped instance instContainsZeroShift (P : ObjectProperty D) [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] (a : ℤ) : (P.shift a).ContainsZero where
  exists_zero :=
    ⟨0, isZero_zero D, P.prop_of_isZero ((shiftFunctor D a).map_isZero (isZero_zero D))⟩

/-- Shifting an isomorphism-closed extension-closed object property preserves
`IsTriangulatedClosed₂`. -/
scoped instance instIsTriangulatedClosed₂Shift (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulatedClosed₂] (a : ℤ) :
    (P.shift a).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦
    P.ext_of_isTriangulatedClosed₂ _ (Triangle.shift_distinguished T hT a) h₁ h₃

/-- An object property `P` on a pretriangulated category `D` is **suspended** if it contains a zero
object, is closed under isomorphisms, is closed under extensions (`IsTriangulatedClosed₂`), and is
closed under the positive shift `⟦(1 : ℤ)⟧` ($\mathcal{P}[1] \subseteq \mathcal{P}$). -/
class IsSuspended (P : ObjectProperty D) : Prop where
  /-- `P` contains a zero object. -/
  toContainsZero : P.ContainsZero := by infer_instance
  /-- `P` is closed under isomorphisms. -/
  toIsClosedUnderIsomorphisms : P.IsClosedUnderIsomorphisms := by infer_instance
  /-- `P` is closed under extensions (`IsTriangulatedClosed₂`). -/
  toIsTriangulatedClosed₂ : P.IsTriangulatedClosed₂ := by infer_instance
  /-- Positive shift stability: `P X → P (X⟦(1 : ℤ)⟧)`. -/
  le_shift_one : ∀ X : D, P X → P (X⟦(1 : ℤ)⟧)

/-- Every suspended object property contains a zero object. -/
scoped instance instContainsZeroOfIsSuspended (P : ObjectProperty D) [h : IsSuspended P] :
    P.ContainsZero := h.toContainsZero

/-- Every suspended object property is closed under isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsOfIsSuspended (P : ObjectProperty D)
    [h : IsSuspended P] : P.IsClosedUnderIsomorphisms := h.toIsClosedUnderIsomorphisms

/-- Every suspended object property is closed under extensions (`IsTriangulatedClosed₂`). -/
scoped instance instIsTriangulatedClosed₂OfIsSuspended (P : ObjectProperty D)
    [h : IsSuspended P] : P.IsTriangulatedClosed₂ := h.toIsTriangulatedClosed₂

/-- Characterization of `IsSuspended` as a conjunction of its defining properties. -/
lemma isSuspended_iff (P : ObjectProperty D) :
    IsSuspended P ↔ P.ContainsZero ∧ P.IsClosedUnderIsomorphisms ∧ P.IsTriangulatedClosed₂ ∧
      ∀ X : D, P X → P (X⟦(1 : ℤ)⟧) :=
  ⟨fun h ↦ ⟨h.toContainsZero, h.toIsClosedUnderIsomorphisms, h.toIsTriangulatedClosed₂,
    h.le_shift_one⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Every suspended object property is stable under `shift (1 : ℤ)`. -/
scoped instance instIsStableUnderShiftByOneOfIsSuspended (P : ObjectProperty D) [IsSuspended P] :
    P.IsStableUnderShiftBy (1 : ℤ) where
  le_shift := IsSuspended.le_shift_one

/-- Every isomorphism-closed triangulated subcategory is suspended. -/
instance (priority := 100) instIsSuspendedOfIsTriangulated (P : ObjectProperty D)
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] : IsSuspended P where
  le_shift_one X hX := P.le_shift (1 : ℤ) X hX

/-- An object property `P` on a pretriangulated category `D` is **cosuspended** if it contains a
zero object, is closed under isomorphisms, is closed under extensions (`IsTriangulatedClosed₂`),
and is closed under the negative shift `⟦(-1 : ℤ)⟧` ($\mathcal{P}[-1] \subseteq \mathcal{P}$). -/
class IsCosuspended (P : ObjectProperty D) : Prop where
  /-- `P` contains a zero object. -/
  toContainsZero : P.ContainsZero := by infer_instance
  /-- `P` is closed under isomorphisms. -/
  toIsClosedUnderIsomorphisms : P.IsClosedUnderIsomorphisms := by infer_instance
  /-- `P` is closed under extensions (`IsTriangulatedClosed₂`). -/
  toIsTriangulatedClosed₂ : P.IsTriangulatedClosed₂ := by infer_instance
  /-- Negative shift stability: `P X → P (X⟦(-1 : ℤ)⟧)`. -/
  le_shift_neg_one : ∀ X : D, P X → P (X⟦(-1 : ℤ)⟧)

/-- Every cosuspended object property contains a zero object. -/
scoped instance instContainsZeroOfIsCosuspended (P : ObjectProperty D) [h : IsCosuspended P] :
    P.ContainsZero := h.toContainsZero

/-- Every cosuspended object property is closed under isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsOfIsCosuspended (P : ObjectProperty D)
    [h : IsCosuspended P] : P.IsClosedUnderIsomorphisms := h.toIsClosedUnderIsomorphisms

/-- Every cosuspended object property is closed under extensions (`IsTriangulatedClosed₂`). -/
scoped instance instIsTriangulatedClosed₂OfIsCosuspended (P : ObjectProperty D)
    [h : IsCosuspended P] : P.IsTriangulatedClosed₂ := h.toIsTriangulatedClosed₂

open scoped _root_.PaperLib.CategoryTheory.ObjectProperty

/-- Characterization of `IsCosuspended` as a conjunction of its defining properties. -/
lemma isCosuspended_iff (P : ObjectProperty D) :
    IsCosuspended P ↔ P.ContainsZero ∧ P.IsClosedUnderIsomorphisms ∧ P.IsTriangulatedClosed₂ ∧
      ∀ X : D, P X → P (X⟦(-1 : ℤ)⟧) :=
  ⟨fun h ↦ ⟨h.toContainsZero, h.toIsClosedUnderIsomorphisms, h.toIsTriangulatedClosed₂,
    h.le_shift_neg_one⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Every cosuspended object property is stable under `shift (-1 : ℤ)`. -/
scoped instance instIsStableUnderShiftByNegOneOfIsCosuspended (P : ObjectProperty D)
    [IsCosuspended P] : P.IsStableUnderShiftBy (-1 : ℤ) where
  le_shift := IsCosuspended.le_shift_neg_one

/-- Every isomorphism-closed triangulated subcategory is cosuspended. -/
instance (priority := 100) instIsCosuspendedOfIsTriangulated (P : ObjectProperty D)
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] : IsCosuspended P where
  le_shift_neg_one X hX := P.le_shift (-1 : ℤ) X hX

/-- Cone closure (`IsTriangulatedClosed₃`) of a suspended object property: if `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`
is distinguished with `P X₁` and `P X₂`, rotating once forward gives `X₂ ⟶ X₃ ⟶ X₁⟦1⟧ ⟶ X₂⟦1⟧` with
`P X₂` and `P (X₁⟦1⟧)`, whence `P X₃`. -/
theorem IsSuspended.isTriangulatedClosed₃ {P : ObjectProperty D} [IsSuspended P] :
    P.IsTriangulatedClosed₃ :=
  .mk' fun T hT h₁ h₂ ↦
    P.ext_of_isTriangulatedClosed₂ T.rotate (rot_of_distTriang T hT) h₂
      (IsSuspended.le_shift_one T.obj₁ h₁)

/-- Scoped `IsTriangulatedClosed₃` instance for suspended object properties. -/
scoped instance instIsTriangulatedClosed₃OfIsSuspended {P : ObjectProperty D} [IsSuspended P] :
    P.IsTriangulatedClosed₃ :=
  IsSuspended.isTriangulatedClosed₃

/-- Fiber closure (`IsTriangulatedClosed₁`) of a cosuspended object property: if
`X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` is distinguished with `P X₂` and `P X₃`, inverse-rotating gives
`X₃⟦-1⟧ ⟶ X₁ ⟶ X₂ ⟶ (X₃⟦-1⟧)⟦1⟧` with `P (X₃⟦-1⟧)` and `P X₂`, whence `P X₁`. -/
theorem IsCosuspended.isTriangulatedClosed₁ {P : ObjectProperty D} [IsCosuspended P] :
    P.IsTriangulatedClosed₁ :=
  .mk' fun T hT h₂ h₃ ↦
    P.ext_of_isTriangulatedClosed₂ T.invRotate (inv_rot_of_distTriang T hT)
      (IsCosuspended.le_shift_neg_one T.obj₃ h₃) h₂

/-- Scoped `IsTriangulatedClosed₁` instance for cosuspended object properties. -/
scoped instance instIsTriangulatedClosed₁OfIsCosuspended {P : ObjectProperty D} [IsCosuspended P] :
    P.IsTriangulatedClosed₁ :=
  IsCosuspended.isTriangulatedClosed₁

open scoped _root_.PaperLib.CategoryTheory.ObjectProperty

/-- A suspended object property is closed under all nonnegative shifts `n ≥ 0`. -/
theorem IsSuspended.le_shift_of_nonneg {P : ObjectProperty D} [IsSuspended P] {n : ℤ}
    (hn : 0 ≤ n) {X : D} (hX : P X) : P (X⟦n⟧) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  induction k with
  | zero => exact P.prop_of_iso ((shiftFunctorZero D ℤ).symm.app X) hX
  | succ k ih =>
    exact P.prop_of_iso
      ((shiftFunctorAdd' D (k : ℤ) (1 : ℤ) ((k + 1 : ℕ) : ℤ) (by omega)).symm.app X)
      (IsSuspended.le_shift_one (X⟦(k : ℤ)⟧) (ih (Nat.cast_nonneg k)))

/-- A cosuspended object property is closed under all nonpositive shifts `n ≤ 0`. -/
theorem IsCosuspended.le_shift_of_nonpos {P : ObjectProperty D} [IsCosuspended P] {n : ℤ}
    (hn : n ≤ 0) {X : D} (hX : P X) : P (X⟦n⟧) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
  induction k with
  | zero =>
    simpa only [Nat.cast_zero, neg_zero] using P.prop_of_iso ((shiftFunctorZero D ℤ).symm.app X) hX
  | succ k ih =>
    exact P.prop_of_iso
      ((shiftFunctorAdd' D (-(k : ℤ)) (-1 : ℤ) (-((k + 1 : ℕ) : ℤ)) (by omega)).symm.app X)
      (IsCosuspended.le_shift_neg_one (X⟦-(k : ℤ)⟧) (ih (by omega)))

/-- A property that is both suspended and cosuspended is a triangulated subcategory. -/
theorem isTriangulated_of_isSuspended_of_isCosuspended (P : ObjectProperty D) [IsSuspended P]
    [IsCosuspended P] : P.IsTriangulated where
  isStableUnderShiftBy a :=
    { le_shift X hX := by
        by_cases ha : 0 ≤ a
        · exact IsSuspended.le_shift_of_nonneg ha hX
        · exact IsCosuspended.le_shift_of_nonpos (by omega) hX }

/-- A suspended object property is closed under binary biproducts. -/
theorem IsSuspended.prop_biprod {P : ObjectProperty D} [IsSuspended P] {X Y : D}
    (hX : P X) (hY : P Y) : P (X ⊞ Y) :=
  P.ext_of_isTriangulatedClosed₂ (binaryBiproductTriangle X Y)
    (binaryBiproductTriangle_distinguished X Y) hX hY

/-- A cosuspended object property is closed under binary biproducts. -/
theorem IsCosuspended.prop_biprod {P : ObjectProperty D} [IsCosuspended P] {X Y : D}
    (hX : P X) (hY : P Y) : P (X ⊞ Y) :=
  P.ext_of_isTriangulatedClosed₂ (binaryBiproductTriangle X Y)
    (binaryBiproductTriangle_distinguished X Y) hX hY

/-- Summand cancellation for suspended properties: if `P (X ⊞ Y)` and `P Y` hold, rotating
`binaryBiproductTriangle Y X` once forward to `Y ⊞ X ⟶ X ⟶ Y⟦1⟧ ⟶ (Y ⊞ X)⟦1⟧` and using
`X ⊞ Y ≅ Y ⊞ X`, `P (Y⟦1⟧)`, and extension closure yields `P X` without assuming retract
stability. -/
theorem IsSuspended.of_biprod_left {P : ObjectProperty D} [IsSuspended P] {X Y : D}
    (hXY : P (X ⊞ Y)) (hY : P Y) : P X :=
  P.ext_of_isTriangulatedClosed₂ (binaryBiproductTriangle Y X).rotate
    (rot_of_distTriang _ (binaryBiproductTriangle_distinguished Y X))
    (P.prop_of_iso (biprod.braiding X Y) hXY) (IsSuspended.le_shift_one Y hY)

/-- Right summand cancellation for suspended properties: `P (X ⊞ Y) → P X → P Y`. -/
theorem IsSuspended.of_biprod_right {P : ObjectProperty D} [IsSuspended P] {X Y : D}
    (hXY : P (X ⊞ Y)) (hX : P X) : P Y :=
  IsSuspended.of_biprod_left (P.prop_of_iso (biprod.braiding X Y) hXY) hX

/-- Left summand cancellation for cosuspended properties: `P (X ⊞ Y) → P Y → P X`. -/
theorem IsCosuspended.of_biprod_left {P : ObjectProperty D} [IsCosuspended P] {X Y : D}
    (hXY : P (X ⊞ Y)) (hY : P Y) : P X :=
  P.ext_of_isTriangulatedClosed₁ (binaryBiproductTriangle X Y)
    (binaryBiproductTriangle_distinguished X Y) hXY hY

/-- Right summand cancellation for cosuspended properties: `P (X ⊞ Y) → P X → P Y`. -/
theorem IsCosuspended.of_biprod_right {P : ObjectProperty D} [IsCosuspended P] {X Y : D}
    (hXY : P (X ⊞ Y)) (hX : P X) : P Y :=
  IsCosuspended.of_biprod_left (P.prop_of_iso (biprod.braiding X Y) hXY) hX

/-- If `P` is cosuspended on `D`, then `P.op` is suspended on `Dᵒᵖ`. -/
instance instIsSuspendedOp (P : ObjectProperty D) [IsCosuspended P] : IsSuspended P.op where
  toContainsZero := ⟨⟨op 0, (isZero_zero D).op, P.prop_zero⟩⟩
  le_shift_one X hX := by
    have h1 := IsCosuspended.le_shift_neg_one X.unop hX
    exact P.prop_of_iso (((shiftFunctorOpIso D 1 (-1) (by lia)).app X).unop) h1

/-- If `P` is suspended on `D`, then `P.op` is cosuspended on `Dᵒᵖ`. -/
instance instIsCosuspendedOp (P : ObjectProperty D) [IsSuspended P] : IsCosuspended P.op where
  toContainsZero := ⟨⟨op 0, (isZero_zero D).op, P.prop_zero⟩⟩
  le_shift_neg_one X hX := by
    have h1 := IsSuspended.le_shift_one X.unop hX
    exact P.prop_of_iso (((shiftFunctorOpIso D (-1) 1 (by lia)).app X).unop) h1

/-- If `P` is cosuspended on `Dᵒᵖ`, then `P.unop` is suspended on `D`. -/
instance instIsSuspendedUnop (P : ObjectProperty Dᵒᵖ) [IsCosuspended P] : IsSuspended P.unop where
  toContainsZero := ⟨⟨0, isZero_zero D, P.prop_of_isZero (isZero_zero D).op⟩⟩
  le_shift_one X hX := by
    have h1 := IsCosuspended.le_shift_neg_one (op X) hX
    exact P.prop_of_iso ((shiftFunctorOpIso D (-1) 1 (by lia)).app (op X)) h1

/-- If `P` is suspended on `Dᵒᵖ`, then `P.unop` is cosuspended on `D`. -/
instance instIsCosuspendedUnop (P : ObjectProperty Dᵒᵖ) [IsSuspended P] : IsCosuspended P.unop where
  toContainsZero := ⟨⟨0, isZero_zero D, P.prop_of_isZero (isZero_zero D).op⟩⟩
  le_shift_neg_one X hX := by
    have h1 := IsSuspended.le_shift_one (op X) hX
    exact P.prop_of_iso ((shiftFunctorOpIso D 1 (-1) (by lia)).app (op X)) h1

/-- `P.op` is suspended in `Dᵒᵖ` iff `P` is cosuspended in `D`. -/
@[grind =]
theorem isSuspended_op_iff (P : ObjectProperty D) : IsSuspended P.op ↔ IsCosuspended P :=
  ⟨fun _ ↦ (inferInstance : IsCosuspended P.op.unop), fun _ ↦ inferInstance⟩

/-- `P.op` is cosuspended in `Dᵒᵖ` iff `P` is suspended in `D`. -/
@[grind =]
theorem isCosuspended_op_iff (P : ObjectProperty D) : IsCosuspended P.op ↔ IsSuspended P :=
  ⟨fun _ ↦ (inferInstance : IsSuspended P.op.unop), fun _ ↦ inferInstance⟩

/-- `P.unop` is suspended in `D` iff `P` is cosuspended in `Dᵒᵖ`. -/
@[grind =]
theorem isSuspended_unop_iff (P : ObjectProperty Dᵒᵖ) : IsSuspended P.unop ↔ IsCosuspended P :=
  ⟨fun _ ↦ (inferInstance : IsCosuspended P.unop.op), fun _ ↦ inferInstance⟩

/-- `P.unop` is cosuspended in `D` iff `P` is suspended in `Dᵒᵖ`. -/
@[grind =]
theorem isCosuspended_unop_iff (P : ObjectProperty Dᵒᵖ) : IsCosuspended P.unop ↔ IsSuspended P :=
  ⟨fun _ ↦ (inferInstance : IsSuspended P.unop.op), fun _ ↦ inferInstance⟩

end Suspended

/-! ### Finite triangulated resolutions and coresolutions -/

section Resolutions

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Finite triangulated `B`-resolutions $(\widehat{\mathcal{B}})_n$ of length at most `n`:
- `0`: `0 ⟶ X₀ ⟶ X ⟶ 0⟦1⟧` distinguished with `B X₀`;
- `n + 1`: `M₁ ⟶ X₀ ⟶ X ⟶ M₁⟦1⟧` distinguished with `B X₀` and `triangResLE B n M₁`. -/
inductive triangResLE (B : ObjectProperty D) : ℕ → ObjectProperty D
  /-- Length-`0` `B`-resolution via a distinguished triangle `0 ⟶ X₀ ⟶ X ⟶ 0⟦1⟧` with `B X₀`. -/
  | zero {X : D} (X₀ : D) (f : (0 : D) ⟶ X₀) (g : X₀ ⟶ X) (h : X ⟶ (0 : D)⟦(1 : ℤ)⟧) :
      Triangle.mk f g h ∈ distTriang D → B X₀ → triangResLE B 0 X
  /-- Inductive `B`-resolution step `M₁ ⟶ X₀ ⟶ X ⟶ M₁⟦1⟧` with `B X₀` and `triangResLE B n M₁`. -/
  | succ {n : ℕ} {X : D} (M₁ X₀ : D) (f : M₁ ⟶ X₀) (g : X₀ ⟶ X) (h : X ⟶ M₁⟦(1 : ℤ)⟧) :
      Triangle.mk f g h ∈ distTriang D → B X₀ → triangResLE B n M₁ → triangResLE B (n + 1) X

@[grind =] lemma triangResLE_zero_iff (B : ObjectProperty D) (X : D) :
    triangResLE B 0 X ↔
      ∃ (X₀ : D) (f : (0 : D) ⟶ X₀) (g : X₀ ⟶ X) (h : X ⟶ (0 : D)⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ distTriang D ∧ B X₀ :=
  ⟨fun hX ↦ by cases hX with | zero X₀ f g h hT hB => exact ⟨X₀, f, g, h, hT, hB⟩,
   by rintro ⟨X₀, f, g, h, hT, hB⟩; exact .zero X₀ f g h hT hB⟩

@[grind =] lemma triangResLE_succ_iff (B : ObjectProperty D) (n : ℕ) (X : D) :
    triangResLE B (n + 1) X ↔
      ∃ (M₁ X₀ : D) (f : M₁ ⟶ X₀) (g : X₀ ⟶ X) (h : X ⟶ M₁⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ distTriang D ∧ B X₀ ∧ triangResLE B n M₁ :=
  ⟨fun hX ↦ by cases hX with | succ M₁ X₀ f g h hT hB hM => exact ⟨M₁, X₀, f, g, h, hT, hB, hM⟩,
   by rintro ⟨M₁, X₀, f, g, h, hT, hB, hM⟩; exact .succ M₁ X₀ f g h hT hB hM⟩

/-- Finite triangulated `B`-coresolutions $(\widecheck{\mathcal{B}})_n$ of length at most `n`:
- `0`: `X ⟶ X₀ ⟶ 0 ⟶ X⟦1⟧` distinguished with `B X₀`;
- `n + 1`: `X ⟶ X₀ ⟶ M₁ ⟶ X⟦1⟧` distinguished with `B X₀` and `triangCoresLE B n M₁`. -/
inductive triangCoresLE (B : ObjectProperty D) : ℕ → ObjectProperty D
  /-- Length-`0` `B`-coresolution via a distinguished triangle `X ⟶ X₀ ⟶ 0 ⟶ X⟦1⟧` with `B X₀`. -/
  | zero {X : D} (X₀ : D) (f : X ⟶ X₀) (g : X₀ ⟶ (0 : D)) (h : (0 : D) ⟶ X⟦(1 : ℤ)⟧) :
      Triangle.mk f g h ∈ distTriang D → B X₀ → triangCoresLE B 0 X
  /-- Inductive `B`-coresolution step `X ⟶ X₀ ⟶ M₁ ⟶ X⟦1⟧` with `B X₀` and `B.triangCoresLE n M₁`.
  -/
  | succ {n : ℕ} {X : D} (X₀ M₁ : D) (f : X ⟶ X₀) (g : X₀ ⟶ M₁) (h : M₁ ⟶ X⟦(1 : ℤ)⟧) :
      Triangle.mk f g h ∈ distTriang D → B X₀ → triangCoresLE B n M₁ →
        triangCoresLE B (n + 1) X

@[grind =] lemma triangCoresLE_zero_iff (B : ObjectProperty D) (X : D) :
    triangCoresLE B 0 X ↔
      ∃ (X₀ : D) (f : X ⟶ X₀) (g : X₀ ⟶ (0 : D)) (h : (0 : D) ⟶ X⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ distTriang D ∧ B X₀ :=
  ⟨fun hX ↦ by cases hX with | zero X₀ f g h hT hB => exact ⟨X₀, f, g, h, hT, hB⟩,
   by rintro ⟨X₀, f, g, h, hT, hB⟩; exact .zero X₀ f g h hT hB⟩

@[grind =] lemma triangCoresLE_succ_iff (B : ObjectProperty D) (n : ℕ) (X : D) :
    triangCoresLE B (n + 1) X ↔
      ∃ (X₀ M₁ : D) (f : X ⟶ X₀) (g : X₀ ⟶ M₁) (h : M₁ ⟶ X⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ distTriang D ∧ B X₀ ∧ triangCoresLE B n M₁ :=
  ⟨fun hX ↦ by cases hX with | succ X₀ M₁ f g h hT hB hM => exact ⟨X₀, M₁, f, g, h, hT, hB, hM⟩,
   by rintro ⟨X₀, M₁, f, g, h, hT, hB, hM⟩; exact .succ X₀ M₁ f g h hT hB hM⟩

/-- The finite triangulated `B`-resolution hull $\widehat{\mathcal{B}} :=
\bigcup_{n \in \mathbb{N}} (\widehat{\mathcal{B}})_n$. -/
@[expose] def triangRes (B : ObjectProperty D) : ObjectProperty D := ⨆ n : ℕ, triangResLE B n

/-- Definitional unfolding of `triangRes`. -/
lemma triangRes_def (B : ObjectProperty D) : triangRes B = ⨆ n : ℕ, triangResLE B n := rfl

/-- An object `X` lies in `B.triangRes` iff it admits a `B`-resolution of some finite length `n`. -/
@[grind =] lemma triangRes_iff (B : ObjectProperty D) (X : D) :
    triangRes B X ↔ ∃ n : ℕ, triangResLE B n X := prop_iSup_iff _ X

/-- The finite triangulated `B`-coresolution hull $\widecheck{\mathcal{B}} :=
\bigcup_{n \in \mathbb{N}} (\widecheck{\mathcal{B}})_n$. -/
@[expose] def triangCores (B : ObjectProperty D) : ObjectProperty D := ⨆ n : ℕ, triangCoresLE B n

/-- Definitional unfolding of `triangCores`. -/
lemma triangCores_def (B : ObjectProperty D) : triangCores B = ⨆ n : ℕ, triangCoresLE B n := rfl

/-- An object `X` lies in `B.triangCores` iff it admits a `B`-coresolution of some finite length. -/
@[grind =] lemma triangCores_iff (B : ObjectProperty D) (X : D) :
    triangCores B X ↔ ∃ n : ℕ, triangCoresLE B n X := prop_iSup_iff _ X

private lemma distTriang_congr_ends₁₃ {A₁ A₁' X₀ A₃ A₃' : D} (hA₁ : A₁ = A₁') (hA₃ : A₃ = A₃')
    {f : A₁ ⟶ X₀} {g : X₀ ⟶ A₃} {h : A₃ ⟶ A₁⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang D) :
    ∃ (f' : A₁' ⟶ X₀) (g' : X₀ ⟶ A₃') (h' : A₃' ⟶ A₁'⟦(1 : ℤ)⟧),
      Triangle.mk f' g' h' ∈ distTriang D := by
  subst hA₁ hA₃
  exact ⟨f, g, h, hT⟩

/-- Finite-sequence characterization of `B.triangResLE m X`: there exists `M : Fin (m + 2) → D`
with `M 0 = X`, `M (Fin.last (m + 1)) = 0`, and distinguished triangles
`M i.succ ⟶ X_i ⟶ M i.castSucc ⟶ (M i.succ)⟦1⟧` with `B X_i` for all `i : Fin (m + 1)`. -/
theorem triangResLE_iff_exists_seq (B : ObjectProperty D) (m : ℕ) (X : D) :
    triangResLE B m X ↔
      ∃ M : Fin (m + 2) → D, M 0 = X ∧ M (Fin.last (m + 1)) = 0 ∧
        ∀ i : Fin (m + 1),
          ∃ (X_i : D) (f : M i.succ ⟶ X_i) (g : X_i ⟶ M i.castSucc)
            (h : M i.castSucc ⟶ (M i.succ)⟦(1 : ℤ)⟧),
            Triangle.mk f g h ∈ distTriang D ∧ B X_i := by
  induction m generalizing X with
  | zero =>
    rw [triangResLE_zero_iff]
    constructor
    · rintro ⟨X₀, f, g, h, hT, hB⟩
      refine ⟨![X, 0], rfl, rfl, fun i ↦ ?_⟩
      fin_cases i
      exact ⟨X₀, f, g, h, hT, hB⟩
    · rintro ⟨M, h0, hlast, hstep⟩
      obtain ⟨X₀, f, g, h, hT, hB⟩ := hstep 0
      obtain ⟨f', g', h', hT'⟩ := distTriang_congr_ends₁₃ hlast h0 hT
      exact ⟨X₀, f', g', h', hT', hB⟩
  | succ m ih =>
    rw [triangResLE_succ_iff]
    constructor
    · rintro ⟨M₁, X₀, f₀, g₀, h₀, hT₀, hB₀, hM₁⟩
      obtain ⟨M', hM'0, hM'last, hstep'⟩ := (ih M₁).mp hM₁
      refine ⟨Fin.cons X M', rfl, ?_, fun i ↦ ?_⟩
      · rw [show Fin.last (m + 1 + 1) = (Fin.last (m + 1)).succ from rfl, Fin.cons_succ, hM'last]
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · obtain ⟨f', g', h', hT'⟩ := distTriang_congr_ends₁₃ hM'0.symm rfl hT₀
          exact ⟨X₀, f', g', h', hT', hB₀⟩
        · rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
          exact hstep' j
    · rintro ⟨M, h0, hlast, hstep⟩
      obtain ⟨X₀, f₀, g₀, h₀, hT₀, hB₀⟩ := hstep 0
      obtain ⟨f', g', h', hT'⟩ := distTriang_congr_ends₁₃ rfl h0 hT₀
      refine ⟨M 1, X₀, f', g', h', hT', hB₀, (ih (M 1)).mpr ⟨Fin.tail M, rfl, ?_, fun j ↦ ?_⟩⟩
      · simpa only [Fin.tail, Fin.succ_last] using hlast
      · rw [Fin.tail, Fin.tail, ← Fin.castSucc_succ]
        exact hstep j.succ

/-- Finite-sequence characterization of `B.triangCoresLE m X`: there exists `M : Fin (m + 2) → D`
with `M 0 = X`, `M (Fin.last (m + 1)) = 0`, and distinguished triangles
`M i.castSucc ⟶ X_i ⟶ M i.succ ⟶ (M i.castSucc)⟦1⟧` with `B X_i` for all `i : Fin (m + 1)`. -/
theorem triangCoresLE_iff_exists_seq (B : ObjectProperty D) (m : ℕ) (X : D) :
    triangCoresLE B m X ↔
      ∃ M : Fin (m + 2) → D, M 0 = X ∧ M (Fin.last (m + 1)) = 0 ∧
        ∀ i : Fin (m + 1),
          ∃ (X_i : D) (f : M i.castSucc ⟶ X_i) (g : X_i ⟶ M i.succ)
            (h : M i.succ ⟶ (M i.castSucc)⟦(1 : ℤ)⟧),
            Triangle.mk f g h ∈ distTriang D ∧ B X_i := by
  induction m generalizing X with
  | zero =>
    rw [triangCoresLE_zero_iff]
    constructor
    · rintro ⟨X₀, f, g, h, hT, hB⟩
      refine ⟨![X, 0], rfl, rfl, fun i ↦ ?_⟩
      fin_cases i
      exact ⟨X₀, f, g, h, hT, hB⟩
    · rintro ⟨M, h0, hlast, hstep⟩
      obtain ⟨X₀, f, g, h, hT, hB⟩ := hstep 0
      obtain ⟨f', g', h', hT'⟩ := distTriang_congr_ends₁₃ h0 hlast hT
      exact ⟨X₀, f', g', h', hT', hB⟩
  | succ m ih =>
    rw [triangCoresLE_succ_iff]
    constructor
    · rintro ⟨X₀, M₁, f₀, g₀, h₀, hT₀, hB₀, hM₁⟩
      obtain ⟨M', hM'0, hM'last, hstep'⟩ := (ih M₁).mp hM₁
      refine ⟨Fin.cons X M', rfl, ?_, fun i ↦ ?_⟩
      · rw [show Fin.last (m + 1 + 1) = (Fin.last (m + 1)).succ from rfl, Fin.cons_succ, hM'last]
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · obtain ⟨f', g', h', hT'⟩ := distTriang_congr_ends₁₃ rfl hM'0.symm hT₀
          exact ⟨X₀, f', g', h', hT', hB₀⟩
        · rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
          exact hstep' j
    · rintro ⟨M, h0, hlast, hstep⟩
      obtain ⟨X₀, f₀, g₀, h₀, hT₀, hB₀⟩ := hstep 0
      obtain ⟨f', g', h', hT'⟩ := distTriang_congr_ends₁₃ h0 rfl hT₀
      refine ⟨X₀, M 1, f', g', h', hT', hB₀, (ih (M 1)).mpr ⟨Fin.tail M, rfl, ?_, fun j ↦ ?_⟩⟩
      · simpa only [Fin.tail, Fin.succ_last] using hlast
      · rw [Fin.tail, Fin.tail, ← Fin.castSucc_succ]
        exact hstep j.succ

/-- Length-`0` triangulated resolutions coincide with `B.isoClosure`. -/
theorem triangResLE_zero_eq_isoClosure (B : ObjectProperty D) :
    triangResLE B 0 = B.isoClosure := by
  ext X
  rw [triangResLE_zero_iff]
  constructor
  · rintro ⟨X₀, f, g, h, hT, hB⟩
    have hg : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hT).mp (isZero_zero D)
    exact ⟨X₀, hB, ⟨(asIso g).symm⟩⟩
  · rintro ⟨X₀, hB, ⟨e⟩⟩
    refine ⟨X₀, 0, e.inv, 0, ?_, hB⟩
    exact isomorphic_distinguished _ (contractible_distinguished₁ X₀) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e (by simp) (by simp) (by simp))

/-- Length-`0` triangulated coresolutions coincide with `B.isoClosure`. -/
theorem triangCoresLE_zero_eq_isoClosure (B : ObjectProperty D) :
    triangCoresLE B 0 = B.isoClosure := by
  ext X
  rw [triangCoresLE_zero_iff]
  constructor
  · rintro ⟨X₀, f, g, h, hT, hB⟩
    have hf : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).mp (isZero_zero D)
    exact ⟨X₀, hB, ⟨asIso f⟩⟩
  · rintro ⟨X₀, hB, ⟨e⟩⟩
    refine ⟨X₀, e.hom, 0, 0, ?_, hB⟩
    exact isomorphic_distinguished _ (contractible_distinguished X₀) _
      (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _)
        (by simp [contractibleTriangle])
        (by simp [contractibleTriangle])
        (by simp [contractibleTriangle]))

/-- When `B` is closed under isomorphisms, `B.triangResLE 0 = B`. -/
@[simp]
theorem triangResLE_zero_eq_self (B : ObjectProperty D) [B.IsClosedUnderIsomorphisms] :
    triangResLE B 0 = B := by
  rw [triangResLE_zero_eq_isoClosure, isoClosure_eq_self]

/-- When `B` is closed under isomorphisms, `B.triangCoresLE 0 = B`. -/
@[simp]
theorem triangCoresLE_zero_eq_self (B : ObjectProperty D) [B.IsClosedUnderIsomorphisms] :
    triangCoresLE B 0 = B := by
  rw [triangCoresLE_zero_eq_isoClosure, isoClosure_eq_self]

/-- Every object of `B` has a `B`-resolution of length `0`. -/
lemma le_triangResLE_zero (B : ObjectProperty D) : B ≤ triangResLE B 0 := by
  rw [triangResLE_zero_eq_isoClosure]
  exact B.le_isoClosure

/-- Every object of `B` has a `B`-coresolution of length `0`. -/
lemma le_triangCoresLE_zero (B : ObjectProperty D) : B ≤ triangCoresLE B 0 := by
  rw [triangCoresLE_zero_eq_isoClosure]
  exact B.le_isoClosure

/-- `B.triangResLE n` is contained in `B.triangRes`. -/
lemma triangResLE_le_triangRes (B : ObjectProperty D) (n : ℕ) :
    triangResLE B n ≤ triangRes B :=
  le_iSup _ n

/-- `B.triangCoresLE n` is contained in `B.triangCores`. -/
lemma triangCoresLE_le_triangCores (B : ObjectProperty D) (n : ℕ) :
    triangCoresLE B n ≤ triangCores B :=
  le_iSup _ n

/-- Every object property `B` is contained in `B.triangRes`. -/
lemma le_triangRes (B : ObjectProperty D) : B ≤ triangRes B :=
  (le_triangResLE_zero B).trans (triangResLE_le_triangRes B 0)

/-- Every object property `B` is contained in `B.triangCores`. -/
lemma le_triangCores (B : ObjectProperty D) : B ≤ triangCores B :=
  (le_triangCoresLE_zero B).trans (triangCoresLE_le_triangCores B 0)

/-- `B.triangResLE n` is closed under isomorphisms for every `n : ℕ`. -/
instance instIsClosedUnderIsomorphismsTriangResLE (B : ObjectProperty D) (n : ℕ) :
    (triangResLE B n).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    cases n with
    | zero =>
      rw [triangResLE_zero_eq_isoClosure] at hX ⊢
      exact B.isoClosure.prop_of_iso e hX
    | succ n =>
      rw [triangResLE_succ_iff] at hX ⊢
      obtain ⟨M₁, X₀, f, g, h, hT, hB, hM₁⟩ := hX
      refine ⟨M₁, X₀, f, g ≫ e.hom, e.inv ≫ h, ?_, hB, hM₁⟩
      exact isomorphic_distinguished _ hT _
        (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp) (by simp))

/-- `B.triangCoresLE n` is closed under isomorphisms for every `n : ℕ`. -/
instance instIsClosedUnderIsomorphismsTriangCoresLE (B : ObjectProperty D) (n : ℕ) :
    (triangCoresLE B n).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    cases n with
    | zero =>
      rw [triangCoresLE_zero_eq_isoClosure] at hX ⊢
      exact B.isoClosure.prop_of_iso e hX
    | succ n =>
      rw [triangCoresLE_succ_iff] at hX ⊢
      obtain ⟨X₀, M₁, f, g, h, hT, hB, hM₁⟩ := hX
      refine ⟨X₀, M₁, e.inv ≫ f, g, h ≫ e.hom⟦(1 : ℤ)⟧', ?_, hB, hM₁⟩
      exact isomorphic_distinguished _ hT _
        (Triangle.isoMk _ _ e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
          (by dsimp; simp [← Functor.map_comp]))

/-- `B.triangRes` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsTriangRes (B : ObjectProperty D) :
    (triangRes B).IsClosedUnderIsomorphisms := by
  rw [triangRes_def]
  infer_instance

/-- `B.triangCores` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsTriangCores (B : ObjectProperty D) :
    (triangCores B).IsClosedUnderIsomorphisms := by
  rw [triangCores_def]
  infer_instance

/-- Monotonicity of `triangResLE` in `B`. -/
theorem triangResLE_mono {B B' : ObjectProperty D} (h : B ≤ B') (n : ℕ) :
    triangResLE B n ≤ triangResLE B' n := by
  induction n with
  | zero =>
    intro X hX
    obtain ⟨X₀, f, g, k, hT, hB⟩ := (triangResLE_zero_iff B X).mp hX
    exact .zero X₀ f g k hT (h X₀ hB)
  | succ n ih =>
    intro X hX
    obtain ⟨M₁, X₀, f, g, k, hT, hB, hM₁⟩ := (triangResLE_succ_iff B n X).mp hX
    exact .succ M₁ X₀ f g k hT (h X₀ hB) (ih M₁ hM₁)

/-- Monotonicity of `triangCoresLE` in `B`. -/
theorem triangCoresLE_mono {B B' : ObjectProperty D} (h : B ≤ B') (n : ℕ) :
    triangCoresLE B n ≤ triangCoresLE B' n := by
  induction n with
  | zero =>
    intro X hX
    obtain ⟨X₀, f, g, k, hT, hB⟩ := (triangCoresLE_zero_iff B X).mp hX
    exact .zero X₀ f g k hT (h X₀ hB)
  | succ n ih =>
    intro X hX
    obtain ⟨X₀, M₁, f, g, k, hT, hB, hM₁⟩ := (triangCoresLE_succ_iff B n X).mp hX
    exact .succ X₀ M₁ f g k hT (h X₀ hB) (ih M₁ hM₁)

/-- Monotonicity of `triangRes` in `B`. -/
theorem triangRes_mono {B B' : ObjectProperty D} (h : B ≤ B') :
    triangRes B ≤ triangRes B' :=
  iSup_mono fun n ↦ triangResLE_mono h n

/-- Monotonicity of `triangCores` in `B`. -/
theorem triangCores_mono {B B' : ObjectProperty D} (h : B ≤ B') :
    triangCores B ≤ triangCores B' :=
  iSup_mono fun n ↦ triangCoresLE_mono h n

private lemma triangResLE_succ_of_containsZero (B : ObjectProperty D) [B.ContainsZero] (n : ℕ) :
    triangResLE B n ≤ triangResLE B (n + 1) := by
  induction n with
  | zero =>
    intro X hX
    obtain ⟨X₀, f, g, h, hT, hB⟩ := (triangResLE_zero_iff B X).mp hX
    have h0 : triangResLE B 0 (0 : D) := by
      rw [triangResLE_zero_eq_isoClosure]
      exact B.isoClosure.prop_zero
    exact .succ 0 X₀ f g h hT hB h0
  | succ n ih =>
    intro X hX
    obtain ⟨M₁, X₀, f, g, h, hT, hB, hM₁⟩ := (triangResLE_succ_iff B n X).mp hX
    exact .succ M₁ X₀ f g h hT hB (ih M₁ hM₁)

private lemma triangCoresLE_succ_of_containsZero (B : ObjectProperty D) [B.ContainsZero] (n : ℕ) :
    triangCoresLE B n ≤ triangCoresLE B (n + 1) := by
  induction n with
  | zero =>
    intro X hX
    obtain ⟨X₀, f, g, h, hT, hB⟩ := (triangCoresLE_zero_iff B X).mp hX
    have h0 : triangCoresLE B 0 (0 : D) := by
      rw [triangCoresLE_zero_eq_isoClosure]
      exact B.isoClosure.prop_zero
    exact .succ X₀ 0 f g h hT hB h0
  | succ n ih =>
    intro X hX
    obtain ⟨X₀, M₁, f, g, h, hT, hB, hM₁⟩ := (triangCoresLE_succ_iff B n X).mp hX
    exact .succ X₀ M₁ f g h hT hB (ih M₁ hM₁)

/-- Length monotonicity of `B.triangResLE` when `B` contains a zero object. -/
theorem triangResLE_mono_length (B : ObjectProperty D) [B.ContainsZero] {m n : ℕ} (h : m ≤ n) :
    triangResLE B m ≤ triangResLE B n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (triangResLE_succ_of_containsZero B k)

/-- Length monotonicity of `B.triangCoresLE` when `B` contains a zero object. -/
theorem triangCoresLE_mono_length (B : ObjectProperty D) [B.ContainsZero] {m n : ℕ} (h : m ≤ n) :
    triangCoresLE B m ≤ triangCoresLE B n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (triangCoresLE_succ_of_containsZero B k)

/-- `B.triangResLE n` contains zero when `B` contains zero. -/
instance instContainsZeroTriangResLE (B : ObjectProperty D) [B.ContainsZero] (n : ℕ) :
    (triangResLE B n).ContainsZero where
  exists_zero := by
    have h0 : triangResLE B 0 (0 : D) := by
      rw [triangResLE_zero_eq_isoClosure]
      exact B.isoClosure.prop_zero
    exact ⟨0, isZero_zero D, triangResLE_mono_length B (Nat.zero_le n) 0 h0⟩

/-- `B.triangCoresLE n` contains zero when `B` contains zero. -/
instance instContainsZeroTriangCoresLE (B : ObjectProperty D) [B.ContainsZero] (n : ℕ) :
    (triangCoresLE B n).ContainsZero where
  exists_zero := by
    have h0 : triangCoresLE B 0 (0 : D) := by
      rw [triangCoresLE_zero_eq_isoClosure]
      exact B.isoClosure.prop_zero
    exact ⟨0, isZero_zero D, triangCoresLE_mono_length B (Nat.zero_le n) 0 h0⟩

/-- `B.triangRes` contains zero when `B` contains zero. -/
instance instContainsZeroTriangRes (B : ObjectProperty D) [B.ContainsZero] :
    (triangRes B).ContainsZero where
  exists_zero := ⟨0, isZero_zero D, triangResLE_le_triangRes B 0 0 (triangResLE B 0).prop_zero⟩

/-- `B.triangCores` contains zero when `B` contains zero. -/
instance instContainsZeroTriangCores (B : ObjectProperty D) [B.ContainsZero] :
    (triangCores B).ContainsZero where
  exists_zero :=
    ⟨0, isZero_zero D, triangCoresLE_le_triangCores B 0 0 (triangCoresLE B 0).prop_zero⟩

private lemma biprod_distTriang {X₁ X₂ X₃ Y₁ Y₂ Y₃ : D}
    {u : X₁ ⟶ X₂} {v : X₂ ⟶ X₃} {w : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    {u' : Y₁ ⟶ Y₂} {v' : Y₂ ⟶ Y₃} {w' : Y₃ ⟶ Y₁⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u v w ∈ distTriang D) (hT' : Triangle.mk u' v' w' ∈ distTriang D) :
    ∃ h'' : X₃ ⊞ Y₃ ⟶ (X₁ ⊞ Y₁)⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.map u u') (biprod.map v v') h'' ∈ distTriang D := by
  let fam : Bool → Triangle D := fun b ↦ if b then Triangle.mk u v w else Triangle.mk u' v' w'
  let isoPi (f : Bool → D) : f true ⊞ f false ≅ ∏ᶜ f :=
    { hom := Pi.lift fun b ↦ match b with | true => biprod.fst | false => biprod.snd
      inv := biprod.lift (Pi.π f true) (Pi.π f false)
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext b; cases b <;> simp }
  have hProd : productTriangle fam ∈ distTriang D :=
    productTriangle_distinguished fam fun b ↦ by cases b <;> assumption
  let e₁ : X₁ ⊞ Y₁ ≅ (productTriangle fam).obj₁ := isoPi fun b ↦ (fam b).obj₁
  let e₂ : X₂ ⊞ Y₂ ≅ (productTriangle fam).obj₂ := isoPi fun b ↦ (fam b).obj₂
  let e₃ : X₃ ⊞ Y₃ ≅ (productTriangle fam).obj₃ := isoPi fun b ↦ (fam b).obj₃
  refine ⟨e₃.hom ≫ (productTriangle fam).mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hProd _ (Triangle.isoMk _ _ e₁ e₂ e₃ ?_ ?_ ?_)⟩
  · dsimp [productTriangle, e₁, e₂, isoPi, fam]
    apply Limits.Pi.hom_ext
    rintro (_ | _) <;> simp
  · dsimp [productTriangle, e₂, e₃, isoPi, fam]
    apply Limits.Pi.hom_ext
    rintro (_ | _) <;> simp
  · dsimp
    rw [assoc, assoc, ← Functor.map_comp, e₁.inv_hom_id,
      _root_.CategoryTheory.Functor.map_id, comp_id]

/-- Binary biproduct closure of `B.triangResLE n` when `B` is closed under binary biproducts. -/
theorem triangResLE_biprod {B : ObjectProperty D}
    (hB : ∀ ⦃U V : D⦄, B U → B V → B (U ⊞ V)) (n : ℕ) {X Y : D}
    (hX : triangResLE B n X) (hY : triangResLE B n Y) :
    triangResLE B n (X ⊞ Y) := by
  induction n generalizing X Y with
  | zero =>
    obtain ⟨X₀, f₁, g₁, k₁, hT₁, hBX₀⟩ := (triangResLE_zero_iff B X).mp hX
    obtain ⟨Y₀, f₂, g₂, k₂, hT₂, hBY₀⟩ := (triangResLE_zero_iff B Y).mp hY
    obtain ⟨k, hT⟩ := biprod_distTriang hT₁ hT₂
    let e0 : (0 : D) ≅ (0 : D) ⊞ (0 : D) :=
      IsZero.iso (isZero_zero D) ((IsZero.iff_id_eq_zero _).mpr (by ext))
    refine .zero (X₀ ⊞ Y₀) (e0.hom ≫ biprod.map f₁ f₂) (biprod.map g₁ g₂)
      (k ≫ e0.inv⟦(1 : ℤ)⟧') ?_ (hB hBX₀ hBY₀)
    exact isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ e0 (Iso.refl _) (Iso.refl _) (by simp) (by simp)
        (by dsimp; simp [← Functor.map_comp]))
  | succ n ih =>
    obtain ⟨M₁, X₀, f₁, g₁, k₁, hT₁, hBX₀, hM₁⟩ := (triangResLE_succ_iff B n X).mp hX
    obtain ⟨N₁, Y₀, f₂, g₂, k₂, hT₂, hBY₀, hN₁⟩ := (triangResLE_succ_iff B n Y).mp hY
    obtain ⟨k, hT⟩ := biprod_distTriang hT₁ hT₂
    exact .succ (M₁ ⊞ N₁) (X₀ ⊞ Y₀) (biprod.map f₁ f₂) (biprod.map g₁ g₂) k hT
      (hB hBX₀ hBY₀) (ih hM₁ hN₁)

/-- Binary biproduct closure of `B.triangCoresLE n` when `B` is closed under binary biproducts. -/
theorem triangCoresLE_biprod {B : ObjectProperty D}
    (hB : ∀ ⦃U V : D⦄, B U → B V → B (U ⊞ V)) (n : ℕ) {X Y : D}
    (hX : triangCoresLE B n X) (hY : triangCoresLE B n Y) :
    triangCoresLE B n (X ⊞ Y) := by
  induction n generalizing X Y with
  | zero =>
    obtain ⟨X₀, f₁, g₁, k₁, hT₁, hBX₀⟩ := (triangCoresLE_zero_iff B X).mp hX
    obtain ⟨Y₀, f₂, g₂, k₂, hT₂, hBY₀⟩ := (triangCoresLE_zero_iff B Y).mp hY
    obtain ⟨k, hT⟩ := biprod_distTriang hT₁ hT₂
    let e0 : (0 : D) ≅ (0 : D) ⊞ (0 : D) :=
      IsZero.iso (isZero_zero D) ((IsZero.iff_id_eq_zero _).mpr (by ext))
    refine .zero (X₀ ⊞ Y₀) (biprod.map f₁ f₂) (biprod.map g₁ g₂ ≫ e0.inv)
      (e0.hom ≫ k) ?_ (hB hBX₀ hBY₀)
    exact isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e0 (by simp) (by simp) (by simp))
  | succ n ih =>
    obtain ⟨X₀, M₁, f₁, g₁, k₁, hT₁, hBX₀, hM₁⟩ := (triangCoresLE_succ_iff B n X).mp hX
    obtain ⟨Y₀, N₁, f₂, g₂, k₂, hT₂, hBY₀, hN₁⟩ := (triangCoresLE_succ_iff B n Y).mp hY
    obtain ⟨k, hT⟩ := biprod_distTriang hT₁ hT₂
    exact .succ (X₀ ⊞ Y₀) (M₁ ⊞ N₁) (biprod.map f₁ f₂) (biprod.map g₁ g₂) k hT
      (hB hBX₀ hBY₀) (ih hM₁ hN₁)

/-- Binary biproduct closure of `B.triangRes` when `B` contains zero and is closed under `⊞`. -/
theorem triangRes_biprod {B : ObjectProperty D} [B.ContainsZero]
    (hB : ∀ ⦃U V : D⦄, B U → B V → B (U ⊞ V)) {X Y : D}
    (hX : triangRes B X) (hY : triangRes B Y) :
    triangRes B (X ⊞ Y) := by
  rw [triangRes_iff] at hX hY ⊢
  obtain ⟨m, hm⟩ := hX
  obtain ⟨n, hn⟩ := hY
  exact ⟨max m n, triangResLE_biprod hB (max m n)
    (triangResLE_mono_length B (Nat.le_max_left m n) X hm)
    (triangResLE_mono_length B (Nat.le_max_right m n) Y hn)⟩

/-- Binary biproduct closure of `B.triangCores` when `B` contains zero and is closed under `⊞`. -/
theorem triangCores_biprod {B : ObjectProperty D} [B.ContainsZero]
    (hB : ∀ ⦃U V : D⦄, B U → B V → B (U ⊞ V)) {X Y : D}
    (hX : triangCores B X) (hY : triangCores B Y) :
    triangCores B (X ⊞ Y) := by
  rw [triangCores_iff] at hX hY ⊢
  obtain ⟨m, hm⟩ := hX
  obtain ⟨n, hn⟩ := hY
  exact ⟨max m n, triangCoresLE_biprod hB (max m n)
    (triangCoresLE_mono_length B (Nat.le_max_left m n) X hm)
    (triangCoresLE_mono_length B (Nat.le_max_right m n) Y hn)⟩

/-- Positive shift step on `triangResLE`: when `B` contains a zero object, `B.triangResLE n X`
implies `B.triangResLE (n + 1) (X⟦(1 : ℤ)⟧)` via `contractible_distinguished₂ X`. -/
theorem triangResLE_shift_one {B : ObjectProperty D} [B.ContainsZero] {n : ℕ} {X : D}
    (hX : triangResLE B n X) : triangResLE B (n + 1) (X⟦(1 : ℤ)⟧) := by
  obtain ⟨Z₀, hZ₀, hBZ₀⟩ := B.exists_prop_of_containsZero
  let e0 : Z₀ ≅ (0 : D) := IsZero.iso hZ₀ (isZero_zero D)
  refine .succ X Z₀ 0 0 (𝟙 (X⟦(1 : ℤ)⟧)) ?_ hBZ₀ hX
  exact isomorphic_distinguished _ (contractible_distinguished₂ X) _
    (Triangle.isoMk _ _ (Iso.refl _) e0 (Iso.refl _) (by simp) (by simp) (by simp))

/-- Negative shift step on `triangCoresLE`: when `B` contains a zero object, `B.triangCoresLE n X`
implies `B.triangCoresLE (n + 1) (X⟦(-1 : ℤ)⟧)` via `contractible_distinguished₂ (X⟦-1⟧)`. -/
theorem triangCoresLE_shift_neg_one {B : ObjectProperty D} [B.ContainsZero] {n : ℕ} {X : D}
    (hX : triangCoresLE B n X) : triangCoresLE B (n + 1) (X⟦(-1 : ℤ)⟧) := by
  obtain ⟨Z₀, hZ₀, hBZ₀⟩ := B.exists_prop_of_containsZero
  let e0 : Z₀ ≅ (0 : D) := IsZero.iso hZ₀ (isZero_zero D)
  let eX : X ≅ (X⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
    (shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (by lia)).symm.app X
  refine .succ Z₀ X 0 0 eX.hom ?_ hBZ₀ hX
  exact isomorphic_distinguished _ (contractible_distinguished₂ (X⟦(-1 : ℤ)⟧)) _
    (Triangle.isoMk _ _ (Iso.refl _) e0 eX (by simp) (by simp) (by simp))

/-- When `B` contains a zero object, `B.triangRes` is closed under the positive shift `⟦1⟧`. -/
theorem triangRes_shift_one {B : ObjectProperty D} [B.ContainsZero] {X : D}
    (hX : triangRes B X) : triangRes B (X⟦(1 : ℤ)⟧) := by
  rw [triangRes_iff] at hX ⊢
  obtain ⟨n, hn⟩ := hX
  exact ⟨n + 1, triangResLE_shift_one hn⟩

/-- When `B` contains a zero object, `B.triangCores` is closed under the negative shift `⟦-1⟧`. -/
theorem triangCores_shift_neg_one {B : ObjectProperty D} [B.ContainsZero] {X : D}
    (hX : triangCores B X) : triangCores B (X⟦(-1 : ℤ)⟧) := by
  rw [triangCores_iff] at hX ⊢
  obtain ⟨n, hn⟩ := hX
  exact ⟨n + 1, triangCoresLE_shift_neg_one hn⟩

/-- Opposite-category duality: `(B.op).triangResLE n = (B.triangCoresLE n).op`. -/
theorem triangResLE_op (B : ObjectProperty D) (n : ℕ) :
    triangResLE (B.op) n = (triangCoresLE B n).op := by
  induction n with
  | zero =>
    rw [triangResLE_zero_eq_isoClosure, triangCoresLE_zero_eq_isoClosure, op_isoClosure]
  | succ n ih =>
    ext Y
    change triangResLE (B.op) (n + 1) (op Y.unop) ↔ triangCoresLE B (n + 1) Y.unop
    rw [triangResLE_succ_iff, triangCoresLE_succ_iff]
    constructor
    · rintro ⟨M₁, X₀, f, g, h, hT, hB, hM₁⟩
      have hTu := Pretriangulated.unop_distinguished _ hT
      have hM₁' : triangCoresLE B n M₁.unop := by
        have : (triangCoresLE B n).op M₁ := ih ▸ hM₁
        exact this
      exact ⟨X₀.unop, M₁.unop, g.unop, f.unop, _, hTu, hB, hM₁'⟩
    · rintro ⟨X₀, M₁, f, g, h, hT, hB, hM₁⟩
      have hTo := Pretriangulated.op_distinguished _ hT
      have hM₁' : triangResLE (B.op) n (op M₁) := ih.symm ▸ hM₁
      exact ⟨op M₁, op X₀, g.op, f.op, _, hTo, hB, hM₁'⟩

/-- Opposite-category duality: `(B.op).triangCoresLE n = (B.triangResLE n).op`. -/
theorem triangCoresLE_op (B : ObjectProperty D) (n : ℕ) :
    triangCoresLE (B.op) n = (triangResLE B n).op := by
  induction n with
  | zero =>
    rw [triangCoresLE_zero_eq_isoClosure, triangResLE_zero_eq_isoClosure, op_isoClosure]
  | succ n ih =>
    ext Y
    change triangCoresLE (B.op) (n + 1) (op Y.unop) ↔ triangResLE B (n + 1) Y.unop
    rw [triangCoresLE_succ_iff, triangResLE_succ_iff]
    constructor
    · rintro ⟨X₀, M₁, f, g, h, hT, hB, hM₁⟩
      have hTu := Pretriangulated.unop_distinguished _ hT
      have hM₁' : triangResLE B n M₁.unop := by
        have : (triangResLE B n).op M₁ := ih ▸ hM₁
        exact this
      exact ⟨M₁.unop, X₀.unop, g.unop, f.unop, _, hTu, hB, hM₁'⟩
    · rintro ⟨M₁, X₀, f, g, h, hT, hB, hM₁⟩
      have hTo := Pretriangulated.op_distinguished _ hT
      have hM₁' : triangCoresLE (B.op) n (op M₁) := ih.symm ▸ hM₁
      exact ⟨op X₀, op M₁, g.op, f.op, _, hTo, hB, hM₁'⟩

/-- Un-opposite duality: `(B.unop).triangResLE n = (B.triangCoresLE n).unop`. -/
theorem triangResLE_unop (B : ObjectProperty Dᵒᵖ) (n : ℕ) :
    triangResLE (B.unop) n = (triangCoresLE B n).unop := by
  ext X
  change triangResLE (B.unop) n X ↔ triangCoresLE B n (op X)
  rw [← B.op_unop, triangCoresLE_op]
  rfl

/-- Un-opposite duality: `(B.unop).triangCoresLE n = (B.triangResLE n).unop`. -/
theorem triangCoresLE_unop (B : ObjectProperty Dᵒᵖ) (n : ℕ) :
    triangCoresLE (B.unop) n = (triangResLE B n).unop := by
  ext X
  change triangCoresLE (B.unop) n X ↔ triangResLE B n (op X)
  rw [← B.op_unop, triangResLE_op]
  rfl

/-- Opposite-category duality: `(B.op).triangRes = B.triangCores.op`. -/
theorem triangRes_op (B : ObjectProperty D) : triangRes (B.op) = (triangCores B).op := by
  ext Y
  change triangRes (B.op) Y ↔ triangCores B Y.unop
  simp only [triangRes_iff, triangCores_iff, triangResLE_op]
  rfl

/-- Opposite-category duality: `(B.op).triangCores = B.triangRes.op`. -/
theorem triangCores_op (B : ObjectProperty D) : triangCores (B.op) = (triangRes B).op := by
  ext Y
  change triangCores (B.op) Y ↔ triangRes B Y.unop
  simp only [triangCores_iff, triangRes_iff, triangCoresLE_op]
  rfl

/-- Un-opposite duality: `(B.unop).triangRes = B.triangCores.unop`. -/
theorem triangRes_unop (B : ObjectProperty Dᵒᵖ) : triangRes (B.unop) = (triangCores B).unop := by
  ext X
  change triangRes (B.unop) X ↔ triangCores B (op X)
  simp only [triangRes_iff, triangCores_iff, triangResLE_unop]
  rfl

/-- Un-opposite duality: `(B.unop).triangCores = B.triangRes.unop`. -/
theorem triangCores_unop (B : ObjectProperty Dᵒᵖ) : triangCores (B.unop) = (triangRes B).unop := by
  ext X
  change triangCores (B.unop) X ↔ triangRes B (op X)
  simp only [triangCores_iff, triangRes_iff, triangCoresLE_unop]
  rfl

private lemma triangResLE_le_triangEnvelopeIter (B : ObjectProperty D) (n : ℕ) :
    triangResLE B n ≤ B.triangEnvelopeIter n := by
  induction n with
  | zero =>
    rw [triangResLE_zero_eq_isoClosure, isoClosure_le_iff]
    exact B.le_triangEnvelopeIter 0
  | succ n ih =>
    intro X hX
    obtain ⟨M₁, X₀, f, g, h, hT, hBX₀, hM₁⟩ := (triangResLE_succ_iff B n X).mp hX
    rw [B.triangEnvelopeIter_succ n]
    refine le_retractClosure _ X ⟨X₀, M₁⟦(1 : ℤ)⟧, g, h, -f⟦(1 : ℤ)⟧',
      rot_of_distTriang _ hT, ?_, ?_⟩
    · rw [← B.triangEnvelopeIter_zero]
      exact B.le_triangEnvelopeIter 0 X₀ hBX₀
    · exact (B.triangEnvelopeIter n).le_shift (1 : ℤ) M₁ (ih M₁ hM₁)

/-- Every finite `B`-resolution lies in the triangulated envelope `B.triangEnvelope`. -/
theorem triangRes_le_triangEnvelope (B : ObjectProperty D) :
    triangRes B ≤ B.triangEnvelope :=
  iSup_le fun n ↦ (triangResLE_le_triangEnvelopeIter B n).trans
    (B.triangEnvelopeIter_le_triangEnvelope n)

private lemma triangCoresLE_le_triangEnvelopeIter [_root_.CategoryTheory.IsTriangulated D]
    (B : ObjectProperty D) (n : ℕ) :
    triangCoresLE B n ≤ B.triangEnvelopeIter n := by
  induction n with
  | zero =>
    rw [triangCoresLE_zero_eq_isoClosure, isoClosure_le_iff]
    exact B.le_triangEnvelopeIter 0
  | succ n ih =>
    intro X hX
    obtain ⟨X₀, M₁, f, g, h, hT, hBX₀, hM₁⟩ := (triangCoresLE_succ_iff B n X).mp hX
    rw [B.triangEnvelopeIter_succ' n]
    refine le_retractClosure _ X ⟨M₁⟦(-1 : ℤ)⟧, X₀, _, _, _,
      inv_rot_of_distTriang _ hT, ?_, ?_⟩
    · exact (B.triangEnvelopeIter n).le_shift (-1 : ℤ) M₁ (ih M₁ hM₁)
    · rw [← B.triangEnvelopeIter_zero]
      exact B.le_triangEnvelopeIter 0 X₀ hBX₀

/-- In a triangulated category, every finite `B`-coresolution lies in `B.triangEnvelope`. -/
theorem triangCores_le_triangEnvelope [_root_.CategoryTheory.IsTriangulated D]
    (B : ObjectProperty D) : triangCores B ≤ B.triangEnvelope :=
  iSup_le fun n ↦ (triangCoresLE_le_triangEnvelopeIter B n).trans
    (B.triangEnvelopeIter_le_triangEnvelope n)

/-! ### Wei's shift-union theorem -/

/-- **Wei's Shift-Union Theorem (finite length)**: if `B` is suspended, an object `X` admits a
`B`-coresolution of length at most `n` if and only if `B (X⟦(n : ℤ)⟧)` holds. -/
theorem triangCoresLE_iff_shift_of_isSuspended (B : ObjectProperty D) [IsSuspended B]
    (n : ℕ) (X : D) : triangCoresLE B n X ↔ B (X⟦(n : ℤ)⟧) := by
  induction n generalizing X with
  | zero =>
    rw [triangCoresLE_zero_eq_self, Nat.cast_zero]
    exact (B.prop_iff_of_iso ((shiftFunctorZero D ℤ).app X)).symm
  | succ n ih =>
    rw [triangCoresLE_succ_iff]
    constructor
    · rintro ⟨X₀, M₁, f, g, h, hT, hBX₀, hM₁⟩
      have hM₁n : B (M₁⟦(n : ℤ)⟧) := (ih M₁).mp hM₁
      have hX₀n : B (X₀⟦(n : ℤ)⟧) := IsSuspended.le_shift_of_nonneg (Nat.cast_nonneg n) hBX₀
      have hTs := rot_of_distTriang _ (Triangle.shift_distinguished _ hT (n : ℤ))
      have hXn1 : B ((X⟦(n : ℤ)⟧)⟦(1 : ℤ)⟧) :=
        B.ext_of_isTriangulatedClosed₃ _ hTs hX₀n hM₁n
      exact B.prop_of_iso
        ((shiftFunctorAdd' D (n : ℤ) (1 : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)).symm.app X)
        hXn1
    · intro hX
      have hX1 : B ((X⟦(1 : ℤ)⟧)⟦(n : ℤ)⟧) := B.prop_of_iso
        ((shiftFunctorAdd' D (1 : ℤ) (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)).app X) hX
      exact ⟨0, X⟦(1 : ℤ)⟧, 0, 0, 𝟙 (X⟦(1 : ℤ)⟧), contractible_distinguished₂ X,
        B.prop_zero, (ih (X⟦(1 : ℤ)⟧)).mpr hX1⟩

/-- **Wei's Shift-Union Theorem**: if `B` is suspended, `B.triangCores X` holds iff `B (X⟦i⟧)`
holds for some `i : ℤ`. -/
theorem triangCores_iff_exists_shift_int_of_isSuspended (B : ObjectProperty D) [IsSuspended B]
    (X : D) : triangCores B X ↔ ∃ i : ℤ, B (X⟦i⟧) := by
  rw [triangCores_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨(n : ℤ), (triangCoresLE_iff_shift_of_isSuspended B n X).mp hn⟩
  · rintro ⟨i, hi⟩
    by_cases h0 : 0 ≤ i
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      exact ⟨n, (triangCoresLE_iff_shift_of_isSuspended B n X).mpr hi⟩
    · refine ⟨0, (triangCoresLE_iff_shift_of_isSuspended B 0 X).mpr ?_⟩
      have hni : B ((X⟦i⟧)⟦-i⟧) := IsSuspended.le_shift_of_nonneg (by omega) hi
      have hX : B X := B.prop_of_iso ((shiftFunctorCompIsoId D i (-i) (by lia)).app X) hni
      simpa only [Nat.cast_zero] using B.prop_of_iso ((shiftFunctorZero D ℤ).symm.app X) hX

/-- **Wei's Shift-Union Theorem (essential shift union)**: if `B` is suspended, `B.triangCores X`
holds iff `X ≅ Y⟦i⟧` for some `i : ℤ` and `Y` satisfying `B Y`. -/
theorem triangCores_iff_exists_obj_shift_iso_of_isSuspended (B : ObjectProperty D) [IsSuspended B]
    (X : D) : triangCores B X ↔ ∃ (i : ℤ) (Y : D), B Y ∧ Nonempty (X ≅ Y⟦i⟧) := by
  rw [triangCores_iff_exists_shift_int_of_isSuspended B]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨-j, X⟦j⟧, hj, ⟨(shiftFunctorCompIsoId D j (-j) (by lia)).symm.app X⟩⟩
  · rintro ⟨i, Y, hY, ⟨e⟩⟩
    refine ⟨-i, ?_⟩
    exact B.prop_of_iso
      ((shiftFunctor D (-i)).mapIso e ≪≫ (shiftFunctorCompIsoId D i (-i) (by lia)).app Y).symm hY

/-- **Wei's Shift-Union Theorem (triangulated closure)**: if `B` is suspended, `B.triangCores` is
a triangulated subcategory of `D` (without requiring the octahedral axiom on `D`). -/
instance instIsTriangulatedTriangCoresOfIsSuspended (B : ObjectProperty D) [IsSuspended B] :
    (triangCores B).IsTriangulated where
  isStableUnderShiftBy a :=
    { le_shift X hX := by
        rw [prop_shift_iff]
        rw [triangCores_iff_exists_shift_int_of_isSuspended B] at hX ⊢
        obtain ⟨i, hi⟩ := hX
        exact ⟨i - a, B.prop_of_iso ((shiftFunctorAdd' D a (i - a) i (by lia)).app X) hi⟩ }
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    rw [triangCores_iff] at h₁ h₃ ⊢
    obtain ⟨n₁, hn₁⟩ := h₁
    obtain ⟨n₃, hn₃⟩ := h₃
    let N : ℕ := max n₁ n₃
    have h₁N : B (T.obj₁⟦(N : ℤ)⟧) := by
      have h₁' := (triangCoresLE_iff_shift_of_isSuspended B n₁ T.obj₁).mp hn₁
      have hsh : B ((T.obj₁⟦(n₁ : ℤ)⟧)⟦(N : ℤ) - (n₁ : ℤ)⟧) :=
        IsSuspended.le_shift_of_nonneg (by have := Nat.le_max_left n₁ n₃; omega) h₁'
      exact B.prop_of_iso
        ((shiftFunctorAdd' D (n₁ : ℤ) ((N : ℤ) - (n₁ : ℤ)) (N : ℤ) (by lia)).symm.app T.obj₁) hsh
    have h₃N : B (T.obj₃⟦(N : ℤ)⟧) := by
      have h₃' := (triangCoresLE_iff_shift_of_isSuspended B n₃ T.obj₃).mp hn₃
      have hsh : B ((T.obj₃⟦(n₃ : ℤ)⟧)⟦(N : ℤ) - (n₃ : ℤ)⟧) :=
        IsSuspended.le_shift_of_nonneg (by have := Nat.le_max_right n₁ n₃; omega) h₃'
      exact B.prop_of_iso
        ((shiftFunctorAdd' D (n₃ : ℤ) ((N : ℤ) - (n₃ : ℤ)) (N : ℤ) (by lia)).symm.app T.obj₃) hsh
    refine ⟨N, (triangCoresLE_iff_shift_of_isSuspended B N T.obj₂).mpr ?_⟩
    exact B.ext_of_isTriangulatedClosed₂ _ (Triangle.shift_distinguished T hT (N : ℤ)) h₁N h₃N

/-- If `B` is suspended and stable under retracts, then `B.triangCores` is stable under retracts. -/
instance instIsStableUnderRetractsTriangCoresOfIsSuspended (B : ObjectProperty D) [IsSuspended B]
    [B.IsStableUnderRetracts] : (triangCores B).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    rw [triangCores_iff_exists_shift_int_of_isSuspended B] at hY ⊢
    obtain ⟨i, hi⟩ := hY
    exact ⟨i, B.prop_of_retract (r.map (shiftFunctor D i)) hi⟩

/-- **Dual Wei Shift-Union Theorem (finite length)**: if `B` is cosuspended, an object `X` admits a
`B`-resolution of length at most `n` if and only if `B (X⟦-(n : ℤ)⟧)` holds. -/
theorem triangResLE_iff_shift_of_isCosuspended (B : ObjectProperty D) [IsCosuspended B]
    (n : ℕ) (X : D) : triangResLE B n X ↔ B (X⟦-(n : ℤ)⟧) := by
  change (triangResLE B n).op (op X) ↔ _
  rw [← triangCoresLE_op, triangCoresLE_iff_shift_of_isSuspended B.op n (op X)]
  exact B.prop_iff_of_iso (((shiftFunctorOpIso D (n : ℤ) (-(n : ℤ)) (by lia)).app (op X)).unop.symm)

/-- **Dual Wei Shift-Union Theorem**: if `B` is cosuspended, `B.triangRes X` holds iff `B (X⟦i⟧)`
holds for some `i : ℤ`. -/
theorem triangRes_iff_exists_shift_int_of_isCosuspended (B : ObjectProperty D) [IsCosuspended B]
    (X : D) : triangRes B X ↔ ∃ i : ℤ, B (X⟦i⟧) := by
  change (triangRes B).op (op X) ↔ _
  rw [← triangCores_op, triangCores_iff_exists_shift_int_of_isSuspended B.op (op X)]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨-i, B.prop_of_iso (((shiftFunctorOpIso D i (-i) (by lia)).app (op X)).unop.symm) hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨-i, B.prop_of_iso (((shiftFunctorOpIso D (-i) i (by lia)).app (op X)).unop) hi⟩

/-- **Dual Wei Shift-Union Theorem (essential shift union)**: if `B` is cosuspended, `B.triangRes X`
holds iff `X ≅ Y⟦i⟧` for some `i : ℤ` and `Y` satisfying `B Y`. -/
theorem triangRes_iff_exists_obj_shift_iso_of_isCosuspended (B : ObjectProperty D)
    [IsCosuspended B] (X : D) :
    triangRes B X ↔ ∃ (i : ℤ) (Y : D), B Y ∧ Nonempty (X ≅ Y⟦i⟧) := by
  rw [triangRes_iff_exists_shift_int_of_isCosuspended B]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨-j, X⟦j⟧, hj, ⟨(shiftFunctorCompIsoId D j (-j) (by lia)).symm.app X⟩⟩
  · rintro ⟨i, Y, hY, ⟨e⟩⟩
    refine ⟨-i, ?_⟩
    exact B.prop_of_iso
      ((shiftFunctor D (-i)).mapIso e ≪≫ (shiftFunctorCompIsoId D i (-i) (by lia)).app Y).symm hY

/-- **Dual Wei Shift-Union Theorem (triangulated closure)**: if `B` is cosuspended, `B.triangRes`
is a triangulated subcategory of `D`. -/
instance instIsTriangulatedTriangResOfIsCosuspended (B : ObjectProperty D) [IsCosuspended B] :
    (triangRes B).IsTriangulated := by
  have : (triangRes B).op.IsTriangulated := by
    rw [← triangCores_op]
    infer_instance
  exact (inferInstance : (triangRes B).op.unop.IsTriangulated)

/-- If `B` is cosuspended and stable under retracts, then `B.triangRes` is stable under retracts. -/
instance instIsStableUnderRetractsTriangResOfIsCosuspended (B : ObjectProperty D) [IsCosuspended B]
    [B.IsStableUnderRetracts] : (triangRes B).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    rw [triangRes_iff_exists_shift_int_of_isCosuspended B] at hY ⊢
    obtain ⟨i, hi⟩ := hY
    exact ⟨i, B.prop_of_retract (r.map (shiftFunctor D i)) hi⟩

end Resolutions

/-! ### Special subcategory-relative approximations and Eilenberg's swindle -/

section SpecialApproximationsPre

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- An object property `A` on a pretriangulated category `D` is **specially covariantly finite in
`B`** if every `X` satisfying `B X` sits in a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with `A Y`
such that every morphism `Z ⟶ A'⟦1⟧` (`A A'`) vanishes. -/
@[expose] def IsSpeciallyCovariantlyFiniteIn (A B : ObjectProperty D) : Prop :=
  ∀ ⦃X : D⦄, B X →
    ∃ (Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang D ∧ A Y ∧
      ∀ ⦃A' : D⦄, A A' → ∀ φ : Z ⟶ A'⟦(1 : ℤ)⟧, φ = 0

/-- Propositional unfolding of `IsSpeciallyCovariantlyFiniteIn`. -/
lemma isSpeciallyCovariantlyFiniteIn_def (A B : ObjectProperty D) :
    IsSpeciallyCovariantlyFiniteIn A B =
      (∀ ⦃X : D⦄, B X →
        ∃ (Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
          Triangle.mk f g h ∈ distTriang D ∧ A Y ∧
          ∀ ⦃A' : D⦄, A A' → ∀ φ : Z ⟶ A'⟦(1 : ℤ)⟧, φ = 0) :=
  rfl

@[grind =]
lemma isSpeciallyCovariantlyFiniteIn_iff (A B : ObjectProperty D) :
    IsSpeciallyCovariantlyFiniteIn A B ↔
      ∀ ⦃X : D⦄, B X →
        ∃ (Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
          Triangle.mk f g h ∈ distTriang D ∧ A Y ∧
          ∀ ⦃A' : D⦄, A A' → ∀ φ : Z ⟶ A'⟦(1 : ℤ)⟧, φ = 0 :=
  Iff.rfl

/-- Restricting the ambient domain `B' ≤ B` preserves `IsSpeciallyCovariantlyFiniteIn`. -/
lemma IsSpeciallyCovariantlyFiniteIn.mono_right {A B B' : ObjectProperty D}
    (h : IsSpeciallyCovariantlyFiniteIn A B) (hBB' : B' ≤ B) :
    IsSpeciallyCovariantlyFiniteIn A B' :=
  fun _ hX ↦ h (hBB' _ hX)

/-- Every specially covariantly finite object property in `B` is covariantly finite in `B`. -/
theorem IsSpeciallyCovariantlyFiniteIn.isCovariantlyFiniteIn {A B : ObjectProperty D}
    (h : IsSpeciallyCovariantlyFiniteIn A B) : IsCovariantlyFiniteIn A B := by
  intro X hX
  obtain ⟨Y, Z, f, g, k, hT, hAY, hvan⟩ := h hX
  refine ⟨Y, f, hAY, fun A' hAA' u ↦ ?_⟩
  have hTinv := inv_rot_of_distTriang _ hT
  have hzero : (Triangle.mk f g k).invRotate.mor₁ ≫ (u : (Triangle.mk f g k).invRotate.obj₂ ⟶ A') =
      0 := by
    change (-k⟦(-1 : ℤ)⟧' ≫ (shiftEquiv D (1 : ℤ)).unitIso.inv.app X) ≫ u = 0
    apply (shiftFunctor D (1 : ℤ)).map_injective
    rw [Functor.map_zero]
    let eZ : Z ≅ (Z⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
      (shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (by lia)).symm.app Z
    rw [← cancel_epi eZ.hom, comp_zero]
    exact hvan hAA' _
  obtain ⟨v, hv⟩ := Triangle.yoneda_exact₂ _ hTinv u hzero
  exact ⟨v, hv.symm⟩

/-- When `A` is suspended and specially covariantly finite in `B`, the cone `Z` of the special left
`A`-approximation triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` satisfies `Hom(Z, A'⟦n⟧) = 0` for all `A' ∈ A` and
all `n > 0`. -/
theorem IsSpeciallyCovariantlyFiniteIn.exists_triangle_shift_pos_zero {A B : ObjectProperty D}
    [IsSuspended A] (h : IsSpeciallyCovariantlyFiniteIn A B) {X : D} (hX : B X) :
    ∃ (Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g k ∈ distTriang D ∧ A Y ∧
      ∀ ⦃n : ℤ⦄, 0 < n → ∀ ⦃A' : D⦄, A A' → ∀ φ : Z ⟶ A'⟦n⟧, φ = 0 := by
  obtain ⟨Y, Z, f, g, k, hT, hAY, hvan⟩ := h hX
  refine ⟨Y, Z, f, g, k, hT, hAY, fun n hn A' hAA' φ ↦ ?_⟩
  have hAn : A (A'⟦n - 1⟧) := IsSuspended.le_shift_of_nonneg (by omega) hAA'
  let e : A'⟦n⟧ ≅ (A'⟦n - 1⟧)⟦(1 : ℤ)⟧ :=
    (shiftFunctorAdd' D (n - 1) (1 : ℤ) n (by lia)).app A'
  rw [← cancel_mono e.hom, zero_comp]
  exact hvan hAn (φ ≫ e.hom)

/-- An object property `A` on a pretriangulated category `D` is **specially contravariantly finite
in `B`** if every `X` satisfying `B X` sits in a distinguished triangle `Z ⟶ Y ⟶ X ⟶ Z⟦1⟧` with
`A Y` such that every morphism `A' ⟶ Z⟦1⟧` (`A A'`) vanishes. -/
@[expose] def IsSpeciallyContravariantlyFiniteIn (A B : ObjectProperty D) : Prop :=
  ∀ ⦃X : D⦄, B X →
    ∃ (Z Y : D) (f : Z ⟶ Y) (g : Y ⟶ X) (h : X ⟶ Z⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang D ∧ A Y ∧
      ∀ ⦃A' : D⦄, A A' → ∀ φ : A' ⟶ Z⟦(1 : ℤ)⟧, φ = 0

/-- Propositional unfolding of `IsSpeciallyContravariantlyFiniteIn`. -/
lemma isSpeciallyContravariantlyFiniteIn_def (A B : ObjectProperty D) :
    IsSpeciallyContravariantlyFiniteIn A B =
      (∀ ⦃X : D⦄, B X →
        ∃ (Z Y : D) (f : Z ⟶ Y) (g : Y ⟶ X) (h : X ⟶ Z⟦(1 : ℤ)⟧),
          Triangle.mk f g h ∈ distTriang D ∧ A Y ∧
          ∀ ⦃A' : D⦄, A A' → ∀ φ : A' ⟶ Z⟦(1 : ℤ)⟧, φ = 0) :=
  rfl

@[grind =]
lemma isSpeciallyContravariantlyFiniteIn_iff (A B : ObjectProperty D) :
    IsSpeciallyContravariantlyFiniteIn A B ↔
      ∀ ⦃X : D⦄, B X →
        ∃ (Z Y : D) (f : Z ⟶ Y) (g : Y ⟶ X) (h : X ⟶ Z⟦(1 : ℤ)⟧),
          Triangle.mk f g h ∈ distTriang D ∧ A Y ∧
          ∀ ⦃A' : D⦄, A A' → ∀ φ : A' ⟶ Z⟦(1 : ℤ)⟧, φ = 0 :=
  Iff.rfl

/-- Restricting the ambient domain `B' ≤ B` preserves `IsSpeciallyContravariantlyFiniteIn`. -/
lemma IsSpeciallyContravariantlyFiniteIn.mono_right {A B B' : ObjectProperty D}
    (h : IsSpeciallyContravariantlyFiniteIn A B) (hBB' : B' ≤ B) :
    IsSpeciallyContravariantlyFiniteIn A B' :=
  fun _ hX ↦ h (hBB' _ hX)

/-- Every specially contravariantly finite object property in `B` is contravariantly finite in
`B`. -/
theorem IsSpeciallyContravariantlyFiniteIn.isContravariantlyFiniteIn {A B : ObjectProperty D}
    (h : IsSpeciallyContravariantlyFiniteIn A B) : IsContravariantlyFiniteIn A B := by
  intro X hX
  obtain ⟨Z, Y, f, g, k, hT, hAY, hvan⟩ := h hX
  refine ⟨Y, g, hAY, fun A' hAA' u ↦ ?_⟩
  obtain ⟨v, hv⟩ := Triangle.coyoneda_exact₃ _ hT u (hvan hAA' (u ≫ k))
  exact ⟨v, hv.symm⟩

end SpecialApproximationsPre

section OpHomShiftHelper

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive]

private lemma op_hom_shift_one_zero_iff (Z A' : D) :
    (∀ φ : op Z ⟶ (op A')⟦(1 : ℤ)⟧, φ = 0) ↔ ∀ ψ : A' ⟶ Z⟦(1 : ℤ)⟧, ψ = 0 := by
  let eOp : (op A')⟦(1 : ℤ)⟧ ≅ op (A'⟦(-1 : ℤ)⟧) :=
    (shiftFunctorOpIso D 1 (-1) (by lia)).app (op A')
  constructor
  · intro h ψ
    apply (shiftFunctor D (-1 : ℤ)).map_injective
    rw [Functor.map_zero]
    let eZ : (Z⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ Z :=
      (shiftFunctorCompIsoId D (1 : ℤ) (-1 : ℤ) (by lia)).app Z
    rw [← cancel_mono eZ.hom, zero_comp]
    have h1 : (ψ⟦(-1 : ℤ)⟧' ≫ eZ.hom).op ≫ eOp.inv = 0 := h _
    have h2 : (ψ⟦(-1 : ℤ)⟧' ≫ eZ.hom).op = 0 := by
      rw [← cancel_mono eOp.inv, zero_comp]
      exact h1
    exact Quiver.Hom.op_inj (by simpa using h2)
  · intro h φ
    rw [← cancel_mono eOp.hom, zero_comp]
    apply Quiver.Hom.unop_inj
    simp only [unop_zero]
    let u : A'⟦(-1 : ℤ)⟧ ⟶ Z := (φ ≫ eOp.hom).unop
    change u = 0
    apply (shiftFunctor D (1 : ℤ)).map_injective
    rw [Functor.map_zero]
    let eA : A' ≅ (A'⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
      (shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (by lia)).symm.app A'
    rw [← cancel_epi eA.hom, comp_zero]
    exact h (eA.hom ≫ u⟦(1 : ℤ)⟧')

end OpHomShiftHelper

section SpecialApproximationsAndSwindle

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Opposite-category duality between `IsSpeciallyCovariantlyFiniteIn` and
`IsSpeciallyContravariantlyFiniteIn`. -/
@[simp, grind =]
theorem isSpeciallyCovariantlyFiniteIn_op_iff (A B : ObjectProperty D) :
    IsSpeciallyCovariantlyFiniteIn A.op B.op ↔ IsSpeciallyContravariantlyFiniteIn A B := by
  constructor
  · intro h X hX
    obtain ⟨Y, Z, f, g, k, hT, hAY, hvan⟩ := h (X := op X) hX
    have hTu := Pretriangulated.unop_distinguished _ hT
    refine ⟨Z.unop, Y.unop, g.unop, f.unop, _, hTu, hAY, fun A' hAA' ψ ↦ ?_⟩
    exact (op_hom_shift_one_zero_iff Z.unop A').mp (fun φ ↦ hvan (A' := op A') hAA' φ) ψ
  · intro h X hX
    obtain ⟨Z, Y, f, g, k, hT, hAY, hvan⟩ := h (X := X.unop) hX
    have hTo := Pretriangulated.op_distinguished _ hT
    refine ⟨op Y, op Z, g.op, f.op, _, hTo, hAY, fun A' hAA' φ ↦ ?_⟩
    exact (op_hom_shift_one_zero_iff Z A'.unop).mpr (fun ψ ↦ hvan hAA' ψ) φ

/-- Opposite-category duality between `IsSpeciallyContravariantlyFiniteIn` and
`IsSpeciallyCovariantlyFiniteIn`. -/
@[simp, grind =]
theorem isSpeciallyContravariantlyFiniteIn_op_iff (A B : ObjectProperty D) :
    IsSpeciallyContravariantlyFiniteIn A.op B.op ↔ IsSpeciallyCovariantlyFiniteIn A B := by
  constructor
  · intro h X hX
    obtain ⟨Z, Y, f, g, k, hT, hAY, hvan⟩ := h (X := op X) hX
    have hTu := Pretriangulated.unop_distinguished _ hT
    refine ⟨Y.unop, Z.unop, g.unop, f.unop, _, hTu, hAY, fun A' hAA' φ ↦ ?_⟩
    exact (op_hom_shift_one_zero_iff A' Z.unop).mp (fun ψ ↦ hvan (A' := op A') hAA' ψ) φ
  · intro h X hX
    obtain ⟨Y, Z, f, g, k, hT, hAY, hvan⟩ := h (X := X.unop) hX
    have hTo := Pretriangulated.op_distinguished _ hT
    refine ⟨op Z, op Y, g.op, f.op, _, hTo, hAY, fun A' hAA' ψ ↦ ?_⟩
    exact (op_hom_shift_one_zero_iff A'.unop Z).mpr (fun φ ↦ hvan hAA' φ) ψ

/-- **Eilenberg's Swindle for Suspended Intersections**: if `Y` is suspended, `Q` is stable under
retracts, `D` has countable coproducts, and `Y ⊓ Q` is closed under countable coproducts, then
`Y ⊓ Q` is stable under retracts (via `Retract.biprodSigmaIso` on `X ⊞ N^(ℕ) ≅ N^(ℕ)` and
`IsSuspended.of_biprod_left`). -/
theorem isStableUnderRetracts_inf_of_isSuspended (Y Q : ObjectProperty D) [IsSuspended Y]
    [Q.IsStableUnderRetracts] [HasCoproductsOfShape ℕ D]
    [(Y ⊓ Q).IsClosedUnderColimitsOfShape (Discrete ℕ)] :
    (Y ⊓ Q).IsStableUnderRetracts where
  of_retract {X N} r hN := by
    have hSig : (Y ⊓ Q) (∐ fun _ : ℕ ↦ N) := (Y ⊓ Q).prop_colimit _ fun _ ↦ hN
    have hYSig : Y (∐ fun _ : ℕ ↦ N) := hSig.1
    have hYBiprod : Y (X ⊞ ∐ fun _ : ℕ ↦ N) := Y.prop_of_iso r.biprodSigmaIso.symm hYSig
    exact ⟨IsSuspended.of_biprod_left hYBiprod hYSig, Q.prop_of_retract r hN.2⟩

/-- **Eilenberg's Swindle for Suspended Subcategories**: any suspended object property closed under
countable coproducts is stable under retracts. -/
theorem isStableUnderRetracts_of_isSuspended_of_isClosedUnderCoproducts_nat (Y : ObjectProperty D)
    [IsSuspended Y] [HasCoproductsOfShape ℕ D] [Y.IsClosedUnderColimitsOfShape (Discrete ℕ)] :
    Y.IsStableUnderRetracts := by
  have hInf : (Y ⊓ ⊤).IsClosedUnderColimitsOfShape (Discrete ℕ) := by
    simpa only [inf_top_eq] using (inferInstance : Y.IsClosedUnderColimitsOfShape (Discrete ℕ))
  have := isStableUnderRetracts_inf_of_isSuspended Y ⊤
  simpa only [inf_top_eq] using this

/-- **Dual Eilenberg Swindle for Cosuspended Intersections**: if `Y` is cosuspended, `Q` is stable
under retracts, `D` has countable products, and `Y ⊓ Q` is closed under countable products, then
`Y ⊓ Q` is stable under retracts. -/
theorem isStableUnderRetracts_inf_of_isCosuspended (Y Q : ObjectProperty D) [IsCosuspended Y]
    [Q.IsStableUnderRetracts] [HasProductsOfShape ℕ D]
    [(Y ⊓ Q).IsClosedUnderLimitsOfShape (Discrete ℕ)] :
    (Y ⊓ Q).IsStableUnderRetracts := by
  have hOp : (Y.op ⊓ Q.op).IsClosedUnderColimitsOfShape (Discrete ℕ) := by
    have h1 : (Y ⊓ Q).op.IsClosedUnderColimitsOfShape (Discrete ℕ) :=
      have := ((Y ⊓ Q).isClosedUnderLimitsOfShape_iff_op (Discrete ℕ)).mp inferInstance
      .of_equivalence (Discrete.opposite ℕ)
    exact h1
  have hQop : Q.op.IsStableUnderRetracts :=
    ⟨fun r h ↦ Q.prop_of_retract ⟨r.r.unop, r.i.unop, Quiver.Hom.op_inj (by simp)⟩ h⟩
  have hSw := isStableUnderRetracts_inf_of_isSuspended Y.op Q.op
  exact ⟨fun r hN ↦ (Y.op ⊓ Q.op).prop_of_retract r.op hN⟩

/-- **Dual Eilenberg Swindle for Cosuspended Subcategories**: any cosuspended object property closed
under countable products is stable under retracts. -/
theorem isStableUnderRetracts_of_isCosuspended_of_isClosedUnderProducts_nat (Y : ObjectProperty D)
    [IsCosuspended Y] [HasProductsOfShape ℕ D] [Y.IsClosedUnderLimitsOfShape (Discrete ℕ)] :
    Y.IsStableUnderRetracts := by
  have hInf : (Y ⊓ ⊤).IsClosedUnderLimitsOfShape (Discrete ℕ) := by
    simpa only [inf_top_eq] using (inferInstance : Y.IsClosedUnderLimitsOfShape (Discrete ℕ))
  have := isStableUnderRetracts_inf_of_isCosuspended Y ⊤
  simpa only [inf_top_eq] using this

end SpecialApproximationsAndSwindle

end PaperLib.CategoryTheory.ObjectProperty

