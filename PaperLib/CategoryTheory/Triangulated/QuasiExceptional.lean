module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import PaperLib.CategoryTheory.Linear.ScalarEndomorphism
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact

import PaperLib.RepresentationTheory.SiltingMutation.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Quasi-Exceptional Sets, Dualizability, and Bezrukavnikov's Exotic `t`-Structure

This module develops extension closures, quasi-exceptional and exceptional sets, dualizable
quasi-exceptional sets, and Bezrukavnikov's exotic `t`-structure in pretriangulated and
triangulated categories (Bezrukavnikov, *Quasi-exceptional sets and equivariant coherent sheaves
on the nilpotent cone*, Section 2).

## Main declarations

* `CategoryTheory.ObjectProperty.extClosure` and API (`extClosure_le_iff`, `extClosure_mono`,
  `extClosure_isoClosure`, `extClosure_extClosure`, `extClosure_hom_eq_zero`, `extClosure_shift`,
  `extClosure_le_inverseImage`, `map_extClosure_le`, `extClosure_le_tStructure_le`,
  `extClosure_le_tStructure_ge`).
* `CategoryTheory.Triangulated.isDivisionRingEnd_iff`,
  `CategoryTheory.Triangulated.IsQuasiExceptionalSet`,
  `CategoryTheory.Triangulated.IsExceptionalSet`, `CategoryTheory.Triangulated.belowSubcat`,
  `CategoryTheory.Triangulated.IsDualQuasiExceptionalSet`,
  `CategoryTheory.Triangulated.IsDualizableQuasiExceptionalSet`, and derived `Hom` properties.
* `CategoryTheory.Triangulated.exoticLE`, `CategoryTheory.Triangulated.exoticGE`,
  `CategoryTheory.Triangulated.exoticTStructure`,
  `CategoryTheory.Triangulated.exoticTStructure_unique`,
  `CategoryTheory.Triangulated.tExact_of_exoticGenerators`.
* Domain-authentic `[Nontrivial]` witnesses in
  `HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)`:
  `isDualizableExceptionalSet_ratSingleZero`, `not_isQuasiExceptionalSet_ratBiprod`,
  `not_isQuasiExceptionalSet_ratBiprodShift`, `exoticTStructure_ratSingleZeroFullSubcategory`.
-/

@[expose] public section

universe w v v' u u'

open CategoryTheory Category Limits Preadditive ZeroObject Pretriangulated Triangulated

/-! ### 1. Extension closure in a pretriangulated category -/

namespace CategoryTheory.ObjectProperty

section ExtClosure

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The **extension closure** `P.extClosure` is the smallest zero-containing,
isomorphism-closed, extension-closed (`IsTriangulatedClosed₂`) property containing `P`. -/
def extClosure (P : ObjectProperty C) : ObjectProperty C :=
  ⨅ (Q : ObjectProperty C) (_ : P ≤ Q) (_ : Q.ContainsZero) (_ : Q.IsClosedUnderIsomorphisms)
    (_ : Q.IsTriangulatedClosed₂), Q

/-- Definitional unfolding of `ObjectProperty.extClosure`. -/
theorem extClosure_def (P : ObjectProperty C) : P.extClosure =
    ⨅ (Q : ObjectProperty C) (_ : P ≤ Q) (_ : Q.ContainsZero) (_ : Q.IsClosedUnderIsomorphisms)
      (_ : Q.IsTriangulatedClosed₂), Q := rfl

/-- Membership characterization of `ObjectProperty.extClosure`. -/
@[grind =] theorem prop_extClosure_iff (P : ObjectProperty C) (X : C) :
    P.extClosure X ↔ ∀ Q : ObjectProperty C, P ≤ Q → Q.ContainsZero →
      Q.IsClosedUnderIsomorphisms → Q.IsTriangulatedClosed₂ → Q X := by simp [extClosure]

/-- Every object property is contained in its extension closure. -/
theorem le_extClosure (P : ObjectProperty C) : P ≤ P.extClosure :=
  fun X hX ↦ (P.prop_extClosure_iff X).2 fun _ hPQ _ _ _ ↦ hPQ X hX

/-- The extension closure `P.extClosure` contains the zero object. -/
instance instContainsZeroExtClosure (P : ObjectProperty C) : P.extClosure.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (P.prop_extClosure_iff 0).2 fun Q _ _ _ _ ↦ Q.prop_zero⟩

/-- The extension closure `P.extClosure` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsExtClosure (P : ObjectProperty C) :
    P.extClosure.IsClosedUnderIsomorphisms where
  of_iso e hX := (P.prop_extClosure_iff _).2 fun Q hPQ _ _ _ ↦
    Q.prop_of_iso e ((P.prop_extClosure_iff _).1 hX Q hPQ ‹_› ‹_› ‹_›)

/-- The extension closure `P.extClosure` is closed under triangle extensions. -/
instance instIsTriangulatedClosed₂ExtClosure (P : ObjectProperty C) :
    P.extClosure.IsTriangulatedClosed₂ :=
  IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦
    (P.prop_extClosure_iff _).2 fun Q hPQ _ _ _ ↦ Q.ext_of_isTriangulatedClosed₂ T hT
      ((P.prop_extClosure_iff _).1 h₁ Q hPQ ‹_› ‹_› ‹_›)
      ((P.prop_extClosure_iff _).1 h₃ Q hPQ ‹_› ‹_› ‹_›)

/-- Universal property of `ObjectProperty.extClosure`. -/
@[simp, grind =] theorem extClosure_le_iff {P Q : ObjectProperty C} [Q.ContainsZero]
    [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂] : P.extClosure ≤ Q ↔ P ≤ Q :=
  ⟨P.le_extClosure.trans, fun hPQ X hX ↦ (P.prop_extClosure_iff X).1 hX Q hPQ ‹_› ‹_› ‹_›⟩

/-- Monotonicity of `ObjectProperty.extClosure`. -/
theorem extClosure_mono {P Q : ObjectProperty C} (h : P ≤ Q) : P.extClosure ≤ Q.extClosure :=
  extClosure_le_iff.2 (h.trans Q.le_extClosure)

/-- Taking `isoClosure` before `extClosure` does not change the extension closure. -/
@[simp, grind =] theorem extClosure_isoClosure (P : ObjectProperty C) :
    P.isoClosure.extClosure = P.extClosure :=
  le_antisymm (extClosure_le_iff.2 ((isoClosure_le_iff _ _).2 P.le_extClosure))
    (extClosure_mono P.le_isoClosure)

/-- An isomorphism-closed, zero-containing, extension-closed property equals its own closure. -/
@[simp, grind =] theorem extClosure_eq_self (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂] : P.extClosure = P :=
  le_antisymm (extClosure_le_iff.2 le_rfl) P.le_extClosure

/-- Idempotence of `ObjectProperty.extClosure`. -/
theorem extClosure_extClosure (P : ObjectProperty C) :
    P.extClosure.extClosure = P.extClosure := extClosure_eq_self P.extClosure

private lemma shift_closure_props (R : ObjectProperty C) [R.ContainsZero]
    [R.IsClosedUnderIsomorphisms] [R.IsTriangulatedClosed₂] (b : ℤ) :
    (R.shift b).ContainsZero ∧ (R.shift b).IsTriangulatedClosed₂ :=
  ⟨⟨0, isZero_zero C, R.prop_of_isZero ((shiftFunctor C b).map_isZero (isZero_zero C))⟩,
   IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦
     R.ext_of_isTriangulatedClosed₂ _ (Triangle.shift_distinguished T hT b) h₁ h₃⟩

/-- The extension closure of a shift-stable property is shift-stable. -/
instance instIsStableUnderShiftExtClosure (P : ObjectProperty C) [P.IsStableUnderShift ℤ] :
    P.extClosure.IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨by
    obtain ⟨_, _⟩ := shift_closure_props P.extClosure a
    exact extClosure_le_iff.2 fun X hX ↦ P.le_extClosure _ (P.le_shift a X hX)⟩

/-- The extension closure of a shift-stable property is a triangulated subcategory. -/
instance instIsTriangulatedExtClosure (P : ObjectProperty C) [P.IsStableUnderShift ℤ] :
    P.extClosure.IsTriangulated where

/-- Orthogonality preservation under `extClosure`. -/
theorem extClosure_hom_eq_zero {P Q : ObjectProperty C}
    (h : ∀ ⦃X : C⦄, P X → ∀ ⦃Y : C⦄, Q Y → ∀ f : X ⟶ Y, f = 0)
    {X Y : C} (hX : P.extClosure X) (hY : Q.extClosure Y) (f : X ⟶ Y) : f = 0 := by
  have hP : P.extClosure ≤ Q.leftOrthogonal := extClosure_le_iff.2 fun A hA B g hB ↦ h hA hB g
  have hQ : Q.extClosure ≤ P.extClosure.rightOrthogonal :=
    extClosure_le_iff.2 fun B hB A g hA ↦ hP A hA g hB
  exact hQ Y hY f hX

/-- Shift compatibility of `extClosure` for isomorphism-closed properties. -/
theorem extClosure_shift (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] (a : ℤ) :
    P.extClosure.shift a = (P.shift a).extClosure := by
  refine le_antisymm ?_ ?_
  · obtain ⟨_, _⟩ := shift_closure_props (P.shift a).extClosure (-a)
    have h1 : P.extClosure ≤ (P.shift a).extClosure.shift (-a) :=
      extClosure_le_iff.2 fun X hX ↦ (P.shift a).le_extClosure (X⟦-a⟧) <|
        P.prop_of_iso ((shiftEquiv C a).counitIso.symm.app X) hX
    exact fun X hX ↦
      (P.shift a).extClosure.prop_of_iso ((shiftEquiv C a).unitIso.symm.app X) (h1 (X⟦a⟧) hX)
  · obtain ⟨_, _⟩ := shift_closure_props P.extClosure a
    exact extClosure_le_iff.2 fun X hX ↦ P.le_extClosure _ hX

/-- Unconditional shift compatibility of `extClosure` via `isoClosure`. -/
theorem extClosure_shift_eq_isoClosure (P : ObjectProperty C) (a : ℤ) :
    P.extClosure.shift a = (P.isoClosure.shift a).extClosure := by
  rw [← extClosure_isoClosure P, extClosure_shift P.isoClosure a]

section Functoriality
variable {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Pullback along a shift-commuting triangulated functor preserves `extClosure`. -/
theorem extClosure_le_inverseImage {P : ObjectProperty C} {Q : ObjectProperty D}
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (h : P ≤ Q.inverseImage F) :
    P.extClosure ≤ Q.extClosure.inverseImage F := by
  have : (Q.extClosure.inverseImage F).ContainsZero :=
    ⟨0, isZero_zero C, Q.extClosure.prop_of_isZero (F.map_isZero (isZero_zero C))⟩
  have : (Q.extClosure.inverseImage F).IsTriangulatedClosed₂ := IsTriangulatedClosed₂.mk'
    fun T hT h₁ h₃ ↦ Q.extClosure.ext_of_isTriangulatedClosed₂ _ (F.map_distinguished T hT) h₁ h₃
  exact extClosure_le_iff.2 (h.trans fun X hX ↦ Q.le_extClosure _ hX)

/-- Functoriality of `extClosure` under a shift-commuting triangulated functor `F : C ⥤ D`. -/
theorem map_extClosure_le (P : ObjectProperty C) (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    P.extClosure.map F ≤ (P.map F).extClosure := by
  have hle := extClosure_le_inverseImage F (Q := P.map F) fun X hX ↦ P.prop_map_obj F hX
  exact fun _ ⟨X, hX, ⟨e⟩⟩ ↦ (P.map F).extClosure.prop_of_iso e (hle X hX)
end Functoriality

/-- If `P ≤ t.le n` for a `t`-structure `t`, then `P.extClosure ≤ t.le n`. -/
theorem extClosure_le_tStructure_le (t : TStructure C) (n : ℤ) {P : ObjectProperty C}
    (h : P ≤ t.le n) : P.extClosure ≤ t.le n := extClosure_le_iff.2 h

/-- If `P ≤ t.ge n` for a `t`-structure `t`, then `P.extClosure ≤ t.ge n`. -/
theorem extClosure_le_tStructure_ge (t : TStructure C) (n : ℤ) {P : ObjectProperty C}
    (h : P ≤ t.ge n) : P.extClosure ≤ t.ge n := extClosure_le_iff.2 h

end ExtClosure
end CategoryTheory.ObjectProperty

/-! ### 2. Quasi-exceptional, exceptional, and dualizable sets -/

namespace CategoryTheory.Triangulated

section QuasiExceptionalDefs

private lemma divisionRing_toRing_properties {α : Type*} {r : Ring α} (d : DivisionRing α)
    (hd : d.toRing = r) :
    Nontrivial α ∧ ∀ x : α, x ≠ @Zero.zero α r.toZero → @IsUnit α r.toMonoid x := by
  subst hd; let _ : DivisionRing α := d; exact ⟨inferInstance, fun _ hx ↦ hx.isUnit⟩

/-- An object `X` in a preadditive category has a division-ring endomorphism ring (extending its
canonical `Ring (End X)`) iff `X` is nonzero and every nonzero endomorphism of `X` is an iso. -/
theorem isDivisionRingEnd_iff {C : Type u} [Category.{v} C] [Preadditive C] (X : C) :
    (∃ d : DivisionRing (End X), d.toRing = (inferInstance : Ring (End X))) ↔
      ¬ IsZero X ∧ ∀ f : X ⟶ X, f ≠ 0 → IsIso f := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun ⟨hZ, hiso⟩ ↦ ?_⟩
  · obtain ⟨_, hunit⟩ := divisionRing_toRing_properties d hd
    exact ⟨fun hZ ↦ one_ne_zero (End.ext ((IsZero.iff_id_eq_zero X).1 hZ)), fun f hf ↦
      (isUnit_iff_isIso (End.of f)).1 (hunit (End.of f) fun h ↦ hf (congrArg End.asHom h))⟩
  · have : Nontrivial (End X) :=
      ⟨⟨1, 0, fun h ↦ hZ ((IsZero.iff_id_eq_zero X).2 (congrArg End.asHom h))⟩⟩
    refine ⟨DivisionRing.ofIsUnitOrEqZero fun f ↦ ?_, rfl⟩
    by_cases hf : f = 0
    · exact Or.inr hf
    · exact Or.inl ((isUnit_iff_isIso f).2 (hiso f.asHom fun h ↦ hf (End.ext h)))

variable {I : Type w} [Preorder I]
  {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- A family `nabla : I → C` is a **quasi-exceptional set** if `Hom(nabla i, (nabla j)⟦n⟧) = 0`
for `i < j`, `Hom(nabla i, (nabla i)⟦n⟧) = 0` for `n < 0`, and each `nabla i` is nonzero with
every nonzero endomorphism an isomorphism. -/
def IsQuasiExceptionalSet (nabla : I → C) : Prop :=
  (∀ i j : I, i < j → ∀ n : ℤ, ∀ f : nabla i ⟶ (nabla j)⟦n⟧, f = 0) ∧
    (∀ i : I, ∀ n : ℤ, n < 0 → ∀ f : nabla i ⟶ (nabla i)⟦n⟧, f = 0) ∧
    (∀ i : I, ¬ IsZero (nabla i) ∧ ∀ f : nabla i ⟶ nabla i, f ≠ 0 → IsIso f)

/-- Definitional unfolding of `IsQuasiExceptionalSet`. -/
theorem isQuasiExceptionalSet_def (nabla : I → C) : IsQuasiExceptionalSet nabla =
    ((∀ i j : I, i < j → ∀ n : ℤ, ∀ f : nabla i ⟶ (nabla j)⟦n⟧, f = 0) ∧
      (∀ i : I, ∀ n : ℤ, n < 0 → ∀ f : nabla i ⟶ (nabla i)⟦n⟧, f = 0) ∧
      (∀ i : I, ¬ IsZero (nabla i) ∧ ∀ f : nabla i ⟶ nabla i, f ≠ 0 → IsIso f)) := rfl

/-- Characterization of `IsQuasiExceptionalSet`. -/
@[grind =] theorem isQuasiExceptionalSet_iff (nabla : I → C) : IsQuasiExceptionalSet nabla ↔
    (∀ i j : I, i < j → ∀ n : ℤ, ∀ f : nabla i ⟶ (nabla j)⟦n⟧, f = 0) ∧
      (∀ i : I, ∀ n : ℤ, n < 0 → ∀ f : nabla i ⟶ (nabla i)⟦n⟧, f = 0) ∧
      (∀ i : I, ¬ IsZero (nabla i) ∧ ∀ f : nabla i ⟶ nabla i, f ≠ 0 → IsIso f) := Iff.rfl

/-- Characterization of `IsQuasiExceptionalSet` via division-ring endomorphism rings. -/
theorem isQuasiExceptionalSet_iff_divisionRing (nabla : I → C) : IsQuasiExceptionalSet nabla ↔
    (∀ i j : I, i < j → ∀ n : ℤ, ∀ f : nabla i ⟶ (nabla j)⟦n⟧, f = 0) ∧
      (∀ i : I, ∀ n : ℤ, n < 0 → ∀ f : nabla i ⟶ (nabla i)⟦n⟧, f = 0) ∧
      (∀ i : I, ∃ d : DivisionRing (End (nabla i)),
        d.toRing = (inferInstance : Ring (End (nabla i)))) := by
  simp only [isQuasiExceptionalSet_iff, isDivisionRingEnd_iff]

/-- A quasi-exceptional set `nabla` in a `k`-linear category over a field `k` is an **exceptional
set** if every endomorphism of `nabla i` is a unique `k`-scalar multiple of `𝟙 (nabla i)`. -/
def IsExceptionalSet (k : Type*) [Field k] [Linear k C] (nabla : I → C) : Prop :=
  IsQuasiExceptionalSet nabla ∧
    ∀ i : I, Function.Bijective (LinearMap.toSpanSingleton k (nabla i ⟶ nabla i) (𝟙 (nabla i)))

/-- Definitional unfolding of `IsExceptionalSet`. -/
theorem isExceptionalSet_def (k : Type*) [Field k] [Linear k C] (nabla : I → C) :
    IsExceptionalSet k nabla = (IsQuasiExceptionalSet nabla ∧ ∀ i : I,
      Function.Bijective (LinearMap.toSpanSingleton k (nabla i ⟶ nabla i) (𝟙 (nabla i)))) := rfl

/-- Characterization of `IsExceptionalSet`. -/
@[grind =] theorem isExceptionalSet_iff (k : Type*) [Field k] [Linear k C] (nabla : I → C) :
    IsExceptionalSet k nabla ↔ IsQuasiExceptionalSet nabla ∧ ∀ i : I,
      Function.Bijective (LinearMap.toSpanSingleton k (nabla i ⟶ nabla i) (𝟙 (nabla i))) := Iff.rfl

/-- Dimension characterization of `IsExceptionalSet` via `Module.finrank k (End (nabla i)) = 1`. -/
theorem isExceptionalSet_iff_finrank_eq_one (k : Type*) [Field k] [Linear k C] (nabla : I → C) :
    IsExceptionalSet k nabla ↔
      IsQuasiExceptionalSet nabla ∧ ∀ i : I, Module.finrank k (nabla i ⟶ nabla i) = 1 := by
  simp only [isExceptionalSet_iff, bijective_toSpanSingleton_id_iff_finrank_eq_one]

/-- Scalar-endomorphism bijectivity over a field implies the division-ring condition. -/
theorem isExceptionalSet_iff_hom_vanishing (k : Type*) [Field k] [Linear k C] (nabla : I → C) :
    IsExceptionalSet k nabla ↔
      (∀ i j : I, i < j → ∀ n : ℤ, ∀ f : nabla i ⟶ (nabla j)⟦n⟧, f = 0) ∧
        (∀ i : I, ∀ n : ℤ, n < 0 → ∀ f : nabla i ⟶ (nabla i)⟦n⟧, f = 0) ∧
        ∀ i : I,
          Function.Bijective (LinearMap.toSpanSingleton k (nabla i ⟶ nabla i) (𝟙 (nabla i))) := by
  refine ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, fun i ↦
    ⟨not_isZero_of_injective_toSpanSingleton_id (h3 i).injective, fun f hf ↦ ?_⟩⟩, h3⟩⟩
  obtain ⟨c, hc⟩ := (h3 i).surjective f
  have hc0 : c ≠ 0 := by rintro rfl; exact hf (by simpa using hc.symm)
  refine ⟨⟨c⁻¹ • 𝟙 (nabla i), ?_, ?_⟩⟩ <;>
    · rw [← hc]; simp [LinearMap.toSpanSingleton_apply, smul_smul, hc0]

end QuasiExceptionalDefs

section DualizableQuasiExceptional

variable {I : Type w} [Preorder I]
  {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The triangulated subcategory `belowSubcat nabla i` generated by `{nabla j | j < i}`. -/
def belowSubcat (nabla : I → C) (i : I) : ObjectProperty C :=
  ((ObjectProperty.ofObj (fun j : {j : I // j < i} ↦ nabla j.1)).shiftClosure ℤ).extClosure

/-- Definitional unfolding of `belowSubcat`. -/
theorem belowSubcat_def (nabla : I → C) (i : I) : belowSubcat nabla i =
    ((ObjectProperty.ofObj (fun j : {j : I // j < i} ↦ nabla j.1)).shiftClosure ℤ).extClosure := rfl

/-- `belowSubcat nabla i` is a triangulated subcategory of `C`. -/
instance instIsTriangulatedBelowSubcat (nabla : I → C) (i : I) :
    (belowSubcat nabla i).IsTriangulated := by dsimp only [belowSubcat]; infer_instance

/-- `belowSubcat nabla i` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsBelowSubcat (nabla : I → C) (i : I) :
    (belowSubcat nabla i).IsClosedUnderIsomorphisms := by dsimp only [belowSubcat]; infer_instance

/-- Monotonicity of `belowSubcat nabla` in the index `i`. -/
theorem belowSubcat_mono (nabla : I → C) {i j : I} (hij : i ≤ j) :
    belowSubcat nabla i ≤ belowSubcat nabla j :=
  ObjectProperty.extClosure_mono <| ObjectProperty.monotone_shiftClosure fun _ hX ↦ by
    obtain ⟨⟨k, hki⟩, rfl⟩ := (ObjectProperty.ofObj_iff _ _).1 hX
    exact ObjectProperty.ofObj_apply (fun m : {m : I // m < j} ↦ nabla m.1)
      ⟨k, lt_of_lt_of_le hki hij⟩

/-- Every `nabla j` with `j < i` belongs to `belowSubcat nabla i`. -/
theorem prop_belowSubcat_of_lt (nabla : I → C) {i j : I} (hji : j < i) :
    belowSubcat nabla i (nabla j) :=
  ObjectProperty.le_extClosure _ _ <| ObjectProperty.le_shiftClosure _ _ <|
    ObjectProperty.ofObj_apply (fun m : {m : I // m < i} ↦ nabla m.1) ⟨j, hji⟩

omit [HasZeroObject C] [Pretriangulated C] in
private lemma hom_iso_shift_eq_zero {A B X Y : C} {a b : ℤ} (eA : A ≅ X⟦a⟧) (eB : B ≅ Y⟦b⟧)
    (h : ∀ f : X ⟶ Y⟦b - a⟧, f = 0) (g : A ⟶ B) : g = 0 := by
  let hsrc : X ≅ (X⟦a⟧)⟦-a⟧ := (shiftEquiv C a).unitIso.app X
  let htgt : (Y⟦b⟧)⟦-a⟧ ≅ Y⟦b - a⟧ := (shiftFunctorAdd' C b (-a) (b - a) (by omega)).symm.app Y
  have h1 : (shiftFunctor C (-a)).map (eA.inv ≫ g ≫ eB.hom) ≫ htgt.hom = 0 := by
    simpa [Category.assoc] using congrArg (hsrc.inv ≫ ·)
      (h (hsrc.hom ≫ (shiftFunctor C (-a)).map (eA.inv ≫ g ≫ eB.hom) ≫ htgt.hom))
  have hconj : eA.inv ≫ g ≫ eB.hom = 0 :=
    (shiftFunctor C (-a)).map_eq_zero_iff.1 ((Preadditive.IsIso.comp_right_eq_zero _ _).1 h1)
  simpa [Category.assoc] using congrArg (fun u ↦ eA.hom ≫ u ≫ eB.inv) hconj

/-- For a quasi-exceptional set `nabla`, every morphism from `X ∈ belowSubcat nabla i` to
`(nabla j)⟦n⟧` with `i ≤ j` vanishes. -/
theorem belowSubcat_hom_shift_eq_zero {nabla : I → C} (hnabla : IsQuasiExceptionalSet nabla)
    {i j : I} (hij : i ≤ j) {X : C} (hX : belowSubcat nabla i X) (n : ℤ)
    (f : X ⟶ (nabla j)⟦n⟧) : f = 0 := by
  have hle : belowSubcat nabla i ≤ (ObjectProperty.singleton ((nabla j)⟦n⟧)).leftOrthogonal :=
    ObjectProperty.extClosure_le_iff.2 fun _ ⟨_, a, e, hZ⟩ _ g hW ↦ by
      rw [ObjectProperty.singleton_iff] at hW; subst hW
      obtain ⟨⟨k, hki⟩, rfl⟩ := (ObjectProperty.ofObj_iff _ _).1 hZ
      exact hom_iso_shift_eq_zero e (Iso.refl _) (hnabla.1 k j (lt_of_lt_of_le hki hij) (n - a)) g
  exact hle X hX f ((ObjectProperty.singleton_iff _ _).2 rfl)

/-- A family `delta : I → C` is a **dual** of a quasi-exceptional set `nabla : I → C` if `nabla`
is quasi-exceptional, `Hom(delta i, (nabla j)⟦n⟧) = 0` for `j < i`, and each `i` admits a
distinguished triangle `delta i ⟶ nabla i ⟶ Z ⟶ (delta i)⟦1⟧` with `Z ∈ belowSubcat nabla i`. -/
def IsDualQuasiExceptionalSet (nabla delta : I → C) : Prop :=
  IsQuasiExceptionalSet nabla ∧
    (∀ i j : I, j < i → ∀ n : ℤ, ∀ f : delta i ⟶ (nabla j)⟦n⟧, f = 0) ∧
    (∀ i : I, ∃ T : Triangle C, T ∈ distTriang C ∧ T.obj₁ = delta i ∧ T.obj₂ = nabla i ∧
      belowSubcat nabla i T.obj₃)

/-- Definitional unfolding of `IsDualQuasiExceptionalSet`. -/
theorem isDualQuasiExceptionalSet_def (nabla delta : I → C) :
    IsDualQuasiExceptionalSet nabla delta = (IsQuasiExceptionalSet nabla ∧
      (∀ i j : I, j < i → ∀ n : ℤ, ∀ f : delta i ⟶ (nabla j)⟦n⟧, f = 0) ∧
      (∀ i : I, ∃ T : Triangle C, T ∈ distTriang C ∧ T.obj₁ = delta i ∧ T.obj₂ = nabla i ∧
        belowSubcat nabla i T.obj₃)) := rfl

/-- Characterization of `IsDualQuasiExceptionalSet`. -/
@[grind =] theorem isDualQuasiExceptionalSet_iff (nabla delta : I → C) :
    IsDualQuasiExceptionalSet nabla delta ↔ IsQuasiExceptionalSet nabla ∧
      (∀ i j : I, j < i → ∀ n : ℤ, ∀ f : delta i ⟶ (nabla j)⟦n⟧, f = 0) ∧
      (∀ i : I, ∃ T : Triangle C, T ∈ distTriang C ∧ T.obj₁ = delta i ∧ T.obj₂ = nabla i ∧
        belowSubcat nabla i T.obj₃) := Iff.rfl

/-- A quasi-exceptional set `nabla : I → C` is **dualizable** if it admits a dual family. -/
def IsDualizableQuasiExceptionalSet (nabla : I → C) : Prop :=
  ∃ delta : I → C, IsDualQuasiExceptionalSet nabla delta

/-- Definitional unfolding of `IsDualizableQuasiExceptionalSet`. -/
theorem isDualizableQuasiExceptionalSet_def (nabla : I → C) :
    IsDualizableQuasiExceptionalSet nabla =
      ∃ delta : I → C, IsDualQuasiExceptionalSet nabla delta := rfl

/-- Characterization of `IsDualizableQuasiExceptionalSet`. -/
@[simp, grind =] theorem isDualizableQuasiExceptionalSet_iff (nabla : I → C) :
    IsDualizableQuasiExceptionalSet nabla ↔
      ∃ delta : I → C, IsDualQuasiExceptionalSet nabla delta := Iff.rfl

/-- Precomposition with `T.mor₁` induces a bijection
`(T.obj₂ ⟶ (nabla j)⟦n⟧) ≃ (T.obj₁ ⟶ (nabla j)⟦n⟧)` when `T.obj₃ ∈ belowSubcat nabla i` and
`i ≤ j`. -/
theorem IsDualQuasiExceptionalSet.precomp_bijective_of_le {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta) {i j : I} (hij : i ≤ j) {T : Triangle C}
    (hT : T ∈ distTriang C) (h₃ : belowSubcat nabla i T.obj₃) (n : ℤ) :
    Function.Bijective (fun g : T.obj₂ ⟶ (nabla j)⟦n⟧ ↦ T.mor₁ ≫ g) := by
  refine ⟨fun g₁ g₂ hcomp ↦ ?_, fun f ↦ ?_⟩
  · dsimp only at hcomp
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ T hT (g₁ - g₂) (by rw [comp_sub, hcomp, sub_self])
    exact sub_eq_zero.1 (hk.trans (by rw [belowSubcat_hom_shift_eq_zero h.1 hij h₃ n k, comp_zero]))
  · obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T.invRotate (inv_rot_of_distTriang T hT) f
      (belowSubcat_hom_shift_eq_zero h.1 hij ((belowSubcat nabla i).le_shift (-1) T.obj₃ h₃) n _)
    exact ⟨g, hg.symm⟩

/-- Precomposition with `T.mor₁` is a bijection `(T.obj₂ ⟶ nabla i) ≃ (T.obj₁ ⟶ nabla i)` when
`T.obj₃ ∈ belowSubcat nabla i`. -/
theorem IsDualQuasiExceptionalSet.precomp_bijective_of_triangle {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta) {i : I} {T : Triangle C}
    (hT : T ∈ distTriang C) (h₃ : belowSubcat nabla i T.obj₃) :
    Function.Bijective (fun g : T.obj₂ ⟶ nabla i ↦ T.mor₁ ≫ g) := by
  let e0 := (shiftFunctorZero C ℤ).app (nabla i)
  have hbij := h.precomp_bijective_of_le le_rfl hT h₃ 0
  refine ⟨fun _ _ hcomp ↦ (cancel_mono e0.inv).1 (hbij.1 (by
      dsimp only at hcomp ⊢; rw [← Category.assoc, hcomp, Category.assoc])), fun f ↦ ?_⟩
  obtain ⟨g, hg⟩ := hbij.2 (f ≫ e0.inv); dsimp only at hg
  exact ⟨g ≫ e0.hom, by dsimp; rw [← Category.assoc, hg, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]⟩

private lemma IsDualQuasiExceptionalSet.hom_eq_zero_of_nabla_eq_zero {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta) {i j : I} (hij : i ≤ j) {n : ℤ}
    (h0 : ∀ g : nabla i ⟶ (nabla j)⟦n⟧, g = 0) (f : delta i ⟶ (nabla j)⟦n⟧) : f = 0 := by
  obtain ⟨T, hT, h₁, h₂, h₃⟩ := h.2.2 i
  obtain ⟨g, hg⟩ := (h.precomp_bijective_of_le hij hT h₃ n).2 (eqToHom h₁ ≫ f); dsimp only at hg
  have hg0 : g = 0 := by
    simpa [Category.assoc] using congrArg (eqToHom h₂ ≫ ·) (h0 (eqToHom h₂.symm ≫ g))
  have hf0 : eqToHom h₁ ≫ f = 0 := by rw [← hg, hg0, comp_zero]
  simpa [Category.assoc] using congrArg (eqToHom h₁.symm ≫ ·) hf0

/-- For a dual pair `(nabla, delta)`, every `delta i ⟶ (nabla i)⟦n⟧` with `n < 0` vanishes. -/
theorem IsDualQuasiExceptionalSet.hom_shift_neg_eq_zero {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta) (i : I) {n : ℤ} (hn : n < 0)
    (f : delta i ⟶ (nabla i)⟦n⟧) : f = 0 :=
  h.hom_eq_zero_of_nabla_eq_zero le_rfl (h.1.2.1 i n hn) f

/-- For a dual pair `(nabla, delta)` and `i < j`, every `delta i ⟶ (nabla j)⟦n⟧` vanishes. -/
theorem IsDualQuasiExceptionalSet.hom_eq_zero_of_lt {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta) {i j : I} (hij : i < j) (n : ℤ)
    (f : delta i ⟶ (nabla j)⟦n⟧) : f = 0 :=
  h.hom_eq_zero_of_nabla_eq_zero (le_of_lt hij) (h.1.1 i j hij n) f

/-- For a dual pair `(nabla, delta)` on a linear order `J`, every `delta i ⟶ (nabla j)⟦n⟧` with
`i ≠ j` vanishes. -/
theorem IsDualQuasiExceptionalSet.hom_eq_zero_of_ne {J : Type w} [LinearOrder J]
    {nabla delta : J → C} (h : IsDualQuasiExceptionalSet nabla delta) {i j : J} (hij : i ≠ j)
    (n : ℤ) (f : delta i ⟶ (nabla j)⟦n⟧) : f = 0 :=
  (lt_or_gt_of_ne hij).elim (fun hlt ↦ h.hom_eq_zero_of_lt hlt n f) (fun hgt ↦ h.2.1 i j hgt n f)

/-- Any distinguished triangle completing a nonzero `f : delta i ⟶ nabla i` has cone in
`belowSubcat nabla i`. -/
theorem IsDualQuasiExceptionalSet.cone_mem_belowSubcat_of_ne_zero {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta) {i : I} {f : delta i ⟶ nabla i} (hf : f ≠ 0)
    {Z : C} {g : nabla i ⟶ Z} {w : Z ⟶ (delta i)⟦(1 : ℤ)⟧}
    (hdist : Triangle.mk f g w ∈ distTriang C) : belowSubcat nabla i Z := by
  obtain ⟨T, hT, h₁, h₂, h₃⟩ := h.2.2 i
  obtain ⟨u, hu⟩ := (h.precomp_bijective_of_triangle hT h₃).2 (eqToHom h₁ ≫ f); dsimp only at hu
  have hu_ne : eqToHom h₂.symm ≫ u ≠ 0 := fun hu0 ↦ hf <| by
    have hu' : u = 0 := by simpa [Category.assoc] using congrArg (eqToHom h₂ ≫ ·) hu0
    have hf' : eqToHom h₁ ≫ f = 0 := by rw [← hu, hu', comp_zero]
    simpa [Category.assoc] using congrArg (eqToHom h₁.symm ≫ ·) hf'
  have : IsIso (eqToHom h₂.symm ≫ u) := (h.1.2.2 i).2 _ hu_ne
  have : IsIso u := by rw [show u = eqToHom h₂ ≫ (eqToHom h₂.symm ≫ u) by simp]; infer_instance
  let eT : Triangle.mk f g w ≅ T := (isoTriangleOfIso₁₂ T (Triangle.mk f g w) hT hdist
    (eqToIso h₁) (asIso u) (by simpa [asIso] using hu)).symm
  exact (belowSubcat nabla i).prop_of_iso (Triangle.π₃.mapIso eT.symm) h₃

/-- Every nonzero `f : delta i ⟶ nabla i` completes to a distinguished triangle with cone in
`belowSubcat nabla i`. -/
theorem IsDualQuasiExceptionalSet.exists_iso_cone_belowSubcat_of_ne_zero {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta) {i : I} {f : delta i ⟶ nabla i} (hf : f ≠ 0) :
    ∃ (Z : C) (g : nabla i ⟶ Z) (w : Z ⟶ (delta i)⟦(1 : ℤ)⟧),
      Triangle.mk f g w ∈ distTriang C ∧ belowSubcat nabla i Z := by
  obtain ⟨Z, g, w, hdist⟩ := distinguished_cocone_triangle f
  exact ⟨Z, g, w, hdist, h.cone_mem_belowSubcat_of_ne_zero hf hdist⟩

/-- For a dual pair `(nabla, delta)` and `k < i`, `delta k` belongs to `belowSubcat nabla i`. -/
theorem IsDualQuasiExceptionalSet.prop_belowSubcat_delta_of_lt {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta) {k i : I} (hki : k < i) :
    belowSubcat nabla i (delta k) := by
  obtain ⟨T, hT, h₁, h₂, h₃⟩ := h.2.2 k
  rw [← h₁]
  exact (belowSubcat nabla i).ext_of_isTriangulatedClosed₁ T hT
    (h₂ ▸ prop_belowSubcat_of_lt nabla hki) (belowSubcat_mono nabla (le_of_lt hki) _ h₃)

/-- For a dual pair `(nabla, delta)` and `k < i`, every `delta i ⟶ (delta k)⟦n⟧` vanishes. -/
theorem IsDualQuasiExceptionalSet.delta_hom_shift_eq_zero_of_lt {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta) {k i : I} (hki : k < i) (n : ℤ)
    (f : delta i ⟶ (delta k)⟦n⟧) : f = 0 := by
  have hle : belowSubcat nabla i ≤ (ObjectProperty.singleton (delta i)).rightOrthogonal :=
    ObjectProperty.extClosure_le_iff.2 fun _ ⟨_, a, e, hZ⟩ _ g hW ↦ by
      rw [ObjectProperty.singleton_iff] at hW; subst hW
      obtain ⟨⟨m, hmi⟩, rfl⟩ := (ObjectProperty.ofObj_iff _ _).1 hZ
      have h0 : g ≫ e.hom = 0 := h.2.1 i m hmi a _
      rw [← Category.comp_id g, ← e.hom_inv_id, ← Category.assoc, h0, zero_comp]
  exact hle _ ((belowSubcat nabla i).le_shift n _ (h.prop_belowSubcat_delta_of_lt hki)) f
    ((ObjectProperty.singleton_iff _ _).2 rfl)

end DualizableQuasiExceptional

/-! ### 3. Bezrukavnikov's exotic `t`-structure -/

section ExoticTStructure

variable {I : Type w} {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The `n`-th aisle `C^{≤ n}` of Bezrukavnikov's exotic `t`-structure, the extension closure of
`{(delta i)⟦d⟧ | i ∈ I, -n ≤ d}`. -/
def exoticLE (delta : I → C) (n : ℤ) : ObjectProperty C :=
  ObjectProperty.extClosure (fun X : C ↦ ∃ (i : I) (d : ℤ), -n ≤ d ∧ Nonempty (X ≅ (delta i)⟦d⟧))

/-- Definitional unfolding of `exoticLE`. -/
theorem exoticLE_def (delta : I → C) (n : ℤ) : exoticLE delta n = ObjectProperty.extClosure
    (fun X : C ↦ ∃ (i : I) (d : ℤ), -n ≤ d ∧ Nonempty (X ≅ (delta i)⟦d⟧)) := rfl

/-- The `n`-th coaisle `C^{≥ n}` of Bezrukavnikov's exotic `t`-structure, the extension closure of
`{(nabla i)⟦d⟧ | i ∈ I, d ≤ -n}`. -/
def exoticGE (nabla : I → C) (n : ℤ) : ObjectProperty C :=
  ObjectProperty.extClosure (fun X : C ↦ ∃ (i : I) (d : ℤ), d ≤ -n ∧ Nonempty (X ≅ (nabla i)⟦d⟧))

/-- Definitional unfolding of `exoticGE`. -/
theorem exoticGE_def (nabla : I → C) (n : ℤ) : exoticGE nabla n = ObjectProperty.extClosure
    (fun X : C ↦ ∃ (i : I) (d : ℤ), d ≤ -n ∧ Nonempty (X ≅ (nabla i)⟦d⟧)) := rfl

/-- `exoticLE delta n` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsExoticLE (delta : I → C) (n : ℤ) :
    (exoticLE delta n).IsClosedUnderIsomorphisms := by dsimp only [exoticLE]; infer_instance

/-- `exoticGE nabla n` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsExoticGE (nabla : I → C) (n : ℤ) :
    (exoticGE nabla n).IsClosedUnderIsomorphisms := by dsimp only [exoticGE]; infer_instance

/-- `exoticLE delta n` contains the zero object. -/
instance instContainsZeroExoticLE (delta : I → C) (n : ℤ) : (exoticLE delta n).ContainsZero := by
  dsimp only [exoticLE]; infer_instance

/-- `exoticGE nabla n` contains the zero object. -/
instance instContainsZeroExoticGE (nabla : I → C) (n : ℤ) : (exoticGE nabla n).ContainsZero := by
  dsimp only [exoticGE]; infer_instance

/-- `exoticLE delta n` is closed under triangle extensions. -/
instance instIsTriangulatedClosed₂ExoticLE (delta : I → C) (n : ℤ) :
    (exoticLE delta n).IsTriangulatedClosed₂ := by dsimp only [exoticLE]; infer_instance

/-- `exoticGE nabla n` is closed under triangle extensions. -/
instance instIsTriangulatedClosed₂ExoticGE (nabla : I → C) (n : ℤ) :
    (exoticGE nabla n).IsTriangulatedClosed₂ := by dsimp only [exoticGE]; infer_instance

/-- Every shifted generator `(delta i)⟦d⟧` with `-n ≤ d` belongs to `exoticLE delta n`. -/
theorem prop_exoticLE_shift (delta : I → C) (i : I) {n d : ℤ} (h : -n ≤ d) :
    exoticLE delta n ((delta i)⟦d⟧) := ObjectProperty.le_extClosure
  (fun X : C ↦ ∃ (i : I) (d : ℤ), -n ≤ d ∧ Nonempty (X ≅ (delta i)⟦d⟧)) _ ⟨i, d, h, ⟨Iso.refl _⟩⟩

/-- Every `delta i` belongs to `exoticLE delta 0`. -/
theorem prop_exoticLE_zero (delta : I → C) (i : I) : exoticLE delta 0 (delta i) :=
  (exoticLE delta 0).prop_of_iso ((shiftFunctorZero C ℤ).app (delta i))
    (prop_exoticLE_shift delta i (by omega))

/-- Every shifted generator `(nabla i)⟦d⟧` with `d ≤ -n` belongs to `exoticGE nabla n`. -/
theorem prop_exoticGE_shift (nabla : I → C) (i : I) {n d : ℤ} (h : d ≤ -n) :
    exoticGE nabla n ((nabla i)⟦d⟧) := ObjectProperty.le_extClosure
  (fun X : C ↦ ∃ (i : I) (d : ℤ), d ≤ -n ∧ Nonempty (X ≅ (nabla i)⟦d⟧)) _ ⟨i, d, h, ⟨Iso.refl _⟩⟩

/-- Every `nabla i` belongs to `exoticGE nabla 0`. -/
theorem prop_exoticGE_zero (nabla : I → C) (i : I) : exoticGE nabla 0 (nabla i) :=
  (exoticGE nabla 0).prop_of_iso ((shiftFunctorZero C ℤ).app (nabla i))
    (prop_exoticGE_shift nabla i (by omega))

private lemma shift_gen_extClosure (F : I → C) (P Q : ℤ → Prop) (a : ℤ)
    (hPQ : ∀ d : ℤ, P d ↔ Q (d - a)) :
    (ObjectProperty.extClosure (fun X : C ↦ ∃ (i : I) (d : ℤ), P d ∧ Nonempty (X ≅ (F i)⟦d⟧))).shift
      a =
    ObjectProperty.extClosure (fun X : C ↦ ∃ (i : I) (d : ℤ), Q d ∧ Nonempty (X ≅ (F i)⟦d⟧)) := by
  have : ObjectProperty.IsClosedUnderIsomorphisms
      (fun X : C ↦ ∃ (i : I) (d : ℤ), P d ∧ Nonempty (X ≅ (F i)⟦d⟧)) :=
    ⟨fun e ⟨i, d, hd, ⟨e'⟩⟩ ↦ ⟨i, d, hd, ⟨e.symm.trans e'⟩⟩⟩
  rw [ObjectProperty.extClosure_shift]; congr 1; ext X
  refine ⟨fun ⟨i, d, hd, ⟨e⟩⟩ ↦ ⟨i, d - a, (hPQ d).1 hd, ⟨((shiftEquiv C a).unitIso.app X).trans
      (((shiftFunctor C (-a)).mapIso e).trans
        ((shiftFunctorAdd' C d (-a) (d - a) (by omega)).symm.app (F i)))⟩⟩,
    fun ⟨i, d, hd, ⟨e⟩⟩ ↦ ⟨i, d + a, (hPQ (d + a)).2 (by simpa using hd),
      ⟨((shiftFunctor C a).mapIso e).trans ((shiftFunctorAdd C d a).symm.app (F i))⟩⟩⟩

/-- Shift compatibility of `exoticLE`: `(exoticLE delta n).shift a = exoticLE delta (a + n)`. -/
theorem exoticLE_shift (delta : I → C) (n a : ℤ) :
    (exoticLE delta n).shift a = exoticLE delta (a + n) :=
  shift_gen_extClosure delta (-n ≤ ·) (-(a + n) ≤ ·) a (fun _ ↦ by omega)

/-- Shift compatibility of `exoticGE`: `(exoticGE nabla n).shift a = exoticGE nabla (a + n)`. -/
theorem exoticGE_shift (nabla : I → C) (n a : ℤ) :
    (exoticGE nabla n).shift a = exoticGE nabla (a + n) :=
  shift_gen_extClosure nabla (· ≤ -n) (· ≤ -(a + n)) a (fun _ ↦ by omega)

/-- Monotonicity of `exoticLE`: `exoticLE delta n ≤ exoticLE delta m` for `n ≤ m`. -/
theorem exoticLE_mono (delta : I → C) {n m : ℤ} (hnm : n ≤ m) :
    exoticLE delta n ≤ exoticLE delta m :=
  ObjectProperty.extClosure_mono fun _ ⟨i, d, hd, he⟩ ↦ ⟨i, d, by omega, he⟩

/-- Antitonicity of `exoticGE`: `exoticGE nabla m ≤ exoticGE nabla n` for `n ≤ m`. -/
theorem exoticGE_anti (nabla : I → C) {n m : ℤ} (hnm : n ≤ m) :
    exoticGE nabla m ≤ exoticGE nabla n :=
  ObjectProperty.extClosure_mono fun _ ⟨i, d, hd, he⟩ ↦ ⟨i, d, by omega, he⟩

/-- Inclusion `exoticLE delta 0 ≤ exoticLE delta 1`. -/
theorem exoticLE_zero_le_one (delta : I → C) : exoticLE delta 0 ≤ exoticLE delta 1 :=
  exoticLE_mono delta (by omega)

/-- Inclusion `exoticGE nabla 1 ≤ exoticGE nabla 0`. -/
theorem exoticGE_one_le_zero (nabla : I → C) : exoticGE nabla 1 ≤ exoticGE nabla 0 :=
  exoticGE_anti nabla (by omega)

/-- Unconditional orthogonality of the exotic aisle and coaisle. -/
theorem IsDualQuasiExceptionalSet.exoticLE_exoticGE_hom_eq_zero [LinearOrder I]
    {nabla delta : I → C} (h : IsDualQuasiExceptionalSet nabla delta)
    {X Y : C} (hX : exoticLE delta 0 X) (hY : exoticGE nabla 1 Y) (f : X ⟶ Y) : f = 0 := by
  refine ObjectProperty.extClosure_hom_eq_zero
    (P := fun X : C ↦ ∃ (i : I) (d : ℤ), -(0 : ℤ) ≤ d ∧ Nonempty (X ≅ (delta i)⟦d⟧))
    (Q := fun X : C ↦ ∃ (i : I) (d : ℤ), d ≤ -(1 : ℤ) ∧ Nonempty (X ≅ (nabla i)⟦d⟧)) ?_ hX hY f
  rintro A ⟨i, a, ha, ⟨eA⟩⟩ B ⟨j, b, hb, ⟨eB⟩⟩ g
  exact hom_iso_shift_eq_zero eA eB (fun v ↦ by
    by_cases hij : i = j
    · subst hij; exact h.hom_shift_neg_eq_zero i (by omega) v
    · exact h.hom_eq_zero_of_ne hij (b - a) v) g

/-- Two `t`-structures `t₁, t₂` on `C` are equal if `t₁.le n ≤ t₂.le n` and `t₁.ge n ≤ t₂.ge n`
for all `n : ℤ`. -/
theorem tStructure_eq_of_le_of_ge {t₁ t₂ : TStructure C}
    (hle : ∀ n : ℤ, t₁.le n ≤ t₂.le n) (hge : ∀ n : ℤ, t₁.ge n ≤ t₂.ge n) : t₁ = t₂ := by
  have hle_eq : t₁.le = t₂.le := funext fun n ↦ le_antisymm (hle n) fun X hX ↦ by
    obtain ⟨A, B, hA, hB, u, _, _, hT⟩ := t₁.exists_triangle X n (n + 1) rfl
    have : t₂.IsLE X n := ⟨hX⟩; have : t₂.IsLE A n := ⟨hle n A hA⟩
    have := t₂.isLE_shift A n 1 (n - 1) (by omega)
    have : t₂.IsLE B n := t₂.isLE₂ _ (rot_of_distTriang _ hT) n ‹_›
      (t₂.isLE_of_le (A⟦(1 : ℤ)⟧) (n - 1) n (by omega))
    have : t₂.IsGE B (n + 1) := ⟨hge (n + 1) B hB⟩
    have : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hT).1 (t₂.isZero B n (n + 1) (by omega))
    exact (t₁.le n).prop_of_iso (asIso u) hA
  have hge_eq : t₁.ge = t₂.ge := funext fun n ↦ le_antisymm (hge n) fun X hX ↦ by
    obtain ⟨A, B, hA, hB, _, v, _, hT⟩ := t₁.exists_triangle X (n - 1) n (by omega)
    have : t₂.IsGE X n := ⟨hX⟩; have : t₂.IsGE B n := ⟨hge n B hB⟩
    have := t₂.isGE_shift B n (-1) (n + 1) (by omega)
    have : t₂.IsGE A n := t₂.isGE₂ _ (inv_rot_of_distTriang _ hT) n
      (t₂.isGE_of_ge (B⟦(-1 : ℤ)⟧) n (n + 1) (by omega)) ‹_›
    have : t₂.IsLE A (n - 1) := ⟨hle (n - 1) A hA⟩
    have : IsIso v := (Triangle.isZero₁_iff_isIso₂ _ hT).1 (t₂.isZero A (n - 1) n (by omega))
    exact (t₁.ge n).prop_of_iso (asIso v).symm hB
  cases t₁; cases t₂; simp only [TStructure.mk.injEq]; exact ⟨hle_eq, hge_eq⟩

/-! #### Construction and uniqueness of Bezrukavnikov's exotic `t`-structure -/

section ExoticHelpers

private abbrev exoticLEOn (delta : I → C) (p : I → Prop) (n : ℤ) : ObjectProperty C :=
  exoticLE (fun k : Subtype p ↦ delta k.1) n

private abbrev exoticGEOn (nabla : I → C) (p : I → Prop) (n : ℤ) : ObjectProperty C :=
  exoticGE (fun k : Subtype p ↦ nabla k.1) n

private lemma exoticLEOn_mono (delta : I → C) {p q : I → Prop} (hpq : ∀ i, p i → q i) (n : ℤ) :
    exoticLEOn delta p n ≤ exoticLEOn delta q n :=
  ObjectProperty.extClosure_mono fun _ ⟨k, d, hd, he⟩ ↦ ⟨⟨k.1, hpq k.1 k.2⟩, d, hd, he⟩

private lemma exoticGEOn_mono (nabla : I → C) {p q : I → Prop} (hpq : ∀ i, p i → q i) (n : ℤ) :
    exoticGEOn nabla p n ≤ exoticGEOn nabla q n :=
  ObjectProperty.extClosure_mono fun _ ⟨k, d, hd, he⟩ ↦ ⟨⟨k.1, hpq k.1 k.2⟩, d, hd, he⟩

private lemma extensionProduct_self_eq (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂] : P.extensionProduct P = P :=
  le_antisymm (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl)
    (ObjectProperty.le_extensionProduct_left _)

private lemma split_triangle_iso_biprod {Y M X : C} {u : Y ⟶ M} {v : M ⟶ X} {w : X ⟶ Y⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u v w ∈ distTriang C) (hw : w = 0) : Nonempty (X ⊞ Y ≅ M) := by
  have hcomm : w ≫ (𝟙 Y)⟦(1 : ℤ)⟧' = 𝟙 X ≫ (0 : X ⟶ Y⟦(1 : ℤ)⟧) := by simp [hw]
  obtain ⟨b, hb₁, hb₂⟩ := complete_distinguished_triangle_morphism₂
    (Triangle.mk u v w) (binaryBiproductTriangle Y X) hT (binaryBiproductTriangle_distinguished Y X)
    (𝟙 Y) (𝟙 X) hcomm
  let φ := Triangle.homMk (Triangle.mk u v w) (binaryBiproductTriangle Y X) (𝟙 Y) b (𝟙 X)
    (by simpa using hb₁) (by simpa using hb₂) hcomm
  have : IsIso b := isIso₂_of_isIso₁₃ φ hT (binaryBiproductTriangle_distinguished Y X)
    (inferInstanceAs (IsIso (𝟙 Y))) (inferInstanceAs (IsIso (𝟙 X)))
  exact ⟨(biprod.braiding X Y).trans (asIso b).symm⟩

private lemma extensionProduct_swap_of_hom_shift_eq_zero {P Q : ObjectProperty C}
    (h0 : ∀ ⦃X : C⦄, Q X → ∀ ⦃Y : C⦄, P Y → ∀ f : X ⟶ Y⟦(1 : ℤ)⟧, f = 0) :
    P.extensionProduct Q ≤ Q.extensionProduct P := fun _ ⟨Y, X, _, _, w, hT, hP, hQ⟩ ↦ by
  obtain ⟨e⟩ := split_triangle_iso_biprod hT (h0 hQ hP w)
  exact (Q.extensionProduct P).prop_of_iso e
    ⟨X, Y, biprod.inl, biprod.snd, 0, binaryBiproductTriangle_distinguished X Y, hQ, hP⟩

private lemma isTriangulatedClosed₂_extensionProduct [IsTriangulated C] {L R : ObjectProperty C}
    [L.ContainsZero] [L.IsClosedUnderIsomorphisms] [L.IsTriangulatedClosed₂]
    [R.ContainsZero] [R.IsClosedUnderIsomorphisms] [R.IsTriangulatedClosed₂]
    (hRL : R.extensionProduct L ≤ L.extensionProduct R) :
    (L.extensionProduct R).IsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk'
  fun T hT h₁ h₃ ↦ by
    have hle : (L.extensionProduct R).extensionProduct (L.extensionProduct R) ≤
        L.extensionProduct R := by
      rw [ObjectProperty.extensionProduct_assoc, ← ObjectProperty.extensionProduct_assoc R L R]
      refine (ObjectProperty.monotone_extensionProduct_right L
        (ObjectProperty.monotone_extensionProduct_left R hRL)).trans ?_
      rw [ObjectProperty.extensionProduct_assoc L R R, ← ObjectProperty.extensionProduct_assoc,
        extensionProduct_self_eq, extensionProduct_self_eq]
    exact hle _ ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, hT, h₁, h₃⟩

private lemma extClosure_eq_extensionProduct_of_swap [IsTriangulated C] {P Q R : ObjectProperty C}
    [Q.ContainsZero] [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂]
    [R.ContainsZero] [R.IsClosedUnderIsomorphisms] [R.IsTriangulatedClosed₂]
    (hQP : Q ≤ P.extClosure) (hRP : R ≤ P.extClosure)
    (hRQ : R.extensionProduct Q ≤ Q.extensionProduct R)
    (hP : ∀ X, P X → Q X ∨ R X) : P.extClosure = Q.extensionProduct R := by
  refine le_antisymm ?_ (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ hQP hRP)
  have : (Q.extensionProduct R).ContainsZero :=
    ⟨0, isZero_zero C, ObjectProperty.le_extensionProduct_left R 0 Q.prop_zero⟩
  have : (Q.extensionProduct R).IsTriangulatedClosed₂ := isTriangulatedClosed₂_extensionProduct hRQ
  exact ObjectProperty.extClosure_le_iff.2 fun X hX ↦ (hP X hX).elim
    (ObjectProperty.le_extensionProduct_left R X) (ObjectProperty.le_extensionProduct_right Q X)

private lemma extensionProduct_extClosure_right_le [IsTriangulated C] {L R P : ObjectProperty C}
    [L.ContainsZero] [L.IsClosedUnderIsomorphisms] [L.IsTriangulatedClosed₂]
    (hP : ∀ X, P X → R.extensionProduct (ObjectProperty.singleton X) ≤ L.extensionProduct R) :
    R.extensionProduct P.extClosure ≤ L.extensionProduct R := by
  let S := L.extensionProduct R
  let B : ObjectProperty C := fun X ↦ R.extensionProduct (ObjectProperty.singleton X) ≤ S
  have : B.ContainsZero := ⟨0, isZero_zero C, fun _ ⟨Y, _, u, _, _, hT, hY, hX⟩ ↦ by
    rw [ObjectProperty.singleton_iff] at hX; subst hX
    have : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_zero C)
    exact S.prop_of_iso (asIso u) (ObjectProperty.le_extensionProduct_right L Y hY)⟩
  have : B.IsClosedUnderIsomorphisms := ⟨fun {X _} e hX M ⟨Y, _, u, v, w, hT, hY, hZ⟩ ↦ by
    rw [ObjectProperty.singleton_iff] at hZ; subst hZ
    exact hX M ⟨Y, X, u, v ≫ e.inv, e.hom ≫ w, isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e (by simp) (by simp) (by simp)), hY,
      (ObjectProperty.singleton_iff _ _).2 rfl⟩⟩
  have : B.IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h1 h3 M hM ↦ by
      have hX2 : (ObjectProperty.singleton T.obj₁).extensionProduct
          (ObjectProperty.singleton T.obj₃) T.obj₂ :=
        ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, hT, (ObjectProperty.singleton_iff _ _).2 rfl,
          (ObjectProperty.singleton_iff _ _).2 rfl⟩
      have hM1 : (R.extensionProduct (ObjectProperty.singleton T.obj₁)).extensionProduct
          (ObjectProperty.singleton T.obj₃) M := by
        rw [ObjectProperty.extensionProduct_assoc]
        exact ObjectProperty.monotone_extensionProduct_right R
          (ObjectProperty.singleton_le_iff.2 hX2) M hM
      have hM2 : (L.extensionProduct R).extensionProduct (ObjectProperty.singleton T.obj₃) M :=
        ObjectProperty.monotone_extensionProduct_left _ h1 M hM1
      rw [ObjectProperty.extensionProduct_assoc] at hM2
      have hM3 := ObjectProperty.monotone_extensionProduct_right L h3 M hM2
      rwa [← ObjectProperty.extensionProduct_assoc, extensionProduct_self_eq] at hM3
  have hPB : P.extClosure ≤ B := ObjectProperty.extClosure_le_iff.2 hP
  exact fun M ⟨Y, X, u, v, w, hT, hY, hX⟩ ↦
    hPB X hX M ⟨Y, X, u, v, w, hT, hY, (ObjectProperty.singleton_iff _ _).2 rfl⟩

private lemma extensionProduct_sup_left (P₁ P₂ Q : ObjectProperty C) :
    (P₁ ⊔ P₂).extensionProduct Q = P₁.extensionProduct Q ⊔ P₂.extensionProduct Q :=
  le_antisymm (fun _ ⟨Y, Z, u, v, w, hT, hY, hZ⟩ ↦
      hY.imp (fun h ↦ ⟨Y, Z, u, v, w, hT, h, hZ⟩) (fun h ↦ ⟨Y, Z, u, v, w, hT, h, hZ⟩))
    (sup_le (ObjectProperty.monotone_extensionProduct_left Q le_sup_left)
      (ObjectProperty.monotone_extensionProduct_left Q le_sup_right))

private lemma exotic_swap_of_le [LinearOrder I] {nabla delta : I → C} {p : I → Prop}
    (hp : ∀ {k m}, p k → m ≤ k → p m)
    (hstep : ∀ k, p k →
      (exoticGEOn nabla (· ≤ k) 1).extensionProduct (exoticLEOn delta (· ≤ k) 0) ≤
        (exoticLEOn delta (· ≤ k) 0).extensionProduct (exoticGEOn nabla (· ≤ k) 1)) :
    (exoticGEOn nabla p 1).extensionProduct (exoticLEOn delta p 0) ≤
      (exoticLEOn delta p 0).extensionProduct (exoticGEOn nabla p 1) := by
  let UL : ObjectProperty C := fun X ↦ IsZero X ∨ ∃ k, p k ∧ exoticLEOn delta (· ≤ k) 0 X
  let UR : ObjectProperty C := fun X ↦ IsZero X ∨ ∃ k, p k ∧ exoticGEOn nabla (· ≤ k) 1 X
  have hdir : ∀ (F : I → ObjectProperty C), (∀ {a b}, a ≤ b → F a ≤ F b) →
      (∀ k, (F k).IsClosedUnderIsomorphisms) → (∀ k, (F k).IsTriangulatedClosed₂) →
      let U : ObjectProperty C := fun X ↦ IsZero X ∨ ∃ k, p k ∧ F k X
      U.ContainsZero ∧ U.IsClosedUnderIsomorphisms ∧ U.IsTriangulatedClosed₂ := by
    intro F hF hiso hcl₂ U
    have hcz : U.ContainsZero := ⟨0, isZero_zero C, Or.inl (isZero_zero C)⟩
    have hUiso : U.IsClosedUnderIsomorphisms :=
      ⟨fun e hX ↦ hX.imp (·.of_iso e.symm) fun ⟨k, hk, h⟩ ↦ ⟨k, hk, (F k).prop_of_iso e h⟩⟩
    refine ⟨hcz, hUiso, ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦ ?_⟩
    rcases h₁ with hZ₁ | ⟨k₁, hk₁, h1⟩
    · have : IsIso T.mor₂ := (Triangle.isZero₁_iff_isIso₂ T hT).1 hZ₁
      exact h₃.imp (·.of_iso (asIso T.mor₂)) fun ⟨k, hk, h⟩ ↦
        ⟨k, hk, (F k).prop_of_iso (asIso T.mor₂).symm h⟩
    · rcases h₃ with hZ₃ | ⟨k₃, hk₃, h3⟩
      · have : IsIso T.mor₁ := (Triangle.isZero₃_iff_isIso₁ T hT).1 hZ₃
        exact Or.inr ⟨k₁, hk₁, (F k₁).prop_of_iso (asIso T.mor₁) h1⟩
      · refine Or.inr ⟨max k₁ k₃, (le_total k₁ k₃).elim (fun h ↦ by rwa [max_eq_right h])
          (fun h ↦ by rwa [max_eq_left h]), (F (max k₁ k₃)).ext_of_isTriangulatedClosed₂ T hT
            (hF (le_max_left k₁ k₃) _ h1) (hF (le_max_right k₁ k₃) _ h3)⟩
  have hUL := hdir (fun k ↦ exoticLEOn delta (· ≤ k) 0)
    (fun h ↦ exoticLEOn_mono delta (fun _ hm ↦ hm.trans h) 0)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  have hUR := hdir (fun k ↦ exoticGEOn nabla (· ≤ k) 1)
    (fun h ↦ exoticGEOn_mono nabla (fun _ hm ↦ hm.trans h) 1)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  have : UL.ContainsZero := hUL.1; have : UL.IsClosedUnderIsomorphisms := hUL.2.1
  have : UL.IsTriangulatedClosed₂ := hUL.2.2; have : UR.ContainsZero := hUR.1
  have : UR.IsClosedUnderIsomorphisms := hUR.2.1; have : UR.IsTriangulatedClosed₂ := hUR.2.2
  have hL_U : exoticLEOn delta p 0 ≤ UL := ObjectProperty.extClosure_le_iff.2
    fun _ ⟨⟨k, hk⟩, _, hd, ⟨e⟩⟩ ↦ Or.inr ⟨k, hk, (exoticLEOn delta (· ≤ k) 0).prop_of_iso e.symm
      (prop_exoticLE_shift (fun m : {m : I // m ≤ k} ↦ delta m.1) ⟨k, le_rfl⟩ hd)⟩
  have hR_U : exoticGEOn nabla p 1 ≤ UR := ObjectProperty.extClosure_le_iff.2
    fun _ ⟨⟨k, hk⟩, _, hd, ⟨e⟩⟩ ↦ Or.inr ⟨k, hk, (exoticGEOn nabla (· ≤ k) 1).prop_of_iso e.symm
      (prop_exoticGE_shift (fun m : {m : I // m ≤ k} ↦ nabla m.1) ⟨k, le_rfl⟩ hd)⟩
  let S := (exoticLEOn delta p 0).extensionProduct (exoticGEOn nabla p 1)
  rintro M ⟨Y, X, u, v, w, hT, hY, hX⟩
  rcases hR_U Y hY with hZY | ⟨k₁, hk₁, h1⟩
  · have : IsIso v := (Triangle.isZero₁_iff_isIso₂ _ hT).1 hZY
    exact S.prop_of_iso (asIso v).symm (ObjectProperty.le_extensionProduct_left _ X hX)
  · rcases hL_U X hX with hZX | ⟨k₂, hk₂, h2⟩
    · have : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZX
      exact S.prop_of_iso (asIso u) (ObjectProperty.le_extensionProduct_right _ Y hY)
    · have hpk : p (max k₁ k₂) := (le_total k₁ k₂).elim (fun h ↦ by rwa [max_eq_right h])
        (fun h ↦ by rwa [max_eq_left h])
      have hMk := hstep (max k₁ k₂) hpk M ⟨Y, X, u, v, w, hT,
        exoticGEOn_mono nabla (fun _ hm ↦ hm.trans (le_max_left k₁ k₂)) 1 Y h1,
        exoticLEOn_mono delta (fun _ hm ↦ hm.trans (le_max_right k₁ k₂)) 0 X h2⟩
      exact ((ObjectProperty.monotone_extensionProduct_left _
          (exoticLEOn_mono delta (fun _ hm ↦ hp hpk hm) 0)).trans
        (ObjectProperty.monotone_extensionProduct_right _
          (exoticGEOn_mono nabla (fun _ hm ↦ hp hpk hm) 1))) M hMk

private lemma exoticGE_shift_one {J : Type w} (nabla : J → C) {Y : C}
    (hY : exoticGE nabla 1 Y) : exoticGE nabla 0 (Y⟦(1 : ℤ)⟧) := by
  have hs := exoticGE_shift nabla 0 1; rw [add_zero] at hs
  exact (show (exoticGE nabla 0).shift (1 : ℤ) Y by rwa [hs])

private lemma exoticLE_shift_one {J : Type w} (delta : J → C) {Y : C}
    (hY : exoticLE delta 0 Y) : exoticLE delta (-1) (Y⟦(1 : ℤ)⟧) := by
  have hs := exoticLE_shift delta (-1) 1; rw [show (1 : ℤ) + (-1) = 0 by omega] at hs
  exact (show (exoticLE delta (-1)).shift (1 : ℤ) Y by rwa [hs])

private lemma exotic_hom_gen_eq_zero {J K : Type w} {f : J → C} {g : K → C} {P Q : ℤ → Prop}
    (h0 : ∀ (j : J) (k : K) (d : ℤ), ∀ u : f j ⟶ (g k)⟦d⟧, u = 0) {X Y : C}
    (hX : ObjectProperty.extClosure
      (fun A : C ↦ ∃ (j : J) (a : ℤ), P a ∧ Nonempty (A ≅ (f j)⟦a⟧)) X)
    (hY : ObjectProperty.extClosure
      (fun B : C ↦ ∃ (k : K) (b : ℤ), Q b ∧ Nonempty (B ≅ (g k)⟦b⟧)) Y)
    (φ : X ⟶ Y) : φ = 0 :=
  ObjectProperty.extClosure_hom_eq_zero (fun _ ⟨j, a, _, ⟨eA⟩⟩ _ ⟨k, b, _, ⟨eB⟩⟩ ψ ↦
    hom_iso_shift_eq_zero eA eB (h0 j k (b - a)) ψ) hX hY φ

private lemma mem_of_nabla_shift_of_dual [LinearOrder I] [WellFoundedLT I]
    {nabla delta : I → C} (h : IsDualQuasiExceptionalSet nabla delta)
    {P : I → Prop} (hP : ∀ {k m}, P k → m < k → P m)
    {S : ObjectProperty C} [S.ContainsZero] [S.IsClosedUnderIsomorphisms] [S.IsTriangulatedClosed₂]
    (hL : ∀ k, P k → ∀ d : ℤ, 0 ≤ d → S ((delta k)⟦d⟧))
    (hR : ∀ k, P k → ∀ d : ℤ, d ≤ -1 → S ((nabla k)⟦d⟧)) :
    ∀ k, P k → ∀ d : ℤ, S ((nabla k)⟦d⟧) := fun k ↦ by
  induction k using WellFoundedLT.induction with
  | ind k ihk =>
    intro hk d
    by_cases hd : d ≤ -1
    · exact hR k hk d hd
    · obtain ⟨T, hT, h₁, h₂, h₃⟩ := h.2.2 k
      have hbelow : belowSubcat nabla k ≤ S := ObjectProperty.extClosure_le_iff.2
        fun _ ⟨_, a, e, hY⟩ ↦ by
          obtain ⟨⟨m, hmk⟩, rfl⟩ := (ObjectProperty.ofObj_iff _ _).1 hY
          exact S.prop_of_iso e.symm (ihk m hmk (hP hk hmk) a)
      have h1S : S (T.obj₁⟦d⟧) := by rw [h₁]; exact hL k hk d (by omega)
      simpa [h₂] using S.ext_of_isTriangulatedClosed₂ _ (Triangle.shift_distinguished T hT d)
        h1S (hbelow _ ((belowSubcat nabla k).le_shift d _ h₃))

end ExoticHelpers

section ExoticExistence

variable [LinearOrder I] [WellFoundedLT I] [IsTriangulated C]

omit [WellFoundedLT I] in
private lemma exotic_swap_single_delta {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta) (i : I)
    (hbelow_S_lt : belowSubcat nabla i ≤
      (exoticLEOn delta (· < i) 0).extensionProduct (exoticGEOn nabla (· < i) 1))
    (hR_eq_L_lt : (exoticGEOn nabla (· = i) 1).extensionProduct (exoticLEOn delta (· < i) 0) ≤
      (exoticLEOn delta (· < i) 0).extensionProduct (exoticGEOn nabla (· = i) 1)) :
    (exoticGEOn nabla (· = i) 1).extensionProduct (ObjectProperty.singleton (delta i)) ≤
      (exoticLEOn delta (· ≤ i) 0).extensionProduct (exoticGEOn nabla (· ≤ i) 1) := by
  let L_le := exoticLEOn delta (· ≤ i) 0; let R_le := exoticGEOn nabla (· ≤ i) 1
  let S_le := L_le.extensionProduct R_le
  let L_lt := exoticLEOn delta (· < i) 0; let R_lt := exoticGEOn nabla (· < i) 1
  let S_lt := L_lt.extensionProduct R_lt; let R_eq := exoticGEOn nabla (· = i) 1
  have hR_lt_le : R_lt ≤ R_le := exoticGEOn_mono nabla (fun _ h ↦ le_of_lt h) 1
  have hR_eq_le : R_eq ≤ R_le := exoticGEOn_mono nabla (fun _ h ↦ le_of_eq h) 1
  have hS_lt_le : S_lt ≤ S_le := (ObjectProperty.monotone_extensionProduct_left _
    (exoticLEOn_mono delta (fun _ h ↦ le_of_lt h) 0)).trans
    (ObjectProperty.monotone_extensionProduct_right _ hR_lt_le)
  let T0 := (ObjectProperty.singleton (delta i)).extensionProduct R_le ⊔ S_lt.extensionProduct R_le
  have hT0_le_S : T0 ≤ S_le := sup_le
    (ObjectProperty.monotone_extensionProduct_left R_le (ObjectProperty.singleton_le_iff.2
      (prop_exoticLE_zero (fun k : {k : I // k ≤ i} ↦ delta k.1) ⟨i, le_rfl⟩)))
    ((ObjectProperty.monotone_extensionProduct_left R_le hS_lt_le).trans <| by
      change (L_le.extensionProduct R_le).extensionProduct R_le ≤ _
      rw [ObjectProperty.extensionProduct_assoc, extensionProduct_self_eq])
  have hT0_R : T0.extensionProduct R_le ≤ T0 := by
    rw [extensionProduct_sup_left, ObjectProperty.extensionProduct_assoc,
      ObjectProperty.extensionProduct_assoc, extensionProduct_self_eq]
  have hR_eq_S_lt : R_eq.extensionProduct S_lt ≤ S_lt.extensionProduct R_le := by
    change R_eq.extensionProduct (L_lt.extensionProduct R_lt) ≤ _
    rw [← ObjectProperty.extensionProduct_assoc]
    refine (ObjectProperty.monotone_extensionProduct_left R_lt hR_eq_L_lt).trans ?_
    rw [ObjectProperty.extensionProduct_assoc]
    exact (ObjectProperty.monotone_extensionProduct_right L_lt
      (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ hR_eq_le hR_lt_le)).trans
      (ObjectProperty.monotone_extensionProduct_left R_le
        (ObjectProperty.le_extensionProduct_left R_lt))
  let A : ObjectProperty C := fun Y ↦
    R_eq Y ∧ (ObjectProperty.singleton Y).extensionProduct (ObjectProperty.singleton (delta i)) ≤ T0
  have : A.ContainsZero := ⟨0, isZero_zero C, R_eq.prop_zero, fun _ ⟨_, _, _, v, _, hT, hY, hX⟩ ↦ by
    rw [ObjectProperty.singleton_iff] at hY hX; subst hY; subst hX
    have : IsIso v := (Triangle.isZero₁_iff_isIso₂ _ hT).1 (isZero_zero C)
    exact Or.inl ((ObjectProperty.extensionProduct _ _).prop_of_iso (asIso v).symm
      (ObjectProperty.le_extensionProduct_left R_le (delta i)
        ((ObjectProperty.singleton_iff _ _).2 rfl)))⟩
  have : A.IsClosedUnderIsomorphisms := ⟨fun {Y _} e ⟨hY, hYT⟩ ↦ ⟨R_eq.prop_of_iso e hY,
    fun M ⟨_, X, u, v, w, hT, hZ, hX⟩ ↦ by
      rw [ObjectProperty.singleton_iff] at hZ; subst hZ
      exact hYT M ⟨Y, X, e.hom ≫ u, v, w ≫ e.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _
        (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) (by simp) (by simp)
          (by dsimp; rw [Category.id_comp, Category.assoc, ← Functor.map_comp, e.inv_hom_id,
            Functor.map_id, Category.comp_id])), (ObjectProperty.singleton_iff _ _).2 rfl, hX⟩⟩⟩
  have : A.IsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk'
    fun T hT ⟨h1R, h1T⟩ ⟨h3R, h3T⟩ ↦ ⟨R_eq.ext_of_isTriangulatedClosed₂ T hT h1R h3R, fun M hM ↦ by
      have hY2 : (ObjectProperty.singleton T.obj₁).extensionProduct
          (ObjectProperty.singleton T.obj₃) T.obj₂ :=
        ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, hT, (ObjectProperty.singleton_iff _ _).2 rfl,
          (ObjectProperty.singleton_iff _ _).2 rfl⟩
      have hM1 : (ObjectProperty.singleton T.obj₁).extensionProduct
          ((ObjectProperty.singleton T.obj₃).extensionProduct
            (ObjectProperty.singleton (delta i))) M := by
        rw [← ObjectProperty.extensionProduct_assoc]
        exact ObjectProperty.monotone_extensionProduct_left _
          (ObjectProperty.singleton_le_iff.2 hY2) M hM
      rcases ObjectProperty.monotone_extensionProduct_right _ h3T M hM1 with
        ⟨A1, M3, u, v, w, hTM, hA1, hM3 | hM3⟩
      · have hM3' : ((ObjectProperty.singleton T.obj₁).extensionProduct
            (ObjectProperty.singleton (delta i))).extensionProduct R_le M := by
          rw [ObjectProperty.extensionProduct_assoc]; exact ⟨A1, M3, u, v, w, hTM, hA1, hM3⟩
        exact hT0_R M (ObjectProperty.monotone_extensionProduct_left R_le h1T M hM3')
      · rw [ObjectProperty.singleton_iff] at hA1; subst hA1
        have hM3' : (R_eq.extensionProduct S_lt).extensionProduct R_le M := by
          rw [ObjectProperty.extensionProduct_assoc]; exact ⟨T.obj₁, M3, u, v, w, hTM, h1R, hM3⟩
        have hM4 := ObjectProperty.monotone_extensionProduct_left R_le hR_eq_S_lt M hM3'
        rw [ObjectProperty.extensionProduct_assoc, extensionProduct_self_eq] at hM4
        exact Or.inr hM4⟩
  have hR_eq_A : R_eq ≤ A := ObjectProperty.extClosure_le_iff.2 fun Y ⟨⟨k, hki⟩, a, ha, ⟨eY⟩⟩ ↦ by
    subst hki
    have hY_R_eq : R_eq Y := R_eq.prop_of_iso eY.symm
      (prop_exoticGE_shift (fun m : {m : I // m = k} ↦ nabla m.1) ⟨k, rfl⟩ ha)
    refine ⟨hY_R_eq, fun M ⟨_, _, u, v, w, hT, hY', hX'⟩ ↦ ?_⟩
    rw [ObjectProperty.singleton_iff] at hY' hX'; subst hY'; subst hX'
    by_cases ha1 : a ≤ -2
    · let htgt : Y⟦(1 : ℤ)⟧ ≅ (nabla k)⟦a + 1⟧ := ((shiftFunctor C (1 : ℤ)).mapIso eY).trans
        ((shiftFunctorAdd' C a 1 (a + 1) rfl).symm.app (nabla k))
      obtain ⟨eM⟩ := split_triangle_iso_biprod hT
        ((Preadditive.IsIso.comp_right_eq_zero _ htgt.hom).1
          (h.hom_shift_neg_eq_zero k (by omega) _))
      exact Or.inl ((ObjectProperty.extensionProduct _ _).prop_of_iso eM ⟨delta k, Y, biprod.inl,
        biprod.snd, 0, binaryBiproductTriangle_distinguished (delta k) Y,
        (ObjectProperty.singleton_iff _ _).2 rfl, hR_eq_le Y hY_R_eq⟩)
    · have haeq : a = -1 := by omega
      subst haeq
      let e1 : Y⟦(1 : ℤ)⟧ ≅ nabla k := ((shiftFunctor C (1 : ℤ)).mapIso eY).trans
        (((shiftFunctorAdd' C (-1) 1 0 (by omega)).symm.app (nabla k)).trans
          ((shiftFunctorZero C ℤ).app (nabla k)))
      by_cases hw : w ≫ e1.hom = 0
      · obtain ⟨eM⟩ := split_triangle_iso_biprod hT
          ((Preadditive.IsIso.comp_right_eq_zero _ e1.hom).1 hw)
        exact Or.inl ((ObjectProperty.extensionProduct _ _).prop_of_iso eM ⟨delta k, Y, biprod.inl,
          biprod.snd, 0, binaryBiproductTriangle_distinguished (delta k) Y,
          (ObjectProperty.singleton_iff _ _).2 rfl, hR_eq_le Y hY_R_eq⟩)
      · have hT' : Triangle.mk (w ≫ e1.hom) (e1.inv ≫ (-u⟦(1 : ℤ)⟧')) (-v⟦(1 : ℤ)⟧') ∈
            distTriang C := isomorphic_distinguished _
          (rot_of_distTriang _ (rot_of_distTriang _ hT)) _
          (Triangle.isoMk _ _ (Iso.refl _) e1.symm (Iso.refl _)
            (by dsimp [Triangle.rotate]; simp) (by dsimp [Triangle.rotate]; simp)
            (by dsimp [Triangle.rotate]; simp))
        have hM1 : belowSubcat nabla k (M⟦(1 : ℤ)⟧) := h.cone_mem_belowSubcat_of_ne_zero hw hT'
        exact Or.inr (ObjectProperty.le_extensionProduct_left R_le M
          (hbelow_S_lt M (((belowSubcat nabla k).prop_shift_iff_of_isStableUnderShift M 1).1 hM1)))
  exact fun M ⟨Y, X, u, v, w, hT, hY, hX⟩ ↦ hT0_le_S M ((hR_eq_A Y hY).2 M
    ⟨Y, X, u, v, w, hT, (ObjectProperty.singleton_iff _ _).2 rfl, hX⟩)

private lemma exotic_swap_inductive {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta) :
    ∀ i : I, (exoticGEOn nabla (· ≤ i) 1).extensionProduct (exoticLEOn delta (· ≤ i) 0) ≤
      (exoticLEOn delta (· ≤ i) 0).extensionProduct (exoticGEOn nabla (· ≤ i) 1) := fun i ↦ by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let L_le := exoticLEOn delta (· ≤ i) 0; let R_le := exoticGEOn nabla (· ≤ i) 1
    let S_le := L_le.extensionProduct R_le
    let L_lt := exoticLEOn delta (· < i) 0; let R_lt := exoticGEOn nabla (· < i) 1
    let S_lt := L_lt.extensionProduct R_lt
    let L_eq := exoticLEOn delta (· = i) 0; let R_eq := exoticGEOn nabla (· = i) 1
    have hL_lt_le : L_lt ≤ L_le := exoticLEOn_mono delta (fun _ h ↦ le_of_lt h) 0
    have hR_lt_le : R_lt ≤ R_le := exoticGEOn_mono nabla (fun _ h ↦ le_of_lt h) 1
    have hL_eq_le : L_eq ≤ L_le := exoticLEOn_mono delta (fun _ h ↦ le_of_eq h) 0
    have hR_eq_le : R_eq ≤ R_le := exoticGEOn_mono nabla (fun _ h ↦ le_of_eq h) 1
    have hS_lt_le : S_lt ≤ S_le := (ObjectProperty.monotone_extensionProduct_left _ hL_lt_le).trans
      (ObjectProperty.monotone_extensionProduct_right _ hR_lt_le)
    have hRL_lt : R_lt.extensionProduct L_lt ≤ S_lt :=
      exotic_swap_of_le (fun h1 h2 ↦ lt_of_le_of_lt h2 h1) ih
    have hbelow_S_lt : belowSubcat nabla i ≤ S_lt := by
      have : S_lt.ContainsZero :=
        ⟨0, isZero_zero C, ObjectProperty.le_extensionProduct_left R_lt 0 L_lt.prop_zero⟩
      have : S_lt.IsTriangulatedClosed₂ := isTriangulatedClosed₂_extensionProduct hRL_lt
      have hgen := mem_of_nabla_shift_of_dual h (P := (· < i)) (fun h1 h2 ↦ lt_trans h2 h1)
        (S := S_lt)
        (fun k hk _ hd ↦ ObjectProperty.le_extensionProduct_left R_lt _
          (prop_exoticLE_shift (fun m : {m : I // m < i} ↦ delta m.1) ⟨k, hk⟩ (by omega)))
        (fun k hk _ hd ↦ ObjectProperty.le_extensionProduct_right L_lt _
          (prop_exoticGE_shift (fun m : {m : I // m < i} ↦ nabla m.1) ⟨k, hk⟩ hd))
      exact ObjectProperty.extClosure_le_iff.2 fun _ ⟨_, d, e, hY⟩ ↦ by
        obtain ⟨⟨k, hki⟩, rfl⟩ := (ObjectProperty.ofObj_iff _ _).1 hY
        exact S_lt.prop_of_iso e.symm (hgen k hki d)
    have hR_eq_R_lt : R_eq.extensionProduct R_lt ≤ R_lt.extensionProduct R_eq :=
      extensionProduct_swap_of_hom_shift_eq_zero fun _ hX _ hY f ↦
        exotic_hom_gen_eq_zero (fun ⟨k, hki⟩ ⟨m, hmi⟩ d ↦ h.1.1 k m (hmi.symm ▸ hki) d)
          hX (exoticGE_shift_one _ hY) f
    have hL_lt_L_eq : L_lt.extensionProduct L_eq ≤ L_eq.extensionProduct L_lt :=
      extensionProduct_swap_of_hom_shift_eq_zero fun _ hX _ hY f ↦
        exotic_hom_gen_eq_zero
          (fun ⟨m, hmi⟩ ⟨k, hki⟩ d ↦ h.delta_hom_shift_eq_zero_of_lt (hmi.symm ▸ hki) d)
          hX (exoticLE_shift_one _ hY) f
    have hR_lt_L_eq : R_lt.extensionProduct L_eq ≤ L_eq.extensionProduct R_lt :=
      extensionProduct_swap_of_hom_shift_eq_zero fun _ hX _ hY f ↦
        exotic_hom_gen_eq_zero (fun ⟨m, hmi⟩ ⟨k, hki⟩ d ↦ h.2.1 m k (hmi.symm ▸ hki) d)
          hX (exoticGE_shift_one _ hY) f
    have hR_eq_L_lt : R_eq.extensionProduct L_lt ≤ L_lt.extensionProduct R_eq :=
      extensionProduct_swap_of_hom_shift_eq_zero fun _ hX _ hY f ↦
        exotic_hom_gen_eq_zero (fun ⟨k, hki⟩ ⟨m, hmi⟩ d ↦ h.hom_eq_zero_of_lt (hmi.symm ▸ hki) d)
          hX (exoticGE_shift_one _ hY) f
    have hR_le_eq : R_le = R_lt.extensionProduct R_eq :=
      extClosure_eq_extensionProduct_of_swap hR_lt_le hR_eq_le hR_eq_R_lt
        fun _ ⟨⟨k, hki⟩, _, hd, ⟨e⟩⟩ ↦ (lt_or_eq_of_le hki).elim
          (fun hlt ↦ Or.inl (R_lt.prop_of_iso e.symm
            (prop_exoticGE_shift (fun m : {m : I // m < i} ↦ nabla m.1) ⟨k, hlt⟩ hd)))
          (fun hik ↦ Or.inr (R_eq.prop_of_iso e.symm
            (prop_exoticGE_shift (fun m : {m : I // m = i} ↦ nabla m.1) ⟨k, hik⟩ hd)))
    have hL_le_eq : L_le = L_eq.extensionProduct L_lt :=
      extClosure_eq_extensionProduct_of_swap hL_eq_le hL_lt_le hL_lt_L_eq
        fun _ ⟨⟨k, hki⟩, _, hd, ⟨e⟩⟩ ↦ (lt_or_eq_of_le hki).elim
          (fun hlt ↦ Or.inr (L_lt.prop_of_iso e.symm
            (prop_exoticLE_shift (fun m : {m : I // m < i} ↦ delta m.1) ⟨k, hlt⟩ hd)))
          (fun hik ↦ Or.inl (L_eq.prop_of_iso e.symm
            (prop_exoticLE_shift (fun m : {m : I // m = i} ↦ delta m.1) ⟨k, hik⟩ hd)))
    have hS_le_R_le : S_le.extensionProduct R_le ≤ S_le := by
      change (L_le.extensionProduct R_le).extensionProduct R_le ≤ _
      rw [ObjectProperty.extensionProduct_assoc, extensionProduct_self_eq]
    have hR_lt_S_le : R_lt.extensionProduct S_le ≤ S_le := by
      change R_lt.extensionProduct (L_le.extensionProduct R_le) ≤ _
      rw [hL_le_eq, ObjectProperty.extensionProduct_assoc, ← ObjectProperty.extensionProduct_assoc]
      refine (ObjectProperty.monotone_extensionProduct_left _ hR_lt_L_eq).trans ?_
      rw [ObjectProperty.extensionProduct_assoc,
        ← ObjectProperty.extensionProduct_assoc R_lt L_lt R_le]
      refine (ObjectProperty.monotone_extensionProduct_right L_eq
        (ObjectProperty.monotone_extensionProduct_left R_le hRL_lt)).trans ?_
      change L_eq.extensionProduct ((L_lt.extensionProduct R_lt).extensionProduct R_le) ≤ _
      rw [ObjectProperty.extensionProduct_assoc, ← ObjectProperty.extensionProduct_assoc,
        ← hL_le_eq]
      exact ObjectProperty.monotone_extensionProduct_right L_le
        (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ hR_lt_le le_rfl)
    have hR_eq_delta := exotic_swap_single_delta h i hbelow_S_lt hR_eq_L_lt
    refine extensionProduct_extClosure_right_le fun X ⟨⟨k, hki⟩, b, hb, ⟨eX⟩⟩ ↦ ?_
    rcases lt_or_eq_of_le hki with hlt | rfl
    · intro M hM
      have hM1 : R_le.extensionProduct L_lt M := ObjectProperty.monotone_extensionProduct_right R_le
        (ObjectProperty.singleton_le_iff.2 (L_lt.prop_of_iso eX.symm
          (prop_exoticLE_shift (fun m : {m : I // m < i} ↦ delta m.1) ⟨k, hlt⟩ hb))) M hM
      rw [hR_le_eq, ObjectProperty.extensionProduct_assoc] at hM1
      have hM2 := ObjectProperty.monotone_extensionProduct_right R_lt hR_eq_L_lt M hM1
      rw [← ObjectProperty.extensionProduct_assoc] at hM2
      exact hS_le_R_le M (ObjectProperty.monotone_extensionProduct_right S_le hR_eq_le M
        (ObjectProperty.monotone_extensionProduct_left R_eq hS_lt_le M
          (ObjectProperty.monotone_extensionProduct_left R_eq hRL_lt M hM2)))
    · by_cases hb0 : b = 0
      · subst hb0
        let e0 : delta k ≅ X := ((shiftFunctorZero C ℤ).symm.app (delta k)).trans eX.symm
        intro M ⟨Y, _, u, v, w, hT, hY, hZ⟩
        rw [ObjectProperty.singleton_iff] at hZ; subst hZ
        have hM : R_le.extensionProduct (ObjectProperty.singleton (delta k)) M :=
          ⟨Y, delta k, u, v ≫ e0.inv, e0.hom ≫ w, isomorphic_distinguished _ hT _
            (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e0 (by simp) (by simp) (by simp)), hY,
            (ObjectProperty.singleton_iff _ _).2 rfl⟩
        rw [hR_le_eq, ObjectProperty.extensionProduct_assoc] at hM
        exact hR_lt_S_le M (ObjectProperty.monotone_extensionProduct_right R_lt hR_eq_delta M hM)
      · intro M hM
        have hswap : R_le.extensionProduct (ObjectProperty.singleton X) ≤
            (ObjectProperty.singleton X).extensionProduct R_le :=
          extensionProduct_swap_of_hom_shift_eq_zero fun Z hZ Y hY f ↦ by
            rw [ObjectProperty.singleton_iff] at hZ; subst hZ
            refine ObjectProperty.extClosure_hom_eq_zero (P := ObjectProperty.singleton X)
              (Q := fun B : C ↦ ∃ (m : {m : I // m ≤ k}) (a : ℤ), a ≤ -(0 : ℤ) ∧
                Nonempty (B ≅ (nabla m.1)⟦a⟧))
              (fun A hA B ⟨⟨m, hmk⟩, a, _, ⟨eB⟩⟩ g ↦ ?_)
              (ObjectProperty.le_extClosure _ X ((ObjectProperty.singleton_iff _ _).2 rfl))
              (exoticGE_shift_one _ hY) f
            rw [ObjectProperty.singleton_iff] at hA; subst hA
            exact hom_iso_shift_eq_zero eX eB (fun v ↦ by
              rcases lt_or_eq_of_le hmk with hlt | rfl
              · exact h.2.1 k m hlt (a - b) v
              · exact h.hom_shift_neg_eq_zero m (by omega) v) g
        exact ObjectProperty.monotone_extensionProduct_left R_le
          (ObjectProperty.singleton_le_iff.2 (L_le.prop_of_iso eX.symm
            (prop_exoticLE_shift (fun m : {m : I // m ≤ k} ↦ delta m.1) ⟨k, le_rfl⟩ hb)))
          M (hswap M hM)

/-- Global extension-product commutation `exoticGE nabla 1 * exoticLE delta 0 ≤
exoticLE delta 0 * exoticGE nabla 1` for a dual pair `(nabla, delta)` on a well-founded linear
order `I`. -/
theorem IsDualQuasiExceptionalSet.extensionProduct_exoticGE_exoticLE_le {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta) :
    (exoticGE nabla 1).extensionProduct (exoticLE delta 0) ≤
      (exoticLE delta 0).extensionProduct (exoticGE nabla 1) := by
  have htop := exotic_swap_of_le (nabla := nabla) (delta := delta) (p := fun _ ↦ True)
    (fun _ _ ↦ trivial) (fun k _ ↦ exotic_swap_inductive h k)
  exact ((ObjectProperty.monotone_extensionProduct_left _
      (ObjectProperty.extClosure_mono fun _ ⟨k, d, hd, he⟩ ↦ ⟨⟨k, trivial⟩, d, hd, he⟩)).trans
    (ObjectProperty.monotone_extensionProduct_right _
      (ObjectProperty.extClosure_mono fun _ ⟨k, d, hd, he⟩ ↦ ⟨⟨k, trivial⟩, d, hd, he⟩))).trans
    (htop.trans ((ObjectProperty.monotone_extensionProduct_left _
        (ObjectProperty.extClosure_mono fun _ ⟨k, d, hd, he⟩ ↦ ⟨k.1, d, hd, he⟩)).trans
      (ObjectProperty.monotone_extensionProduct_right _
        (ObjectProperty.extClosure_mono fun _ ⟨k, d, hd, he⟩ ↦ ⟨k.1, d, hd, he⟩))))

/-- Every object in the triangulated subcategory generated by `nabla` admits a truncation triangle
in `extensionProduct (exoticLE delta 0) (exoticGE nabla 1)`. -/
theorem IsDualQuasiExceptionalSet.exists_triangle_zero_one {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta)
    (hgen : ((ObjectProperty.ofObj nabla).shiftClosure ℤ).extClosure = ⊤) (A : C) :
    ∃ (X Y : C) (_ : exoticLE delta 0 X) (_ : exoticGE nabla 1 Y)
      (f : X ⟶ A) (g : A ⟶ Y) (w : Y ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g w ∈ distTriang C := by
  let S := (exoticLE delta 0).extensionProduct (exoticGE nabla 1)
  have : S.ContainsZero :=
    ⟨0, isZero_zero C, ObjectProperty.le_extensionProduct_left _ 0 (exoticLE delta 0).prop_zero⟩
  have : S.IsTriangulatedClosed₂ :=
    isTriangulatedClosed₂_extensionProduct h.extensionProduct_exoticGE_exoticLE_le
  have hgen_S := mem_of_nabla_shift_of_dual h (P := fun _ ↦ True) (fun _ _ ↦ trivial) (S := S)
    (fun k _ _ hd ↦ ObjectProperty.le_extensionProduct_left _ _
      (prop_exoticLE_shift delta k (by omega)))
    (fun k _ _ hd ↦ ObjectProperty.le_extensionProduct_right _ _
      (prop_exoticGE_shift nabla k hd))
  have htop_S : ((ObjectProperty.ofObj nabla).shiftClosure ℤ).extClosure ≤ S :=
    ObjectProperty.extClosure_le_iff.2 fun _ ⟨_, d, e, hY⟩ ↦ by
      obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff _ _).1 hY
      exact S.prop_of_iso e.symm (hgen_S i trivial d)
  obtain ⟨X, Y, f, g, w, hT, hX, hY⟩ := htop_S A (hgen.symm ▸ trivial)
  exact ⟨X, Y, hX, hY, f, g, w, hT⟩

/-- **Bezrukavnikov's exotic `t`-structure** associated to a generating dualizable quasi-exceptional
set `(nabla, delta)` indexed by a well-founded linear order `I` in a triangulated category `C`. -/
noncomputable def exoticTStructure {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta)
    (hgen : ((ObjectProperty.ofObj nabla).shiftClosure ℤ).extClosure = ⊤) : TStructure C where
  le := exoticLE delta
  ge := exoticGE nabla
  le_shift _ a n' hadd X hX := by
    have hs := exoticLE_shift delta n' a; rw [hadd] at hs
    exact (show (exoticLE delta n').shift a X by rwa [hs])
  ge_shift _ a n' hadd X hX := by
    have hs := exoticGE_shift nabla n' a; rw [hadd] at hs
    exact (show (exoticGE nabla n').shift a X by rwa [hs])
  zero' _ _ f hX hY := h.exoticLE_exoticGE_hom_eq_zero hX hY f
  le_zero_le := exoticLE_zero_le_one delta
  ge_one_le := exoticGE_one_le_zero nabla
  exists_triangle_zero_one := h.exists_triangle_zero_one hgen

/-- The `n`-th aisle of `exoticTStructure h hgen` is `exoticLE delta n`. -/
@[simp, grind =] theorem exoticTStructure_le {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta)
    (hgen : ((ObjectProperty.ofObj nabla).shiftClosure ℤ).extClosure = ⊤) (n : ℤ) :
    (exoticTStructure h hgen).le n = exoticLE delta n := rfl

/-- The `n`-th coaisle of `exoticTStructure h hgen` is `exoticGE nabla n`. -/
@[simp, grind =] theorem exoticTStructure_ge {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta)
    (hgen : ((ObjectProperty.ofObj nabla).shiftClosure ℤ).extClosure = ⊤) (n : ℤ) :
    (exoticTStructure h hgen).ge n = exoticGE nabla n := rfl

/-- Every `nabla i` lies in the `≥ 0` coaisle of `exoticTStructure h hgen`. -/
@[simp] theorem exoticTStructure_isGE_nabla {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta)
    (hgen : ((ObjectProperty.ofObj nabla).shiftClosure ℤ).extClosure = ⊤) (i : I) :
    (exoticTStructure h hgen).IsGE (nabla i) 0 := ⟨prop_exoticGE_zero nabla i⟩

/-- Every `delta i` lies in the `≤ 0` aisle of `exoticTStructure h hgen`. -/
@[simp] theorem exoticTStructure_isLE_delta {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta)
    (hgen : ((ObjectProperty.ofObj nabla).shiftClosure ℤ).extClosure = ⊤) (i : I) :
    (exoticTStructure h hgen).IsLE (delta i) 0 := ⟨prop_exoticLE_zero delta i⟩

/-- **Uniqueness of Bezrukavnikov's exotic `t`-structure**: any `t`-structure `t` on `C` with
`t.IsGE (nabla i) 0` and `t.IsLE (delta i) 0` for all `i : I` equals `exoticTStructure h hgen`. -/
theorem exoticTStructure_unique {nabla delta : I → C}
    (h : IsDualQuasiExceptionalSet nabla delta)
    (hgen : ((ObjectProperty.ofObj nabla).shiftClosure ℤ).extClosure = ⊤)
    (t : TStructure C) (hnabla : ∀ i : I, t.IsGE (nabla i) 0)
    (hdelta : ∀ i : I, t.IsLE (delta i) 0) : t = exoticTStructure h hgen := by
  symm
  refine tStructure_eq_of_le_of_ge (fun n ↦ ?_) (fun n ↦ ?_)
  · refine ObjectProperty.extClosure_le_tStructure_le t n fun _ ⟨i, d, hd, ⟨e⟩⟩ ↦ ?_
    have := hdelta i; have := t.isLE_shift (delta i) 0 d (-d) (by omega)
    have := t.isLE_of_le ((delta i)⟦d⟧) (-d) n (by omega)
    exact (t.isLE_of_iso e.symm n).le
  · refine ObjectProperty.extClosure_le_tStructure_ge t n fun _ ⟨i, d, hd, ⟨e⟩⟩ ↦ ?_
    have := hnabla i; have := t.isGE_shift (nabla i) 0 d (-d) (by omega)
    have := t.isGE_of_ge ((nabla i)⟦d⟧) n (-d) (by omega)
    exact (t.isGE_of_iso e.symm n).ge

/-- **Exotic `t`-exactness criterion**: a shift-commuting triangulated functor `F : C ⥤ D` into a
pretriangulated category with `t`-structure `tD` is `t`-exact from `exoticTStructure h hgen` to `tD`
whenever `F` sends every `delta i` into `tD.le 0` and every `nabla i` into `tD.ge 0`. -/
theorem tExact_of_exoticGenerators {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {nabla delta : I → C} (h : IsDualQuasiExceptionalSet nabla delta)
    (hgen : ((ObjectProperty.ofObj nabla).shiftClosure ℤ).extClosure = ⊤)
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (tD : TStructure D)
    (hdelta : ∀ i : I, tD.IsLE (F.obj (delta i)) 0)
    (hnabla : ∀ i : I, tD.IsGE (F.obj (nabla i)) 0) :
    F.TExact (exoticTStructure h hgen) tD := by
  refine ⟨Functor.RightTExact.mk F _ tD fun X hX ↦ ⟨?_⟩,
    Functor.LeftTExact.mk F _ tD fun X hX ↦ ⟨?_⟩⟩
  · have hle : exoticLE delta 0 ≤ (tD.le 0).inverseImage F := by
      rw [← ObjectProperty.extClosure_eq_self (tD.le 0)]
      refine ObjectProperty.extClosure_le_inverseImage F fun _ ⟨i, d, hd, ⟨e⟩⟩ ↦ ?_
      have := hdelta i; have := tD.isLE_shift (F.obj (delta i)) 0 d (-d) (by omega)
      have : tD.IsLE ((F ⋙ shiftFunctor D d).obj (delta i)) 0 :=
        tD.isLE_of_le ((F.obj (delta i))⟦d⟧) (-d) 0 (by omega)
      exact (tD.isLE_of_iso ((F.mapIso e).trans ((F.commShiftIso d).app (delta i))).symm 0).le
    exact hle X hX.le
  · have hge : exoticGE nabla 0 ≤ (tD.ge 0).inverseImage F := by
      rw [← ObjectProperty.extClosure_eq_self (tD.ge 0)]
      refine ObjectProperty.extClosure_le_inverseImage F fun _ ⟨i, d, hd, ⟨e⟩⟩ ↦ ?_
      have := hnabla i; have := tD.isGE_shift (F.obj (nabla i)) 0 d (-d) (by omega)
      have : tD.IsGE ((F ⋙ shiftFunctor D d).obj (nabla i)) 0 :=
        tD.isGE_of_ge ((F.obj (nabla i))⟦d⟧) 0 (-d) (by omega)
      exact (tD.isGE_of_iso ((F.mapIso e).trans ((F.commShiftIso d).app (nabla i))).symm 0).ge
    exact hge X hX.ge

end ExoticExistence
end ExoticTStructure

/-! ### 4. Domain-authentic `[Nontrivial]` witnesses -/

section HomotopyWitnesses

private lemma bijective_toSpanSingleton_id_ratSingleZero :
    let E₀ := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    Function.Bijective (LinearMap.toSpanSingleton ℚ (E₀ ⟶ E₀) (𝟙 E₀)) :=
  ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0
    ).bijective_toSpanSingleton_id_obj_iff_of_bijective ℚ
      ⟨HomotopyCategory.singleFunctor_map_injective 0,
        HomotopyCategory.singleFunctor_map_surjective 0⟩).2
    (ModuleCat.bijective_toSpanSingleton_id_self ℚ)

private lemma not_isZero_ratSingleZero :
    ¬ IsZero ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) :=
  not_isZero_of_injective_toSpanSingleton_id bijective_toSpanSingleton_id_ratSingleZero.injective

/-- Positive `[Nontrivial]` witness: in `HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)`,
the singleton `ℚ[0]` is a dualizable `ℚ`-exceptional set with itself as dual. -/
theorem isDualizableExceptionalSet_ratSingleZero :
    let H := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    let E₀ : H := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let nabla : Fin 1 → H := fun _ ↦ E₀
    IsExceptionalSet ℚ nabla ∧ IsDualQuasiExceptionalSet nabla nabla ∧
      IsDualizableQuasiExceptionalSet nabla := by
  intro H E₀ nabla
  have hExc : IsExceptionalSet ℚ nabla := (isExceptionalSet_iff_hom_vanishing ℚ nabla).2
    ⟨fun i j hij ↦ by omega, fun _ n hn f ↦
      HomotopyCategory.isPretilting_singleFunctor_obj (ModuleCat.of ℚ ℚ) 0 n (by omega) f,
      fun _ ↦ bijective_toSpanSingleton_id_ratSingleZero⟩
  have hDual : IsDualQuasiExceptionalSet nabla nabla :=
    ⟨hExc.1, fun i j hji ↦ by omega, fun i ↦
      ⟨contractibleTriangle (nabla i), contractible_distinguished (nabla i), rfl, rfl,
        (belowSubcat nabla i).prop_zero⟩⟩
  exact ⟨hExc, hDual, ⟨nabla, hDual⟩⟩

/-- Negative `[Nontrivial]` witness: `ℚ[0] ⊞ ℚ[0]` fails `IsQuasiExceptionalSet` because
`biprod.fst ≫ biprod.inl` is nonzero yet not an isomorphism. -/
theorem not_isQuasiExceptionalSet_ratBiprod :
    let H := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    let E₀ : H := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let X : H := E₀ ⊞ E₀
    ¬ IsZero X ∧ ¬ IsQuasiExceptionalSet (fun _ : Fin 1 ↦ X) := by
  intro H E₀ X
  have hX0 : ¬ IsZero X := fun hZ ↦ not_isZero_ratSingleZero <| (IsZero.iff_id_eq_zero E₀).2 <| by
    simpa [X] using congrArg (fun g ↦ biprod.inl ≫ g ≫ biprod.fst) ((IsZero.iff_id_eq_zero X).1 hZ)
  refine ⟨hX0, fun hQE ↦ ?_⟩
  let f : X ⟶ X := biprod.fst ≫ biprod.inl
  have hf_ne : f ≠ 0 := fun hf0 ↦ not_isZero_ratSingleZero <| (IsZero.iff_id_eq_zero E₀).2 <| by
    simpa [f] using congrArg (fun g ↦ biprod.inl ≫ g ≫ biprod.fst) hf0
  have : IsIso f := (hQE.2.2 0).2 f hf_ne
  have hinr0 : (biprod.inr : E₀ ⟶ X) = 0 :=
    (Preadditive.IsIso.comp_right_eq_zero _ f).1 (by simp [f])
  exact not_isZero_ratSingleZero <| (IsZero.iff_id_eq_zero E₀).2 <| by
    simpa using congrArg (· ≫ biprod.snd) hinr0

/-- Negative `[Nontrivial]` witness: `ℚ[0] ⊞ ℚ[0]⟦1⟧` fails `IsQuasiExceptionalSet` because it
admits a nonzero morphism of degree `-1`. -/
theorem not_isQuasiExceptionalSet_ratBiprodShift :
    let H := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    let E₀ : H := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let X : H := E₀ ⊞ (E₀⟦(1 : ℤ)⟧)
    ¬ IsZero X ∧ ¬ IsQuasiExceptionalSet (fun _ : Fin 1 ↦ X) := by
  intro H E₀ X
  have hX0 : ¬ IsZero X := fun hZ ↦ not_isZero_ratSingleZero <| (IsZero.iff_id_eq_zero E₀).2 <| by
    simpa [X] using congrArg (fun g ↦ biprod.inl ≫ g ≫ biprod.fst) ((IsZero.iff_id_eq_zero X).1 hZ)
  refine ⟨hX0, fun hQE ↦ ?_⟩
  let e : E₀ ≅ (E₀⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ := (shiftEquiv H (1 : ℤ)).unitIso.app E₀
  let f : X ⟶ X⟦(-1 : ℤ)⟧ := biprod.fst ≫ e.hom ≫ (shiftFunctor H (-1 : ℤ)).map biprod.inr
  have hf0 : f = 0 := hQE.2.1 0 (-1) (by omega) f
  have h1 : e.hom ≫ (shiftFunctor H (-1 : ℤ)).map
      ((biprod.inr : E₀⟦(1 : ℤ)⟧ ⟶ X) ≫ biprod.snd) ≫ e.inv = 0 := by
    have hcomp := congrArg
      (fun g ↦ biprod.inl ≫ g ≫ (shiftFunctor H (-1 : ℤ)).map biprod.snd ≫ e.inv) hf0
    simp only [f, Category.assoc, biprod.inl_fst_assoc, comp_zero, zero_comp] at hcomp
    rwa [Functor.map_comp, Category.assoc]
  rw [biprod.inr_snd, Functor.map_id, Category.id_comp, e.hom_inv_id] at h1
  exact not_isZero_ratSingleZero ((IsZero.iff_id_eq_zero E₀).2 h1)

/-- Positive `[Nontrivial]` exotic `t`-structure witness: on the triangulated subcategory `P`
generated by `ℚ[0]`, the singleton `ℚ[0]` is a generating dualizable exceptional set. -/
theorem exoticTStructure_ratSingleZeroFullSubcategory :
    let H := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    let E₀ : H := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let P : ObjectProperty H := ((ObjectProperty.singleton E₀).shiftClosure ℤ).extClosure
    let X₀ : P.FullSubcategory := ⟨E₀, ObjectProperty.le_extClosure _ _
      (ObjectProperty.le_shiftClosure _ _ ((ObjectProperty.singleton_iff _ _).2 rfl))⟩
    let nabla : Fin 1 → P.FullSubcategory := fun _ ↦ X₀
    Nontrivial P.FullSubcategory ∧ IsDualQuasiExceptionalSet nabla nabla ∧
      ((ObjectProperty.ofObj nabla).shiftClosure ℤ).extClosure = ⊤ := by
  intro H E₀ P X₀ nabla
  have hNontriv : Nontrivial P.FullSubcategory :=
    ⟨⟨⟨0, P.prop_zero⟩, X₀, fun h ↦ not_isZero_ratSingleZero <| by
      change IsZero E₀; rw [← show (0 : H) = E₀ from congrArg (·.obj) h]; exact isZero_zero _⟩⟩
  have hQE : IsQuasiExceptionalSet nabla := by
    refine ⟨fun i j hij ↦ by omega, fun _ n hn f ↦ P.ι.map_injective ?_,
      fun _ ↦ ⟨fun hZ ↦ not_isZero_ratSingleZero (P.ι.map_isZero hZ), fun f hf ↦ ?_⟩⟩
    · rw [Functor.map_zero]
      exact (Preadditive.IsIso.comp_right_eq_zero _ ((P.ι.commShiftIso n).app X₀).hom).1
        (HomotopyCategory.isPretilting_singleFunctor_obj (ModuleCat.of ℚ ℚ) 0 n (by omega) _)
    · have : IsIso (P.ι.map f) := (isDualizableExceptionalSet_ratSingleZero.1.1.2.2 0).2 _
        (fun h0 ↦ hf (P.ι.map_injective (by simpa using h0)))
      exact isIso_of_reflects_iso f P.ι
  have hDual : IsDualQuasiExceptionalSet nabla nabla :=
    ⟨hQE, fun i j hji ↦ by omega, fun i ↦
      ⟨contractibleTriangle (nabla i), contractible_distinguished (nabla i), rfl, rfl,
        (belowSubcat nabla i).prop_zero⟩⟩
  refine ⟨hNontriv, hDual, ?_⟩
  let S : ObjectProperty P.FullSubcategory :=
    ((ObjectProperty.ofObj nabla).shiftClosure ℤ).extClosure
  have hP_le : P ≤ S.map P.ι := by
    have : (S.map P.ι).ContainsZero := ⟨0, isZero_zero _, ⟨0, S.prop_zero, ⟨P.ι.mapZeroObject⟩⟩⟩
    have : (S.map P.ι).IsTriangulatedClosed₂ :=
      ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT ⟨A, hA, ⟨eA⟩⟩ ⟨B, hB, ⟨eB⟩⟩ ↦ by
        obtain ⟨h', hh'⟩ := P.ι.map_surjective
          (eB.hom ≫ T.mor₃ ≫ eA.inv⟦(1 : ℤ)⟧' ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app A)
        obtain ⟨M, f₁, f₂, hTM⟩ := distinguished_cocone_triangle₂ h'
        have hcomm : (P.ι.mapTriangle.obj (Triangle.mk f₁ f₂ h')).mor₃ ≫ eA.hom⟦(1 : ℤ)⟧' =
            eB.hom ≫ T.mor₃ := by
          change (P.ι.map h' ≫ (P.ι.commShiftIso (1 : ℤ)).hom.app A) ≫ eA.hom⟦(1 : ℤ)⟧' = _
          rw [hh', Category.assoc, Category.assoc, Category.assoc, Category.assoc,
            Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
            Category.comp_id]
        exact ⟨M, S.ext_of_isTriangulatedClosed₂ _ hTM hA hB, ⟨Triangle.π₂.mapIso
          (isoTriangleOfIso₁₃ _ _ (P.ι.map_distinguished _ hTM) hT eA eB hcomm)⟩⟩
    refine ObjectProperty.extClosure_le_iff.2 fun _ ⟨_, d, e, hZ⟩ ↦ ?_
    rw [ObjectProperty.singleton_iff] at hZ; subst hZ
    exact ⟨X₀⟦d⟧, S.le_shift d X₀ (ObjectProperty.le_extClosure _ _
      (ObjectProperty.le_shiftClosure _ _ (ObjectProperty.ofObj_apply nabla 0))),
      ⟨((P.ι.commShiftIso d).app X₀).trans e.symm⟩⟩
  rw [eq_top_iff]; intro Y _
  obtain ⟨_, hW, ⟨e⟩⟩ := hP_le Y.obj Y.property
  exact S.prop_of_iso (P.fullyFaithfulι.preimageIso e) hW

end HomotopyWitnesses

end CategoryTheory.Triangulated
