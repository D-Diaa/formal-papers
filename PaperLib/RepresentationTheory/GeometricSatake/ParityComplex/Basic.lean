module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Cohomological Parity Concentration in `ℤ`-Shifted Categories

This module develops cohomological parity concentration in arbitrary `ℤ`-shifted categories equipped
with a degree-`0` cohomology functor `H0 : D ⥤ A`: parity-`p`, even, and odd concentration, shift
laws, isomorphism/retract/zero/binary-biproduct closure, and vanishing of induced cohomology maps
between opposite parities.

## Main declarations

- `CategoryTheory.IsCohomologyParity`, `CategoryTheory.IsCohomologyEven`,
  `CategoryTheory.IsCohomologyOdd`: parity-`p`, even, and odd cohomological concentration of an
  object in a `ℤ`-shifted category relative to a degree-`0` functor `H0 : D ⥤ A`.
- `CategoryTheory.isCohomologyParity_shift_iff`, `CategoryTheory.isCohomologyParity_biprod_iff`,
  `CategoryTheory.IsCohomologyParity.map_shift_eq_zero`: shift laws, zero/isomorphism/retract and
  binary biproduct closure, and vanishing of induced cohomology maps between opposite parities.
-/

@[expose] public section

open scoped ZeroObject

private lemma zmod2_add_self_cancel (x y : ZMod 2) : x + y + y = x :=
  match x, y with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl

private lemma zmod2_ne_add_one (p : ZMod 2) : p ≠ p + 1 :=
  match p with | 0 => by decide | 1 => by decide

private lemma zmod2_intCast_two_mul (k : ℤ) : ((2 * k : ℤ) : ZMod 2) = 0 := by
  push_cast; exact zero_mul _

private lemma zmod2_intCast_two_mul_add_one (k : ℤ) : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
  rw [Int.cast_add, zmod2_intCast_two_mul, zero_add, Int.cast_one]

private lemma zmod2_intCast_neg_one : ((-1 : ℤ) : ZMod 2) = 1 := by
  rw [Int.cast_neg, Int.cast_one]; rfl

namespace CategoryTheory

private lemma isZero_of_retract {A : Type*} [Category* A] {U V : A}
    (r : Retract U V) (hV : Limits.IsZero V) : Limits.IsZero U where
  unique_to Z :=
    ⟨{ default := r.i ≫ hV.to_ Z
       uniq := fun f ↦ by
         rw [← Category.id_comp f, ← r.retract, Category.assoc,
           hV.eq_of_src (r.r ≫ f) (hV.to_ Z)] }⟩
  unique_from Z :=
    ⟨{ default := hV.from_ Z ≫ r.r
       uniq := fun f ↦ by
         rw [← Category.comp_id f, ← r.retract, ← Category.assoc,
           hV.eq_of_tgt (f ≫ r.i) (hV.from_ Z)] }⟩

section CohomologyParityDefs

variable {D : Type*} [Category* D] [HasShift D ℤ] {A : Type*} [Category* A]

/-- An object `X` in a `ℤ`-shifted category `D` is cohomologically concentrated in parity
`p : ZMod 2` relative to `H0 : D ⥤ A` if `H0.obj (X⟦n⟧)` is zero whenever `(n : ZMod 2) ≠ p`. -/
def IsCohomologyParity (H0 : D ⥤ A) (p : ZMod 2) (X : D) : Prop :=
  ∀ (n : ℤ), (n : ZMod 2) ≠ p → Limits.IsZero (H0.obj (X⟦n⟧))

/-- Definitional unfolding of `IsCohomologyParity`. -/
lemma isCohomologyParity_def (H0 : D ⥤ A) (p : ZMod 2) (X : D) :
    IsCohomologyParity H0 p X = (∀ (n : ℤ), (n : ZMod 2) ≠ p → Limits.IsZero (H0.obj (X⟦n⟧))) :=
  rfl

/-- Pointwise characterization of `IsCohomologyParity H0 p X` as vanishing of `H0.obj (X⟦n⟧)` in
all degrees `n` with `(n : ZMod 2) ≠ p`. -/
@[simp, grind =]
lemma isCohomologyParity_iff (H0 : D ⥤ A) (p : ZMod 2) (X : D) :
    IsCohomologyParity H0 p X ↔ ∀ (n : ℤ), (n : ZMod 2) ≠ p → Limits.IsZero (H0.obj (X⟦n⟧)) :=
  Iff.rfl

/-- An object `X : D` is cohomologically even relative to `H0` if `IsCohomologyParity H0 0 X`. -/
def IsCohomologyEven (H0 : D ⥤ A) (X : D) : Prop := IsCohomologyParity H0 0 X

/-- Definitional unfolding of `IsCohomologyEven`. -/
lemma isCohomologyEven_def (H0 : D ⥤ A) (X : D) :
    IsCohomologyEven H0 X = IsCohomologyParity H0 0 X := rfl

/-- Characterization of `IsCohomologyEven H0 X` as `IsCohomologyParity H0 0 X`. -/
@[simp, grind =]
lemma isCohomologyEven_iff (H0 : D ⥤ A) (X : D) :
    IsCohomologyEven H0 X ↔ IsCohomologyParity H0 0 X := Iff.rfl

/-- An object `X : D` is cohomologically odd relative to `H0` if `IsCohomologyParity H0 1 X`. -/
def IsCohomologyOdd (H0 : D ⥤ A) (X : D) : Prop := IsCohomologyParity H0 1 X

/-- Definitional unfolding of `IsCohomologyOdd`. -/
lemma isCohomologyOdd_def (H0 : D ⥤ A) (X : D) :
    IsCohomologyOdd H0 X = IsCohomologyParity H0 1 X := rfl

/-- Characterization of `IsCohomologyOdd H0 X` as `IsCohomologyParity H0 1 X`. -/
@[simp, grind =]
lemma isCohomologyOdd_iff (H0 : D ⥤ A) (X : D) :
    IsCohomologyOdd H0 X ↔ IsCohomologyParity H0 1 X := Iff.rfl

/-- Cohomological parity-`p` concentration transports along an isomorphism `X ≅ Y`. -/
lemma IsCohomologyParity.of_iso {H0 : D ⥤ A} {p : ZMod 2} {X Y : D}
    (hX : IsCohomologyParity H0 p X) (e : X ≅ Y) : IsCohomologyParity H0 p Y :=
  fun n hn ↦ (hX n hn).of_iso (H0.mapIso ((shiftFunctor D n).mapIso e.symm))

/-- Isomorphic objects in `D` have the same cohomological parity concentration. -/
lemma isCohomologyParity_congr (H0 : D ⥤ A) (p : ZMod 2) {X Y : D} (e : X ≅ Y) :
    IsCohomologyParity H0 p X ↔ IsCohomologyParity H0 p Y :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Cohomological parity-`p` concentration is closed under categorical retracts. -/
lemma IsCohomologyParity.of_retract {H0 : D ⥤ A} {p : ZMod 2} {X Y : D}
    (hY : IsCohomologyParity H0 p Y) (r : Retract X Y) : IsCohomologyParity H0 p X :=
  fun n hn ↦ isZero_of_retract ((r.map (shiftFunctor D n)).map H0) (hY n hn)

/-- Shifting `X` by `d : ℤ` has parity `p` iff `X` has parity `p + (d : ZMod 2)`. -/
theorem isCohomologyParity_shift_iff (H0 : D ⥤ A) (p : ZMod 2) (X : D) (d : ℤ) :
    IsCohomologyParity H0 p (X⟦d⟧) ↔ IsCohomologyParity H0 (p + (d : ZMod 2)) X := by
  refine ⟨fun h m hm ↦ ?_, fun h n hn ↦ ?_⟩
  · have hm' : ((m - d : ℤ) : ZMod 2) ≠ p := by
      rw [Int.cast_sub]; exact fun heq ↦ hm (sub_eq_iff_eq_add.mp heq)
    exact (h (m - d) hm').of_iso
      (H0.mapIso ((shiftFunctorAdd' D d (m - d) m (add_sub_cancel d m)).app X))
  · have hn' : ((d + n : ℤ) : ZMod 2) ≠ p + (d : ZMod 2) := by
      rw [Int.cast_add, add_comm]; exact fun heq ↦ hn (add_right_cancel heq)
    exact (h (d + n) hn').of_iso (H0.mapIso (((shiftFunctorAdd D d n).app X).symm))

/-- Even shifts `X⟦2 * k⟧` preserve cohomological parity-`p` concentration. -/
theorem isCohomologyParity_shift_two_mul_iff (H0 : D ⥤ A) (p : ZMod 2) (X : D) (k : ℤ) :
    IsCohomologyParity H0 p (X⟦2 * k⟧) ↔ IsCohomologyParity H0 p X := by
  rw [isCohomologyParity_shift_iff, zmod2_intCast_two_mul, add_zero]

/-- Shifting a parity-`p` object by `2 * k` preserves parity `p`. -/
lemma IsCohomologyParity.shift_two_mul {H0 : D ⥤ A} {p : ZMod 2} {X : D}
    (hX : IsCohomologyParity H0 p X) (k : ℤ) : IsCohomologyParity H0 p (X⟦2 * k⟧) :=
  (isCohomologyParity_shift_two_mul_iff H0 p X k).mpr hX

/-- Odd shifts `X⟦2 * k + 1⟧` shift cohomological parity by `1 : ZMod 2`. -/
theorem isCohomologyParity_shift_two_mul_add_one_iff (H0 : D ⥤ A) (p : ZMod 2) (X : D) (k : ℤ) :
    IsCohomologyParity H0 p (X⟦2 * k + 1⟧) ↔ IsCohomologyParity H0 (p + 1) X := by
  rw [isCohomologyParity_shift_iff, zmod2_intCast_two_mul_add_one]

/-- An odd shift `X⟦2 * k + 1⟧` is cohomologically even iff `X` is cohomologically odd. -/
theorem isCohomologyEven_shift_two_mul_add_one_iff (H0 : D ⥤ A) (X : D) (k : ℤ) :
    IsCohomologyEven H0 (X⟦2 * k + 1⟧) ↔ IsCohomologyOdd H0 X := by
  rw [isCohomologyEven_iff, isCohomologyParity_shift_two_mul_add_one_iff, zero_add,
    isCohomologyOdd_iff]

/-- An odd shift `X⟦2 * k + 1⟧` is cohomologically odd iff `X` is cohomologically even. -/
theorem isCohomologyOdd_shift_two_mul_add_one_iff (H0 : D ⥤ A) (X : D) (k : ℤ) :
    IsCohomologyOdd H0 (X⟦2 * k + 1⟧) ↔ IsCohomologyEven H0 X := by
  rw [isCohomologyOdd_iff, isCohomologyParity_shift_two_mul_add_one_iff, isCohomologyEven_iff]; rfl

/-- Shifting by `1 : ℤ` shifts cohomological parity by `1 : ZMod 2`. -/
theorem isCohomologyParity_shift_one_iff (H0 : D ⥤ A) (p : ZMod 2) (X : D) :
    IsCohomologyParity H0 p (X⟦(1 : ℤ)⟧) ↔ IsCohomologyParity H0 (p + 1) X := by
  rw [isCohomologyParity_shift_iff, Int.cast_one]

/-- Shifting a parity-`p` object by `1 : ℤ` yields a parity-`(p + 1)` object. -/
lemma IsCohomologyParity.shift_one {H0 : D ⥤ A} {p : ZMod 2} {X : D}
    (hX : IsCohomologyParity H0 p X) : IsCohomologyParity H0 (p + 1) (X⟦(1 : ℤ)⟧) := by
  rw [isCohomologyParity_shift_one_iff, zmod2_add_self_cancel]; exact hX

/-- `X⟦1⟧` is cohomologically even if and only if `X` is cohomologically odd. -/
theorem isCohomologyEven_shift_one_iff (H0 : D ⥤ A) (X : D) :
    IsCohomologyEven H0 (X⟦(1 : ℤ)⟧) ↔ IsCohomologyOdd H0 X := by
  rw [isCohomologyEven_iff, isCohomologyParity_shift_one_iff, zero_add, isCohomologyOdd_iff]

/-- `X⟦1⟧` is cohomologically odd if and only if `X` is cohomologically even. -/
theorem isCohomologyOdd_shift_one_iff (H0 : D ⥤ A) (X : D) :
    IsCohomologyOdd H0 (X⟦(1 : ℤ)⟧) ↔ IsCohomologyEven H0 X := by
  rw [isCohomologyOdd_iff, isCohomologyParity_shift_one_iff, isCohomologyEven_iff]; rfl

/-- Shifting a cohomologically even object by `1 : ℤ` yields a cohomologically odd object. -/
lemma IsCohomologyEven.shift_one {H0 : D ⥤ A} {X : D} (hX : IsCohomologyEven H0 X) :
    IsCohomologyOdd H0 (X⟦(1 : ℤ)⟧) := (isCohomologyOdd_shift_one_iff H0 X).mpr hX

/-- Shifting a cohomologically odd object by `1 : ℤ` yields a cohomologically even object. -/
lemma IsCohomologyOdd.shift_one {H0 : D ⥤ A} {X : D} (hX : IsCohomologyOdd H0 X) :
    IsCohomologyEven H0 (X⟦(1 : ℤ)⟧) := (isCohomologyEven_shift_one_iff H0 X).mpr hX

/-- Shifting by `-1 : ℤ` shifts cohomological parity by `1 : ZMod 2`. -/
theorem isCohomologyParity_shift_neg_one_iff (H0 : D ⥤ A) (p : ZMod 2) (X : D) :
    IsCohomologyParity H0 p (X⟦(-1 : ℤ)⟧) ↔ IsCohomologyParity H0 (p + 1) X := by
  rw [isCohomologyParity_shift_iff, zmod2_intCast_neg_one]

/-- Shifting a parity-`p` object by `-1 : ℤ` yields a parity-`(p + 1)` object. -/
lemma IsCohomologyParity.shift_neg_one {H0 : D ⥤ A} {p : ZMod 2} {X : D}
    (hX : IsCohomologyParity H0 p X) : IsCohomologyParity H0 (p + 1) (X⟦(-1 : ℤ)⟧) := by
  rw [isCohomologyParity_shift_neg_one_iff, zmod2_add_self_cancel]; exact hX

/-- `X⟦-1⟧` is cohomologically even if and only if `X` is cohomologically odd. -/
theorem isCohomologyEven_shift_neg_one_iff (H0 : D ⥤ A) (X : D) :
    IsCohomologyEven H0 (X⟦(-1 : ℤ)⟧) ↔ IsCohomologyOdd H0 X := by
  rw [isCohomologyEven_iff, isCohomologyParity_shift_neg_one_iff, zero_add, isCohomologyOdd_iff]

/-- `X⟦-1⟧` is cohomologically odd if and only if `X` is cohomologically even. -/
theorem isCohomologyOdd_shift_neg_one_iff (H0 : D ⥤ A) (X : D) :
    IsCohomologyOdd H0 (X⟦(-1 : ℤ)⟧) ↔ IsCohomologyEven H0 X := by
  rw [isCohomologyOdd_iff, isCohomologyParity_shift_neg_one_iff, isCohomologyEven_iff]; rfl

/-- Shifting a cohomologically even object by `-1 : ℤ` yields a cohomologically odd object. -/
lemma IsCohomologyEven.shift_neg_one {H0 : D ⥤ A} {X : D} (hX : IsCohomologyEven H0 X) :
    IsCohomologyOdd H0 (X⟦(-1 : ℤ)⟧) := (isCohomologyOdd_shift_neg_one_iff H0 X).mpr hX

/-- Shifting a cohomologically odd object by `-1 : ℤ` yields a cohomologically even object. -/
lemma IsCohomologyOdd.shift_neg_one {H0 : D ⥤ A} {X : D} (hX : IsCohomologyOdd H0 X) :
    IsCohomologyEven H0 (X⟦(-1 : ℤ)⟧) := (isCohomologyEven_shift_neg_one_iff H0 X).mpr hX

end CohomologyParityDefs

section CohomologyParityOppositeVanishing

variable {D : Type*} [Category* D] [HasShift D ℤ]
  {A : Type*} [Category* A] [Limits.HasZeroMorphisms A]

/-- Every morphism `f : X ⟶ Y` between an object `X` concentrated in parity `p` and an object `Y`
concentrated in opposite parity `p + 1` induces `H0.map (f⟦n⟧') = 0` in every degree `n : ℤ`. -/
theorem IsCohomologyParity.map_shift_eq_zero {H0 : D ⥤ A} {p : ZMod 2} {X Y : D}
    (hX : IsCohomologyParity H0 p X) (hY : IsCohomologyParity H0 (p + 1) Y)
    (f : X ⟶ Y) (n : ℤ) : H0.map (f⟦n⟧') = 0 := by
  by_cases hn : (n : ZMod 2) = p
  · exact (hY n (hn ▸ zmod2_ne_add_one p)).eq_of_tgt _ 0
  · exact (hX n hn).eq_of_src _ 0

end CohomologyParityOppositeVanishing

section CohomologyParityAdditive

variable {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  {A : Type*} [Category* A] [Preadditive A] {H0 : D ⥤ A} [H0.Additive]

/-- Every zero object of `D` is cohomologically concentrated in parity `p` for every `p`. -/
lemma IsCohomologyParity.of_isZero (H0 : D ⥤ A) [H0.Additive] (p : ZMod 2) {X : D}
    (hX : Limits.IsZero X) : IsCohomologyParity H0 p X :=
  fun n _ ↦ H0.map_isZero ((shiftFunctor D n).map_isZero hX)

variable [Limits.HasZeroObject D] in
/-- The zero object `0 : D` is cohomologically concentrated in parity `p` for every `p`. -/
theorem isCohomologyParity_zero (H0 : D ⥤ A) [H0.Additive] (p : ZMod 2) :
    IsCohomologyParity H0 p (0 : D) :=
  IsCohomologyParity.of_isZero H0 p (Limits.isZero_zero D)

/-- A binary biproduct `X ⊞ Y` in `D` is cohomologically concentrated in parity `p` if and only if
both `X` and `Y` are concentrated in parity `p`. -/
theorem isCohomologyParity_biprod_iff (H0 : D ⥤ A) [H0.Additive] (p : ZMod 2) (X Y : D)
    [Limits.HasBinaryBiproduct X Y] :
    IsCohomologyParity H0 p (X ⊞ Y) ↔ IsCohomologyParity H0 p X ∧ IsCohomologyParity H0 p Y := by
  refine ⟨fun h ↦ ⟨h.of_retract (Limits.BinaryBiproduct.bicone X Y).retract_left,
      h.of_retract (Limits.BinaryBiproduct.bicone X Y).retract_right⟩, ?_⟩
  rintro ⟨hX, hY⟩ n hn
  let G : D ⥤ A := shiftFunctor D n ⋙ H0
  have : Limits.PreservesBinaryBiproduct X Y G :=
    Limits.preservesBinaryBiproduct_of_preservesBiproduct G X Y
  exact (G.mapBiprod X Y).isZero_iff.mpr ((Limits.biprod_isZero_iff _ _).mpr ⟨hX n hn, hY n hn⟩)

/-- Binary biproduct closure of `IsCohomologyParity`. -/
lemma IsCohomologyParity.biprod {p : ZMod 2} {X Y : D} [Limits.HasBinaryBiproduct X Y]
    (hX : IsCohomologyParity H0 p X) (hY : IsCohomologyParity H0 p Y) :
    IsCohomologyParity H0 p (X ⊞ Y) :=
  (isCohomologyParity_biprod_iff H0 p X Y).mpr ⟨hX, hY⟩

end CohomologyParityAdditive

end CategoryTheory
