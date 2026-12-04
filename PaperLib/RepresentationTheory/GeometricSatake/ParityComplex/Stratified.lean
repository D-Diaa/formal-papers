module

public import PaperLib.RepresentationTheory.GeometricSatake.ParityComplex.Basic
public import PaperLib.RepresentationTheory.GeometricSatake.ParityComplex.Cochain

/-!
# Juteau--Mautner--Williamson Stratified Parity Complexes

This module formalizes Juteau--Mautner--Williamson stratified parity complexes relative to a
stratification index set `W`, restriction functors `starRes shriekRes : W → C ⥤ D`, a degree-`0`
cohomology functor `H0 : D ⥤ A`, and a pariversity function `dagger : W → ZMod 2`. It establishes
isomorphism and retract stability, arbitrary-shift invariance, zero and finite biproduct closure,
Verdier duality stability, and concrete non-vacuity and separation witnesses over division rings.

## Main declarations

- `CategoryTheory.IsStarParity`, `CategoryTheory.IsShriekParity`, `CategoryTheory.IsStarOdd`,
  `CategoryTheory.IsShriekOdd`, `CategoryTheory.IsEvenComplex`, `CategoryTheory.IsOddComplex`,
  `CategoryTheory.IsParityComplex`: Juteau--Mautner--Williamson stratified parity predicates
  relative to strata `W`, restrictions `starRes shriekRes : W → C ⥤ D`, and pariversity
  `dagger : W → ZMod 2`.
- `CategoryTheory.isParityComplex_shift_iff`, `CategoryTheory.IsParityComplex.biprod`,
  `CategoryTheory.IsParityComplex.biproduct`, `CategoryTheory.isEvenComplex_verdierDual_iff`,
  `CategoryTheory.IsParityComplex.verdierDual`: arbitrary-shift invariance, biproduct and finite
  biproduct closure, and Verdier duality stability of stratified parity complexes.
- `CategoryTheory.exists_stratified_parity_witnesses`: concrete non-vacuity and separation
  witnesses over any division ring `K` on `W = ZMod 2`.
-/

@[expose] public section

open scoped ZeroObject

private lemma zmod2_neg_eq_self (x : ZMod 2) : -x = x :=
  match x with | 0 => rfl | 1 => rfl

private lemma zmod2_add_self_cancel (x y : ZMod 2) : x + y + y = x :=
  match x, y with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl

private lemma zmod2_intCast_two_mul (k : ℤ) : ((2 * k : ℤ) : ZMod 2) = 0 := by
  push_cast; exact zero_mul _

private lemma zmod2_intCast_two_mul_add_one (k : ℤ) : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
  rw [Int.cast_add, zmod2_intCast_two_mul, zero_add, Int.cast_one]

namespace CategoryTheory

section StratifiedDefs

variable {C : Type*} [Category* C] {D : Type*} [Category* D] [HasShift D ℤ]
  {A : Type*} [Category* A] {W : Type*}

/-- An object `F : C` is `*`-`dagger`-even relative to `H0 : D ⥤ A`, `starRes : W → C ⥤ D`, and
pariversity `dagger : W → ZMod 2` if `(starRes μ).obj F` has parity `dagger μ` for every `μ`. -/
def IsStarParity (H0 : D ⥤ A) (starRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) : Prop :=
  ∀ μ : W, IsCohomologyParity H0 (dagger μ) ((starRes μ).obj F)

/-- Definitional unfolding of `IsStarParity`. -/
lemma isStarParity_def (H0 : D ⥤ A) (starRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    IsStarParity H0 starRes dagger F =
      (∀ μ : W, IsCohomologyParity H0 (dagger μ) ((starRes μ).obj F)) := rfl

/-- Stratumwise characterization of `IsStarParity`. -/
@[simp, grind =]
lemma isStarParity_iff (H0 : D ⥤ A) (starRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    IsStarParity H0 starRes dagger F ↔
      ∀ μ : W, IsCohomologyParity H0 (dagger μ) ((starRes μ).obj F) := Iff.rfl

/-- An object `F : C` is `!`-`dagger`-even relative to `H0 : D ⥤ A`, `shriekRes : W → C ⥤ D`, and
pariversity `dagger : W → ZMod 2` if `(shriekRes μ).obj F` has parity `dagger μ` for every `μ`. -/
def IsShriekParity (H0 : D ⥤ A) (shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) : Prop :=
  ∀ μ : W, IsCohomologyParity H0 (dagger μ) ((shriekRes μ).obj F)

/-- Definitional unfolding of `IsShriekParity`. -/
lemma isShriekParity_def (H0 : D ⥤ A) (shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    IsShriekParity H0 shriekRes dagger F =
      (∀ μ : W, IsCohomologyParity H0 (dagger μ) ((shriekRes μ).obj F)) := rfl

/-- Stratumwise characterization of `IsShriekParity`. -/
@[simp, grind =]
lemma isShriekParity_iff (H0 : D ⥤ A) (shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    IsShriekParity H0 shriekRes dagger F ↔
      ∀ μ : W, IsCohomologyParity H0 (dagger μ) ((shriekRes μ).obj F) := Iff.rfl

/-- An object `F : C` is `*`-`dagger`-odd if it is `*`-`(dagger + 1)`-even. -/
def IsStarOdd (H0 : D ⥤ A) (starRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) : Prop :=
  IsStarParity H0 starRes (fun μ ↦ dagger μ + 1) F

/-- Definitional unfolding of `IsStarOdd`. -/
lemma isStarOdd_def (H0 : D ⥤ A) (starRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    IsStarOdd H0 starRes dagger F = IsStarParity H0 starRes (fun μ ↦ dagger μ + 1) F := rfl

/-- Characterization of `IsStarOdd` as `IsStarParity` with pariversity shifted by `1`. -/
@[simp, grind =]
lemma isStarOdd_iff (H0 : D ⥤ A) (starRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    IsStarOdd H0 starRes dagger F ↔ IsStarParity H0 starRes (fun μ ↦ dagger μ + 1) F := Iff.rfl

/-- An object `F : C` is `!`-`dagger`-odd if it is `!`-`(dagger + 1)`-even. -/
def IsShriekOdd (H0 : D ⥤ A) (shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) : Prop :=
  IsShriekParity H0 shriekRes (fun μ ↦ dagger μ + 1) F

/-- Definitional unfolding of `IsShriekOdd`. -/
lemma isShriekOdd_def (H0 : D ⥤ A) (shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    IsShriekOdd H0 shriekRes dagger F = IsShriekParity H0 shriekRes (fun μ ↦ dagger μ + 1) F := rfl

/-- Characterization of `IsShriekOdd` as `IsShriekParity` with pariversity shifted by `1`. -/
@[simp, grind =]
lemma isShriekOdd_iff (H0 : D ⥤ A) (shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    IsShriekOdd H0 shriekRes dagger F ↔ IsShriekParity H0 shriekRes (fun μ ↦ dagger μ + 1) F :=
  Iff.rfl

/-- An object `F : C` is `dagger`-even if it is both `*`-`dagger`-even and `!`-`dagger`-even. -/
def IsEvenComplex (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    Prop :=
  IsStarParity H0 starRes dagger F ∧ IsShriekParity H0 shriekRes dagger F

/-- Definitional unfolding of `IsEvenComplex`. -/
lemma isEvenComplex_def (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2)
    (F : C) :
    IsEvenComplex H0 starRes shriekRes dagger F =
      (IsStarParity H0 starRes dagger F ∧ IsShriekParity H0 shriekRes dagger F) := rfl

/-- Characterization of `IsEvenComplex` as the conjunction of `IsStarParity` and
`IsShriekParity`. -/
@[simp, grind =]
lemma isEvenComplex_iff (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2)
    (F : C) :
    IsEvenComplex H0 starRes shriekRes dagger F ↔
      IsStarParity H0 starRes dagger F ∧ IsShriekParity H0 shriekRes dagger F := Iff.rfl

/-- An object `F : C` is `dagger`-odd if it is `(dagger + 1)`-even. -/
def IsOddComplex (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    Prop :=
  IsEvenComplex H0 starRes shriekRes (fun μ ↦ dagger μ + 1) F

/-- Definitional unfolding of `IsOddComplex`. -/
lemma isOddComplex_def (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    IsOddComplex H0 starRes shriekRes dagger F =
      IsEvenComplex H0 starRes shriekRes (fun μ ↦ dagger μ + 1) F := rfl

/-- Characterization of `IsOddComplex` as `IsEvenComplex` with pariversity shifted by `1`. -/
@[simp, grind =]
lemma isOddComplex_iff (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    IsOddComplex H0 starRes shriekRes dagger F ↔
      IsEvenComplex H0 starRes shriekRes (fun μ ↦ dagger μ + 1) F := Iff.rfl

variable [Preadditive C] [Limits.HasBinaryBiproducts C] in
/-- In a preadditive category `C` with binary biproducts, `F : C` is a Juteau--Mautner--Williamson
`dagger`-parity complex if `F ≅ E ⊞ O` for a `dagger`-even `E` and `dagger`-odd `O`. -/
def IsParityComplex (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    Prop :=
  ∃ (E O : C), IsEvenComplex H0 starRes shriekRes dagger E ∧
    IsOddComplex H0 starRes shriekRes dagger O ∧ Nonempty (F ≅ E ⊞ O)

variable [Preadditive C] [Limits.HasBinaryBiproducts C] in
/-- Definitional unfolding of `IsParityComplex`. -/
lemma isParityComplex_def (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2)
    (F : C) :
    IsParityComplex H0 starRes shriekRes dagger F =
      (∃ (E O : C), IsEvenComplex H0 starRes shriekRes dagger E ∧
        IsOddComplex H0 starRes shriekRes dagger O ∧ Nonempty (F ≅ E ⊞ O)) := rfl

variable [Preadditive C] [Limits.HasBinaryBiproducts C] in
/-- Characterization of `IsParityComplex` as admitting a biproduct decomposition into a
`dagger`-even and a `dagger`-odd complex. -/
@[simp, grind =]
lemma isParityComplex_iff (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2)
    (F : C) :
    IsParityComplex H0 starRes shriekRes dagger F ↔
      ∃ (E O : C), IsEvenComplex H0 starRes shriekRes dagger E ∧
        IsOddComplex H0 starRes shriekRes dagger O ∧ Nonempty (F ≅ E ⊞ O) := Iff.rfl

/-- `IsStarParity` transports along an isomorphism `F ≅ G`. -/
lemma IsStarParity.of_iso {H0 : D ⥤ A} {starRes : W → C ⥤ D} {dagger : W → ZMod 2} {F G : C}
    (hF : IsStarParity H0 starRes dagger F) (e : F ≅ G) : IsStarParity H0 starRes dagger G :=
  fun μ ↦ (hF μ).of_iso ((starRes μ).mapIso e)

/-- `IsStarParity` is invariant under isomorphism. -/
lemma isStarParity_congr (H0 : D ⥤ A) (starRes : W → C ⥤ D) (dagger : W → ZMod 2) {F G : C}
    (e : F ≅ G) : IsStarParity H0 starRes dagger F ↔ IsStarParity H0 starRes dagger G :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- `IsShriekParity` transports along an isomorphism `F ≅ G`. -/
lemma IsShriekParity.of_iso {H0 : D ⥤ A} {shriekRes : W → C ⥤ D} {dagger : W → ZMod 2} {F G : C}
    (hF : IsShriekParity H0 shriekRes dagger F) (e : F ≅ G) :
    IsShriekParity H0 shriekRes dagger G :=
  fun μ ↦ (hF μ).of_iso ((shriekRes μ).mapIso e)

/-- `IsShriekParity` is invariant under isomorphism. -/
lemma isShriekParity_congr (H0 : D ⥤ A) (shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) {F G : C}
    (e : F ≅ G) : IsShriekParity H0 shriekRes dagger F ↔ IsShriekParity H0 shriekRes dagger G :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- `IsEvenComplex` transports along an isomorphism `F ≅ G`. -/
lemma IsEvenComplex.of_iso {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D} {dagger : W → ZMod 2}
    {F G : C} (hF : IsEvenComplex H0 starRes shriekRes dagger F) (e : F ≅ G) :
    IsEvenComplex H0 starRes shriekRes dagger G := ⟨hF.1.of_iso e, hF.2.of_iso e⟩

/-- `IsEvenComplex` is invariant under isomorphism. -/
lemma isEvenComplex_congr (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2)
    {F G : C} (e : F ≅ G) :
    IsEvenComplex H0 starRes shriekRes dagger F ↔ IsEvenComplex H0 starRes shriekRes dagger G :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- `IsOddComplex` transports along an isomorphism `F ≅ G`. -/
lemma IsOddComplex.of_iso {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D} {dagger : W → ZMod 2}
    {F G : C} (hF : IsOddComplex H0 starRes shriekRes dagger F) (e : F ≅ G) :
    IsOddComplex H0 starRes shriekRes dagger G := IsEvenComplex.of_iso hF e

/-- `IsOddComplex` is invariant under isomorphism. -/
lemma isOddComplex_congr (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2)
    {F G : C} (e : F ≅ G) :
    IsOddComplex H0 starRes shriekRes dagger F ↔ IsOddComplex H0 starRes shriekRes dagger G :=
  isEvenComplex_congr H0 starRes shriekRes (fun μ ↦ dagger μ + 1) e

variable [Preadditive C] [Limits.HasBinaryBiproducts C] in
/-- `IsParityComplex` transports along an isomorphism `F ≅ G`. -/
lemma IsParityComplex.of_iso {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D} {dagger : W → ZMod 2}
    {F G : C} (hF : IsParityComplex H0 starRes shriekRes dagger F) (e : F ≅ G) :
    IsParityComplex H0 starRes shriekRes dagger G := by
  rcases hF with ⟨E, O, hE, hO, ⟨eFO⟩⟩; exact ⟨E, O, hE, hO, ⟨e.symm ≪≫ eFO⟩⟩

variable [Preadditive C] [Limits.HasBinaryBiproducts C] in
/-- `IsParityComplex` is invariant under isomorphism. -/
lemma isParityComplex_congr (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2)
    {F G : C} (e : F ≅ G) :
    IsParityComplex H0 starRes shriekRes dagger F ↔
      IsParityComplex H0 starRes shriekRes dagger G :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- `IsStarParity` is closed under categorical retracts. -/
lemma IsStarParity.of_retract {H0 : D ⥤ A} {starRes : W → C ⥤ D} {dagger : W → ZMod 2} {F G : C}
    (hG : IsStarParity H0 starRes dagger G) (r : Retract F G) : IsStarParity H0 starRes dagger F :=
  fun μ ↦ (hG μ).of_retract (r.map (starRes μ))

/-- `IsShriekParity` is closed under categorical retracts. -/
lemma IsShriekParity.of_retract {H0 : D ⥤ A} {shriekRes : W → C ⥤ D} {dagger : W → ZMod 2}
    {F G : C} (hG : IsShriekParity H0 shriekRes dagger G) (r : Retract F G) :
    IsShriekParity H0 shriekRes dagger F :=
  fun μ ↦ (hG μ).of_retract (r.map (shriekRes μ))

/-- `IsEvenComplex` is closed under categorical retracts. -/
lemma IsEvenComplex.of_retract {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D} {dagger : W → ZMod 2}
    {F G : C} (hG : IsEvenComplex H0 starRes shriekRes dagger G) (r : Retract F G) :
    IsEvenComplex H0 starRes shriekRes dagger F := ⟨hG.1.of_retract r, hG.2.of_retract r⟩

/-- `IsOddComplex` is closed under categorical retracts. -/
lemma IsOddComplex.of_retract {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D} {dagger : W → ZMod 2}
    {F G : C} (hG : IsOddComplex H0 starRes shriekRes dagger G) (r : Retract F G) :
    IsOddComplex H0 starRes shriekRes dagger F := IsEvenComplex.of_retract hG r

end StratifiedDefs

section StratifiedShift

variable {C : Type*} [Category* C] [HasShift C ℤ] {D : Type*} [Category* D] [HasShift D ℤ]
  {A : Type*} [Category* A] {W : Type*}

/-- `F⟦d⟧` is `*`-`dagger`-even iff `F` is `*`-`(fun μ ↦ dagger μ + (d : ZMod 2))`-even. -/
theorem isStarParity_shift_iff (H0 : D ⥤ A) (starRes : W → C ⥤ D) [∀ μ, (starRes μ).CommShift ℤ]
    (dagger : W → ZMod 2) (F : C) (d : ℤ) :
    IsStarParity H0 starRes dagger (F⟦d⟧) ↔
      IsStarParity H0 starRes (fun μ ↦ dagger μ + (d : ZMod 2)) F := by
  simp only [isStarParity_iff]
  exact forall_congr' fun μ ↦
    (isCohomologyParity_congr H0 (dagger μ) (((starRes μ).commShiftIso d).app F)).trans
      (isCohomologyParity_shift_iff H0 (dagger μ) ((starRes μ).obj F) d)

/-- `F⟦d⟧` is `!`-`dagger`-even iff `F` is `!`-`(fun μ ↦ dagger μ + (d : ZMod 2))`-even. -/
theorem isShriekParity_shift_iff (H0 : D ⥤ A) (shriekRes : W → C ⥤ D)
    [∀ μ, (shriekRes μ).CommShift ℤ] (dagger : W → ZMod 2) (F : C) (d : ℤ) :
    IsShriekParity H0 shriekRes dagger (F⟦d⟧) ↔
      IsShriekParity H0 shriekRes (fun μ ↦ dagger μ + (d : ZMod 2)) F :=
  isStarParity_shift_iff H0 shriekRes dagger F d

/-- `F⟦d⟧` is `dagger`-even iff `F` is `(fun μ ↦ dagger μ + (d : ZMod 2))`-even. -/
theorem isEvenComplex_shift_iff (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    (dagger : W → ZMod 2) (F : C) (d : ℤ) :
    IsEvenComplex H0 starRes shriekRes dagger (F⟦d⟧) ↔
      IsEvenComplex H0 starRes shriekRes (fun μ ↦ dagger μ + (d : ZMod 2)) F := by
  rw [isEvenComplex_iff, isEvenComplex_iff, isStarParity_shift_iff, isShriekParity_shift_iff]

/-- `F⟦d⟧` is `dagger`-odd iff `F` is `(fun μ ↦ dagger μ + (d : ZMod 2))`-odd. -/
theorem isOddComplex_shift_iff (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    (dagger : W → ZMod 2) (F : C) (d : ℤ) :
    IsOddComplex H0 starRes shriekRes dagger (F⟦d⟧) ↔
      IsOddComplex H0 starRes shriekRes (fun μ ↦ dagger μ + (d : ZMod 2)) F := by
  simp only [isOddComplex_iff, isEvenComplex_shift_iff]
  have hEq : (fun μ ↦ dagger μ + 1 + (d : ZMod 2)) = (fun μ ↦ dagger μ + (d : ZMod 2) + 1) :=
    funext fun μ ↦ add_right_comm (dagger μ) 1 (d : ZMod 2)
  rw [hEq]

/-- `F` is `*`-`dagger`-odd if and only if `F⟦1⟧` is `*`-`dagger`-even. -/
theorem isStarOdd_iff_shift_one (H0 : D ⥤ A) (starRes : W → C ⥤ D) [∀ μ, (starRes μ).CommShift ℤ]
    (dagger : W → ZMod 2) (F : C) :
    IsStarOdd H0 starRes dagger F ↔ IsStarParity H0 starRes dagger (F⟦(1 : ℤ)⟧) := by
  rw [isStarParity_shift_iff, Int.cast_one, isStarOdd_iff]

/-- `F` is `!`-`dagger`-odd if and only if `F⟦1⟧` is `!`-`dagger`-even. -/
theorem isShriekOdd_iff_shift_one (H0 : D ⥤ A) (shriekRes : W → C ⥤ D)
    [∀ μ, (shriekRes μ).CommShift ℤ] (dagger : W → ZMod 2) (F : C) :
    IsShriekOdd H0 shriekRes dagger F ↔ IsShriekParity H0 shriekRes dagger (F⟦(1 : ℤ)⟧) := by
  rw [isShriekParity_shift_iff, Int.cast_one, isShriekOdd_iff]

/-- `F` is `dagger`-odd if and only if `F⟦1⟧` is `dagger`-even. -/
theorem isOddComplex_iff_shift_one (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    (dagger : W → ZMod 2) (F : C) :
    IsOddComplex H0 starRes shriekRes dagger F ↔
      IsEvenComplex H0 starRes shriekRes dagger (F⟦(1 : ℤ)⟧) := by
  rw [isEvenComplex_shift_iff, Int.cast_one, isOddComplex_iff]

/-- `F` is `dagger`-even if and only if `F⟦1⟧` is `dagger`-odd. -/
theorem isEvenComplex_iff_shift_one (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    (dagger : W → ZMod 2) (F : C) :
    IsEvenComplex H0 starRes shriekRes dagger F ↔
      IsOddComplex H0 starRes shriekRes dagger (F⟦(1 : ℤ)⟧) := by
  rw [isOddComplex_iff, isEvenComplex_shift_iff, Int.cast_one]
  have hEq : (fun μ ↦ dagger μ + 1 + 1) = dagger :=
    funext fun μ ↦ zmod2_add_self_cancel (dagger μ) 1
  rw [hEq]

/-- Even shifts `F⟦2 * k⟧` preserve `dagger`-evenness. -/
theorem isEvenComplex_shift_two_mul_iff (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    (dagger : W → ZMod 2) (F : C) (k : ℤ) :
    IsEvenComplex H0 starRes shriekRes dagger (F⟦2 * k⟧) ↔
      IsEvenComplex H0 starRes shriekRes dagger F := by
  rw [isEvenComplex_shift_iff, zmod2_intCast_two_mul]; simp only [add_zero]

/-- Even shifts `F⟦2 * k⟧` preserve `dagger`-oddness. -/
theorem isOddComplex_shift_two_mul_iff (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    (dagger : W → ZMod 2) (F : C) (k : ℤ) :
    IsOddComplex H0 starRes shriekRes dagger (F⟦2 * k⟧) ↔
      IsOddComplex H0 starRes shriekRes dagger F :=
  isEvenComplex_shift_two_mul_iff H0 starRes shriekRes (fun μ ↦ dagger μ + 1) F k

/-- Odd shifts `F⟦2 * k + 1⟧` are `dagger`-even iff `F` is `dagger`-odd. -/
theorem isEvenComplex_shift_two_mul_add_one_iff (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    (dagger : W → ZMod 2) (F : C) (k : ℤ) :
    IsEvenComplex H0 starRes shriekRes dagger (F⟦2 * k + 1⟧) ↔
      IsOddComplex H0 starRes shriekRes dagger F := by
  rw [isEvenComplex_shift_iff, zmod2_intCast_two_mul_add_one, isOddComplex_iff]

/-- Odd shifts `F⟦2 * k + 1⟧` are `dagger`-odd iff `F` is `dagger`-even. -/
theorem isOddComplex_shift_two_mul_add_one_iff (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    (dagger : W → ZMod 2) (F : C) (k : ℤ) :
    IsOddComplex H0 starRes shriekRes dagger (F⟦2 * k + 1⟧) ↔
      IsEvenComplex H0 starRes shriekRes dagger F := by
  rw [isOddComplex_iff, isEvenComplex_shift_iff, zmod2_intCast_two_mul_add_one]
  have hEq : (fun μ ↦ dagger μ + 1 + 1) = dagger :=
    funext fun μ ↦ zmod2_add_self_cancel (dagger μ) 1
  rw [hEq]

/-- Shifting a `dagger`-even complex by `2 * k` preserves `dagger`-evenness. -/
lemma IsEvenComplex.shift_two_mul {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D}
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    {dagger : W → ZMod 2} {F : C} (hF : IsEvenComplex H0 starRes shriekRes dagger F) (k : ℤ) :
    IsEvenComplex H0 starRes shriekRes dagger (F⟦2 * k⟧) :=
  (isEvenComplex_shift_two_mul_iff H0 starRes shriekRes dagger F k).mpr hF

/-- Shifting a `dagger`-odd complex by `2 * k` preserves `dagger`-oddness. -/
lemma IsOddComplex.shift_two_mul {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D}
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    {dagger : W → ZMod 2} {F : C} (hF : IsOddComplex H0 starRes shriekRes dagger F) (k : ℤ) :
    IsOddComplex H0 starRes shriekRes dagger (F⟦2 * k⟧) :=
  (isOddComplex_shift_two_mul_iff H0 starRes shriekRes dagger F k).mpr hF

/-- Shifting a `dagger`-even complex by `1 : ℤ` produces a `dagger`-odd complex. -/
lemma IsEvenComplex.shift_one {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D}
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    {dagger : W → ZMod 2} {F : C} (hF : IsEvenComplex H0 starRes shriekRes dagger F) :
    IsOddComplex H0 starRes shriekRes dagger (F⟦(1 : ℤ)⟧) :=
  (isEvenComplex_iff_shift_one H0 starRes shriekRes dagger F).mp hF

/-- Shifting a `dagger`-odd complex by `1 : ℤ` produces a `dagger`-even complex. -/
lemma IsOddComplex.shift_one {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D}
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    {dagger : W → ZMod 2} {F : C} (hF : IsOddComplex H0 starRes shriekRes dagger F) :
    IsEvenComplex H0 starRes shriekRes dagger (F⟦(1 : ℤ)⟧) :=
  (isOddComplex_iff_shift_one H0 starRes shriekRes dagger F).mp hF

variable [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Limits.HasBinaryBiproducts C] in
/-- Shifting a `dagger`-parity complex `F` by any integer `d : ℤ` yields a `dagger`-parity
complex. -/
theorem IsParityComplex.shift {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D}
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    {dagger : W → ZMod 2} {F : C}
    (hF : IsParityComplex H0 starRes shriekRes dagger F) (d : ℤ) :
    IsParityComplex H0 starRes shriekRes dagger (F⟦d⟧) := by
  rcases hF with ⟨E, O, hE, hO, ⟨e⟩⟩
  have : Limits.PreservesBinaryBiproduct E O (shiftFunctor C d) :=
    Limits.preservesBinaryBiproduct_of_preservesBiproduct (shiftFunctor C d) E O
  let eShift : F⟦d⟧ ≅ (E⟦d⟧) ⊞ (O⟦d⟧) :=
    (shiftFunctor C d).mapIso e ≪≫ (shiftFunctor C d).mapBiprod E O
  rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hEq : k + k = 2 * k := (two_mul k).symm
    exact ⟨E⟦k + k⟧, O⟦k + k⟧, hEq ▸ hE.shift_two_mul k, hEq ▸ hO.shift_two_mul k, ⟨eShift⟩⟩
  · exact ⟨O⟦2 * k + 1⟧, E⟦2 * k + 1⟧,
      (isEvenComplex_shift_two_mul_add_one_iff H0 starRes shriekRes dagger O k).mpr hO,
      (isOddComplex_shift_two_mul_add_one_iff H0 starRes shriekRes dagger E k).mpr hE,
      ⟨eShift ≪≫ Limits.biprod.braiding (E⟦2 * k + 1⟧) (O⟦2 * k + 1⟧)⟩⟩

variable [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Limits.HasBinaryBiproducts C] in
/-- For every integer `d : ℤ`, `F⟦d⟧` is a `dagger`-parity complex iff `F` is a `dagger`-parity
complex. -/
theorem isParityComplex_shift_iff (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).CommShift ℤ] [∀ μ, (shriekRes μ).CommShift ℤ]
    (dagger : W → ZMod 2) (F : C) (d : ℤ) :
    IsParityComplex H0 starRes shriekRes dagger (F⟦d⟧) ↔
      IsParityComplex H0 starRes shriekRes dagger F :=
  ⟨fun h ↦ (h.shift (-d)).of_iso ((shiftFunctorCompIsoId C d (-d) (add_neg_cancel d)).app F),
    fun h ↦ h.shift d⟩

end StratifiedShift

section StratifiedAdditiveClosure

variable {C : Type*} [Category* C] [Preadditive C]
  {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  {A : Type*} [Category* A] [Preadditive A] {H0 : D ⥤ A} [H0.Additive] {W : Type*}

/-- Every zero object of `C` satisfies `IsStarParity`. -/
lemma IsStarParity.of_isZero (H0 : D ⥤ A) [H0.Additive] (starRes : W → C ⥤ D)
    [∀ μ, (starRes μ).Additive] (dagger : W → ZMod 2) {F : C} (hF : Limits.IsZero F) :
    IsStarParity H0 starRes dagger F :=
  fun μ ↦ IsCohomologyParity.of_isZero H0 (dagger μ) ((starRes μ).map_isZero hF)

/-- Every zero object of `C` satisfies `IsShriekParity`. -/
lemma IsShriekParity.of_isZero (H0 : D ⥤ A) [H0.Additive] (shriekRes : W → C ⥤ D)
    [∀ μ, (shriekRes μ).Additive] (dagger : W → ZMod 2) {F : C} (hF : Limits.IsZero F) :
    IsShriekParity H0 shriekRes dagger F :=
  fun μ ↦ IsCohomologyParity.of_isZero H0 (dagger μ) ((shriekRes μ).map_isZero hF)

/-- Every zero object of `C` is `dagger`-even. -/
lemma IsEvenComplex.of_isZero (H0 : D ⥤ A) [H0.Additive] (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    (dagger : W → ZMod 2) {F : C} (hF : Limits.IsZero F) :
    IsEvenComplex H0 starRes shriekRes dagger F :=
  ⟨IsStarParity.of_isZero H0 starRes dagger hF, IsShriekParity.of_isZero H0 shriekRes dagger hF⟩

/-- Every zero object of `C` is `dagger`-odd. -/
lemma IsOddComplex.of_isZero (H0 : D ⥤ A) [H0.Additive] (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    (dagger : W → ZMod 2) {F : C} (hF : Limits.IsZero F) :
    IsOddComplex H0 starRes shriekRes dagger F :=
  IsEvenComplex.of_isZero H0 starRes shriekRes (fun μ ↦ dagger μ + 1) hF

variable [Limits.HasZeroObject C] in
/-- The zero object `0 : C` is `dagger`-even. -/
theorem isEvenComplex_zero (H0 : D ⥤ A) [H0.Additive] (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive] (dagger : W → ZMod 2) :
    IsEvenComplex H0 starRes shriekRes dagger (0 : C) :=
  IsEvenComplex.of_isZero H0 starRes shriekRes dagger (Limits.isZero_zero C)

variable [Limits.HasZeroObject C] in
/-- The zero object `0 : C` is `dagger`-odd. -/
theorem isOddComplex_zero (H0 : D ⥤ A) [H0.Additive] (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive] (dagger : W → ZMod 2) :
    IsOddComplex H0 starRes shriekRes dagger (0 : C) :=
  IsOddComplex.of_isZero H0 starRes shriekRes dagger (Limits.isZero_zero C)

/-- A binary biproduct `F₁ ⊞ F₂` is `*`-`dagger`-even iff both `F₁` and `F₂` are. -/
theorem isStarParity_biprod_iff (H0 : D ⥤ A) [H0.Additive] (starRes : W → C ⥤ D)
    [∀ μ, (starRes μ).Additive] (dagger : W → ZMod 2) (F₁ F₂ : C)
    [Limits.HasBinaryBiproduct F₁ F₂] :
    IsStarParity H0 starRes dagger (F₁ ⊞ F₂) ↔
      IsStarParity H0 starRes dagger F₁ ∧ IsStarParity H0 starRes dagger F₂ := by
  simp only [isStarParity_iff, ← forall_and]
  refine forall_congr' fun μ ↦ ?_
  have : Limits.PreservesBinaryBiproduct F₁ F₂ (starRes μ) :=
    Limits.preservesBinaryBiproduct_of_preservesBiproduct (starRes μ) F₁ F₂
  rw [isCohomologyParity_congr H0 (dagger μ) ((starRes μ).mapBiprod F₁ F₂),
    isCohomologyParity_biprod_iff]

/-- A binary biproduct `F₁ ⊞ F₂` is `!`-`dagger`-even iff both `F₁` and `F₂` are. -/
theorem isShriekParity_biprod_iff (H0 : D ⥤ A) [H0.Additive] (shriekRes : W → C ⥤ D)
    [∀ μ, (shriekRes μ).Additive] (dagger : W → ZMod 2) (F₁ F₂ : C)
    [Limits.HasBinaryBiproduct F₁ F₂] :
    IsShriekParity H0 shriekRes dagger (F₁ ⊞ F₂) ↔
      IsShriekParity H0 shriekRes dagger F₁ ∧ IsShriekParity H0 shriekRes dagger F₂ :=
  isStarParity_biprod_iff H0 shriekRes dagger F₁ F₂

/-- A binary biproduct `F₁ ⊞ F₂` is `dagger`-even iff both `F₁` and `F₂` are `dagger`-even. -/
theorem isEvenComplex_biprod_iff (H0 : D ⥤ A) [H0.Additive] (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    (dagger : W → ZMod 2) (F₁ F₂ : C) [Limits.HasBinaryBiproduct F₁ F₂] :
    IsEvenComplex H0 starRes shriekRes dagger (F₁ ⊞ F₂) ↔
      IsEvenComplex H0 starRes shriekRes dagger F₁ ∧
        IsEvenComplex H0 starRes shriekRes dagger F₂ := by
  rw [isEvenComplex_iff, isEvenComplex_iff, isEvenComplex_iff,
    isStarParity_biprod_iff, isShriekParity_biprod_iff]
  exact and_and_and_comm

/-- Binary biproduct closure of `IsEvenComplex`. -/
lemma IsEvenComplex.biprod {starRes shriekRes : W → C ⥤ D}
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    {dagger : W → ZMod 2} {F₁ F₂ : C} [Limits.HasBinaryBiproduct F₁ F₂]
    (h₁ : IsEvenComplex H0 starRes shriekRes dagger F₁)
    (h₂ : IsEvenComplex H0 starRes shriekRes dagger F₂) :
    IsEvenComplex H0 starRes shriekRes dagger (F₁ ⊞ F₂) :=
  (isEvenComplex_biprod_iff H0 starRes shriekRes dagger F₁ F₂).mpr ⟨h₁, h₂⟩

/-- A binary biproduct `F₁ ⊞ F₂` is `dagger`-odd iff both `F₁` and `F₂` are `dagger`-odd. -/
theorem isOddComplex_biprod_iff (H0 : D ⥤ A) [H0.Additive] (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    (dagger : W → ZMod 2) (F₁ F₂ : C) [Limits.HasBinaryBiproduct F₁ F₂] :
    IsOddComplex H0 starRes shriekRes dagger (F₁ ⊞ F₂) ↔
      IsOddComplex H0 starRes shriekRes dagger F₁ ∧
        IsOddComplex H0 starRes shriekRes dagger F₂ :=
  isEvenComplex_biprod_iff H0 starRes shriekRes (fun μ ↦ dagger μ + 1) F₁ F₂

/-- Binary biproduct closure of `IsOddComplex`. -/
lemma IsOddComplex.biprod {starRes shriekRes : W → C ⥤ D}
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    {dagger : W → ZMod 2} {F₁ F₂ : C} [Limits.HasBinaryBiproduct F₁ F₂]
    (h₁ : IsOddComplex H0 starRes shriekRes dagger F₁)
    (h₂ : IsOddComplex H0 starRes shriekRes dagger F₂) :
    IsOddComplex H0 starRes shriekRes dagger (F₁ ⊞ F₂) :=
  (isOddComplex_biprod_iff H0 starRes shriekRes dagger F₁ F₂).mpr ⟨h₁, h₂⟩

variable [Limits.HasZeroObject C] [Limits.HasBinaryBiproducts C] in
/-- Every `dagger`-even object in `C` is a `dagger`-parity complex. -/
theorem IsEvenComplex.isParityComplex {starRes shriekRes : W → C ⥤ D}
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    {dagger : W → ZMod 2} {E : C} (hE : IsEvenComplex H0 starRes shriekRes dagger E) :
    IsParityComplex H0 starRes shriekRes dagger E :=
  ⟨E, 0, hE, isOddComplex_zero H0 starRes shriekRes dagger,
    ⟨Limits.isoBiprodZero (Limits.isZero_zero C)⟩⟩

variable [Limits.HasZeroObject C] [Limits.HasBinaryBiproducts C] in
/-- Every `dagger`-odd object in `C` is a `dagger`-parity complex. -/
theorem IsOddComplex.isParityComplex {starRes shriekRes : W → C ⥤ D}
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    {dagger : W → ZMod 2} {O : C} (hO : IsOddComplex H0 starRes shriekRes dagger O) :
    IsParityComplex H0 starRes shriekRes dagger O :=
  ⟨0, O, isEvenComplex_zero H0 starRes shriekRes dagger, hO,
    ⟨Limits.isoZeroBiprod (Limits.isZero_zero C)⟩⟩

variable [Limits.HasBinaryBiproducts C] in
/-- Every zero object of `C` is a `dagger`-parity complex. -/
theorem IsParityComplex.of_isZero (H0 : D ⥤ A) [H0.Additive] (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    (dagger : W → ZMod 2) {F : C} (hF : Limits.IsZero F) :
    IsParityComplex H0 starRes shriekRes dagger F :=
  ⟨F, F, IsEvenComplex.of_isZero H0 starRes shriekRes dagger hF,
    IsOddComplex.of_isZero H0 starRes shriekRes dagger hF, ⟨Limits.isoBiprodZero hF⟩⟩

variable [Limits.HasZeroObject C] [Limits.HasBinaryBiproducts C] in
/-- The zero object `0 : C` is a `dagger`-parity complex. -/
theorem isParityComplex_zero (H0 : D ⥤ A) [H0.Additive] (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive] (dagger : W → ZMod 2) :
    IsParityComplex H0 starRes shriekRes dagger (0 : C) :=
  IsParityComplex.of_isZero H0 starRes shriekRes dagger (Limits.isZero_zero C)

variable [Limits.HasBinaryBiproducts C] in
/-- Stratified `dagger`-parity complexes are closed under binary biproducts. -/
theorem IsParityComplex.biprod {starRes shriekRes : W → C ⥤ D}
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    {dagger : W → ZMod 2} {F₁ F₂ : C}
    (h₁ : IsParityComplex H0 starRes shriekRes dagger F₁)
    (h₂ : IsParityComplex H0 starRes shriekRes dagger F₂) :
    IsParityComplex H0 starRes shriekRes dagger (F₁ ⊞ F₂) := by
  rcases h₁ with ⟨E₁, O₁, hE₁, hO₁, ⟨e₁⟩⟩
  rcases h₂ with ⟨E₂, O₂, hE₂, hO₂, ⟨e₂⟩⟩
  let eMid : (E₁ ⊞ O₁) ⊞ (E₂ ⊞ O₂) ≅ (E₁ ⊞ E₂) ⊞ (O₁ ⊞ O₂) :=
    Limits.biprod.associator E₁ O₁ (E₂ ⊞ O₂) ≪≫
      Limits.biprod.mapIso (Iso.refl E₁)
        ((Limits.biprod.associator O₁ E₂ O₂).symm ≪≫
          Limits.biprod.mapIso (Limits.biprod.braiding O₁ E₂) (Iso.refl O₂) ≪≫
          Limits.biprod.associator E₂ O₁ O₂) ≪≫
      (Limits.biprod.associator E₁ E₂ (O₁ ⊞ O₂)).symm
  exact ⟨E₁ ⊞ E₂, O₁ ⊞ O₂, hE₁.biprod hE₂, hO₁.biprod hO₂, ⟨Limits.biprod.mapIso e₁ e₂ ≪≫ eMid⟩⟩

private noncomputable def biproductFinSuccIso [Limits.HasBinaryBiproducts C]
    [Limits.HasFiniteBiproducts C] {n : ℕ} (f : Fin (n + 1) → C) :
    ⨁ f ≅ f 0 ⊞ ⨁ (fun i : Fin n ↦ f i.succ) := by
  let f' : Fin n → C := fun i ↦ f i.succ
  let hom : ⨁ f ⟶ f 0 ⊞ ⨁ f' :=
    Limits.biprod.lift (Limits.biproduct.π f 0)
      (Limits.biproduct.lift fun i ↦ Limits.biproduct.π f i.succ)
  let inv : f 0 ⊞ ⨁ f' ⟶ ⨁ f :=
    Limits.biprod.desc (Limits.biproduct.ι f 0)
      (Limits.biproduct.desc fun i ↦ Limits.biproduct.ι f i.succ)
  have hι0 : Limits.biproduct.ι f 0 ≫ hom = Limits.biprod.inl := by
    apply Limits.biprod.hom_ext
    · simp [hom]
    · apply Limits.biproduct.hom_ext
      intro i; simp [hom, Limits.biproduct.ι_π_ne f (Fin.succ_ne_zero i).symm]
  have hιSucc : ∀ i : Fin n,
      Limits.biproduct.ι f i.succ ≫ hom = Limits.biproduct.ι f' i ≫ Limits.biprod.inr := by
    intro i; apply Limits.biprod.hom_ext
    · simp [hom, Limits.biproduct.ι_π_ne f (Fin.succ_ne_zero i)]
    · apply Limits.biproduct.hom_ext; intro j
      by_cases hij : i = j
      · subst hij; simp [hom, f']
      · simp [hom, f', Limits.biproduct.ι_π_ne f (fun h ↦ hij (Fin.succ_inj.mp h)),
          Limits.biproduct.ι_π_ne f' hij]
  refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply Limits.biproduct.hom_ext'; intro j
    refine Fin.cases ?_ ?_ j
    · rw [← Category.assoc, hι0]; simp [inv]
    · intro i; rw [← Category.assoc, hιSucc i]; simp [inv]
  · apply Limits.biprod.hom_ext'
    · rw [← Category.assoc, Limits.biprod.inl_desc, hι0, Category.comp_id]
    · apply Limits.biproduct.hom_ext'; intro i
      simp only [inv, f', Limits.biprod.inr_desc_assoc, Limits.biproduct.ι_desc_assoc,
        Category.comp_id]
      exact hιSucc i

variable [Limits.HasBinaryBiproducts C] [Limits.HasFiniteBiproducts C] in
/-- Stratified `dagger`-parity complexes are closed under finite biproducts `⨁ f`. -/
theorem IsParityComplex.biproduct {starRes shriekRes : W → C ⥤ D}
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    {dagger : W → ZMod 2} {J : Type*} [Finite J] {f : J → C}
    (hf : ∀ j : J, IsParityComplex H0 starRes shriekRes dagger (f j)) :
    IsParityComplex H0 starRes shriekRes dagger (⨁ f) := by
  have hFin : ∀ (n : ℕ) (g : Fin n → C),
      (∀ i : Fin n, IsParityComplex H0 starRes shriekRes dagger (g i)) →
        IsParityComplex H0 starRes shriekRes dagger (⨁ g) := by
    intro n; induction n with
    | zero =>
      intro g _
      refine IsParityComplex.of_isZero H0 starRes shriekRes dagger
        ⟨fun Z ↦ ⟨⟨⟨0⟩, fun _ ↦ Limits.biproduct.hom_ext' _ _ fun i ↦ Fin.elim0 i⟩⟩,
         fun Z ↦ ⟨⟨⟨0⟩, fun _ ↦ Limits.biproduct.hom_ext _ _ fun i ↦ Fin.elim0 i⟩⟩⟩
    | succ n ih =>
      intro g hg
      exact ((hg 0).biprod (ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ))).of_iso
        (biproductFinSuccIso g).symm
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  have hWhisker : ⨁ f ≅ ⨁ (f ∘ e.symm) :=
    Limits.biproduct.whiskerEquiv e (fun j ↦ eqToIso (congrArg f (e.symm_apply_apply j)))
  exact (hFin n (f ∘ e.symm) (fun i ↦ hf (e.symm i))).of_iso hWhisker.symm

end StratifiedAdditiveClosure

section VerdierDuality

variable {C : Type*} [Category* C] {D : Type*} [Category* D] [HasShift D ℤ]
  {A : Type*} [Category* A] {W : Type*}

/-- Under Verdier exchange between `*`-restrictions of `verdier.obj (Opposite.op F)` in degree `n`
and `!`-restrictions of `F` in degree `-n`, `verdier.obj (Opposite.op F)` is `*`-`dagger`-even iff
`F` is `!`-`dagger`-even. -/
theorem isStarParity_verdierDual_iff {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D}
    {dagger : W → ZMod 2} {verdier : Cᵒᵖ ⥤ C} {F : C}
    (hStar : ∀ (μ : W) (n : ℤ),
      Limits.IsZero (H0.obj (((starRes μ).obj (verdier.obj (Opposite.op F)))⟦n⟧)) ↔
        Limits.IsZero (H0.obj (((shriekRes μ).obj F)⟦-n⟧))) :
    IsStarParity H0 starRes dagger (verdier.obj (Opposite.op F)) ↔
      IsShriekParity H0 shriekRes dagger F := by
  simp only [isStarParity_iff, isShriekParity_iff, isCohomologyParity_iff]
  refine forall_congr' fun μ ↦ ⟨fun h m hm ↦ ?_, fun h n hn ↦ ?_⟩
  · have hm' : ((-m : ℤ) : ZMod 2) ≠ dagger μ := by rwa [Int.cast_neg, zmod2_neg_eq_self]
    have h0 := (hStar μ (-m)).mp (h (-m) hm'); rwa [neg_neg] at h0
  · have hn' : ((-n : ℤ) : ZMod 2) ≠ dagger μ := by rwa [Int.cast_neg, zmod2_neg_eq_self]
    exact (hStar μ n).mpr (h (-n) hn')

/-- Under Verdier exchange between `!`-restrictions of `verdier.obj (Opposite.op F)` in degree `n`
and `*`-restrictions of `F` in degree `-n`, `verdier.obj (Opposite.op F)` is `!`-`dagger`-even iff
`F` is `*`-`dagger`-even. -/
theorem isShriekParity_verdierDual_iff {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D}
    {dagger : W → ZMod 2} {verdier : Cᵒᵖ ⥤ C} {F : C}
    (hShriek : ∀ (μ : W) (n : ℤ),
      Limits.IsZero (H0.obj (((shriekRes μ).obj (verdier.obj (Opposite.op F)))⟦n⟧)) ↔
        Limits.IsZero (H0.obj (((starRes μ).obj F)⟦-n⟧))) :
    IsShriekParity H0 shriekRes dagger (verdier.obj (Opposite.op F)) ↔
      IsStarParity H0 starRes dagger F :=
  isStarParity_verdierDual_iff hShriek

/-- Under Verdier exchange of `*`- and `!`-stalks, `verdier.obj (Opposite.op F)` is `dagger`-even
if and only if `F` is `dagger`-even. -/
theorem isEvenComplex_verdierDual_iff {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D}
    {dagger : W → ZMod 2} {verdier : Cᵒᵖ ⥤ C} {F : C}
    (hStar : ∀ (μ : W) (n : ℤ),
      Limits.IsZero (H0.obj (((starRes μ).obj (verdier.obj (Opposite.op F)))⟦n⟧)) ↔
        Limits.IsZero (H0.obj (((shriekRes μ).obj F)⟦-n⟧)))
    (hShriek : ∀ (μ : W) (n : ℤ),
      Limits.IsZero (H0.obj (((shriekRes μ).obj (verdier.obj (Opposite.op F)))⟦n⟧)) ↔
        Limits.IsZero (H0.obj (((starRes μ).obj F)⟦-n⟧))) :
    IsEvenComplex H0 starRes shriekRes dagger (verdier.obj (Opposite.op F)) ↔
      IsEvenComplex H0 starRes shriekRes dagger F := by
  rw [isEvenComplex_iff, isEvenComplex_iff, isStarParity_verdierDual_iff hStar,
    isShriekParity_verdierDual_iff hShriek, and_comm]

/-- Under Verdier exchange of `*`- and `!`-stalks, `verdier.obj (Opposite.op F)` is `dagger`-odd
if and only if `F` is `dagger`-odd. -/
theorem isOddComplex_verdierDual_iff {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D}
    {dagger : W → ZMod 2} {verdier : Cᵒᵖ ⥤ C} {F : C}
    (hStar : ∀ (μ : W) (n : ℤ),
      Limits.IsZero (H0.obj (((starRes μ).obj (verdier.obj (Opposite.op F)))⟦n⟧)) ↔
        Limits.IsZero (H0.obj (((shriekRes μ).obj F)⟦-n⟧)))
    (hShriek : ∀ (μ : W) (n : ℤ),
      Limits.IsZero (H0.obj (((shriekRes μ).obj (verdier.obj (Opposite.op F)))⟦n⟧)) ↔
        Limits.IsZero (H0.obj (((starRes μ).obj F)⟦-n⟧))) :
    IsOddComplex H0 starRes shriekRes dagger (verdier.obj (Opposite.op F)) ↔
      IsOddComplex H0 starRes shriekRes dagger F :=
  isEvenComplex_verdierDual_iff (dagger := fun μ ↦ dagger μ + 1) hStar hShriek

variable [Preadditive C] [Limits.HasBinaryBiproducts C] in
/-- An additive contravariant Verdier duality functor `verdier : Cᵒᵖ ⥤ C` exchanging `*`- and `!`-
stalk cohomology vanishing preserves `dagger`-parity complexes. -/
theorem IsParityComplex.verdierDual {H0 : D ⥤ A} {starRes shriekRes : W → C ⥤ D}
    {dagger : W → ZMod 2} {verdier : Cᵒᵖ ⥤ C} [verdier.Additive] {F : C}
    (hStar : ∀ (G : C) (μ : W) (n : ℤ),
      Limits.IsZero (H0.obj (((starRes μ).obj (verdier.obj (Opposite.op G)))⟦n⟧)) ↔
        Limits.IsZero (H0.obj (((shriekRes μ).obj G)⟦-n⟧)))
    (hShriek : ∀ (G : C) (μ : W) (n : ℤ),
      Limits.IsZero (H0.obj (((shriekRes μ).obj (verdier.obj (Opposite.op G)))⟦n⟧)) ↔
        Limits.IsZero (H0.obj (((starRes μ).obj G)⟦-n⟧)))
    (hF : IsParityComplex H0 starRes shriekRes dagger F) :
    IsParityComplex H0 starRes shriekRes dagger (verdier.obj (Opposite.op F)) := by
  rcases hF with ⟨E, O, hE, hO, ⟨e⟩⟩
  have : Limits.PreservesBinaryBiproduct (Opposite.op E) (Opposite.op O) verdier :=
    Limits.preservesBinaryBiproduct_of_preservesBiproduct verdier (Opposite.op E) (Opposite.op O)
  let eDual :
      verdier.obj (Opposite.op F) ≅
        verdier.obj (Opposite.op E) ⊞ verdier.obj (Opposite.op O) :=
    verdier.mapIso e.op.symm ≪≫
      verdier.mapIso (Limits.biprod.opIso E O) ≪≫
      verdier.mapBiprod (Opposite.op E) (Opposite.op O)
  exact ⟨verdier.obj (Opposite.op E), verdier.obj (Opposite.op O),
    (isEvenComplex_verdierDual_iff (hStar E) (hShriek E)).mpr hE,
    (isOddComplex_verdierDual_iff (hStar O) (hShriek O)).mpr hO, ⟨eDual⟩⟩

end VerdierDuality

section StratifiedWitnesses

universe u

/-- Concrete non-vacuity and separation witnesses over any division ring `K` on the two-stratum
carrier `ZMod 2`: `twoTermProjComplex K` is `0`-even and not `0`-odd, its shift by `1` is `0`-odd
and not `0`-even, their biproduct is `0`-parity without being purely even or purely odd, and under
the identity pariversity `id : ZMod 2 → ZMod 2` on `W = ZMod 2`, `twoTermProjComplex K` is not a
parity complex whereas `0` is. -/
theorem exists_stratified_parity_witnesses (K : Type u) [DivisionRing K] :
    let H0 := HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) 0
    let res : ZMod 2 → CochainComplex (ModuleCat.{u} K) ℤ ⥤ CochainComplex (ModuleCat.{u} K) ℤ :=
      fun _ ↦ 𝟭 _
    let T := CochainComplex.twoTermProjComplex K
    (IsEvenComplex H0 res res 0 T ∧ ¬ IsOddComplex H0 res res 0 T) ∧
      (IsOddComplex H0 res res 0 (T⟦(1 : ℤ)⟧) ∧ ¬ IsEvenComplex H0 res res 0 (T⟦(1 : ℤ)⟧)) ∧
      (IsParityComplex H0 res res 0 (T ⊞ (T⟦(1 : ℤ)⟧)) ∧
        ¬ IsEvenComplex H0 res res 0 (T ⊞ (T⟦(1 : ℤ)⟧)) ∧
        ¬ IsOddComplex H0 res res 0 (T ⊞ (T⟦(1 : ℤ)⟧))) ∧
      (IsParityComplex H0 res res id (0 : CochainComplex (ModuleCat.{u} K) ℤ) ∧
        ¬ IsParityComplex H0 res res id T) := by
  intro H0 res T
  have hTEven : IsEvenComplex H0 res res 0 T :=
    ⟨fun _ ↦ (CochainComplex.isCohomologyEven_homologyFunctor_iff T).mpr
        (CochainComplex.isEvenConcentrated_twoTermProjComplex K),
     fun _ ↦ (CochainComplex.isCohomologyEven_homologyFunctor_iff T).mpr
        (CochainComplex.isEvenConcentrated_twoTermProjComplex K)⟩
  have hT1NotEven : ¬ IsEvenComplex H0 res res 0 (T⟦(1 : ℤ)⟧) := fun h ↦
    CochainComplex.not_isEvenConcentrated_twoTermProjComplex_shift_one K
      ((CochainComplex.isCohomologyEven_homologyFunctor_iff (T⟦(1 : ℤ)⟧)).mp (h.1 0))
  have hTNotOdd : ¬ IsOddComplex H0 res res 0 T := by
    rw [isOddComplex_iff_shift_one]; exact hT1NotEven
  have hT1Odd : IsOddComplex H0 res res 0 (T⟦(1 : ℤ)⟧) := hTEven.shift_one
  refine ⟨⟨hTEven, hTNotOdd⟩, ⟨hT1Odd, hT1NotEven⟩,
    ⟨hTEven.isParityComplex.biprod hT1Odd.isParityComplex,
      by rw [isEvenComplex_biprod_iff]; exact fun h ↦ hT1NotEven h.2,
      by rw [isOddComplex_biprod_iff]; exact fun h ↦ hTNotOdd h.1⟩,
    ⟨isParityComplex_zero H0 res res id, ?_⟩⟩
  rintro ⟨E, O, hE, hO, ⟨e⟩⟩
  have hEO : (E ⊞ O).IsParityConcentrated 1 := by
    rw [CochainComplex.isParityConcentrated_biprod_iff]
    exact ⟨(CochainComplex.isCohomologyParity_homologyFunctor_iff 1 E).mp (hE.1 1),
      (CochainComplex.isCohomologyParity_homologyFunctor_iff 1 O).mp (hO.1 0)⟩
  have hFin0 : Module.finrank K (T.homology 0) = 0 :=
    ((CochainComplex.isParityConcentrated_moduleCat_iff_finrank 1 T).mp (hEO.of_iso e.symm)) 0
      (by rw [Int.cast_zero]; decide)
  rw [CochainComplex.finrank_twoTermProjComplex_homology_zero K] at hFin0
  exact one_ne_zero hFin0

end StratifiedWitnesses

end CategoryTheory
