module

public import PaperLib.RepresentationTheory.GeometricSatake.BadPrime
public import PaperLib.RepresentationTheory.GeometricSatake.ParityComplex.Stratified
public import PaperLib.RepresentationTheory.GeometricSatake.Pariversity
public import PaperLib.RepresentationTheory.GeometricSatake.Tilting.Basic
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

import PaperLib.RepresentationTheory.GeometricSatake.PerverseTilting.Truncation

/-!
# Normalized Perverse Parity Sheaves and the Parity--Tilting Equivalence

This module introduces normalized perverse parity sheaves and heart Ringel tilting objects for an
arbitrary `t`-structure on a pretriangulated category, establishes their closure and coroot-lattice
invariance APIs, and proves the Juteau--Mautner--Williamson equivalence between their full
subcategories together with modular good-prime specializations:

1. **Normalized perverse parity sheaves and heart Ringel tilting**:
   `CategoryTheory.normalizedPerverseParity`
   (`t.heart F ∧ IsEvenComplex H0 starRes shriekRes dagger F`) and
   `CategoryTheory.perverseRingelTilting`
   (`t.heart ⊓ degOneRingelTilting (ObjectProperty.ofObj Delta) (ObjectProperty.ofObj Nabla)`),
   equipped with retract/isomorphism/zero/biproduct closure APIs and coroot-lattice translation
   invariance via `RootPairing.Base.rootPariversity_add_of_mem_corootSpan`.
2. **The perverse parity--tilting equivalence and good-prime specialization**:
   Forward inclusion `CategoryTheory.normalizedPerverseParity_le_perverseRingelTilting` under
   `t.IsGE (tailA μ) 1` and `t.IsLE (tailB μ) (-1)`, equality
   `CategoryTheory.normalizedPerverseParity_eq_perverseRingelTilting` and the identity-carried
   full-subcategory equivalence `CategoryTheory.perverseParityTiltingEquivalence` under even-tail
   bounds `t.IsGE (tailA μ) 2` and `t.IsLE (tailB μ) (-2)` and stalk detection, and the modular
   good-prime synthesis `CategoryTheory.goodPrime_and_perverseParityTiltingEquivalence` above
   `TauCeti.DynkinType.groupBadPrimeBound`.

## Main declarations

- `CategoryTheory.normalizedPerverseParity`,
  `CategoryTheory.normalizedPerverseParity_biprod_iff`,
  `CategoryTheory.normalizedPerverseParity_rootPariversity_add_eq`,
  `CategoryTheory.normalizedPerverseParity_coroot_translate_eq`,
  `CategoryTheory.perverseRingelTilting`,
  `CategoryTheory.perverseRingelTilting_iff_forall`,
  `CategoryTheory.perverseRingelTilting_biprod_iff`,
  `CategoryTheory.perverseRingelTilting_biproduct_iff`.
- `CategoryTheory.normalizedPerverseParity_le_perverseRingelTilting`,
  `CategoryTheory.normalizedPerverseParity_iff_perverseRingelTilting`,
  `CategoryTheory.normalizedPerverseParity_eq_perverseRingelTilting`,
  `CategoryTheory.perverseParityTiltingEquivalence`,
  `CategoryTheory.perverseParityTiltingEquivalenceOfAboveBadPrimeBound`,
  `CategoryTheory.goodPrime_and_perverseParityTiltingEquivalence`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits ZeroObject Pretriangulated

/-! ### 1. Normalized perverse parity sheaves and heart Ringel tilting objects -/

section HeartHelpers

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] (t : Triangulated.TStructure C)

private lemma heart_of_retract {X Y : C} (r : Retract X Y) (hY : t.heart Y) : t.heart X := by
  rw [t.mem_heart_iff] at hY ⊢
  obtain ⟨hLE, hGE⟩ := hY
  refine ⟨(t.isLE_iff_orthogonal 0 1 rfl X).mpr fun Z f hZ ↦ ?_,
    (t.isGE_iff_orthogonal (-1) 0 (by omega) X).mpr fun Z f hZ ↦ ?_⟩
  · rw [← Category.id_comp f, ← r.retract, Category.assoc, t.zero (r.r ≫ f) 0 1 (by omega),
      Limits.comp_zero]
  · rw [← Category.comp_id f, ← r.retract, ← Category.assoc, t.zero (f ≫ r.i) (-1) 0 (by omega),
      Limits.zero_comp]

private lemma heart_zero : t.heart (0 : C) :=
  (t.mem_heart_iff 0).mpr ⟨inferInstance, inferInstance⟩

private lemma heart_biprod_iff {X Y : C} [Limits.HasBinaryBiproduct X Y] :
    t.heart (X ⊞ Y) ↔ t.heart X ∧ t.heart Y := by
  refine ⟨fun h ↦ ⟨heart_of_retract t (Limits.BinaryBiproduct.bicone X Y).retract_left h,
      heart_of_retract t (Limits.BinaryBiproduct.bicone X Y).retract_right h⟩, ?_⟩
  rintro ⟨hX, hY⟩
  rw [t.mem_heart_iff] at hX hY ⊢
  obtain ⟨hX_le, hX_ge⟩ := hX
  obtain ⟨hY_le, hY_ge⟩ := hY
  refine ⟨(t.isLE_iff_orthogonal 0 1 rfl (X ⊞ Y)).mpr fun Z f hZ ↦
      Limits.biprod.hom_ext' _ _
        (by simp [t.zero (Limits.biprod.inl ≫ f) 0 1 (by omega)])
        (by simp [t.zero (Limits.biprod.inr ≫ f) 0 1 (by omega)]),
    (t.isGE_iff_orthogonal (-1) 0 (by omega) (X ⊞ Y)).mpr fun Z f hZ ↦
      Limits.biprod.hom_ext _ _
        (by simp [t.zero (f ≫ Limits.biprod.fst) (-1) 0 (by omega)])
        (by simp [t.zero (f ≫ Limits.biprod.snd) (-1) 0 (by omega)])⟩

private lemma heart_biproduct_iff {J : Type*} (F : J → C) [Limits.HasBiproduct F] :
    t.heart (⨁ F) ↔ ∀ j, t.heart (F j) := by
  refine ⟨fun h j ↦ heart_of_retract t
      { i := Limits.biproduct.ι F j
        r := Limits.biproduct.π F j
        retract := Limits.biproduct.ι_π_self F j } h, fun h ↦ ?_⟩
  have hLE : ∀ j, t.IsLE (F j) 0 := fun j ↦ ((t.mem_heart_iff (F j)).mp (h j)).1
  have hGE : ∀ j, t.IsGE (F j) 0 := fun j ↦ ((t.mem_heart_iff (F j)).mp (h j)).2
  exact (t.mem_heart_iff (⨁ F)).mpr
    ⟨(t.isLE_iff_orthogonal 0 1 rfl (⨁ F)).mpr fun Z f hZ ↦
        Limits.biproduct.hom_ext' _ _ fun j ↦
          by simp [t.zero (Limits.biproduct.ι F j ≫ f) 0 1 (by omega)],
      (t.isGE_iff_orthogonal (-1) 0 (by omega) (⨁ F)).mpr fun Z f hZ ↦
        Limits.biproduct.hom_ext _ _ fun j ↦
          by simp [t.zero (f ≫ Limits.biproduct.π F j) (-1) 0 (by omega)]⟩

end HeartHelpers

section NormalizedPerverseParityDefs

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type*} [Category* D] [HasShift D ℤ] {A : Type*} [Category* A] {W : Type*}

/-- Relative to a `t`-structure `t` on `C`, a degree-`0` cohomology functor `H0 : D ⥤ A`,
stratum restriction functors `starRes shriekRes : W → C ⥤ D`, and a pariversity
`dagger : W → ZMod 2`, an object `F : C` is a *normalized perverse `dagger`-parity sheaf* if `F`
lies in `t.heart` and satisfies `IsEvenComplex H0 starRes shriekRes dagger F`. -/
def normalizedPerverseParity (t : Triangulated.TStructure C) (H0 : D ⥤ A)
    (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) : ObjectProperty C :=
  fun F ↦ t.heart F ∧ IsEvenComplex H0 starRes shriekRes dagger F

/-- Definitional unfolding of `CategoryTheory.normalizedPerverseParity`. -/
theorem normalizedPerverseParity_def (t : Triangulated.TStructure C) (H0 : D ⥤ A)
    (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) :
    normalizedPerverseParity t H0 starRes shriekRes dagger =
      fun F ↦ t.heart F ∧ IsEvenComplex H0 starRes shriekRes dagger F :=
  rfl

/-- Membership characterization of `normalizedPerverseParity`. -/
@[simp, grind =]
theorem prop_normalizedPerverseParity_iff (t : Triangulated.TStructure C) (H0 : D ⥤ A)
    (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) (F : C) :
    normalizedPerverseParity t H0 starRes shriekRes dagger F ↔
      t.heart F ∧ IsEvenComplex H0 starRes shriekRes dagger F :=
  Iff.rfl

/-- `normalizedPerverseParity` is closed under categorical retracts. -/
theorem normalizedPerverseParity_of_retract {t : Triangulated.TStructure C} {H0 : D ⥤ A}
    {starRes shriekRes : W → C ⥤ D} {dagger : W → ZMod 2} {F G : C}
    (r : Retract F G) (hG : normalizedPerverseParity t H0 starRes shriekRes dagger G) :
    normalizedPerverseParity t H0 starRes shriekRes dagger F := by
  rw [prop_normalizedPerverseParity_iff] at hG ⊢
  exact ⟨heart_of_retract t r hG.1, hG.2.of_retract r⟩

/-- `normalizedPerverseParity` is stable under retracts. -/
instance instIsStableUnderRetractsNormalizedPerverseParity (t : Triangulated.TStructure C)
    (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) :
    (normalizedPerverseParity t H0 starRes shriekRes dagger).IsStableUnderRetracts :=
  ⟨normalizedPerverseParity_of_retract⟩

/-- `normalizedPerverseParity` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsNormalizedPerverseParity (t : Triangulated.TStructure C)
    (H0 : D ⥤ A) (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) :
    (normalizedPerverseParity t H0 starRes shriekRes dagger).IsClosedUnderIsomorphisms :=
  inferInstance

/-- Isomorphism invariance of `normalizedPerverseParity`. -/
theorem normalizedPerverseParity_congr (t : Triangulated.TStructure C) (H0 : D ⥤ A)
    (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2) {F G : C} (e : F ≅ G) :
    normalizedPerverseParity t H0 starRes shriekRes dagger F ↔
      normalizedPerverseParity t H0 starRes shriekRes dagger G :=
  (normalizedPerverseParity t H0 starRes shriekRes dagger).prop_iff_of_iso e

end NormalizedPerverseParityDefs

section NormalizedPerverseParityAdditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  {A : Type*} [Category* A] [Preadditive A]
  {H0 : D ⥤ A} [H0.Additive] {W : Type*}

/-- The zero object `0 : C` is a normalized perverse `dagger`-parity sheaf when `H0`, `starRes`,
and `shriekRes` are additive. -/
theorem normalizedPerverseParity_zero (t : Triangulated.TStructure C) (H0 : D ⥤ A) [H0.Additive]
    (starRes shriekRes : W → C ⥤ D) [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    (dagger : W → ZMod 2) :
    normalizedPerverseParity t H0 starRes shriekRes dagger (0 : C) :=
  ⟨heart_zero t, isEvenComplex_zero H0 starRes shriekRes dagger⟩

/-- `normalizedPerverseParity` contains the zero object when `H0`, `starRes`, and `shriekRes` are
additive. -/
instance instContainsZeroNormalizedPerverseParity (t : Triangulated.TStructure C)
    (H0 : D ⥤ A) [H0.Additive] (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive] (dagger : W → ZMod 2) :
    (normalizedPerverseParity t H0 starRes shriekRes dagger).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero C,
    normalizedPerverseParity_zero t H0 starRes shriekRes dagger⟩

/-- Binary biproduct characterization of `normalizedPerverseParity`. -/
theorem normalizedPerverseParity_biprod_iff (t : Triangulated.TStructure C)
    (H0 : D ⥤ A) [H0.Additive] (starRes shriekRes : W → C ⥤ D)
    [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive] (dagger : W → ZMod 2)
    (F₁ F₂ : C) [Limits.HasBinaryBiproduct F₁ F₂] :
    normalizedPerverseParity t H0 starRes shriekRes dagger (F₁ ⊞ F₂) ↔
      normalizedPerverseParity t H0 starRes shriekRes dagger F₁ ∧
        normalizedPerverseParity t H0 starRes shriekRes dagger F₂ := by
  rw [prop_normalizedPerverseParity_iff, prop_normalizedPerverseParity_iff,
    prop_normalizedPerverseParity_iff, heart_biprod_iff t, isEvenComplex_biprod_iff]
  exact and_and_and_comm

variable [Limits.HasBinaryBiproducts C] in
/-- Every normalized perverse `dagger`-parity sheaf is a `dagger`-parity complex. -/
theorem normalizedPerverseParity_isParityComplex {t : Triangulated.TStructure C}
    {starRes shriekRes : W → C ⥤ D} [∀ μ, (starRes μ).Additive] [∀ μ, (shriekRes μ).Additive]
    {dagger : W → ZMod 2} {F : C}
    (hF : normalizedPerverseParity t H0 starRes shriekRes dagger F) :
    IsParityComplex H0 starRes shriekRes dagger F :=
  ((prop_normalizedPerverseParity_iff t H0 starRes shriekRes dagger F).mp hF).2.isParityComplex

end NormalizedPerverseParityAdditive

section RootPariversityCorootBridge

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type*} [Category* D] [HasShift D ℤ] {A : Type*} [Category* A]
  {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- Translating the root pariversity character `b.rootPariversity` by any element `x` of the coroot
sublattice `P.corootSpan ℤ` leaves `normalizedPerverseParity` unchanged. -/
theorem normalizedPerverseParity_rootPariversity_add_eq (t : Triangulated.TStructure C)
    (H0 : D ⥤ A) (starRes shriekRes : N → C ⥤ D) (b : P.Base) {x : N}
    (hx : x ∈ P.corootSpan ℤ) :
    normalizedPerverseParity t H0 starRes shriekRes (fun μ ↦ b.rootPariversity (μ + x)) =
      normalizedPerverseParity t H0 starRes shriekRes b.rootPariversity := by
  have hpar : (fun μ ↦ b.rootPariversity (μ + x)) = ⇑b.rootPariversity :=
    funext fun μ ↦ b.rootPariversity_add_of_mem_corootSpan μ hx
  rw [hpar]

/-- Pointwise `iff` form of coroot-shift invariance of `normalizedPerverseParity` in the root
pariversity argument. -/
theorem normalizedPerverseParity_rootPariversity_add_iff (t : Triangulated.TStructure C)
    (H0 : D ⥤ A) (starRes shriekRes : N → C ⥤ D) (b : P.Base) {x : N}
    (hx : x ∈ P.corootSpan ℤ) (F : C) :
    normalizedPerverseParity t H0 starRes shriekRes (fun μ ↦ b.rootPariversity (μ + x)) F ↔
      normalizedPerverseParity t H0 starRes shriekRes b.rootPariversity F := by
  rw [normalizedPerverseParity_rootPariversity_add_eq t H0 starRes shriekRes b hx]

/-- Simultaneous translation of coweight-indexed restriction functors `μ ↦ μ + x` along an element
`x` of the coroot sublattice `P.corootSpan ℤ` preserves
`normalizedPerverseParity` with respect to the unshifted pariversity `b.rootPariversity`. -/
theorem normalizedPerverseParity_coroot_translate_iff (t : Triangulated.TStructure C)
    (H0 : D ⥤ A) (starRes shriekRes : N → C ⥤ D) (b : P.Base) {x : N}
    (hx : x ∈ P.corootSpan ℤ) (F : C) :
    normalizedPerverseParity t H0 (fun μ ↦ starRes (μ + x)) (fun μ ↦ shriekRes (μ + x))
        b.rootPariversity F ↔
      normalizedPerverseParity t H0 starRes shriekRes b.rootPariversity F := by
  simp only [prop_normalizedPerverseParity_iff, isEvenComplex_iff, isStarParity_iff,
    isShriekParity_iff]
  have hx_neg : -x ∈ P.corootSpan ℤ := Submodule.neg_mem _ hx
  refine and_congr_right' (and_congr ?_ ?_)
  · refine ⟨fun h ν ↦ ?_, fun h μ ↦ ?_⟩
    · have hν := h (ν - x)
      have hpar : b.rootPariversity (ν - x) = b.rootPariversity ν := by
        rw [sub_eq_add_neg]
        exact b.rootPariversity_add_of_mem_corootSpan ν hx_neg
      rwa [sub_add_cancel, hpar] at hν
    · rw [← b.rootPariversity_add_of_mem_corootSpan μ hx]
      exact h (μ + x)
  · refine ⟨fun h ν ↦ ?_, fun h μ ↦ ?_⟩
    · have hν := h (ν - x)
      have hpar : b.rootPariversity (ν - x) = b.rootPariversity ν := by
        rw [sub_eq_add_neg]
        exact b.rootPariversity_add_of_mem_corootSpan ν hx_neg
      rwa [sub_add_cancel, hpar] at hν
    · rw [← b.rootPariversity_add_of_mem_corootSpan μ hx]
      exact h (μ + x)

/-- Equality of object properties under coroot-lattice translation of coweight-indexed strata. -/
theorem normalizedPerverseParity_coroot_translate_eq (t : Triangulated.TStructure C)
    (H0 : D ⥤ A) (starRes shriekRes : N → C ⥤ D) (b : P.Base) {x : N}
    (hx : x ∈ P.corootSpan ℤ) :
    normalizedPerverseParity t H0 (fun μ ↦ starRes (μ + x)) (fun μ ↦ shriekRes (μ + x))
        b.rootPariversity =
      normalizedPerverseParity t H0 starRes shriekRes b.rootPariversity :=
  funext fun F ↦
    propext (normalizedPerverseParity_coroot_translate_iff t H0 starRes shriekRes b hx F)

end RootPariversityCorootBridge

section PerverseRingelTilting

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] {W : Type*}

/-- Relative to a `t`-structure `t` on `C` and `W`-indexed standard and costandard families
`Delta Nabla : W → C`, the object property of *perverse Ringel tilting objects* is the intersection
`t.heart ⊓ degOneRingelTilting (ObjectProperty.ofObj Delta) (ObjectProperty.ofObj Nabla)`. -/
def perverseRingelTilting (t : Triangulated.TStructure C) (Delta Nabla : W → C) :
    ObjectProperty C :=
  t.heart ⊓ degOneRingelTilting (ObjectProperty.ofObj Delta) (ObjectProperty.ofObj Nabla)

/-- Definitional unfolding of `CategoryTheory.perverseRingelTilting`. -/
theorem perverseRingelTilting_def (t : Triangulated.TStructure C) (Delta Nabla : W → C) :
    perverseRingelTilting t Delta Nabla =
      t.heart ⊓ degOneRingelTilting (ObjectProperty.ofObj Delta) (ObjectProperty.ofObj Nabla) :=
  rfl

/-- Membership characterization of `perverseRingelTilting`. -/
@[simp, grind =]
theorem prop_perverseRingelTilting_iff (t : Triangulated.TStructure C) (Delta Nabla : W → C)
    (F : C) :
    perverseRingelTilting t Delta Nabla F ↔
      t.heart F ∧
        degOneRingelTilting (ObjectProperty.ofObj Delta) (ObjectProperty.ofObj Nabla) F :=
  Iff.rfl

/-- Stratumwise characterization of `perverseRingelTilting`: an object `F` is perverse Ringel
tilting relative to `(Delta, Nabla)` iff `t.heart F` holds and every morphism
`F ⟶ (Nabla μ)⟦1⟧` and `Delta μ ⟶ F⟦1⟧` vanishes for all `μ : W`. -/
theorem perverseRingelTilting_iff_forall (t : Triangulated.TStructure C) (Delta Nabla : W → C)
    (F : C) :
    perverseRingelTilting t Delta Nabla F ↔
      t.heart F ∧
        (∀ (μ : W) (f : F ⟶ (Nabla μ)⟦(1 : ℤ)⟧), f = 0) ∧
        (∀ (μ : W) (g : Delta μ ⟶ F⟦(1 : ℤ)⟧), g = 0) := by
  rw [prop_perverseRingelTilting_iff, prop_degOneRingelTilting_iff,
    prop_degOneStandardCriterion_iff, prop_degOneCostandardCriterion_iff]
  refine and_congr_right' (and_congr ?_ ?_)
  · exact ⟨fun h μ f ↦ h (ObjectProperty.ofObj_apply Nabla μ) f,
      by rintro h _ ⟨μ⟩ f; exact h μ f⟩
  · exact ⟨fun h μ g ↦ h (ObjectProperty.ofObj_apply Delta μ) g,
      by rintro h _ ⟨μ⟩ g; exact h μ g⟩

/-- `perverseRingelTilting` is closed under categorical retracts. -/
theorem perverseRingelTilting_of_retract {t : Triangulated.TStructure C} {Delta Nabla : W → C}
    {F G : C} (r : Retract F G) (hG : perverseRingelTilting t Delta Nabla G) :
    perverseRingelTilting t Delta Nabla F := by
  rw [prop_perverseRingelTilting_iff] at hG ⊢
  exact ⟨heart_of_retract t r hG.1, degOneRingelTilting_of_retract r hG.2⟩

/-- `perverseRingelTilting` is stable under retracts. -/
instance instIsStableUnderRetractsPerverseRingelTilting (t : Triangulated.TStructure C)
    (Delta Nabla : W → C) :
    (perverseRingelTilting t Delta Nabla).IsStableUnderRetracts :=
  ⟨perverseRingelTilting_of_retract⟩

/-- `perverseRingelTilting` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsPerverseRingelTilting (t : Triangulated.TStructure C)
    (Delta Nabla : W → C) :
    (perverseRingelTilting t Delta Nabla).IsClosedUnderIsomorphisms :=
  inferInstance

/-- Isomorphism invariance of `perverseRingelTilting`. -/
theorem perverseRingelTilting_congr (t : Triangulated.TStructure C) (Delta Nabla : W → C)
    {F G : C} (e : F ≅ G) :
    perverseRingelTilting t Delta Nabla F ↔ perverseRingelTilting t Delta Nabla G :=
  (perverseRingelTilting t Delta Nabla).prop_iff_of_iso e

/-- The zero object `0 : C` is a perverse Ringel tilting object. -/
theorem perverseRingelTilting_zero (t : Triangulated.TStructure C) (Delta Nabla : W → C) :
    perverseRingelTilting t Delta Nabla (0 : C) :=
  ⟨heart_zero t, degOneRingelTilting_of_isZero (Limits.isZero_zero C)⟩

/-- `perverseRingelTilting` contains the zero object. -/
instance instContainsZeroPerverseRingelTilting (t : Triangulated.TStructure C)
    (Delta Nabla : W → C) :
    (perverseRingelTilting t Delta Nabla).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero C, perverseRingelTilting_zero t Delta Nabla⟩

/-- Binary biproduct characterization of `perverseRingelTilting`. -/
theorem perverseRingelTilting_biprod_iff (t : Triangulated.TStructure C) (Delta Nabla : W → C)
    {F₁ F₂ : C} [Limits.HasBinaryBiproduct F₁ F₂] :
    perverseRingelTilting t Delta Nabla (F₁ ⊞ F₂) ↔
      perverseRingelTilting t Delta Nabla F₁ ∧ perverseRingelTilting t Delta Nabla F₂ := by
  rw [prop_perverseRingelTilting_iff, prop_perverseRingelTilting_iff,
    prop_perverseRingelTilting_iff, heart_biprod_iff t, degOneRingelTilting_biprod_iff]
  exact and_and_and_comm

/-- Finite biproduct characterization of `perverseRingelTilting`. -/
theorem perverseRingelTilting_biproduct_iff (t : Triangulated.TStructure C) (Delta Nabla : W → C)
    {J : Type*} [Finite J] (F : J → C) [Limits.HasBiproduct F] :
    perverseRingelTilting t Delta Nabla (⨁ F) ↔
      ∀ j, perverseRingelTilting t Delta Nabla (F j) := by
  rw [prop_perverseRingelTilting_iff, heart_biproduct_iff t, degOneRingelTilting_biproduct_iff,
    ← forall_and]
  rfl

end PerverseRingelTilting

/-! ### 2. The perverse parity--tilting equivalence and good-prime specialization -/

section ParityTiltingEquivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type*} [Category* D] [HasShift D ℤ] {A : Type*} [Category* A] {W : Type*}
  (t : Triangulated.TStructure C) (H0 : D ⥤ A)
  (starRes shriekRes : W → C ⥤ D) (dagger : W → ZMod 2)

/-- **Perverse parity implies Ringel tilting**: given distinguished costandard and standard
truncation triangles `Nabla μ ⟶ P μ ⟶ tailA μ ⟶ (Nabla μ)⟦1⟧` (`t.IsGE (tailA μ) 1`) and
`tailB μ ⟶ Q μ ⟶ Delta μ ⟶ (tailB μ)⟦1⟧` (`t.IsLE (tailB μ) (-1)`) together with degree-`1`
parity-orthogonality against `P μ` and `Q μ` on `t.heart`, every normalized perverse `dagger`-parity
sheaf is a perverse Ringel tilting object. -/
theorem normalizedPerverseParity_le_perverseRingelTilting
    {Delta Nabla P tailA tailB Q : W → C} {ι : ∀ μ, Nabla μ ⟶ P μ} {π : ∀ μ, P μ ⟶ tailA μ}
    {δ : ∀ μ, tailA μ ⟶ (Nabla μ)⟦(1 : ℤ)⟧} {j : ∀ μ, tailB μ ⟶ Q μ} {p : ∀ μ, Q μ ⟶ Delta μ}
    {η : ∀ μ, Delta μ ⟶ (tailB μ)⟦(1 : ℤ)⟧}
    (hCostd : ∀ μ, Triangle.mk (ι μ) (π μ) (δ μ) ∈ distTriang C)
    (hStd : ∀ μ, Triangle.mk (j μ) (p μ) (η μ) ∈ distTriang C)
    [∀ μ, t.IsGE (tailA μ) 1] [∀ μ, t.IsLE (tailB μ) (-1)]
    (hStarOrth : ∀ ⦃F : C⦄, t.heart F → IsStarParity H0 starRes dagger F →
      ∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0)
    (hShriekOrth : ∀ ⦃F : C⦄, t.heart F → IsShriekParity H0 shriekRes dagger F →
      ∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0) :
    normalizedPerverseParity t H0 starRes shriekRes dagger ≤
      perverseRingelTilting t Delta Nabla := by
  intro F hF
  rw [prop_normalizedPerverseParity_iff, isEvenComplex_iff] at hF
  obtain ⟨hHeart, hStar, hShriek⟩ := hF
  rw [perverseRingelTilting_iff_forall]
  refine ⟨hHeart, fun μ f ↦ ?_, fun μ g ↦ ?_⟩
  · exact eq_zero_of_costandard_trunc_shift_one_of_heart t (hCostd μ) hHeart
      (hStarOrth hHeart hStar μ) f
  · exact eq_zero_of_standard_trunc_shift_one_of_heart t (hStd μ) hHeart
      (hShriekOrth hHeart hShriek μ) g

/-- Under the even-tail bounds `t.IsGE (tailA μ) 2` and `t.IsLE (tailB μ) (-2)` and the stalk
detection hypotheses on `t.heart`, every perverse Ringel tilting object is a normalized perverse
`dagger`-parity sheaf. -/
theorem perverseRingelTilting_le_normalizedPerverseParity
    {Delta Nabla P tailA tailB Q : W → C} {ι : ∀ μ, Nabla μ ⟶ P μ} {π : ∀ μ, P μ ⟶ tailA μ}
    {δ : ∀ μ, tailA μ ⟶ (Nabla μ)⟦(1 : ℤ)⟧} {j : ∀ μ, tailB μ ⟶ Q μ} {p : ∀ μ, Q μ ⟶ Delta μ}
    {η : ∀ μ, Delta μ ⟶ (tailB μ)⟦(1 : ℤ)⟧}
    (hCostd : ∀ μ, Triangle.mk (ι μ) (π μ) (δ μ) ∈ distTriang C)
    (hStd : ∀ μ, Triangle.mk (j μ) (p μ) (η μ) ∈ distTriang C)
    [∀ μ, t.IsGE (tailA μ) 2] [∀ μ, t.IsLE (tailB μ) (-2)]
    (hStarDetect : ∀ ⦃F : C⦄, t.heart F →
      (∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0) → IsStarParity H0 starRes dagger F)
    (hShriekDetect : ∀ ⦃F : C⦄, t.heart F →
      (∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0) → IsShriekParity H0 shriekRes dagger F) :
    perverseRingelTilting t Delta Nabla ≤
      normalizedPerverseParity t H0 starRes shriekRes dagger := by
  intro F hF
  rw [perverseRingelTilting_iff_forall] at hF
  obtain ⟨hHeart, hNabla, hDelta⟩ := hF
  have : t.IsLE F 0 := ((t.mem_heart_iff F).mp hHeart).1
  have : t.IsGE F 0 := ((t.mem_heart_iff F).mp hHeart).2
  have hP0 : ∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0 := fun μ ↦
    (forall_eq_zero_costandard_trunc_shift_one_iff t (hCostd μ) F).mp (hNabla μ)
  have hQ0 : ∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0 := fun μ ↦
    (forall_eq_zero_standard_trunc_shift_one_iff t (hStd μ) F).mp (hDelta μ)
  rw [prop_normalizedPerverseParity_iff, isEvenComplex_iff]
  exact ⟨hHeart, hStarDetect hHeart hP0, hShriekDetect hHeart hQ0⟩

/-- **Pointwise perverse parity--tilting equivalence**: under even-tail bounds `t.IsGE (tailA μ) 2`
and `t.IsLE (tailB μ) (-2)` together with forward parity-orthogonality and stalk detection on
`t.heart`, an object `F : C` is a normalized perverse `dagger`-parity sheaf if and only if it is a
perverse Ringel tilting object. -/
theorem normalizedPerverseParity_iff_perverseRingelTilting
    {Delta Nabla P tailA tailB Q : W → C} {ι : ∀ μ, Nabla μ ⟶ P μ} {π : ∀ μ, P μ ⟶ tailA μ}
    {δ : ∀ μ, tailA μ ⟶ (Nabla μ)⟦(1 : ℤ)⟧} {j : ∀ μ, tailB μ ⟶ Q μ} {p : ∀ μ, Q μ ⟶ Delta μ}
    {η : ∀ μ, Delta μ ⟶ (tailB μ)⟦(1 : ℤ)⟧}
    (hCostd : ∀ μ, Triangle.mk (ι μ) (π μ) (δ μ) ∈ distTriang C)
    (hStd : ∀ μ, Triangle.mk (j μ) (p μ) (η μ) ∈ distTriang C)
    [∀ μ, t.IsGE (tailA μ) 2] [∀ μ, t.IsLE (tailB μ) (-2)]
    (hStarOrth : ∀ ⦃F : C⦄, t.heart F → IsStarParity H0 starRes dagger F →
      ∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0)
    (hShriekOrth : ∀ ⦃F : C⦄, t.heart F → IsShriekParity H0 shriekRes dagger F →
      ∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0)
    (hStarDetect : ∀ ⦃F : C⦄, t.heart F →
      (∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0) → IsStarParity H0 starRes dagger F)
    (hShriekDetect : ∀ ⦃F : C⦄, t.heart F →
      (∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0) → IsShriekParity H0 shriekRes dagger F)
    (F : C) :
    normalizedPerverseParity t H0 starRes shriekRes dagger F ↔
      perverseRingelTilting t Delta Nabla F := by
  have : ∀ μ, t.IsGE (tailA μ) 1 := fun μ ↦ t.isGE_of_ge (tailA μ) 1 2 (by omega)
  have : ∀ μ, t.IsLE (tailB μ) (-1) := fun μ ↦ t.isLE_of_le (tailB μ) (-2) (-1) (by omega)
  exact ⟨fun hF ↦ normalizedPerverseParity_le_perverseRingelTilting t H0 starRes shriekRes dagger
      hCostd hStd hStarOrth hShriekOrth F hF,
    fun hF ↦ perverseRingelTilting_le_normalizedPerverseParity t H0 starRes shriekRes dagger
      hCostd hStd hStarDetect hShriekDetect F hF⟩

/-- Equality of the object properties `normalizedPerverseParity` and `perverseRingelTilting` under
even-tail truncation bounds and stalk detection. -/
theorem normalizedPerverseParity_eq_perverseRingelTilting
    {Delta Nabla P tailA tailB Q : W → C} {ι : ∀ μ, Nabla μ ⟶ P μ} {π : ∀ μ, P μ ⟶ tailA μ}
    {δ : ∀ μ, tailA μ ⟶ (Nabla μ)⟦(1 : ℤ)⟧} {j : ∀ μ, tailB μ ⟶ Q μ} {p : ∀ μ, Q μ ⟶ Delta μ}
    {η : ∀ μ, Delta μ ⟶ (tailB μ)⟦(1 : ℤ)⟧}
    (hCostd : ∀ μ, Triangle.mk (ι μ) (π μ) (δ μ) ∈ distTriang C)
    (hStd : ∀ μ, Triangle.mk (j μ) (p μ) (η μ) ∈ distTriang C)
    [∀ μ, t.IsGE (tailA μ) 2] [∀ μ, t.IsLE (tailB μ) (-2)]
    (hStarOrth : ∀ ⦃F : C⦄, t.heart F → IsStarParity H0 starRes dagger F →
      ∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0)
    (hShriekOrth : ∀ ⦃F : C⦄, t.heart F → IsShriekParity H0 shriekRes dagger F →
      ∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0)
    (hStarDetect : ∀ ⦃F : C⦄, t.heart F →
      (∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0) → IsStarParity H0 starRes dagger F)
    (hShriekDetect : ∀ ⦃F : C⦄, t.heart F →
      (∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0) → IsShriekParity H0 shriekRes dagger F) :
    normalizedPerverseParity t H0 starRes shriekRes dagger =
      perverseRingelTilting t Delta Nabla :=
  funext fun F ↦ propext (normalizedPerverseParity_iff_perverseRingelTilting t H0 starRes shriekRes
    dagger hCostd hStd hStarOrth hShriekOrth hStarDetect hShriekDetect F)

/-- **Canonical full-subcategory equivalence** between normalized perverse `dagger`-parity sheaves
and perverse Ringel tilting objects in `C`, acting as the identity on underlying objects and
morphisms with identity unit and counit isomorphisms. -/
def perverseParityTiltingEquivalence
    {Delta Nabla P tailA tailB Q : W → C} {ι : ∀ μ, Nabla μ ⟶ P μ} {π : ∀ μ, P μ ⟶ tailA μ}
    {δ : ∀ μ, tailA μ ⟶ (Nabla μ)⟦(1 : ℤ)⟧} {j : ∀ μ, tailB μ ⟶ Q μ} {p : ∀ μ, Q μ ⟶ Delta μ}
    {η : ∀ μ, Delta μ ⟶ (tailB μ)⟦(1 : ℤ)⟧}
    (hCostd : ∀ μ, Triangle.mk (ι μ) (π μ) (δ μ) ∈ distTriang C)
    (hStd : ∀ μ, Triangle.mk (j μ) (p μ) (η μ) ∈ distTriang C)
    [∀ μ, t.IsGE (tailA μ) 2] [∀ μ, t.IsLE (tailB μ) (-2)]
    (hStarOrth : ∀ ⦃F : C⦄, t.heart F → IsStarParity H0 starRes dagger F →
      ∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0)
    (hShriekOrth : ∀ ⦃F : C⦄, t.heart F → IsShriekParity H0 shriekRes dagger F →
      ∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0)
    (hStarDetect : ∀ ⦃F : C⦄, t.heart F →
      (∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0) → IsStarParity H0 starRes dagger F)
    (hShriekDetect : ∀ ⦃F : C⦄, t.heart F →
      (∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0) → IsShriekParity H0 shriekRes dagger F) :
    (normalizedPerverseParity t H0 starRes shriekRes dagger).FullSubcategory ≌
      (perverseRingelTilting t Delta Nabla).FullSubcategory where
  functor :=
    have : ∀ μ, t.IsGE (tailA μ) 1 := fun μ ↦ t.isGE_of_ge (tailA μ) 1 2 (by omega)
    have : ∀ μ, t.IsLE (tailB μ) (-1) := fun μ ↦ t.isLE_of_le (tailB μ) (-2) (-1) (by omega)
    ObjectProperty.ιOfLE (normalizedPerverseParity_le_perverseRingelTilting t H0 starRes shriekRes
      dagger hCostd hStd hStarOrth hShriekOrth)
  inverse :=
    ObjectProperty.ιOfLE (perverseRingelTilting_le_normalizedPerverseParity t H0 starRes shriekRes
      dagger hCostd hStd hStarDetect hShriekDetect)
  unitIso := Iso.refl _
  counitIso := Iso.refl _

section EquivalenceSimp

variable {Delta Nabla P tailA tailB Q : W → C}
  {ι : ∀ μ, Nabla μ ⟶ P μ} {π : ∀ μ, P μ ⟶ tailA μ} {δ : ∀ μ, tailA μ ⟶ (Nabla μ)⟦(1 : ℤ)⟧}
  {j : ∀ μ, tailB μ ⟶ Q μ} {p : ∀ μ, Q μ ⟶ Delta μ} {η : ∀ μ, Delta μ ⟶ (tailB μ)⟦(1 : ℤ)⟧}
  (hCostd : ∀ μ, Triangle.mk (ι μ) (π μ) (δ μ) ∈ distTriang C)
  (hStd : ∀ μ, Triangle.mk (j μ) (p μ) (η μ) ∈ distTriang C)
  [∀ μ, t.IsGE (tailA μ) 2] [∀ μ, t.IsLE (tailB μ) (-2)]
  (hStarOrth : ∀ ⦃F : C⦄, t.heart F → IsStarParity H0 starRes dagger F →
    ∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0)
  (hShriekOrth : ∀ ⦃F : C⦄, t.heart F → IsShriekParity H0 shriekRes dagger F →
    ∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0)
  (hStarDetect : ∀ ⦃F : C⦄, t.heart F →
    (∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0) → IsStarParity H0 starRes dagger F)
  (hShriekDetect : ∀ ⦃F : C⦄, t.heart F →
    (∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0) → IsShriekParity H0 shriekRes dagger F)

/-- The forward functor of `perverseParityTiltingEquivalence` acts as the identity on underlying
objects. -/
@[simp]
theorem perverseParityTiltingEquivalence_functor_obj_obj
    (X : (normalizedPerverseParity t H0 starRes shriekRes dagger).FullSubcategory) :
    ((perverseParityTiltingEquivalence t H0 starRes shriekRes dagger hCostd hStd
      hStarOrth hShriekOrth hStarDetect hShriekDetect).functor.obj X).obj = X.obj :=
  rfl

/-- The forward functor of `perverseParityTiltingEquivalence` acts as the identity on underlying
morphisms. -/
@[simp]
theorem perverseParityTiltingEquivalence_functor_map_hom
    {X Y : (normalizedPerverseParity t H0 starRes shriekRes dagger).FullSubcategory}
    (f : X ⟶ Y) :
    ((perverseParityTiltingEquivalence t H0 starRes shriekRes dagger hCostd hStd
      hStarOrth hShriekOrth hStarDetect hShriekDetect).functor.map f).hom = f.hom :=
  rfl

/-- The inverse functor of `perverseParityTiltingEquivalence` acts as the identity on underlying
objects. -/
@[simp]
theorem perverseParityTiltingEquivalence_inverse_obj_obj
    (X : (perverseRingelTilting t Delta Nabla).FullSubcategory) :
    ((perverseParityTiltingEquivalence t H0 starRes shriekRes dagger hCostd hStd
      hStarOrth hShriekOrth hStarDetect hShriekDetect).inverse.obj X).obj = X.obj :=
  rfl

/-- The inverse functor of `perverseParityTiltingEquivalence` acts as the identity on underlying
morphisms. -/
@[simp]
theorem perverseParityTiltingEquivalence_inverse_map_hom
    {X Y : (perverseRingelTilting t Delta Nabla).FullSubcategory} (f : X ⟶ Y) :
    ((perverseParityTiltingEquivalence t H0 starRes shriekRes dagger hCostd hStd
      hStarOrth hShriekOrth hStarDetect hShriekDetect).inverse.map f).hom = f.hom :=
  rfl

/-- The unit isomorphism of `perverseParityTiltingEquivalence` is `Iso.refl _`. -/
@[simp]
theorem perverseParityTiltingEquivalence_unitIso :
    (perverseParityTiltingEquivalence t H0 starRes shriekRes dagger hCostd hStd
      hStarOrth hShriekOrth hStarDetect hShriekDetect).unitIso = Iso.refl _ :=
  rfl

/-- The counit isomorphism of `perverseParityTiltingEquivalence` is `Iso.refl _`. -/
@[simp]
theorem perverseParityTiltingEquivalence_counitIso :
    (perverseParityTiltingEquivalence t H0 starRes shriekRes dagger hCostd hStd
      hStarOrth hShriekOrth hStarDetect hShriekDetect).counitIso = Iso.refl _ :=
  rfl

end EquivalenceSimp

/-- Explicit full-subcategory equivalence between normalized perverse `dagger`-parity sheaves and
perverse Ringel tilting objects when `ℓ` lies strictly above `groupBadPrimeBound Sigma` and
`IsAboveBadPrimeBound Sigma ℓ` implies the Juteau--Mautner--Williamson even-tail and detection
conditions. -/
def perverseParityTiltingEquivalenceOfAboveBadPrimeBound
    {Sigma : Finset TauCeti.DynkinType} {ℓ : ℕ}
    (hBound : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ)
    {Delta Nabla P tailA tailB Q : W → C} {ι : ∀ μ, Nabla μ ⟶ P μ} {π : ∀ μ, P μ ⟶ tailA μ}
    {δ : ∀ μ, tailA μ ⟶ (Nabla μ)⟦(1 : ℤ)⟧} {j : ∀ μ, tailB μ ⟶ Q μ} {p : ∀ μ, Q μ ⟶ Delta μ}
    {η : ∀ μ, Delta μ ⟶ (tailB μ)⟦(1 : ℤ)⟧}
    (hCostd : ∀ μ, Triangle.mk (ι μ) (π μ) (δ μ) ∈ distTriang C)
    (hStd : ∀ μ, Triangle.mk (j μ) (p μ) (η μ) ∈ distTriang C)
    (hTailA : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ → ∀ μ, t.IsGE (tailA μ) 2)
    (hTailB : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ → ∀ μ, t.IsLE (tailB μ) (-2))
    (hStarOrth : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ →
      ∀ ⦃F : C⦄, t.heart F → IsStarParity H0 starRes dagger F →
        ∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0)
    (hShriekOrth : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ →
      ∀ ⦃F : C⦄, t.heart F → IsShriekParity H0 shriekRes dagger F →
        ∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0)
    (hStarDetect : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ →
      ∀ ⦃F : C⦄, t.heart F →
        (∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0) → IsStarParity H0 starRes dagger F)
    (hShriekDetect : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ →
      ∀ ⦃F : C⦄, t.heart F →
        (∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0) → IsShriekParity H0 shriekRes dagger F) :
    (normalizedPerverseParity t H0 starRes shriekRes dagger).FullSubcategory ≌
      (perverseRingelTilting t Delta Nabla).FullSubcategory :=
  have : ∀ μ, t.IsGE (tailA μ) 2 := hTailA hBound
  have : ∀ μ, t.IsLE (tailB μ) (-2) := hTailB hBound
  perverseParityTiltingEquivalence t H0 starRes shriekRes dagger hCostd hStd
    (hStarOrth hBound) (hShriekOrth hBound) (hStarDetect hBound) (hShriekDetect hBound)

section GoodPrimeSimp

variable {Sigma : Finset TauCeti.DynkinType} {ℓ : ℕ}
  (hBound : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ)
  {Delta Nabla P tailA tailB Q : W → C}
  {ι : ∀ μ, Nabla μ ⟶ P μ} {π : ∀ μ, P μ ⟶ tailA μ} {δ : ∀ μ, tailA μ ⟶ (Nabla μ)⟦(1 : ℤ)⟧}
  {j : ∀ μ, tailB μ ⟶ Q μ} {p : ∀ μ, Q μ ⟶ Delta μ} {η : ∀ μ, Delta μ ⟶ (tailB μ)⟦(1 : ℤ)⟧}
  (hCostd : ∀ μ, Triangle.mk (ι μ) (π μ) (δ μ) ∈ distTriang C)
  (hStd : ∀ μ, Triangle.mk (j μ) (p μ) (η μ) ∈ distTriang C)
  (hTailA : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ → ∀ μ, t.IsGE (tailA μ) 2)
  (hTailB : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ → ∀ μ, t.IsLE (tailB μ) (-2))
  (hStarOrth : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ →
    ∀ ⦃F : C⦄, t.heart F → IsStarParity H0 starRes dagger F →
      ∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0)
  (hShriekOrth : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ →
    ∀ ⦃F : C⦄, t.heart F → IsShriekParity H0 shriekRes dagger F →
      ∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0)
  (hStarDetect : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ →
    ∀ ⦃F : C⦄, t.heart F →
      (∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0) → IsStarParity H0 starRes dagger F)
  (hShriekDetect : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ →
    ∀ ⦃F : C⦄, t.heart F →
      (∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0) → IsShriekParity H0 shriekRes dagger F)

/-- The forward functor of `perverseParityTiltingEquivalenceOfAboveBadPrimeBound` acts as the
identity on underlying objects. -/
@[simp]
theorem perverseParityTiltingEquivalenceOfAboveBadPrimeBound_functor_obj_obj
    (X : (normalizedPerverseParity t H0 starRes shriekRes dagger).FullSubcategory) :
    ((perverseParityTiltingEquivalenceOfAboveBadPrimeBound t H0 starRes shriekRes dagger hBound
      hCostd hStd hTailA hTailB hStarOrth hShriekOrth hStarDetect
      hShriekDetect).functor.obj X).obj = X.obj :=
  rfl

/-- The forward functor of `perverseParityTiltingEquivalenceOfAboveBadPrimeBound` acts as the
identity on underlying morphisms. -/
@[simp]
theorem perverseParityTiltingEquivalenceOfAboveBadPrimeBound_functor_map_hom
    {X Y : (normalizedPerverseParity t H0 starRes shriekRes dagger).FullSubcategory}
    (f : X ⟶ Y) :
    ((perverseParityTiltingEquivalenceOfAboveBadPrimeBound t H0 starRes shriekRes dagger hBound
      hCostd hStd hTailA hTailB hStarOrth hShriekOrth hStarDetect
      hShriekDetect).functor.map f).hom = f.hom :=
  rfl

/-- The inverse functor of `perverseParityTiltingEquivalenceOfAboveBadPrimeBound` acts as the
identity on underlying objects. -/
@[simp]
theorem perverseParityTiltingEquivalenceOfAboveBadPrimeBound_inverse_obj_obj
    (X : (perverseRingelTilting t Delta Nabla).FullSubcategory) :
    ((perverseParityTiltingEquivalenceOfAboveBadPrimeBound t H0 starRes shriekRes dagger hBound
      hCostd hStd hTailA hTailB hStarOrth hShriekOrth hStarDetect
      hShriekDetect).inverse.obj X).obj = X.obj :=
  rfl

/-- The inverse functor of `perverseParityTiltingEquivalenceOfAboveBadPrimeBound` acts as the
identity on underlying morphisms. -/
@[simp]
theorem perverseParityTiltingEquivalenceOfAboveBadPrimeBound_inverse_map_hom
    {X Y : (perverseRingelTilting t Delta Nabla).FullSubcategory} (f : X ⟶ Y) :
    ((perverseParityTiltingEquivalenceOfAboveBadPrimeBound t H0 starRes shriekRes dagger hBound
      hCostd hStd hTailA hTailB hStarOrth hShriekOrth hStarDetect
      hShriekDetect).inverse.map f).hom = f.hom :=
  rfl

end GoodPrimeSimp

/-- **Good-prime modular synthesis**: for any finite set `Sigma` of valid Dynkin types and any
`ℓ : ℕ` satisfying `TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ`, every `Φ ∈ Sigma` satisfies
the numerical good-prime bound `Φ.IsGoodPrimeBound ℓ` (and `Φ.IsGoodCharacteristic ℓ` whenever
`Nat.Prime ℓ`), and under conditional Juteau--Mautner--Williamson even-tail and detection
hypotheses, `normalizedPerverseParity` coincides with `perverseRingelTilting` and induces an
equivalence of full subcategories. -/
theorem goodPrime_and_perverseParityTiltingEquivalence
    {Sigma : Finset TauCeti.DynkinType} {ℓ : ℕ}
    (hValid : ∀ Φ ∈ Sigma, Φ.Valid)
    (hBound : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ)
    {Delta Nabla P tailA tailB Q : W → C} {ι : ∀ μ, Nabla μ ⟶ P μ} {π : ∀ μ, P μ ⟶ tailA μ}
    {δ : ∀ μ, tailA μ ⟶ (Nabla μ)⟦(1 : ℤ)⟧} {j : ∀ μ, tailB μ ⟶ Q μ} {p : ∀ μ, Q μ ⟶ Delta μ}
    {η : ∀ μ, Delta μ ⟶ (tailB μ)⟦(1 : ℤ)⟧}
    (hCostd : ∀ μ, Triangle.mk (ι μ) (π μ) (δ μ) ∈ distTriang C)
    (hStd : ∀ μ, Triangle.mk (j μ) (p μ) (η μ) ∈ distTriang C)
    (hTailA : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ → ∀ μ, t.IsGE (tailA μ) 2)
    (hTailB : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ → ∀ μ, t.IsLE (tailB μ) (-2))
    (hStarOrth : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ →
      ∀ ⦃F : C⦄, t.heart F → IsStarParity H0 starRes dagger F →
        ∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0)
    (hShriekOrth : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ →
      ∀ ⦃F : C⦄, t.heart F → IsShriekParity H0 shriekRes dagger F →
        ∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0)
    (hStarDetect : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ →
      ∀ ⦃F : C⦄, t.heart F →
        (∀ (μ : W) (h : F ⟶ (P μ)⟦(1 : ℤ)⟧), h = 0) → IsStarParity H0 starRes dagger F)
    (hShriekDetect : TauCeti.DynkinType.IsAboveBadPrimeBound Sigma ℓ →
      ∀ ⦃F : C⦄, t.heart F →
        (∀ (μ : W) (h : Q μ ⟶ F⟦(1 : ℤ)⟧), h = 0) → IsShriekParity H0 shriekRes dagger F) :
    (∀ Φ ∈ Sigma, Φ.IsGoodPrimeBound ℓ) ∧
      (Nat.Prime ℓ → ∀ Φ ∈ Sigma, Φ.IsGoodCharacteristic ℓ) ∧
      normalizedPerverseParity t H0 starRes shriekRes dagger =
        perverseRingelTilting t Delta Nabla ∧
      Nonempty
        ((normalizedPerverseParity t H0 starRes shriekRes dagger).FullSubcategory ≌
          (perverseRingelTilting t Delta Nabla).FullSubcategory) := by
  have : ∀ μ, t.IsGE (tailA μ) 2 := hTailA hBound
  have : ∀ μ, t.IsLE (tailB μ) (-2) := hTailB hBound
  refine ⟨hBound.forall_isGoodPrimeBound hValid,
    fun hPrime ↦ hBound.forall_isGoodCharacteristic hPrime hValid,
    normalizedPerverseParity_eq_perverseRingelTilting t H0 starRes shriekRes dagger hCostd hStd
      (hStarOrth hBound) (hShriekOrth hBound) (hStarDetect hBound) (hShriekDetect hBound),
    ⟨perverseParityTiltingEquivalenceOfAboveBadPrimeBound t H0 starRes shriekRes dagger hBound
      hCostd hStd hTailA hTailB hStarOrth hShriekOrth hStarDetect hShriekDetect⟩⟩

end ParityTiltingEquivalence

end CategoryTheory
