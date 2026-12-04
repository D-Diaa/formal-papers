module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Balmer
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.CategoryTheory.Triangulated.Orthogonal

import PaperLib.CategoryTheory.Localization.ObjectProperty.Orthogonal
import PaperLib.CategoryTheory.Triangulated.TriangleFunctor
import PaperLib.RepresentationTheory.SiltingMutation.Defs

/-!
# Central Coefficient Torsion and Localization in Pretriangulated Categories

This module develops central coefficient torsion, $S$-local objects, and scalar multiplication
cone classes in preadditive and pretriangulated categories relative to a multiplicative submonoid
`S : Submonoid ℤ`, together with domain-authentic `[Nontrivial]` witnesses on
`HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)` at `Submonoid.powers (2 : ℤ)`.

Given a preadditive category `C` and `S : Submonoid ℤ`, `ObjectProperty.isStrictlyTorsion S`
consists of objects annihilated by some scalar `s ∈ S` (`s • 𝟙 X = 0`), and
`ObjectProperty.isLocalCoeff S` consists of $S$-local (uniquely $S$-divisible) objects where
`s • 𝟙 X` is an isomorphism for every `s ∈ S`. When `C` is pretriangulated,
`ObjectProperty.scalarConeClass S` ($\mathcal{K}_S$) is the isomorphism-closed class of objects
isomorphic to the third vertex of a distinguished scalar triangle `X ⟶[s • 𝟙 X] X ⟶ Z' ⟶ X⟦1⟧`
with `s ∈ S`. We show that every object of `scalarConeClass S` is annihilated by `s ^ 2`, identify
`(scalarConeClass S).retractClosure = isStrictlyTorsion S` and
`isLocalCoeff S = (scalarConeClass S).rightOrthogonal = (isStrictlyTorsion S).rightOrthogonal`, and
deduce that both `isStrictlyTorsion S` and `isLocalCoeff S` are thick triangulated subcategories.

## Main declarations

- `CategoryTheory.ObjectProperty.isStrictlyTorsion`,
  `CategoryTheory.ObjectProperty.isStrictlyTorsion_mono`,
  `CategoryTheory.ObjectProperty.isStrictlyTorsion_bot`,
  `CategoryTheory.ObjectProperty.isLocalCoeff`,
  `CategoryTheory.ObjectProperty.isLocalCoeff_anti`,
  `CategoryTheory.ObjectProperty.isLocalCoeff_bot`,
  `CategoryTheory.ObjectProperty.scalarConeClass`,
  `CategoryTheory.ObjectProperty.instIsClosedUnderIsomorphismsScalarConeClass`,
  `CategoryTheory.ObjectProperty.instIsStableUnderShiftScalarConeClass`: central coefficient
  torsion, $S$-local objects, and shift-stable scalar multiplication cone classes.
- `CategoryTheory.ObjectProperty.sq_zsmul_id_eq_zero_of_distTriang_scalar`,
  `CategoryTheory.ObjectProperty.scalarConeClass_le_isStrictlyTorsion`,
  `CategoryTheory.ObjectProperty.exists_retract_scalarConeClass_of_isStrictlyTorsion`,
  `CategoryTheory.ObjectProperty.retractClosure_scalarConeClass`,
  `CategoryTheory.ObjectProperty.instIsStableUnderRetractsIsStrictlyTorsion`,
  `CategoryTheory.ObjectProperty.instIsTriangulatedIsStrictlyTorsion`,
  `CategoryTheory.ObjectProperty.instIsThickIsStrictlyTorsion`,
  `CategoryTheory.ObjectProperty.isStrictlyTorsion_biprod_iff`: `s ^ 2`-annihilation of scalar
  cones, retract-closure identification, and thick triangulated closure of strict $S$-torsion.
- `CategoryTheory.ObjectProperty.isLocalCoeff_iff_rightOrthogonal_scalarConeClass`,
  `CategoryTheory.ObjectProperty.isLocalCoeff_eq_rightOrthogonal_scalarConeClass`,
  `CategoryTheory.ObjectProperty.isLocalCoeff_eq_rightOrthogonal_isStrictlyTorsion`,
  `CategoryTheory.ObjectProperty.instIsStableUnderRetractsIsLocalCoeff`,
  `CategoryTheory.ObjectProperty.instIsTriangulatedIsLocalCoeff`,
  `CategoryTheory.ObjectProperty.instIsThickIsLocalCoeff`,
  `CategoryTheory.ObjectProperty.isLocalCoeff_biprod_iff`: right-orthogonal characterizations and
  thick triangulated closure of $S$-local objects.
- `HomotopyCategory.isStrictlyTorsion_single_zmod_two`,
  `HomotopyCategory.not_isStrictlyTorsion_single_int`,
  `HomotopyCategory.isLocalCoeff_single_rat`,
  `HomotopyCategory.not_isLocalCoeff_single_int`,
  `HomotopyCategory.exists_scalarConeClass_powers_two`,
  `HomotopyCategory.not_scalarConeClass_single_int`: non-vacuity and non-tautology witnesses on
  `HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)` at `Submonoid.powers (2 : ℤ)`.
-/

@[expose] public section

universe v u

namespace CategoryTheory
open Category Limits Preadditive Pretriangulated ZeroObject

section PreadditiveDefs
variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ObjectProperty
/-- `isStrictlyTorsion S` is the class of objects annihilated by some `s ∈ S` (`s • 𝟙 X = 0`). -/
def isStrictlyTorsion (S : Submonoid ℤ) : ObjectProperty C :=
  fun X ↦ ∃ s ∈ S, s • (𝟙 X : X ⟶ X) = 0

/-- Definitional unfolding of `ObjectProperty.isStrictlyTorsion`. -/
theorem isStrictlyTorsion_def (S : Submonoid ℤ) :
    (isStrictlyTorsion S : ObjectProperty C) = fun X ↦ ∃ s ∈ S, s • (𝟙 X : X ⟶ X) = 0 := rfl

/-- An object `X : C` belongs to `isStrictlyTorsion S` if and only if `s • 𝟙 X = 0` for some
`s ∈ S`. -/
@[simp, grind =]
theorem isStrictlyTorsion_iff (S : Submonoid ℤ) (X : C) :
    isStrictlyTorsion S X ↔ ∃ s ∈ S, s • (𝟙 X : X ⟶ X) = 0 := Iff.rfl

/-- `isStrictlyTorsion` is monotone with respect to the multiplicative submonoid `S`. -/
theorem isStrictlyTorsion_mono {S T : Submonoid ℤ} (hST : S ≤ T) :
    (isStrictlyTorsion S : ObjectProperty C) ≤ isStrictlyTorsion T :=
  fun _ ⟨s, hs, hs0⟩ ↦ ⟨s, hST hs, hs0⟩

/-- At the trivial submonoid `⊥ = {1}`, `isStrictlyTorsion ⊥` coincides with `Limits.IsZero`. -/
@[simp, grind =]
theorem isStrictlyTorsion_bot :
    (isStrictlyTorsion (⊥ : Submonoid ℤ) : ObjectProperty C) = IsZero (C := C) := by
  ext X
  simp only [isStrictlyTorsion_iff, Submonoid.mem_bot, exists_eq_left, one_smul,
    IsZero.iff_id_eq_zero]

/-- `isStrictlyTorsion S` is closed under retracts in any preadditive category. -/
instance instIsStableUnderRetractsIsStrictlyTorsion (S : Submonoid ℤ) :
    (isStrictlyTorsion S : ObjectProperty C).IsStableUnderRetracts where
  of_retract r := fun ⟨s, hs, hs0⟩ ↦ ⟨s, hs, by
    rw [← r.retract, ← comp_zsmul, ← id_comp r.r, ← zsmul_comp, hs0, zero_comp, comp_zero]⟩

/-- `isLocalCoeff S` is the class of `S`-local objects (`IsIso (s • 𝟙 X)` for all `s ∈ S`). -/
def isLocalCoeff (S : Submonoid ℤ) : ObjectProperty C :=
  fun X ↦ ∀ s ∈ S, IsIso (s • (𝟙 X : X ⟶ X))

/-- Definitional unfolding of `ObjectProperty.isLocalCoeff`. -/
theorem isLocalCoeff_def (S : Submonoid ℤ) :
    (isLocalCoeff S : ObjectProperty C) = fun X ↦ ∀ s ∈ S, IsIso (s • (𝟙 X : X ⟶ X)) := rfl

/-- An object `X : C` belongs to `isLocalCoeff S` if and only if `s • 𝟙 X` is an isomorphism for
every `s ∈ S`. -/
@[simp, grind =]
theorem isLocalCoeff_iff (S : Submonoid ℤ) (X : C) :
    isLocalCoeff S X ↔ ∀ s ∈ S, IsIso (s • (𝟙 X : X ⟶ X)) := Iff.rfl

/-- `isLocalCoeff` is antitone with respect to the multiplicative submonoid `S`. -/
theorem isLocalCoeff_anti {S T : Submonoid ℤ} (hST : S ≤ T) :
    (isLocalCoeff T : ObjectProperty C) ≤ isLocalCoeff S :=
  fun _ hX s hs ↦ hX s (hST hs)

/-- At the trivial submonoid `⊥ = {1}`, every object is `⊥`-local (`isLocalCoeff ⊥ = ⊤`). -/
@[simp, grind =]
theorem isLocalCoeff_bot :
    (isLocalCoeff (⊥ : Submonoid ℤ) : ObjectProperty C) = ⊤ := by
  ext X
  exact ⟨fun _ ↦ trivial, fun _ s hs ↦ by
    rw [Submonoid.mem_bot.mp hs, one_smul]
    infer_instance⟩

/-- `isLocalCoeff S` is closed under retracts in any preadditive category. -/
instance instIsStableUnderRetractsIsLocalCoeff (S : Submonoid ℤ) :
    (isLocalCoeff S : ObjectProperty C).IsStableUnderRetracts where
  of_retract {X Y} r hY s hs := by
    have := hY s hs
    have hri : (s • 𝟙 X) ≫ r.i = r.i ≫ (s • 𝟙 Y) := by rw [zsmul_comp, id_comp, comp_zsmul, comp_id]
    have hrr : r.r ≫ (s • 𝟙 X) = (s • 𝟙 Y) ≫ r.r := by rw [comp_zsmul, comp_id, zsmul_comp, id_comp]
    exact ⟨⟨r.i ≫ inv (s • 𝟙 Y) ≫ r.r,
      by rw [← assoc, hri, assoc, IsIso.hom_inv_id_assoc, r.retract],
      by rw [assoc, assoc, hrr, IsIso.inv_hom_id_assoc, r.retract]⟩⟩
end ObjectProperty
end PreadditiveDefs

section CoefficientLocalization
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace ObjectProperty
/-- `scalarConeClass S` ($\mathcal{K}_S$): isomorphism-closed class of objects `Z` isomorphic to the
third vertex `Z'` of a distinguished triangle `X ⟶[s • 𝟙 X] X ⟶ Z' ⟶ X⟦1⟧` with `s ∈ S`. -/
def scalarConeClass (S : Submonoid ℤ) : ObjectProperty C :=
  fun Z ↦ ∃ (X Z' : C) (s : ℤ) (_ : s ∈ S) (v : X ⟶ Z') (w : Z' ⟶ X⟦(1 : ℤ)⟧),
    Triangle.mk (s • (𝟙 X : X ⟶ X)) v w ∈ distTriang C ∧ Nonempty (Z ≅ Z')

/-- Definitional unfolding of `ObjectProperty.scalarConeClass`. -/
theorem scalarConeClass_def (S : Submonoid ℤ) : (scalarConeClass S : ObjectProperty C) =
    fun Z ↦ ∃ (X Z' : C) (s : ℤ) (_ : s ∈ S) (v : X ⟶ Z') (w : Z' ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (s • (𝟙 X : X ⟶ X)) v w ∈ distTriang C ∧ Nonempty (Z ≅ Z') := rfl

/-- An object `Z : C` belongs to `scalarConeClass S` if and only if it is isomorphic to the third
vertex of a distinguished scalar triangle `X ⟶[s • 𝟙 X] X ⟶ Z' ⟶ X⟦1⟧` for some `s ∈ S`. -/
@[simp, grind =]
theorem scalarConeClass_iff (S : Submonoid ℤ) (Z : C) : scalarConeClass S Z ↔
    ∃ (X Z' : C) (s : ℤ) (_ : s ∈ S) (v : X ⟶ Z') (w : Z' ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (s • (𝟙 X : X ⟶ X)) v w ∈ distTriang C ∧ Nonempty (Z ≅ Z') := Iff.rfl

/-- `scalarConeClass S` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsScalarConeClass (S : Submonoid ℤ) :
    (scalarConeClass S : ObjectProperty C).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨X, Z', s, hs, v, w, hT, ⟨e'⟩⟩ ↦ ⟨X, Z', s, hs, v, w, hT, ⟨e.symm ≪≫ e'⟩⟩

/-- `scalarConeClass S` is stable under all `ℤ`-shifts. -/
instance instIsStableUnderShiftScalarConeClass (S : Submonoid ℤ) :
    (scalarConeClass S : ObjectProperty C).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun _ ⟨X, Z', s, hs, v, w, hT, ⟨e⟩⟩ ↦ by
    let ε : ℤˣ := a.negOnePow
    have hε2 : (ε : ℤ) * (ε : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hsq : ((ε : ℤ) • 𝟙 (X⟦a⟧)) ≫ ((ε : ℤ) • 𝟙 (X⟦a⟧)) = 𝟙 (X⟦a⟧) := by
      rw [zsmul_comp, comp_zsmul, id_comp, smul_smul, hε2, one_smul]
    let e₁ : X⟦a⟧ ≅ X⟦a⟧ := ⟨(ε : ℤ) • 𝟙 _, (ε : ℤ) • 𝟙 _, hsq, hsq⟩
    let v' : X⟦a⟧ ⟶ Z'⟦a⟧ := ε • (v⟦a⟧')
    let w' : Z'⟦a⟧ ⟶ (X⟦a⟧)⟦(1 : ℤ)⟧ :=
      (ε • (w⟦a⟧') ≫ (shiftFunctorComm C 1 a).hom.app X) ≫ e₁.inv⟦(1 : ℤ)⟧'
    refine ⟨X⟦a⟧, Z'⟦a⟧, s, hs, v', w', isomorphic_distinguished _
      (Triangle.shift_distinguished _ hT a) _
      (Triangle.isoMk _ _ e₁.symm (.refl _) (.refl _) ?_ ?_ ?_), ⟨(shiftFunctor C a).mapIso e⟩⟩
    · change (s • 𝟙 (X⟦a⟧)) ≫ 𝟙 (X⟦a⟧) = ((ε : ℤ) • 𝟙 (X⟦a⟧)) ≫ (ε • ((s • 𝟙 X)⟦a⟧'))
      rw [comp_id, zsmul_comp, id_comp, Functor.map_zsmul, Functor.map_id, Units.smul_def,
        smul_smul, hε2, one_smul]
    · exact (comp_id v').trans (id_comp v').symm
    · change w' ≫ (e₁.hom⟦(1 : ℤ)⟧') = 𝟙 _ ≫ (ε • (w⟦a⟧') ≫ (shiftFunctorComm C 1 a).hom.app X)
      dsimp [w']; rw [id_comp, assoc, ← Functor.map_comp, e₁.inv_hom_id, Functor.map_id, comp_id]⟩

/-- Every third vertex `Z'` of a distinguished scalar triangle `X ⟶[s • 𝟙 X] X ⟶ Z' ⟶ X⟦1⟧` is
annihilated by `s ^ 2`. -/
theorem sq_zsmul_id_eq_zero_of_distTriang_scalar
    {X Z' : C} {s : ℤ} {v : X ⟶ Z'} {w : Z' ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (s • (𝟙 X : X ⟶ X)) v w ∈ distTriang C) :
    (s ^ 2) • (𝟙 Z' : Z' ⟶ Z') = 0 := by
  have hw0 : w ≫ ((s • 𝟙 X)⟦(1 : ℤ)⟧') = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have hsw : (s • 𝟙 Z') ≫ w = 0 := by
    rw [zsmul_comp, id_comp, ← comp_id w, ← comp_zsmul]
    simpa [Functor.map_zsmul, Functor.map_id] using hw0
  obtain ⟨q, hq⟩ := Triangle.coyoneda_exact₃ _ hT (s • 𝟙 Z') hsw
  have hqv : s • 𝟙 Z' = q ≫ v := hq; have hv0 : (s • 𝟙 X) ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hT
  rw [sq, mul_smul, hqv, ← comp_zsmul q v s, show s • v = (s • 𝟙 X) ≫ v by rw [zsmul_comp, id_comp],
    hv0, comp_zero]

/-- Every object in `scalarConeClass S` is strictly `S`-torsion. -/
theorem scalarConeClass_le_isStrictlyTorsion (S : Submonoid ℤ) :
    (scalarConeClass S : ObjectProperty C) ≤ isStrictlyTorsion S :=
  fun _ ⟨_, _, s, hs, _, _, hT, ⟨e⟩⟩ ↦ (isStrictlyTorsion S).prop_of_iso e.symm
    ⟨s ^ 2, S.pow_mem hs 2, sq_zsmul_id_eq_zero_of_distTriang_scalar hT⟩

/-- Every strictly `S`-torsion object `X` is a retract of an object in `scalarConeClass S`. -/
theorem exists_retract_scalarConeClass_of_isStrictlyTorsion {S : Submonoid ℤ} {X : C}
    (hX : isStrictlyTorsion S X) : ∃ Z : C, scalarConeClass S Z ∧ Nonempty (Retract X Z) := by
  obtain ⟨s, hs, hs0⟩ := hX
  obtain ⟨Z, v, w, hT⟩ := distinguished_cocone_triangle (s • (𝟙 X : X ⟶ X))
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (𝟙 X) (by change (s • 𝟙 X) ≫ 𝟙 X = 0; simp [hs0])
  exact ⟨Z, ⟨X, Z, s, hs, v, w, hT, ⟨Iso.refl Z⟩⟩, ⟨{ i := v, r := r, retract := hr.symm }⟩⟩

/-- The retract closure of `scalarConeClass S` equals `isStrictlyTorsion S`. -/
@[simp, grind =]
theorem retractClosure_scalarConeClass (S : Submonoid ℤ) :
    (scalarConeClass S : ObjectProperty C).retractClosure = isStrictlyTorsion S :=
  le_antisymm ((retractClosure_le_iff _ _).mpr (scalarConeClass_le_isStrictlyTorsion S))
    fun _ hX ↦ let ⟨Z, hZ, ⟨r⟩⟩ := exists_retract_scalarConeClass_of_isStrictlyTorsion hX
      ⟨Z, hZ, ⟨r⟩⟩

/-- `isStrictlyTorsion S` is a triangulated subcategory of `C`. -/
instance instIsTriangulatedIsStrictlyTorsion (S : Submonoid ℤ) :
    (isStrictlyTorsion S : ObjectProperty C).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, ⟨1, S.one_mem, (isZero_zero C).eq_of_src _ _⟩⟩
  isStableUnderShiftBy _ := ⟨fun _ ⟨s, hs, hs0⟩ ↦
    ⟨s, hs, by rw [← Functor.map_id, ← Functor.map_zsmul, hs0, Functor.map_zero]⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT ⟨s, hs, hsX⟩ ⟨t, ht, htZ⟩ ↦ by
    obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₂ T hT (t • 𝟙 T.obj₂)
      (by rw [zsmul_comp, id_comp, ← comp_id T.mor₂, ← comp_zsmul, htZ, comp_zero])
    exact ⟨s * t, S.mul_mem hs ht, by
      rw [mul_smul, hh, ← comp_zsmul, ← id_comp T.mor₁, ← zsmul_comp, hsX, zero_comp, comp_zero]⟩

/-- `isStrictlyTorsion S` is a thick triangulated subcategory of `C`. -/
instance instIsThickIsStrictlyTorsion (S : Submonoid ℤ) :
    (isStrictlyTorsion S : ObjectProperty C).IsThick where

/-- Binary biproduct characterization for `isStrictlyTorsion S`. -/
theorem isStrictlyTorsion_biprod_iff (S : Submonoid ℤ) (X Y : C) :
    isStrictlyTorsion S (X ⊞ Y) ↔ isStrictlyTorsion S X ∧ isStrictlyTorsion S Y :=
  prop_biprod_iff_of_isThick (isStrictlyTorsion S) X Y

/-- `Y` is `S`-local (`isLocalCoeff S Y`) iff `Y ∈ (scalarConeClass S).rightOrthogonal`. -/
theorem isLocalCoeff_iff_rightOrthogonal_scalarConeClass (S : Submonoid ℤ) (Y : C) :
    isLocalCoeff S Y ↔ (scalarConeClass S).rightOrthogonal Y := by
  refine ⟨fun hY Z f ⟨X, Z', s, hs, v, w, hT, ⟨e⟩⟩ ↦ ?_, fun horth s hs ↦ ?_⟩
  · have := hY s hs; have hv0 : (s • 𝟙 X) ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have hvcomp : v ≫ (e.inv ≫ f) = 0 := (cancel_mono (s • 𝟙 Y)).mp (by
      rw [zero_comp, comp_zsmul, comp_id, ← zsmul_comp, ← id_comp v, ← zsmul_comp, assoc,
        reassoc_of% hv0, zero_comp])
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hT (e.inv ≫ f) hvcomp
    let g' : X⟦(1 : ℤ)⟧ ⟶ Y := g
    have hg' : g' = (s • 𝟙 (X⟦(1 : ℤ)⟧)) ≫ (g' ≫ inv (s • 𝟙 Y)) := by
      rw [← assoc, zsmul_comp, id_comp, ← comp_id g', ← comp_zsmul, assoc,
        IsIso.hom_inv_id (s • 𝟙 Y), comp_id]
    have hw0 : w ≫ ((s • 𝟙 X)⟦(1 : ℤ)⟧') = 0 := comp_distTriang_mor_zero₃₁ _ hT
    have hef0 : e.inv ≫ f = 0 := by
      change e.inv ≫ f = w ≫ g' at hg
      rw [hg, hg', ← Functor.map_id, ← Functor.map_zsmul, ← assoc, hw0, zero_comp]
    rw [← e.hom_inv_id_assoc f, hef0, comp_zero]
  · refine isIso_of_yoneda_map_bijective (s • 𝟙 Y) fun X ↦ ⟨fun g₁ g₂ hg ↦ ?_, fun g ↦ ?_⟩
    · have hg' : g₁ ≫ (s • 𝟙 Y) = g₂ ≫ (s • 𝟙 Y) := hg
      obtain ⟨Z, v, w, hT⟩ := distinguished_cocone_triangle (s • (𝟙 X : X ⟶ X))
      have h0 : (s • 𝟙 X) ≫ (g₁ - g₂) = 0 := by
        rw [zsmul_comp, id_comp, ← comp_id (g₁ - g₂), ← comp_zsmul, sub_comp, sub_eq_zero.mpr hg']
      obtain ⟨q, hq⟩ := Triangle.yoneda_exact₂ _ hT (g₁ - g₂) h0
      rw [← sub_eq_zero, hq, horth q ⟨X, Z, s, hs, v, w, hT, ⟨Iso.refl Z⟩⟩, comp_zero]
    · let X' := X⟦(-1 : ℤ)⟧
      obtain ⟨Z, v, w, hT⟩ := distinguished_cocone_triangle (s • (𝟙 X' : X' ⟶ X'))
      let e₁ : X'⟦(1 : ℤ)⟧ ≅ X := (shiftEquiv C (1 : ℤ)).counitIso.app X
      obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ _ (rot_of_distTriang _ (rot_of_distTriang _ hT))
        (e₁.hom ≫ g) (horth (w ≫ (e₁.hom ≫ g)) ⟨X', Z, s, hs, v, w, hT, ⟨Iso.refl Z⟩⟩)
      let h' : X'⟦(1 : ℤ)⟧ ⟶ Y := h
      have hh' : e₁.hom ≫ g = (-((s • 𝟙 X')⟦(1 : ℤ)⟧')) ≫ h' := hh
      refine ⟨-(e₁.inv ≫ h'), ?_⟩
      calc
        (-(e₁.inv ≫ h')) ≫ (s • 𝟙 Y) = -(e₁.inv ≫ (s • h')) := by
          rw [neg_comp, assoc, comp_zsmul, comp_id]
        _ = e₁.inv ≫ ((-((s • 𝟙 X')⟦(1 : ℤ)⟧')) ≫ h') := by
          rw [show s • h' = (s • 𝟙 _) ≫ h' by rw [zsmul_comp, id_comp],
            Functor.map_zsmul, Functor.map_id, neg_comp, comp_neg]
        _ = g := by rw [← hh', e₁.inv_hom_id_assoc]

/-- Equality of object properties `isLocalCoeff S = (scalarConeClass S).rightOrthogonal`. -/
theorem isLocalCoeff_eq_rightOrthogonal_scalarConeClass (S : Submonoid ℤ) :
    (isLocalCoeff S : ObjectProperty C) = (scalarConeClass S).rightOrthogonal := by
  ext Y; exact isLocalCoeff_iff_rightOrthogonal_scalarConeClass S Y

/-- Equality of object properties `isLocalCoeff S = (isStrictlyTorsion S).rightOrthogonal`. -/
theorem isLocalCoeff_eq_rightOrthogonal_isStrictlyTorsion (S : Submonoid ℤ) :
    (isLocalCoeff S : ObjectProperty C) = (isStrictlyTorsion S).rightOrthogonal := by
  rw [← retractClosure_scalarConeClass,
    PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_retractClosure,
    isLocalCoeff_eq_rightOrthogonal_scalarConeClass]

/-- `isLocalCoeff S` is a triangulated subcategory of `C`. -/
instance instIsTriangulatedIsLocalCoeff (S : Submonoid ℤ) :
    (isLocalCoeff S : ObjectProperty C).IsTriangulated := by
  rw [isLocalCoeff_eq_rightOrthogonal_scalarConeClass S]; infer_instance

/-- `isLocalCoeff S` is a thick triangulated subcategory of `C`. -/
instance instIsThickIsLocalCoeff (S : Submonoid ℤ) :
    (isLocalCoeff S : ObjectProperty C).IsThick where

/-- Binary biproduct characterization for `isLocalCoeff S`. -/
theorem isLocalCoeff_biprod_iff (S : Submonoid ℤ) (X Y : C) :
    isLocalCoeff S (X ⊞ Y) ↔ isLocalCoeff S X ∧ isLocalCoeff S Y :=
  prop_biprod_iff_of_isThick (isLocalCoeff S) X Y
end ObjectProperty
end CoefficientLocalization
end CategoryTheory

namespace HomotopyCategory
open CategoryTheory Category Limits Preadditive Pretriangulated ZeroObject

section NonVacuityWitnesses

/-- Positive witness for `ObjectProperty.isStrictlyTorsion` at `Submonoid.powers (2 : ℤ)`:
`(ZMod 2)[0]` is nonzero and strictly `2^ℕ`-torsion. -/
theorem isStrictlyTorsion_single_zmod_two :
    ¬ IsZero ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2))) ∧
      ObjectProperty.isStrictlyTorsion (Submonoid.powers (2 : ℤ))
        ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2))) :=
  ⟨fun h ↦ not_subsingleton (ZMod 2)
      (ModuleCat.isZero_of_iff_subsingleton.mp ((isZero_singleFunctor_obj_iff 0 _).mp h)),
    2, ⟨1, pow_one 2⟩, by
    rw [← (singleFunctor (ModuleCat.{0} ℤ) 0).map_id, ← Functor.map_zsmul,
      show (2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 2)) = 0 by
        ext x; change (2 : ℤ) • x = 0; rw [two_zsmul, CharTwo.add_self_eq_zero],
      Functor.map_zero]⟩

/-- Negative witness for `ObjectProperty.isStrictlyTorsion` at `Submonoid.powers (2 : ℤ)`:
`ℤ[0]` is not strictly `2^ℕ`-torsion. -/
theorem not_isStrictlyTorsion_single_int :
    ¬ ObjectProperty.isStrictlyTorsion (Submonoid.powers (2 : ℤ))
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) := by
  rintro ⟨_, ⟨n, rfl⟩, hs⟩
  rw [← (singleFunctor (ModuleCat.{0} ℤ) 0).map_id, ← Functor.map_zsmul,
    ← (singleFunctor (ModuleCat.{0} ℤ) 0).map_zero] at hs
  have h1 := DFunLike.congr_fun
    (ModuleCat.hom_ext_iff.mp (singleFunctor_map_injective 0 hs)) (1 : ℤ)
  change (2 : ℤ) ^ n * 1 = 0 at h1
  exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) (mul_one ((2 : ℤ) ^ n) ▸ h1)

/-- Positive witness for `ObjectProperty.isLocalCoeff` at `Submonoid.powers (2 : ℤ)`: `ℚ[0]` is
nonzero and `2^ℕ`-local. -/
theorem isLocalCoeff_single_rat :
    ¬ IsZero ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℚ)) ∧
      ObjectProperty.isLocalCoeff (Submonoid.powers (2 : ℤ))
        ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℚ)) := by
  refine ⟨fun h ↦ not_subsingleton ℚ
    (ModuleCat.isZero_of_iff_subsingleton.mp ((isZero_singleFunctor_obj_iff 0 _).mp h)), ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [← (singleFunctor (ModuleCat.{0} ℤ) 0).map_id, ← Functor.map_zsmul]
  have : IsIso (((2 : ℤ) ^ n) • 𝟙 (ModuleCat.of ℤ ℚ)) := by
    let q : ℚ := (2 : ℚ) ^ n; have hq : q ≠ 0 := pow_ne_zero n (by norm_num)
    refine ⟨⟨ModuleCat.ofHom
      { toFun := fun x ↦ q⁻¹ * x, map_add' := fun x y ↦ mul_add q⁻¹ x y
        map_smul' := fun r x ↦ by simp [zsmul_eq_mul, mul_left_comm] }, ?_, ?_⟩⟩
    · ext x; change q⁻¹ * (((2 : ℤ) ^ n) • x) = x; simp [q, zsmul_eq_mul, hq]
    · ext x; change ((2 : ℤ) ^ n) • (q⁻¹ * x) = x; simp [q, zsmul_eq_mul, hq]
  exact (singleFunctor (ModuleCat.{0} ℤ) 0).map_isIso _

/-- Negative witness for `ObjectProperty.isLocalCoeff` at `Submonoid.powers (2 : ℤ)`: `ℤ[0]` is not
`2^ℕ`-local. -/
theorem not_isLocalCoeff_single_int :
    ¬ ObjectProperty.isLocalCoeff (Submonoid.powers (2 : ℤ))
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) := by
  intro hloc
  have hiso : IsIso ((2 : ℤ) • 𝟙 ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ))) :=
    hloc 2 ⟨1, pow_one 2⟩
  rw [← (singleFunctor (ModuleCat.{0} ℤ) 0).map_id, ← Functor.map_zsmul] at hiso
  have : IsIso ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) :=
    isIso_of_fully_faithful (singleFunctor (ModuleCat.{0} ℤ) 0) _
  let g := inv ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
  have hg := DFunLike.congr_fun
    (ModuleCat.hom_ext_iff.mp (IsIso.inv_hom_id ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)))) (1 : ℤ)
  change (2 : ℤ) * g.hom 1 = 1 at hg; omega

/-- Positive witness for `ObjectProperty.scalarConeClass` at `Submonoid.powers (2 : ℤ)`: there
exists a nonzero object in `scalarConeClass (Submonoid.powers (2 : ℤ))` on
`HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)`. -/
theorem exists_scalarConeClass_powers_two :
    ∃ Z : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ),
      ¬ IsZero Z ∧ ObjectProperty.scalarConeClass (Submonoid.powers (2 : ℤ)) Z := by
  obtain ⟨Z, hZ, ⟨r⟩⟩ := ObjectProperty.exists_retract_scalarConeClass_of_isStrictlyTorsion
    isStrictlyTorsion_single_zmod_two.2
  refine ⟨Z, fun hZ0 ↦ isStrictlyTorsion_single_zmod_two.1 ?_, hZ⟩
  rw [IsZero.iff_id_eq_zero, ← r.retract, hZ0.eq_of_tgt r.i 0, zero_comp]

/-- Negative witness for `ObjectProperty.scalarConeClass` at `Submonoid.powers (2 : ℤ)`: `ℤ[0]` does
not belong to `scalarConeClass (Submonoid.powers (2 : ℤ))`. -/
theorem not_scalarConeClass_single_int :
    ¬ ObjectProperty.scalarConeClass (Submonoid.powers (2 : ℤ))
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) :=
  fun hZ ↦ not_isStrictlyTorsion_single_int
    (ObjectProperty.scalarConeClass_le_isStrictlyTorsion (Submonoid.powers (2 : ℤ)) _ hZ)
end NonVacuityWitnesses
end HomotopyCategory
