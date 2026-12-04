module

public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Functor
public import TauCeti.CategoryTheory.Preadditive.Radical.Quotient

import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Order.Monotone.Basic
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Equivalence
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Linear

/-!
# Jacobson Radical and Morphism-Ideal Quotient Bridge

This module develops the bridge between the categorical Jacobson radical
`TauCeti.jacobsonRadical` / `TauCeti.jacobsonRadicalIdeal` and two-sided morphism-ideal
quotients `TauCeti.MorphismIdeal.Quotient` for preadditive and `k`-linear categories.

## Main declarations

* Radical powers and congruence/vanishing normal forms:
  `jacobsonRadicalSq_le_radicalIdeal_simp`, `jacobsonRadicalIdeal_pow_succ_le`,
  `jacobsonRadicalIdeal_pow_antitone`, `jacobsonRadicalIdeal_pow_le_self`,
  `jacobsonRadicalSq_hom_le_radical_hom`, `jacobsonRadicalIdeal_rel_iff`,
  `jacobsonRadicalSqIdeal_rel_iff`, `jacobsonRadicalIdeal_quotientFunctor_map_eq_iff`,
  `jacobsonRadicalSqIdeal_quotientFunctor_map_eq_iff`,
  `jacobsonRadicalIdeal_quotientFunctor_map_eq_zero_iff`,
  `jacobsonRadicalSqIdeal_quotientFunctor_map_eq_zero_iff`.
* Isomorphism and zero-object reflection across quotients by sub-radical ideals:
  `isIso_quotientFunctor_map_iff_of_le_radical`,
  `reflectsIsomorphisms_quotientFunctor_of_le_radical`,
  `isZero_quotientFunctor_obj_iff_of_le_radical`, `isIso_radicalQuotientFunctor_map_iff`,
  `reflectsIsomorphisms_radicalQuotientFunctor`, `id_mem_jacobsonRadical_iff_isZero`,
  `isZero_radicalQuotientFunctor_obj_iff`, `isIso_radicalSqQuotientFunctor_map_iff`,
  `reflectsIsomorphisms_radicalSqQuotientFunctor`, `id_mem_jacobsonRadicalSq_iff_isZero`,
  `isZero_radicalSqQuotientFunctor_obj_iff`.
* Radical pullback, radical-freeness of `C / rad(C)`, square-zero radical of `C / rad²(C)`,
  and preservation by full additive functors:
  `quotientFunctor_map_mem_jacobsonRadical_iff_of_le_radical`,
  `jacobsonRadicalIdeal_quotient_comap_of_le_radical`, `jacobsonRadical_quotient_radFree`,
  `jacobsonRadical_quotient_hom_eq_bot`, `jacobsonRadicalSq_quotient_sq_eq_bot`,
  `jacobsonRadicalSq_quotient_sq_hom_eq_bot`, `map_mem_jacobsonRadical_of_full`,
  `jacobsonRadicalIdeal_le_comap_of_full`, `jacobsonRadicalIdeal_le_kerIdeal_of_full_of_radFree`.
* Universal lift equivalence and kernel factorization:
  `kerIdeal_contains_radical_iff_factors`, `exists_radicalQuotient_factor_of_full_of_radFree`,
  `morphismIdealQuotient_lift_unique`, `morphismIdealQuotient_universalLift_equiv`
  (`_apply_obj`, `_symm_obj`), `radicalQuotientUniversalLiftEquiv` (`_apply_obj`, `_symm_obj`),
  `morphismIdealQuotient_lift_faithful_iff`, `morphismIdealQuotient_lift_full_iff`,
  `morphismIdealQuotient_lift_isEquivalence_iff`.
* `k`-linear bridges for `rad / rad²` and `Hom / rad`:
  `radicalQuotientSqRadicalSubmoduleEquiv` (`_mk`, `_symm_map`, `_congr`, `_congr_apply`),
  `radicalQuotientHomLinearEquiv` (`_mk`, `_symm_map`).
* Concrete examples on dual numbers over `ℚ`:
  `exists_strict_radicalSq_lt_radical_and_radFree_quotient`,
  `exists_nontrivial_radicalQuotientSq_irreducibleEquiv`,
  `exists_faithful_radicalQuotient_factorization`.
-/

public section

namespace CategoryTheory.ExactRadicalSerreInterop

open CategoryTheory TauCeti

universe w v₁ v₂ v u₁ u₂ u

/-! ### Section 1: Radical Ideal Powers, Containment, and Quotient Congruence -/

section RadicalPowersAndCongruence

/-- The square of the Jacobson radical ideal is contained in the Jacobson radical ideal. -/
@[simp]
theorem jacobsonRadicalSq_le_radicalIdeal_simp (C : Type u) [Category.{v} C] [Preadditive C] :
    TauCeti.jacobsonRadicalIdeal C ^ 2 ≤ TauCeti.jacobsonRadicalIdeal C := by
  rw [pow_two]
  exact TauCeti.MorphismIdeal.mul_le_left _ _

/-- Each power `(rad C) ^ (n + 1)` is contained in `(rad C) ^ n`. -/
theorem jacobsonRadicalIdeal_pow_succ_le (C : Type u) [Category.{v} C] [Preadditive C] (n : ℕ) :
    TauCeti.jacobsonRadicalIdeal C ^ (n + 1) ≤ TauCeti.jacobsonRadicalIdeal C ^ n := by
  rw [pow_succ]
  exact TauCeti.MorphismIdeal.mul_le_left _ _

/-- The powers of the Jacobson radical ideal form an antitone sequence in `ℕ`. -/
theorem jacobsonRadicalIdeal_pow_antitone (C : Type u) [Category.{v} C] [Preadditive C] :
    Antitone (fun n : ℕ ↦ TauCeti.jacobsonRadicalIdeal C ^ n) :=
  antitone_nat_of_succ_le (jacobsonRadicalIdeal_pow_succ_le C)

/-- Every positive power `(rad C) ^ n` (`1 ≤ n`) is contained in `rad C`. -/
theorem jacobsonRadicalIdeal_pow_le_self (C : Type u) [Category.{v} C] [Preadditive C]
    {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.jacobsonRadicalIdeal C ^ n ≤ TauCeti.jacobsonRadicalIdeal C :=
  (jacobsonRadicalIdeal_pow_antitone C hn).trans_eq (pow_one _)

section WithImplicitCategory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- At each hom-group `(X, Y)`, the square of the radical ideal is contained in the radical
ideal. -/
theorem jacobsonRadicalSq_hom_le_radical_hom (X Y : C) :
    (TauCeti.jacobsonRadicalIdeal C ^ 2).hom X Y ≤ (TauCeti.jacobsonRadicalIdeal C).hom X Y := by
  rw [TauCeti.jacobsonRadicalIdeal_sq_hom, TauCeti.jacobsonRadicalIdeal_hom]
  exact TauCeti.jacobsonRadicalSq_le_jacobsonRadical X Y

/-- Congruence modulo `rad C` holds iff the difference belongs to `TauCeti.jacobsonRadical`. -/
@[simp]
theorem jacobsonRadicalIdeal_rel_iff {X Y : C} {f g : X ⟶ Y} :
    (TauCeti.jacobsonRadicalIdeal C).rel f g ↔ f - g ∈ TauCeti.jacobsonRadical X Y := by
  rw [TauCeti.MorphismIdeal.rel_iff, TauCeti.jacobsonRadicalIdeal_hom]

/-- Congruence modulo `rad² C` holds iff the difference belongs to `TauCeti.jacobsonRadicalSq`. -/
@[simp]
theorem jacobsonRadicalSqIdeal_rel_iff {X Y : C} {f g : X ⟶ Y} :
    (TauCeti.jacobsonRadicalIdeal C ^ 2).rel f g ↔ f - g ∈ TauCeti.jacobsonRadicalSq X Y := by
  rw [TauCeti.MorphismIdeal.rel_iff, TauCeti.jacobsonRadicalIdeal_sq_hom]

/-- Two parallel morphisms have equal images in `C / rad(C)` iff their difference is radical. -/
@[simp]
theorem jacobsonRadicalIdeal_quotientFunctor_map_eq_iff {X Y : C} {f g : X ⟶ Y} :
    (TauCeti.jacobsonRadicalIdeal C).quotientFunctor.map f =
        (TauCeti.jacobsonRadicalIdeal C).quotientFunctor.map g ↔
      f - g ∈ TauCeti.jacobsonRadical X Y := by
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff, TauCeti.jacobsonRadicalIdeal_hom]

/-- Two parallel morphisms have equal images in `C / rad²(C)` iff their difference lies in
`TauCeti.jacobsonRadicalSq`. -/
@[simp]
theorem jacobsonRadicalSqIdeal_quotientFunctor_map_eq_iff {X Y : C} {f g : X ⟶ Y} :
    (TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map f =
        (TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map g ↔
      f - g ∈ TauCeti.jacobsonRadicalSq X Y := by
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff, TauCeti.jacobsonRadicalIdeal_sq_hom]

/-- A morphism vanishes in `C / rad(C)` iff it lies in `TauCeti.jacobsonRadical`.
Not tagged `@[simp]` because `TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff` together with
`TauCeti.jacobsonRadicalIdeal_hom` already simplifies the left-hand side to the right-hand side. -/
theorem jacobsonRadicalIdeal_quotientFunctor_map_eq_zero_iff {X Y : C} {f : X ⟶ Y} :
    (TauCeti.jacobsonRadicalIdeal C).quotientFunctor.map f = 0 ↔
      f ∈ TauCeti.jacobsonRadical X Y := by
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff, TauCeti.jacobsonRadicalIdeal_hom]

/-- A morphism vanishes in `C / rad²(C)` iff it lies in `TauCeti.jacobsonRadicalSq`.
Not tagged `@[simp]` because `TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff` already
simplifies the left-hand side to `f ∈ (TauCeti.jacobsonRadicalIdeal C ^ 2).hom X Y`. -/
theorem jacobsonRadicalSqIdeal_quotientFunctor_map_eq_zero_iff {X Y : C} {f : X ⟶ Y} :
    (TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map f = 0 ↔
      f ∈ TauCeti.jacobsonRadicalSq X Y := by
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff, TauCeti.jacobsonRadicalIdeal_sq_hom]

end WithImplicitCategory

end RadicalPowersAndCongruence

/-! ### Section 2: Isomorphism and Zero-Object Reflection Across `C ⥤ C / I` -/

section Reflection

section ReflectionGeneral

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- For any two-sided ideal `I ≤ rad(C)`, a morphism becomes an isomorphism in `C / I` iff it was
already an isomorphism in `C`. -/
theorem isIso_quotientFunctor_map_iff_of_le_radical {I : TauCeti.MorphismIdeal C}
    (hI : I ≤ TauCeti.jacobsonRadicalIdeal C) {X Y : C} (f : X ⟶ Y) :
    IsIso (I.quotientFunctor.map f) ↔ IsIso f := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨g, hfg, hgf⟩ := (I.isIso_quotientFunctor_map_iff f).mp inferInstance
  have hr₁ : 𝟙 X - f ≫ g ∈ TauCeti.jacobsonRadical X X := by
    rw [← neg_sub, ← TauCeti.jacobsonRadicalIdeal_hom]
    exact neg_mem (TauCeti.MorphismIdeal.le_def.mp hI (f ≫ g - 𝟙 X) hfg)
  have hr₂ : 𝟙 Y - g ≫ f ∈ TauCeti.jacobsonRadical Y Y := by
    rw [← neg_sub, ← TauCeti.jacobsonRadicalIdeal_hom]
    exact neg_mem (TauCeti.MorphismIdeal.le_def.mp hI (g ≫ f - 𝟙 Y) hgf)
  have hiso₁ : IsIso (f ≫ g) := by
    have h := (TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp hr₁) (𝟙 X)
    simpa [Category.comp_id, sub_sub_cancel] using h
  have hiso₂ : IsIso (g ≫ f) := by
    have h := (TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp hr₂) (𝟙 Y)
    simpa [Category.comp_id, sub_sub_cancel] using h
  have : IsSplitMono f :=
    IsSplitMono.mk' ⟨g ≫ inv (f ≫ g), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have : IsSplitEpi f :=
    IsSplitEpi.mk' ⟨inv (g ≫ f) ≫ g, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  exact isIso_of_mono_of_isSplitEpi f

/-- For any two-sided ideal `I ≤ rad(C)`, the quotient functor `C ⥤ C / I` reflects
isomorphisms. -/
theorem reflectsIsomorphisms_quotientFunctor_of_le_radical {I : TauCeti.MorphismIdeal C}
    (hI : I ≤ TauCeti.jacobsonRadicalIdeal C) : I.quotientFunctor.ReflectsIsomorphisms where
  reflects f _ := (isIso_quotientFunctor_map_iff_of_le_radical hI f).mp inferInstance

/-- For any two-sided ideal `I ≤ rad(C)`, an object is zero in `C / I` iff it is zero in `C`. -/
theorem isZero_quotientFunctor_obj_iff_of_le_radical {I : TauCeti.MorphismIdeal C}
    (hI : I ≤ TauCeti.jacobsonRadicalIdeal C) (X : C) :
    Limits.IsZero (I.quotientFunctor.obj X) ↔ Limits.IsZero X := by
  refine ⟨fun hZ ↦ ?_, fun hZ ↦ I.quotientFunctor.map_isZero hZ⟩
  rw [I.isZero_quotientFunctor_obj_iff] at hZ
  have hmem : 𝟙 X ∈ TauCeti.jacobsonRadical X X := by
    rw [← TauCeti.jacobsonRadicalIdeal_hom]
    exact TauCeti.MorphismIdeal.le_def.mp hI (𝟙 X) hZ
  exact (Limits.IsZero.iff_id_eq_zero X).mpr
    (TauCeti.id_eq_zero_of_isIso_of_mem_jacobsonRadical hmem)

/-- A morphism becomes an isomorphism in `C / rad(C)` iff it is an isomorphism in `C`. -/
@[simp]
theorem isIso_radicalQuotientFunctor_map_iff {X Y : C} (f : X ⟶ Y) :
    IsIso ((TauCeti.jacobsonRadicalIdeal C).quotientFunctor.map f) ↔ IsIso f :=
  isIso_quotientFunctor_map_iff_of_le_radical le_rfl f

/-- An identity morphism lies in the Jacobson radical iff its object is zero. -/
@[simp]
theorem id_mem_jacobsonRadical_iff_isZero (X : C) :
    𝟙 X ∈ TauCeti.jacobsonRadical X X ↔ Limits.IsZero X := by
  rw [← jacobsonRadicalIdeal_hom, ← TauCeti.MorphismIdeal.isZero_quotientFunctor_obj_iff]
  exact isZero_quotientFunctor_obj_iff_of_le_radical le_rfl X

/-- An object is zero in `C / rad(C)` iff it is zero in `C`. Not tagged `@[simp]` because
`TauCeti.MorphismIdeal.isZero_quotientFunctor_obj_iff` simplifies the left-hand side to
`𝟙 X ∈ TauCeti.jacobsonRadical X X`, which `id_mem_jacobsonRadical_iff_isZero` simplifies to
`Limits.IsZero X`. -/
theorem isZero_radicalQuotientFunctor_obj_iff (X : C) :
    Limits.IsZero ((TauCeti.jacobsonRadicalIdeal C).quotientFunctor.obj X) ↔ Limits.IsZero X :=
  isZero_quotientFunctor_obj_iff_of_le_radical le_rfl X

/-- A morphism becomes an isomorphism in `C / rad²(C)` iff it is an isomorphism in `C`. -/
@[simp]
theorem isIso_radicalSqQuotientFunctor_map_iff {X Y : C} (f : X ⟶ Y) :
    IsIso ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map f) ↔ IsIso f :=
  isIso_quotientFunctor_map_iff_of_le_radical (jacobsonRadicalSq_le_radicalIdeal_simp C) f

/-- An identity morphism lies in the square of the Jacobson radical ideal iff its object is zero. -/
@[simp]
theorem id_mem_jacobsonRadicalSq_iff_isZero (X : C) :
    𝟙 X ∈ (TauCeti.jacobsonRadicalIdeal C ^ 2).hom X X ↔ Limits.IsZero X := by
  rw [← TauCeti.MorphismIdeal.isZero_quotientFunctor_obj_iff]
  exact isZero_quotientFunctor_obj_iff_of_le_radical (jacobsonRadicalSq_le_radicalIdeal_simp C) X

/-- An object is zero in `C / rad²(C)` iff it is zero in `C`. Not tagged `@[simp]` because
`TauCeti.MorphismIdeal.isZero_quotientFunctor_obj_iff` simplifies the left-hand side to
`𝟙 X ∈ (TauCeti.jacobsonRadicalIdeal C ^ 2).hom X X`, which `id_mem_jacobsonRadicalSq_iff_isZero`
simplifies to `Limits.IsZero X`. -/
theorem isZero_radicalSqQuotientFunctor_obj_iff (X : C) :
    Limits.IsZero ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.obj X) ↔ Limits.IsZero X :=
  isZero_quotientFunctor_obj_iff_of_le_radical (jacobsonRadicalSq_le_radicalIdeal_simp C) X

end ReflectionGeneral

/-- The quotient functor `C ⥤ C / rad(C)` reflects isomorphisms. -/
theorem reflectsIsomorphisms_radicalQuotientFunctor (C : Type u) [Category.{v} C] [Preadditive C] :
    (TauCeti.jacobsonRadicalIdeal C).quotientFunctor.ReflectsIsomorphisms :=
  reflectsIsomorphisms_quotientFunctor_of_le_radical le_rfl

/-- The quotient functor `C ⥤ C / rad²(C)` reflects isomorphisms. -/
theorem reflectsIsomorphisms_radicalSqQuotientFunctor
    (C : Type u) [Category.{v} C] [Preadditive C] :
    (TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.ReflectsIsomorphisms :=
  reflectsIsomorphisms_quotientFunctor_of_le_radical (jacobsonRadicalSq_le_radicalIdeal_simp C)

end Reflection

/-! ### Section 3: Radical Pullback, Radical-Freeness, Square-Zero Quotient, and Full Functors -/

section RadicalQuotientVanishing

section RadicalQuotientGeneral

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- For `I ≤ rad(C)`, a morphism maps into the radical of `C / I` iff it was already in the
radical of `C`. -/
theorem quotientFunctor_map_mem_jacobsonRadical_iff_of_le_radical {I : TauCeti.MorphismIdeal C}
    (hI : I ≤ TauCeti.jacobsonRadicalIdeal C) {X Y : C} (f : X ⟶ Y) :
    I.quotientFunctor.map f ∈
        TauCeti.jacobsonRadical (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y) ↔
      f ∈ TauCeti.jacobsonRadical X Y := by
  rw [TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right,
    TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right]
  refine ⟨fun h g ↦ ?_, fun h g' ↦ ?_⟩
  · have hg := h (I.quotientFunctor.map g)
    rw [← I.quotientFunctor.map_id, ← I.quotientFunctor.map_comp, ← I.quotientFunctor.map_sub] at hg
    exact (isIso_quotientFunctor_map_iff_of_le_radical hI _).mp hg
  · obtain ⟨g, rfl⟩ := I.quotientFunctor.map_surjective g'
    rw [← I.quotientFunctor.map_id, ← I.quotientFunctor.map_comp, ← I.quotientFunctor.map_sub]
    exact (isIso_quotientFunctor_map_iff_of_le_radical hI _).mpr (h g)

/-- For `I ≤ rad(C)`, pulling back the Jacobson radical ideal of `C / I` along the quotient functor
recovers the Jacobson radical ideal of `C`. -/
theorem jacobsonRadicalIdeal_quotient_comap_of_le_radical {I : TauCeti.MorphismIdeal C}
    (hI : I ≤ TauCeti.jacobsonRadicalIdeal C) :
    (TauCeti.jacobsonRadicalIdeal I.Quotient).comap I.quotientFunctor =
      TauCeti.jacobsonRadicalIdeal C := by
  ext X Y f
  rw [TauCeti.MorphismIdeal.mem_comap_hom, TauCeti.jacobsonRadicalIdeal_hom,
    TauCeti.jacobsonRadicalIdeal_hom]
  exact quotientFunctor_map_mem_jacobsonRadical_iff_of_le_radical hI f

/-- A full additive functor maps every radical morphism to a radical morphism. -/
theorem map_mem_jacobsonRadical_of_full {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [F.Full] {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ TauCeti.jacobsonRadical X Y) :
    F.map f ∈ TauCeti.jacobsonRadical (F.obj X) (F.obj Y) := by
  rw [TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right]
  intro g'
  obtain ⟨g, rfl⟩ := F.map_surjective g'
  rw [← F.map_id, ← F.map_comp, ← F.map_sub]
  have hiso : IsIso (𝟙 X - f ≫ g) :=
    TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp hf g
  infer_instance

/-- A full additive functor maps the Jacobson radical into the Jacobson radical of the target. -/
theorem jacobsonRadicalIdeal_le_comap_of_full {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [F.Full] :
    TauCeti.jacobsonRadicalIdeal C ≤ (TauCeti.jacobsonRadicalIdeal D).comap F := by
  intro X Y f hf
  rw [TauCeti.MorphismIdeal.mem_comap_hom, TauCeti.jacobsonRadicalIdeal_hom]
  rw [TauCeti.jacobsonRadicalIdeal_hom] at hf
  exact map_mem_jacobsonRadical_of_full F hf

/-- A full additive functor into a radical-free category kills the Jacobson radical ideal. -/
theorem jacobsonRadicalIdeal_le_kerIdeal_of_full_of_radFree {D : Type u₂} [Category.{v₂} D]
    [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Full]
    (hD : TauCeti.jacobsonRadicalIdeal D = ⊥) :
    TauCeti.jacobsonRadicalIdeal C ≤ F.kerIdeal := by
  intro X Y f hf
  have hmem := TauCeti.MorphismIdeal.le_def.mp (jacobsonRadicalIdeal_le_comap_of_full F) f hf
  rw [TauCeti.MorphismIdeal.mem_comap_hom, hD, TauCeti.MorphismIdeal.mem_bot] at hmem
  exact (Functor.mem_kerIdeal_hom F).mpr hmem

end RadicalQuotientGeneral

/-- The quotient `C / rad(C)` is radical-free: its Jacobson radical ideal is `⊥`. -/
@[simp]
theorem jacobsonRadical_quotient_radFree (C : Type u) [Category.{v} C] [Preadditive C] :
    TauCeti.jacobsonRadicalIdeal (TauCeti.jacobsonRadicalIdeal C).Quotient = ⊥ := by
  refine le_antisymm (TauCeti.MorphismIdeal.le_def.mpr fun X' Y' f' hf' ↦ ?_) bot_le
  rw [TauCeti.MorphismIdeal.mem_bot]
  obtain ⟨f, rfl⟩ := (TauCeti.jacobsonRadicalIdeal C).quotientFunctor.map_surjective f'
  rw [TauCeti.jacobsonRadicalIdeal_hom] at hf'
  have hf'' : (TauCeti.jacobsonRadicalIdeal C).quotientFunctor.map f ∈
      TauCeti.jacobsonRadical ((TauCeti.jacobsonRadicalIdeal C).quotientFunctor.obj X'.as)
        ((TauCeti.jacobsonRadicalIdeal C).quotientFunctor.obj Y'.as) := hf'
  rw [quotientFunctor_map_mem_jacobsonRadical_iff_of_le_radical le_rfl] at hf''
  exact jacobsonRadicalIdeal_quotientFunctor_map_eq_zero_iff.mpr hf''

/-- Every hom-subgroup of the Jacobson radical in `C / rad(C)` vanishes. -/
@[simp]
theorem jacobsonRadical_quotient_hom_eq_bot (C : Type u) [Category.{v} C] [Preadditive C]
    (X Y : (TauCeti.jacobsonRadicalIdeal C).Quotient) :
    TauCeti.jacobsonRadical X Y = ⊥ := by
  rw [← TauCeti.jacobsonRadicalIdeal_hom, jacobsonRadical_quotient_radFree,
    TauCeti.MorphismIdeal.bot_hom]

/-- The Jacobson radical of `C / rad²(C)` is square-zero. -/
@[simp]
theorem jacobsonRadicalSq_quotient_sq_eq_bot (C : Type u) [Category.{v} C] [Preadditive C] :
    TauCeti.jacobsonRadicalIdeal (TauCeti.jacobsonRadicalIdeal C ^ 2).Quotient ^ 2 = ⊥ := by
  refine le_antisymm ?_ bot_le
  conv_lhs => rw [pow_two]
  rw [TauCeti.MorphismIdeal.mul_le_iff]
  intro X' Z' Y' g' f' hg' hf'
  rw [TauCeti.MorphismIdeal.mem_bot]
  obtain ⟨g, rfl⟩ := (TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map_surjective g'
  obtain ⟨f, rfl⟩ := (TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map_surjective f'
  rw [TauCeti.jacobsonRadicalIdeal_hom] at hg' hf'
  have hgRad : g ∈ TauCeti.jacobsonRadical X'.as Z'.as :=
    (quotientFunctor_map_mem_jacobsonRadical_iff_of_le_radical
      (jacobsonRadicalSq_le_radicalIdeal_simp C) g).mp hg'
  have hfRad : f ∈ TauCeti.jacobsonRadical Z'.as Y'.as :=
    (quotientFunctor_map_mem_jacobsonRadical_iff_of_le_radical
      (jacobsonRadicalSq_le_radicalIdeal_simp C) f).mp hf'
  rw [← Functor.map_comp, jacobsonRadicalSqIdeal_quotientFunctor_map_eq_zero_iff]
  exact TauCeti.comp_mem_jacobsonRadicalSq hgRad hfRad

/-- Every hom-subgroup of `rad²` in `C / rad²(C)` vanishes. -/
@[simp]
theorem jacobsonRadicalSq_quotient_sq_hom_eq_bot (C : Type u) [Category.{v} C] [Preadditive C]
    (X Y : (TauCeti.jacobsonRadicalIdeal C ^ 2).Quotient) :
    TauCeti.jacobsonRadicalSq X Y = ⊥ := by
  rw [← TauCeti.jacobsonRadicalIdeal_sq_hom, jacobsonRadicalSq_quotient_sq_eq_bot,
    TauCeti.MorphismIdeal.bot_hom]

end RadicalQuotientVanishing

/-! ### Section 4: Kernel-Ideal Factorization and Universal Lift Equivalence -/

section UniversalLift

/-- Universal property of `C / I` for bundled additive functors: additive functors `C / I ⥤+ D`
correspond bijectively to additive functors `F : C ⥤+ D` whose kernel ideal contains `I`. -/
@[nolint defsWithUnderscore]
noncomputable def morphismIdealQuotient_universalLift_equiv
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [Preadditive C] [Preadditive D] (I : TauCeti.MorphismIdeal C) :
    (I.Quotient ⥤+ D) ≃ { F : C ⥤+ D // I ≤ F.obj.kerIdeal } where
  toFun G :=
    ⟨AdditiveFunctor.of (I.quotientFunctor ⋙ G.obj), by
      intro X Y f hf
      rw [Functor.mem_kerIdeal_hom, AdditiveFunctor.of_fst, Functor.comp_map,
        I.quotientFunctor_map_eq_zero_iff.mpr hf, G.obj.map_zero]⟩
  invFun F := AdditiveFunctor.of (I.lift F.1.obj F.2)
  left_inv G := ObjectProperty.FullSubcategory.ext <| by
    have hG : I ≤ (I.quotientFunctor ⋙ G.obj).kerIdeal := by
      intro X Y f hf
      rw [Functor.mem_kerIdeal_hom, Functor.comp_map,
        I.quotientFunctor_map_eq_zero_iff.mpr hf, G.obj.map_zero]
    have hspec : I.quotientFunctor ⋙ I.lift (I.quotientFunctor ⋙ G.obj) hG =
        I.quotientFunctor ⋙ G.obj :=
      CategoryTheory.Quotient.lift_spec I.rel _ _
    exact CategoryTheory.Quotient.lift_unique' I.rel _ G.obj hspec
  right_inv F := Subtype.ext <| ObjectProperty.FullSubcategory.ext <| by
    change I.quotientFunctor ⋙ I.lift F.1.obj F.2 = F.1.obj
    exact CategoryTheory.Quotient.lift_spec I.rel F.1.obj _

/-- Universal property of the radical quotient `C / rad(C)` for additive functors. -/
noncomputable def radicalQuotientUniversalLiftEquiv (C : Type u₁) (D : Type u₂)
    [Category.{v₁} C] [Category.{v₂} D] [Preadditive C] [Preadditive D] :
    ((TauCeti.jacobsonRadicalIdeal C).Quotient ⥤+ D) ≃
      { F : C ⥤+ D // TauCeti.jacobsonRadicalIdeal C ≤ F.obj.kerIdeal } :=
  morphismIdealQuotient_universalLift_equiv (TauCeti.jacobsonRadicalIdeal C)

section UniversalLiftCorollaries

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]

/-- An additive functor `F : C ⥤ D` factors through `C / rad(C)` iff `rad(C) ≤ F.kerIdeal`. -/
theorem kerIdeal_contains_radical_iff_factors (F : C ⥤ D) [F.Additive] :
    TauCeti.jacobsonRadicalIdeal C ≤ F.kerIdeal ↔
      ∃ G : (TauCeti.jacobsonRadicalIdeal C).Quotient ⥤ D,
        (TauCeti.jacobsonRadicalIdeal C).quotientFunctor ⋙ G = F :=
  (TauCeti.MorphismIdeal.exists_quotientFunctor_comp_eq_iff
    (TauCeti.jacobsonRadicalIdeal C) F).symm

/-- Every full additive functor into a radical-free category factors through `C / rad(C)`. -/
theorem exists_radicalQuotient_factor_of_full_of_radFree (F : C ⥤ D) [F.Additive] [F.Full]
    (hD : TauCeti.jacobsonRadicalIdeal D = ⊥) :
    ∃ G : (TauCeti.jacobsonRadicalIdeal C).Quotient ⥤ D,
      (TauCeti.jacobsonRadicalIdeal C).quotientFunctor ⋙ G = F :=
  (kerIdeal_contains_radical_iff_factors F).mp
    (jacobsonRadicalIdeal_le_kerIdeal_of_full_of_radFree F hD)

omit [Preadditive D] in
/-- Factorization through a morphism-ideal quotient is unique along precomposition with the
quotient functor. -/
theorem morphismIdealQuotient_lift_unique {I : TauCeti.MorphismIdeal C}
    {G₁ G₂ : I.Quotient ⥤ D} (h : I.quotientFunctor ⋙ G₁ = I.quotientFunctor ⋙ G₂) :
    G₁ = G₂ :=
  CategoryTheory.Quotient.lift_unique' I.rel G₁ G₂ h

/-- The underlying functor of `morphismIdealQuotient_universalLift_equiv I G` is
`I.quotientFunctor ⋙ G.obj`. -/
@[simp]
theorem morphismIdealQuotient_universalLift_equiv_apply_obj
    (I : TauCeti.MorphismIdeal C) (G : I.Quotient ⥤+ D) :
    (morphismIdealQuotient_universalLift_equiv (D := D) I G).1.obj =
      I.quotientFunctor ⋙ G.obj := by
  unfold morphismIdealQuotient_universalLift_equiv
  rfl

/-- The underlying functor of `(morphismIdealQuotient_universalLift_equiv I).symm F` is
`I.lift F.1.obj F.2`. -/
@[simp]
theorem morphismIdealQuotient_universalLift_equiv_symm_obj
    (I : TauCeti.MorphismIdeal C) (F : { F : C ⥤+ D // I ≤ F.obj.kerIdeal }) :
    ((morphismIdealQuotient_universalLift_equiv (D := D) I).symm F).obj =
      I.lift F.1.obj F.2 := by
  unfold morphismIdealQuotient_universalLift_equiv
  rfl

/-- The underlying functor of `radicalQuotientUniversalLiftEquiv C D G` is
`(TauCeti.jacobsonRadicalIdeal C).quotientFunctor ⋙ G.obj`. -/
@[simp]
theorem radicalQuotientUniversalLiftEquiv_apply_obj
    (G : (TauCeti.jacobsonRadicalIdeal C).Quotient ⥤+ D) :
    (radicalQuotientUniversalLiftEquiv C D G).1.obj =
      (TauCeti.jacobsonRadicalIdeal C).quotientFunctor ⋙ G.obj :=
  morphismIdealQuotient_universalLift_equiv_apply_obj (TauCeti.jacobsonRadicalIdeal C) G

/-- The underlying functor of `(radicalQuotientUniversalLiftEquiv C D).symm F` is
`(TauCeti.jacobsonRadicalIdeal C).lift F.1.obj F.2`. -/
@[simp]
theorem radicalQuotientUniversalLiftEquiv_symm_obj
    (F : { F : C ⥤+ D // TauCeti.jacobsonRadicalIdeal C ≤ F.obj.kerIdeal }) :
    ((radicalQuotientUniversalLiftEquiv C D).symm F).obj =
      (TauCeti.jacobsonRadicalIdeal C).lift F.1.obj F.2 :=
  morphismIdealQuotient_universalLift_equiv_symm_obj (TauCeti.jacobsonRadicalIdeal C) F

/-- The lift `I.lift F hF` is faithful iff `F.kerIdeal ≤ I`. -/
theorem morphismIdealQuotient_lift_faithful_iff (I : TauCeti.MorphismIdeal C)
    (F : C ⥤ D) [F.Additive] (hF : I ≤ F.kerIdeal) :
    (I.lift F hF).Faithful ↔ F.kerIdeal ≤ I :=
  TauCeti.MorphismIdeal.faithful_lift_iff I F hF

/-- The lift `I.lift F hF` is full iff `F` is full. -/
theorem morphismIdealQuotient_lift_full_iff (I : TauCeti.MorphismIdeal C)
    (F : C ⥤ D) [F.Additive] (hF : I ≤ F.kerIdeal) :
    (I.lift F hF).Full ↔ F.Full := by
  refine ⟨fun hfull ↦ ?_, fun hfull ↦ TauCeti.MorphismIdeal.full_lift I F hF⟩
  have hcomp : (I.quotientFunctor ⋙ I.lift F hF).Full := inferInstance
  rwa [CategoryTheory.Quotient.lift_spec] at hcomp

/-- The lift `I.lift F hF` is an equivalence iff `F` is full, essentially surjective, and has
`F.kerIdeal ≤ I`. -/
theorem morphismIdealQuotient_lift_isEquivalence_iff (I : TauCeti.MorphismIdeal C)
    (F : C ⥤ D) [F.Additive] (hF : I ≤ F.kerIdeal) :
    (I.lift F hF).IsEquivalence ↔ F.Full ∧ F.EssSurj ∧ F.kerIdeal ≤ I := by
  refine ⟨fun heq ↦ ⟨?_, ?_, ?_⟩, fun ⟨hfull, hess, hker⟩ ↦ ?_⟩
  · exact (morphismIdealQuotient_lift_full_iff I F hF).mp heq.full
  · have hcomp : (I.quotientFunctor ⋙ I.lift F hF).EssSurj :=
      @Functor.essSurj_comp _ _ _ _ _ _ I.quotientFunctor (I.lift F hF) _ heq.essSurj
    rwa [CategoryTheory.Quotient.lift_spec] at hcomp
  · exact (morphismIdealQuotient_lift_faithful_iff I F hF).mp heq.faithful
  · exact TauCeti.MorphismIdeal.isEquivalence_lift I F hF hker

end UniversalLiftCorollaries

end UniversalLift

/-! ### Section 5: `k`-Linear Bridges for `rad / rad²` and `Hom / rad` -/

section LinearBridges

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

private noncomputable def radicalQuotientSqMap (X Y : C) :
    TauCeti.irreducibleMorphismSpace k X Y →ₗ[k]
      TauCeti.jacobsonRadicalSubmodule k
        ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.obj X)
        ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.obj Y) :=
  TauCeti.irreducibleMorphismLift
    { toFun := fun f ↦
        ⟨(TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map (f : X ⟶ Y),
          TauCeti.mem_jacobsonRadicalSubmodule.mpr <|
            (quotientFunctor_map_mem_jacobsonRadical_iff_of_le_radical
              (jacobsonRadicalSq_le_radicalIdeal_simp C) (f : X ⟶ Y)).mpr
              (TauCeti.mem_jacobsonRadicalSubmodule.mp f.2)⟩
      map_add' := fun f g ↦ Subtype.ext (by
        simp only [Submodule.coe_add, Functor.map_add])
      map_smul' := fun r f ↦ Subtype.ext (by
        simp only [SetLike.val_smul, Functor.map_smul, RingHom.id_apply]) }
    (fun f hf ↦ Subtype.ext (by
      change (TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map (f : X ⟶ Y) = 0
      rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff,
        TauCeti.jacobsonRadicalIdeal_sq_hom]
      exact hf))

/-- Over a `k`-linear category, the irreducible-morphism space `rad(X, Y) / rad²(X, Y)` is
`k`-linearly equivalent to the radical hom-submodule in `C / rad²(C)`. -/
noncomputable def radicalQuotientSqRadicalSubmoduleEquiv (X Y : C) :
    TauCeti.irreducibleMorphismSpace k X Y ≃ₗ[k]
      TauCeti.jacobsonRadicalSubmodule k
        ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.obj X)
        ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.obj Y) :=
  LinearEquiv.ofBijective (radicalQuotientSqMap k X Y) <| by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨f, rfl⟩ := TauCeti.irreducibleMorphismMk_surjective x
      have h0 : (TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map (f : X ⟶ Y) = 0 := by
        have hval := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
        simpa [radicalQuotientSqMap] using hval
      rw [TauCeti.irreducibleMorphismMk_eq_zero_iff, ← TauCeti.jacobsonRadicalIdeal_sq_hom,
        ← TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff]
      exact h0
    · intro y
      obtain ⟨f, hf⟩ := (TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map_surjective y.1
      have hrad : f ∈ TauCeti.jacobsonRadical X Y := by
        rw [← quotientFunctor_map_mem_jacobsonRadical_iff_of_le_radical
          (jacobsonRadicalSq_le_radicalIdeal_simp C) f, hf]
        exact TauCeti.mem_jacobsonRadicalSubmodule.mp y.2
      refine ⟨TauCeti.irreducibleMorphismMk k X Y
          ⟨f, TauCeti.mem_jacobsonRadicalSubmodule.mpr hrad⟩, Subtype.ext ?_⟩
      simpa [radicalQuotientSqMap] using hf

/-- Evaluating `radicalQuotientSqRadicalSubmoduleEquiv` on the class of a radical morphism
applies the `C / rad²(C)` quotient functor to the underlying morphism. -/
@[simp]
theorem radicalQuotientSqRadicalSubmoduleEquiv_mk (X Y : C)
    (f : TauCeti.jacobsonRadicalSubmodule k X Y) :
    radicalQuotientSqRadicalSubmoduleEquiv k X Y (TauCeti.irreducibleMorphismMk k X Y f) =
      ⟨(TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map (f : X ⟶ Y),
        TauCeti.mem_jacobsonRadicalSubmodule.mpr <|
          (quotientFunctor_map_mem_jacobsonRadical_iff_of_le_radical
            (jacobsonRadicalSq_le_radicalIdeal_simp C) (f : X ⟶ Y)).mpr
            (TauCeti.mem_jacobsonRadicalSubmodule.mp f.2)⟩ := by
  simp [radicalQuotientSqRadicalSubmoduleEquiv, radicalQuotientSqMap]

/-- Evaluating the inverse of `radicalQuotientSqRadicalSubmoduleEquiv` on a quotient image
recovers the irreducible-morphism class of the lifted radical morphism. -/
@[simp]
theorem radicalQuotientSqRadicalSubmoduleEquiv_symm_map (X Y : C) {f : X ⟶ Y}
    (hf : (TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map f ∈
      TauCeti.jacobsonRadical
        ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.obj X)
        ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.obj Y)) :
    (radicalQuotientSqRadicalSubmoduleEquiv k X Y).symm
        ⟨(TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.map f,
          TauCeti.mem_jacobsonRadicalSubmodule.mpr hf⟩ =
      TauCeti.irreducibleMorphismMk k X Y
        ⟨f, TauCeti.mem_jacobsonRadicalSubmodule.mpr <|
          (quotientFunctor_map_mem_jacobsonRadical_iff_of_le_radical
            (jacobsonRadicalSq_le_radicalIdeal_simp C) f).mp hf⟩ := by
  apply (radicalQuotientSqRadicalSubmoduleEquiv k X Y).injective
  simp

/-- Conjugation naturality of `radicalQuotientSqRadicalSubmoduleEquiv` along isomorphisms of the
source and target. -/
theorem radicalQuotientSqRadicalSubmoduleEquiv_congr {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    (radicalQuotientSqRadicalSubmoduleEquiv k X Y).trans
        (TauCeti.jacobsonRadicalSubmoduleCongr k
          ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.mapIso e)
          ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.mapIso e')) =
      (TauCeti.irreducibleMorphismSpaceCongr k e e').trans
        (radicalQuotientSqRadicalSubmoduleEquiv k X' Y') := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := TauCeti.irreducibleMorphismMk_surjective x
  apply Subtype.ext
  simp

/-- Pointwise conjugation naturality of `radicalQuotientSqRadicalSubmoduleEquiv`. -/
theorem radicalQuotientSqRadicalSubmoduleEquiv_congr_apply {X X' Y Y' : C}
    (e : X ≅ X') (e' : Y ≅ Y') (x : TauCeti.irreducibleMorphismSpace k X Y) :
    TauCeti.jacobsonRadicalSubmoduleCongr k
        ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.mapIso e)
        ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.mapIso e')
        (radicalQuotientSqRadicalSubmoduleEquiv k X Y x) =
      radicalQuotientSqRadicalSubmoduleEquiv k X' Y'
        (TauCeti.irreducibleMorphismSpaceCongr k e e' x) :=
  LinearEquiv.congr_fun (radicalQuotientSqRadicalSubmoduleEquiv_congr k e e') x

/-- Over a `k`-linear category, the quotient `(X ⟶ Y) ⧸ rad(X, Y)` is `k`-linearly equivalent to
the hom-space between the images of `X` and `Y` in `C / rad(C)`. -/
noncomputable def radicalQuotientHomLinearEquiv (X Y : C) :
    ((X ⟶ Y) ⧸ TauCeti.jacobsonRadicalSubmodule k X Y) ≃ₗ[k]
      ((TauCeti.jacobsonRadicalIdeal C).quotientFunctor.obj X ⟶
        (TauCeti.jacobsonRadicalIdeal C).quotientFunctor.obj Y) :=
  Submodule.quotEquivOfEq (TauCeti.jacobsonRadicalSubmodule k X Y)
      ((TauCeti.jacobsonRadicalIdeal C).homSubmodule k X Y)
      (by ext f; simp) ≪≫ₗ
    (TauCeti.jacobsonRadicalIdeal C).homLinearEquiv k X Y

/-- `radicalQuotientHomLinearEquiv` sends a coset represented by `f` to its class in `C / rad`. -/
@[simp]
theorem radicalQuotientHomLinearEquiv_mk (X Y : C) (f : X ⟶ Y) :
    radicalQuotientHomLinearEquiv k X Y (Submodule.Quotient.mk f) =
      (TauCeti.jacobsonRadicalIdeal C).quotientFunctor.map f := by
  rw [radicalQuotientHomLinearEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    TauCeti.MorphismIdeal.homLinearEquiv_mk]

/-- The inverse of `radicalQuotientHomLinearEquiv` sends the class of `f` to its coset modulo
`rad(X, Y)`. -/
@[simp]
theorem radicalQuotientHomLinearEquiv_symm_map (X Y : C) (f : X ⟶ Y) :
    (radicalQuotientHomLinearEquiv k X Y).symm
        ((TauCeti.jacobsonRadicalIdeal C).quotientFunctor.map f) =
      Submodule.Quotient.mk f := by
  apply (radicalQuotientHomLinearEquiv k X Y).injective
  simp

end LinearBridges

/-! ### Section 6: Concrete Examples via Dual Numbers over `ℚ` -/

section DualNumberExamples

@[instance_reducible]
private def dualNumberSingleObjLinearLocal : Linear ℚ (SingleObj (DualNumber ℚ)) where
  homModule _ _ := inferInstanceAs (Module ℚ (DualNumber ℚ))
  smul_comp _ _ _ r f g := by
    let f' : DualNumber ℚ := f
    let g' : DualNumber ℚ := g
    change g' * (r • f') = r • (g' * f')
    exact mul_smul_comm r g' f'
  comp_smul _ _ _ f r g := by
    let f' : DualNumber ℚ := f
    let g' : DualNumber ℚ := g
    change (r • g') * f' = r • (g' * f')
    exact smul_mul_assoc r g' f'

private def dualNumberAugmentationFunctorLocal :
    SingleObj (DualNumber ℚ) ⥤ SingleObj ℚ where
  obj _ := SingleObj.star ℚ
  map x := (x : DualNumber ℚ).fst
  map_id _ := by
    change (1 : DualNumber ℚ).fst = (1 : ℚ)
    exact TrivSqZeroExt.fst_one
  map_comp x y := by
    let x' : DualNumber ℚ := x
    let y' : DualNumber ℚ := y
    change (y' * x').fst = y'.fst * x'.fst
    exact TrivSqZeroExt.fst_mul y' x'

private theorem dualNumber_mem_jacobsonRadical_iff
    {x y : SingleObj (DualNumber ℚ)} (f : x ⟶ y) :
    f ∈ TauCeti.jacobsonRadical x y ↔ (f : DualNumber ℚ).fst = 0 := by
  rw [TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right]
  refine ⟨fun h ↦ ?_, fun hf g ↦ ?_⟩
  · by_contra hf0
    let f' : DualNumber ℚ := f
    let g' : DualNumber ℚ := TrivSqZeroExt.inl f'.fst⁻¹
    have hiso : IsIso (𝟙 x - f ≫ (g' : y ⟶ x)) := h g'
    obtain ⟨k, hk, _⟩ := hiso
    let k' : DualNumber ℚ := k
    have hmul : k' * (1 - g' * f') = 1 := by
      rw [mul_sub, mul_one]
      simpa [SingleObj.comp_as_mul, SingleObj.id_as_one, f', g', k'] using hk
    have hfst := congrArg TrivSqZeroExt.fst hmul
    rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, inv_mul_cancel₀ hf0, sub_self, mul_zero]
      at hfst
    exact zero_ne_one hfst
  · let f' : DualNumber ℚ := f
    let g' : DualNumber ℚ := g
    have hunit : IsUnit (1 - g' * f' : DualNumber ℚ) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.fst_mul, hf, mul_zero, sub_zero]
      exact isUnit_one
    obtain ⟨u, hu⟩ := hunit
    refine ⟨⟨(↑u⁻¹ : DualNumber ℚ), ?_, ?_⟩⟩
    · change (↑u⁻¹ : DualNumber ℚ) * (1 - g' * f') = 1
      rw [← hu, Units.inv_mul]
    · change (1 - g' * f') * (↑u⁻¹ : DualNumber ℚ) = 1
      rw [← hu, Units.mul_inv]

private theorem dualNumber_jacobsonRadicalSq_eq_bot :
    TauCeti.jacobsonRadicalIdeal (SingleObj (DualNumber ℚ)) ^ 2 = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [pow_two, TauCeti.MorphismIdeal.mul_le_iff]
  intro X Z Y g f hg hf
  rw [TauCeti.MorphismIdeal.mem_bot]
  rw [TauCeti.jacobsonRadicalIdeal_hom, dualNumber_mem_jacobsonRadical_iff] at hg hf
  let g' : DualNumber ℚ := g
  let f' : DualNumber ℚ := f
  change f' * g' = 0
  ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hg, hf, f', g']

private theorem ratSingleObj_jacobsonRadical_eq_bot :
    TauCeti.jacobsonRadicalIdeal (SingleObj ℚ) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro X Y f hf
  rw [TauCeti.MorphismIdeal.mem_bot]
  by_contra hf0
  rw [TauCeti.jacobsonRadicalIdeal_hom,
    TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right] at hf
  let f' : ℚ := f
  have hf0' : f' ≠ 0 := hf0
  let g : Y ⟶ X := (f'⁻¹ : ℚ)
  have hiso : IsIso (𝟙 X - f ≫ g) := hf g
  have hzero : (𝟙 X - f ≫ g) = (0 : X ⟶ X) := by
    change (1 - f'⁻¹ * f' : ℚ) = 0
    rw [inv_mul_cancel₀ hf0', sub_self]
  rw [hzero] at hiso
  have h10 : (0 : X ⟶ X) = 𝟙 X := (Limits.isIsoZeroSelfEquiv X hiso).symm
  exact zero_ne_one (α := ℚ) h10

/-- On `SingleObj (DualNumber ℚ)`, `rad² < rad < ⊤`, the quotient `C / rad` is radical-free,
and the unique object remains non-zero in `C / rad`. -/
theorem exists_strict_radicalSq_lt_radical_and_radFree_quotient :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C),
      TauCeti.jacobsonRadicalIdeal C ^ 2 < TauCeti.jacobsonRadicalIdeal C ∧
      TauCeti.jacobsonRadicalIdeal C < ⊤ ∧
      TauCeti.jacobsonRadicalIdeal (TauCeti.jacobsonRadicalIdeal C).Quotient = ⊥ ∧
      ∃ X : C, ¬ Limits.IsZero ((TauCeti.jacobsonRadicalIdeal C).quotientFunctor.obj X) := by
  refine ⟨SingleObj (DualNumber ℚ), inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [dualNumber_jacobsonRadicalSq_eq_bot, bot_lt_iff_ne_bot]
    intro hbot
    have hmem : (DualNumber.eps :
        SingleObj.star (DualNumber ℚ) ⟶ SingleObj.star (DualNumber ℚ)) ∈
        (TauCeti.jacobsonRadicalIdeal (SingleObj (DualNumber ℚ))).hom
          (SingleObj.star (DualNumber ℚ)) (SingleObj.star (DualNumber ℚ)) := by
      rw [TauCeti.jacobsonRadicalIdeal_hom, dualNumber_mem_jacobsonRadical_iff]
      exact DualNumber.fst_eps
    rw [hbot, TauCeti.MorphismIdeal.mem_bot] at hmem
    exact DualNumber.eps_ne_zero hmem
  · rw [lt_top_iff_ne_top]
    intro htop
    have hmem : (1 : DualNumber ℚ) ∈
        (TauCeti.jacobsonRadicalIdeal (SingleObj (DualNumber ℚ))).hom
          (SingleObj.star (DualNumber ℚ)) (SingleObj.star (DualNumber ℚ)) := by
      rw [htop]
      exact TauCeti.MorphismIdeal.mem_top _
    rw [TauCeti.jacobsonRadicalIdeal_hom, dualNumber_mem_jacobsonRadical_iff] at hmem
    simp at hmem
  · exact jacobsonRadical_quotient_radFree (SingleObj (DualNumber ℚ))
  · refine ⟨SingleObj.star (DualNumber ℚ), ?_⟩
    rw [isZero_radicalQuotientFunctor_obj_iff, Limits.IsZero.iff_id_eq_zero]
    change (1 : DualNumber ℚ) ≠ 0
    exact one_ne_zero

/-- On `SingleObj (DualNumber ℚ)` over `ℚ`, both `radicalQuotientSqRadicalSubmoduleEquiv` and
`radicalQuotientHomLinearEquiv` act nontrivially on concrete nonzero elements (`ε` and `1`,
respectively). -/
theorem exists_nontrivial_radicalQuotientSq_irreducibleEquiv :
    ∃ (k : Type) (_ : CommRing k) (C : Type) (_ : Category.{0} C) (_ : Preadditive C)
      (_ : Linear k C) (X : C),
      Nontrivial (TauCeti.irreducibleMorphismSpace k X X) ∧
      Nontrivial (TauCeti.jacobsonRadicalSubmodule k
        ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.obj X)
        ((TauCeti.jacobsonRadicalIdeal C ^ 2).quotientFunctor.obj X)) ∧
      Nontrivial ((X ⟶ X) ⧸ TauCeti.jacobsonRadicalSubmodule k X X) ∧
      ∃ (f : TauCeti.jacobsonRadicalSubmodule k X X),
        TauCeti.irreducibleMorphismMk k X X f ≠ 0 ∧
        radicalQuotientSqRadicalSubmoduleEquiv k X X
          (TauCeti.irreducibleMorphismMk k X X f) ≠ 0 ∧
        radicalQuotientHomLinearEquiv k X X (Submodule.Quotient.mk (𝟙 X)) ≠ 0 := by
  let lin : Linear ℚ (SingleObj (DualNumber ℚ)) := dualNumberSingleObjLinearLocal
  let X : SingleObj (DualNumber ℚ) := SingleObj.star (DualNumber ℚ)
  have hepsRad : (DualNumber.eps : X ⟶ X) ∈ TauCeti.jacobsonRadical X X :=
    (dualNumber_mem_jacobsonRadical_iff _).mpr DualNumber.fst_eps
  let f : TauCeti.jacobsonRadicalSubmodule ℚ X X :=
    ⟨DualNumber.eps, TauCeti.mem_jacobsonRadicalSubmodule.mpr hepsRad⟩
  have hfNe : TauCeti.irreducibleMorphismMk ℚ X X f ≠ 0 := by
    rw [ne_eq, TauCeti.irreducibleMorphismMk_eq_zero_iff,
      ← TauCeti.jacobsonRadicalIdeal_sq_hom, dualNumber_jacobsonRadicalSq_eq_bot,
      TauCeti.MorphismIdeal.mem_bot]
    exact DualNumber.eps_ne_zero
  have hfImgNe : radicalQuotientSqRadicalSubmoduleEquiv ℚ X X
      (TauCeti.irreducibleMorphismMk ℚ X X f) ≠ 0 :=
    fun h ↦ hfNe ((radicalQuotientSqRadicalSubmoduleEquiv ℚ X X).map_eq_zero_iff.mp h)
  have hidNe : radicalQuotientHomLinearEquiv ℚ X X (Submodule.Quotient.mk (𝟙 X)) ≠ 0 := by
    rw [ne_eq, radicalQuotientHomLinearEquiv_mk,
      jacobsonRadicalIdeal_quotientFunctor_map_eq_zero_iff,
      dualNumber_mem_jacobsonRadical_iff]
    change (1 : DualNumber ℚ).fst ≠ 0
    simp
  refine ⟨ℚ, inferInstance, SingleObj (DualNumber ℚ), inferInstance, inferInstance, lin, X,
    nontrivial_of_ne _ 0 hfNe, nontrivial_of_ne _ 0 hfImgNe, ?_, ⟨f, hfNe, hfImgNe, hidNe⟩⟩
  refine nontrivial_of_ne (Submodule.Quotient.mk (𝟙 X)) 0 fun h ↦ ?_
  apply hidNe
  rw [h, map_zero]

/-- The augmentation functor `SingleObj (DualNumber ℚ) ⥤ SingleObj ℚ` is additive, full, and
non-faithful into a radical-free category, and factors faithfully and fully through
`SingleObj (DualNumber ℚ) / rad`. -/
theorem exists_faithful_radicalQuotient_factorization :
    ∃ (C D : Type) (_ : Category.{0} C) (_ : Category.{0} D)
      (_ : Preadditive C) (_ : Preadditive D) (F : C ⥤ D) (_ : F.Additive),
      F.Full ∧ ¬ F.Faithful ∧
      TauCeti.jacobsonRadicalIdeal D = ⊥ ∧
      F.kerIdeal = TauCeti.jacobsonRadicalIdeal C ∧
      ∃ (G : (TauCeti.jacobsonRadicalIdeal C).Quotient ⥤ D) (_ : G.Additive),
        G.Full ∧ G.Faithful ∧
        (TauCeti.jacobsonRadicalIdeal C).quotientFunctor ⋙ G = F := by
  let F : SingleObj (DualNumber ℚ) ⥤ SingleObj ℚ := dualNumberAugmentationFunctorLocal
  let _instAdd : F.Additive := ⟨fun {x y} f g ↦ TrivSqZeroExt.fst_add f g⟩
  let _instFull : F.Full := ⟨fun f ↦ ⟨TrivSqZeroExt.inl f, TrivSqZeroExt.fst_inl (M := ℚ) f⟩⟩
  have hFNotFaithful : ¬ F.Faithful := by
    intro h
    have heq : (DualNumber.eps :
        SingleObj.star (DualNumber ℚ) ⟶ SingleObj.star (DualNumber ℚ)) = 0 :=
      h.map_injective (X := SingleObj.star (DualNumber ℚ)) (Y := SingleObj.star (DualNumber ℚ))
        (by simp [F, dualNumberAugmentationFunctorLocal])
    exact DualNumber.eps_ne_zero heq
  have hker : F.kerIdeal = TauCeti.jacobsonRadicalIdeal (SingleObj (DualNumber ℚ)) := by
    ext X Y f
    rw [Functor.mem_kerIdeal_hom, TauCeti.jacobsonRadicalIdeal_hom,
      dualNumber_mem_jacobsonRadical_iff]
    rfl
  let G : (TauCeti.jacobsonRadicalIdeal (SingleObj (DualNumber ℚ))).Quotient ⥤ SingleObj ℚ :=
    (TauCeti.jacobsonRadicalIdeal (SingleObj (DualNumber ℚ))).lift F hker.symm.le
  refine ⟨SingleObj (DualNumber ℚ), SingleObj ℚ, inferInstance, inferInstance, inferInstance,
    inferInstance, F, inferInstance, inferInstance, hFNotFaithful,
    ratSingleObj_jacobsonRadical_eq_bot, hker, G, inferInstance, inferInstance, ?_,
    CategoryTheory.Quotient.lift_spec _ _ _⟩
  exact (morphismIdealQuotient_lift_faithful_iff _ F hker.symm.le).mpr hker.le

end DualNumberExamples

end CategoryTheory.ExactRadicalSerreInterop
