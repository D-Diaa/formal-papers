/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.GeometricSatake.Tilting.Basic
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Pretriangulated Filtered Hulls and Contravariant Verdier–Ringel Duality

Triangulated extension closure, inductive filtered hulls, and contravariant Verdier–Ringel duality
for standard-acyclic, costandard-acyclic, and Ringel tilting objects, formalized under standard
Lean axioms:

1. **Pretriangulated extension closure and triangulated filtered hulls**:
   middle-term extension closure (`ObjectProperty.IsTriangulatedClosed₂`) for all six acyclic and
   Ringel tilting object properties, the inductive triangulated filtered hull
   `PaperLib.CategoryTheory.filteredHull` together with
   `PaperLib.CategoryTheory.hasDeltaFiltration`, `PaperLib.CategoryTheory.hasNablaFiltration`, and
   `PaperLib.CategoryTheory.isFiltrationTilting`, binary biproduct stability, Galois-closure
   minimality, non-vacuity on `⊥` and singletons, and inclusion into acyclic and Ringel tilting
   classes under `CategoryTheory.IsProperlyStratified`.
2. **Contravariant Verdier–Ringel duality**:
   the explicit additive group isomorphism `PaperLib.CategoryTheory.shiftedHomDualAddEquiv` induced
   by a contravariant additive fully faithful functor `D : Cᵒᵖ ⥤ C` with shift-inversion
   isomorphisms `D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧`, reversing positive
   shift-orthogonality, exchanging standard and costandard acyclicity (and their degree-`1`
   counterparts), and preserving Ringel tilting objects.

## Main definitions

* `PaperLib.CategoryTheory.filteredHull`: inductive triangulated filtered hull `Filt(P)` generated
  by zero objects, `P`, isomorphisms, and extensions in distinguished triangles.
* `PaperLib.CategoryTheory.hasDeltaFiltration`, `PaperLib.CategoryTheory.hasNablaFiltration`:
  object classes admitting finite `Delta`- and `Nabla`-filtrations (`filteredHull Delta` and
  `filteredHull Nabla`).
* `PaperLib.CategoryTheory.isFiltrationTilting`: filtration-tilting object class
  `hasDeltaFiltration Delta ⊓ hasNablaFiltration Nabla`.
* `PaperLib.CategoryTheory.shiftedHomDualAddEquiv`: explicit additive isomorphism
  `(X ⟶ Y⟦n⟧) ≃+ (D.obj (Opposite.op Y) ⟶ (D.obj (Opposite.op X))⟦n⟧)` induced by a contravariant
  additive fully faithful functor inverting `ℤ`-shifts.

## Main results

* `PaperLib.CategoryTheory.costandardAcyclic_of_distTriang`,
  `PaperLib.CategoryTheory.standardAcyclic_of_distTriang`,
  `PaperLib.CategoryTheory.ringelTilting_of_distTriang`,
  `PaperLib.CategoryTheory.degOneStandardCriterion_of_distTriang`,
  `PaperLib.CategoryTheory.degOneCostandardCriterion_of_distTriang`,
  `PaperLib.CategoryTheory.degOneRingelTilting_of_distTriang`: middle-term extension closure in
  distinguished triangles (with corresponding `ObjectProperty.IsTriangulatedClosed₂` instances).
* `PaperLib.CategoryTheory.filteredHull_mono`, `PaperLib.CategoryTheory.filteredHull_biprod`,
  `PaperLib.CategoryTheory.filteredHull_le`, `PaperLib.CategoryTheory.filteredHull_le_iff`,
  `PaperLib.CategoryTheory.filteredHull_bot_le_isZero`: monotonicity, binary biproduct stability,
  Galois-closure minimality, and zero-object characterization on `⊥`.
* `PaperLib.CategoryTheory.filteredHull_le_costandardAcyclic`,
  `PaperLib.CategoryTheory.filteredHull_le_standardAcyclic`,
  `PaperLib.CategoryTheory.isFiltrationTilting_le_ringelTilting`,
  `PaperLib.CategoryTheory.isFiltrationTilting_le_degOneRingelTilting`: acyclicity and Ringel
  tilting inclusions for filtered objects under proper stratification.
* `PaperLib.CategoryTheory.isPosShiftOrthogonal_dual_iff`,
  `PaperLib.CategoryTheory.standardAcyclic_dual_iff_costandardAcyclic`,
  `PaperLib.CategoryTheory.costandardAcyclic_dual_iff_standardAcyclic`,
  `PaperLib.CategoryTheory.degOneCostandardCriterion_dual_iff_degOneStandardCriterion`,
  `PaperLib.CategoryTheory.degOneStandardCriterion_dual_iff_degOneCostandardCriterion`,
  `PaperLib.CategoryTheory.ringelTilting_dual_iff`,
  `PaperLib.CategoryTheory.degOneRingelTilting_dual_iff`: contravariant Verdier–Ringel duality
  equivalences for shift-orthogonality, acyclicity, and Ringel tilting.

## References

* P. N. Achar, *Perverse Sheaves and Applications to Representation Theory*, Mathematical Surveys
  and Monographs **258**, American Mathematical Society, 2021. DOI: `10.1090/surv/258`.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften **332**, Springer-Verlag, 2006. DOI: `10.1007/3-540-27950-4`.
* C. M. Ringel, *The category of modules with good filtrations over a quasi-hereditary algebra has
  almost split sequences*, Mathematische Zeitschrift **208** (1991), 209–223.
  DOI: `10.1007/bf02571521`.

## Tags

pretriangulated category, filtered hull, Delta-filtration, Nabla-filtration, Ringel tilting,
Verdier duality
-/

public section

universe v u

open CategoryTheory Limits ZeroObject

namespace PaperLib.CategoryTheory

/-! ### 1. Pretriangulated extension closure and triangulated filtered hulls -/

section Pretriangulated

open Pretriangulated

variable {C : Type u} [Category.{v} C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

private lemma eq_zero_from_distTriang {T : Triangle C} (hT : T ∈ distTriang C) {W : C}
    (h₁ : ∀ (g : T.obj₁ ⟶ W), g = 0) (h₃ : ∀ (g : T.obj₃ ⟶ W), g = 0)
    (f : T.obj₂ ⟶ W) : f = 0 := by
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ T hT f (h₁ (T.mor₁ ≫ f))
  rw [h₃ g, Limits.comp_zero]

private lemma eq_zero_to_shift_distTriang {T : Triangle C} (hT : T ∈ distTriang C) {X : C}
    (n : ℤ) (h₁ : ∀ (g : X ⟶ T.obj₁⟦n⟧), g = 0) (h₃ : ∀ (g : X ⟶ T.obj₃⟦n⟧), g = 0)
    (f : X ⟶ T.obj₂⟦n⟧) : f = 0 := by
  have hT' : (shiftFunctor (Triangle C) n).obj T ∈ distTriang C :=
    Triangle.shift_distinguished T hT n
  have hf₂ : f ≫ ((shiftFunctor (Triangle C) n).obj T).mor₂ = 0 := by
    change f ≫ (n.negOnePow • T.mor₂⟦n⟧') = 0
    rw [Linear.comp_units_smul, h₃ (f ≫ T.mor₂⟦n⟧'), smul_zero]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT' f hf₂
  have hg₀ : g = (0 : X ⟶ ((shiftFunctor (Triangle C) n).obj T).obj₁) := h₁ g
  exact hg.trans (by rw [hg₀]; exact Limits.zero_comp)

/-- `costandardAcyclic Nabla` is closed under extensions in distinguished triangles. -/
theorem costandardAcyclic_of_distTriang {Nabla : ObjectProperty C} (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : costandardAcyclic Nabla T.obj₁)
    (h₃ : costandardAcyclic Nabla T.obj₃) : costandardAcyclic Nabla T.obj₂ :=
  fun _ hY n hn f ↦ eq_zero_from_distTriang hT (h₁ hY n hn) (h₃ hY n hn) f

/-- `standardAcyclic Delta` is closed under extensions in distinguished triangles. -/
theorem standardAcyclic_of_distTriang {Delta : ObjectProperty C} (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : standardAcyclic Delta T.obj₁)
    (h₃ : standardAcyclic Delta T.obj₃) : standardAcyclic Delta T.obj₂ :=
  fun _ hX n hn f ↦ eq_zero_to_shift_distTriang hT n (h₁ hX n hn) (h₃ hX n hn) f

/-- `ringelTilting Delta Nabla` is closed under extensions in distinguished triangles. -/
theorem ringelTilting_of_distTriang {Delta Nabla : ObjectProperty C} (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : ringelTilting Delta Nabla T.obj₁)
    (h₃ : ringelTilting Delta Nabla T.obj₃) : ringelTilting Delta Nabla T.obj₂ :=
  ⟨costandardAcyclic_of_distTriang T hT h₁.1 h₃.1, standardAcyclic_of_distTriang T hT h₁.2 h₃.2⟩

/-- `degOneStandardCriterion Nabla` is closed under extensions in distinguished triangles. -/
theorem degOneStandardCriterion_of_distTriang {Nabla : ObjectProperty C} (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : degOneStandardCriterion Nabla T.obj₁)
    (h₃ : degOneStandardCriterion Nabla T.obj₃) : degOneStandardCriterion Nabla T.obj₂ :=
  fun _ hY f ↦ eq_zero_from_distTriang hT (h₁ hY) (h₃ hY) f

/-- `degOneCostandardCriterion Delta` is closed under extensions in distinguished triangles. -/
theorem degOneCostandardCriterion_of_distTriang {Delta : ObjectProperty C} (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : degOneCostandardCriterion Delta T.obj₁)
    (h₃ : degOneCostandardCriterion Delta T.obj₃) : degOneCostandardCriterion Delta T.obj₂ :=
  fun _ hX f ↦ eq_zero_to_shift_distTriang hT 1 (h₁ hX) (h₃ hX) f

/-- `degOneRingelTilting Delta Nabla` is closed under extensions in distinguished triangles. -/
theorem degOneRingelTilting_of_distTriang {Delta Nabla : ObjectProperty C} (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : degOneRingelTilting Delta Nabla T.obj₁)
    (h₃ : degOneRingelTilting Delta Nabla T.obj₃) : degOneRingelTilting Delta Nabla T.obj₂ :=
  ⟨degOneStandardCriterion_of_distTriang T hT h₁.1 h₃.1,
    degOneCostandardCriterion_of_distTriang T hT h₁.2 h₃.2⟩

/-- `costandardAcyclic Nabla` satisfies `ObjectProperty.IsTriangulatedClosed₂`. -/
instance instIsTriangulatedClosed₂CostandardAcyclic (Nabla : ObjectProperty C) :
    (costandardAcyclic Nabla).IsTriangulatedClosed₂ := .mk' costandardAcyclic_of_distTriang

/-- `standardAcyclic Delta` satisfies `ObjectProperty.IsTriangulatedClosed₂`. -/
instance instIsTriangulatedClosed₂StandardAcyclic (Delta : ObjectProperty C) :
    (standardAcyclic Delta).IsTriangulatedClosed₂ := .mk' standardAcyclic_of_distTriang

/-- `ringelTilting Delta Nabla` satisfies `ObjectProperty.IsTriangulatedClosed₂`. -/
instance instIsTriangulatedClosed₂RingelTilting (Delta Nabla : ObjectProperty C) :
    (ringelTilting Delta Nabla).IsTriangulatedClosed₂ := .mk' ringelTilting_of_distTriang

/-- `degOneStandardCriterion Nabla` satisfies `ObjectProperty.IsTriangulatedClosed₂`. -/
instance instIsTriangulatedClosed₂DegOneStandardCriterion (Nabla : ObjectProperty C) :
    (degOneStandardCriterion Nabla).IsTriangulatedClosed₂ :=
  .mk' degOneStandardCriterion_of_distTriang

/-- `degOneCostandardCriterion Delta` satisfies `ObjectProperty.IsTriangulatedClosed₂`. -/
instance instIsTriangulatedClosed₂DegOneCostandardCriterion (Delta : ObjectProperty C) :
    (degOneCostandardCriterion Delta).IsTriangulatedClosed₂ :=
  .mk' degOneCostandardCriterion_of_distTriang

/-- `degOneRingelTilting Delta Nabla` satisfies `ObjectProperty.IsTriangulatedClosed₂`. -/
instance instIsTriangulatedClosed₂DegOneRingelTilting (Delta Nabla : ObjectProperty C) :
    (degOneRingelTilting Delta Nabla).IsTriangulatedClosed₂ :=
  .mk' degOneRingelTilting_of_distTriang

/-- The *triangulated filtered hull* $\mathrm{Filt}(\mathcal{P})$ of an object property `P` in a
pretriangulated category `C`: the smallest object property on `C` containing all zero objects,
containing `P`, closed under isomorphisms, and closed under extensions in distinguished
triangles. -/
inductive filteredHull (P : ObjectProperty C) : ObjectProperty C
  /-- Every zero object of `C` belongs to `filteredHull P`. -/
  | of_isZero {Z : C} : Limits.IsZero Z → filteredHull P Z
  /-- Every object satisfying `P` belongs to `filteredHull P`. -/
  | of_mem {M : C} : P M → filteredHull P M
  /-- `filteredHull P` is closed under isomorphisms. -/
  | of_iso {M N : C} : (M ≅ N) → filteredHull P M → filteredHull P N
  /-- `filteredHull P` is closed under extensions in distinguished triangles. -/
  | of_distTriang (T : Triangle C) :
      T ∈ distTriang C → filteredHull P T.obj₁ → filteredHull P T.obj₃ → filteredHull P T.obj₂

/-- `filteredHull P` contains the zero object of `C`. -/
instance instContainsZeroFilteredHull (P : ObjectProperty C) :
    (filteredHull P).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero C, .of_isZero (Limits.isZero_zero C)⟩

/-- `filteredHull P` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsFilteredHull (P : ObjectProperty C) :
    (filteredHull P).IsClosedUnderIsomorphisms where
  of_iso e h := .of_iso e h

/-- `filteredHull P` is closed under extensions in distinguished triangles. -/
instance instIsTriangulatedClosed₂FilteredHull (P : ObjectProperty C) :
    (filteredHull P).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ .of_distTriang T hT h₁ h₃

/-- `P` is contained in `filteredHull P`. -/
theorem le_filteredHull (P : ObjectProperty C) : P ≤ filteredHull P := fun _ ↦ .of_mem

/-- `filteredHull` is monotone with respect to `≤` on object properties. -/
@[gcongr]
theorem filteredHull_mono {P Q : ObjectProperty C} (hPQ : P ≤ Q) :
    filteredHull P ≤ filteredHull Q := by
  intro M hM
  induction hM with
  | of_isZero hZ => exact .of_isZero hZ
  | of_mem hP => exact .of_mem (hPQ _ hP)
  | of_iso e _ ih => exact .of_iso e ih
  | of_distTriang T hT _ _ ih₁ ih₃ => exact .of_distTriang T hT ih₁ ih₃

/-- `filteredHull P` is closed under binary biproducts via the split distinguished triangle
`M₁ ⟶ M₁ ⊞ M₂ ⟶ M₂ ⟶ M₁⟦1⟧`. -/
theorem filteredHull_biprod {P : ObjectProperty C} {M₁ M₂ : C}
    (h₁ : filteredHull P M₁) (h₂ : filteredHull P M₂) : filteredHull P (M₁ ⊞ M₂) :=
  .of_distTriang (binaryBiproductTriangle M₁ M₂) (binaryBiproductTriangle_distinguished M₁ M₂) h₁ h₂

/-- Minimality of `filteredHull P` with respect to explicit zero, isomorphism, and distinguished
triangle extension closure hypotheses. -/
theorem filteredHull_le_of_closed {P Q : ObjectProperty C}
    (hZero : ∀ ⦃Z : C⦄, Limits.IsZero Z → Q Z) (hPQ : P ≤ Q)
    (hIso : ∀ ⦃M N : C⦄, (M ≅ N) → Q M → Q N)
    (hExt : ∀ (T : Triangle C), T ∈ distTriang C → Q T.obj₁ → Q T.obj₃ → Q T.obj₂) :
    filteredHull P ≤ Q := by
  intro M hM
  induction hM with
  | of_isZero hZ => exact hZero hZ
  | of_mem hP => exact hPQ _ hP
  | of_iso e _ ih => exact hIso e ih
  | of_distTriang T hT _ _ ih₁ ih₃ => exact hExt T hT ih₁ ih₃

/-- Universal minimality property of `filteredHull P`: if `Q` contains a zero object, is closed
under isomorphisms, and satisfies `IsTriangulatedClosed₂`, then `P ≤ Q` implies
`filteredHull P ≤ Q`. -/
theorem filteredHull_le {P Q : ObjectProperty C} [Q.ContainsZero] [Q.IsClosedUnderIsomorphisms]
    [Q.IsTriangulatedClosed₂] (hPQ : P ≤ Q) : filteredHull P ≤ Q :=
  filteredHull_le_of_closed (fun _ hZ ↦ Q.prop_of_isZero hZ) hPQ
    (fun _ _ e hM ↦ Q.prop_of_iso e hM) (fun T hT h₁ h₃ ↦ Q.ext_of_isTriangulatedClosed₂ T hT h₁ h₃)

/-- Galois-closure characterization of `filteredHull P`. -/
theorem filteredHull_le_iff {P Q : ObjectProperty C} [Q.ContainsZero] [Q.IsClosedUnderIsomorphisms]
    [Q.IsTriangulatedClosed₂] : filteredHull P ≤ Q ↔ P ≤ Q :=
  ⟨(le_filteredHull P).trans, filteredHull_le⟩

/-- The class of objects admitting a *finite `Delta`-filtration*, defined as
`filteredHull Delta`. -/
def hasDeltaFiltration (Delta : ObjectProperty C) : ObjectProperty C := filteredHull Delta

/-- Definitional unfolding of `PaperLib.CategoryTheory.hasDeltaFiltration`. -/
theorem hasDeltaFiltration_def (Delta : ObjectProperty C) :
    hasDeltaFiltration Delta = filteredHull Delta := by rfl

/-- Membership characterization of `hasDeltaFiltration Delta` as `filteredHull Delta`. -/
@[simp, grind =]
theorem prop_hasDeltaFiltration_iff {Delta : ObjectProperty C} {M : C} :
    hasDeltaFiltration Delta M ↔ filteredHull Delta M := Iff.rfl

/-- The class of objects admitting a *finite `Nabla`-filtration*, defined as
`filteredHull Nabla`. -/
def hasNablaFiltration (Nabla : ObjectProperty C) : ObjectProperty C := filteredHull Nabla

/-- Definitional unfolding of `PaperLib.CategoryTheory.hasNablaFiltration`. -/
theorem hasNablaFiltration_def (Nabla : ObjectProperty C) :
    hasNablaFiltration Nabla = filteredHull Nabla := by rfl

/-- Membership characterization of `hasNablaFiltration Nabla` as `filteredHull Nabla`. -/
@[simp, grind =]
theorem prop_hasNablaFiltration_iff {Nabla : ObjectProperty C} {M : C} :
    hasNablaFiltration Nabla M ↔ filteredHull Nabla M := Iff.rfl

/-- The class of *filtration-tilting* objects relative to `(Delta, Nabla)`, defined as
`hasDeltaFiltration Delta ⊓ hasNablaFiltration Nabla`. -/
def isFiltrationTilting (Delta Nabla : ObjectProperty C) : ObjectProperty C :=
  hasDeltaFiltration Delta ⊓ hasNablaFiltration Nabla

/-- Definitional unfolding of `PaperLib.CategoryTheory.isFiltrationTilting`. -/
theorem isFiltrationTilting_def (Delta Nabla : ObjectProperty C) :
    isFiltrationTilting Delta Nabla = hasDeltaFiltration Delta ⊓ hasNablaFiltration Nabla := by rfl

/-- Membership characterization of `isFiltrationTilting Delta Nabla` as the conjunction of
`hasDeltaFiltration Delta` and `hasNablaFiltration Nabla`. -/
@[grind =]
theorem prop_isFiltrationTilting_iff {Delta Nabla : ObjectProperty C} {M : C} :
    isFiltrationTilting Delta Nabla M ↔ hasDeltaFiltration Delta M ∧ hasNablaFiltration Nabla M :=
  Iff.rfl

/-- The triangulated filtered hull of the empty object property `⊥` consists solely of zero
objects. -/
theorem filteredHull_bot_le_isZero {M : C} (hM : filteredHull (⊥ : ObjectProperty C) M) :
    Limits.IsZero M := by
  refine filteredHull_le_of_closed (P := ⊥) (Q := fun X ↦ Limits.IsZero X)
    (fun _ hZ ↦ hZ) (fun _ h ↦ False.elim h) (fun _ _ e hZ ↦ hZ.of_iso e.symm)
    (fun T hT h₁ h₃ ↦ ?_) M hM
  exact (Limits.IsZero.iff_id_eq_zero T.obj₂).mpr
    (eq_zero_from_distTriang hT (fun g ↦ h₁.eq_of_src g 0) (fun g ↦ h₃.eq_of_src g 0) (𝟙 T.obj₂))

/-- No non-zero object lies in `filteredHull ⊥`. -/
theorem not_filteredHull_bot_of_not_isZero {M : C} (hM : ¬ Limits.IsZero M) :
    ¬ filteredHull (⊥ : ObjectProperty C) M :=
  fun h ↦ hM (filteredHull_bot_le_isZero h)

/-- Every object `M` belongs to `hasDeltaFiltration (ObjectProperty.singleton M)`. -/
theorem hasDeltaFiltration_singleton_self (M : C) :
    hasDeltaFiltration (ObjectProperty.singleton M) M :=
  .of_mem ((ObjectProperty.singleton_iff M M).mpr rfl)

/-- No non-zero object admits a `⊥`-Delta-filtration. -/
theorem not_hasDeltaFiltration_bot_of_not_isZero {M : C} (hM : ¬ Limits.IsZero M) :
    ¬ hasDeltaFiltration (⊥ : ObjectProperty C) M :=
  not_filteredHull_bot_of_not_isZero hM

/-- Every object `M` belongs to `hasNablaFiltration (ObjectProperty.singleton M)`. -/
theorem hasNablaFiltration_singleton_self (M : C) :
    hasNablaFiltration (ObjectProperty.singleton M) M :=
  .of_mem ((ObjectProperty.singleton_iff M M).mpr rfl)

/-- No non-zero object admits a `⊥`-Nabla-filtration. -/
theorem not_hasNablaFiltration_bot_of_not_isZero {M : C} (hM : ¬ Limits.IsZero M) :
    ¬ hasNablaFiltration (⊥ : ObjectProperty C) M :=
  not_filteredHull_bot_of_not_isZero hM

/-- Every object `M` is filtration-tilting relative to `({M}, {M})`. -/
theorem isFiltrationTilting_singleton_self (M : C) :
    isFiltrationTilting (ObjectProperty.singleton M) (ObjectProperty.singleton M) M :=
  ⟨hasDeltaFiltration_singleton_self M, hasNablaFiltration_singleton_self M⟩

/-- No non-zero object is filtration-tilting relative to `(⊥, ⊥)`. -/
theorem not_isFiltrationTilting_bot_of_not_isZero {M : C} (hM : ¬ Limits.IsZero M) :
    ¬ isFiltrationTilting (⊥ : ObjectProperty C) (⊥ : ObjectProperty C) M :=
  fun h ↦ not_hasDeltaFiltration_bot_of_not_isZero hM h.1

/-- When `(Delta, Nabla)` is properly stratified, every object in `filteredHull Delta` is
costandard-acyclic. -/
theorem filteredHull_le_costandardAcyclic {Delta Nabla : ObjectProperty C}
    (h : IsProperlyStratified Delta Nabla) : filteredHull Delta ≤ costandardAcyclic Nabla :=
  filteredHull_le (isProperlyStratified_iff_le_costandardAcyclic.mp h)

/-- When `(Delta, Nabla)` is properly stratified, every object in `filteredHull Delta` satisfies the
degree-`1` standard criterion. -/
theorem filteredHull_le_degOneStandardCriterion {Delta Nabla : ObjectProperty C}
    (h : IsProperlyStratified Delta Nabla) : filteredHull Delta ≤ degOneStandardCriterion Nabla :=
  (filteredHull_le_costandardAcyclic h).trans (costandardAcyclic_le_degOneStandardCriterion Nabla)

/-- When `(Delta, Nabla)` is properly stratified, every object in `filteredHull Nabla` is
standard-acyclic. -/
theorem filteredHull_le_standardAcyclic {Delta Nabla : ObjectProperty C}
    (h : IsProperlyStratified Delta Nabla) : filteredHull Nabla ≤ standardAcyclic Delta :=
  filteredHull_le (isProperlyStratified_iff_le_standardAcyclic.mp h)

/-- When `(Delta, Nabla)` is properly stratified, every object in `filteredHull Nabla` satisfies the
degree-`1` costandard criterion. -/
theorem filteredHull_le_degOneCostandardCriterion {Delta Nabla : ObjectProperty C}
    (h : IsProperlyStratified Delta Nabla) :
    filteredHull Nabla ≤ degOneCostandardCriterion Delta :=
  (filteredHull_le_standardAcyclic h).trans (standardAcyclic_le_degOneCostandardCriterion Delta)

/-- When `(Delta, Nabla)` is properly stratified, every filtration-tilting object is a Ringel
tilting object. -/
theorem isFiltrationTilting_le_ringelTilting {Delta Nabla : ObjectProperty C}
    (h : IsProperlyStratified Delta Nabla) :
    isFiltrationTilting Delta Nabla ≤ ringelTilting Delta Nabla :=
  inf_le_inf (filteredHull_le_costandardAcyclic h) (filteredHull_le_standardAcyclic h)

/-- When `(Delta, Nabla)` is properly stratified, every filtration-tilting object satisfies the
degree-`1` Ringel tilting criterion. -/
theorem isFiltrationTilting_le_degOneRingelTilting {Delta Nabla : ObjectProperty C}
    (h : IsProperlyStratified Delta Nabla) :
    isFiltrationTilting Delta Nabla ≤ degOneRingelTilting Delta Nabla :=
  (isFiltrationTilting_le_ringelTilting h).trans (ringelTilting_le_degOneRingelTilting Delta Nabla)

end Pretriangulated

/-! ### 2. Contravariant Verdier–Ringel duality -/

section VerdierRingelDuality

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive]

/-- Contravariant Verdier–Ringel duality isomorphism on shifted morphism groups: given an additive,
fully faithful contravariant functor `D : Cᵒᵖ ⥤ C` and shift-inversion isomorphisms
`σ n Y : D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧`, there is an explicit additive
equivalence `(X ⟶ Y⟦n⟧) ≃+ (D.obj (Opposite.op Y) ⟶ (D.obj (Opposite.op X))⟦n⟧)`. -/
noncomputable def shiftedHomDualAddEquiv (D : Cᵒᵖ ⥤ C) [D.Additive] [D.Full] [D.Faithful]
    (σ : ∀ (n : ℤ) (Y : C), D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧)
    (X Y : C) (n : ℤ) :
    (X ⟶ Y⟦n⟧) ≃+ (D.obj (Opposite.op Y) ⟶ (D.obj (Opposite.op X))⟦n⟧) where
  toFun f :=
    (shiftNegShift (D.obj (Opposite.op Y)) n).inv ≫ ((σ n Y).inv ≫ D.map f.op)⟦n⟧'
  invFun g :=
    (D.preimage ((σ n Y).hom ≫ g⟦-n⟧' ≫ (shiftShiftNeg (D.obj (Opposite.op X)) n).hom)).unop
  left_inv f := by
    have hshift :
        ((shiftNegShift (D.obj (Opposite.op Y)) n).inv ≫ ((σ n Y).inv ≫ D.map f.op)⟦n⟧')⟦-n⟧' ≫
          (shiftShiftNeg (D.obj (Opposite.op X)) n).hom = (σ n Y).inv ≫ D.map f.op :=
      ((shiftEquiv C n).symm.toAdjunction.homEquiv
        (D.obj (Opposite.op Y)) (D.obj (Opposite.op X))).symm_apply_apply ((σ n Y).inv ≫ D.map f.op)
    apply Quiver.Hom.op_inj
    apply D.map_injective
    rw [Quiver.Hom.op_unop, D.map_preimage, hshift, Iso.hom_inv_id_assoc]
  right_inv g := by
    dsimp only
    rw [Quiver.Hom.op_unop, D.map_preimage, Iso.inv_hom_id_assoc]
    exact ((shiftEquiv C n).symm.toAdjunction.homEquiv
      (D.obj (Opposite.op Y)) (D.obj (Opposite.op X))).apply_symm_apply g
  map_add' f₁ f₂ := by simp only [op_add, Functor.map_add, Preadditive.comp_add]

/-- Forward evaluation formula for `PaperLib.CategoryTheory.shiftedHomDualAddEquiv`. -/
@[simp]
theorem shiftedHomDualAddEquiv_apply (D : Cᵒᵖ ⥤ C) [D.Additive] [D.Full] [D.Faithful]
    (σ : ∀ (n : ℤ) (Y : C), D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧)
    (X Y : C) (n : ℤ) (f : X ⟶ Y⟦n⟧) :
    shiftedHomDualAddEquiv D σ X Y n f =
      (shiftNegShift (D.obj (Opposite.op Y)) n).inv ≫ ((σ n Y).inv ≫ D.map f.op)⟦n⟧' := by rfl

/-- Inverse evaluation formula for `PaperLib.CategoryTheory.shiftedHomDualAddEquiv`. -/
@[simp]
theorem shiftedHomDualAddEquiv_symm_apply (D : Cᵒᵖ ⥤ C) [D.Additive] [D.Full] [D.Faithful]
    (σ : ∀ (n : ℤ) (Y : C), D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧)
    (X Y : C) (n : ℤ) (g : D.obj (Opposite.op Y) ⟶ (D.obj (Opposite.op X))⟦n⟧) :
    (shiftedHomDualAddEquiv D σ X Y n).symm g =
      (D.preimage ((σ n Y).hom ≫ g⟦-n⟧' ≫ (shiftShiftNeg (D.obj (Opposite.op X)) n).hom)).unop := by
  rfl

/-- Contravariant Verdier–Ringel duality reverses positive shift-orthogonality. -/
theorem isPosShiftOrthogonal_dual_iff (D : Cᵒᵖ ⥤ C) [D.Additive] [D.Full] [D.Faithful]
    (σ : ∀ (n : ℤ) (Y : C), D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧)
    (X Y : C) :
    IsPosShiftOrthogonal (D.obj (Opposite.op Y)) (D.obj (Opposite.op X)) ↔
      IsPosShiftOrthogonal X Y :=
  ⟨fun h n hn f ↦ (shiftedHomDualAddEquiv D σ X Y n).map_eq_zero_iff.mp
      (h n hn (shiftedHomDualAddEquiv D σ X Y n f)),
    fun h n hn g ↦ (shiftedHomDualAddEquiv D σ X Y n).symm.map_eq_zero_iff.mp
      (h n hn ((shiftedHomDualAddEquiv D σ X Y n).symm g))⟩

private lemma degOneHom_dual_eq_zero_iff (D : Cᵒᵖ ⥤ C) [D.Additive] [D.Full] [D.Faithful]
    (σ : ∀ (n : ℤ) (Y : C), D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧)
    (X Y : C) :
    (∀ (g : D.obj (Opposite.op Y) ⟶ (D.obj (Opposite.op X))⟦(1 : ℤ)⟧), g = 0) ↔
      ∀ (f : X ⟶ Y⟦(1 : ℤ)⟧), f = 0 :=
  ⟨fun h f ↦ (shiftedHomDualAddEquiv D σ X Y 1).map_eq_zero_iff.mp
      (h (shiftedHomDualAddEquiv D σ X Y 1 f)),
    fun h g ↦ (shiftedHomDualAddEquiv D σ X Y 1).symm.map_eq_zero_iff.mp
      (h ((shiftedHomDualAddEquiv D σ X Y 1).symm g))⟩

/-- If `D` carries `Nabla` into `Delta` and every `X` in `Delta` is isomorphic to
`D.obj (Opposite.op Y)` for some `Y` in `Nabla`, then `D.obj (Opposite.op M)` is standard-acyclic
if and only if `M` is costandard-acyclic. -/
theorem standardAcyclic_dual_iff_costandardAcyclic (D : Cᵒᵖ ⥤ C) [D.Additive] [D.Full] [D.Faithful]
    (σ : ∀ (n : ℤ) (Y : C), D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧)
    {Delta Nabla : ObjectProperty C}
    (hND : ∀ ⦃Y : C⦄, Nabla Y → Delta (D.obj (Opposite.op Y)))
    (hEssD : ∀ ⦃X : C⦄, Delta X → ∃ Y : C, Nabla Y ∧ Nonempty (X ≅ D.obj (Opposite.op Y)))
    (M : C) :
    standardAcyclic Delta (D.obj (Opposite.op M)) ↔ costandardAcyclic Nabla M := by
  refine ⟨fun h Y hY ↦ (isPosShiftOrthogonal_dual_iff D σ M Y).mp (h (hND hY)), fun h X hX ↦ ?_⟩
  obtain ⟨Y, hY, ⟨e⟩⟩ := hEssD hX
  exact ((isPosShiftOrthogonal_dual_iff D σ M Y).mpr (h hY)).of_iso e.symm (Iso.refl _)

/-- If `D` carries `Nabla` into `Delta` and every `X` in `Delta` is isomorphic to
`D.obj (Opposite.op Y)` for some `Y` in `Nabla`, then `D.obj (Opposite.op M)` satisfies the
degree-`1` costandard criterion if and only if `M` satisfies the degree-`1` standard criterion. -/
theorem degOneCostandardCriterion_dual_iff_degOneStandardCriterion
    (D : Cᵒᵖ ⥤ C) [D.Additive] [D.Full] [D.Faithful]
    (σ : ∀ (n : ℤ) (Y : C), D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧)
    {Delta Nabla : ObjectProperty C}
    (hND : ∀ ⦃Y : C⦄, Nabla Y → Delta (D.obj (Opposite.op Y)))
    (hEssD : ∀ ⦃X : C⦄, Delta X → ∃ Y : C, Nabla Y ∧ Nonempty (X ≅ D.obj (Opposite.op Y)))
    (M : C) :
    degOneCostandardCriterion Delta (D.obj (Opposite.op M)) ↔ degOneStandardCriterion Nabla M := by
  refine ⟨fun h Y hY ↦ (degOneHom_dual_eq_zero_iff D σ M Y).mp (h (hND hY)), fun h X hX f ↦ ?_⟩
  obtain ⟨Y, hY, ⟨e⟩⟩ := hEssD hX
  rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc,
    (degOneHom_dual_eq_zero_iff D σ M Y).mpr (h hY) (e.inv ≫ f), Limits.comp_zero]

/-- If `D` carries `Delta` into `Nabla` and every `Y` in `Nabla` is isomorphic to
`D.obj (Opposite.op X)` for some `X` in `Delta`, then `D.obj (Opposite.op M)` is costandard-acyclic
if and only if `M` is standard-acyclic. -/
theorem costandardAcyclic_dual_iff_standardAcyclic (D : Cᵒᵖ ⥤ C) [D.Additive] [D.Full] [D.Faithful]
    (σ : ∀ (n : ℤ) (Y : C), D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧)
    {Delta Nabla : ObjectProperty C}
    (hDN : ∀ ⦃X : C⦄, Delta X → Nabla (D.obj (Opposite.op X)))
    (hEssN : ∀ ⦃Y : C⦄, Nabla Y → ∃ X : C, Delta X ∧ Nonempty (Y ≅ D.obj (Opposite.op X)))
    (M : C) :
    costandardAcyclic Nabla (D.obj (Opposite.op M)) ↔ standardAcyclic Delta M := by
  refine ⟨fun h X hX ↦ (isPosShiftOrthogonal_dual_iff D σ X M).mp (h (hDN hX)), fun h Y hY ↦ ?_⟩
  obtain ⟨X, hX, ⟨e⟩⟩ := hEssN hY
  exact ((isPosShiftOrthogonal_dual_iff D σ X M).mpr (h hX)).of_iso (Iso.refl _) e.symm

/-- If `D` carries `Delta` into `Nabla` and every `Y` in `Nabla` is isomorphic to
`D.obj (Opposite.op X)` for some `X` in `Delta`, then `D.obj (Opposite.op M)` satisfies the
degree-`1` standard criterion if and only if `M` satisfies the degree-`1` costandard criterion. -/
theorem degOneStandardCriterion_dual_iff_degOneCostandardCriterion
    (D : Cᵒᵖ ⥤ C) [D.Additive] [D.Full] [D.Faithful]
    (σ : ∀ (n : ℤ) (Y : C), D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧)
    {Delta Nabla : ObjectProperty C}
    (hDN : ∀ ⦃X : C⦄, Delta X → Nabla (D.obj (Opposite.op X)))
    (hEssN : ∀ ⦃Y : C⦄, Nabla Y → ∃ X : C, Delta X ∧ Nonempty (Y ≅ D.obj (Opposite.op X)))
    (M : C) :
    degOneStandardCriterion Nabla (D.obj (Opposite.op M)) ↔ degOneCostandardCriterion Delta M := by
  refine ⟨fun h X hX ↦ (degOneHom_dual_eq_zero_iff D σ X M).mp (h (hDN hX)), fun h Y hY f ↦ ?_⟩
  obtain ⟨X, hX, ⟨e⟩⟩ := hEssN hY
  rw [← Category.comp_id f, ← (shiftFunctor C (1 : ℤ)).map_id, ← e.hom_inv_id,
    Functor.map_comp, ← Category.assoc,
    (degOneHom_dual_eq_zero_iff D σ X M).mpr (h hX) (f ≫ (shiftFunctor C (1 : ℤ)).map e.hom),
    Limits.zero_comp]

/-- Under symmetric Verdier–Ringel duality between `Delta` and `Nabla`, `D.obj (Opposite.op M)` is
a Ringel tilting object if and only if `M` is. -/
theorem ringelTilting_dual_iff (D : Cᵒᵖ ⥤ C) [D.Additive] [D.Full] [D.Faithful]
    (σ : ∀ (n : ℤ) (Y : C), D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧)
    {Delta Nabla : ObjectProperty C}
    (hND : ∀ ⦃Y : C⦄, Nabla Y → Delta (D.obj (Opposite.op Y)))
    (hEssD : ∀ ⦃X : C⦄, Delta X → ∃ Y : C, Nabla Y ∧ Nonempty (X ≅ D.obj (Opposite.op Y)))
    (hDN : ∀ ⦃X : C⦄, Delta X → Nabla (D.obj (Opposite.op X)))
    (hEssN : ∀ ⦃Y : C⦄, Nabla Y → ∃ X : C, Delta X ∧ Nonempty (Y ≅ D.obj (Opposite.op X)))
    (M : C) :
    ringelTilting Delta Nabla (D.obj (Opposite.op M)) ↔ ringelTilting Delta Nabla M := by
  rw [prop_ringelTilting_iff, prop_ringelTilting_iff,
    costandardAcyclic_dual_iff_standardAcyclic D σ hDN hEssN M,
    standardAcyclic_dual_iff_costandardAcyclic D σ hND hEssD M, and_comm]

/-- Under symmetric Verdier–Ringel duality between `Delta` and `Nabla`, `D.obj (Opposite.op M)`
satisfies the degree-`1` Ringel tilting criterion if and only if `M` does. -/
theorem degOneRingelTilting_dual_iff (D : Cᵒᵖ ⥤ C) [D.Additive] [D.Full] [D.Faithful]
    (σ : ∀ (n : ℤ) (Y : C), D.obj (Opposite.op (Y⟦n⟧)) ≅ (D.obj (Opposite.op Y))⟦-n⟧)
    {Delta Nabla : ObjectProperty C}
    (hND : ∀ ⦃Y : C⦄, Nabla Y → Delta (D.obj (Opposite.op Y)))
    (hEssD : ∀ ⦃X : C⦄, Delta X → ∃ Y : C, Nabla Y ∧ Nonempty (X ≅ D.obj (Opposite.op Y)))
    (hDN : ∀ ⦃X : C⦄, Delta X → Nabla (D.obj (Opposite.op X)))
    (hEssN : ∀ ⦃Y : C⦄, Nabla Y → ∃ X : C, Delta X ∧ Nonempty (Y ≅ D.obj (Opposite.op X)))
    (M : C) :
    degOneRingelTilting Delta Nabla (D.obj (Opposite.op M)) ↔
      degOneRingelTilting Delta Nabla M := by
  rw [prop_degOneRingelTilting_iff, prop_degOneRingelTilting_iff,
    degOneStandardCriterion_dual_iff_degOneCostandardCriterion D σ hDN hEssN M,
    degOneCostandardCriterion_dual_iff_degOneStandardCriterion D σ hND hEssD M, and_comm]

end VerdierRingelDuality

end PaperLib.CategoryTheory
