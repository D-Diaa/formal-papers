module

public import PaperLib.Algebra.DifferentialGraded.MaurerCartan
public import TauCeti.CategoryTheory.DG.EndAlgebra
public import TauCeti.CategoryTheory.DG.Twisted.Basic

import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Maurer--Cartan Curvature, Affine Gauge Equivalence, and Twisted Objects

In a differential graded category `C` over a commutative ring `R`, perturbing the differential of
an object `X : C` by a degree-one endomorphism `δ : DGHom R 1 X X` is governed by the enriched
Maurer--Cartan curvature `CategoryTheory.DG.dgMCCurvature R δ = d δ - dgComp δ δ` in degree two,
whose vanishing characterizes twisted objects `(X, δ)` in `TauCeti.DGTwistedObject R C`.

A chain-level gauge transformation `u : CategoryTheory.DG.DGDegZeroAut R X` is a degree-zero
graded automorphism `(u.hom, u.inv)` satisfying `u.hom ▷ u.inv = 1_X = u.inv ▷ u.hom`, *without*
requiring `d u.hom = 0`. Under Keller-ordered multiplication `(u * v).hom = v.hom ▷ u.hom`, the
type `CategoryTheory.DG.DGDegZeroAut R X` forms a group acting from the left on `DGHom R 1 X X` via
the categorical affine gauge transformation
`CategoryTheory.DG.dgGaugeTransform R u δ = u.inv ▷ δ ▷ u.hom - u.inv ▷ d u.hom`:

1. **Curvature, degree-zero automorphisms, and affine gauge equivalence**:
   `CategoryTheory.DG.dgMCCurvature`, `CategoryTheory.DG.DGDegZeroAut` (with `Group` structure,
   inverse uniqueness, and closedness symmetry), `CategoryTheory.DG.dgGaugeTransform`, and
   `CategoryTheory.DG.IsDGGaugeEquivalent`.
2. **Endomorphism differential graded algebra dictionary**: the canonical group isomorphism
   `CategoryTheory.DG.DGDegZeroAut.endUnitsMulEquiv : DGDegZeroAut R X ≃* (DGEnd.grading R X 0)ˣ`
   and exact compatibility of `DirectSum.lof` with `TauCeti.mcCurvature` and
   `TauCeti.gaugeTransform` on `TauCeti.DGEnd R X`
   (`CategoryTheory.DG.EndAlgebra.lof_dgMCCurvature`,
   `CategoryTheory.DG.EndAlgebra.lof_dgGaugeTransform`).
3. **Bianchi identity, left action, and curvature conjugation**: the categorical Bianchi identity
   `CategoryTheory.DG.dgDifferential_dgMCCurvature_add_commutator`, derivative of the inverse
   `CategoryTheory.DG.DGDegZeroAut.dgDifferential_inv`, scoped left group action
   `CategoryTheory.DG.dgGaugeMulAction` (`open scoped CategoryTheory.DG.Gauge`), equivalence
   relation `CategoryTheory.DG.dgGaugeSetoid`, curvature conjugation
   `CategoryTheory.DG.dgMCCurvature_dgGaugeTransform`, scoped restricted Maurer--Cartan action
   `CategoryTheory.DG.dgMaurerCartanMulAction`, and `CategoryTheory.DG.Twisted.twistByGauge`.
4. **Classification of twisted-object gauge isomorphisms, functoriality, and witnesses**: exact
   formulas for the twisted differentials of `u.hom` and `u.inv` in `TauCeti.DGTwistedObject R C`,
   the three-way equivalence (`List.TFAE` and pairwise `↔`) with closedness in `Tw(C)`, explicit
   isomorphisms `CategoryTheory.DG.Twisted.gaugeClosedIso` in `Z⁰(Tw(C))` and
   `CategoryTheory.DG.Twisted.gaugeHomotopyIso` in `H⁰(Tw(C))`, compatibility with
   `CategoryTheory.EnrichedFunctor`, and all four nontrivial separation witnesses on
   `TauCeti.DGSingleObj` over `[Nontrivial R]` under standard Lean axioms.

## Main declarations

* `CategoryTheory.DG.dgMCCurvature`, `CategoryTheory.DG.dgMCCurvature_eq_zero_iff`,
  `CategoryTheory.DG.Twisted.dgMCCurvature_twist`,
  `CategoryTheory.DG.dgDifferential_dgMCCurvature_add_commutator`.
* `CategoryTheory.DG.DGDegZeroAut`, `CategoryTheory.DG.DGDegZeroAut.dgDifferential_inv`,
  `CategoryTheory.DG.DGDegZeroAut.dgDifferential_hom_eq_zero_iff`,
  `CategoryTheory.DG.dgGaugeTransform`, `CategoryTheory.DG.IsDGGaugeEquivalent`,
  `CategoryTheory.DG.dgGaugeMulAction` (scoped in `CategoryTheory.DG.Gauge`),
  `CategoryTheory.DG.dgGaugeSetoid`, `CategoryTheory.DG.dgMCCurvature_dgGaugeTransform`,
  `CategoryTheory.DG.dgMCCurvature_dgGaugeTransform_eq_zero_iff`,
  `CategoryTheory.DG.dgMaurerCartanMulAction` (scoped in `CategoryTheory.DG.Gauge`),
  `CategoryTheory.DG.Twisted.twistByGauge`, `CategoryTheory.DG.Twisted.twistByGauge_def`.
* `CategoryTheory.DG.Twisted.dgHomEquiv_dgDifferential_hom`,
  `CategoryTheory.DG.Twisted.dgHomEquiv_dgDifferential_inv`,
  `CategoryTheory.DG.Twisted.tfae_dgGaugeTransform_eq`,
  `CategoryTheory.DG.Twisted.gaugeClosedIsoOfEq`, `CategoryTheory.DG.Twisted.gaugeClosedIso`,
  `CategoryTheory.DG.Twisted.gaugeHomotopyIsoOfEq`, `CategoryTheory.DG.Twisted.gaugeHomotopyIso`.
* `CategoryTheory.DG.DGDegZeroAut.endUnitsMulEquiv`,
  `CategoryTheory.DG.EndAlgebra.lof_dgMCCurvature`,
  `CategoryTheory.DG.EndAlgebra.lof_dgGaugeTransform`,
  `CategoryTheory.DG.EndAlgebra.isGaugeEquivalent_lof_iff`,
  `CategoryTheory.EnrichedFunctor.mapDGDegZeroAut`,
  `CategoryTheory.EnrichedFunctor.dgMap_dgMCCurvature`,
  `CategoryTheory.EnrichedFunctor.dgMap_dgGaugeTransform`.
* `CategoryTheory.DG.exists_dgMCCurvature_eq_zero_ne_zero`,
  `CategoryTheory.DG.exists_dgMCCurvature_ne_zero`,
  `CategoryTheory.DG.exists_ne_dgMCCurvature_eq_zero_isDGGaugeEquivalent`,
  `CategoryTheory.DG.exists_dgMCCurvature_eq_zero_not_isDGGaugeEquivalent`.
-/

@[expose] public section

open CategoryTheory DirectSum

namespace CategoryTheory.DG
open TauCeti
universe v u u₂

/-! ### 1. Enriched Maurer--Cartan Curvature and Categorical Bianchi Identity -/

section Curvature
variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

/-- The **enriched Maurer--Cartan curvature** `dgDifferential R 1 δ - dgComp R δ δ rfl` of a
degree-one endomorphism `δ : DGHom R 1 X X` in a differential graded category. -/
noncomputable def dgMCCurvature {X : C} (δ : DGHom R 1 X X) : DGHom R 2 X X :=
  dgDifferential R 1 δ - dgComp R δ δ rfl

/-- Definitional formula `dgMCCurvature R δ = dgDifferential R 1 δ - dgComp R δ δ rfl`. -/
theorem dgMCCurvature_def {X : C} (δ : DGHom R 1 X X) :
    dgMCCurvature R δ = dgDifferential R 1 δ - dgComp R δ δ rfl := rfl

/-- The enriched Maurer--Cartan curvature of the zero endomorphism vanishes. -/
@[simp, grind =]
theorem dgMCCurvature_zero (X : C) : dgMCCurvature R (0 : DGHom R 1 X X) = 0 := by
  rw [dgMCCurvature_def, map_zero, zero_dgComp, sub_zero]

/-- Vanishing of `dgMCCurvature R δ` is equivalent to the Maurer--Cartan equation
`dgDifferential R 1 δ = dgComp R δ δ rfl`. -/
theorem dgMCCurvature_eq_zero_iff {X : C} {δ : DGHom R 1 X X} :
    dgMCCurvature R δ = 0 ↔ dgDifferential R 1 δ = dgComp R δ δ rfl := sub_eq_zero

/-- The twisting endomorphism `P.twist` of any `P : DGTwistedObject R C` has zero curvature. -/
@[simp]
theorem Twisted.dgMCCurvature_twist (P : DGTwistedObject R C) :
    dgMCCurvature R P.twist = 0 := (dgMCCurvature_eq_zero_iff R).mpr P.dgDifferential_twist

/-- **Categorical Bianchi Identity**: for every `δ : DGHom R 1 X X`,
`dgDifferential R 2 (dgMCCurvature R δ) + dgComp R (dgMCCurvature R δ) δ rfl -
  dgComp R δ (dgMCCurvature R δ) rfl = 0`. -/
theorem dgDifferential_dgMCCurvature_add_commutator {X : C} (δ : DGHom R 1 X X) :
    dgDifferential R 2 (dgMCCurvature R δ) + dgComp R (n := 2 + 1) (dgMCCurvature R δ) δ rfl -
      dgComp R (n := 2 + 1) δ (dgMCCurvature R δ) rfl = 0 := by
  have hdd : dgDifferential R 2 (dgDifferential R 1 δ) = 0 := dgDifferential_dgDifferential R δ
  have hdcomp : dgDifferential R 2 (dgComp R (n := 2) δ δ rfl) =
      dgComp R (n := 2 + 1) (dgDifferential R 1 δ) δ rfl -
        dgComp R (n := 2 + 1) δ (dgDifferential R 1 δ) rfl := by
    have hleib := dgDifferential_dgComp R (n := 2) δ δ rfl
    rwa [Int.negOnePow_one, Units.neg_smul, one_smul, ← sub_eq_add_neg] at hleib
  have hassoc := dgComp_assoc R (pq := 2) (qr := 2) (n := 2 + 1) δ δ δ rfl rfl rfl
  rw [dgMCCurvature_def, map_sub, hdd, hdcomp, zero_sub,
    sub_eq_add_neg (dgDifferential R 1 δ), add_dgComp, neg_dgComp, dgComp_add, dgComp_neg, hassoc]
  abel
end Curvature

/-! ### 2. Degree-Zero Automorphisms and Keller-Ordered Group Structure -/

section DegZeroAut
variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

/-- A **degree-zero automorphism** of `X : C` in a differential graded category over `R`: mutually
inverse degree-zero endomorphisms `(hom, inv)`, with *no* closedness hypothesis on `hom`. -/
@[ext]
structure DGDegZeroAut (X : C) where
  /-- The forward degree-zero endomorphism `u.hom : DGHom R 0 X X`. -/
  hom : DGHom R 0 X X
  /-- The inverse degree-zero endomorphism `u.inv : DGHom R 0 X X`. -/
  inv : DGHom R 0 X X
  /-- Right-inverse law `u.hom ▷ u.inv = 1_X` in enriched composition order. -/
  hom_inv : dgComp R hom inv (zero_add 0) = dgId R X
  /-- Left-inverse law `u.inv ▷ u.hom = 1_X` in enriched composition order. -/
  inv_hom : dgComp R inv hom (zero_add 0) = dgId R X

namespace DGDegZeroAut
attribute [simp] hom_inv inv_hom

section FixedObj
variable {R} {X : C}

/-- Left composition with `u.hom` cancels left composition with `u.inv`. -/
@[simp]
theorem dgComp_hom_inv_assoc {Y : C} {q : ℤ} (u : DGDegZeroAut R X) (f : DGHom R q X Y) :
    dgComp R u.hom (dgComp R u.inv f (zero_add q)) (zero_add q) = f := by
  rw [← dgComp_assoc R u.hom u.inv f (zero_add 0) (zero_add q) (by omega), u.hom_inv, dgId_dgComp]

/-- Left composition with `u.inv` cancels left composition with `u.hom`. -/
@[simp]
theorem dgComp_inv_hom_assoc {Y : C} {q : ℤ} (u : DGDegZeroAut R X) (f : DGHom R q X Y) :
    dgComp R u.inv (dgComp R u.hom f (zero_add q)) (zero_add q) = f := by
  rw [← dgComp_assoc R u.inv u.hom f (zero_add 0) (zero_add q) (by omega), u.inv_hom, dgId_dgComp]

/-- Right composition with `u.inv` cancels right composition with `u.hom`. -/
@[simp]
theorem dgComp_assoc_hom_inv {W : C} {p : ℤ} (f : DGHom R p W X) (u : DGDegZeroAut R X) :
    dgComp R (dgComp R f u.hom (add_zero p)) u.inv (add_zero p) = f := by
  rw [dgComp_assoc R f u.hom u.inv (add_zero p) (zero_add 0) (by omega), u.hom_inv, dgComp_dgId]

/-- Right composition with `u.hom` cancels right composition with `u.inv`. -/
@[simp]
theorem dgComp_assoc_inv_hom {W : C} {p : ℤ} (f : DGHom R p W X) (u : DGDegZeroAut R X) :
    dgComp R (dgComp R f u.inv (add_zero p)) u.hom (add_zero p) = f := by
  rw [dgComp_assoc R f u.inv u.hom (add_zero p) (zero_add 0) (by omega), u.inv_hom, dgComp_dgId]

/-- Left composition with `u.hom` is injective on `DGHom R q X Y`. -/
theorem dgComp_hom_left_injective {Y : C} {q : ℤ} (u : DGDegZeroAut R X) :
    Function.Injective (fun f : DGHom R q X Y ↦ dgComp R u.hom f (zero_add q)) := by
  intro _ _ hfg
  simpa only [dgComp_inv_hom_assoc] using congrArg (fun z ↦ dgComp R u.inv z (zero_add q)) hfg

/-- Left composition with `u.inv` is injective on `DGHom R q X Y`. -/
theorem dgComp_inv_left_injective {Y : C} {q : ℤ} (u : DGDegZeroAut R X) :
    Function.Injective (fun f : DGHom R q X Y ↦ dgComp R u.inv f (zero_add q)) := by
  intro _ _ hfg
  simpa only [dgComp_hom_inv_assoc] using congrArg (fun z ↦ dgComp R u.hom z (zero_add q)) hfg

/-- Right composition with `u.hom` is injective on `DGHom R p W X`. -/
theorem dgComp_hom_right_injective {W : C} {p : ℤ} (u : DGDegZeroAut R X) :
    Function.Injective (fun f : DGHom R p W X ↦ dgComp R f u.hom (add_zero p)) := by
  intro _ _ hfg
  simpa only [dgComp_assoc_hom_inv] using congrArg (fun z ↦ dgComp R z u.inv (add_zero p)) hfg

/-- Right composition with `u.inv` is injective on `DGHom R p W X`. -/
theorem dgComp_inv_right_injective {W : C} {p : ℤ} (u : DGDegZeroAut R X) :
    Function.Injective (fun f : DGHom R p W X ↦ dgComp R f u.inv (add_zero p)) := by
  intro _ _ hfg
  simpa only [dgComp_assoc_inv_hom] using congrArg (fun z ↦ dgComp R z u.hom (add_zero p)) hfg

/-- Any right inverse to `u.hom` in `DGHom R 0 X X` equals `u.inv`. -/
theorem eq_inv_of_dgComp_hom {u : DGDegZeroAut R X} {g : DGHom R 0 X X}
    (hg : dgComp R u.hom g (zero_add 0) = dgId R X) : g = u.inv :=
  u.dgComp_hom_left_injective (hg.trans u.hom_inv.symm)

/-- Any left inverse to `u.hom` in `DGHom R 0 X X` equals `u.inv`. -/
theorem eq_inv_of_dgComp_hom_right {u : DGDegZeroAut R X} {g : DGHom R 0 X X}
    (hg : dgComp R g u.hom (zero_add 0) = dgId R X) : g = u.inv :=
  u.dgComp_hom_right_injective (hg.trans u.inv_hom.symm)

/-- Two degree-zero automorphisms are equal as soon as their `hom` endomorphisms agree. -/
theorem hom_injective : Function.Injective (DGDegZeroAut.hom : DGDegZeroAut R X → DGHom R 0 X X) :=
  fun u v huv ↦ DGDegZeroAut.ext huv (u.eq_inv_of_dgComp_hom (huv ▸ v.hom_inv)).symm

/-- Equality of degree-zero automorphisms is determined by their `hom` endomorphisms. -/
theorem ext_hom_iff {u v : DGDegZeroAut R X} : u = v ↔ u.hom = v.hom :=
  ⟨congrArg DGDegZeroAut.hom, fun h ↦ hom_injective h⟩

/-- Two degree-zero automorphisms are equal as soon as their `inv` endomorphisms agree. -/
theorem inv_injective : Function.Injective (DGDegZeroAut.inv : DGDegZeroAut R X → DGHom R 0 X X) :=
  fun u v hinv ↦ DGDegZeroAut.ext
    (u.dgComp_inv_left_injective (u.inv_hom.trans (hinv ▸ v.inv_hom).symm)) hinv

/-- Identity degree-zero automorphism `(dgId R X, dgId R X)`. -/
noncomputable instance instOne : One (DGDegZeroAut R X) where
  one := ⟨dgId R X, dgId R X, dgId_dgComp R (dgId R X), dgId_dgComp R (dgId R X)⟩

/-- Keller-ordered multiplication `(u * v).hom = dgComp R v.hom u.hom`,
`(u * v).inv = dgComp R u.inv v.inv`. -/
noncomputable instance instMul : Mul (DGDegZeroAut R X) where
  mul u v :=
    { hom := dgComp R v.hom u.hom (zero_add 0)
      inv := dgComp R u.inv v.inv (zero_add 0)
      hom_inv := by rw [dgComp_assoc R v.hom u.hom _ (zero_add 0) (zero_add 0) (by omega),
        u.dgComp_hom_inv_assoc, v.hom_inv]
      inv_hom := by rw [dgComp_assoc R u.inv v.inv _ (zero_add 0) (zero_add 0) (by omega),
        v.dgComp_inv_hom_assoc, u.inv_hom] }

/-- Inverse of a degree-zero automorphism, swapping `hom` and `inv`. -/
noncomputable instance instInv : Inv (DGDegZeroAut R X) where
  inv u := ⟨u.inv, u.hom, u.inv_hom, u.hom_inv⟩

/-- Division `u / v = u * v⁻¹` on `DGDegZeroAut R X`. -/
noncomputable instance instDiv : Div (DGDegZeroAut R X) where div u v := u * v⁻¹

/-- Forward endomorphism of `1 : DGDegZeroAut R X`. -/
@[simp, grind =] theorem one_hom : (1 : DGDegZeroAut R X).hom = dgId R X := rfl

/-- Inverse endomorphism of `1 : DGDegZeroAut R X`. -/
@[simp, grind =] theorem one_inv : (1 : DGDegZeroAut R X).inv = dgId R X := rfl

/-- Forward endomorphism of `u * v` in Keller composition order. -/
@[simp, grind =]
theorem mul_hom (u v : DGDegZeroAut R X) : (u * v).hom = dgComp R v.hom u.hom (zero_add 0) := rfl

/-- Inverse endomorphism of `u * v` in Keller composition order. -/
@[simp, grind =]
theorem mul_inv (u v : DGDegZeroAut R X) : (u * v).inv = dgComp R u.inv v.inv (zero_add 0) := rfl

/-- Forward endomorphism of `u⁻¹` is `u.inv`. -/
@[simp, grind =] theorem inv_hom_apply (u : DGDegZeroAut R X) : (u⁻¹).hom = u.inv := rfl

/-- Inverse endomorphism of `u⁻¹` is `u.hom`. -/
@[simp, grind =] theorem inv_inv_apply (u : DGDegZeroAut R X) : (u⁻¹).inv = u.hom := rfl

/-- Forward endomorphism of `u / v`. -/
@[simp, grind =]
theorem div_hom (u v : DGDegZeroAut R X) : (u / v).hom = dgComp R v.inv u.hom (zero_add 0) := rfl

/-- Inverse endomorphism of `u / v`. -/
@[simp, grind =]
theorem div_inv (u v : DGDegZeroAut R X) : (u / v).inv = dgComp R u.inv v.hom (zero_add 0) := rfl

/-- Under Keller-ordered multiplication, `DGDegZeroAut R X` forms a group. -/
noncomputable instance instGroup : Group (DGDegZeroAut R X) where
  mul_assoc u v w := DGDegZeroAut.ext
    (dgComp_assoc R w.hom v.hom u.hom (zero_add 0) (zero_add 0) (by omega)).symm
    (dgComp_assoc R u.inv v.inv w.inv (zero_add 0) (zero_add 0) (by omega))
  one_mul u := DGDegZeroAut.ext (dgComp_dgId R u.hom) (dgId_dgComp R u.inv)
  mul_one u := DGDegZeroAut.ext (dgId_dgComp R u.hom) (dgComp_dgId R u.inv)
  inv_mul_cancel u := DGDegZeroAut.ext u.hom_inv u.hom_inv
  div_eq_mul_inv _ _ := rfl

/-- Canonical default element `1` of `DGDegZeroAut R X`. -/
noncomputable instance instInhabited : Inhabited (DGDegZeroAut R X) := ⟨1⟩

/-- **Derivative of the inverse**: differentiating `u.hom ▷ u.inv = 1_X` yields
`d u.inv = - (u.inv ▷ d u.hom ▷ u.inv)`. -/
theorem dgDifferential_inv (u : DGDegZeroAut R X) :
    dgDifferential R 0 u.inv =
      -dgComp R (dgComp R u.inv (dgDifferential R 0 u.hom) (zero_add 1)) u.inv (add_zero 1) := by
  have hd := congrArg (dgDifferential R 0) u.hom_inv
  rw [dgDifferential_dgComp, Int.negOnePow_zero, one_smul, dgDifferential_dgId] at hd
  have hcomp := congrArg (fun z ↦ dgComp R u.inv z (zero_add 1)) hd
  rw [dgComp_zero, dgComp_add, u.dgComp_inv_hom_assoc,
    ← dgComp_assoc R u.inv (dgDifferential R 0 u.hom) u.inv (zero_add 1) (add_zero 1) (by omega)]
    at hcomp
  exact eq_neg_of_add_eq_zero_right hcomp

/-- Symmetric formula `d u.hom = - (u.hom ▷ d u.inv ▷ u.hom)`. -/
theorem dgDifferential_hom (u : DGDegZeroAut R X) :
    dgDifferential R 0 u.hom =
      -dgComp R (dgComp R u.hom (dgDifferential R 0 u.inv) (zero_add 1)) u.hom (add_zero 1) :=
  (u⁻¹).dgDifferential_inv

/-- Closedness of `u.hom` is equivalent to closedness of `u.inv`. -/
theorem dgDifferential_hom_eq_zero_iff (u : DGDegZeroAut R X) :
    dgDifferential R 0 u.hom = 0 ↔ dgDifferential R 0 u.inv = 0 :=
  ⟨fun h ↦ dgDifferential_eq_zero_of_dgComp_eq_dgId R h (zero_add 0) u.hom_inv u.inv_hom,
    fun h ↦ dgDifferential_eq_zero_of_dgComp_eq_dgId R h (zero_add 0) u.inv_hom u.hom_inv⟩

/-- Membership of `u.hom` in `dgCycles R X X` is equivalent to membership of `u.inv`. -/
theorem hom_mem_dgCycles_iff (u : DGDegZeroAut R X) :
    u.hom ∈ dgCycles R X X ↔ u.inv ∈ dgCycles R X X := by
  rw [mem_dgCycles, mem_dgCycles, u.dgDifferential_hom_eq_zero_iff]
end FixedObj
end DGDegZeroAut
end DegZeroAut

/-! ### 3. Categorical Affine Gauge Transformation and Endomorphism Algebra Dictionary -/

section GaugeDefsAndBridge
variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

/-- The **categorical affine gauge transformation**
`u ⋆ δ = dgComp (dgComp u.inv δ) u.hom - dgComp u.inv (dgDifferential R 0 u.hom)`. -/
noncomputable def dgGaugeTransform {X : C} (u : DGDegZeroAut R X) (δ : DGHom R 1 X X) :
    DGHom R 1 X X :=
  dgComp R (dgComp R u.inv δ (zero_add 1)) u.hom (add_zero 1) -
    dgComp R u.inv (dgDifferential R 0 u.hom) (zero_add 1)

/-- Definitional formula for `dgGaugeTransform`. -/
theorem dgGaugeTransform_def {X : C} (u : DGDegZeroAut R X) (δ : DGHom R 1 X X) :
    dgGaugeTransform R u δ = dgComp R (dgComp R u.inv δ (zero_add 1)) u.hom (add_zero 1) -
      dgComp R u.inv (dgDifferential R 0 u.hom) (zero_add 1) := rfl

/-- Evaluating `dgGaugeTransform R u` at `0` yields the pure-gauge term `- (u.inv ▷ d u.hom)`. -/
theorem dgGaugeTransform_zero_right {X : C} (u : DGDegZeroAut R X) :
    dgGaugeTransform R u (0 : DGHom R 1 X X) =
      -dgComp R u.inv (dgDifferential R 0 u.hom) (zero_add 1) := by
  rw [dgGaugeTransform_def, dgComp_zero, zero_dgComp, zero_sub]

/-- When `dgDifferential R 0 u.hom = 0`, `dgGaugeTransform R u δ` reduces to conjugation. -/
theorem dgGaugeTransform_of_dgDifferential_eq_zero {X : C} {u : DGDegZeroAut R X}
    (hu : dgDifferential R 0 u.hom = 0) (δ : DGHom R 1 X X) :
    dgGaugeTransform R u δ = dgComp R (dgComp R u.inv δ (zero_add 1)) u.hom (add_zero 1) := by
  rw [dgGaugeTransform_def, hu, dgComp_zero, sub_zero]

/-- Two degree-one endomorphisms `δ₁, δ₂ : DGHom R 1 X X` are **gauge equivalent** if some
`u : DGDegZeroAut R X` satisfies `dgGaugeTransform R u δ₁ = δ₂`. -/
def IsDGGaugeEquivalent {X : C} (δ₁ δ₂ : DGHom R 1 X X) : Prop :=
  ∃ u : DGDegZeroAut R X, dgGaugeTransform R u δ₁ = δ₂

/-- Definitional unfolding of `IsDGGaugeEquivalent`. -/
theorem isDGGaugeEquivalent_def {X : C} (δ₁ δ₂ : DGHom R 1 X X) :
    IsDGGaugeEquivalent R δ₁ δ₂ = (∃ u : DGDegZeroAut R X, dgGaugeTransform R u δ₁ = δ₂) := rfl

/-- Characterization of `IsDGGaugeEquivalent` by existence of a degree-zero gauge automorphism. -/
@[grind =]
theorem isDGGaugeEquivalent_iff {X : C} {δ₁ δ₂ : DGHom R 1 X X} :
    IsDGGaugeEquivalent R δ₁ δ₂ ↔ ∃ u : DGDegZeroAut R X, dgGaugeTransform R u δ₁ = δ₂ := Iff.rfl

/-- Projecting `x : ↥(DGEnd.grading R X 0)` to degree zero and re-embedding recovers `x.1`. -/
theorem EndAlgebra.lof_component_gradeZero {X : C} (x : ↥(DGEnd.grading R X 0)) :
    lof R ℤ (fun n ↦ DGHom R n X X) 0
        (DirectSum.component R ℤ (fun n ↦ DGHom R n X X) 0 x.1) = x.1 := by
  obtain ⟨f, hf⟩ := DGEnd.mem_grading_iff.mp x.2
  rw [← hf, DirectSum.component.lof_self]

/-- The degree-`n` inclusion `DirectSum.lof` into `DGEnd R X` is injective. -/
theorem EndAlgebra.lof_injective {X : C} {n : ℤ} :
    Function.Injective (lof R ℤ (fun k ↦ DGHom R k X X) n) := fun _ _ hfg ↦ by
  simpa only [DirectSum.component.lof_self] using
    congrArg (DirectSum.component R ℤ (fun k ↦ DGHom R k X X) n) hfg

/-- **Endomorphism Degree-Zero Unit Isomorphism**: canonical group isomorphism
`DGDegZeroAut R X ≃* (DGEnd.grading R X 0)ˣ` under Keller multiplication. -/
noncomputable def DGDegZeroAut.endUnitsMulEquiv (X : C) :
    DGDegZeroAut R X ≃* (DGEnd.grading R X 0)ˣ where
  toFun u :=
    { val := ⟨lof R ℤ (fun n ↦ DGHom R n X X) 0 u.hom, DGEnd.lof_mem_grading u.hom⟩
      inv := ⟨lof R ℤ (fun n ↦ DGHom R n X X) 0 u.inv, DGEnd.lof_mem_grading u.inv⟩
      val_inv := Subtype.ext <| by
        change lof R ℤ (fun n ↦ DGHom R n X X) 0 u.hom *
          lof R ℤ (fun n ↦ DGHom R n X X) 0 u.inv = 1
        rw [DGEnd.lof_mul_lof u.hom u.inv (zero_add 0), mul_zero, Int.negOnePow_zero, one_smul,
          u.inv_hom, DGEnd.one_def]
      inv_val := Subtype.ext <| by
        change lof R ℤ (fun n ↦ DGHom R n X X) 0 u.inv *
          lof R ℤ (fun n ↦ DGHom R n X X) 0 u.hom = 1
        rw [DGEnd.lof_mul_lof u.inv u.hom (zero_add 0), mul_zero, Int.negOnePow_zero, one_smul,
          u.hom_inv, DGEnd.one_def] }
  invFun v :=
    { hom := DirectSum.component R ℤ (fun n ↦ DGHom R n X X) 0 (v : DGEnd.grading R X 0).1
      inv := DirectSum.component R ℤ (fun n ↦ DGHom R n X X) 0
        ((v⁻¹ : (DGEnd.grading R X 0)ˣ) : DGEnd.grading R X 0).1
      hom_inv := EndAlgebra.lof_injective R <| by
        have h := congrArg (Subtype.val : DGEnd.grading R X 0 → DGEnd R X) (Units.inv_mul v)
        change ((v⁻¹ : (DGEnd.grading R X 0)ˣ) : DGEnd.grading R X 0).1 *
          (v : DGEnd.grading R X 0).1 = 1 at h
        rwa [← EndAlgebra.lof_component_gradeZero R
            ((v⁻¹ : (DGEnd.grading R X 0)ˣ) : DGEnd.grading R X 0),
          ← EndAlgebra.lof_component_gradeZero R (v : DGEnd.grading R X 0),
          DGEnd.lof_mul_lof _ _ (zero_add 0), mul_zero, Int.negOnePow_zero, one_smul,
          DGEnd.one_def] at h
      inv_hom := EndAlgebra.lof_injective R <| by
        have h := congrArg (Subtype.val : DGEnd.grading R X 0 → DGEnd R X) (Units.mul_inv v)
        change (v : DGEnd.grading R X 0).1 *
          ((v⁻¹ : (DGEnd.grading R X 0)ˣ) : DGEnd.grading R X 0).1 = 1 at h
        rwa [← EndAlgebra.lof_component_gradeZero R (v : DGEnd.grading R X 0),
          ← EndAlgebra.lof_component_gradeZero R
            ((v⁻¹ : (DGEnd.grading R X 0)ˣ) : DGEnd.grading R X 0),
          DGEnd.lof_mul_lof _ _ (zero_add 0), mul_zero, Int.negOnePow_zero, one_smul,
          DGEnd.one_def] at h }
  left_inv u := DGDegZeroAut.ext
    (DirectSum.component.lof_self R (M := fun n : ℤ ↦ DGHom R n X X) 0 u.hom)
    (DirectSum.component.lof_self R (M := fun n : ℤ ↦ DGHom R n X X) 0 u.inv)
  right_inv v := Units.ext <| Subtype.ext <|
    EndAlgebra.lof_component_gradeZero R (v : DGEnd.grading R X 0)
  map_mul' u v := Units.ext <| Subtype.ext <| by
    change lof R ℤ (fun n ↦ DGHom R n X X) 0 (dgComp R v.hom u.hom (zero_add 0)) =
      lof R ℤ (fun n ↦ DGHom R n X X) 0 u.hom * lof R ℤ (fun n ↦ DGHom R n X X) 0 v.hom
    rw [DGEnd.lof_mul_lof u.hom v.hom (zero_add 0), mul_zero, Int.negOnePow_zero, one_smul]

/-- Underlying endomorphism algebra element of `endUnitsMulEquiv R X u`. -/
@[simp, grind =]
theorem DGDegZeroAut.coe_endUnitsMulEquiv {X : C} (u : DGDegZeroAut R X) :
    (((DGDegZeroAut.endUnitsMulEquiv R X u : (DGEnd.grading R X 0)ˣ) : DGEnd.grading R X 0) :
        DGEnd R X) = lof R ℤ (fun n ↦ DGHom R n X X) 0 u.hom := rfl

/-- Underlying endomorphism algebra element of `(endUnitsMulEquiv R X u)⁻¹`. -/
@[simp, grind =]
theorem DGDegZeroAut.coe_endUnitsMulEquiv_inv {X : C} (u : DGDegZeroAut R X) :
    ((((DGDegZeroAut.endUnitsMulEquiv R X u)⁻¹ : (DGEnd.grading R X 0)ˣ) : DGEnd.grading R X 0) :
        DGEnd R X) = lof R ℤ (fun n ↦ DGHom R n X X) 0 u.inv := rfl

/-- Forward endomorphism of `(endUnitsMulEquiv R X).symm v`. -/
@[simp, grind =]
theorem DGDegZeroAut.endUnitsMulEquiv_symm_hom {X : C} (v : (DGEnd.grading R X 0)ˣ) :
    ((DGDegZeroAut.endUnitsMulEquiv R X).symm v).hom =
      DirectSum.component R ℤ (fun n ↦ DGHom R n X X) 0 (v : DGEnd.grading R X 0).1 := rfl

/-- Inverse endomorphism of `(endUnitsMulEquiv R X).symm v`. -/
@[simp, grind =]
theorem DGDegZeroAut.endUnitsMulEquiv_symm_inv {X : C} (v : (DGEnd.grading R X 0)ˣ) :
    ((DGDegZeroAut.endUnitsMulEquiv R X).symm v).inv =
      DirectSum.component R ℤ (fun n ↦ DGHom R n X X) 0
        ((v⁻¹ : (DGEnd.grading R X 0)ˣ) : DGEnd.grading R X 0).1 := rfl

/-- **Endomorphism Curvature Dictionary**: `DirectSum.lof` intertwines `dgMCCurvature` with
`mcCurvature (DGEnd.differential R X)` on the nose. -/
@[simp]
theorem EndAlgebra.lof_dgMCCurvature {X : C} (δ : DGHom R 1 X X) :
    lof R ℤ (fun n ↦ DGHom R n X X) 2 (dgMCCurvature R δ) =
      mcCurvature (DGEnd.differential R X) (lof R ℤ (fun n ↦ DGHom R n X X) 1 δ) := by
  have hd : DGEnd.differential R X (lof R ℤ (fun n ↦ DGHom R n X X) 1 δ) =
      lof R ℤ (fun n ↦ DGHom R n X X) 2 (dgDifferential R 1 δ) := DGEnd.differential_lof δ
  rw [mcCurvature_eq_add_mul_self, hd, DGEnd.lof_mul_lof (n := 2) δ δ rfl, mul_one,
    Int.negOnePow_one, Units.neg_smul, one_smul, map_neg, dgMCCurvature_def, map_sub,
    sub_eq_add_neg]

/-- **Endomorphism Gauge Transformation Dictionary**: `DirectSum.lof` intertwines `dgGaugeTransform`
with `gaugeTransform (DGEnd.differential R X)` along `DGDegZeroAut.endUnitsMulEquiv`. -/
@[simp]
theorem EndAlgebra.lof_dgGaugeTransform {X : C} (u : DGDegZeroAut R X) (δ : DGHom R 1 X X) :
    lof R ℤ (fun n ↦ DGHom R n X X) 1 (dgGaugeTransform R u δ) =
      gaugeTransform (DGEnd.differential R X) (DGDegZeroAut.endUnitsMulEquiv R X u)
        (lof R ℤ (fun n ↦ DGHom R n X X) 1 δ) := by
  have h1 : lof R ℤ (fun n ↦ DGHom R n X X) 0 u.hom *
      lof R ℤ (fun n ↦ DGHom R n X X) 1 δ * lof R ℤ (fun n ↦ DGHom R n X X) 0 u.inv =
      lof R ℤ (fun n ↦ DGHom R n X X) 1
        (dgComp R (dgComp R u.inv δ (zero_add 1)) u.hom (add_zero 1)) := by
    rw [DGEnd.lof_mul_lof (n := 1) u.hom δ (add_zero 1), mul_zero, Int.negOnePow_zero, one_smul,
      DGEnd.lof_mul_lof (n := 1) (dgComp R δ u.hom (add_zero 1)) u.inv (zero_add 1), zero_mul,
      Int.negOnePow_zero, one_smul, dgComp_assoc R u.inv δ u.hom (zero_add 1) (add_zero 1) rfl]
  have h2 : DGEnd.differential R X (lof R ℤ (fun n ↦ DGHom R n X X) 0 u.hom) *
      lof R ℤ (fun n ↦ DGHom R n X X) 0 u.inv =
      lof R ℤ (fun n ↦ DGHom R n X X) 1
        (dgComp R u.inv (dgDifferential R 0 u.hom) (zero_add 1)) := by
    rw [DGEnd.differential_lof,
      DGEnd.lof_mul_lof (n := 1) (dgDifferential R 0 u.hom) u.inv (zero_add 1), zero_mul,
      Int.negOnePow_zero, one_smul]
  rw [gaugeTransform_def, DGDegZeroAut.coe_endUnitsMulEquiv, DGDegZeroAut.coe_endUnitsMulEquiv_inv,
    h1, h2, dgGaugeTransform_def, map_sub]

/-- Gauge equivalence in `C` coincides with algebraic gauge equivalence in `DGEnd R X`. -/
theorem EndAlgebra.isGaugeEquivalent_lof_iff {X : C} (δ₁ δ₂ : DGHom R 1 X X) :
    IsGaugeEquivalent (DGEnd.grading R X) (DGEnd.differential R X)
        (lof R ℤ (fun n ↦ DGHom R n X X) 1 δ₁) (lof R ℤ (fun n ↦ DGHom R n X X) 1 δ₂) ↔
      IsDGGaugeEquivalent R δ₁ δ₂ := by
  rw [isGaugeEquivalent_iff, isDGGaugeEquivalent_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨(DGDegZeroAut.endUnitsMulEquiv R X).symm v, EndAlgebra.lof_injective R ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨DGDegZeroAut.endUnitsMulEquiv R X u, ?_⟩⟩
  · rw [EndAlgebra.lof_dgGaugeTransform, MulEquiv.apply_symm_apply, hv]
  · rw [← EndAlgebra.lof_dgGaugeTransform, hu]
end GaugeDefsAndBridge

/-! ### 4. Group Action, Curvature Conjugation, and Gauge-Twisted Objects -/

section GaugeActionAndCurvature
variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

/-- Identity left-action law `dgGaugeTransform R 1 δ = δ`. -/
@[simp, grind =]
theorem dgGaugeTransform_one {X : C} (δ : DGHom R 1 X X) :
    dgGaugeTransform R (1 : DGDegZeroAut R X) δ = δ := by
  apply EndAlgebra.lof_injective R
  rw [EndAlgebra.lof_dgGaugeTransform, map_one,
    (DGEnd.isDGAlgebra (R := R) (X := X)).gaugeTransform_one]

/-- Multiplicative left-action law `dgGaugeTransform R (u * v) δ =
dgGaugeTransform R u (dgGaugeTransform R v δ)`. -/
theorem dgGaugeTransform_mul {X : C} (u v : DGDegZeroAut R X) (δ : DGHom R 1 X X) :
    dgGaugeTransform R (u * v) δ = dgGaugeTransform R u (dgGaugeTransform R v δ) := by
  apply EndAlgebra.lof_injective R
  rw [EndAlgebra.lof_dgGaugeTransform, map_mul,
    (DGEnd.isDGAlgebra (R := R) (X := X)).gaugeTransform_mul,
    ← EndAlgebra.lof_dgGaugeTransform, ← EndAlgebra.lof_dgGaugeTransform]

/-- Acting by `u⁻¹` cancels `dgGaugeTransform R u`. -/
@[simp]
theorem dgGaugeTransform_inv_dgGaugeTransform {X : C} (u : DGDegZeroAut R X)
    (δ : DGHom R 1 X X) : dgGaugeTransform R u⁻¹ (dgGaugeTransform R u δ) = δ := by
  rw [← dgGaugeTransform_mul, inv_mul_cancel, dgGaugeTransform_one]

/-- Acting by `u` cancels `dgGaugeTransform R u⁻¹`. -/
@[simp]
theorem dgGaugeTransform_dgGaugeTransform_inv {X : C} (u : DGDegZeroAut R X)
    (δ : DGHom R 1 X X) : dgGaugeTransform R u (dgGaugeTransform R u⁻¹ δ) = δ := by
  rw [← dgGaugeTransform_mul, mul_inv_cancel, dgGaugeTransform_one]

/-- Left scalar action of `DGDegZeroAut R X` on `DGHom R 1 X X` via `dgGaugeTransform`.
Enable with `open scoped CategoryTheory.DG.Gauge`. -/
@[instance_reducible]
noncomputable def instDGGaugeSMul {X : C} : SMul (DGDegZeroAut R X) (DGHom R 1 X X) where
  smul u δ := dgGaugeTransform R u δ

scoped[CategoryTheory.DG.Gauge] attribute [instance] CategoryTheory.DG.instDGGaugeSMul

open scoped CategoryTheory.DG.Gauge

/-- Scalar action `u • δ` evaluates as `dgGaugeTransform R u δ`
(under `open scoped CategoryTheory.DG.Gauge`). -/
@[grind =]
theorem dgGauge_smul_def {X : C} (u : DGDegZeroAut R X) (δ : DGHom R 1 X X) :
    u • δ = dgGaugeTransform R u δ := rfl

/-- Left multiplicative group action of `DGDegZeroAut R X` on `DGHom R 1 X X`.
Enable with `open scoped CategoryTheory.DG.Gauge`. -/
@[instance_reducible]
noncomputable def dgGaugeMulAction {X : C} :
    MulAction (DGDegZeroAut R X) (DGHom R 1 X X) where
  one_smul := dgGaugeTransform_one R
  mul_smul := dgGaugeTransform_mul R

scoped[CategoryTheory.DG.Gauge] attribute [instance] CategoryTheory.DG.dgGaugeMulAction

section GaugeEquivalenceRel
variable {R} {X : C}

/-- Categorical gauge equivalence is reflexive. -/
theorem IsDGGaugeEquivalent.refl (δ : DGHom R 1 X X) : IsDGGaugeEquivalent R δ δ :=
  ⟨1, dgGaugeTransform_one R δ⟩

/-- Categorical gauge equivalence is symmetric. -/
theorem IsDGGaugeEquivalent.symm {δ₁ δ₂ : DGHom R 1 X X} (h : IsDGGaugeEquivalent R δ₁ δ₂) :
    IsDGGaugeEquivalent R δ₂ δ₁ := by
  obtain ⟨u, rfl⟩ := h; exact ⟨u⁻¹, dgGaugeTransform_inv_dgGaugeTransform R u δ₁⟩

/-- Categorical gauge equivalence is transitive. -/
theorem IsDGGaugeEquivalent.trans {δ₁ δ₂ δ₃ : DGHom R 1 X X}
    (h₁ : IsDGGaugeEquivalent R δ₁ δ₂) (h₂ : IsDGGaugeEquivalent R δ₂ δ₃) :
    IsDGGaugeEquivalent R δ₁ δ₃ := by
  obtain ⟨u, rfl⟩ := h₁; obtain ⟨v, rfl⟩ := h₂
  exact ⟨v * u, dgGaugeTransform_mul R v u δ₁⟩
end GaugeEquivalenceRel

/-- Categorical gauge equivalence `IsDGGaugeEquivalent R` is an equivalence relation. -/
theorem equivalence_isDGGaugeEquivalent (X : C) :
    _root_.Equivalence (IsDGGaugeEquivalent R (X := X)) :=
  ⟨IsDGGaugeEquivalent.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid of degree-one endomorphisms `DGHom R 1 X X` modulo categorical gauge equivalence. -/
@[instance_reducible]
def dgGaugeSetoid (X : C) : Setoid (DGHom R 1 X X) where
  r := IsDGGaugeEquivalent R
  iseqv := equivalence_isDGGaugeEquivalent R X

/-- Definitional relation of `dgGaugeSetoid`. -/
theorem dgGaugeSetoid_def {X : C} (δ₁ δ₂ : DGHom R 1 X X) :
    (dgGaugeSetoid R X).r δ₁ δ₂ = IsDGGaugeEquivalent R δ₁ δ₂ := rfl

/-- Equivalence in `dgGaugeSetoid R X` is `IsDGGaugeEquivalent R`. -/
theorem dgGaugeSetoid_rel_iff {X : C} {δ₁ δ₂ : DGHom R 1 X X} :
    let _ := dgGaugeSetoid R X; δ₁ ≈ δ₂ ↔ IsDGGaugeEquivalent R δ₁ δ₂ := Iff.rfl

/-- **Curvature Conjugation**: `dgMCCurvature R (dgGaugeTransform R u δ) =
dgComp R (dgComp R u.inv (dgMCCurvature R δ) (zero_add 2)) u.hom (add_zero 2)`. -/
theorem dgMCCurvature_dgGaugeTransform {X : C} (u : DGDegZeroAut R X) (δ : DGHom R 1 X X) :
    dgMCCurvature R (dgGaugeTransform R u δ) =
      dgComp R (dgComp R u.inv (dgMCCurvature R δ) (zero_add 2)) u.hom (add_zero 2) := by
  apply EndAlgebra.lof_injective R
  rw [EndAlgebra.lof_dgMCCurvature, EndAlgebra.lof_dgGaugeTransform,
    (DGEnd.isDGAlgebra (R := R) (X := X)).mcCurvature_gaugeTransform _ (DGEnd.lof_mem_grading δ),
    ← EndAlgebra.lof_dgMCCurvature, DGDegZeroAut.coe_endUnitsMulEquiv,
    DGDegZeroAut.coe_endUnitsMulEquiv_inv,
    DGEnd.lof_mul_lof (n := 2) u.hom (dgMCCurvature R δ) (add_zero 2), mul_zero,
    Int.negOnePow_zero, one_smul,
    DGEnd.lof_mul_lof (n := 2) (dgComp R (dgMCCurvature R δ) u.hom (add_zero 2)) u.inv
      (zero_add 2), zero_mul, Int.negOnePow_zero, one_smul,
    dgComp_assoc R u.inv (dgMCCurvature R δ) u.hom (zero_add 2) (add_zero 2) rfl]

/-- **Maurer--Cartan Gauge Invariance**: `dgMCCurvature R (dgGaugeTransform R u δ) = 0 ↔
dgMCCurvature R δ = 0`. -/
@[simp, grind =]
theorem dgMCCurvature_dgGaugeTransform_eq_zero_iff {X : C} (u : DGDegZeroAut R X)
    (δ : DGHom R 1 X X) :
    dgMCCurvature R (dgGaugeTransform R u δ) = 0 ↔ dgMCCurvature R δ = 0 := by
  rw [dgMCCurvature_dgGaugeTransform]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, dgComp_zero, zero_dgComp]⟩
  have h1 := u.dgComp_hom_right_injective (h.trans (zero_dgComp R u.hom (add_zero 2)).symm)
  exact u.dgComp_inv_left_injective (h1.trans (dgComp_zero R u.inv (zero_add 2)).symm)

/-- Scalar action of `DGDegZeroAut R X` on `{δ : DGHom R 1 X X // dgMCCurvature R δ = 0}`.
Enable with `open scoped CategoryTheory.DG.Gauge`. -/
@[instance_reducible]
noncomputable def instDGMaurerCartanSMul {X : C} :
    SMul (DGDegZeroAut R X) {δ : DGHom R 1 X X // dgMCCurvature R δ = 0} where
  smul u δ :=
    ⟨dgGaugeTransform R u δ.1, (dgMCCurvature_dgGaugeTransform_eq_zero_iff R u δ.1).mpr δ.2⟩

scoped[CategoryTheory.DG.Gauge] attribute [instance] CategoryTheory.DG.instDGMaurerCartanSMul

/-- Coercion of the restricted gauge action on `{δ // dgMCCurvature R δ = 0}`
(under `open scoped CategoryTheory.DG.Gauge`). -/
@[simp]
theorem coe_dgMaurerCartan_smul {X : C} (u : DGDegZeroAut R X)
    (δ : {δ : DGHom R 1 X X // dgMCCurvature R δ = 0}) :
    ((u • δ : {δ : DGHom R 1 X X // dgMCCurvature R δ = 0}) : DGHom R 1 X X) =
      dgGaugeTransform R u δ.1 := rfl

/-- Restricted left group action of `DGDegZeroAut R X` on the categorical Maurer--Cartan locus.
Enable with `open scoped CategoryTheory.DG.Gauge`. -/
@[instance_reducible]
noncomputable def dgMaurerCartanMulAction {X : C} :
    MulAction (DGDegZeroAut R X) {δ : DGHom R 1 X X // dgMCCurvature R δ = 0} where
  one_smul δ := Subtype.ext (dgGaugeTransform_one R δ.1)
  mul_smul u v δ := Subtype.ext (dgGaugeTransform_mul R u v δ.1)

scoped[CategoryTheory.DG.Gauge] attribute [instance] CategoryTheory.DG.dgMaurerCartanMulAction

/-- Twisting a `DGTwistedObject` `P` by `u : DGDegZeroAut R P.obj` produces
`(P.obj, dgGaugeTransform R u P.twist)`. -/
noncomputable def Twisted.twistByGauge (P : DGTwistedObject R C)
    (u : DGDegZeroAut R P.obj) : DGTwistedObject R C where
  obj := P.obj
  twist := dgGaugeTransform R u P.twist
  dgDifferential_twist := (dgMCCurvature_eq_zero_iff R).mp
    ((dgMCCurvature_dgGaugeTransform_eq_zero_iff R u P.twist).mpr
      (Twisted.dgMCCurvature_twist R P))

/-- Definitional formula for `Twisted.twistByGauge`. -/
theorem Twisted.twistByGauge_def (P : DGTwistedObject R C) (u : DGDegZeroAut R P.obj) :
    Twisted.twistByGauge R P u =
      ⟨P.obj, dgGaugeTransform R u P.twist, (dgMCCurvature_eq_zero_iff R).mp
        ((dgMCCurvature_dgGaugeTransform_eq_zero_iff R u P.twist).mpr
          (Twisted.dgMCCurvature_twist R P))⟩ := rfl

/-- `Twisted.twistByGauge` preserves the underlying object `P.obj`. -/
@[simp]
theorem Twisted.twistByGauge_obj (P : DGTwistedObject R C) (u : DGDegZeroAut R P.obj) :
    (Twisted.twistByGauge R P u).obj = P.obj := rfl

/-- `Twisted.twistByGauge` replaces `P.twist` by `dgGaugeTransform R u P.twist`. -/
@[simp]
theorem Twisted.twistByGauge_twist (P : DGTwistedObject R C) (u : DGDegZeroAut R P.obj) :
    (Twisted.twistByGauge R P u).twist = dgGaugeTransform R u P.twist := rfl

/-- Twisting `P` by `1 : DGDegZeroAut R P.obj` leaves `P` unchanged. -/
@[simp]
theorem Twisted.twistByGauge_one (P : DGTwistedObject R C) :
    Twisted.twistByGauge R P 1 = P := by
  obtain ⟨obj, twist, _⟩ := P; rw [Twisted.twistByGauge_def, DGTwistedObject.mk.injEq]
  exact ⟨rfl, heq_of_eq (dgGaugeTransform_one R twist)⟩
end GaugeActionAndCurvature

/-! ### 5. Classification of Twisted-Object Gauge Isomorphisms -/

namespace Twisted
open DGTwistedObject
section TwistedClassification
variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

/-- **Twisted differential of `u.hom` in `DGTwistedObject R C`**: for `P₁ = ⟨X, δ₁, h₁⟩` and
`P₂ = ⟨X, δ₂, h₂⟩`, `D(u.hom) = dgComp R u.hom (δ₂ - dgGaugeTransform R u δ₁) (zero_add 1)`. -/
theorem dgHomEquiv_dgDifferential_hom {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h₁ : dgDifferential R 1 δ₁ = dgComp R δ₁ δ₁ rfl)
    (h₂ : dgDifferential R 1 δ₂ = dgComp R δ₂ δ₂ rfl) (u : DGDegZeroAut R X) :
    dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 1
        (dgDifferential R 0 ((dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 0).symm u.hom)) =
      dgComp R u.hom (δ₂ - dgGaugeTransform R u δ₁) (zero_add 1) := by
  have hd := dgHomEquiv_dgDifferential R (X := ⟨X, δ₁, h₁⟩) (Y := ⟨X, δ₂, h₂⟩) 0
    ((dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 0).symm u.hom)
  rw [LinearEquiv.apply_symm_apply, Int.negOnePow_zero, one_smul] at hd
  have hdu : dgDifferential R 0 u.hom = dgComp R (n := 0 + 1) u.hom
      (dgComp R (n := 1) u.inv (dgDifferential R 0 u.hom) (zero_add 1)) (zero_add 1) :=
    (u.dgComp_hom_inv_assoc (dgDifferential R 0 u.hom)).symm
  have hd1 : dgComp R (n := 0 + 1) δ₁ u.hom (add_comm 1 0) = dgComp R (n := 0 + 1) u.hom
      (dgComp R (n := 1) (dgComp R u.inv δ₁ (zero_add 1)) u.hom (add_zero 1)) (zero_add 1) := by
    rw [← dgComp_assoc R (pq := 1) (qr := 1) (n := 0 + 1) u.hom
      (dgComp R u.inv δ₁ (zero_add 1)) u.hom (zero_add 1) (add_zero 1) (add_zero (0 + 1)),
      u.dgComp_hom_inv_assoc]
  have hrhs : dgComp R u.hom (δ₂ - dgGaugeTransform R u δ₁) (zero_add 1) =
      dgComp R (n := 0 + 1) u.hom δ₂ rfl - dgComp R (n := 0 + 1) u.hom
          (dgComp R (n := 1) (dgComp R u.inv δ₁ (zero_add 1)) u.hom (add_zero 1)) (zero_add 1) +
        dgComp R (n := 0 + 1) u.hom
          (dgComp R (n := 1) u.inv (dgDifferential R 0 u.hom) (zero_add 1)) (zero_add 1) := by
    rw [dgGaugeTransform_def, sub_eq_add_neg δ₂, dgComp_add, dgComp_neg,
      sub_eq_add_neg (dgComp R _ u.hom _), dgComp_add, dgComp_neg]
    abel
  exact hd.trans (by rw [hrhs, ← hdu, ← hd1]; abel)

/-- **Twisted differential of `u.inv` in `DGTwistedObject R C`**: for `P₁ = ⟨X, δ₁, h₁⟩` and
`P₂ = ⟨X, δ₂, h₂⟩`, `D(u.inv) = dgComp R (dgGaugeTransform R u δ₁ - δ₂) u.inv (add_zero 1)`. -/
theorem dgHomEquiv_dgDifferential_inv {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h₁ : dgDifferential R 1 δ₁ = dgComp R δ₁ δ₁ rfl)
    (h₂ : dgDifferential R 1 δ₂ = dgComp R δ₂ δ₂ rfl) (u : DGDegZeroAut R X) :
    dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 1
        (dgDifferential R 0 ((dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 0).symm u.inv)) =
      dgComp R (dgGaugeTransform R u δ₁ - δ₂) u.inv (add_zero 1) := by
  have hd := dgHomEquiv_dgDifferential R (X := ⟨X, δ₂, h₂⟩) (Y := ⟨X, δ₁, h₁⟩) 0
    ((dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 0).symm u.inv)
  rw [LinearEquiv.apply_symm_apply, Int.negOnePow_zero, one_smul, u.dgDifferential_inv] at hd
  have hd1 : dgComp R (n := 0 + 1) u.inv δ₁ rfl = dgComp R (n := 0 + 1)
      (dgComp R (n := 1) (dgComp R u.inv δ₁ (zero_add 1)) u.hom (add_zero 1)) u.inv (add_zero 1) :=
    (u.dgComp_assoc_hom_inv (dgComp R u.inv δ₁ (zero_add 1))).symm
  have hrhs : dgComp R (dgGaugeTransform R u δ₁ - δ₂) u.inv (add_zero 1) =
      dgComp R (n := 0 + 1)
          (dgComp R (n := 1) (dgComp R u.inv δ₁ (zero_add 1)) u.hom (add_zero 1))
          u.inv (add_zero 1) -
        dgComp R (n := 0 + 1)
          (dgComp R (n := 1) u.inv (dgDifferential R 0 u.hom) (zero_add 1)) u.inv (add_zero 1) -
        dgComp R (n := 0 + 1) δ₂ u.inv (add_comm 1 0) := by
    rw [dgGaugeTransform_def, sub_eq_add_neg _ δ₂, add_dgComp, neg_dgComp,
      sub_eq_add_neg (dgComp R _ u.hom _), add_dgComp, neg_dgComp]
    abel
  exact hd.trans (by rw [hrhs, ← hd1]; abel)

/-- `dgGaugeTransform R u δ₁ = δ₂` holds iff `u.hom : P₁ ⟶ P₂` is closed in `Tw(C)`. -/
theorem dgGaugeTransform_eq_iff_hom_mem_dgCycles {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h₁ : dgDifferential R 1 δ₁ = dgComp R δ₁ δ₁ rfl)
    (h₂ : dgDifferential R 1 δ₂ = dgComp R δ₂ δ₂ rfl) (u : DGDegZeroAut R X) :
    dgGaugeTransform R u δ₁ = δ₂ ↔
      (dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 0).symm u.hom ∈
        dgCycles R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ := by
  rw [mem_dgCycles, ← (dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 1).map_eq_zero_iff]
  change dgGaugeTransform R u δ₁ = δ₂ ↔ dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 1
    (dgDifferential R 0 ((dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 0).symm u.hom)) = 0
  rw [dgHomEquiv_dgDifferential_hom R h₁ h₂ u]
  exact ⟨fun h ↦ by rw [h, sub_self, dgComp_zero], fun h ↦
    (sub_eq_zero.mp (u.dgComp_hom_left_injective (h.trans (dgComp_zero R u.hom _).symm))).symm⟩

/-- `dgGaugeTransform R u δ₁ = δ₂` holds iff `u.inv : P₂ ⟶ P₁` is closed in `Tw(C)`. -/
theorem dgGaugeTransform_eq_iff_inv_mem_dgCycles {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h₁ : dgDifferential R 1 δ₁ = dgComp R δ₁ δ₁ rfl)
    (h₂ : dgDifferential R 1 δ₂ = dgComp R δ₂ δ₂ rfl) (u : DGDegZeroAut R X) :
    dgGaugeTransform R u δ₁ = δ₂ ↔
      (dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 0).symm u.inv ∈
        dgCycles R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ := by
  rw [mem_dgCycles, ← (dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 1).map_eq_zero_iff]
  change dgGaugeTransform R u δ₁ = δ₂ ↔ dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 1
    (dgDifferential R 0 ((dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 0).symm u.inv)) = 0
  rw [dgHomEquiv_dgDifferential_inv R h₁ h₂ u]
  exact ⟨fun h ↦ by rw [h, sub_self, zero_dgComp], fun h ↦
    sub_eq_zero.mp (u.dgComp_inv_right_injective (h.trans (zero_dgComp R u.inv _).symm))⟩

/-- **Three-way Gauge-Cycle Equivalence (`List.TFAE`)**: for `P₁ = ⟨X, δ₁, h₁⟩` and
`P₂ = ⟨X, δ₂, h₂⟩`, `dgGaugeTransform R u δ₁ = δ₂`, closedness of `u.hom : P₁ ⟶ P₂`, and
closedness of `u.inv : P₂ ⟶ P₁` are equivalent. -/
theorem tfae_dgGaugeTransform_eq {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h₁ : dgDifferential R 1 δ₁ = dgComp R δ₁ δ₁ rfl)
    (h₂ : dgDifferential R 1 δ₂ = dgComp R δ₂ δ₂ rfl) (u : DGDegZeroAut R X) :
    List.TFAE
      [dgGaugeTransform R u δ₁ = δ₂,
       (dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 0).symm u.hom ∈
         dgCycles R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩,
       (dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 0).symm u.inv ∈
         dgCycles R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩] := by
  tfae_have 1 ↔ 2 := dgGaugeTransform_eq_iff_hom_mem_dgCycles R h₁ h₂ u
  tfae_have 1 ↔ 3 := dgGaugeTransform_eq_iff_inv_mem_dgCycles R h₁ h₂ u
  tfae_finish

/-- Composing closed degree-zero morphisms of twisted objects on `X` whose underlying endomorphisms
compose to `dgId R X` yields `𝟙` in `ForgetEnrichment`. -/
theorem dgClosedHomOf_comp_eq_id {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h₁ : dgDifferential R 1 δ₁ = dgComp R δ₁ δ₁ rfl)
    (h₂ : dgDifferential R 1 δ₂ = dgComp R δ₂ δ₂ rfl)
    {f g : DGHom R 0 X X} (hfg : dgComp R f g (zero_add 0) = dgId R X)
    (hf : (dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 0).symm f ∈ dgCycles R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩)
    (hg : (dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 0).symm g ∈ dgCycles R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩) :
    dgClosedHomOf R ((dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 0).symm f) hf ≫
        dgClosedHomOf R ((dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 0).symm g) hg =
      𝟙 (ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ)
        (⟨X, δ₁, h₁⟩ : DGTwistedObject R C)) := by
  rw [← dgClosedHomOf_dgCompZero, ← dgClosedHomOf_dgId]
  congr 1
  apply (dgHomEquiv R (⟨X, δ₁, h₁⟩ : DGTwistedObject R C) ⟨X, δ₁, h₁⟩ 0).injective
  rw [dgCompZero_def, dgHomEquiv_dgComp, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, dgHomEquiv_dgId]
  exact hfg

/-- Explicit isomorphism `⟨X, δ₁, h₁⟩ ≅ ⟨X, δ₂, h₂⟩` in the underlying closed category
`ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) (DGTwistedObject R C)` from
`hu : dgGaugeTransform R u δ₁ = δ₂`. -/
noncomputable def gaugeClosedIsoOfEq {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h₁ : dgDifferential R 1 δ₁ = dgComp R δ₁ δ₁ rfl)
    (h₂ : dgDifferential R 1 δ₂ = dgComp R δ₂ δ₂ rfl) (u : DGDegZeroAut R X)
    (hu : dgGaugeTransform R u δ₁ = δ₂) :
    ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ)
        (⟨X, δ₁, h₁⟩ : DGTwistedObject R C) ≅
      ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ)
        (⟨X, δ₂, h₂⟩ : DGTwistedObject R C) where
  hom := dgClosedHomOf R ((dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 0).symm u.hom)
    ((dgGaugeTransform_eq_iff_hom_mem_dgCycles R h₁ h₂ u).mp hu)
  inv := dgClosedHomOf R ((dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 0).symm u.inv)
    ((dgGaugeTransform_eq_iff_inv_mem_dgCycles R h₁ h₂ u).mp hu)
  hom_inv_id := dgClosedHomOf_comp_eq_id R h₁ h₂ u.hom_inv _ _
  inv_hom_id := dgClosedHomOf_comp_eq_id R h₂ h₁ u.inv_hom _ _

/-- Forward morphism of `gaugeClosedIsoOfEq`. -/
@[simp]
theorem gaugeClosedIsoOfEq_hom {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h₁ : dgDifferential R 1 δ₁ = dgComp R δ₁ δ₁ rfl)
    (h₂ : dgDifferential R 1 δ₂ = dgComp R δ₂ δ₂ rfl) (u : DGDegZeroAut R X)
    (hu : dgGaugeTransform R u δ₁ = δ₂) :
    (gaugeClosedIsoOfEq R h₁ h₂ u hu).hom =
      dgClosedHomOf R ((dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 0).symm u.hom)
        ((dgGaugeTransform_eq_iff_hom_mem_dgCycles R h₁ h₂ u).mp hu) := rfl

/-- Inverse morphism of `gaugeClosedIsoOfEq`. -/
@[simp]
theorem gaugeClosedIsoOfEq_inv {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h₁ : dgDifferential R 1 δ₁ = dgComp R δ₁ δ₁ rfl)
    (h₂ : dgDifferential R 1 δ₂ = dgComp R δ₂ δ₂ rfl) (u : DGDegZeroAut R X)
    (hu : dgGaugeTransform R u δ₁ = δ₂) :
    (gaugeClosedIsoOfEq R h₁ h₂ u hu).inv =
      dgClosedHomOf R ((dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 0).symm u.inv)
        ((dgGaugeTransform_eq_iff_inv_mem_dgCycles R h₁ h₂ u).mp hu) := rfl

/-- Canonical isomorphism `P ≅ Twisted.twistByGauge R P u` in the underlying closed category
`ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) (DGTwistedObject R C)`. -/
noncomputable def gaugeClosedIso (P : DGTwistedObject R C) (u : DGDegZeroAut R P.obj) :
    ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) P ≅
      ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) (twistByGauge R P u) where
  hom := dgClosedHomOf R ((dgHomEquiv R P (twistByGauge R P u) 0).symm u.hom)
    ((dgGaugeTransform_eq_iff_hom_mem_dgCycles R P.dgDifferential_twist
      (twistByGauge R P u).dgDifferential_twist u).mp rfl)
  inv := dgClosedHomOf R ((dgHomEquiv R (twistByGauge R P u) P 0).symm u.inv)
    ((dgGaugeTransform_eq_iff_inv_mem_dgCycles R P.dgDifferential_twist
      (twistByGauge R P u).dgDifferential_twist u).mp rfl)
  hom_inv_id := by
    cases P with | mk X δ h =>
    exact dgClosedHomOf_comp_eq_id R h (twistByGauge R ⟨X, δ, h⟩ u).dgDifferential_twist
      u.hom_inv _ _
  inv_hom_id := by
    cases P with | mk X δ h =>
    exact dgClosedHomOf_comp_eq_id R (twistByGauge R ⟨X, δ, h⟩ u).dgDifferential_twist h
      u.inv_hom _ _

/-- Forward morphism of `gaugeClosedIso`. -/
@[simp]
theorem gaugeClosedIso_hom (P : DGTwistedObject R C) (u : DGDegZeroAut R P.obj) :
    (gaugeClosedIso R P u).hom =
      dgClosedHomOf R ((dgHomEquiv R P (twistByGauge R P u) 0).symm u.hom)
        ((dgGaugeTransform_eq_iff_hom_mem_dgCycles R P.dgDifferential_twist
          (twistByGauge R P u).dgDifferential_twist u).mp rfl) := rfl

/-- Inverse morphism of `gaugeClosedIso`. -/
@[simp]
theorem gaugeClosedIso_inv (P : DGTwistedObject R C) (u : DGDegZeroAut R P.obj) :
    (gaugeClosedIso R P u).inv =
      dgClosedHomOf R ((dgHomEquiv R (twistByGauge R P u) P 0).symm u.inv)
        ((dgGaugeTransform_eq_iff_inv_mem_dgCycles R P.dgDifferential_twist
          (twistByGauge R P u).dgDifferential_twist u).mp rfl) := rfl

/-- Explicit isomorphism `DGHomotopyCategory.of R ⟨X, δ₁, h₁⟩ ≅ DGHomotopyCategory.of R ⟨X, δ₂, h₂⟩`
in `H⁰(Tw(C))` induced by `hu : dgGaugeTransform R u δ₁ = δ₂`. -/
noncomputable def gaugeHomotopyIsoOfEq {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h₁ : dgDifferential R 1 δ₁ = dgComp R δ₁ δ₁ rfl)
    (h₂ : dgDifferential R 1 δ₂ = dgComp R δ₂ δ₂ rfl) (u : DGDegZeroAut R X)
    (hu : dgGaugeTransform R u δ₁ = δ₂) :
    DGHomotopyCategory.of R (⟨X, δ₁, h₁⟩ : DGTwistedObject R C) ≅
      DGHomotopyCategory.of R (⟨X, δ₂, h₂⟩ : DGTwistedObject R C) :=
  (dgClosedToHomotopy R).mapIso (gaugeClosedIsoOfEq R h₁ h₂ u hu)

/-- Forward morphism of `gaugeHomotopyIsoOfEq` in `DGHomotopyCategory`. -/
@[simp]
theorem gaugeHomotopyIsoOfEq_hom {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h₁ : dgDifferential R 1 δ₁ = dgComp R δ₁ δ₁ rfl)
    (h₂ : dgDifferential R 1 δ₂ = dgComp R δ₂ δ₂ rfl) (u : DGDegZeroAut R X)
    (hu : dgGaugeTransform R u δ₁ = δ₂) :
    (gaugeHomotopyIsoOfEq R h₁ h₂ u hu).hom =
      DGHomotopyCategory.homOf R ((dgHomEquiv R ⟨X, δ₁, h₁⟩ ⟨X, δ₂, h₂⟩ 0).symm u.hom)
        ((dgGaugeTransform_eq_iff_hom_mem_dgCycles R h₁ h₂ u).mp hu) :=
  dgClosedToHomotopy_map_dgClosedHomOf R _ _

/-- Inverse morphism of `gaugeHomotopyIsoOfEq` in `DGHomotopyCategory`. -/
@[simp]
theorem gaugeHomotopyIsoOfEq_inv {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h₁ : dgDifferential R 1 δ₁ = dgComp R δ₁ δ₁ rfl)
    (h₂ : dgDifferential R 1 δ₂ = dgComp R δ₂ δ₂ rfl) (u : DGDegZeroAut R X)
    (hu : dgGaugeTransform R u δ₁ = δ₂) :
    (gaugeHomotopyIsoOfEq R h₁ h₂ u hu).inv =
      DGHomotopyCategory.homOf R ((dgHomEquiv R ⟨X, δ₂, h₂⟩ ⟨X, δ₁, h₁⟩ 0).symm u.inv)
        ((dgGaugeTransform_eq_iff_inv_mem_dgCycles R h₁ h₂ u).mp hu) :=
  dgClosedToHomotopy_map_dgClosedHomOf R _ _

/-- Canonical isomorphism
`DGHomotopyCategory.of R P ≅ DGHomotopyCategory.of R (Twisted.twistByGauge R P u)` in
`H⁰(Tw(C))` induced by `u : DGDegZeroAut R P.obj`. -/
noncomputable def gaugeHomotopyIso (P : DGTwistedObject R C) (u : DGDegZeroAut R P.obj) :
    DGHomotopyCategory.of R P ≅ DGHomotopyCategory.of R (twistByGauge R P u) :=
  (dgClosedToHomotopy R).mapIso (gaugeClosedIso R P u)

/-- Forward morphism of `gaugeHomotopyIso` in `DGHomotopyCategory`. -/
@[simp]
theorem gaugeHomotopyIso_hom (P : DGTwistedObject R C) (u : DGDegZeroAut R P.obj) :
    (gaugeHomotopyIso R P u).hom =
      DGHomotopyCategory.homOf R ((dgHomEquiv R P (twistByGauge R P u) 0).symm u.hom)
        ((dgGaugeTransform_eq_iff_hom_mem_dgCycles R P.dgDifferential_twist
          (twistByGauge R P u).dgDifferential_twist u).mp rfl) :=
  dgClosedToHomotopy_map_dgClosedHomOf R _ _

/-- Inverse morphism of `gaugeHomotopyIso` in `DGHomotopyCategory`. -/
@[simp]
theorem gaugeHomotopyIso_inv (P : DGTwistedObject R C) (u : DGDegZeroAut R P.obj) :
    (gaugeHomotopyIso R P u).inv =
      DGHomotopyCategory.homOf R ((dgHomEquiv R (twistByGauge R P u) P 0).symm u.inv)
        ((dgGaugeTransform_eq_iff_inv_mem_dgCycles R P.dgDifferential_twist
          (twistByGauge R P u).dgDifferential_twist u).mp rfl) :=
  dgClosedToHomotopy_map_dgClosedHomOf R _ _
end TwistedClassification
end Twisted

/-! ### 6. Nontrivial Separation and Gauge Witnesses on `DGSingleObj` -/

section SeparationWitnesses

private noncomputable def singleObjGradeZeroRingEquiv {R A : Type v} [CommRing R] [Ring A]
    [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) : ↥(DGEnd.grading R (DGSingleObj.star hA) 0) ≃+* ↥(𝒜 0) where
  toFun x := ⟨DGSingleObj.dgEndAlgEquiv hA x.1, (DGSingleObj.dgEndAlgEquiv_mem_iff hA).mpr x.2⟩
  invFun y := ⟨(DGSingleObj.dgEndAlgEquiv hA).symm y.1, by
    rw [← DGSingleObj.dgEndAlgEquiv_mem_iff hA, AlgEquiv.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext ((DGSingleObj.dgEndAlgEquiv hA).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((DGSingleObj.dgEndAlgEquiv hA).apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul (DGSingleObj.dgEndAlgEquiv hA) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (DGSingleObj.dgEndAlgEquiv hA) x.1 y.1)

private theorem dgMCCurvature_singleObj_eq_zero_iff {R A : Type v} [CommRing R] [Ring A]
    [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) (δ : DGHom R 1 (DGSingleObj.star hA) (DGSingleObj.star hA)) :
    dgMCCurvature R δ = 0 ↔ mcCurvature d
      (DGSingleObj.dgHomEquiv (DGSingleObj.star hA) (DGSingleObj.star hA) 1 δ : A) = 0 := by
  rw [← (DGSingleObj.dgHomEquiv (DGSingleObj.star hA) (DGSingleObj.star hA) 2).map_eq_zero_iff,
    ← Submodule.coe_eq_zero, ← DGSingleObj.dgEndAlgEquiv_lof hA (dgMCCurvature R δ),
    EndAlgebra.lof_dgMCCurvature, mcCurvature_def, mcCurvature_def, map_add,
    DGSingleObj.dgEndAlgEquiv_differential, map_pow, DGSingleObj.dgEndAlgEquiv_lof]

private theorem isDGGaugeEquivalent_singleObj_iff {R A : Type v} [CommRing R] [Ring A]
    [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) (δ₁ δ₂ : DGHom R 1 (DGSingleObj.star hA) (DGSingleObj.star hA)) :
    IsDGGaugeEquivalent R δ₁ δ₂ ↔ IsGaugeEquivalent 𝒜 d
      (DGSingleObj.dgHomEquiv (DGSingleObj.star hA) (DGSingleObj.star hA) 1 δ₁ : A)
      (DGSingleObj.dgHomEquiv (DGSingleObj.star hA) (DGSingleObj.star hA) 1 δ₂ : A) := by
  rw [← EndAlgebra.isGaugeEquivalent_lof_iff R δ₁ δ₂, isGaugeEquivalent_iff, isGaugeEquivalent_iff]
  let e := Units.mapEquiv (singleObjGradeZeroRingEquiv hA).toMulEquiv
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨e v, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨e.symm w, ?_⟩⟩
  · have hmap := congrArg (DGSingleObj.dgEndAlgEquiv hA) hv
    rwa [DGSingleObj.dgEndAlgEquiv_lof, gaugeTransform_def, map_sub, map_mul, map_mul, map_mul,
      DGSingleObj.dgEndAlgEquiv_differential, DGSingleObj.dgEndAlgEquiv_lof] at hmap
  · apply (DGSingleObj.dgEndAlgEquiv hA).injective
    rw [DGSingleObj.dgEndAlgEquiv_lof, gaugeTransform_def, map_sub, map_mul, map_mul, map_mul,
      DGSingleObj.dgEndAlgEquiv_differential, DGSingleObj.dgEndAlgEquiv_lof]
    have he_coe : ∀ z : (DGEnd.grading R (DGSingleObj.star hA) 0)ˣ,
        (((e z : (𝒜 0)ˣ) : 𝒜 0) : A) = DGSingleObj.dgEndAlgEquiv hA
          (((z : (DGEnd.grading R (DGSingleObj.star hA) 0)ˣ) :
            DGEnd.grading R (DGSingleObj.star hA) 0) : DGEnd R (DGSingleObj.star hA)) :=
      fun _ ↦ rfl
    have hval : DGSingleObj.dgEndAlgEquiv hA
        (((e.symm w : (DGEnd.grading R (DGSingleObj.star hA) 0)ˣ) :
          DGEnd.grading R (DGSingleObj.star hA) 0) : DGEnd R (DGSingleObj.star hA)) =
        ((w : 𝒜 0) : A) := by rw [← he_coe, e.apply_symm_apply]
    have hinv : DGSingleObj.dgEndAlgEquiv hA
        ((((e.symm w)⁻¹ : (DGEnd.grading R (DGSingleObj.star hA) 0)ˣ) :
          DGEnd.grading R (DGSingleObj.star hA) 0) : DGEnd R (DGSingleObj.star hA)) =
        (((w⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) := by rw [← map_inv e.symm w, ← he_coe, e.apply_symm_apply]
    rw [hval, hinv, ← gaugeTransform_def, hw]

/-- Over every nontrivial commutative ring `R`, there exist a differential graded category `C`, an
object `X : C`, and a nonzero Maurer--Cartan twist `δ ≠ 0` with `dgMCCurvature R δ = 0`. -/
theorem exists_dgMCCurvature_eq_zero_ne_zero (R : Type v) [CommRing R] [Nontrivial R] :
    ∃ (C : Type) (_ : DGCategory R C) (X : C) (δ : DGHom R 1 X X),
      dgMCCurvature R δ = 0 ∧ δ ≠ 0 := by
  obtain ⟨A, _, _, _, 𝒜, _, d, a, hA, ha, hne⟩ := exists_nontrivial_isMaurerCartan_ne_zero R
  let X := DGSingleObj.star hA
  let δ := (DGSingleObj.dgHomEquiv X X 1).symm ⟨a, ha.mem_one⟩
  refine ⟨DGSingleObj hA, inferInstance, X, δ, ?_, fun h0 ↦ hne ?_⟩
  · rw [dgMCCurvature_singleObj_eq_zero_iff hA, LinearEquiv.apply_symm_apply]
    exact ha.mcCurvature_eq_zero
  · simpa only [δ, LinearEquiv.apply_symm_apply, map_zero, Submodule.coe_zero] using
      congrArg (fun z : 𝒜 1 ↦ (z : A)) (congrArg (DGSingleObj.dgHomEquiv X X 1) h0)

/-- Over every nontrivial commutative ring `R`, there exist a differential graded category `C`, an
object `X : C`, and `δ : DGHom R 1 X X` with nonzero curvature `dgMCCurvature R δ ≠ 0`. -/
theorem exists_dgMCCurvature_ne_zero (R : Type v) [CommRing R] [Nontrivial R] :
    ∃ (C : Type) (_ : DGCategory R C) (X : C) (δ : DGHom R 1 X X),
      dgMCCurvature R δ ≠ 0 := by
  obtain ⟨A, _, _, _, 𝒜, _, d, a, hA, ha1, hnot⟩ := exists_mem_one_not_isMaurerCartan R
  let X := DGSingleObj.star hA
  refine ⟨DGSingleObj hA, inferInstance, X, (DGSingleObj.dgHomEquiv X X 1).symm ⟨a, ha1⟩,
    fun h0 ↦ hnot ⟨ha1, ?_⟩⟩
  rwa [dgMCCurvature_singleObj_eq_zero_iff hA, LinearEquiv.apply_symm_apply] at h0

private abbrev pureGaugeCarrier (R : Type v) := TrivSqZeroExt R (R × R)

private def pureGaugePiece (R : Type v) [CommRing R] (p : ℤ) :
    Submodule R (pureGaugeCarrier R) :=
  if p = 0 then
    { carrier := {z | z.snd.2 = 0}, zero_mem' := rfl
      add_mem' := fun {_ _} ha hb ↦ by simp_all, smul_mem' := fun _ {_} ha ↦ by simp_all }
  else if p = 1 then
    { carrier := {z | z.fst = 0 ∧ z.snd.1 = 0}, zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {_ _} ha hb ↦ by simp_all, smul_mem' := fun _ {_} ha ↦ by simp_all }
  else ⊥

@[instance_reducible]
private noncomputable def gradedAlgebraPureGauge (R : Type v) [CommRing R] :
    GradedAlgebra (pureGaugePiece R) := by
  let proj0 : pureGaugeCarrier R →ₗ[R] ↥(pureGaugePiece R 0) :=
    ⟨⟨fun z ↦ ⟨TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (z.snd.1, 0), by
        change (TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (z.snd.1, 0) :
          pureGaugeCarrier R).snd.2 = 0; simp⟩,
      fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩, fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩
  let proj1 : pureGaugeCarrier R →ₗ[R] ↥(pureGaugePiece R 1) :=
    ⟨⟨fun z ↦ ⟨TrivSqZeroExt.inr (0, z.snd.2), ⟨rfl, rfl⟩⟩,
      fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩, fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩
  let dec : pureGaugeCarrier R →ₗ[R] ⨁ p : ℤ, ↥(pureGaugePiece R p) :=
    (lof R ℤ (fun p ↦ ↥(pureGaugePiece R p)) 0).comp proj0 +
      (lof R ℤ (fun p ↦ ↥(pureGaugePiece R p)) 1).comp proj1
  have hdec : DirectSum.Decomposition (pureGaugePiece R) :=
    DirectSum.Decomposition.ofLinearMap (pureGaugePiece R) dec
      (LinearMap.ext fun _ ↦ by ext <;> simp [dec, proj0, proj1])
      (DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        rcases eq_or_ne k 0 with rfl | hk0
        · have hx0 : x.1.snd.2 = 0 := x.2
          simp [dec, show proj0 x.1 = x from Subtype.ext (by ext <;> simp [proj0, hx0]),
            show proj1 x.1 = 0 from Subtype.ext (by ext <;> simp [proj1, hx0])]
        · rcases eq_or_ne k 1 with rfl | hk1
          · obtain ⟨hxf, hxs1⟩ := x.2
            simp [dec, show proj0 x.1 = 0 from Subtype.ext (by ext <;> simp [proj0, hxf, hxs1]),
              show proj1 x.1 = x from Subtype.ext (by ext <;> simp [proj1, hxf, hxs1])]
          · have hbot : pureGaugePiece R k = ⊥ := by simp [pureGaugePiece, hk0, hk1]
            have hx_bot : x = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp hbot x.1 x.2)
            subst hx_bot; simp)
  exact
    { one_mem := rfl
      mul_mem := fun i j a b ha hb ↦ by
        rcases eq_or_ne i 0 with rfl | hi0
        · rcases eq_or_ne j 0 with rfl | hj0
          · change (a * b).snd.2 = 0
            have ha0 : a.snd.2 = 0 := ha; have hb0 : b.snd.2 = 0 := hb
            simp [TrivSqZeroExt.snd_mul, ha0, hb0]
          · rcases eq_or_ne j 1 with rfl | hj1
            · obtain ⟨hbf, hbs1⟩ := hb
              change (a * b).fst = 0 ∧ (a * b).snd.1 = 0
              simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hbf, hbs1]
            · have hbot : pureGaugePiece R j = ⊥ := by simp [pureGaugePiece, hj0, hj1]
              rw [(Submodule.eq_bot_iff _).mp hbot b hb, mul_zero]; exact zero_mem _
        · rcases eq_or_ne i 1 with rfl | hi1
          · obtain ⟨haf, has1⟩ := ha
            rcases eq_or_ne j 0 with rfl | hj0
            · change (a * b).fst = 0 ∧ (a * b).snd.1 = 0
              simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, haf, has1]
            · rcases eq_or_ne j 1 with rfl | hj1
              · obtain ⟨hbf, _⟩ := hb
                rw [show a * b = 0 by ext <;> simp [haf, hbf]]; exact zero_mem _
              · have hbot : pureGaugePiece R j = ⊥ := by simp [pureGaugePiece, hj0, hj1]
                rw [(Submodule.eq_bot_iff _).mp hbot b hb, mul_zero]; exact zero_mem _
          · have hbot : pureGaugePiece R i = ⊥ := by simp [pureGaugePiece, hi0, hi1]
            rw [(Submodule.eq_bot_iff _).mp hbot a ha, zero_mul]; exact zero_mem _
      __ := hdec }

private def pureGaugeDiff (R : Type v) [CommRing R] :
    pureGaugeCarrier R →ₗ[R] pureGaugeCarrier R where
  toFun z := TrivSqZeroExt.inr (0, z.snd.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private theorem isDGAlgebra_pureGauge (R : Type v) [CommRing R] :
    let _ := gradedAlgebraPureGauge R
    IsDGAlgebra (pureGaugePiece R) (pureGaugeDiff R) := by
  let _ := gradedAlgebraPureGauge R
  refine ⟨?_, ?_, ?_⟩
  · intro p a ha
    rcases eq_or_ne p 0 with rfl | hp0
    · exact ⟨rfl, rfl⟩
    · rcases eq_or_ne p 1 with rfl | hp1
      · obtain ⟨_, has1⟩ := ha
        rw [show pureGaugeDiff R a = 0 by ext <;> simp [pureGaugeDiff, has1]]; exact zero_mem _
      · have hbot : pureGaugePiece R p = ⊥ := by simp [pureGaugePiece, hp0, hp1]
        rw [(Submodule.eq_bot_iff _).mp hbot a ha, map_zero]; exact zero_mem _
  · intro z; ext <;> simp [pureGaugeDiff]
  · intro p a ha b
    rcases eq_or_ne p 0 with rfl | hp0
    · simp only [Int.negOnePow_zero, one_smul]
      ext <;> simp [pureGaugeDiff, TrivSqZeroExt.snd_mul, add_comm, mul_comm]
    · rcases eq_or_ne p 1 with rfl | hp1
      · obtain ⟨haf, has1⟩ := ha
        ext <;> simp [pureGaugeDiff, TrivSqZeroExt.snd_mul, haf, has1]
      · have hbot : pureGaugePiece R p = ⊥ := by simp [pureGaugePiece, hp0, hp1]
        rw [(Submodule.eq_bot_iff _).mp hbot a ha, zero_mul, map_zero, zero_mul, zero_mul,
          smul_zero, add_zero]

private theorem exists_pureGauge_of_dgAlgebra {R A : Type v} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 d)
    (uAlg : (𝒜 0)ˣ) (hneAlg : (0 : A) ≠ gaugeTransform d uAlg 0) :
    ∃ (C : Type) (_ : DGCategory R C) (X : C) (δ₁ δ₂ : DGHom R 1 X X) (u : DGDegZeroAut R X),
      δ₁ ≠ δ₂ ∧ dgMCCurvature R δ₁ = 0 ∧ dgMCCurvature R δ₂ = 0 ∧
        dgDifferential R 0 u.hom ≠ 0 ∧ dgGaugeTransform R u δ₁ = δ₂ ∧
        IsDGGaugeEquivalent R δ₁ δ₂ := by
  let X := DGSingleObj.star hA
  let e := Units.mapEquiv (singleObjGradeZeroRingEquiv hA).toMulEquiv
  let u : DGDegZeroAut R X := (DGDegZeroAut.endUnitsMulEquiv R X).symm (e.symm uAlg)
  let δ₂ : DGHom R 1 X X := dgGaugeTransform R u 0
  have hne : (0 : DGHom R 1 X X) ≠ δ₂ := by
    intro h0
    apply hneAlg
    have hmap := congrArg (fun f ↦ DGSingleObj.dgEndAlgEquiv hA
      (lof R ℤ (fun n ↦ DGHom R n X X) 1 f)) h0
    rw [map_zero, map_zero, EndAlgebra.lof_dgGaugeTransform, MulEquiv.apply_symm_apply,
      gaugeTransform_def, map_zero, mul_zero, zero_mul, zero_sub, map_neg, map_mul,
      DGSingleObj.dgEndAlgEquiv_differential] at hmap
    have he_coe : ∀ z : (DGEnd.grading R X 0)ˣ,
        (((e z : (𝒜 0)ˣ) : 𝒜 0) : A) = DGSingleObj.dgEndAlgEquiv hA
          (((z : (DGEnd.grading R X 0)ˣ) : DGEnd.grading R X 0) : DGEnd R X) := fun _ ↦ rfl
    have hval : DGSingleObj.dgEndAlgEquiv hA
        (((e.symm uAlg : (DGEnd.grading R X 0)ˣ) : DGEnd.grading R X 0) : DGEnd R X) =
        ((uAlg : 𝒜 0) : A) := by rw [← he_coe, e.apply_symm_apply]
    have hinv : DGSingleObj.dgEndAlgEquiv hA
        ((((e.symm uAlg)⁻¹ : (DGEnd.grading R X 0)ˣ) : DGEnd.grading R X 0) : DGEnd R X) =
        (((uAlg⁻¹ : (𝒜 0)ˣ) : 𝒜 0) : A) := by
      rw [← map_inv e.symm uAlg, ← he_coe, e.apply_symm_apply]
    rw [hval, hinv] at hmap
    simpa [gaugeTransform_def] using hmap
  have hdu : dgDifferential R 0 u.hom ≠ 0 := fun hdu0 ↦
    hne (by dsimp only [δ₂]; rw [dgGaugeTransform_zero_right, hdu0, dgComp_zero, neg_zero])
  exact ⟨DGSingleObj hA, inferInstance, X, 0, δ₂, u, hne, dgMCCurvature_zero R X,
    (dgMCCurvature_dgGaugeTransform_eq_zero_iff R u 0).mpr (dgMCCurvature_zero R X),
    hdu, rfl, ⟨u, rfl⟩⟩

/-- Over every nontrivial commutative ring `R`, there exist a differential graded category `C`, an
object `X : C`, distinct Maurer--Cartan twists `δ₁ ≠ δ₂`, and a non-closed degree-zero
automorphism `u : DGDegZeroAut R X` (`dgDifferential R 0 u.hom ≠ 0`) satisfying
`dgGaugeTransform R u δ₁ = δ₂` (realizing a nonzero pure-gauge twist `u ⋆ 0 ≠ 0`). -/
theorem exists_ne_dgMCCurvature_eq_zero_isDGGaugeEquivalent (R : Type v) [CommRing R]
    [Nontrivial R] :
    ∃ (C : Type) (_ : DGCategory R C) (X : C) (δ₁ δ₂ : DGHom R 1 X X) (u : DGDegZeroAut R X),
      δ₁ ≠ δ₂ ∧ dgMCCurvature R δ₁ = 0 ∧ dgMCCurvature R δ₂ = 0 ∧
        dgDifferential R 0 u.hom ≠ 0 ∧ dgGaugeTransform R u δ₁ = δ₂ ∧
        IsDGGaugeEquivalent R δ₁ δ₂ := by
  let _ : GradedAlgebra (pureGaugePiece R) := gradedAlgebraPureGauge R
  let uAlg : (pureGaugePiece R 0)ˣ :=
    { val := ⟨TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1, 0), by
        change (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1, 0) : pureGaugeCarrier R).snd.2 = 0
        simp⟩
      inv := ⟨TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-1, 0), by
        change (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-1, 0) : pureGaugeCarrier R).snd.2 = 0
        simp⟩
      val_inv := Subtype.ext (by ext <;> simp)
      inv_val := Subtype.ext (by ext <;> simp) }
  exact exists_pureGauge_of_dgAlgebra (isDGAlgebra_pureGauge R) uAlg fun h ↦ by
    have hcoord := congrArg (fun z : pureGaugeCarrier R ↦ z.snd.2) h
    simp [uAlg, gaugeTransform_def, pureGaugeDiff] at hcoord

/-- Over every nontrivial commutative ring `R`, there exist a differential graded category `C`, an
object `X : C`, and Maurer--Cartan twists `δ₁, δ₂ : DGHom R 1 X X` that are not gauge equivalent. -/
theorem exists_dgMCCurvature_eq_zero_not_isDGGaugeEquivalent (R : Type v) [CommRing R]
    [Nontrivial R] :
    ∃ (C : Type) (_ : DGCategory R C) (X : C) (δ₁ δ₂ : DGHom R 1 X X),
      dgMCCurvature R δ₁ = 0 ∧ dgMCCurvature R δ₂ = 0 ∧ ¬ IsDGGaugeEquivalent R δ₁ δ₂ := by
  obtain ⟨A, _, _, _, 𝒜, _, d, a, b, hA, ha, hb, hnot⟩ :=
    exists_isMaurerCartan_not_isGaugeEquivalent R
  rw [mem_maurerCartanSet] at ha hb
  let X := DGSingleObj.star hA
  refine ⟨DGSingleObj hA, inferInstance, X,
    (DGSingleObj.dgHomEquiv X X 1).symm ⟨a, ha.mem_one⟩,
    (DGSingleObj.dgHomEquiv X X 1).symm ⟨b, hb.mem_one⟩, ?_, ?_, ?_⟩
  · rw [dgMCCurvature_singleObj_eq_zero_iff hA, LinearEquiv.apply_symm_apply]
    exact ha.mcCurvature_eq_zero
  · rw [dgMCCurvature_singleObj_eq_zero_iff hA, LinearEquiv.apply_symm_apply]
    exact hb.mcCurvature_eq_zero
  · rwa [isDGGaugeEquivalent_singleObj_iff hA, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
end SeparationWitnesses

end CategoryTheory.DG

namespace CategoryTheory.EnrichedFunctor
open TauCeti CategoryTheory.DG
universe v u u₂

section Functoriality
variable {R : Type v} [CommRing R] {C : Type u} {D : Type u₂} [DGCategory R C] [DGCategory R D]
  (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)

/-- A differential graded functor `F` induces a group homomorphism
`DGDegZeroAut R X →* DGDegZeroAut R (F.obj X)` on degree-zero automorphisms. -/
noncomputable def mapDGDegZeroAut (X : C) : DGDegZeroAut R X →* DGDegZeroAut R (F.obj X) where
  toFun u :=
    { hom := F.dgMap 0 u.hom
      inv := F.dgMap 0 u.inv
      hom_inv := by rw [← F.dgMap_dgComp, u.hom_inv, F.dgMap_dgId]
      inv_hom := by rw [← F.dgMap_dgComp, u.inv_hom, F.dgMap_dgId] }
  map_one' := DGDegZeroAut.ext (F.dgMap_dgId X) (F.dgMap_dgId X)
  map_mul' u v := DGDegZeroAut.ext
    (F.dgMap_dgComp v.hom u.hom (zero_add 0)) (F.dgMap_dgComp u.inv v.inv (zero_add 0))

/-- Forward endomorphism of `F.mapDGDegZeroAut X u`. -/
@[simp, grind =]
theorem mapDGDegZeroAut_hom {X : C} (u : DGDegZeroAut R X) :
    (F.mapDGDegZeroAut X u).hom = F.dgMap 0 u.hom := rfl

/-- Inverse endomorphism of `F.mapDGDegZeroAut X u`. -/
@[simp, grind =]
theorem mapDGDegZeroAut_inv {X : C} (u : DGDegZeroAut R X) :
    (F.mapDGDegZeroAut X u).inv = F.dgMap 0 u.inv := rfl

/-- Differential graded functors preserve enriched Maurer--Cartan curvature. -/
@[simp]
theorem dgMap_dgMCCurvature {X : C} (δ : DGHom R 1 X X) :
    F.dgMap 2 (dgMCCurvature R δ) = dgMCCurvature R (F.dgMap 1 δ) := by
  have hd : F.dgMap 2 (dgDifferential R 1 δ) = dgDifferential R 1 (F.dgMap 1 δ) :=
    F.dgMap_dgDifferential δ
  have hc : F.dgMap 2 (dgComp R δ δ rfl) = dgComp R (F.dgMap 1 δ) (F.dgMap 1 δ) rfl :=
    F.dgMap_dgComp (n := 2) δ δ rfl
  rw [dgMCCurvature_def, dgMCCurvature_def, map_sub, hd, hc]

/-- Differential graded functors intertwine categorical affine gauge transformations. -/
@[simp]
theorem dgMap_dgGaugeTransform {X : C} (u : DGDegZeroAut R X) (δ : DGHom R 1 X X) :
    F.dgMap 1 (dgGaugeTransform R u δ) =
      dgGaugeTransform R (F.mapDGDegZeroAut X u) (F.dgMap 1 δ) := by
  have hc1 : F.dgMap 1 (dgComp R (dgComp R u.inv δ (zero_add 1)) u.hom (add_zero 1)) =
      dgComp R (dgComp R (F.dgMap 0 u.inv) (F.dgMap 1 δ) (zero_add 1)) (F.dgMap 0 u.hom)
        (add_zero 1) := by
    rw [F.dgMap_dgComp (n := 1) (dgComp R u.inv δ (zero_add 1)) u.hom (add_zero 1),
      F.dgMap_dgComp (n := 1) u.inv δ (zero_add 1)]
  have hc2 : F.dgMap 1 (dgComp R u.inv (dgDifferential R 0 u.hom) (zero_add 1)) =
      dgComp R (F.dgMap 0 u.inv) (dgDifferential R 0 (F.dgMap 0 u.hom)) (zero_add 1) := by
    rw [F.dgMap_dgComp (n := 1) u.inv (dgDifferential R 0 u.hom) (zero_add 1),
      F.dgMap_dgDifferential u.hom]
  rw [dgGaugeTransform_def, dgGaugeTransform_def, map_sub, hc1, hc2,
    mapDGDegZeroAut_hom, mapDGDegZeroAut_inv]

/-- Differential graded functors preserve categorical gauge equivalence. -/
theorem isDGGaugeEquivalent_dgMap {X : C} {δ₁ δ₂ : DGHom R 1 X X}
    (h : IsDGGaugeEquivalent R δ₁ δ₂) :
    IsDGGaugeEquivalent R (F.dgMap 1 δ₁) (F.dgMap 1 δ₂) := by
  obtain ⟨u, rfl⟩ := h; exact ⟨F.mapDGDegZeroAut X u, (F.dgMap_dgGaugeTransform u δ₁).symm⟩
end Functoriality
end CategoryTheory.EnrichedFunctor
