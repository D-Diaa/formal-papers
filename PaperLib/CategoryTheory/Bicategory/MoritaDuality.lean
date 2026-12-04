/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Bicategory.Homotopy
public import PaperLib.CategoryTheory.Bicategory.Monad
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Order.Category.Preord

import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.Tactic.Ring
import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# Bicategorical Morita Duality, Eckmann–Hilton Units, Action Matching, and Categorical Traces

Develops domain-agnostic structural tools for bicategorical Morita theory, monad lifting, and
categorical traces, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Eckmann–Hilton unit lemma**: invertibility of counit/comultiplication for `[ComonObj (𝟙_ C)]`
   (and unit/multiplication for `[MonObj (𝟙_ C)]`), with comonad and adjunction corollaries.
2. **Ben-Zvi–Gunningham–Orem Morita criterion**: bi-dual `1`-morphisms with inverse coevaluation
   satisfy `dualityL.counit ≫ dualityR.unit = 𝟙 (N ≫ M)` and `IsEquivalence M ↔ IsIso counit`;
   in `Cat`, `ev.IsEquivalence ↔ evR.ReflectsIsomorphisms`.
3. **Action-matching uniqueness**: `act₁ = act₂` for `ModObj A M` iff `act₁.smul` is `A`-linear.
4. **Categorical trace, duality, mate squares, and monad-action transfer**: `dualMapHom`, `dualMap`,
   `symmTrace`, `Bicategory.endoMate`, and Eilenberg–Moore algebra lifting along right adjoints.
5. **Nontrivial separation witnesses**: `symmTrace` on `ℤ × ℤ`, `Cat` Morita conservativity
   (`Discrete Bool` vs. `Fin 2 ⥤ Fin 3`), and `ℤ/2ℤ` action-matching.

All public declarations live under `PaperLib.CategoryTheory`.

## Main definitions

* `PaperLib.CategoryTheory.ComonObj.ofIso`, `PaperLib.CategoryTheory.ComonObj.counitUnitIso`,
  `PaperLib.CategoryTheory.MonObj.unitUnitIso`: transported comonoid structures and Eckmann–Hilton
  unit isomorphisms on the monoidal unit.
* `PaperLib.CategoryTheory.Bicategory.equivalenceOfBidual`: internal adjoint equivalence `a ≌ b`
  induced by a bi-dual pair with invertible counit.
* `PaperLib.CategoryTheory.MonoidalCategory.dualMapHom`,
  `PaperLib.CategoryTheory.MonoidalCategory.dualMap`,
  `PaperLib.CategoryTheory.MonoidalCategory.symmTrace`: dualized morphisms and categorical trace
  with respect to exact pairings.
* `PaperLib.CategoryTheory.Bicategory.endoMate`, `PaperLib.CategoryTheory.Bicategory.endoMateInv`,
  `PaperLib.CategoryTheory.Adjunction.endoMateNat`,
  `PaperLib.CategoryTheory.Adjunction.rightAdjointMonadAlgebraFunctor`: endomorphism mates and the
  Eilenberg–Moore algebra functor lifted along a right adjoint.
* `PaperLib.CategoryTheory.MonoidalCategory.intProdObj`,
  `PaperLib.CategoryTheory.discreteBoolSwapAdj`, `PaperLib.CategoryTheory.finTwoToFinThreeAdj`,
  `PaperLib.CategoryTheory.boolTrivModObj`, `PaperLib.CategoryTheory.boolRegModObj`: concrete
  trace, conservativity, and action-matching separation witnesses.

## Main results

* `PaperLib.CategoryTheory.isIso_counit_of_comonObj_unit`,
  `PaperLib.CategoryTheory.isIso_comul_of_comonObj_unit`,
  `PaperLib.CategoryTheory.isIso_one_of_monObj_unit`,
  `PaperLib.CategoryTheory.isIso_mul_of_monObj_unit`,
  `PaperLib.CategoryTheory.isIso_counit_of_iso_id_comonad`,
  `PaperLib.CategoryTheory.isIso_unit_of_iso_id_adjunction`,
  `PaperLib.CategoryTheory.Bicategory.Adjunction.isIso_unit_of_iso_id` (and duals):
  invertibility criteria from unit/identity isomorphisms.
* `PaperLib.CategoryTheory.Bicategory.ev_comp_evR_eq_id`,
  `PaperLib.CategoryTheory.Bicategory.isEquivalence_of_bidual_of_evR_comp_ev`,
  `PaperLib.CategoryTheory.Bicategory.isEquivalence_iff_isIso_counit_of_bidual`,
  `PaperLib.CategoryTheory.Adjunction.isEquivalence_left_iff_reflectsIsomorphisms_right_of_iso`
  (and dual): bicategorical Morita duality and conservativity criteria.
* `PaperLib.CategoryTheory.modObj_eq_iff_smul_linear`,
  `PaperLib.CategoryTheory.modObj_eq_iff_smul_linear_leftAction`: action-matching uniqueness.
* `PaperLib.CategoryTheory.MonoidalCategory.symmTrace_id_unit`,
  `PaperLib.CategoryTheory.MonoidalCategory.symmTrace_comp_comm`,
  `PaperLib.CategoryTheory.MonoidalCategory.symmTrace_conjugate`,
  `PaperLib.CategoryTheory.MonoidalCategory.symmTrace_eq_of_exactPairing`,
  `PaperLib.CategoryTheory.MonoidalCategory.symmTrace_dual`,
  `PaperLib.CategoryTheory.Bicategory.endoMate_counit_square`,
  `PaperLib.CategoryTheory.Bicategory.endoMate_unit_square`,
  `PaperLib.CategoryTheory.Adjunction.endoMateNat_counit_app`,
  `PaperLib.CategoryTheory.Bicategory.endoMate_monad_unit`,
  `PaperLib.CategoryTheory.Bicategory.endoMate_monad_mul`: trace invariance and mate coherence.
* `PaperLib.CategoryTheory.MonoidalCategory.symmTrace_id_ne_symmTrace_intProdSwap`,
  `PaperLib.CategoryTheory.not_isEquivalence_finTwoToFinThreeFunctor`,
  `PaperLib.CategoryTheory.not_smul_linear_boolTrivModObj_boolRegModObj`: negative separation
  witnesses.

## References

* N. Johnson and D. Yau, *2-Dimensional Categories*, Oxford University Press, 2021,
  `doi:10.1093/oso/9780198871378.001.0001`.
* P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*, Mathematical Surveys
  and Monographs **205**, AMS, 2015, `doi:10.1090/surv/205`.
* G. M. Kelly and M. L. Laplaza, *Coherence for compact closed categories*, J. Pure Appl. Algebra
  **19** (1980), 193–213, `doi:10.1016/0022-4049(80)90101-2`.
* A. Joyal, R. Street, and D. Verity, *Traced monoidal categories*, Math. Proc. Cambridge Philos.
  Soc. **119** (1996), 447–468, `doi:10.1017/s0305004100074338`.
* R. Street, *The formal theory of monads*, J. Pure Appl. Algebra **2** (1972), 149–168,
  `doi:10.1016/0022-4049(72)90019-9`.
-/

public section

open CategoryTheory Category

namespace PaperLib

namespace CategoryTheory

universe w v v₁ v₂ u u₁ u₂

/-! ### 1. Eckmann–Hilton Coalgebra-on-Monoidal-Unit Lemma and Consequences -/

section EckmannHiltonUnit
open MonoidalCategory
open scoped ComonObj MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Transfer a comonoid structure `[ComonObj M]` along an isomorphism `e : M ≅ X`. -/
@[expose, instance_reducible]
def ComonObj.ofIso {M X : C} [ComonObj M] (e : M ≅ X) : ComonObj X where
  counit := e.inv ≫ ε[M]
  comul := e.inv ≫ Δ[M] ≫ (e.hom ⊗ₘ e.hom)
  counit_comul := by
    rw [← cancel_mono (λ_ X).hom]
    simp only [Category.assoc, comp_whiskerRight, Iso.inv_hom_id]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.comp_id,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
      ComonObj.counit_comul_hom_assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]
  comul_counit := by
    rw [← cancel_mono (ρ_ X).hom]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.comp_id,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
      ComonObj.comul_counit_hom_assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]
  comul_assoc := by
    symm; calc
      _ = e.inv ≫ Δ[M] ≫ (Δ[M] ▷ M) ≫ ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ (α_ X X X).hom := by
            simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
              Iso.hom_inv_id_assoc, Category.comp_id, Category.id_comp]
      _ = e.inv ≫ Δ[M] ≫ (Δ[M] ▷ M) ≫ (α_ M M M).hom ≫ (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) := by
            rw [associator_naturality]
      _ = e.inv ≫ Δ[M] ≫ (M ◁ Δ[M]) ≫ (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) := by
            rw [← ComonObj.comul_assoc_assoc]
      _ = _ := by
            simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
              Iso.hom_inv_id_assoc, Category.comp_id, Category.id_comp]

/-- Counit formula for `ComonObj.ofIso e`. -/
theorem ComonObj.ofIso_counit {M X : C} [ComonObj M] (e : M ≅ X) :
    @ComonObj.counit _ _ _ X (ComonObj.ofIso e) = e.inv ≫ ε[M] := rfl

/-- Comultiplication formula for `ComonObj.ofIso e`. -/
theorem ComonObj.ofIso_comul {M X : C} [ComonObj M] (e : M ≅ X) :
    @ComonObj.comul _ _ _ X (ComonObj.ofIso e) = e.inv ≫ Δ[M] ≫ (e.hom ⊗ₘ e.hom) := rfl

/-- For `[ComonObj (𝟙_ C)]`, `ε[𝟙_ C]` and `Δ[𝟙_ C] ≫ (λ_ (𝟙_ C)).hom` are mutually inverse
automorphisms of `𝟙_ C` by counitality and Eckmann–Hilton commutativity of `End (𝟙_ C)`. -/
@[expose] def ComonObj.counitUnitIso [ComonObj (𝟙_ C)] : 𝟙_ C ≅ 𝟙_ C where
  hom := ε[𝟙_ C]; inv := Δ[𝟙_ C] ≫ (λ_ (𝟙_ C)).hom
  hom_inv_id := by
    rw [TauCeti.scalar_comm, Category.assoc, unitors_equal, ← rightUnitor_naturality,
      ComonObj.counit_comul_assoc, ← unitors_equal, Iso.inv_hom_id]
  inv_hom_id := by
    rw [Category.assoc, unitors_equal, ← rightUnitor_naturality,
      ComonObj.counit_comul_assoc, ← unitors_equal, Iso.inv_hom_id]

@[simp] theorem ComonObj.counitUnitIso_hom [ComonObj (𝟙_ C)] :
    (ComonObj.counitUnitIso (C := C)).hom = ε[𝟙_ C] := rfl

@[simp] theorem ComonObj.counitUnitIso_inv [ComonObj (𝟙_ C)] :
    (ComonObj.counitUnitIso (C := C)).inv = Δ[𝟙_ C] ≫ (λ_ (𝟙_ C)).hom := rfl

/-- In any monoidal category `C`, the counit of any comonoid structure on `𝟙_ C` is an iso. -/
theorem isIso_counit_of_comonObj_unit [ComonObj (𝟙_ C)] : IsIso ε[𝟙_ C] :=
  inferInstanceAs (IsIso (ComonObj.counitUnitIso (C := C)).hom)

/-- In any monoidal category `C`, the comultiplication of any comonoid on `𝟙_ C` is an iso. -/
theorem isIso_comul_of_comonObj_unit [ComonObj (𝟙_ C)] : IsIso Δ[𝟙_ C] := by
  have h : Δ[𝟙_ C] = (ComonObj.counitUnitIso (C := C)).inv ≫ (λ_ (𝟙_ C)).inv := by simp
  rw [h]; infer_instance

/-- If a comonoid object `X` in `C` is isomorphic to `𝟙_ C`, its counit `ε[X]` is an iso. -/
theorem isIso_counit_of_comonObj_iso_unit {X : C} [ComonObj X] (e : X ≅ 𝟙_ C) : IsIso ε[X] :=
  have : IsIso (e.inv ≫ ε[X]) := @isIso_counit_of_comonObj_unit _ _ _ (ComonObj.ofIso e)
  IsIso.of_isIso_comp_left e.inv ε[X]

/-- Dually, for `[MonObj (𝟙_ C)]`, `η[𝟙_ C]` and `(λ_ (𝟙_ C)).inv ≫ μ[𝟙_ C]` are mutually inverse
automorphisms of `𝟙_ C`. -/
@[expose] def MonObj.unitUnitIso [MonObj (𝟙_ C)] : 𝟙_ C ≅ 𝟙_ C where
  hom := η[𝟙_ C]; inv := (λ_ (𝟙_ C)).inv ≫ μ[𝟙_ C]
  hom_inv_id := by
    rw [unitors_inv_equal, rightUnitor_inv_naturality_assoc, MonObj.one_mul,
      ← unitors_inv_equal, Iso.inv_hom_id]
  inv_hom_id := by
    rw [TauCeti.scalar_comm, unitors_inv_equal, rightUnitor_inv_naturality_assoc, MonObj.one_mul,
      ← unitors_inv_equal, Iso.inv_hom_id]

@[simp] theorem MonObj.unitUnitIso_hom [MonObj (𝟙_ C)] :
    (MonObj.unitUnitIso (C := C)).hom = η[𝟙_ C] := rfl

@[simp] theorem MonObj.unitUnitIso_inv [MonObj (𝟙_ C)] :
    (MonObj.unitUnitIso (C := C)).inv = (λ_ (𝟙_ C)).inv ≫ μ[𝟙_ C] := rfl

/-- In any monoidal category `C`, the unit of any monoid structure on `𝟙_ C` is an iso. -/
theorem isIso_one_of_monObj_unit [MonObj (𝟙_ C)] : IsIso η[𝟙_ C] :=
  inferInstanceAs (IsIso (MonObj.unitUnitIso (C := C)).hom)

/-- In any monoidal category `C`, the multiplication of any monoid on `𝟙_ C` is an iso. -/
theorem isIso_mul_of_monObj_unit [MonObj (𝟙_ C)] : IsIso μ[𝟙_ C] := by
  have h : μ[𝟙_ C] = (λ_ (𝟙_ C)).hom ≫ (MonObj.unitUnitIso (C := C)).inv := by simp
  rw [h]; infer_instance

/-- If a monoid object `X` in `C` is isomorphic to `𝟙_ C`, its unit `η[X]` is an iso. -/
theorem isIso_one_of_monObj_iso_unit {X : C} [MonObj X] (e : X ≅ 𝟙_ C) : IsIso η[X] :=
  have : IsIso (η[X] ≫ e.hom) := @isIso_one_of_monObj_unit _ _ _ (MonObj.ofIso e)
  IsIso.of_isIso_comp_right η[X] e.hom

end EckmannHiltonUnit

section EckmannHiltonConsequences

open MonoidalCategory in
attribute [local instance] endofunctorMonoidalCategory in
/-- If `(G : C ⥤ C) ≅ 𝟭 C` for a comonad `G : Comonad C`, then `G.ε` is a natural iso. -/
theorem isIso_counit_of_iso_id_comonad {C : Type u} [Category.{v} C] (G : Comonad C)
    (e : (G : C ⥤ C) ≅ 𝟭 C) : IsIso G.ε :=
  @isIso_counit_of_comonObj_iso_unit (C ⥤ C) _ _ G.toFunctor
    { counit := G.ε, comul := G.δ
      counit_comul := by ext X; exact G.right_counit X
      comul_counit := by ext X; exact G.left_counit X
      comul_assoc := by
        ext X; change G.δ.app X ≫ G.δ.app (G.obj X) = G.δ.app X ≫ G.map (G.δ.app X) ≫ 𝟙 _
        rw [Category.comp_id]; exact (G.coassoc X).symm } e

open MonoidalCategory in
attribute [local instance] endofunctorMonoidalCategory in
/-- For `adj : L ⊣ R`, if `L ⋙ R ≅ 𝟭 C`, then `adj.unit` is a natural isomorphism. -/
theorem isIso_unit_of_iso_id_adjunction {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) (e : L ⋙ R ≅ 𝟭 C) : IsIso adj.unit :=
  let T : Monad C := adj.toMonad
  @isIso_one_of_monObj_iso_unit (C ⥤ C) _ _ T.toFunctor
    { one := T.η, mul := T.μ
      one_mul := by ext X; exact T.right_unit X
      mul_one := by ext X; exact T.left_unit X
      mul_assoc := by
        ext X; change T.map (T.μ.app X) ≫ T.μ.app X = 𝟙 _ ≫ T.μ.app (T.obj X) ≫ T.μ.app X
        rw [Category.id_comp]; exact T.assoc X } e

/-- Dually, for `adj : L ⊣ R`, if `R ⋙ L ≅ 𝟭 D`, then `adj.counit` is a natural isomorphism. -/
theorem isIso_counit_of_iso_id_adjunction {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) (e : R ⋙ L ≅ 𝟭 D) : IsIso adj.counit :=
  isIso_counit_of_iso_id_comonad adj.toComonad e

namespace Bicategory.Adjunction
open Bicategory

/-- For an internal adjunction `adj : l ⊣ r` in `B`, `l ≫ r ≅ 𝟙 a` implies `IsIso adj.unit`. -/
theorem isIso_unit_of_iso_id {B : Type u} [Bicategory.{w, v} B] {a b : B}
    {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) (e : l ≫ r ≅ 𝟙 a) : IsIso adj.unit :=
  @isIso_one_of_monObj_iso_unit (a ⟶ a) _ _ (l ≫ r) adj.toMonad e

/-- Dually, for `adj : l ⊣ r` in `B`, `r ≫ l ≅ 𝟙 b` implies `IsIso adj.counit`. -/
theorem isIso_counit_of_iso_id {B : Type u} [Bicategory.{w, v} B] {a b : B}
    {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) (e : r ≫ l ≅ 𝟙 b) : IsIso adj.counit :=
  @isIso_counit_of_comonObj_iso_unit (b ⟶ b) _ _ (r ≫ l) adj.toComonad e

end Bicategory.Adjunction

end EckmannHiltonConsequences

/-! ### 2. Ben-Zvi–Gunningham–Orem Bicategorical Morita Criterion -/

section MoritaCriterion

namespace Bicategory
open Bicategory

section Bidual

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {M : a ⟶ b} {N : b ⟶ a}
  (dualityL : M ⊣ N) (dualityR : N ⊣ M)
  (h1 : dualityL.unit ≫ dualityR.counit = 𝟙 (𝟙 a))
  (h2 : dualityR.counit ≫ dualityL.unit = 𝟙 (M ≫ N))

include h1 h2 in
/-- **Ben-Zvi–Gunningham–Orem Morita duality proposition**: given `dualityL : M ⊣ N` and
`dualityR : N ⊣ M`, if `dualityL.unit` and `dualityR.counit` are mutually inverse `2`-isomorphisms,
then `dualityL.counit ≫ dualityR.unit = 𝟙 (N ≫ M)`. -/
theorem ev_comp_evR_eq_id : dualityL.counit ≫ dualityR.unit = 𝟙 (N ≫ M) := by
  have : IsIso dualityR.counit := ⟨⟨dualityL.unit, h2, h1⟩⟩
  apply (dualityL.homEquiv₁ (g := M) (h := N ≫ M)).symm.injective
  have hL : (dualityL.homEquiv₁ (g := M) (h := N ≫ M)).symm (dualityL.counit ≫ dualityR.unit) =
      (ρ_ M).inv ≫ M ◁ dualityR.unit := by
    rw [Adjunction.homEquiv₁_symm_apply]
    calc
      (λ_ M).inv ≫ dualityL.unit ▷ M ≫ (α_ M N M).hom ≫ M ◁ (dualityL.counit ≫ dualityR.unit)
        = (λ_ M).inv ≫ leftZigzag dualityL.unit dualityL.counit ≫ M ◁ dualityR.unit := by
            dsimp [leftZigzag]; bicategory
      _ = (ρ_ M).inv ≫ M ◁ dualityR.unit := by rw [dualityL.left_triangle]; bicategory
  have hR : (dualityL.homEquiv₁ (g := M) (h := N ≫ M)).symm (𝟙 (N ≫ M)) =
      (λ_ M).inv ≫ dualityL.unit ▷ M ≫ (α_ M N M).hom := by
    rw [Adjunction.homEquiv₁_symm_apply, whiskerLeft_id, Category.comp_id]
  rw [hL, hR, ← cancel_mono ((α_ M N M).inv ≫ dualityR.counit ▷ M ≫ (λ_ M).hom)]
  calc
    ((ρ_ M).inv ≫ M ◁ dualityR.unit) ≫ (α_ M N M).inv ≫ dualityR.counit ▷ M ≫ (λ_ M).hom
      = (ρ_ M).inv ≫ rightZigzag dualityR.unit dualityR.counit ≫ (λ_ M).hom := by
          dsimp [rightZigzag]; bicategory
    _ = (λ_ M).inv ≫ (dualityL.unit ≫ dualityR.counit) ▷ M ≫ (λ_ M).hom := by
          rw [dualityR.right_triangle, h1]; bicategory
    _ = ((λ_ M).inv ≫ dualityL.unit ▷ M ≫ (α_ M N M).hom) ≫
          (α_ M N M).inv ≫ dualityR.counit ▷ M ≫ (λ_ M).hom := by bicategory

include dualityR h1 h2 in
/-- Given bi-dual `dualityL : M ⊣ N` and `dualityR : N ⊣ M` with mutually inverse coevaluation,
if `IsIso dualityL.counit`, then `(M, N)` forms an internal adjoint equivalence `a ≌ b`. -/
@[expose] noncomputable def equivalenceOfBidual [IsIso dualityL.counit] : a ≌ b where
  hom := M; inv := N; unit := ⟨dualityL.unit, dualityR.counit, h1, h2⟩
  counit := asIso dualityL.counit
  left_triangle := by apply Iso.ext; simp [leftZigzagIso_hom]

@[simp] theorem equivalenceOfBidual_hom [IsIso dualityL.counit] :
    (equivalenceOfBidual dualityL dualityR h1 h2).hom = M := rfl

@[simp] theorem equivalenceOfBidual_inv [IsIso dualityL.counit] :
    (equivalenceOfBidual dualityL dualityR h1 h2).inv = N := rfl

@[simp] theorem equivalenceOfBidual_unit_hom [IsIso dualityL.counit] :
    (equivalenceOfBidual dualityL dualityR h1 h2).unit.hom = dualityL.unit := rfl

@[simp] theorem equivalenceOfBidual_counit_hom [IsIso dualityL.counit] :
    (equivalenceOfBidual dualityL dualityR h1 h2).counit.hom = dualityL.counit := rfl

include h1 h2 in
/-- If additionally `dualityR.unit ≫ dualityL.counit = 𝟙 (𝟙 b)`, then `M` is an equivalence. -/
theorem isEquivalence_of_bidual_of_evR_comp_ev
    (h3 : dualityR.unit ≫ dualityL.counit = 𝟙 (𝟙 b)) : Bicategory.IsEquivalence M :=
  have : IsIso dualityL.counit := ⟨⟨dualityR.unit, ev_comp_evR_eq_id dualityL dualityR h1 h2, h3⟩⟩
  (isEquivalence_iff_exists_equivalence M).mpr ⟨equivalenceOfBidual dualityL dualityR h1 h2, rfl⟩

include dualityR h1 h2 in
/-- Under bi-duality with inverse coevaluation, `IsEquivalence M ↔ IsIso dualityL.counit`. -/
theorem isEquivalence_iff_isIso_counit_of_bidual :
    Bicategory.IsEquivalence M ↔ IsIso dualityL.counit :=
  ⟨fun hM ↦
    let e := hM.asEquivalence
    let eAdj : M ⊣ e.inv :=
      { unit := e.unit.hom, counit := e.counit.hom
        left_triangle := congrArg Iso.hom e.left_triangle
        right_triangle := right_triangle_of_left_triangle _ _ (congrArg Iso.hom e.left_triangle) }
    Bicategory.Adjunction.isIso_counit_of_iso_id dualityL
      (whiskerRightIso (conjugateIsoEquiv dualityL eAdj (Iso.refl M)) M ≪≫ e.counit),
   fun _ ↦ (isEquivalence_iff_exists_equivalence M).mpr
     ⟨equivalenceOfBidual dualityL dualityR h1 h2, rfl⟩⟩

end Bidual
end Bicategory

namespace Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {ev : C ⥤ D} {evR : D ⥤ C}

/-- **Conservative Morita equivalence criterion in `Cat`**: for `adj : ev ⊣ evR` with
`ev ⋙ evR ≅ 𝟭 C`, `ev` is fully faithful and `ev.IsEquivalence ↔ evR.ReflectsIsomorphisms`. -/
theorem isEquivalence_left_iff_reflectsIsomorphisms_right_of_iso (adj : ev ⊣ evR)
    (e : ev ⋙ evR ≅ 𝟭 C) : ev.IsEquivalence ↔ evR.ReflectsIsomorphisms := by
  have : IsIso adj.unit := isIso_unit_of_iso_id_adjunction adj e
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : evR.IsEquivalence := adj.isEquivalence_right_of_isEquivalence_left; infer_instance
  · have : ∀ Y : D, IsIso (adj.counit.app Y) := fun Y ↦
      have : IsIso (evR.map (adj.counit.app Y)) :=
        isIso_of_hom_comp_eq_id (adj.unit.app (evR.obj Y)) (adj.right_triangle_components Y)
      isIso_of_reflects_iso (adj.counit.app Y) evR
    have : IsIso adj.counit := NatIso.isIso_of_isIso_app adj.counit
    exact adj.toEquivalence.isEquivalence_functor

/-- Dual conservative equivalence criterion: for `adj : ev ⊣ evR` with `evR ⋙ ev ≅ 𝟭 D`,
`evR.IsEquivalence ↔ ev.ReflectsIsomorphisms`. -/
theorem isEquivalence_right_iff_reflectsIsomorphisms_left_of_iso (adj : ev ⊣ evR)
    (e : evR ⋙ ev ≅ 𝟭 D) : evR.IsEquivalence ↔ ev.ReflectsIsomorphisms := by
  have : IsIso adj.counit := isIso_counit_of_iso_id_adjunction adj e
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : ev.IsEquivalence := adj.isEquivalence_left_of_isEquivalence_right; infer_instance
  · have : ∀ X : C, IsIso (adj.unit.app X) := fun X ↦
      have : IsIso (ev.map (adj.unit.app X)) :=
        isIso_of_comp_hom_eq_id (adj.counit.app (ev.obj X)) (adj.left_triangle_components X)
      isIso_of_reflects_iso (adj.unit.app X) ev
    have : IsIso adj.unit := NatIso.isIso_of_isIso_app adj.unit
    exact adj.toEquivalence.isEquivalence_inverse

end Adjunction
end MoritaCriterion

/-! ### 3. Action-Matching Uniqueness Tautology -/

section ActionMatching

open MonoidalCategory
open scoped MonObj MonoidalLeftAction

/-- Action-matching uniqueness for `[MonoidalLeftAction C D]`: two module structures
`act₁, act₂ : ModObj A M` coincide iff `act₁.smul` is `A`-linear from `A ⊙ₗ M` to `(M, act₂)`. -/
theorem modObj_eq_iff_smul_linear_leftAction {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
    {A : C} [MonObj A] {M : D} (act₁ act₂ : ModObj A M) :
    act₁ = act₂ ↔
      (μ[A] ⊵ₗ M) ≫ act₁.smul = (αₗ A A M).hom ≫ (A ⊴ₗ act₁.smul) ≫ act₂.smul := by
  refine ⟨by rintro rfl; exact act₁.mul_smul, fun h ↦ ?_⟩
  suffices hs : act₁.smul = act₂.smul by cases act₁; cases act₂; cases hs; rfl
  have hL : ((ρ_ A).inv ≫ A ◁ η[A]) ⊵ₗ M ≫ (μ[A] ⊵ₗ M) ≫ act₁.smul = act₁.smul := by
    rw [← Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
      MonObj.mul_one, Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  have htri : (ρ_ A).inv ⊵ₗ M ≫ (αₗ A (𝟙_ C) M).hom = A ⊴ₗ (λₗ M).inv := by
    rw [← cancel_epi ((ρ_ A).hom ⊵ₗ M), ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      Iso.hom_inv_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
      ← cancel_mono (A ⊴ₗ (λₗ M).hom), Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
      Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    exact (MonoidalLeftAction.rightUnitor_actionHom A M).symm
  have hR : ((ρ_ A).inv ≫ A ◁ η[A]) ⊵ₗ M ≫ (αₗ A A M).hom ≫ (A ⊴ₗ act₁.smul) ≫ act₂.smul =
      act₂.smul := by
    rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
    simp only [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc ((ρ_ A).inv ⊵ₗ M), htri,
      ← MonoidalLeftAction.actionHomRight_comp_assoc A (η[A] ⊵ₗ M) act₁.smul, act₁.one_smul,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp]
  exact hL.symm.trans ((congrArg (fun f ↦ ((ρ_ A).inv ≫ A ◁ η[A]) ⊵ₗ M ≫ f) h).trans hR)

/-- **Action-matching uniqueness tautology**: in any monoidal category `C`, two module structures
`act₁, act₂ : ModObj A M` coincide iff `act₁.smul` is `A`-linear from `A ⊗ M` to `(M, act₂)`. -/
theorem modObj_eq_iff_smul_linear {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A M : C} [MonObj A] (act₁ act₂ : ModObj A M) :
    act₁ = act₂ ↔ (μ[A] ▷ M) ≫ act₁.smul = (α_ A A M).hom ≫ (A ◁ act₁.smul) ≫ act₂.smul :=
  modObj_eq_iff_smul_linear_leftAction act₁ act₂

end ActionMatching

/-! ### 4. Categorical Trace, Duality, Mate Squares, and Monad-Action Transfer -/

namespace MonoidalCategory
open MonoidalCategory ExactPairing

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- Dual (mate) morphism `W ⟶ Y` of `f : X ⟶ Z` for `[ExactPairing X Y]`, `[ExactPairing Z W]`. -/
@[expose] noncomputable def dualMapHom {X Y Z W : V} [ExactPairing X Y] [ExactPairing Z W]
    (f : X ⟶ Z) : W ⟶ Y :=
  (ρ_ W).inv ≫ W ◁ η_ X Y ≫ W ◁ (f ▷ Y) ≫ (α_ W Z Y).inv ≫ ε_ Z W ▷ Y ≫ (λ_ Y).hom

/-- Definitional formula for `dualMapHom f`. -/
theorem dualMapHom_def {X Y Z W : V} [ExactPairing X Y] [ExactPairing Z W] (f : X ⟶ Z) :
    dualMapHom (Y := Y) (W := W) f =
      (ρ_ W).inv ≫ W ◁ η_ X Y ≫ W ◁ (f ▷ Y) ≫ (α_ W Z Y).inv ≫ ε_ Z W ▷ Y ≫ (λ_ Y).hom := rfl

@[simp] theorem dualMapHom_id {X Y : V} [ExactPairing X Y] :
    dualMapHom (Y := Y) (W := Y) (𝟙 X) = 𝟙 Y := by simp [dualMapHom]

/-- Sliding `f : X ⟶ Z` across coevaluation turns it into `dualMapHom f`. -/
@[reassoc] theorem coevaluation_comp_dualMapHom {X Y Z W : V}
    [ExactPairing X Y] [ExactPairing Z W] (f : X ⟶ Z) :
    η_ Z W ≫ Z ◁ dualMapHom (Y := Y) (W := W) f = η_ X Y ≫ f ▷ Y := by
  apply (tensorLeftHomEquiv (𝟙_ V) Z W Y).symm.injective
  simp only [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft]
  dsimp [tensorLeftHomEquiv, dualMapHom]; simp

private theorem tensorRightHomEquiv_whiskerRight_eval {X Y W : V} [ExactPairing X Y] (u : W ⟶ Y) :
    tensorRightHomEquiv W X Y (𝟙_ V) (u ▷ X ≫ ε_ X Y) = u ≫ (λ_ Y).inv := by
  calc _ = 𝟙 _ ⊗≫ (W ◁ η_ X Y ≫ u ▷ (X ⊗ Y)) ⊗≫ ε_ X Y ▷ Y := by
             dsimp [tensorRightHomEquiv]; monoidal
       _ = u ⊗≫ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) := by rw [whisker_exchange]; monoidal
       _ = u ≫ (λ_ Y).inv := by rw [coevaluation_evaluation'']; monoidal

/-- Sliding `dualMapHom f` across evaluation recovers `f` on the right factor. -/
@[reassoc] theorem dualMapHom_comp_evaluation {X Y Z W : V}
    [ExactPairing X Y] [ExactPairing Z W] (f : X ⟶ Z) :
    dualMapHom (Y := Y) (W := W) f ▷ X ≫ ε_ X Y = W ◁ f ≫ ε_ Z W := by
  apply (tensorRightHomEquiv W X Y (𝟙_ V)).injective
  rw [tensorRightHomEquiv_whiskerRight_eval]; dsimp [tensorRightHomEquiv, dualMapHom]; simp

/-- Contravariant functoriality of `dualMapHom` under composition. -/
theorem dualMapHom_comp {X₁ Y₁ X₂ Y₂ X₃ Y₃ : V}
    [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] [ExactPairing X₃ Y₃] (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) :
    dualMapHom (Y := Y₁) (W := Y₃) (f ≫ g) =
      dualMapHom (Y := Y₂) (W := Y₃) g ≫ dualMapHom (Y := Y₁) (W := Y₂) f := by
  have hev : (dualMapHom (Y := Y₁) (W := Y₃) (f ≫ g)) ▷ X₁ ≫ ε_ X₁ Y₁ =
      (dualMapHom (Y := Y₂) (W := Y₃) g ≫ dualMapHom (Y := Y₁) (W := Y₂) f) ▷ X₁ ≫ ε_ X₁ Y₁ := by
    rw [dualMapHom_comp_evaluation, comp_whiskerRight, Category.assoc, dualMapHom_comp_evaluation,
      ← whisker_exchange_assoc, dualMapHom_comp_evaluation, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  have h := congrArg (tensorRightHomEquiv Y₃ X₁ Y₁ (𝟙_ V)) hev
  rw [tensorRightHomEquiv_whiskerRight_eval, tensorRightHomEquiv_whiskerRight_eval] at h
  exact (cancel_mono (λ_ Y₁).inv).mp h

/-- The dual endomorphism `Y ⟶ Y` of `f : X ⟶ X` with respect to `[ExactPairing X Y]`. -/
noncomputable abbrev dualMap {X Y : V} [ExactPairing X Y] (f : X ⟶ X) : Y ⟶ Y :=
  dualMapHom (Y := Y) (W := Y) f

section Symmetric
variable [SymmetricCategory V]

/-- Categorical trace of `f : X ⟶ X` for `[ExactPairing X Y]` in a symmetric monoidal category. -/
@[expose] noncomputable def symmTrace {X Y : V} [ExactPairing X Y] (f : X ⟶ X) : 𝟙_ V ⟶ 𝟙_ V :=
  η_ X Y ≫ (f ▷ Y) ≫ (β_ X Y).hom ≫ ε_ X Y

/-- Definitional formula for `symmTrace f`. -/
theorem symmTrace_def {X Y : V} [ExactPairing X Y] (f : X ⟶ X) :
    symmTrace (Y := Y) f = η_ X Y ≫ (f ▷ Y) ≫ (β_ X Y).hom ≫ ε_ X Y := rfl

/-- The categorical trace of `𝟙 (𝟙_ V)` equals `𝟙 (𝟙_ V)`. -/
@[simp] theorem symmTrace_id_unit :
    symmTrace (X := 𝟙_ V) (Y := 𝟙_ V) (𝟙 (𝟙_ V)) = 𝟙 (𝟙_ V) := by
  rw [symmTrace_def, id_whiskerRight, Category.id_comp]
  change (ρ_ (𝟙_ V)).inv ≫ (β_ (𝟙_ V) (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).hom = 𝟙 (𝟙_ V)
  rw [braiding_rightUnitor, ← unitors_inv_equal, Iso.inv_hom_id]

/-- **Cyclicity of categorical trace**: `symmTrace (f ≫ g) = symmTrace (g ≫ f)`. -/
theorem symmTrace_comp_comm {X Y Z W : V} [ExactPairing X Y] [ExactPairing Z W]
    (f : X ⟶ Z) (g : Z ⟶ X) : symmTrace (Y := Y) (f ≫ g) = symmTrace (Y := W) (g ≫ f) := by
  simp only [symmTrace_def, comp_whiskerRight, Category.assoc]
  rw [← coevaluation_comp_dualMapHom_assoc (Y := Y) (W := W) f, whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_right_assoc, dualMapHom_comp_evaluation,
    ← BraidedCategory.braiding_naturality_left_assoc]

/-- **Conjugation invariance**: `symmTrace (e.inv ≫ f ≫ e.hom) = symmTrace f`. -/
theorem symmTrace_conjugate {X Y Z W : V} [ExactPairing X Y] [ExactPairing Z W]
    (e : X ≅ Z) (f : X ⟶ X) : symmTrace (Y := W) (e.inv ≫ f ≫ e.hom) = symmTrace (Y := Y) f := by
  rw [← Category.assoc, symmTrace_comp_comm (Y := W) (W := Y) (e.inv ≫ f) e.hom,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The categorical trace `symmTrace f` is independent of the choice of dual pairing. -/
theorem symmTrace_eq_of_exactPairing {X Y₁ Y₂ : V}
    (inst₁ : ExactPairing X Y₁) (inst₂ : ExactPairing X Y₂) (f : X ⟶ X) :
    @symmTrace V _ _ _ X Y₁ inst₁ f = @symmTrace V _ _ _ X Y₂ inst₂ f := by
  simpa using (@symmTrace_conjugate V _ _ _ X Y₁ X Y₂ inst₁ inst₂ (Iso.refl X) f).symm

/-- **Trace of dual equals trace**: with `BraidedCategory.exactPairing_swap X Y`,
`symmTrace (dualMap f) = symmTrace f`. -/
theorem symmTrace_dual {X Y : V} [ExactPairing X Y] (f : X ⟶ X) :
    @symmTrace V _ _ _ Y X (BraidedCategory.exactPairing_swap X Y) (dualMap (Y := Y) f) =
      symmTrace (Y := Y) f := by
  let _ : ExactPairing Y X := BraidedCategory.exactPairing_swap X Y
  change (η_ X Y ≫ (β_ Y X).inv) ≫ (dualMap (Y := Y) f ▷ X) ≫
    (β_ Y X).hom ≫ ((β_ X Y).hom ≫ ε_ X Y) = symmTrace (Y := Y) f
  simp only [Category.assoc]
  rw [SymmetricCategory.symmetry_assoc, dualMapHom_comp_evaluation,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding,
    ← BraidedCategory.braiding_naturality_left_assoc, symmTrace_def]

end Symmetric
end MonoidalCategory

namespace Bicategory
open Bicategory

section EndoMates

variable {B : Type u} [Bicategory.{w, v} B] {c d : B} {F : c ⟶ d} {FR : d ⟶ c}
  (adj : F ⊣ FR) {φC : c ⟶ c} {φD : d ⟶ d}

/-- Endomorphism mate `FR ≫ φC ⟶ φD ≫ FR` of `α : φC ≫ F ⟶ F ≫ φD` along `adj : F ⊣ FR`. -/
@[expose] def endoMate (α : φC ≫ F ⟶ F ≫ φD) : FR ≫ φC ⟶ φD ≫ FR := mateEquiv adj adj α

/-- Definitional unfolding of `endoMate adj α`. -/
theorem endoMate_def (α : φC ≫ F ⟶ F ≫ φD) : endoMate adj α = mateEquiv adj adj α := rfl

/-- Inverse endomorphism mate `φC ≫ F ⟶ F ≫ φD` of `β : FR ≫ φC ⟶ φD ≫ FR`. -/
@[expose] def endoMateInv (β : FR ≫ φC ⟶ φD ≫ FR) : φC ≫ F ⟶ F ≫ φD :=
  (mateEquiv adj adj).symm β

/-- Definitional unfolding of `endoMateInv adj β`. -/
theorem endoMateInv_def (β : FR ≫ φC ⟶ φD ≫ FR) :
    endoMateInv adj β = (mateEquiv adj adj).symm β := rfl

@[simp] theorem endoMate_endoMateInv (β : FR ≫ φC ⟶ φD ≫ FR) :
    endoMate adj (endoMateInv adj β) = β := (mateEquiv adj adj).apply_symm_apply β

@[simp] theorem endoMateInv_endoMate (α : φC ≫ F ⟶ F ≫ φD) :
    endoMateInv adj (endoMate adj α) = α := (mateEquiv adj adj).symm_apply_apply α

/-- **Counit mate pasting square**: pasting `endoMate adj α` with `adj.counit` on the right agrees
with pasting `α` with `adj.counit` on the left via the left triangle identity. -/
theorem endoMate_counit_square (α : φC ≫ F ⟶ F ≫ φD) :
    (α_ FR φC F).inv ≫ endoMate adj α ▷ F ≫ (α_ φD FR F).hom ≫ φD ◁ adj.counit ≫ (ρ_ φD).hom =
      FR ◁ α ≫ (α_ FR F φD).inv ≫ adj.counit ▷ φD ≫ (λ_ φD).hom := by
  rw [endoMate_def, mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ FR ◁ φC ◁ adj.unit ▷ F ⊗≫ FR ◁ α ▷ (FR ≫ F) ⊗≫
          (adj.counit ▷ (φD ≫ FR ≫ F) ≫ 𝟙 d ◁ (φD ◁ adj.counit)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ FR ◁ φC ◁ adj.unit ▷ F ⊗≫
          FR ◁ (α ▷ (FR ≫ F) ≫ (F ≫ φD) ◁ adj.counit) ⊗≫ adj.counit ▷ φD ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ FR ◁ (φC ◁ leftZigzag adj.unit adj.counit) ⊗≫ FR ◁ α ⊗≫
          adj.counit ▷ φD ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; dsimp [leftZigzag]; bicategory
    _ = FR ◁ α ≫ (α_ FR F φD).inv ≫ adj.counit ▷ φD ≫ (λ_ φD).hom := by
          rw [adj.left_triangle]; bicategory

/-- **Unit mate pasting square**: pasting `adj.unit` on the left with `endoMate adj α` agrees with
pasting `α` on the right with `adj.unit`. -/
theorem endoMate_unit_square (α : φC ≫ F ⟶ F ≫ φD) :
    (λ_ φC).inv ≫ adj.unit ▷ φC ≫ (α_ F FR φC).hom ≫ F ◁ endoMate adj α =
      (ρ_ φC).inv ≫ φC ◁ adj.unit ≫ (α_ φC F FR).inv ≫ α ▷ FR ≫ (α_ F φD FR).hom := by
  simpa [endoMate_def, Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply] using
    (mateEquiv_eq_iff adj adj α (endoMate adj α)).mp rfl

end EndoMates

section MonadTransfer

variable {B : Type u} [Bicategory.{w, v} B] {c d : B} {F : c ⟶ d} {FR : d ⟶ c}
  (adj : F ⊣ FR) {tC : c ⟶ c} {tD : d ⟶ d} [Bicategory.Monad tC] [Bicategory.Monad tD]

/-- **Monad-action transfer (unit coherence)**: if `σ : tC ≫ F ⟶ F ≫ tD` respects monad units,
then `endoMate adj σ : FR ≫ tC ⟶ tD ≫ FR` respects monad units on `FR`. -/
theorem endoMate_monad_unit (σ : tC ≫ F ⟶ F ≫ tD)
    (h_unit : (λ_ F).inv ≫ Bicategory.Monad.eta (t := tC) ▷ F ≫ σ =
      (ρ_ F).inv ≫ F ◁ Bicategory.Monad.eta (t := tD)) :
    (ρ_ FR).inv ≫ FR ◁ Bicategory.Monad.eta (t := tC) ≫ endoMate adj σ =
      (λ_ FR).inv ≫ Bicategory.Monad.eta (t := tD) ▷ FR := by
  rw [endoMate_def, mateEquiv_apply']
  have h_unit' : Bicategory.Monad.eta (t := tC) ▷ F ≫ σ =
      (λ_ F).hom ≫ (ρ_ F).inv ≫ F ◁ Bicategory.Monad.eta (t := tD) :=
    (Iso.inv_comp_eq _).mp h_unit
  calc
    _ = 𝟙 _ ⊗≫ FR ◁ (Bicategory.Monad.eta (t := tC) ▷ 𝟙 c ≫ tC ◁ adj.unit) ⊗≫
          FR ◁ σ ▷ FR ⊗≫ adj.counit ▷ tD ▷ FR ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ FR ◁ adj.unit ⊗≫ FR ◁ (Bicategory.Monad.eta (t := tC) ▷ F ≫ σ) ▷ FR ⊗≫
          adj.counit ▷ tD ▷ FR ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ FR ◁ adj.unit ⊗≫
          ((FR ≫ F) ◁ Bicategory.Monad.eta (t := tD) ≫ adj.counit ▷ tD) ▷ FR ⊗≫ 𝟙 _ := by
          rw [h_unit']; bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ Bicategory.Monad.eta (t := tD) ▷ FR ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = (λ_ FR).inv ≫ Bicategory.Monad.eta (t := tD) ▷ FR := by rw [adj.right_triangle]; bicategory

private theorem whiskerLeft_comp_mateEquiv {g' g : c ⟶ c} {h : d ⟶ d}
    (u : g' ⟶ g) (α : g ≫ F ⟶ F ≫ h) :
    FR ◁ u ≫ mateEquiv adj adj α = mateEquiv adj adj (u ▷ F ≫ α) := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc _ = 𝟙 _ ⊗≫ FR ◁ (u ▷ 𝟙 c ≫ g ◁ adj.unit) ⊗≫ FR ◁ α ▷ FR ⊗≫ adj.counit ▷ h ▷ FR ⊗≫ 𝟙 _ := by
             bicategory
       _ = _ := by rw [← whisker_exchange]; bicategory

private theorem mateEquiv_comp_whiskerRight {g : c ⟶ c} {h h' : d ⟶ d}
    (α : g ≫ F ⟶ F ≫ h) (v : h ⟶ h') :
    mateEquiv adj adj (α ≫ F ◁ v) = mateEquiv adj adj α ≫ v ▷ FR := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc _ = 𝟙 _ ⊗≫ FR ◁ g ◁ adj.unit ⊗≫ FR ◁ α ▷ FR ⊗≫
             ((FR ≫ F) ◁ v ≫ adj.counit ▷ h') ▷ FR ⊗≫ 𝟙 _ := by bicategory
       _ = _ := by rw [whisker_exchange]; bicategory

/-- **Monad-action transfer (multiplication coherence)**: if `σ : tC ≫ F ⟶ F ≫ tD` respects monad
multiplications, then `endoMate adj σ` satisfies lax monad-morphism multiplication coherence. -/
theorem endoMate_monad_mul (σ : tC ≫ F ⟶ F ≫ tD)
    (h_mul : Bicategory.Monad.mu (t := tC) ▷ F ≫ σ =
      leftAdjointSquare.vcomp σ σ ≫ F ◁ Bicategory.Monad.mu (t := tD)) :
    FR ◁ Bicategory.Monad.mu (t := tC) ≫ endoMate adj σ =
      rightAdjointSquare.vcomp (endoMate adj σ) (endoMate adj σ) ≫
        Bicategory.Monad.mu (t := tD) ▷ FR := by
  rw [endoMate_def, whiskerLeft_comp_mateEquiv, h_mul, mateEquiv_comp_whiskerRight,
    Bicategory.mateEquiv_vcomp]

end MonadTransfer
end Bicategory

namespace Adjunction
section CatEndoMate

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {G : D ⥤ C}

/-- In `Cat`, the mate `G ⋙ φC ⟶ φD ⋙ G` of `α : φC ⋙ F ⟶ F ⋙ φD` along `adj : F ⊣ G`. -/
@[expose] def endoMateNat (adj : F ⊣ G) {φC : C ⥤ C} {φD : D ⥤ D} (α : φC ⋙ F ⟶ F ⋙ φD) :
    G ⋙ φC ⟶ φD ⋙ G := mateEquiv adj adj α

/-- Explicit component formula for `endoMateNat adj α`. -/
theorem endoMateNat_app (adj : F ⊣ G) {φC : C ⥤ C} {φD : D ⥤ D} (α : φC ⋙ F ⟶ F ⋙ φD) (Y : D) :
    (endoMateNat adj α).app Y = adj.unit.app (φC.obj (G.obj Y)) ≫
      G.map (α.app (G.obj Y)) ≫ G.map (φD.map (adj.counit.app Y)) := by
  simp [endoMateNat, mateEquiv]

/-- Componentwise counit mate compatibility square in `Cat`. -/
theorem endoMateNat_counit_app (adj : F ⊣ G) {φC : C ⥤ C} {φD : D ⥤ D} (α : φC ⋙ F ⟶ F ⋙ φD)
    (Y : D) : F.map ((endoMateNat adj α).app Y) ≫ adj.counit.app (φD.obj Y) =
      α.app (G.obj Y) ≫ φD.map (adj.counit.app Y) :=
  mateEquiv_counit adj adj α Y

section MonadLift

variable (adj : F ⊣ G) (TC : Monad C) (TD : Monad D)
  (σ : (TC : C ⥤ C) ⋙ F ⟶ F ⋙ (TD : D ⥤ D))
  (h_unit : ∀ X : C, F.map (TC.η.app X) ≫ σ.app X = TD.η.app (F.obj X))
  (h_mul : ∀ X : C, F.map (TC.μ.app X) ≫ σ.app X =
    σ.app (TC.obj X) ≫ TD.map (σ.app X) ≫ TD.μ.app (F.obj X))

include h_mul in
private theorem endoMateNat_monad_mul_app (Y : D) :
    TC.μ.app (G.obj Y) ≫ (endoMateNat adj σ).app Y = TC.map ((endoMateNat adj σ).app Y) ≫
      (endoMateNat adj σ).app (TD.obj Y) ≫ G.map (TD.μ.app Y) := by
  have hc1 : TD.map (σ.app (G.obj Y)) ≫ TD.μ.app (F.obj (G.obj Y)) ≫ TD.map (adj.counit.app Y) =
      TD.map (σ.app (G.obj Y) ≫ TD.map (adj.counit.app Y)) ≫ TD.μ.app Y := by
    rw [TD.map_comp, Category.assoc]; congr 1; exact (TD.μ.naturality (adj.counit.app Y)).symm
  conv_lhs => rw [endoMateNat_app]
  rw [← Category.assoc, ← adj.unit_naturality (TC.μ.app (G.obj Y)), Category.assoc,
    ← G.map_comp_assoc, h_mul, G.map_comp, G.map_comp, Category.assoc, Category.assoc,
    ← G.map_comp, ← G.map_comp, hc1, G.map_comp, endoMateNat_app adj σ (TD.obj Y)]
  simp only [← Category.assoc]
  have hnat : TC.map ((endoMateNat adj σ).app Y) ≫ adj.unit.app (TC.obj (G.obj (TD.obj Y))) =
      adj.unit.app (TC.obj (TC.obj (G.obj Y))) ≫
        G.map (F.map (TC.map ((endoMateNat adj σ).app Y))) := (adj.unit_naturality _).symm
  rw [hnat]; simp only [Category.assoc, ← G.map_comp]; congr 2
  have hσ_nat : F.map (TC.map ((endoMateNat adj σ).app Y)) ≫ σ.app (G.obj (TD.obj Y)) =
      σ.app (TC.obj (G.obj Y)) ≫ TD.map (F.map ((endoMateNat adj σ).app Y)) := σ.naturality _
  rw [← Category.assoc (F.map _), hσ_nat, Category.assoc, ← TD.map_comp_assoc,
    endoMateNat_counit_app adj σ Y]

include adj σ h_unit h_mul in
/-- **Right-adjoint monad-action transfer in `Cat`**: given `adj : F ⊣ G`, monads `TC` and `TD`,
and a colax monad comparison `σ : TC ⋙ F ⟶ F ⋙ TD`, the mate `endoMateNat adj σ` canonically
lifts `G` to a functor `TD.Algebra ⥤ TC.Algebra` commuting with the forgetful functors. -/
@[expose] def rightAdjointMonadAlgebraFunctor : TD.Algebra ⥤ TC.Algebra where
  obj A :=
    { A := G.obj A.A, a := (endoMateNat adj σ).app A.A ≫ G.map A.a
      unit := by
        rw [endoMateNat_app, ← Category.assoc, ← Category.assoc,
          ← adj.unit_naturality (TC.η.app (G.obj A.A))]
        simp only [Category.assoc]
        rw [← G.map_comp_assoc, h_unit (G.obj A.A), ← G.map_comp, ← G.map_comp]
        have h3 : TD.η.app (F.obj (G.obj A.A)) ≫ TD.map (adj.counit.app A.A) ≫ A.a =
            adj.counit.app A.A := by
          rw [← Category.assoc, ← TD.η.naturality, Category.assoc]; dsimp
          rw [A.unit, Category.comp_id]
        rw [h3]; exact adj.right_triangle_components A.A
      assoc := by
        rw [← Category.assoc, endoMateNat_monad_mul_app adj TC TD σ h_mul A.A, Category.assoc,
          Category.assoc, ← G.map_comp, A.assoc, G.map_comp]
        simp only [TC.map_comp, Category.assoc]
        have hnat : TC.map (G.map A.a) ≫ (endoMateNat adj σ).app A.A =
            (endoMateNat adj σ).app (TD.obj A.A) ≫ G.map (TD.map A.a) :=
          (endoMateNat adj σ).naturality A.a
        rw [← Category.assoc ((endoMateNat adj σ).app (TD.obj A.A)), ← hnat, Category.assoc] }
  map {A B} f :=
    { f := G.map f.f
      h := by
        dsimp
        have hnat : TC.map (G.map f.f) ≫ (endoMateNat adj σ).app B.A =
            (endoMateNat adj σ).app A.A ≫ G.map (TD.map f.f) := (endoMateNat adj σ).naturality f.f
        rw [← Category.assoc, hnat, Category.assoc, ← G.map_comp, f.h, G.map_comp, Category.assoc] }
  map_id A := by apply Monad.Algebra.Hom.ext; exact G.map_id A.A
  map_comp f g := by apply Monad.Algebra.Hom.ext; exact G.map_comp f.f g.f

@[simp] theorem rightAdjointMonadAlgebraFunctor_obj_A (A : TD.Algebra) :
    ((rightAdjointMonadAlgebraFunctor adj TC TD σ h_unit h_mul).obj A).A = G.obj A.A := rfl

@[simp] theorem rightAdjointMonadAlgebraFunctor_obj_a (A : TD.Algebra) :
    ((rightAdjointMonadAlgebraFunctor adj TC TD σ h_unit h_mul).obj A).a =
      (endoMateNat adj σ).app A.A ≫ G.map A.a := rfl

@[simp] theorem rightAdjointMonadAlgebraFunctor_map_f {A B : TD.Algebra} (f : A ⟶ B) :
    ((rightAdjointMonadAlgebraFunctor adj TC TD σ h_unit h_mul).map f).f = G.map f.f := rfl

/-- The lifted algebra functor commutes strictly with the Eilenberg–Moore forgetful functors. -/
theorem rightAdjointMonadAlgebraFunctor_comp_forget :
    rightAdjointMonadAlgebraFunctor adj TC TD σ h_unit h_mul ⋙ TC.forget = TD.forget ⋙ G :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

end MonadLift
end CatEndoMate
end Adjunction

/-! ### 5. Nontrivial Positive and Negative Separation Witnesses -/

namespace MonoidalCategory
open MonoidalCategory TensorProduct

/-- The rank-`2` free `ℤ`-module `ℤ × ℤ` as an object of `ModuleCat.{0} ℤ`. -/
abbrev intProdObj : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × ℤ)

/-- Nontriviality of the rank-`2` free `ℤ`-module `intProdObj`. -/
scoped instance instNontrivialIntProdObj : Nontrivial intProdObj := ⟨⟨(1, 0), (0, 0), by decide⟩⟩

/-- First standard basis vector `(1, 0)` of `intProdObj`. -/
@[expose] def intProdE1 : intProdObj := (1, 0)

/-- Second standard basis vector `(0, 1)` of `intProdObj`. -/
@[expose] def intProdE2 : intProdObj := (0, 1)

/-- Coevaluation `ℤ ⟶ (ℤ × ℤ) ⊗ (ℤ × ℤ)` sending `1 ↦ e₁ ⊗ e₁ + e₂ ⊗ e₂`. -/
@[expose] noncomputable def intProdCoev : 𝟙_ (ModuleCat.{0} ℤ) ⟶ intProdObj ⊗ intProdObj :=
  ModuleCat.ofHom
    { toFun := fun n ↦ n • (intProdE1 ⊗ₜ[ℤ] intProdE1 + intProdE2 ⊗ₜ[ℤ] intProdE2)
      map_add' := fun a b ↦ add_smul a b _, map_smul' := fun r a ↦ by simp [mul_smul] }

/-- Evaluation `(ℤ × ℤ) ⊗ (ℤ × ℤ) ⟶ ℤ` given by the standard dot product. -/
@[expose] noncomputable def intProdEv : intProdObj ⊗ intProdObj ⟶ 𝟙_ (ModuleCat.{0} ℤ) :=
  ModuleCat.ofHom <| TensorProduct.lift <| LinearMap.mk₂ ℤ
    (fun x y : intProdObj ↦ x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

private theorem intProdCoev_apply (n : ℤ) :
    intProdCoev n = n • (intProdE1 ⊗ₜ[ℤ] intProdE1 + intProdE2 ⊗ₜ[ℤ] intProdE2) := rfl

private theorem intProdEv_tmul (x y : intProdObj) :
    intProdEv (x ⊗ₜ[ℤ] y) = x.1 * y.1 + x.2 * y.2 := by
  simp only [intProdEv, ModuleCat.hom_ofHom]; rfl

private theorem z_tmul_intProd (a b : ℤ) :
    a ⊗ₜ[ℤ] intProdE1 + b ⊗ₜ[ℤ] intProdE2 = (1 : ℤ) ⊗ₜ[ℤ] ((a, b) : intProdObj) := by
  rw [show a ⊗ₜ[ℤ] intProdE1 = (1 : ℤ) ⊗ₜ[ℤ] ((a, 0) : intProdObj) by
      rw [← mul_one a, ← smul_eq_mul, smul_tmul]; congr 1; ext <;> simp [intProdE1],
    show b ⊗ₜ[ℤ] intProdE2 = (1 : ℤ) ⊗ₜ[ℤ] ((0, b) : intProdObj) by
      rw [← mul_one b, ← smul_eq_mul, smul_tmul]; congr 1; ext <;> simp [intProdE2],
    ← tmul_add]; congr 1; ext <;> simp

private theorem intProd_tmul_z (a b : ℤ) :
    intProdE1 ⊗ₜ[ℤ] a + intProdE2 ⊗ₜ[ℤ] b = ((a, b) : intProdObj) ⊗ₜ[ℤ] (1 : ℤ) := by
  rw [show intProdE1 ⊗ₜ[ℤ] a = ((a, 0) : intProdObj) ⊗ₜ[ℤ] (1 : ℤ) by
      rw [← mul_one a, ← smul_eq_mul, ← smul_tmul]; congr 1; ext <;> simp [intProdE1],
    show intProdE2 ⊗ₜ[ℤ] b = ((0, b) : intProdObj) ⊗ₜ[ℤ] (1 : ℤ) by
      rw [← mul_one b, ← smul_eq_mul, ← smul_tmul]; congr 1; ext <;> simp [intProdE2],
    ← add_tmul]; congr 1; ext <;> simp

/-- Self-dual exact pairing on `ℤ × ℤ` in `ModuleCat.{0} ℤ`. -/
noncomputable scoped instance instExactPairingIntProdObj :
    ExactPairing intProdObj intProdObj where
  coevaluation' := intProdCoev; evaluation' := intProdEv
  coevaluation_evaluation' := by
    rw [← cancel_epi (ρ_ intProdObj).inv, Iso.inv_hom_id_assoc]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
    change (intProdEv ▷ intProdObj) ((α_ intProdObj intProdObj intProdObj).inv
      ((intProdObj ◁ intProdCoev) ((ρ_ intProdObj).inv v))) = (λ_ intProdObj).inv v
    rw [ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, intProdCoev_apply, one_smul, tmul_add,
      map_add, map_add, ModuleCat.MonoidalCategory.associator_inv_apply,
      ModuleCat.MonoidalCategory.associator_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
      intProdEv_tmul, intProdEv_tmul, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      z_tmul_intProd]; congr 1; ext <;> simp [intProdE1, intProdE2]
  evaluation_coevaluation' := by
    rw [← cancel_epi (λ_ intProdObj).inv, Iso.inv_hom_id_assoc]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
    change (intProdObj ◁ intProdEv) ((α_ intProdObj intProdObj intProdObj).hom
      ((intProdCoev ▷ intProdObj) ((λ_ intProdObj).inv v))) = (ρ_ intProdObj).inv v
    rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply, intProdCoev_apply, one_smul, add_tmul,
      map_add, map_add, ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
      intProdEv_tmul, intProdEv_tmul, ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
      intProd_tmul_z]; congr 1; ext <;> simp [intProdE1, intProdE2]

attribute [local instance] instNontrivialIntProdObj instExactPairingIntProdObj

/-- Coordinate swap `(x, y) ↦ (y, x)` on `intProdObj`. -/
@[expose] def intProdSwap : intProdObj ⟶ intProdObj :=
  ModuleCat.ofHom (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap

/-- Concrete trace calculation: `symmTrace (𝟙 (ℤ × ℤ))` evaluates to `2` on `1 : ℤ`. -/
theorem symmTrace_id_intProdObj_apply_one :
    (symmTrace (Y := intProdObj) (𝟙 intProdObj)) (1 : ℤ) = 2 := by
  rw [symmTrace_def, id_whiskerRight, Category.id_comp]
  change intProdEv ((β_ intProdObj intProdObj).hom (intProdCoev (1 : ℤ))) = 2
  rw [intProdCoev_apply, one_smul, map_add, map_add,
    ModuleCat.MonoidalCategory.braiding_hom_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
    intProdEv_tmul, intProdEv_tmul]; rfl

/-- Concrete trace calculation: `symmTrace intProdSwap` evaluates to `0` on `1 : ℤ`. -/
theorem symmTrace_intProdSwap_apply_one :
    (symmTrace (Y := intProdObj) intProdSwap) (1 : ℤ) = 0 := by
  rw [symmTrace_def]
  change intProdEv ((β_ intProdObj intProdObj).hom
    ((intProdSwap ▷ intProdObj) (intProdCoev (1 : ℤ)))) = 0
  rw [intProdCoev_apply, one_smul, map_add, map_add, map_add,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
    intProdEv_tmul, intProdEv_tmul]
  simp [intProdSwap, intProdE1, intProdE2]

/-- Separation: `symmTrace (𝟙 (ℤ × ℤ)) ≠ symmTrace intProdSwap` in `ModuleCat.{0} ℤ`. -/
theorem symmTrace_id_ne_symmTrace_intProdSwap :
    symmTrace (Y := intProdObj) (𝟙 intProdObj) ≠ symmTrace (Y := intProdObj) intProdSwap := fun h ↦
  (by decide : (2 : ℤ) ≠ 0) <| by
    have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ) ↦ f (1 : ℤ)) h
    rwa [symmTrace_id_intProdObj_apply_one, symmTrace_intProdSwap_apply_one] at h1

/-- Non-trivial cyclicity & duality check: `symmTrace (dualMap (swap ≫ swap)) 1 = 2 ≠ 0`. -/
theorem symmTrace_dual_intProdSwap_sq_apply_one :
    (@symmTrace (ModuleCat.{0} ℤ) _ _ _ intProdObj intProdObj
      (BraidedCategory.exactPairing_swap intProdObj intProdObj)
      (dualMap (Y := intProdObj) (intProdSwap ≫ intProdSwap))) (1 : ℤ) = 2 := by
  have hsq : intProdSwap ≫ intProdSwap = 𝟙 intProdObj := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨_, _⟩; simp [intProdSwap]
  rw [symmTrace_dual, hsq, symmTrace_id_intProdObj_apply_one]

end MonoidalCategory

section CatMoritaWitnesses

/-- Coordinate-swap involution `Discrete Bool ⥤ Discrete Bool`. -/
@[expose] def discreteBoolSwapFunctor : Discrete Bool ⥤ Discrete Bool :=
  Discrete.functor (fun b ↦ ⟨!b⟩)

/-- Self-inverse equivalence `Discrete Bool ≌ Discrete Bool` swapping `false` and `true`. -/
@[expose] def discreteBoolSwapEquiv : Discrete Bool ≌ Discrete Bool where
  functor := discreteBoolSwapFunctor; inverse := discreteBoolSwapFunctor
  unitIso := Discrete.natIso (fun ⟨b⟩ ↦ eqToIso (by cases b <;> rfl))
  counitIso := Discrete.natIso (fun ⟨b⟩ ↦ eqToIso (by cases b <;> rfl))

/-- Positive Morita witness on `[Nontrivial]` `Discrete Bool` reflecting isomorphisms. -/
@[expose] def discreteBoolSwapAdj : discreteBoolSwapFunctor ⊣ discreteBoolSwapFunctor :=
  discreteBoolSwapEquiv.toAdjunction

/-- Conservativity of `discreteBoolSwapFunctor` via the Morita criterion. -/
theorem reflectsIsomorphisms_discreteBoolSwapFunctor :
    discreteBoolSwapFunctor.ReflectsIsomorphisms :=
  (Adjunction.isEquivalence_left_iff_reflectsIsomorphisms_right_of_iso
    discreteBoolSwapAdj discreteBoolSwapEquiv.unitIso.symm).mp
    discreteBoolSwapEquiv.isEquivalence_functor

/-- Order-preserving embedding `Fin 2 ⥤ Fin 3` (`0 ↦ 0, 1 ↦ 1`). -/
@[expose] def finTwoToFinThreeFunctor : Fin 2 ⥤ Fin 3 :=
  Monotone.functor (f := Fin.castSucc) (fun _ _ h ↦ h)

/-- Order-preserving retraction `Fin 3 ⥤ Fin 2` sending `0 ↦ 0` and `1, 2 ↦ 1`. -/
@[expose] def finThreeToFinTwoFunctor : Fin 3 ⥤ Fin 2 :=
  Monotone.functor (f := fun i : Fin 3 ↦ if i = 0 then 0 else 1)
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)

/-- Galois-connection adjunction `finTwoToFinThreeFunctor ⊣ finThreeToFinTwoFunctor`. -/
@[expose] def finTwoToFinThreeAdj : finTwoToFinThreeFunctor ⊣ finThreeToFinTwoFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun i j ↦
        { toFun := fun h ↦ homOfLE (by
            have hle : Fin.castSucc i ≤ j := leOfHom h
            change i ≤ (if j = 0 then (0 : Fin 2) else 1); fin_cases i <;> fin_cases j <;> simp_all)
          invFun := fun h ↦ homOfLE (by
            have : i ≤ (if j = 0 then (0 : Fin 2) else 1) := leOfHom h
            change Fin.castSucc i ≤ j; fin_cases i <;> fin_cases j <;> simp_all)
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } }

/-- Natural isomorphism `finTwoToFinThreeFunctor ⋙ finThreeToFinTwoFunctor ≅ 𝟭 (Fin 2)`. -/
@[expose] def finTwoToFinThreeCompIsoId :
    finTwoToFinThreeFunctor ⋙ finThreeToFinTwoFunctor ≅ 𝟭 (Fin 2) :=
  NatIso.ofComponents (fun i ↦ eqToIso (by fin_cases i <;> rfl)) (fun _ ↦ rfl)

/-- `finTwoToFinThreeFunctor` is fully faithful (its unit is an iso by Eckmann–Hilton). -/
@[expose] noncomputable def fullyFaithfulFinTwoToFinThreeFunctor :
    finTwoToFinThreeFunctor.FullyFaithful :=
  have _ : IsIso finTwoToFinThreeAdj.unit :=
    isIso_unit_of_iso_id_adjunction finTwoToFinThreeAdj finTwoToFinThreeCompIsoId
  finTwoToFinThreeAdj.fullyFaithfulLOfIsIsoUnit

/-- Negative conservativity witness: `finThreeToFinTwoFunctor` maps `1 ⟶ 2` to `𝟙 1`. -/
theorem not_reflectsIsomorphisms_finThreeToFinTwoFunctor :
    ¬ finThreeToFinTwoFunctor.ReflectsIsomorphisms := by
  intro _
  let f : (1 : Fin 3) ⟶ (2 : Fin 3) := homOfLE (by decide)
  have : IsIso (finThreeToFinTwoFunctor.map f) := by change IsIso (𝟙 (1 : Fin 2)); infer_instance
  have : IsIso f := isIso_of_reflects_iso f finThreeToFinTwoFunctor
  exact (by decide : ¬ ((2 : Fin 3) ≤ (1 : Fin 3))) (leOfHom (inv f))

/-- Negative Morita witness: `finTwoToFinThreeFunctor` is fully faithful with a right adjoint, yet
not an equivalence because its right adjoint is not conservative. -/
theorem not_isEquivalence_finTwoToFinThreeFunctor : ¬ finTwoToFinThreeFunctor.IsEquivalence := by
  rw [Adjunction.isEquivalence_left_iff_reflectsIsomorphisms_right_of_iso
    finTwoToFinThreeAdj finTwoToFinThreeCompIsoId]
  exact not_reflectsIsomorphisms_finThreeToFinTwoFunctor

end CatMoritaWitnesses

section ActionMatchingWitnesses
open MonoidalCategory

attribute [local simp] types_tensorObj_def types_tensorUnit_def in
/-- The group `ℤ/2ℤ` realized as a monoid object `(Bool, xor, false)` in `Type 0`. -/
scoped instance boolXorMonObj : MonObj (Bool : Type 0) where
  one := TypeCat.ofHom fun _ ↦ false
  mul := TypeCat.ofHom fun p ↦ xor p.1 p.2
  one_mul := ConcreteCategory.hom_ext (C := Type 0) _ _ fun ⟨⟨⟩, b⟩ ↦ by cases b <;> rfl
  mul_one := ConcreteCategory.hom_ext (C := Type 0) _ _ fun ⟨b, ⟨⟩⟩ ↦ by cases b <;> rfl
  mul_assoc := ConcreteCategory.hom_ext (C := Type 0) _ _ fun ⟨⟨a, b⟩, c⟩ ↦ by
    cases a <;> cases b <;> cases c <;> rfl

attribute [local instance] boolXorMonObj
attribute [local simp] types_tensorObj_def types_tensorUnit_def

/-- Trivial action of `(Bool, xor, false)` on `Bool`. -/
@[expose, instance_reducible] def boolTrivModObj : ModObj (Bool : Type 0) (Bool : Type 0) where
  smul := TypeCat.ofHom fun p : Bool × Bool ↦ p.2
  one_smul := ConcreteCategory.hom_ext (C := Type 0) _ _ fun ⟨⟨⟩, _⟩ ↦ rfl
  mul_smul := ConcreteCategory.hom_ext (C := Type 0) _ _ fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- Regular action `(a, m) ↦ xor a m` of `(Bool, xor, false)` on `Bool`. -/
@[expose, instance_reducible] def boolRegModObj : ModObj (Bool : Type 0) (Bool : Type 0) where
  smul := TypeCat.ofHom fun p : Bool × Bool ↦ xor p.1 p.2
  one_smul := ConcreteCategory.hom_ext (C := Type 0) _ _ fun ⟨⟨⟩, b⟩ ↦ by cases b <;> rfl
  mul_smul := ConcreteCategory.hom_ext (C := Type 0) _ _ fun ⟨⟨a, b⟩, c⟩ ↦ by
    cases a <;> cases b <;> cases c <;> rfl

/-- Separation witness: the trivial and regular `ℤ/2ℤ`-module structures on `Bool` are distinct. -/
theorem boolTrivModObj_ne_boolRegModObj : boolTrivModObj ≠ boolRegModObj := fun h ↦
  Bool.false_ne_true
    (congrArg (fun act : ModObj (Bool : Type 0) (Bool : Type 0) ↦ act.smul (true, false)) h)

open scoped MonObj in
/-- Negative action-matching witness: `ℤ/2ℤ`-linearity fails for `boolTrivModObj` vs.
`boolRegModObj`. -/
theorem not_smul_linear_boolTrivModObj_boolRegModObj :
    (μ[(Bool : Type 0)] ▷ (Bool : Type 0)) ≫ boolTrivModObj.smul ≠
      (α_ (Bool : Type 0) (Bool : Type 0) (Bool : Type 0)).hom ≫
        ((Bool : Type 0) ◁ boolTrivModObj.smul) ≫ boolRegModObj.smul := fun h ↦
  boolTrivModObj_ne_boolRegModObj ((modObj_eq_iff_smul_linear boolTrivModObj boolRegModObj).mpr h)

end ActionMatchingWitnesses
end CategoryTheory

end PaperLib
