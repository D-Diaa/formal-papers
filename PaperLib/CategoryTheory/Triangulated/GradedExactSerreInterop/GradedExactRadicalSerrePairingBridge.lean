module

public import PaperLib.AlgebraicGeometry.DerivedCategory.SerreFunctor
public import Mathlib.Algebra.DualNumber
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import TauCeti.CategoryTheory.Exact.Graded.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Linear
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic

import PaperLib.CategoryTheory.Triangulated.SerreFunctor
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.Equivalence
import TauCeti.CategoryTheory.Exact.ExactStructure
import TauCeti.CategoryTheory.Exact.Functor
import TauCeti.CategoryTheory.Exact.Split
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Equivalence
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Mul
import TauCeti.CategoryTheory.Preadditive.Radical.Functor

/-!
# Graded Exact Structures, Categorical Radical Orthogonality, and Serre Pairings

This module bridges natural-isomorphism transport of Bondal–Kapranov Serre pairings, Serre
orthogonality of two-sided morphism ideals and the categorical Jacobson radical, quotient
descent with bilateral nondegeneracy over a field, graded exact structures driven by Serre
autoequivalences, and concrete computations on dual numbers and finitely generated modules.

## Main declarations

* `serreOrthogonal`, `radicalOrthogonal`, `serrePairing_radicalOrthogonal_traceZero`
* `serrePairingQuotientLinearEquiv`, `serrePairing_quotientDescent_nondegenerate`
* `serreFunctorGradedExactSplit`, `serreFunctorGradedExactAbelian`,
  `gradedExact_splitToAbelian_refinement`
* `dualNumberSerrePairing`, `radicalOrthogonal_dualNumber_eq`
-/

public section

namespace CategoryTheory.ExactRadicalSerreInterop

open CategoryTheory CategoryTheory.Limits

universe u u₁ v₁

/-! ### Section 1: Natural-isomorphism transport and intertwining of Serre pairings -/

section SerrePairingNatIso

variable {k : Type u} [CommRing k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- Pointwise evaluation of a Serre pairing transported across a natural isomorphism. -/
theorem serrePairing_ofNatIso_equiv_apply {S₁ S₂ : C ⥤ C} (P₁ : SerrePairing k S₁)
    (e : S₁ ≅ S₂) (X Y : C) (φ : Y ⟶ S₂.obj X) (ψ : X ⟶ Y) :
    (P₁.ofNatIso e).equiv X Y φ ψ = P₁.equiv X Y (φ ≫ e.inv.app X) ψ := by
  change P₁.equiv X Y (Linear.homCongr k (Iso.refl Y) (e.symm.app X) φ) ψ = _
  simp [Linear.homCongr_apply]

/-- Trace functional of a Serre pairing transported across a natural isomorphism. -/
@[simp] theorem serrePairing_ofNatIso_trace_apply {S₁ S₂ : C ⥤ C} (P₁ : SerrePairing k S₁)
    (e : S₁ ≅ S₂) (X : C) (u : X ⟶ S₂.obj X) :
    (P₁.ofNatIso e).trace X u = P₁.trace X (u ≫ e.inv.app X) := by
  rw [SerrePairing.trace_def, serrePairing_ofNatIso_equiv_apply, Category.id_comp,
    SerrePairing.equiv_apply]

/-- Transporting a Serre pairing across the identity natural isomorphism is the identity. -/
@[simp] theorem serrePairing_ofNatIso_refl {S : C ⥤ C} (P : SerrePairing k S) :
    P.ofNatIso (Iso.refl S) = P := by
  ext X Y φ ψ; simp

/-- Transporting a Serre pairing across composite natural isomorphisms is functorial. -/
theorem serrePairing_ofNatIso_trans {S₁ S₂ S₃ : C ⥤ C} (P₁ : SerrePairing k S₁)
    (e₁ : S₁ ≅ S₂) (e₂ : S₂ ≅ S₃) :
    (P₁.ofNatIso e₁).ofNatIso e₂ = P₁.ofNatIso (e₁ ≪≫ e₂) := by
  ext X Y φ ψ; simp [Category.assoc]

/-- Postcomposition with the canonical intertwining transformation preserves the Serre trace. -/
@[simp] theorem serrePairing_trace_comp_intertwiningNatTrans {S₁ S₂ : C ⥤ C}
    (P₁ : SerrePairing k S₁) (P₂ : SerrePairing k S₂) (X : C) (u : X ⟶ S₁.obj X) :
    P₂.trace X (u ≫ (P₁.intertwiningNatTrans P₂).app X) = P₁.trace X u := by
  have h := congrArg (fun f ↦ f u)
    (P₁.equiv_comp_intertwiningNatTrans P₂ X (S₁.obj X) (𝟙 (S₁.obj X)))
  simpa only [Category.id_comp, SerrePairing.equiv_apply, Category.comp_id] using h

/-- The canonical intertwining transformation from `P₁` to `P₁.ofNatIso e` is `e.hom`. -/
@[simp] theorem serrePairing_intertwiningNatTrans_ofNatIso {S₁ S₂ : C ⥤ C}
    (P₁ : SerrePairing k S₁) (e : S₁ ≅ S₂) :
    P₁.intertwiningNatTrans (P₁.ofNatIso e) = e.hom :=
  (P₁.eq_intertwiningNatTrans (P₁.ofNatIso e) fun _ _ _ ↦
    LinearMap.ext fun _ ↦ by simp [Category.assoc]).symm

/-- Transporting `P₁` along the canonical isomorphism `P₁.uniqueIso P₂` recovers `P₂`. -/
@[simp] theorem serrePairing_ofNatIso_uniqueIso {S₁ S₂ : C ⥤ C}
    (P₁ : SerrePairing k S₁) (P₂ : SerrePairing k S₂) :
    P₁.ofNatIso (P₁.uniqueIso P₂) = P₂ := by
  ext X Y φ ψ
  rw [serrePairing_ofNatIso_equiv_apply, SerrePairing.equiv_comp_uniqueIso_inv]

end SerrePairingNatIso

/-! ### Section 2: Serre-orthogonal submodules and radical orthogonality -/

section SerreOrthogonal

variable {k : Type u} [CommRing k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- The Serre-orthogonal submodule of a two-sided morphism ideal `I` at objects `X, Y : C`,
consisting of all morphisms `φ : Y ⟶ S.obj X` annihilating `I(X, Y)` under the Serre pairing. -/
def serreOrthogonal {S : C ⥤ C} (P : SerrePairing k S) (I : TauCeti.MorphismIdeal C)
    (X Y : C) : Submodule k (Y ⟶ S.obj X) :=
  (I.homSubmodule k X Y).dualAnnihilator.comap (P.equiv X Y).toLinearMap

/-- Definitional expansion of `serreOrthogonal` as a pullback of the dual annihilator. -/
theorem serreOrthogonal_def {S : C ⥤ C} (P : SerrePairing k S) (I : TauCeti.MorphismIdeal C)
    (X Y : C) :
    serreOrthogonal P I X Y =
      (I.homSubmodule k X Y).dualAnnihilator.comap (P.equiv X Y).toLinearMap := (rfl)

/-- Membership in `serreOrthogonal P I X Y` is characterized by Serre trace vanishing on `I`. -/
theorem mem_serreOrthogonal_iff {S : C ⥤ C} (P : SerrePairing k S)
    (I : TauCeti.MorphismIdeal C) {X Y : C} {φ : Y ⟶ S.obj X} :
    φ ∈ serreOrthogonal P I X Y ↔
      ∀ ψ : X ⟶ Y, ψ ∈ I.hom X Y → P.trace X (ψ ≫ φ) = 0 := by
  rw [serreOrthogonal_def, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  simp only [LinearEquiv.coe_coe, SerrePairing.equiv_apply,
    TauCeti.MorphismIdeal.mem_homSubmodule]

/-- Serre orthogonality is order-reversing in the morphism ideal. -/
theorem serreOrthogonal_anti {S : C ⥤ C} (P : SerrePairing k S)
    {I J : TauCeti.MorphismIdeal C} (hIJ : I ≤ J) (X Y : C) :
    serreOrthogonal P J X Y ≤ serreOrthogonal P I X Y := fun _ hφ ↦
  (mem_serreOrthogonal_iff P I).mpr fun ψ hψ ↦
    (mem_serreOrthogonal_iff P J).mp hφ ψ (TauCeti.MorphismIdeal.le_def.mp hIJ ψ hψ)

/-- The Serre orthogonal of the zero ideal is the full Hom-module. -/
@[simp] theorem serreOrthogonal_bot {S : C ⥤ C} (P : SerrePairing k S) (X Y : C) :
    serreOrthogonal P ⊥ X Y = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ (mem_serreOrthogonal_iff P ⊥).mpr fun ψ hψ ↦ by
    rw [TauCeti.MorphismIdeal.mem_bot] at hψ; simp [hψ]

/-- The Serre orthogonal of the total ideal is the zero submodule. -/
@[simp] theorem serreOrthogonal_top {S : C ⥤ C} (P : SerrePairing k S) (X Y : C) :
    serreOrthogonal P ⊤ X Y = ⊥ :=
  eq_bot_iff.mpr fun _ hφ ↦ P.eq_zero_of_forall_trace_comp_left fun ψ ↦
    (mem_serreOrthogonal_iff P ⊤).mp hφ ψ (TauCeti.MorphismIdeal.mem_top ψ)

/-- Left precomposition preserves Serre-orthogonal submodules. -/
theorem serreOrthogonal_comp_left {S : C ⥤ C} (P : SerrePairing k S)
    (I : TauCeti.MorphismIdeal C) {X Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) {φ : Y₂ ⟶ S.obj X}
    (hφ : φ ∈ serreOrthogonal P I X Y₂) :
    g ≫ φ ∈ serreOrthogonal P I X Y₁ :=
  (mem_serreOrthogonal_iff P I).mpr fun ψ hψ ↦ by
    rw [← Category.assoc]
    exact (mem_serreOrthogonal_iff P I).mp hφ (ψ ≫ g) (I.comp_mem_right g hψ)

/-- Right postcomposition with `S.map f` preserves Serre-orthogonal submodules. -/
theorem serreOrthogonal_comp_map_right {S : C ⥤ C} (P : SerrePairing k S)
    (I : TauCeti.MorphismIdeal C) {X₁ X₂ Y : C} (f : X₁ ⟶ X₂) {φ : Y ⟶ S.obj X₁}
    (hφ : φ ∈ serreOrthogonal P I X₁ Y) :
    φ ≫ S.map f ∈ serreOrthogonal P I X₂ Y :=
  (mem_serreOrthogonal_iff P I).mpr fun ψ hψ ↦ by
    rw [← Category.assoc, P.trace_map_comm f (ψ ≫ φ), ← Category.assoc]
    exact (mem_serreOrthogonal_iff P I).mp hφ (f ≫ ψ) (I.comp_mem_left f hψ)

/-- Transport of Serre-orthogonal membership along `SerrePairing.ofNatIso`. -/
theorem serreOrthogonal_ofNatIso_iff {S₁ S₂ : C ⥤ C} (P₁ : SerrePairing k S₁)
    (e : S₁ ≅ S₂) (I : TauCeti.MorphismIdeal C) {X Y : C} (φ : Y ⟶ S₂.obj X) :
    φ ∈ serreOrthogonal (P₁.ofNatIso e) I X Y ↔
      φ ≫ e.inv.app X ∈ serreOrthogonal P₁ I X Y := by
  simp only [mem_serreOrthogonal_iff, serrePairing_ofNatIso_trace_apply, Category.assoc]

/-- Transport of Serre-orthogonal membership along `SerrePairing.intertwiningNatTrans`. -/
theorem serreOrthogonal_intertwining_iff {S₁ S₂ : C ⥤ C} (P₁ : SerrePairing k S₁)
    (P₂ : SerrePairing k S₂) (I : TauCeti.MorphismIdeal C) {X Y : C} (φ : Y ⟶ S₁.obj X) :
    φ ≫ (P₁.intertwiningNatTrans P₂).app X ∈ serreOrthogonal P₂ I X Y ↔
      φ ∈ serreOrthogonal P₁ I X Y := by
  simp only [mem_serreOrthogonal_iff, ← Category.assoc,
    serrePairing_trace_comp_intertwiningNatTrans]

/-- Canonical `k`-linear isomorphism of Serre-orthogonal submodules induced by `ofNatIso`. -/
def serreOrthogonalCongrOfNatIso {S₁ S₂ : C ⥤ C} (P₁ : SerrePairing k S₁)
    (e : S₁ ≅ S₂) (I : TauCeti.MorphismIdeal C) (X Y : C) :
    serreOrthogonal P₁ I X Y ≃ₗ[k] serreOrthogonal (P₁.ofNatIso e) I X Y where
  toFun φ := ⟨φ.1 ≫ e.hom.app X,
    (serreOrthogonal_ofNatIso_iff P₁ e I _).mpr (by simp [φ.2])⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun φ := ⟨φ.1 ≫ e.inv.app X, (serreOrthogonal_ofNatIso_iff P₁ e I φ.1).mp φ.2⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

/-- Forward evaluation of `serreOrthogonalCongrOfNatIso`. -/
@[simp] theorem serreOrthogonalCongrOfNatIso_apply_coe {S₁ S₂ : C ⥤ C} (P₁ : SerrePairing k S₁)
    (e : S₁ ≅ S₂) (I : TauCeti.MorphismIdeal C) (X Y : C) (φ : serreOrthogonal P₁ I X Y) :
    (serreOrthogonalCongrOfNatIso P₁ e I X Y φ : Y ⟶ S₂.obj X) = φ.1 ≫ e.hom.app X := (rfl)

/-- Inverse evaluation of `serreOrthogonalCongrOfNatIso`. -/
@[simp] theorem serreOrthogonalCongrOfNatIso_symm_apply_coe {S₁ S₂ : C ⥤ C} (P₁ : SerrePairing k S₁)
    (e : S₁ ≅ S₂) (I : TauCeti.MorphismIdeal C) (X Y : C)
    (φ : serreOrthogonal (P₁.ofNatIso e) I X Y) :
    ((serreOrthogonalCongrOfNatIso P₁ e I X Y).symm φ : Y ⟶ S₁.obj X) =
      φ.1 ≫ e.inv.app X := (rfl)

/-- Canonical `k`-linear isomorphism of Serre-orthogonal submodules induced by the canonical
intertwining transformation between two Serre pairings. -/
def serreOrthogonalCongrIntertwining {S₁ S₂ : C ⥤ C} (P₁ : SerrePairing k S₁)
    (P₂ : SerrePairing k S₂) (I : TauCeti.MorphismIdeal C) (X Y : C) :
    serreOrthogonal P₁ I X Y ≃ₗ[k] serreOrthogonal P₂ I X Y where
  toFun φ := ⟨φ.1 ≫ (P₁.intertwiningNatTrans P₂).app X,
    (serreOrthogonal_intertwining_iff P₁ P₂ I φ.1).mpr φ.2⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun φ := ⟨φ.1 ≫ (P₂.intertwiningNatTrans P₁).app X,
    (serreOrthogonal_intertwining_iff P₂ P₁ I φ.1).mpr φ.2⟩
  left_inv _ := by
    ext; dsimp
    rw [Category.assoc, ← NatTrans.comp_app, SerrePairing.intertwiningNatTrans_comp,
      SerrePairing.intertwiningNatTrans_self, NatTrans.id_app, Category.comp_id]
  right_inv _ := by
    ext; dsimp
    rw [Category.assoc, ← NatTrans.comp_app, SerrePairing.intertwiningNatTrans_comp,
      SerrePairing.intertwiningNatTrans_self, NatTrans.id_app, Category.comp_id]

/-- Forward evaluation of `serreOrthogonalCongrIntertwining`. -/
@[simp] theorem serreOrthogonalCongrIntertwining_apply_coe {S₁ S₂ : C ⥤ C} (P₁ : SerrePairing k S₁)
    (P₂ : SerrePairing k S₂) (I : TauCeti.MorphismIdeal C) (X Y : C)
    (φ : serreOrthogonal P₁ I X Y) :
    (serreOrthogonalCongrIntertwining P₁ P₂ I X Y φ : Y ⟶ S₂.obj X) =
      φ.1 ≫ (P₁.intertwiningNatTrans P₂).app X := (rfl)

/-- Inverse evaluation of `serreOrthogonalCongrIntertwining`. -/
@[simp] theorem serreOrthogonalCongrIntertwining_symm_apply_coe {S₁ S₂ : C ⥤ C}
    (P₁ : SerrePairing k S₁) (P₂ : SerrePairing k S₂) (I : TauCeti.MorphismIdeal C)
    (X Y : C) (φ : serreOrthogonal P₂ I X Y) :
    ((serreOrthogonalCongrIntertwining P₁ P₂ I X Y).symm φ : Y ⟶ S₁.obj X) =
      φ.1 ≫ (P₂.intertwiningNatTrans P₁).app X := (rfl)

/-- The radical-orthogonal submodule `(rad_C(X, Y))^\perp_P \subseteq \mathrm{Hom}_C(Y, S(X))`
associated to a Serre pairing `P`. -/
abbrev radicalOrthogonal {S : C ⥤ C} (P : SerrePairing k S) (X Y : C) :
    Submodule k (Y ⟶ S.obj X) :=
  serreOrthogonal P (TauCeti.jacobsonRadicalIdeal C) X Y

/-- Definitional expansion of `radicalOrthogonal`. -/
theorem radicalOrthogonal_def {S : C ⥤ C} (P : SerrePairing k S) (X Y : C) :
    radicalOrthogonal P X Y = serreOrthogonal P (TauCeti.jacobsonRadicalIdeal C) X Y := rfl

/-- Membership in `radicalOrthogonal P X Y` is trace vanishing against all radical morphisms. -/
theorem mem_radicalOrthogonal_iff {S : C ⥤ C} (P : SerrePairing k S) {X Y : C}
    {φ : Y ⟶ S.obj X} :
    φ ∈ radicalOrthogonal P X Y ↔
      ∀ ψ : X ⟶ Y, ψ ∈ TauCeti.jacobsonRadical X Y → P.trace X (ψ ≫ φ) = 0 := by
  simpa only [TauCeti.jacobsonRadicalIdeal_hom] using
    (mem_serreOrthogonal_iff P (TauCeti.jacobsonRadicalIdeal C) (φ := φ))

/-- **Radical orthogonality trace vanishing**: pairing any radical morphism `ψ ∈ rad(X, Y)` with
any radical-orthogonal morphism `φ ∈ (rad(X, Y))^\perp_P` gives trace zero. -/
theorem serrePairing_radicalOrthogonal_traceZero {S : C ⥤ C} (P : SerrePairing k S)
    {X Y : C} {ψ : X ⟶ Y} {φ : Y ⟶ S.obj X}
    (hψ : ψ ∈ TauCeti.jacobsonRadical X Y) (hφ : φ ∈ radicalOrthogonal P X Y) :
    P.trace X (ψ ≫ φ) = 0 :=
  (mem_radicalOrthogonal_iff P).mp hφ ψ hψ

/-- Bilateral composition stability of radical-orthogonal trace vanishing. -/
theorem serrePairing_radicalOrthogonal_traceZero_comp {S : C ⥤ C} (P : SerrePairing k S)
    {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) {ψ : X₂ ⟶ Y₁} {φ : Y₂ ⟶ S.obj X₁}
    (hψ : ψ ∈ TauCeti.jacobsonRadical X₂ Y₁) (hφ : φ ∈ radicalOrthogonal P X₁ Y₂) :
    P.trace X₂ (ψ ≫ g ≫ φ ≫ S.map f) = 0 :=
  serrePairing_radicalOrthogonal_traceZero P hψ
    (serreOrthogonal_comp_left P (TauCeti.jacobsonRadicalIdeal C) g
      (serreOrthogonal_comp_map_right P (TauCeti.jacobsonRadicalIdeal C) f hφ))

/-- When the categorical Jacobson radical has square zero (`rad^2 = ⊥`), the radical submodule
`rad(Y, S(X))` is contained in `radicalOrthogonal P X Y`. -/
theorem jacobsonRadicalSubmodule_le_radicalOrthogonal_of_sq_eq_bot {S : C ⥤ C}
    (P : SerrePairing k S) (hsq : TauCeti.jacobsonRadicalIdeal C ^ 2 = ⊥) (X Y : C) :
    TauCeti.jacobsonRadicalSubmodule k Y (S.obj X) ≤ radicalOrthogonal P X Y := by
  intro φ hφ
  rw [mem_radicalOrthogonal_iff]
  intro ψ hψ
  have hcomp : ψ ≫ φ ∈ (TauCeti.jacobsonRadicalIdeal C ^ 2).hom X (S.obj X) := by
    rw [TauCeti.jacobsonRadicalIdeal_sq_hom]
    exact TauCeti.comp_mem_jacobsonRadicalSq hψ (TauCeti.mem_jacobsonRadicalSubmodule.mp hφ)
  rw [hsq, TauCeti.MorphismIdeal.mem_bot] at hcomp
  rw [hcomp, map_zero]

/-- Under `rad^2 = ⊥`, the Serre trace vanishes on every composite of two radical morphisms. -/
theorem serrePairing_trace_comp_eq_zero_of_sq_eq_bot {S : C ⥤ C} (P : SerrePairing k S)
    (hsq : TauCeti.jacobsonRadicalIdeal C ^ 2 = ⊥) {X Y : C}
    {ψ : X ⟶ Y} {φ : Y ⟶ S.obj X}
    (hψ : ψ ∈ TauCeti.jacobsonRadical X Y) (hφ : φ ∈ TauCeti.jacobsonRadical Y (S.obj X)) :
    P.trace X (ψ ≫ φ) = 0 :=
  serrePairing_radicalOrthogonal_traceZero P hψ
    (jacobsonRadicalSubmodule_le_radicalOrthogonal_of_sq_eq_bot P hsq X Y
      (TauCeti.mem_jacobsonRadicalSubmodule.mpr hφ))

end SerreOrthogonal

section SerreOrthogonalField

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- Over a field `k`, nondegeneracy of a Serre pairing kills every two-sided morphism ideal on
which the Serre trace vanishes identically. -/
theorem morphismIdeal_eq_bot_of_trace_eq_zero {S : C ⥤ C} (P : SerrePairing k S)
    (I : TauCeti.MorphismIdeal C)
    (h : ∀ (X : C) (u : X ⟶ S.obj X), u ∈ I.hom X (S.obj X) → P.trace X u = 0) :
    I = ⊥ := by
  refine TauCeti.MorphismIdeal.ext fun X Y ψ ↦ ⟨fun hψ ↦ ?_, fun hψ ↦ ?_⟩
  · rw [TauCeti.MorphismIdeal.mem_bot]
    exact P.eq_zero_of_forall_trace_comp_right fun φ ↦ h X (ψ ≫ φ) (I.comp_mem_right φ hψ)
  · rw [TauCeti.MorphismIdeal.mem_bot] at hψ; subst hψ; exact zero_mem _

/-- Over a field `k`, the categorical Jacobson radical vanishes if and only if the Serre trace
vanishes on all radical morphisms into `S(X)`. -/
theorem jacobsonRadicalIdeal_eq_bot_iff_trace_eq_zero {S : C ⥤ C} (P : SerrePairing k S) :
    TauCeti.jacobsonRadicalIdeal C = ⊥ ↔
      ∀ (X : C) (u : X ⟶ S.obj X),
        u ∈ TauCeti.jacobsonRadical X (S.obj X) → P.trace X u = 0 := by
  refine ⟨fun hbot X u hu ↦ ?_, fun h ↦
    morphismIdeal_eq_bot_of_trace_eq_zero P (TauCeti.jacobsonRadicalIdeal C)
      (fun X u hu ↦ h X u (by rwa [← TauCeti.jacobsonRadicalIdeal_hom]))⟩
  have hu' : u ∈ (⊥ : TauCeti.MorphismIdeal C).hom X (S.obj X) := by
    rw [← hbot, TauCeti.jacobsonRadicalIdeal_hom]; exact hu
  rw [TauCeti.MorphismIdeal.mem_bot] at hu'
  rw [hu', map_zero]

end SerreOrthogonalField

/-! ### Section 3: Quotient descent of Serre pairings and bilateral nondegeneracy -/

section QuotientDescent

variable {k : Type u} [CommRing k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- Internal identification of `serreOrthogonal P I X Y` with the dual annihilator of
`I.homSubmodule k X Y`. -/
private def serreOrthogonalEquivDualAnnihilator {S : C ⥤ C} (P : SerrePairing k S)
    (I : TauCeti.MorphismIdeal C) (X Y : C) :
    serreOrthogonal P I X Y ≃ₗ[k] (I.homSubmodule k X Y).dualAnnihilator where
  toFun φ := ⟨P.equiv X Y φ.1, φ.2⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun ℓ := ⟨(P.equiv X Y).symm ℓ.1, by
    rw [serreOrthogonal_def, Submodule.mem_comap, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact ℓ.2⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

/-- **Quotient descent of a Serre pairing**: canonical `k`-linear isomorphism between
`serreOrthogonal P I X Y` and the dual of the Hom-space in the quotient category `C / I`. -/
noncomputable def serrePairingQuotientLinearEquiv {S : C ⥤ C} (P : SerrePairing k S)
    (I : TauCeti.MorphismIdeal C) (X Y : C) :
    serreOrthogonal P I X Y ≃ₗ[k]
      Module.Dual k (I.quotientFunctor.obj X ⟶ I.quotientFunctor.obj Y) :=
  ((serreOrthogonalEquivDualAnnihilator P I X Y).trans
    (Submodule.dualQuotEquivDualAnnihilator (I.homSubmodule k X Y)).symm).trans
    (LinearEquiv.dualMap (I.homLinearEquiv k X Y).symm)

/-- On quotient classes `I.quotientFunctor.map ψ`, the descended Serre pairing evaluates as
`P.trace X (ψ ≫ φ)`. -/
@[simp] theorem serrePairingQuotientLinearEquiv_apply_map {S : C ⥤ C} (P : SerrePairing k S)
    (I : TauCeti.MorphismIdeal C) {X Y : C} (φ : serreOrthogonal P I X Y) (ψ : X ⟶ Y) :
    serrePairingQuotientLinearEquiv P I X Y φ (I.quotientFunctor.map ψ) =
      P.trace X (ψ ≫ φ.1) := by
  change (Submodule.dualQuotEquivDualAnnihilator (I.homSubmodule k X Y)).symm
      ⟨P.equiv X Y φ.1, φ.2⟩
      ((I.homLinearEquiv k X Y).symm (I.quotientFunctor.map ψ)) =
    P.trace X (ψ ≫ φ.1)
  rw [I.homLinearEquiv_symm_quotientFunctor_map k ψ,
    Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
  exact P.equiv_apply X Y φ.1 ψ

/-- Explicit inverse formula for `serrePairingQuotientLinearEquiv`. -/
theorem serrePairingQuotientLinearEquiv_symm_coe {S : C ⥤ C} (P : SerrePairing k S)
    (I : TauCeti.MorphismIdeal C) {X Y : C}
    (ℓ : Module.Dual k (I.quotientFunctor.obj X ⟶ I.quotientFunctor.obj Y)) :
    ((serrePairingQuotientLinearEquiv P I X Y).symm ℓ : Y ⟶ S.obj X) =
      (P.equiv X Y).symm (ℓ.comp (I.quotientFunctor.mapLinearMap k)) := by
  apply (P.equiv X Y).injective
  ext ψ
  rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
  have hmap : I.quotientFunctor.mapLinearMap k ψ = I.quotientFunctor.map ψ := rfl
  rw [hmap, SerrePairing.equiv_apply]
  have h := congrArg (fun f ↦ f (I.quotientFunctor.map ψ))
    ((serrePairingQuotientLinearEquiv P I X Y).apply_symm_apply ℓ)
  rwa [serrePairingQuotientLinearEquiv_apply_map] at h

/-- Every morphism in `I.Quotient` lies in the image of `I.quotientFunctor.map`. -/
private theorem exists_quotientFunctor_map (I : TauCeti.MorphismIdeal C) {X Y : C}
    (u : I.quotientFunctor.obj X ⟶ I.quotientFunctor.obj Y) :
    ∃ ψ : X ⟶ Y, I.quotientFunctor.map ψ = u := by
  obtain ⟨ψ, hψ⟩ := QuotientAddGroup.mk_surjective ((I.homAddEquiv X Y).symm u)
  refine ⟨ψ, ?_⟩
  rw [← I.homAddEquiv_mk ψ, hψ, AddEquiv.apply_symm_apply]

/-- Naturality of the descended Serre pairing in the first object variable `X`. -/
theorem serrePairingQuotientLinearEquiv_naturality_left {S : C ⥤ C} (P : SerrePairing k S)
    (I : TauCeti.MorphismIdeal C) {X₁ X₂ Y : C} (f : X₁ ⟶ X₂)
    (φ : serreOrthogonal P I X₁ Y)
    (u : I.quotientFunctor.obj X₂ ⟶ I.quotientFunctor.obj Y) :
    serrePairingQuotientLinearEquiv P I X₂ Y
      ⟨φ.1 ≫ S.map f, serreOrthogonal_comp_map_right P I f φ.2⟩ u =
      serrePairingQuotientLinearEquiv P I X₁ Y φ (I.quotientFunctor.map f ≫ u) := by
  obtain ⟨ψ, rfl⟩ := exists_quotientFunctor_map I u
  rw [← I.quotientFunctor.map_comp, serrePairingQuotientLinearEquiv_apply_map,
    serrePairingQuotientLinearEquiv_apply_map, ← Category.assoc,
    P.trace_map_comm f (ψ ≫ φ.1), Category.assoc]

/-- Naturality of the descended Serre pairing in the second object variable `Y`. -/
theorem serrePairingQuotientLinearEquiv_naturality_right {S : C ⥤ C} (P : SerrePairing k S)
    (I : TauCeti.MorphismIdeal C) {X Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂)
    (φ : serreOrthogonal P I X Y₂)
    (u : I.quotientFunctor.obj X ⟶ I.quotientFunctor.obj Y₁) :
    serrePairingQuotientLinearEquiv P I X Y₁
      ⟨g ≫ φ.1, serreOrthogonal_comp_left P I g φ.2⟩ u =
      serrePairingQuotientLinearEquiv P I X Y₂ φ (u ≫ I.quotientFunctor.map g) := by
  obtain ⟨ψ, rfl⟩ := exists_quotientFunctor_map I u
  rw [← I.quotientFunctor.map_comp, serrePairingQuotientLinearEquiv_apply_map,
    serrePairingQuotientLinearEquiv_apply_map, Category.assoc]

end QuotientDescent

section QuotientDescentField

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- **Bilateral nondegeneracy of the quotient-descended Serre pairing**: over a field `k`, for
every two-sided morphism ideal `I` and objects `X, Y : C`, the pairing between
`serreOrthogonal P I X Y` and `Hom_{C/I}(X, Y)` has trivial left and right kernels. -/
theorem serrePairing_quotientDescent_nondegenerate {S : C ⥤ C} (P : SerrePairing k S)
    (I : TauCeti.MorphismIdeal C) (X Y : C) :
    (∀ φ : serreOrthogonal P I X Y,
      (∀ u : I.quotientFunctor.obj X ⟶ I.quotientFunctor.obj Y,
        serrePairingQuotientLinearEquiv P I X Y φ u = 0) → φ = 0) ∧
    (∀ u : I.quotientFunctor.obj X ⟶ I.quotientFunctor.obj Y,
      (∀ φ : serreOrthogonal P I X Y,
        serrePairingQuotientLinearEquiv P I X Y φ u = 0) → u = 0) := by
  refine ⟨fun φ hφ ↦ ?_, fun u hu ↦ ?_⟩
  · exact (serrePairingQuotientLinearEquiv P I X Y).map_eq_zero_iff.mp (LinearMap.ext hφ)
  · refine (Module.forall_dual_apply_eq_zero_iff k u).mp fun ℓ ↦ ?_
    have h := hu ((serrePairingQuotientLinearEquiv P I X Y).symm ℓ)
    simpa only [LinearEquiv.apply_symm_apply] using h

/-- Bilateral nondegeneracy of the Serre pairing descended to the radical quotient `C / rad_C`. -/
theorem serrePairing_radicalQuotientDescent_nondegenerate {S : C ⥤ C}
    (P : SerrePairing k S) (X Y : C) :
    (∀ φ : radicalOrthogonal P X Y,
      (∀ u : (TauCeti.jacobsonRadicalIdeal C).quotientFunctor.obj X ⟶
            (TauCeti.jacobsonRadicalIdeal C).quotientFunctor.obj Y,
        serrePairingQuotientLinearEquiv P (TauCeti.jacobsonRadicalIdeal C) X Y φ u = 0) →
      φ = 0) ∧
    (∀ u : (TauCeti.jacobsonRadicalIdeal C).quotientFunctor.obj X ⟶
          (TauCeti.jacobsonRadicalIdeal C).quotientFunctor.obj Y,
      (∀ φ : radicalOrthogonal P X Y,
        serrePairingQuotientLinearEquiv P (TauCeti.jacobsonRadicalIdeal C) X Y φ u = 0) →
      u = 0) :=
  serrePairing_quotientDescent_nondegenerate P (TauCeti.jacobsonRadicalIdeal C) X Y

end QuotientDescentField

/-! ### Section 4: Graded exact structures and Serre autoequivalences -/

section GradedExactSerre

section PreadditiveRadical
variable {k : Type u} [CommRing k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- Every Serre autoequivalence preserves and reflects categorical Jacobson radical membership. -/
theorem serreFunctor_map_mem_jacobsonRadical_iff (S : SerreFunctor k C) {X Y : C} (f : X ⟶ Y) :
    S.functor.map f ∈ TauCeti.jacobsonRadical (S.functor.obj X) (S.functor.obj Y) ↔
      f ∈ TauCeti.jacobsonRadical X Y :=
  S.functor.map_mem_jacobsonRadical_iff f

/-- The categorical Jacobson radical ideal is invariant under pullback along a Serre functor. -/
theorem serreFunctor_jacobsonRadicalIdeal_comap (S : SerreFunctor k C) :
    (TauCeti.jacobsonRadicalIdeal C).comap S.functor = TauCeti.jacobsonRadicalIdeal C :=
  S.functor.jacobsonRadicalIdeal_comap

/-- Every power of the Jacobson radical ideal is invariant under pullback along a Serre functor. -/
theorem serreFunctor_jacobsonRadicalIdeal_pow_comap (S : SerreFunctor k C) (n : ℕ) :
    (TauCeti.jacobsonRadicalIdeal C ^ n).comap S.functor = TauCeti.jacobsonRadicalIdeal C ^ n :=
  S.toEquivalence.jacobsonRadicalIdeal_pow_comap n

/-- Every Serre autoequivalence preserves and reflects membership in the radical square. -/
theorem serreFunctor_map_mem_jacobsonRadicalSq_iff (S : SerreFunctor k C) {X Y : C} (f : X ⟶ Y) :
    S.functor.map f ∈ TauCeti.jacobsonRadicalSq (S.functor.obj X) (S.functor.obj Y) ↔
      f ∈ TauCeti.jacobsonRadicalSq X Y := by
  have hmem : f ∈ ((TauCeti.jacobsonRadicalIdeal C ^ 2).comap S.functor).hom X Y ↔
      f ∈ (TauCeti.jacobsonRadicalIdeal C ^ 2).hom X Y := by
    rw [serreFunctor_jacobsonRadicalIdeal_pow_comap S 2]
  simpa only [TauCeti.MorphismIdeal.mem_comap_hom, TauCeti.jacobsonRadicalIdeal_sq_hom] using hmem
end PreadditiveRadical

section AdditiveExact
variable {k : Type u} [CommRing k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
/-- Any endofunctor admitting a Serre pairing is conflation-exact for the split exact structure. -/
theorem serrePairing_isConflationExact_split [Linear k C] {S : C ⥤ C} (P : SerrePairing k S) :
    have := P.additive
    (TauCeti.ExactStructure.split C).IsConflationExact (TauCeti.ExactStructure.split C) S := by
  have := P.additive
  exact TauCeti.ExactStructure.isConflationExact_split S

/-- A short complex is a split conflation if and only if its image under a Serre functor is. -/
theorem serreFunctor_conflation_split_iff [Linear k C] (S : SerreFunctor k C)
    (T : ShortComplex C) :
    (TauCeti.ExactStructure.split C).Conflation (T.map S.functor) ↔
      (TauCeti.ExactStructure.split C).Conflation T := by
  simpa only [TauCeti.GradedExactStructure.split_toExactStructure,
    TauCeti.GradedExactStructure.split_shift] using
    (TauCeti.GradedExactStructure.split C S.toEquivalence).conflation_shift_iff T

/-- Graded exact structure from an exact structure preserved and reflected by a Serre functor. -/
def serreFunctorGradedExactOfReflects [Linear k C] (E : TauCeti.ExactStructure C)
    (S : SerreFunctor k C) (he : E.IsConflationExact E S.functor)
    (hr : E.ReflectsConflations E S.functor) : TauCeti.GradedExactStructure C :=
  TauCeti.GradedExactStructure.ofReflects E S.toEquivalence he hr

/-- The underlying exact structure of `serreFunctorGradedExactOfReflects` is `E`. -/
@[simp] theorem serreFunctorGradedExactOfReflects_toExactStructure [Linear k C]
    (E : TauCeti.ExactStructure C) (S : SerreFunctor k C)
    (he : E.IsConflationExact E S.functor) (hr : E.ReflectsConflations E S.functor) :
    (serreFunctorGradedExactOfReflects E S he hr).toExactStructure = E :=
  TauCeti.GradedExactStructure.ofReflects_toExactStructure E S.toEquivalence he hr

/-- The grading shift of `serreFunctorGradedExactOfReflects` is `S.toEquivalence`. -/
@[simp] theorem serreFunctorGradedExactOfReflects_shift [Linear k C] (E : TauCeti.ExactStructure C)
    (S : SerreFunctor k C) (he : E.IsConflationExact E S.functor)
    (hr : E.ReflectsConflations E S.functor) :
    (serreFunctorGradedExactOfReflects E S he hr).shift = S.toEquivalence :=
  TauCeti.GradedExactStructure.ofReflects_shift E S.toEquivalence he hr

/-- The split exact structure graded by a Serre autoequivalence. -/
noncomputable def serreFunctorGradedExactSplit [Linear k C] (S : SerreFunctor k C) :
    TauCeti.GradedExactStructure C :=
  TauCeti.GradedExactStructure.split C S.toEquivalence

/-- The underlying exact structure of `serreFunctorGradedExactSplit` is the split one. -/
@[simp] theorem serreFunctorGradedExactSplit_toExactStructure [Linear k C] (S : SerreFunctor k C) :
    (serreFunctorGradedExactSplit S).toExactStructure = TauCeti.ExactStructure.split C :=
  TauCeti.GradedExactStructure.split_toExactStructure S.toEquivalence

/-- The grading shift of `serreFunctorGradedExactSplit` is `S.toEquivalence`. -/
@[simp] theorem serreFunctorGradedExactSplit_shift [Linear k C] (S : SerreFunctor k C) :
    (serreFunctorGradedExactSplit S).shift = S.toEquivalence :=
  TauCeti.GradedExactStructure.split_shift S.toEquivalence

/-- Canonical graded exact equivalence between the split graded exact structures induced by two
Serre functors `S₁` and `S₂`, constructed from `S₁.uniqueIso S₂`. -/
noncomputable def serreFunctorGradedExactSplitEquiv [Linear k C]
    (S₁ S₂ : SerreFunctor k C) :
    TauCeti.GradedExactEquiv (serreFunctorGradedExactSplit S₁)
      (serreFunctorGradedExactSplit S₂) where
  equiv := Equivalence.refl
  functor_additive := inferInstanceAs (𝟭 C).Additive
  isConflationExact := by
    rw [serreFunctorGradedExactSplit_toExactStructure,
      serreFunctorGradedExactSplit_toExactStructure]
    exact TauCeti.ExactStructure.IsConflationExact.id
  inverse_isConflationExact := by
    rw [serreFunctorGradedExactSplit_toExactStructure,
      serreFunctorGradedExactSplit_toExactStructure]
    exact TauCeti.ExactStructure.IsConflationExact.id
  commShift :=
    Functor.rightUnitor _ ≪≫
      eqToIso (congrArg Equivalence.functor (serreFunctorGradedExactSplit_shift S₁)) ≪≫
      S₁.uniqueIso S₂ ≪≫
      eqToIso (congrArg Equivalence.functor (serreFunctorGradedExactSplit_shift S₂).symm) ≪≫
      (Functor.leftUnitor _).symm

/-- The underlying equivalence of `serreFunctorGradedExactSplitEquiv` is `Equivalence.refl`. -/
@[simp] theorem serreFunctorGradedExactSplitEquiv_equiv [Linear k C] (S₁ S₂ : SerreFunctor k C) :
    (serreFunctorGradedExactSplitEquiv S₁ S₂).equiv = Equivalence.refl := (rfl)

/-- Every graded exact structure `E` is refined by the split graded exact structure with shift
`E.shift` via the identity functor. -/
noncomputable def gradedExactSplitRefines (E : TauCeti.GradedExactStructure C) :
    TauCeti.GradedConflationExact (TauCeti.GradedExactStructure.split C E.shift) E (𝟭 C) where
  isConflationExact :=
    { map_conflation := fun {S} hS ↦ by
        rw [TauCeti.GradedExactStructure.split_toExactStructure] at hS
        simpa only [ShortComplex.map_id] using
          E.toExactStructure.conflation_of_split_conflation hS }
  commShift :=
    Functor.rightUnitor _ ≪≫
      eqToIso (congrArg Equivalence.functor
        (TauCeti.GradedExactStructure.split_shift E.shift)) ≪≫
      (Functor.leftUnitor _).symm
end AdditiveExact

section AbelianExact
variable {k : Type u} [CommRing k] {A : Type u₁} [Category.{v₁} A] [Abelian A]

/-- In an abelian `k`-linear category, a short complex is an abelian conflation iff its image
under a Serre functor is. -/
theorem serreFunctor_conflation_abelian_iff [Linear k A] (S : SerreFunctor k A)
    (T : ShortComplex A) :
    (TauCeti.ExactStructure.abelian A).Conflation (T.map S.functor) ↔
      (TauCeti.ExactStructure.abelian A).Conflation T := by
  simpa only [TauCeti.GradedExactStructure.abelian_toExactStructure,
    TauCeti.GradedExactStructure.abelian_shift] using
    (TauCeti.GradedExactStructure.abelian A S.toEquivalence).conflation_shift_iff T

/-- The canonical abelian exact structure graded by a Serre autoequivalence. -/
noncomputable def serreFunctorGradedExactAbelian [Linear k A] (S : SerreFunctor k A) :
    TauCeti.GradedExactStructure A :=
  TauCeti.GradedExactStructure.abelian A S.toEquivalence

/-- The underlying exact structure of `serreFunctorGradedExactAbelian` is the abelian one. -/
@[simp] theorem serreFunctorGradedExactAbelian_toExactStructure [Linear k A]
    (S : SerreFunctor k A) :
    (serreFunctorGradedExactAbelian S).toExactStructure = TauCeti.ExactStructure.abelian A :=
  TauCeti.GradedExactStructure.abelian_toExactStructure S.toEquivalence

/-- The grading shift of `serreFunctorGradedExactAbelian` is `S.toEquivalence`. -/
@[simp] theorem serreFunctorGradedExactAbelian_shift [Linear k A] (S : SerreFunctor k A) :
    (serreFunctorGradedExactAbelian S).shift = S.toEquivalence :=
  TauCeti.GradedExactStructure.abelian_shift S.toEquivalence

/-- **Split-to-abelian graded exact refinement**: on any abelian category `A` equipped with an
additive autoequivalence `e`, the identity functor is canonically graded conflation-exact from
the split graded exact structure to the canonical abelian graded exact structure. -/
@[nolint defsWithUnderscore]
noncomputable def gradedExact_splitToAbelian_refinement (e : A ≌ A) [e.functor.Additive] :
    TauCeti.GradedConflationExact (TauCeti.GradedExactStructure.split A e)
      (TauCeti.GradedExactStructure.abelian A e) (𝟭 A) where
  isConflationExact :=
    { map_conflation := fun {S} hS ↦ by
        rw [TauCeti.GradedExactStructure.split_toExactStructure] at hS
        rw [TauCeti.GradedExactStructure.abelian_toExactStructure]
        simpa only [ShortComplex.map_id] using
          (TauCeti.ExactStructure.abelian A).conflation_of_split_conflation hS }
  commShift :=
    Functor.rightUnitor _ ≪≫
      eqToIso (congrArg Equivalence.functor (TauCeti.GradedExactStructure.split_shift e)) ≪≫
      eqToIso (congrArg Equivalence.functor
        (TauCeti.GradedExactStructure.abelian_shift e).symm) ≪≫
      (Functor.leftUnitor _).symm

/-- Pointwise component formula for the shift-commutation isomorphism of
`gradedExact_splitToAbelian_refinement`. -/
@[simp] theorem gradedExact_splitToAbelian_refinement_commShift_hom_app (e : A ≌ A)
    [e.functor.Additive] (X : A) :
    (gradedExact_splitToAbelian_refinement e).commShift.hom.app X =
      eqToHom (by
        simp [TauCeti.GradedExactStructure.split_shift,
          TauCeti.GradedExactStructure.abelian_shift]) := by
  dsimp [gradedExact_splitToAbelian_refinement]
  simp

/-- Every split conflation in an abelian category is an abelian conflation, witnessed via
`gradedExact_splitToAbelian_refinement`. -/
theorem gradedExact_splitToAbelian_conflation (e : A ≌ A) [e.functor.Additive]
    {S : ShortComplex A} (hS : (TauCeti.ExactStructure.split A).Conflation S) :
    (TauCeti.ExactStructure.abelian A).Conflation S := by
  have h := (gradedExact_splitToAbelian_refinement e).isConflationExact.map_conflation
    (by rwa [TauCeti.GradedExactStructure.split_toExactStructure])
  rw [TauCeti.GradedExactStructure.abelian_toExactStructure] at h
  simpa only [ShortComplex.map_id] using h

/-- Specialization of `gradedExact_splitToAbelian_refinement` to a Serre autoequivalence. -/
noncomputable def serreFunctorGradedExactSplitToAbelianRefinement [Linear k A]
    (S : SerreFunctor k A) :
    TauCeti.GradedConflationExact (serreFunctorGradedExactSplit S)
      (serreFunctorGradedExactAbelian S) (𝟭 A) :=
  gradedExact_splitToAbelian_refinement S.toEquivalence
end AbelianExact

end GradedExactSerre

/-! ### Section 5: Concrete examples (`SingleObj (DualNumber k)` and `FGModuleCat ℚ`) -/

section DualNumberExample

/-- Explicit `k`-linear category structure on `SingleObj (DualNumber k)`. Declared as a plain
definition rather than a global instance to avoid orphan instances on Mathlib types. -/
@[instance_reducible]
def dualNumberSingleObjLinear (k : Type u) [CommRing k] :
    Linear k (SingleObj (DualNumber k)) where
  homModule _ _ := inferInstanceAs (Module k (DualNumber k))
  smul_comp _ _ _ r f g := by
    let f' : DualNumber k := f
    let g' : DualNumber k := g
    change g' * (r • f') = r • (g' * f')
    exact mul_smul_comm r g' f'
  comp_smul _ _ _ f r g := by
    let f' : DualNumber k := f
    let g' : DualNumber k := g
    change (r • g') * f' = r • (g' * f')
    exact smul_mul_assoc r g' f'

/-- The Frobenius duality linear isomorphism `DualNumber k ≃ₗ[k] Module.Dual k (DualNumber k)`
induced by the linear trace functional `(a + bε) ↦ b`. -/
def dualNumberFrobeniusEquiv (k : Type u) [CommRing k] :
    DualNumber k ≃ₗ[k] Module.Dual k (DualNumber k) where
  toFun φ :=
    { toFun := fun ψ ↦ (ψ * φ).snd
      map_add' := fun _ _ ↦ by simp [add_mul]
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, smul_mul_assoc, TrivSqZeroExt.snd_smul] }
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' r φ := by
    ext ψ
    change (ψ * (r • φ)).snd = r • (ψ * φ).snd
    rw [mul_smul_comm, TrivSqZeroExt.snd_smul]
  invFun ℓ := TrivSqZeroExt.inl (ℓ DualNumber.eps) + TrivSqZeroExt.inr (ℓ 1)
  left_inv φ := by
    apply TrivSqZeroExt.ext
    · simp [DualNumber.fst_eps, DualNumber.snd_eps]
    · simp
  right_inv ℓ := by
    ext ψ
    have hψ : ψ = ψ.fst • (1 : DualNumber k) + ψ.snd • (DualNumber.eps : DualNumber k) := by
      apply TrivSqZeroExt.ext <;> simp [DualNumber.fst_eps, DualNumber.snd_eps]
    conv_rhs => rw [hψ]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp

/-- Evaluation formula for `dualNumberFrobeniusEquiv`. -/
@[simp] theorem dualNumberFrobeniusEquiv_apply (k : Type u) [CommRing k] (φ ψ : DualNumber k) :
    dualNumberFrobeniusEquiv k φ ψ = (ψ * φ).snd := (rfl)

/-- Inverse evaluation formula for `dualNumberFrobeniusEquiv`. -/
@[simp] theorem dualNumberFrobeniusEquiv_symm_apply (k : Type u) [CommRing k]
    (ℓ : Module.Dual k (DualNumber k)) :
    (dualNumberFrobeniusEquiv k).symm ℓ =
      TrivSqZeroExt.inl (ℓ DualNumber.eps) + TrivSqZeroExt.inr (ℓ 1) := (rfl)

/-- The Frobenius Serre pairing on `𝟭 (SingleObj (DualNumber k))` with trace functional
`(a + bε) ↦ b`. -/
def dualNumberSerrePairing (k : Type u) [CommRing k] :
    let _inst := dualNumberSingleObjLinear k
    SerrePairing k (𝟭 (SingleObj (DualNumber k))) := by
  let _inst := dualNumberSingleObjLinear k
  refine
    { equiv := fun _ _ ↦ dualNumberFrobeniusEquiv k
      naturality := fun f g φ ψ ↦ ?_ }
  let f' : DualNumber k := f
  let g' : DualNumber k := g
  let φ' : DualNumber k := φ
  let ψ' : DualNumber k := ψ
  change (ψ' * (f' * φ' * g')).snd = ((g' * ψ' * f') * φ').snd
  ring_nf

/-- The Frobenius trace of `dualNumberSerrePairing k` extracts the `ε`-coefficient. -/
theorem dualNumberSerrePairing_trace_apply (k : Type u) [CommRing k]
    (x : SingleObj.star (DualNumber k) ⟶ SingleObj.star (DualNumber k)) :
    let _inst := dualNumberSingleObjLinear k
    (dualNumberSerrePairing k).trace (SingleObj.star (DualNumber k)) x =
      (x : DualNumber k).snd := by
  let _inst := dualNumberSingleObjLinear k
  let x' : DualNumber k := x
  change (x' * (1 : DualNumber k)).snd = x'.snd
  simp

/-- The pairing evaluation of `dualNumberSerrePairing k` is `(ψ ≫ φ).snd`. -/
theorem dualNumberSerrePairing_equiv_apply (k : Type u) [CommRing k]
    (φ ψ : SingleObj.star (DualNumber k) ⟶ SingleObj.star (DualNumber k)) :
    let _inst := dualNumberSingleObjLinear k
    (dualNumberSerrePairing k).equiv (SingleObj.star (DualNumber k))
      (SingleObj.star (DualNumber k)) φ ψ = ((ψ ≫ φ : DualNumber k)).snd := by
  let _inst := dualNumberSingleObjLinear k
  let φ' : DualNumber k := φ
  let ψ' : DualNumber k := ψ
  change (ψ' * φ').snd = (φ' * ψ').snd
  rw [mul_comm]

/-- A morphism in `SingleObj (DualNumber k)` over a field `k` is an isomorphism if and only if
its scalar part is nonzero. -/
private theorem isIso_dualNumber_iff {k : Type u} [Field k]
    (h : SingleObj.star (DualNumber k) ⟶ SingleObj.star (DualNumber k)) :
    IsIso h ↔ (h : DualNumber k).fst ≠ 0 := by
  let h' : DualNumber k := h
  constructor
  · intro hi h0
    have h0' : h'.fst = 0 := h0
    let invH : DualNumber k := inv h
    have hmul : invH * h' = 1 := IsIso.hom_inv_id h
    have hfst := congrArg TrivSqZeroExt.fst hmul
    simp [h0'] at hfst
  · intro hne
    have hne' : h'.fst ≠ 0 := hne
    let invH : DualNumber k :=
      TrivSqZeroExt.inl h'.fst⁻¹ - TrivSqZeroExt.inr (h'.fst⁻¹ * h'.snd * h'.fst⁻¹)
    refine ⟨⟨invH, ?_, ?_⟩⟩
    · change invH * h' = 1
      apply TrivSqZeroExt.ext
      · simp [invH, inv_mul_cancel₀ hne']
      · simp [invH]; field_simp [hne']; ring
    · change h' * invH = 1
      apply TrivSqZeroExt.ext
      · simp [invH, mul_inv_cancel₀ hne']
      · simp [invH]; field_simp [hne']; ring

/-- Exact computation of the categorical Jacobson radical of `SingleObj (DualNumber k)` over a
field `k`: a dual number lies in the radical if and only if its constant term vanishes. -/
theorem mem_jacobsonRadical_dualNumber_iff (k : Type u) [Field k]
    (f : SingleObj.star (DualNumber k) ⟶ SingleObj.star (DualNumber k)) :
    f ∈ TauCeti.jacobsonRadical (SingleObj.star (DualNumber k))
      (SingleObj.star (DualNumber k)) ↔ (f : DualNumber k).fst = 0 := by
  let f' : DualNumber k := f
  rw [TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right]
  constructor
  · intro hf
    by_contra hne
    have hne' : f'.fst ≠ 0 := hne
    let g : DualNumber k := TrivSqZeroExt.inl f'.fst⁻¹
    have hiso := (isIso_dualNumber_iff _).mp (hf g)
    apply hiso
    change (1 - g * f' : DualNumber k).fst = 0
    simp [g, inv_mul_cancel₀ hne']
  · intro hf0 g
    have hf0' : f'.fst = 0 := hf0
    let g' : DualNumber k := g
    refine (isIso_dualNumber_iff _).mpr ?_
    change (1 - g' * f' : DualNumber k).fst ≠ 0
    simp [hf0']

/-- The categorical Jacobson radical of `SingleObj (DualNumber k)` has square zero over any
field `k`. -/
theorem jacobsonRadicalIdeal_sq_dualNumber (k : Type u) [Field k] :
    TauCeti.jacobsonRadicalIdeal (SingleObj (DualNumber k)) ^ 2 = ⊥ := by
  refine TauCeti.MorphismIdeal.ext fun X Y h ↦ ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
  · cases X; cases Y
    rw [TauCeti.jacobsonRadicalIdeal_sq_hom] at hh
    have hle :
        TauCeti.jacobsonRadicalSq (SingleObj.star (DualNumber k))
          (SingleObj.star (DualNumber k)) ≤ ⊥ := by
      rw [TauCeti.jacobsonRadicalSq_le_iff]
      intro Z a b ha hb
      cases Z
      let a' : DualNumber k := a
      let b' : DualNumber k := b
      have ha0 : a'.fst = 0 := (mem_jacobsonRadical_dualNumber_iff k a).mp ha
      have hb0 : b'.fst = 0 := (mem_jacobsonRadical_dualNumber_iff k b).mp hb
      rw [AddSubgroup.mem_bot]
      change b' * a' = 0
      apply TrivSqZeroExt.ext
      · simp [ha0, hb0]
      · simp [ha0, hb0]
    rw [TauCeti.MorphismIdeal.mem_bot]
    exact AddSubgroup.mem_bot.mp (hle hh)
  · rw [TauCeti.MorphismIdeal.mem_bot] at hh; subst hh; exact zero_mem _

/-- On `SingleObj (DualNumber k)` over a field `k`, the radical-orthogonal submodule coincides
exactly with the categorical Jacobson radical submodule. -/
theorem radicalOrthogonal_dualNumber_eq (k : Type u) [Field k] :
    let _inst := dualNumberSingleObjLinear k
    radicalOrthogonal (dualNumberSerrePairing k) (SingleObj.star (DualNumber k))
      (SingleObj.star (DualNumber k)) =
      TauCeti.jacobsonRadicalSubmodule k (SingleObj.star (DualNumber k))
        (SingleObj.star (DualNumber k)) := by
  let _inst := dualNumberSingleObjLinear k
  refine le_antisymm ?_
    (jacobsonRadicalSubmodule_le_radicalOrthogonal_of_sq_eq_bot
      (dualNumberSerrePairing k) (jacobsonRadicalIdeal_sq_dualNumber k) _ _)
  intro φ hφ
  rw [TauCeti.mem_jacobsonRadicalSubmodule, mem_jacobsonRadical_dualNumber_iff]
  have heps : (DualNumber.eps : SingleObj.star (DualNumber k) ⟶ SingleObj.star (DualNumber k)) ∈
      TauCeti.jacobsonRadical (SingleObj.star (DualNumber k))
        (SingleObj.star (DualNumber k)) :=
    (mem_jacobsonRadical_dualNumber_iff k DualNumber.eps).mpr DualNumber.fst_eps
  have htr := (mem_radicalOrthogonal_iff (dualNumberSerrePairing k)).mp hφ DualNumber.eps heps
  rw [dualNumberSerrePairing_trace_apply] at htr
  let φ' : DualNumber k := φ
  change (φ' * (DualNumber.eps : DualNumber k)).snd = 0 at htr
  simpa [DualNumber.fst_eps, DualNumber.snd_eps] using htr
end DualNumberExample

section FGModuleExample

/-- The split graded exact structure on `FGModuleCat.{0} ℚ` induced by its canonical identity
Serre functor. -/
noncomputable def fgModuleCatRatGradedExactSplit :
    TauCeti.GradedExactStructure (FGModuleCat.{0} ℚ) :=
  serreFunctorGradedExactSplit (idSerreFunctorFGModuleCat.{0, 0} ℚ)

/-- The canonical abelian graded exact structure on `FGModuleCat.{0} ℚ` induced by its canonical
identity Serre functor. -/
noncomputable def fgModuleCatRatGradedExactAbelian :
    TauCeti.GradedExactStructure (FGModuleCat.{0} ℚ) :=
  serreFunctorGradedExactAbelian (idSerreFunctorFGModuleCat.{0, 0} ℚ)

end FGModuleExample

end CategoryTheory.ExactRadicalSerreInterop
