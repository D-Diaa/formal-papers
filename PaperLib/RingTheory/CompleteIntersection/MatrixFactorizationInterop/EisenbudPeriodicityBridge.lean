/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.GorensteinProjective
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Shift
public import TauCeti.RingTheory.CohenMacaulay.Ring

import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.CommutativeAlgebra.MatrixFactorization.BaseChange.Basic
import TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
import TauCeti.CommutativeAlgebra.MatrixFactorization.Biproduct
import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.BaseChange
import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.Basic
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Eisenbud 2-Periodicity and Local Hypersurface Bridge for Matrix Factorizations

This module bridges the categorical theory of finite-projective matrix factorizations in
`TauCeti.CommutativeAlgebra.MatrixFactorization` with concrete quotient-module cokernels,
2-periodic projective and free resolutions over hypersurface quotients `S ⧸ Ideal.span {w}`,
Eisenbud's syzygy-shift identification `Ω¹(coker d̄₀) ≃ coker(-d̄₁)`, local regular-ring
hypersurface Cohen–Macaulayness and Gorenstein projectivity, and the determinant identity
`det(d₀) * det(d₁) = w ^ rank`.

## Main results

1. **Concrete cokernel module**: `cokernelModuleOfMatrixFactorization`, `cokernelQuotMk`,
   functoriality `cokernelModuleMap`, potential annihilation
   `cokernelModuleOfMatrixFactorization_smul_potential_eq_zero`, and canonical identification
   `cokernelModuleEquivCokernelFunctor` with
   `TauCeti.MatrixFactorization.cokernelFunctor`.
2. **Direct-sum additivity**: `cokernelBiprodLinearEquiv` (and `cokernel_biprod_linearEquiv`)
   identifying the cokernel of a biproduct `biprod X Y` with the product of cokernels,
   compatible with biproduct inclusions and projections.
3. **Syzygy shift and 2-periodicity**: `shiftCokernelFirstSyzygyIso` (and
   `shiftCokernel_firstSyzygy_iso`) identifying the reduced cokernel of the parity shift with
   the first syzygy `ker(cokernelQuotMk X̄)`, double-shift 2-periodicity
   `doubleShiftCokernelEquiv`, and rank-one syzygy-swap compatibility `rankOneCokernelEquiv`
   and `rankOne_shift_syzygy_compat`.
4. **2-periodic resolutions and local hypersurface bridge**:
   `twoPeriodicProjectiveResolution_of_nonZeroDivisor`,
   `twoPeriodicFreeResolution_of_nonZeroDivisor`,
   `isCohenMacaulay_and_gorensteinProjective_of_regularLocalRing_hypersurface`, and
   `twoPeriodicFreeResolution_over_regularLocalRing_hypersurface`.
5. **Determinant power identity and matrix constructor**:
   `determinant_mul_of_matrix_eq_smul_one`, `determinant_power_of_matrixFactorization`,
   `matrixFactorizationOfMatrices`, and `determinant_power_of_matrixFactorizationOfMatrices`.
6. **Concrete examples and counterexamples**: the nodal power-series hypersurface
   `ℚ⟦X₀, X₁⟧ ⧸ (X₀ X₁)`, an explicit `2 × 2` integral matrix factorization of `3`, and
   boundary examples `not_isLocalRing_mvPowerSeries_quotient_span_one` and
   `zero_not_mem_nonZeroDivisors_int`.
-/

public section

universe u

namespace RingTheory.MatrixFactorizationInterop

open CategoryTheory
open TauCeti.MatrixFactorization
open scoped TensorProduct ChangeOfRings

section CokernelModule

variable {S : Type u} [CommRing S] {w : S}

/-- The concrete cokernel `S`-module `X₁ ⧸ im(d₀)` of a finite-projective matrix factorization
`X = (X₀ --d₀--> X₁ --d₁--> X₀)`. -/
abbrev cokernelModuleOfMatrixFactorization (X : TauCeti.MatrixFactorization S w) : Type u :=
  X.obj.X₁ ⧸ LinearMap.range X.obj.d₀.hom.hom

/-- The canonical quotient epimorphism `X₁ →ₗ[S] cokernelModuleOfMatrixFactorization X`. -/
def cokernelQuotMk (X : TauCeti.MatrixFactorization S w) :
    X.obj.X₁ →ₗ[S] cokernelModuleOfMatrixFactorization X :=
  Submodule.mkQ (LinearMap.range X.obj.d₀.hom.hom)

/-- Unapplied definitional equation for `cokernelQuotMk`. -/
theorem cokernelQuotMk_def (X : TauCeti.MatrixFactorization S w) :
    cokernelQuotMk X = Submodule.mkQ (LinearMap.range X.obj.d₀.hom.hom) := by
  rfl

/-- Evaluation of `cokernelQuotMk` as a quotient class. -/
theorem cokernelQuotMk_apply (X : TauCeti.MatrixFactorization S w) (y : X.obj.X₁) :
    cokernelQuotMk X y = Submodule.Quotient.mk y := by
  rfl

/-- The quotient projection `cokernelQuotMk X` is surjective. -/
theorem cokernelQuotMk_surjective (X : TauCeti.MatrixFactorization S w) :
    Function.Surjective (cokernelQuotMk X) :=
  Submodule.mkQ_surjective _

/-- The sequence `X₀ --d₀--> X₁ --> coker(d₀)` is exact at `X₁`. -/
theorem exact_d₀_cokernelQuotMk (X : TauCeti.MatrixFactorization S w) :
    Function.Exact X.obj.d₀.hom.hom (cokernelQuotMk X) := by
  rw [LinearMap.exact_iff, cokernelQuotMk_def, Submodule.ker_mkQ]

/-- Elements in the image of `d₀` vanish under `cokernelQuotMk`. -/
@[simp]
theorem cokernelQuotMk_d₀_apply (X : TauCeti.MatrixFactorization S w) (x : X.obj.X₀) :
    cokernelQuotMk X (X.obj.d₀.hom.hom x) = 0 :=
  (exact_d₀_cokernelQuotMk X).apply_apply_eq_zero x

/-- An element of `X₁` maps to zero in `cokernelModuleOfMatrixFactorization X` if and only if
it lies in `LinearMap.range X.obj.d₀.hom.hom`. -/
theorem cokernelQuotMk_eq_zero_iff (X : TauCeti.MatrixFactorization S w) (y : X.obj.X₁) :
    cokernelQuotMk X y = 0 ↔ y ∈ LinearMap.range X.obj.d₀.hom.hom := by
  rw [cokernelQuotMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The potential `w` annihilates the cokernel module `cokernelModuleOfMatrixFactorization X`. -/
@[simp]
theorem cokernelModuleOfMatrixFactorization_smul_potential_eq_zero
    (X : TauCeti.MatrixFactorization S w) (m : cokernelModuleOfMatrixFactorization X) :
    w • m = 0 := by
  induction m using Submodule.Quotient.induction_on with
  | H y =>
    change w • cokernelQuotMk X y = 0
    rw [← map_smul, ← d₁_comp_d₀_apply X y, cokernelQuotMk_d₀_apply]

/-- Every matrix factorization `X` satisfies the finite-projectivity predicate
`TauCeti.MatrixFactorization.isProjective`. -/
theorem isProjective_of_matrixFactorization (X : TauCeti.MatrixFactorization S w) :
    TauCeti.MatrixFactorization.isProjective S w X.obj :=
  X.property

/-- The even component `X₀` of a matrix factorization is a projective `S`-module. -/
theorem projective_even (X : TauCeti.MatrixFactorization S w) :
    Module.Projective S X.obj.X₀ :=
  X.property.1

/-- The odd component `X₁` of a matrix factorization is a projective `S`-module. -/
theorem projective_odd (X : TauCeti.MatrixFactorization S w) :
    Module.Projective S X.obj.X₁ :=
  X.property.2

/-- The `S`-linear map on concrete cokernel modules induced by a morphism `g : X ⟶ Y` of
matrix factorizations. -/
def cokernelModuleMap
    {X Y : TauCeti.MatrixFactorization S w} (g : X ⟶ Y) :
    cokernelModuleOfMatrixFactorization X →ₗ[S] cokernelModuleOfMatrixFactorization Y :=
  Submodule.mapQ (LinearMap.range X.obj.d₀.hom.hom) (LinearMap.range Y.obj.d₀.hom.hom)
    g.hom.f₁.hom.hom (by
      rintro y ⟨x, rfl⟩
      exact ⟨g.hom.f₀.hom.hom x, comm₀_apply g x⟩)

/-- Evaluation of `cokernelModuleMap` on quotient classes. -/
@[simp]
theorem cokernelModuleMap_mk
    {X Y : TauCeti.MatrixFactorization S w} (g : X ⟶ Y) (y : X.obj.X₁) :
    cokernelModuleMap g (cokernelQuotMk X y) =
      cokernelQuotMk Y (g.hom.f₁.hom.hom y) := by
  rfl

/-- Functoriality on identity morphisms for `cokernelModuleMap`. -/
@[simp]
theorem cokernelModuleMap_id (X : TauCeti.MatrixFactorization S w) :
    cokernelModuleMap (𝟙 X) = LinearMap.id := by
  ext y
  change cokernelQuotMk X ((𝟙 X : X ⟶ X).hom.f₁.hom.hom y) = cokernelQuotMk X y
  simp

/-- Functoriality on composition for `cokernelModuleMap`. -/
@[simp]
theorem cokernelModuleMap_comp
    {X Y Z : TauCeti.MatrixFactorization S w} (g : X ⟶ Y) (h : Y ⟶ Z) :
    cokernelModuleMap (g ≫ h) =
      (cokernelModuleMap h).comp
        (cokernelModuleMap g) := by
  ext y
  change cokernelQuotMk Z ((g ≫ h).hom.f₁.hom.hom y) =
    cokernelQuotMk Z (h.hom.f₁.hom.hom (g.hom.f₁.hom.hom y))
  rfl

/-- Zero morphisms induce the zero linear map on concrete cokernel modules. -/
@[simp]
theorem cokernelModuleMap_zero
    {X Y : TauCeti.MatrixFactorization S w} :
    cokernelModuleMap (0 : X ⟶ Y) = 0 := by
  ext y
  change cokernelQuotMk Y ((0 : X ⟶ Y).hom.f₁.hom.hom y) = 0
  simp

/-- Sums of morphisms induce sums of linear maps on concrete cokernel modules. -/
@[simp]
theorem cokernelModuleMap_add
    {X Y : TauCeti.MatrixFactorization S w} (g h : X ⟶ Y) :
    cokernelModuleMap (g + h) =
      cokernelModuleMap g + cokernelModuleMap h := by
  ext y
  change cokernelQuotMk Y ((g + h).hom.f₁.hom.hom y) =
    cokernelQuotMk Y (g.hom.f₁.hom.hom y) + cokernelQuotMk Y (h.hom.f₁.hom.hom y)
  simp

/-- An isomorphism of matrix factorizations induces an `S`-linear equivalence of concrete
cokernel modules. -/
def cokernelModuleMapLinearEquiv
    {X Y : TauCeti.MatrixFactorization S w} (e : X ≅ Y) :
    cokernelModuleOfMatrixFactorization X ≃ₗ[S] cokernelModuleOfMatrixFactorization Y :=
  LinearEquiv.ofLinearMap
    (cokernelModuleMap e.hom)
    (cokernelModuleMap e.inv)
    (by
      rw [← cokernelModuleMap_comp, e.inv_hom_id,
        cokernelModuleMap_id])
    (by
      rw [← cokernelModuleMap_comp, e.hom_inv_id,
        cokernelModuleMap_id])

/-- Forward evaluation of `cokernelModuleMapLinearEquiv`. -/
@[simp]
theorem cokernelModuleMapLinearEquiv_mk
    {X Y : TauCeti.MatrixFactorization S w} (e : X ≅ Y) (y : X.obj.X₁) :
    cokernelModuleMapLinearEquiv e (cokernelQuotMk X y) =
      cokernelQuotMk Y (e.hom.hom.f₁.hom.hom y) := by
  rfl

/-- Inverse evaluation of `cokernelModuleMapLinearEquiv`. -/
@[simp]
theorem cokernelModuleMapLinearEquiv_symm_mk
    {X Y : TauCeti.MatrixFactorization S w} (e : X ≅ Y) (y : Y.obj.X₁) :
    (cokernelModuleMapLinearEquiv e).symm (cokernelQuotMk Y y) =
      cokernelQuotMk X (e.inv.hom.f₁.hom.hom y) := by
  rfl

/-- Canonical `S`-linear equivalence between the concrete quotient cokernel
`cokernelModuleOfMatrixFactorization X` and the categorical cokernel
`(TauCeti.MatrixFactorization.cokernelFunctor.obj X).obj`. -/
noncomputable def cokernelModuleEquivCokernelFunctor
    (X : TauCeti.MatrixFactorization S w) :
    cokernelModuleOfMatrixFactorization X ≃ₗ[S]
      (TauCeti.MatrixFactorization.cokernelFunctor.obj X).obj :=
  (Submodule.quotEquivOfEq (LinearMap.range X.obj.d₀.hom.hom)
      (LinearMap.ker (cokernelπ X).hom)
      ((LinearMap.exact_iff.mp (exact_d₀_cokernelπ X)).symm)).trans
    (LinearMap.quotKerEquivOfSurjective (cokernelπ X).hom (cokernelπ_surjective X))

/-- Evaluation of `cokernelModuleEquivCokernelFunctor` on quotient
classes. -/
@[simp]
theorem cokernelModuleEquivCokernelFunctor_mk
    (X : TauCeti.MatrixFactorization S w) (y : X.obj.X₁) :
    cokernelModuleEquivCokernelFunctor X (cokernelQuotMk X y) =
      cokernelπ X y := by
  rfl

/-- Inverse evaluation of `cokernelModuleEquivCokernelFunctor` on categorical
cokernel classes. -/
@[simp]
theorem cokernelModuleEquivCokernelFunctor_symm_cokernelπ
    (X : TauCeti.MatrixFactorization S w) (y : X.obj.X₁) :
    (cokernelModuleEquivCokernelFunctor X).symm (cokernelπ X y) =
      cokernelQuotMk X y :=
  (cokernelModuleEquivCokernelFunctor X).symm_apply_eq.mpr rfl

/-- Naturality of `cokernelModuleEquivCokernelFunctor` with respect to
morphisms of matrix factorizations. -/
theorem cokernelModuleEquivCokernelFunctor_naturality
    {X Y : TauCeti.MatrixFactorization S w} (g : X ⟶ Y)
    (m : cokernelModuleOfMatrixFactorization X) :
    (TauCeti.MatrixFactorization.cokernelFunctor.map g).hom.hom
        (cokernelModuleEquivCokernelFunctor X m) =
      cokernelModuleEquivCokernelFunctor Y
        (cokernelModuleMap g m) := by
  induction m using Submodule.Quotient.induction_on with
  | H y =>
    change (cokernelFunctor.map g).hom.hom (cokernelπ X y) = cokernelπ Y (g.hom.f₁.hom.hom y)
    exact cokernelπ_naturality_apply g y

/-- Every element of the reduced cokernel `cokernelModuleOfMatrixFactorization X̄` over
`S ⧸ Ideal.span {w}` is represented by `1 ⊗ₜ y` for some `y : X.obj.X₁`. -/
theorem baseChange_cokernelQuotMk_surjective (X : TauCeti.MatrixFactorization S w) :
    Function.Surjective (fun y : X.obj.X₁ =>
      cokernelQuotMk ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X)
        ((1 : S ⧸ Ideal.span {w}) ⊗ₜ[S, Ideal.Quotient.mk (Ideal.span {w})] y)) := by
  let π := Ideal.Quotient.mk (Ideal.span {w})
  let Xbar := (baseChangeFunctor π).obj X
  intro m
  rcases quotientCokernelπ_surjective X
      (cokernelModuleEquivCokernelFunctor Xbar m) with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  apply (cokernelModuleEquivCokernelFunctor Xbar).injective
  have h1 := cokernelModuleEquivCokernelFunctor_mk Xbar
    ((1 : S ⧸ Ideal.span {w}) ⊗ₜ[S, π] y)
  have h2 := quotientCokernelπ_apply X y
  exact h1.trans (h2.symm.trans hy)

/-- The `S`-linear map `y ↦ [1 ⊗ₜ y]` from `X₁` into the reduced cokernel
`cokernelModuleOfMatrixFactorization X̄` has kernel equal to `LinearMap.range X.obj.d₀.hom.hom`. -/
theorem exact_d₀_baseChange_cokernelQuotMk (X : TauCeti.MatrixFactorization S w) :
    Function.Exact X.obj.d₀.hom.hom (fun y : X.obj.X₁ =>
      cokernelQuotMk ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X)
        ((1 : S ⧸ Ideal.span {w}) ⊗ₜ[S, Ideal.Quotient.mk (Ideal.span {w})] y)) := by
  let π := Ideal.Quotient.mk (Ideal.span {w})
  let Xbar := (baseChangeFunctor π).obj X
  intro y
  have hiff := exact_d₀_quotientCokernelπ X y
  have h1 := cokernelModuleEquivCokernelFunctor_mk Xbar
    ((1 : S ⧸ Ideal.span {w}) ⊗ₜ[S, π] y)
  have h2 := quotientCokernelπ_apply X y
  have heq : (cokernelQuotMk Xbar ((1 : S ⧸ Ideal.span {w}) ⊗ₜ[S, π] y) = 0) ↔
      quotientCokernelπ X y = 0 := by
    have h3 : quotientCokernelπ X y =
        cokernelModuleEquivCokernelFunctor Xbar
          (cokernelQuotMk Xbar ((1 : S ⧸ Ideal.span {w}) ⊗ₜ[S, π] y)) :=
      h2.trans h1.symm
    rw [h3]
    exact (map_eq_zero_iff (cokernelModuleEquivCokernelFunctor Xbar)
      (cokernelModuleEquivCokernelFunctor Xbar).injective).symm
  exact heq.trans hiff

end CokernelModule

section Biproduct

variable {S : Type u} [CommRing S] {w : S}

private theorem biprodFst_inl_add_snd_inr (X Y : TauCeti.MatrixFactorization S w) :
    biprodFst X Y ≫ biprodInl X Y + biprodSnd X Y ≫ biprodInr X Y = 𝟙 (biprod X Y) := by
  apply biprod_hom_ext
  · simp [Preadditive.add_comp, Category.assoc, biprodInl_fst, biprodInr_fst]
  · simp [Preadditive.add_comp, Category.assoc, biprodInl_snd, biprodInr_snd]

private theorem cokernelMap_comp_apply {X Y Z : TauCeti.MatrixFactorization S w}
    (g : X ⟶ Y) (h : Y ⟶ Z) (m : cokernelModuleOfMatrixFactorization X) :
    cokernelModuleMap h (cokernelModuleMap g m) =
      cokernelModuleMap (g ≫ h) m := by
  rw [← LinearMap.comp_apply, ← cokernelModuleMap_comp]

/-- The canonical `S`-linear equivalence identifying the cokernel of the biproduct
`TauCeti.MatrixFactorization.biprod X Y` with the product of the individual cokernels. -/
noncomputable def cokernelBiprodLinearEquiv (X Y : TauCeti.MatrixFactorization S w) :
    cokernelModuleOfMatrixFactorization (TauCeti.MatrixFactorization.biprod X Y) ≃ₗ[S]
      cokernelModuleOfMatrixFactorization X × cokernelModuleOfMatrixFactorization Y :=
  LinearEquiv.ofLinearMap
    (LinearMap.prod
      (cokernelModuleMap (biprodFst X Y))
      (cokernelModuleMap (biprodSnd X Y)))
    (LinearMap.coprod
      (cokernelModuleMap (biprodInl X Y))
      (cokernelModuleMap (biprodInr X Y)))
    (LinearMap.ext fun ⟨a, b⟩ => Prod.ext
      (by
        change cokernelModuleMap (biprodFst X Y)
            (cokernelModuleMap (biprodInl X Y) a +
              cokernelModuleMap (biprodInr X Y) b) = a
        rw [map_add, cokernelMap_comp_apply, cokernelMap_comp_apply,
          biprodInl_fst, biprodInr_fst]
        simp)
      (by
        change cokernelModuleMap (biprodSnd X Y)
            (cokernelModuleMap (biprodInl X Y) a +
              cokernelModuleMap (biprodInr X Y) b) = b
        rw [map_add, cokernelMap_comp_apply, cokernelMap_comp_apply,
          biprodInl_snd, biprodInr_snd]
        simp))
    (LinearMap.ext fun z => by
      change cokernelModuleMap (biprodInl X Y)
          (cokernelModuleMap (biprodFst X Y) z) +
        cokernelModuleMap (biprodInr X Y)
          (cokernelModuleMap (biprodSnd X Y) z) = z
      rw [cokernelMap_comp_apply, cokernelMap_comp_apply, ← LinearMap.add_apply,
        ← cokernelModuleMap_add, biprodFst_inl_add_snd_inr]
      simp)

/-- Existence of the canonical `S`-linear equivalence between the cokernel of the biproduct
`TauCeti.MatrixFactorization.biprod X Y` and the product of the individual cokernels. -/
theorem cokernel_biprod_linearEquiv (X Y : TauCeti.MatrixFactorization S w) :
    Nonempty (cokernelModuleOfMatrixFactorization (TauCeti.MatrixFactorization.biprod X Y) ≃ₗ[S]
      cokernelModuleOfMatrixFactorization X × cokernelModuleOfMatrixFactorization Y) :=
  ⟨cokernelBiprodLinearEquiv X Y⟩

/-- Forward evaluation of `cokernelBiprodLinearEquiv` on a quotient class. -/
theorem cokernelBiprodLinearEquiv_mk (X Y : TauCeti.MatrixFactorization S w)
    (z : (TauCeti.MatrixFactorization.biprod X Y).obj.X₁) :
    cokernelBiprodLinearEquiv X Y (cokernelQuotMk (biprod X Y) z) =
      (cokernelQuotMk X ((biprodFst X Y).hom.f₁.hom.hom z),
        cokernelQuotMk Y ((biprodSnd X Y).hom.f₁.hom.hom z)) := by
  rfl

/-- Inverse evaluation of `cokernelBiprodLinearEquiv` on a pair of quotient classes. -/
@[simp]
theorem cokernelBiprodLinearEquiv_symm_mk (X Y : TauCeti.MatrixFactorization S w)
    (x : X.obj.X₁) (y : Y.obj.X₁) :
    (cokernelBiprodLinearEquiv X Y).symm (cokernelQuotMk X x, cokernelQuotMk Y y) =
      cokernelQuotMk (biprod X Y)
        ((biprodInl X Y).hom.f₁.hom.hom x + (biprodInr X Y).hom.f₁.hom.hom y) := by
  change cokernelQuotMk (biprod X Y) ((biprodInl X Y).hom.f₁.hom.hom x) +
      cokernelQuotMk (biprod X Y) ((biprodInr X Y).hom.f₁.hom.hom y) = _
  rw [← map_add]

/-- Compatibility of `cokernelBiprodLinearEquiv` with the left biproduct inclusion
`biprodInl`. -/
@[simp]
theorem cokernelBiprodLinearEquiv_inl_apply (X Y : TauCeti.MatrixFactorization S w)
    (a : cokernelModuleOfMatrixFactorization X) :
    cokernelBiprodLinearEquiv X Y (cokernelModuleMap (biprodInl X Y) a) =
      (a, 0) := by
  ext
  · change cokernelModuleMap (biprodFst X Y)
      (cokernelModuleMap (biprodInl X Y) a) = a
    rw [← LinearMap.comp_apply, ← cokernelModuleMap_comp,
      biprodInl_fst, cokernelModuleMap_id, LinearMap.id_apply]
  · change cokernelModuleMap (biprodSnd X Y)
      (cokernelModuleMap (biprodInl X Y) a) = 0
    rw [← LinearMap.comp_apply, ← cokernelModuleMap_comp,
      biprodInl_snd, cokernelModuleMap_zero, LinearMap.zero_apply]

/-- Compatibility of `cokernelBiprodLinearEquiv` with the right biproduct inclusion
`biprodInr`. -/
@[simp]
theorem cokernelBiprodLinearEquiv_inr_apply (X Y : TauCeti.MatrixFactorization S w)
    (b : cokernelModuleOfMatrixFactorization Y) :
    cokernelBiprodLinearEquiv X Y (cokernelModuleMap (biprodInr X Y) b) =
      (0, b) := by
  ext
  · change cokernelModuleMap (biprodFst X Y)
      (cokernelModuleMap (biprodInr X Y) b) = 0
    rw [← LinearMap.comp_apply, ← cokernelModuleMap_comp,
      biprodInr_fst, cokernelModuleMap_zero, LinearMap.zero_apply]
  · change cokernelModuleMap (biprodSnd X Y)
      (cokernelModuleMap (biprodInr X Y) b) = b
    rw [← LinearMap.comp_apply, ← cokernelModuleMap_comp,
      biprodInr_snd, cokernelModuleMap_id, LinearMap.id_apply]

/-- Compatibility of `cokernelBiprodLinearEquiv` with the first biproduct projection
`biprodFst`. -/
@[simp]
theorem cokernelBiprodLinearEquiv_fst_apply (X Y : TauCeti.MatrixFactorization S w)
    (m : cokernelModuleOfMatrixFactorization (biprod X Y)) :
    (cokernelBiprodLinearEquiv X Y m).1 =
      cokernelModuleMap (biprodFst X Y) m := by
  rfl

/-- Compatibility of `cokernelBiprodLinearEquiv` with the second biproduct projection
`biprodSnd`. -/
@[simp]
theorem cokernelBiprodLinearEquiv_snd_apply (X Y : TauCeti.MatrixFactorization S w)
    (m : cokernelModuleOfMatrixFactorization (biprod X Y)) :
    (cokernelBiprodLinearEquiv X Y m).2 =
      cokernelModuleMap (biprodSnd X Y) m := by
  rfl

end Biproduct

section ShiftSyzygyAndPeriodicity

variable {S : Type u} [CommRing S] {w : S}

/-- For any ring homomorphism `f : S →+* T`, the canonical isomorphism
`parityShiftCompBaseChangeFunctorIso` induces a `T`-linear equivalence between the cokernels of
`(baseChangeFunctor f).obj (parityShift.obj X)` and `parityShift.obj ((baseChangeFunctor f).obj X)`.
-/
noncomputable def baseChangeParityShiftCokernelEquiv
    {T : Type u} [CommRing T] (f : S →+* T) (X : TauCeti.MatrixFactorization S w) :
    cokernelModuleOfMatrixFactorization ((baseChangeFunctor f).obj (parityShift.obj X)) ≃ₗ[T]
      cokernelModuleOfMatrixFactorization (parityShift.obj ((baseChangeFunctor f).obj X)) :=
  cokernelModuleMapLinearEquiv
    ((parityShiftCompBaseChangeFunctorIso f).app X)

/-- Evaluation of `baseChangeParityShiftCokernelEquiv` on quotient classes. -/
@[simp]
theorem baseChangeParityShiftCokernelEquiv_mk
    {T : Type u} [CommRing T] (f : S →+* T) (X : TauCeti.MatrixFactorization S w)
    (x : ((baseChangeFunctor f).obj (parityShift.obj X)).obj.X₁) :
    baseChangeParityShiftCokernelEquiv f X (cokernelQuotMk _ x) =
      cokernelQuotMk (parityShift.obj ((baseChangeFunctor f).obj X)) x := by
  change cokernelQuotMk _ (((parityShiftCompBaseChangeFunctorIso f).hom.app X).hom.f₁.hom.hom x) = _
  rw [parityShiftCompBaseChangeFunctorIso_hom_app_hom_f₁]
  rfl

/-- Over the quotient ring `S ⧸ Ideal.span {w}` for a nonzerodivisor `w`, the differential `d̄₀`
induces an `(S ⧸ Ideal.span {w})`-linear equivalence from the cokernel of the shifted reduced
factorization `parityShift.obj X̄` to the first syzygy `ker(cokernelQuotMk X̄)`. -/
noncomputable def parityShiftCokernelFirstSyzygyEquiv
    (hw : w ∈ nonZeroDivisors S) (X : TauCeti.MatrixFactorization S w) :
    cokernelModuleOfMatrixFactorization
      (parityShift.obj ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X)) ≃ₗ[
        S ⧸ Ideal.span {w}]
      LinearMap.ker (cokernelQuotMk
        ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X)) := by
  let π := Ideal.Quotient.mk (Ideal.span {w})
  let Xbar := (baseChangeFunctor π).obj X
  let g : Xbar.obj.X₀ →ₗ[S ⧸ Ideal.span {w}] LinearMap.ker (cokernelQuotMk Xbar) :=
    Xbar.obj.d₀.hom.hom.codRestrict (LinearMap.ker (cokernelQuotMk Xbar)) (fun x => by
      rw [LinearMap.mem_ker, cokernelQuotMk_d₀_apply])
  have hg_surj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [LinearMap.mem_ker, cokernelQuotMk_eq_zero_iff] at hy
    rcases hy with ⟨x, rfl⟩
    exact ⟨x, Subtype.ext rfl⟩
  have hker : LinearMap.range (parityShift.obj Xbar).obj.d₀.hom.hom = LinearMap.ker g := by
    have hneg : LinearMap.range (parityShift.obj Xbar).obj.d₀.hom.hom =
        LinearMap.range Xbar.obj.d₁.hom.hom := by
      ext x
      simp only [LinearMap.mem_range, parityShift_obj_d₀]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨-y, ?_⟩
        simpa [map_neg] using hy
      · rintro ⟨y, hy⟩
        refine ⟨-y, ?_⟩
        simpa [map_neg] using hy
    have hex : LinearMap.ker Xbar.obj.d₀.hom.hom = LinearMap.range Xbar.obj.d₁.hom.hom :=
      LinearMap.exact_iff.mp (exact_quotient_d₁_d₀ hw X)
    have hkg : LinearMap.ker g = LinearMap.ker Xbar.obj.d₀.hom.hom := by
      ext x
      simp [g, LinearMap.mem_ker]
    rw [hneg, hkg, hex]
  exact (Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective g hg_surj)

/-- Evaluation of `parityShiftCokernelFirstSyzygyEquiv` on quotient classes. -/
theorem parityShiftCokernelFirstSyzygyEquiv_mk
    (hw : w ∈ nonZeroDivisors S) (X : TauCeti.MatrixFactorization S w)
    (x : ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X).obj.X₀) :
    (parityShiftCokernelFirstSyzygyEquiv hw X
        (cokernelQuotMk (parityShift.obj
          ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X)) x) :
        ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X).obj.X₁) =
      ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X).obj.d₀.hom.hom x := by
  rfl

/-- Eisenbud's first-syzygy shift isomorphism: for a nonzerodivisor `w ∈ nonZeroDivisors S`,
the reduced cokernel of the parity shift `parityShift.obj X` is canonically
`(S ⧸ Ideal.span {w})`-linearly equivalent to the first syzygy `ker(cokernelQuotMk X̄)`. -/
noncomputable def shiftCokernelFirstSyzygyIso
    (hw : w ∈ nonZeroDivisors S) (X : TauCeti.MatrixFactorization S w) :
    cokernelModuleOfMatrixFactorization
      ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj (parityShift.obj X)) ≃ₗ[
        S ⧸ Ideal.span {w}]
      LinearMap.ker (cokernelQuotMk
        ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X)) :=
  (baseChangeParityShiftCokernelEquiv (Ideal.Quotient.mk (Ideal.span {w})) X).trans
    (parityShiftCokernelFirstSyzygyEquiv hw X)

/-- Existence of Eisenbud's first-syzygy shift isomorphism identifying the reduced cokernel of
`parityShift.obj X` with `ker(cokernelQuotMk X̄)`. -/
theorem shiftCokernel_firstSyzygy_iso
    (hw : w ∈ nonZeroDivisors S) (X : TauCeti.MatrixFactorization S w) :
    Nonempty (cokernelModuleOfMatrixFactorization
      ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj (parityShift.obj X)) ≃ₗ[
        S ⧸ Ideal.span {w}]
      LinearMap.ker (cokernelQuotMk
        ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X))) :=
  ⟨shiftCokernelFirstSyzygyIso hw X⟩

/-- Evaluation of `shiftCokernelFirstSyzygyIso` on quotient classes. -/
@[simp]
theorem shiftCokernelFirstSyzygyIso_mk
    (hw : w ∈ nonZeroDivisors S) (X : TauCeti.MatrixFactorization S w)
    (x : ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
      (parityShift.obj X)).obj.X₁) :
    (shiftCokernelFirstSyzygyIso hw X (cokernelQuotMk _ x) :
        ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X).obj.X₁) =
      ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X).obj.d₀.hom.hom x := by
  dsimp only [shiftCokernelFirstSyzygyIso, LinearEquiv.trans_apply]
  rw [baseChangeParityShiftCokernelEquiv_mk]
  rfl

/-- Double-shift 2-periodicity on concrete cokernels:
`cokernelModuleOfMatrixFactorization (parityShift.obj (parityShift.obj X)) ≃ₗ[S]`
`cokernelModuleOfMatrixFactorization X`. -/
noncomputable def doubleShiftCokernelEquiv (X : TauCeti.MatrixFactorization S w) :
    cokernelModuleOfMatrixFactorization (parityShift.obj (parityShift.obj X)) ≃ₗ[S]
      cokernelModuleOfMatrixFactorization X :=
  cokernelModuleMapLinearEquiv
    (parityShiftCompParityShiftIso.app X)

/-- Evaluation of `doubleShiftCokernelEquiv` on quotient classes. -/
theorem doubleShiftCokernelEquiv_mk (X : TauCeti.MatrixFactorization S w) (y : X.obj.X₁) :
    doubleShiftCokernelEquiv X
        (cokernelQuotMk (parityShift.obj (parityShift.obj X)) y) =
      cokernelQuotMk X y := by
  change cokernelQuotMk X ((parityShiftCompParityShiftIso.hom.app X).hom.f₁.hom.hom y) = _
  rw [parityShiftCompParityShiftIso_hom_app_hom]
  rfl

/-- The concrete cokernel of the rank-one matrix factorization `rankOne a b h` is canonically
`S`-linearly equivalent to the cyclic quotient `S ⧸ Ideal.span {a}`. -/
noncomputable def rankOneCokernelEquiv (a b : S) (h : a * b = w) :
    cokernelModuleOfMatrixFactorization (TauCeti.MatrixFactorization.rankOne a b h) ≃ₗ[S]
      (S ⧸ Ideal.span {a}) := by
  have hrange : LinearMap.range (rankOne a b h).obj.d₀.hom.hom = Ideal.span {a} := by
    ext s
    simp only [rankOne_d₀, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
  exact Submodule.quotEquivOfEq _ _ hrange

/-- Forward evaluation of `rankOneCokernelEquiv` on quotient classes. -/
theorem rankOneCokernelEquiv_mk (a b : S) (h : a * b = w) (s : S) :
    rankOneCokernelEquiv a b h (cokernelQuotMk (rankOne a b h) s) =
      Ideal.Quotient.mk (Ideal.span {a}) s := by
  rfl

/-- Inverse evaluation of `rankOneCokernelEquiv` on quotient classes. -/
@[simp]
theorem rankOneCokernelEquiv_symm_mk (a b : S) (h : a * b = w) (s : S) :
    (rankOneCokernelEquiv a b h).symm (Ideal.Quotient.mk (Ideal.span {a}) s) =
      cokernelQuotMk (rankOne a b h) s := by
  rfl

/-- The cokernel of the parity shift of `rankOne a b h` is canonically `S`-linearly equivalent
to `S ⧸ Ideal.span {b}` via `parityShiftRankOneIso`. -/
noncomputable def rankOneParityShiftCokernelEquiv (a b : S) (h : a * b = w) :
    cokernelModuleOfMatrixFactorization (parityShift.obj (rankOne a b h)) ≃ₗ[S]
      (S ⧸ Ideal.span {b}) :=
  (cokernelModuleMapLinearEquiv (parityShiftRankOneIso a b h)).trans
    (rankOneCokernelEquiv b a (by rw [mul_comm, h]))

/-- Unfolding lemma for `rankOneParityShiftCokernelEquiv`. -/
theorem rankOneParityShiftCokernelEquiv_def (a b : S) (h : a * b = w) :
    rankOneParityShiftCokernelEquiv a b h =
      (cokernelModuleMapLinearEquiv (parityShiftRankOneIso a b h)).trans
        (rankOneCokernelEquiv b a (by rw [mul_comm, h])) := by
  rfl

/-- Evaluation of `rankOneParityShiftCokernelEquiv` on quotient classes. -/
theorem rankOneParityShiftCokernelEquiv_mk (a b : S) (h : a * b = w) (s : S) :
    rankOneParityShiftCokernelEquiv a b h
        (cokernelQuotMk (parityShift.obj (rankOne a b h)) s) =
      Ideal.Quotient.mk (Ideal.span {b}) (-s) := by
  change Ideal.Quotient.mk (Ideal.span {b})
      ((parityShiftRankOneIso a b h).hom.hom.f₁.hom.hom s) =
    Ideal.Quotient.mk (Ideal.span {b}) (-s)
  rw [parityShiftRankOneIso_hom_f₁]
  rfl

/-- Inverse evaluation of `rankOneParityShiftCokernelEquiv` on quotient classes. -/
@[simp]
theorem rankOneParityShiftCokernelEquiv_symm_mk (a b : S) (h : a * b = w) (s : S) :
    (rankOneParityShiftCokernelEquiv a b h).symm (Ideal.Quotient.mk (Ideal.span {b}) s) =
      cokernelQuotMk (parityShift.obj (rankOne a b h)) (-s) := by
  change cokernelQuotMk (parityShift.obj (rankOne a b h))
      ((parityShiftRankOneIso a b h).inv.hom.f₁.hom.hom s) =
    cokernelQuotMk (parityShift.obj (rankOne a b h)) (-s)
  rw [parityShiftRankOneIso_inv_f₁]
  rfl

/-- Over `S ⧸ Ideal.span {w}` with `w ∈ nonZeroDivisors S`, combining `parityShiftRankOneIso`
with `shiftCokernelFirstSyzygyIso` identifies the reduced cokernel of `rankOne b a _` with
the first syzygy of the reduced cokernel of `rankOne a b h`. -/
noncomputable def rankOneShiftSyzygyEquiv
    (hw : w ∈ nonZeroDivisors S) (a b : S) (h : a * b = w) :
    cokernelModuleOfMatrixFactorization
      ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
        (rankOne (w := w) b a (by rw [mul_comm, h]))) ≃ₗ[S ⧸ Ideal.span {w}]
      LinearMap.ker (cokernelQuotMk
        ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj (rankOne a b h))) :=
  (cokernelModuleMapLinearEquiv
    ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).mapIso
      (parityShiftRankOneIso a b h).symm)).trans
    (shiftCokernelFirstSyzygyIso hw (rankOne a b h))

/-- Explicit elementwise compatibility of the rank-one parity-shift isomorphism
`parityShiftRankOneIso` with the first-syzygy shift isomorphism `shiftCokernelFirstSyzygyIso`:
on the reduced cokernel of `rankOne b a _`, `rankOneShiftSyzygyEquiv` acts as `-d̄₀`
(reflecting the canonical `-1` sign on the odd component of `parityShiftRankOneIso`). -/
theorem rankOne_shift_syzygy_compat
    (hw : w ∈ nonZeroDivisors S) (a b : S) (h : a * b = w)
    (x : ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
      (rankOne (w := w) b a (by rw [mul_comm, h]))).obj.X₁) :
    (rankOneShiftSyzygyEquiv hw a b h (cokernelQuotMk _ x) :
        ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
          (rankOne a b h)).obj.X₁) =
      - ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
          (rankOne a b h)).obj.d₀.hom.hom x := by
  let π := Ideal.Quotient.mk (Ideal.span {w})
  dsimp only [rankOneShiftSyzygyEquiv, LinearEquiv.trans_apply]
  rw [cokernelModuleMapLinearEquiv_mk, shiftCokernelFirstSyzygyIso_mk]
  dsimp only [Functor.mapIso_hom, Iso.symm_hom]
  have hf₁ :
      ((baseChangeFunctor π).map (parityShiftRankOneIso a b h).inv).hom.f₁.hom.hom x = -x := by
    have hmap := baseChangeFunctor_map_f₁ π (parityShiftRankOneIso a b h).inv
    have hneg : ((baseChangeFunctor π).map (parityShiftRankOneIso a b h).inv).hom.f₁.hom =
        -𝟙 _ := by
      refine hmap.trans ?_
      change (ModuleCat.extendScalars π).map
          ((forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)).map
            (parityShiftRankOneIso a b h).inv.hom.f₁) = -𝟙 _
      rw [parityShiftRankOneIso_inv_f₁]
      change (ModuleCat.extendScalars π).map (-𝟙 (ModuleCat.of S S)) = -𝟙 _
      rw [Functor.map_neg, CategoryTheory.Functor.map_id]
    exact ConcreteCategory.congr_hom hneg x
  exact (congrArg ((baseChangeFunctor π).obj (rankOne a b h)).obj.d₀.hom.hom hf₁).trans
    (map_neg _ x)

/-- Compatibility of `TauCeti.MatrixFactorization.shiftRankOneIso` with the stable Gorenstein-
projective cokernel functor `quotientGorensteinProjectiveStableCokernel`: the induced stable
isomorphism on `(rankOne a b h)[1]` factors through `parityShiftCompQuotientFunctorIso` and
`parityShiftRankOneIso`. -/
theorem quotientGorensteinProjectiveStableCokernel_map_shiftRankOneIso
    (hw : w ∈ nonZeroDivisors S) (a b : S) (h : a * b = w) :
    (HomotopyCategory.quotientGorensteinProjectiveStableCokernel hw).map
        (shiftRankOneIso a b h).hom =
      (HomotopyCategory.quotientGorensteinProjectiveStableCokernel hw).map
          ((HomotopyCategory.parityShiftCompQuotientFunctorIso S w).inv.app (rankOne a b h)) ≫
        (HomotopyCategory.quotientGorensteinProjectiveStableCokernel hw).map
          ((nullHomotopic (S := S) (w := w)).quotientFunctor.map
            (parityShiftRankOneIso a b h).hom) := by
  simp [shiftRankOneIso_hom]

end ShiftSyzygyAndPeriodicity

section TwoPeriodicResolutionsAndHypersurfaceBridge

variable {S : Type u} [CommRing S] {w : S}

private noncomputable def linearEquivOfModuleCatIso {T : Type u} [CommRing T]
    {M N : ModuleCat.{u} T} (e : M ≅ N) : M ≃ₗ[T] N :=
  LinearEquiv.ofLinearMap e.hom.hom e.inv.hom
    (by
      ext x
      exact ConcreteCategory.congr_hom e.inv_hom_id x)
    (by
      ext x
      exact ConcreteCategory.congr_hom e.hom_inv_id x)

/-- Scalar extension of a matrix factorization preserves freeness of the even component `X₀`. -/
theorem moduleFree_baseChangeFunctor_obj_X₀
    {T : Type u} [CommRing T] (f : S →+* T) (X : TauCeti.MatrixFactorization S w)
    [Module.Free S X.obj.X₀] :
    Module.Free T ((baseChangeFunctor f).obj X).obj.X₀ := by
  let inst : Algebra S T := f.toAlgebra
  have hobj : ((baseChangeFunctor f).obj X).obj.X₀.obj =
      (ModuleCat.extendScalars (algebraMap S T)).obj X.obj.X₀.obj :=
    baseChangeFunctor_obj_X₀ f X
  let e : ((baseChangeFunctor f).obj X).obj.X₀ ≃ₗ[T] (T ⊗[S] X.obj.X₀) :=
    linearEquivOfModuleCatIso
      ((eqToIso hobj) ≪≫ ModuleCat.extendScalarsAlgebraMapIso (S := T) X.obj.X₀.obj)
  let b := (Module.Free.chooseBasis S X.obj.X₀).baseChange T
  exact Module.Free.of_basis (b.map e.symm)

/-- Scalar extension of a matrix factorization preserves freeness of the odd component `X₁`. -/
theorem moduleFree_baseChangeFunctor_obj_X₁
    {T : Type u} [CommRing T] (f : S →+* T) (X : TauCeti.MatrixFactorization S w)
    [Module.Free S X.obj.X₁] :
    Module.Free T ((baseChangeFunctor f).obj X).obj.X₁ := by
  let inst : Algebra S T := f.toAlgebra
  have hobj : ((baseChangeFunctor f).obj X).obj.X₁.obj =
      (ModuleCat.extendScalars (algebraMap S T)).obj X.obj.X₁.obj :=
    baseChangeFunctor_obj_X₁ f X
  let e : ((baseChangeFunctor f).obj X).obj.X₁ ≃ₗ[T] (T ⊗[S] X.obj.X₁) :=
    linearEquivOfModuleCatIso
      ((eqToIso hobj) ≪≫ ModuleCat.extendScalarsAlgebraMapIso (S := T) X.obj.X₁.obj)
  let b := (Module.Free.chooseBasis S X.obj.X₁).baseChange T
  exact Module.Free.of_basis (b.map e.symm)

/-- For any nonzerodivisor `w ∈ nonZeroDivisors S` and any finite-projective matrix factorization
`X : TauCeti.MatrixFactorization S w`, reduction modulo `w` yields an exact 2-periodic projective
resolution `⋯ → X̄₀ → X̄₁ → X̄₀ → X̄₁ → coker(d̄₀) → 0` over `S ⧸ Ideal.span {w}`. -/
theorem twoPeriodicProjectiveResolution_of_nonZeroDivisor
    (hw : w ∈ nonZeroDivisors S) (X : TauCeti.MatrixFactorization S w) :
    let Xbar := (baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X
    Module.Projective (S ⧸ Ideal.span {w}) Xbar.obj.X₀ ∧
      Module.Projective (S ⧸ Ideal.span {w}) Xbar.obj.X₁ ∧
      Function.Exact Xbar.obj.d₁.hom.hom Xbar.obj.d₀.hom.hom ∧
      Function.Exact Xbar.obj.d₀.hom.hom Xbar.obj.d₁.hom.hom ∧
      Function.Exact Xbar.obj.d₀.hom.hom (cokernelQuotMk Xbar) ∧
      Function.Surjective (cokernelQuotMk Xbar) := by
  dsimp only
  refine ⟨projective_even _, projective_odd _, exact_quotient_d₁_d₀ hw X,
    exact_quotient_d₀_d₁ hw X, exact_d₀_cokernelQuotMk _, cokernelQuotMk_surjective _⟩

/-- For any nonzerodivisor `w ∈ nonZeroDivisors S` and any matrix factorization `X` whose
underlying components `X₀` and `X₁` are free `S`-modules, reduction modulo `w` yields an exact
2-periodic free resolution `⋯ → X̄₀ → X̄₁ → X̄₀ → X̄₁ → coker(d̄₀) → 0` over
`S ⧸ Ideal.span {w}`. -/
theorem twoPeriodicFreeResolution_of_nonZeroDivisor
    (hw : w ∈ nonZeroDivisors S) (X : TauCeti.MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁] :
    let Xbar := (baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X
    Module.Free (S ⧸ Ideal.span {w}) Xbar.obj.X₀ ∧
      Module.Free (S ⧸ Ideal.span {w}) Xbar.obj.X₁ ∧
      Function.Exact Xbar.obj.d₁.hom.hom Xbar.obj.d₀.hom.hom ∧
      Function.Exact Xbar.obj.d₀.hom.hom Xbar.obj.d₁.hom.hom ∧
      Function.Exact Xbar.obj.d₀.hom.hom (cokernelQuotMk Xbar) ∧
      Function.Surjective (cokernelQuotMk Xbar) := by
  dsimp only
  refine ⟨moduleFree_baseChangeFunctor_obj_X₀ _ X, moduleFree_baseChangeFunctor_obj_X₁ _ X,
    exact_quotient_d₁_d₀ hw X, exact_quotient_d₀_d₁ hw X,
    exact_d₀_cokernelQuotMk _, cokernelQuotMk_surjective _⟩

open scoped Pointwise in
private theorem isCohenMacaulay_quotient_span_singleton {T : Type*} [CommRing T]
    [IsRegularLocalRing T] (f : T) [IsLocalRing (T ⧸ Ideal.span {f})] :
    TauCeti.Ring.IsCohenMacaulay (T ⧸ Ideal.span {f}) := by
  have hf : ¬ IsUnit f := fun hu ↦ by
    have htop : Ideal.span {f} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
    have : Subsingleton (T ⧸ Ideal.span {f}) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact false_of_nontrivial_of_subsingleton (T ⧸ Ideal.span {f})
  have hcmT : Module.IsCohenMacaulay T T := TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hself : Module.IsCohenMacaulay (T ⧸ Ideal.span {f}) (T ⧸ Ideal.span {f}) := by
    by_cases hf0 : f = 0
    · subst hf0
      let e0 : T ≃+* (T ⧸ Ideal.span {(0 : T)}) :=
        ((Ideal.quotEquivOfEq (Ideal.span_singleton_eq_bot.mpr rfl)).trans
          (RingEquiv.quotientBot T)).symm
      exact e0.isCohenMacaulay_self_iff.mp hcmT
    · have hreg : IsSMulRegular T f := IsSMulRegular.of_ne_zero hf0
      have hf_max : f ∈ IsLocalRing.maximalIdeal T :=
        (IsLocalRing.mem_maximalIdeal f).mpr (mem_nonunits_iff.mpr hf)
      have hquot : Module.IsCohenMacaulay T (QuotSMulTop f T) :=
        (Module.isCohenMacaulay_quotSMulTop_iff hreg hf_max).mpr hcmT
      have hspan : f • (⊤ : Submodule T T) = Ideal.span {f} := by
        rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
      have hmodT : Module.IsCohenMacaulay T (T ⧸ Ideal.span {f}) :=
        (Submodule.quotEquivOfEq _ _ hspan).isCohenMacaulay_iff.mp hquot
      exact (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective
        Ideal.Quotient.mk_surjective).mp hmodT
  exact TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr hself

/-- Over a regular local ring `S`, for any nonzero potential `w` such that `S ⧸ Ideal.span {w}`
is local, the quotient `S ⧸ Ideal.span {w}` is Cohen–Macaulay and the reduced cokernel of every
matrix factorization `X : TauCeti.MatrixFactorization S w` is Gorenstein projective. -/
theorem isCohenMacaulay_and_gorensteinProjective_of_regularLocalRing_hypersurface
    [IsRegularLocalRing S] [IsLocalRing (S ⧸ Ideal.span {w})] (hw : w ≠ 0)
    (X : TauCeti.MatrixFactorization S w) :
    TauCeti.Ring.IsCohenMacaulay (S ⧸ Ideal.span {w}) ∧
      TauCeti.IsGorensteinProjective (S ⧸ Ideal.span {w})
        (TauCeti.MatrixFactorization.cokernelFunctor.obj
          ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X)).obj := by
  have hw_nzd : w ∈ nonZeroDivisors S := mem_nonZeroDivisors_of_ne_zero hw
  exact ⟨isCohenMacaulay_quotient_span_singleton w,
    isGorensteinProjective_cokernelFunctor_obj_baseChangeFunctor_obj hw_nzd X⟩

/-- Over a regular local ring `S`, for any nonzero potential `w` with local hypersurface
`S ⧸ Ideal.span {w}`, every matrix factorization `X : TauCeti.MatrixFactorization S w` has
automatically free components and induces an exact 2-periodic free resolution over the
Cohen–Macaulay hypersurface `S ⧸ Ideal.span {w}` with Gorenstein-projective cokernel. -/
theorem twoPeriodicFreeResolution_over_regularLocalRing_hypersurface
    [IsRegularLocalRing S] [IsLocalRing (S ⧸ Ideal.span {w})] (hw : w ≠ 0)
    (X : TauCeti.MatrixFactorization S w) :
    let Xbar := (baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X
    TauCeti.Ring.IsCohenMacaulay (S ⧸ Ideal.span {w}) ∧
      TauCeti.IsGorensteinProjective (S ⧸ Ideal.span {w})
        (TauCeti.MatrixFactorization.cokernelFunctor.obj Xbar).obj ∧
      Module.Free (S ⧸ Ideal.span {w}) Xbar.obj.X₀ ∧
      Module.Free (S ⧸ Ideal.span {w}) Xbar.obj.X₁ ∧
      Function.Exact Xbar.obj.d₁.hom.hom Xbar.obj.d₀.hom.hom ∧
      Function.Exact Xbar.obj.d₀.hom.hom Xbar.obj.d₁.hom.hom ∧
      Function.Exact Xbar.obj.d₀.hom.hom (cokernelQuotMk Xbar) ∧
      Function.Surjective (cokernelQuotMk Xbar) := by
  dsimp only
  have hw_nzd : w ∈ nonZeroDivisors S := mem_nonZeroDivisors_of_ne_zero hw
  have hfree₀ : Module.Free S X.obj.X₀ := Module.free_of_projective_of_isLocalRing
  have hfree₁ : Module.Free S X.obj.X₁ := Module.free_of_projective_of_isLocalRing
  rcases twoPeriodicFreeResolution_of_nonZeroDivisor hw_nzd X with
    ⟨hf₀, hf₁, hex₁, hex₂, hex₃, hsurj⟩
  exact ⟨isCohenMacaulay_quotient_span_singleton w,
    isGorensteinProjective_cokernelFunctor_obj_baseChangeFunctor_obj hw_nzd X,
    hf₀, hf₁, hex₁, hex₂, hex₃, hsurj⟩

end TwoPeriodicResolutionsAndHypersurfaceBridge

section DeterminantAndMatrixConstructor

variable {S : Type u} [CommRing S] {w : S}

/-- For square matrices `φ, ψ` over a commutative ring `S` satisfying `φ * ψ = w • 1`,
the product of their determinants equals `w ^ Fintype.card ι`. -/
theorem determinant_mul_of_matrix_eq_smul_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ ψ : Matrix ι ι S) (h : φ * ψ = w • (1 : Matrix ι ι S)) :
    φ.det * ψ.det = w ^ Fintype.card ι := by
  rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one]

/-- Determinant power formula for a matrix factorization equipped with bases of the same finite
index type `ι`: the product of the determinants of the matrix representations of `d₀` and `d₁`
equals `w ^ Fintype.card ι`. -/
theorem determinant_power_of_matrixFactorization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : TauCeti.MatrixFactorization S w)
    (b₀ : Module.Basis ι S X.obj.X₀) (b₁ : Module.Basis ι S X.obj.X₁) :
    (LinearMap.toMatrix b₀ b₁ X.obj.d₀.hom.hom).det *
        (LinearMap.toMatrix b₁ b₀ X.obj.d₁.hom.hom).det =
      w ^ Fintype.card ι := by
  apply determinant_mul_of_matrix_eq_smul_one
  rw [← LinearMap.toMatrix_comp b₁ b₀ b₁]
  have hcomp : X.obj.d₀.hom.hom.comp X.obj.d₁.hom.hom = w • LinearMap.id := by
    ext y
    exact d₁_comp_d₀_apply X y
  rw [hcomp, map_smul, LinearMap.toMatrix_id]

/-- Construct a finite-projective matrix factorization of `w` on `FGModuleCat.of S (Fin n → S)`
from a pair of `n × n` matrices `φ, ψ` satisfying `φ * ψ = w • 1` and `ψ * φ = w • 1`. -/
@[expose]
noncomputable def matrixFactorizationOfMatrices {n : ℕ}
    (φ ψ : Matrix (Fin n) (Fin n) S)
    (hφψ : φ * ψ = w • (1 : Matrix (Fin n) (Fin n) S))
    (hψφ : ψ * φ = w • (1 : Matrix (Fin n) (Fin n) S)) :
    TauCeti.MatrixFactorization S w :=
  TauCeti.MatrixFactorization.ofCurvedDuplex
    { X₀ := FGModuleCat.of S (Fin n → S)
      X₁ := FGModuleCat.of S (Fin n → S)
      d₀ := FGModuleCat.ofHom (Matrix.toLin' φ)
      d₁ := FGModuleCat.ofHom (Matrix.toLin' ψ)
      d₀_comp_d₁ := by
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun v => ?_
        change Matrix.toLin' ψ (Matrix.toLin' φ v) =
          (w • 𝟙 (FGModuleCat.of S (Fin n → S))).hom.hom v
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hψφ, map_smul, Matrix.toLin'_one,
          FGModuleCat.hom_hom_smul]
        rfl
      d₁_comp_d₀ := by
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun v => ?_
        change Matrix.toLin' φ (Matrix.toLin' ψ v) =
          (w • 𝟙 (FGModuleCat.of S (Fin n → S))).hom.hom v
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hφψ, map_smul, Matrix.toLin'_one,
          FGModuleCat.hom_hom_smul]
        rfl }
    inferInstance
    inferInstance

/-- The even component of `matrixFactorizationOfMatrices φ ψ` is
`FGModuleCat.of S (Fin n → S)`. -/
@[simp]
theorem matrixFactorizationOfMatrices_X₀ {n : ℕ}
    (φ ψ : Matrix (Fin n) (Fin n) S)
    (hφψ : φ * ψ = w • (1 : Matrix (Fin n) (Fin n) S))
    (hψφ : ψ * φ = w • (1 : Matrix (Fin n) (Fin n) S)) :
    (matrixFactorizationOfMatrices φ ψ hφψ hψφ).obj.X₀ = FGModuleCat.of S (Fin n → S) :=
  rfl

/-- The odd component of `matrixFactorizationOfMatrices φ ψ` is
`FGModuleCat.of S (Fin n → S)`. -/
@[simp]
theorem matrixFactorizationOfMatrices_X₁ {n : ℕ}
    (φ ψ : Matrix (Fin n) (Fin n) S)
    (hφψ : φ * ψ = w • (1 : Matrix (Fin n) (Fin n) S))
    (hψφ : ψ * φ = w • (1 : Matrix (Fin n) (Fin n) S)) :
    (matrixFactorizationOfMatrices φ ψ hφψ hψφ).obj.X₁ = FGModuleCat.of S (Fin n → S) :=
  rfl

/-- The even differential of `matrixFactorizationOfMatrices φ ψ` is `Matrix.toLin' φ`. -/
@[simp]
theorem matrixFactorizationOfMatrices_d₀ {n : ℕ}
    (φ ψ : Matrix (Fin n) (Fin n) S)
    (hφψ : φ * ψ = w • (1 : Matrix (Fin n) (Fin n) S))
    (hψφ : ψ * φ = w • (1 : Matrix (Fin n) (Fin n) S)) :
    (matrixFactorizationOfMatrices φ ψ hφψ hψφ).obj.d₀ =
      FGModuleCat.ofHom (Matrix.toLin' φ) :=
  rfl

/-- The odd differential of `matrixFactorizationOfMatrices φ ψ` is `Matrix.toLin' ψ`. -/
@[simp]
theorem matrixFactorizationOfMatrices_d₁ {n : ℕ}
    (φ ψ : Matrix (Fin n) (Fin n) S)
    (hφψ : φ * ψ = w • (1 : Matrix (Fin n) (Fin n) S))
    (hψφ : ψ * φ = w • (1 : Matrix (Fin n) (Fin n) S)) :
    (matrixFactorizationOfMatrices φ ψ hφψ hψφ).obj.d₁ =
      FGModuleCat.ofHom (Matrix.toLin' ψ) :=
  rfl

/-- Specialization of `determinant_power_of_matrixFactorization` to
`matrixFactorizationOfMatrices` with respect to the standard basis `Pi.basisFun S (Fin n)`. -/
theorem determinant_power_of_matrixFactorizationOfMatrices {n : ℕ}
    (φ ψ : Matrix (Fin n) (Fin n) S)
    (hφψ : φ * ψ = w • (1 : Matrix (Fin n) (Fin n) S))
    (hψφ : ψ * φ = w • (1 : Matrix (Fin n) (Fin n) S)) :
    (LinearMap.toMatrix (Pi.basisFun S (Fin n)) (Pi.basisFun S (Fin n))
        (matrixFactorizationOfMatrices φ ψ hφψ hψφ).obj.d₀.hom.hom).det *
      (LinearMap.toMatrix (Pi.basisFun S (Fin n)) (Pi.basisFun S (Fin n))
        (matrixFactorizationOfMatrices φ ψ hφψ hψφ).obj.d₁.hom.hom).det =
      w ^ n := by
  have h := determinant_power_of_matrixFactorization
    (matrixFactorizationOfMatrices φ ψ hφψ hψφ)
    (Pi.basisFun S (Fin n)) (Pi.basisFun S (Fin n))
  rwa [Fintype.card_fin] at h

end DeterminantAndMatrixConstructor

section ConcreteWitnesses

private theorem mvPowerSeries_X_ne_zero (i : Fin 2) :
    (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  simp [MvPowerSeries.coeff_X] at hc

/-- The nodal potential `X 0 * X 1` in `MvPowerSeries (Fin 2) ℚ` is a nonzerodivisor. -/
theorem nodalPotential_mem_nonZeroDivisors :
    (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) ∈
      nonZeroDivisors (MvPowerSeries (Fin 2) ℚ) := by
  apply mem_nonZeroDivisors_of_ne_zero
  exact mul_ne_zero (mvPowerSeries_X_ne_zero 0) (mvPowerSeries_X_ne_zero 1)

/-- The rank-one matrix factorization `(X₀, X₁)` of the nodal potential `X₀ * X₁` over
`MvPowerSeries (Fin 2) ℚ`. -/
noncomputable def nodalRankOneFactorization :
    TauCeti.MatrixFactorization (MvPowerSeries (Fin 2) ℚ)
      (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X 1) :=
  TauCeti.MatrixFactorization.rankOne
    (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ)
    (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℚ)
    rfl

/-- Unfolding lemma for `nodalRankOneFactorization`. -/
theorem nodalRankOneFactorization_def :
    nodalRankOneFactorization =
      TauCeti.MatrixFactorization.rankOne
        (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ)
        (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℚ)
        rfl := by
  rfl

/-- The nodal rank-one factorization admits an exact 2-periodic free resolution over the nodal
hypersurface ring `MvPowerSeries (Fin 2) ℚ ⧸ (X₀ * X₁)`. -/
theorem nodalRankOneFactorization_twoPeriodicFreeResolution :
    let w : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0 * MvPowerSeries.X 1
    let Xbar := (baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
      nodalRankOneFactorization
    Module.Free (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {w}) Xbar.obj.X₀ ∧
      Module.Free (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {w}) Xbar.obj.X₁ ∧
      Function.Exact Xbar.obj.d₁.hom.hom Xbar.obj.d₀.hom.hom ∧
      Function.Exact Xbar.obj.d₀.hom.hom Xbar.obj.d₁.hom.hom ∧
      Function.Exact Xbar.obj.d₀.hom.hom (cokernelQuotMk Xbar) ∧
      Function.Surjective (cokernelQuotMk Xbar) := by
  dsimp only
  have hfree₀ : Module.Free (MvPowerSeries (Fin 2) ℚ) nodalRankOneFactorization.obj.X₀ := by
    change Module.Free (MvPowerSeries (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ)
    infer_instance
  have hfree₁ : Module.Free (MvPowerSeries (Fin 2) ℚ) nodalRankOneFactorization.obj.X₁ := by
    change Module.Free (MvPowerSeries (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ)
    infer_instance
  exact twoPeriodicFreeResolution_of_nonZeroDivisor nodalPotential_mem_nonZeroDivisors
    nodalRankOneFactorization

private theorem isRegularLocalRing_mvPowerSeries_fin_two_rat :
    IsRegularLocalRing (MvPowerSeries (Fin 2) ℚ) := by
  have : IsRegularLocalRing (MvPowerSeries (Fin 0) ℚ) :=
    IsRegularLocalRing.of_ringEquiv
      (MvPowerSeries.isEmptyEquiv (Fin 0) ℚ).toRingEquiv.symm
  have : IsRegularLocalRing (MvPowerSeries (Fin 1) ℚ) :=
    IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv ℚ 0).toRingEquiv.symm
  exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv ℚ 1).toRingEquiv.symm

private theorem nodalQuotient_isCohenMacaulay_rat :
    TauCeti.Ring.IsCohenMacaulay
      (MvPowerSeries (Fin 2) ℚ ⧸
        Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)}) := by
  have : IsRegularLocalRing (MvPowerSeries (Fin 2) ℚ) :=
    isRegularLocalRing_mvPowerSeries_fin_two_rat
  let w : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0 * MvPowerSeries.X 1
  have hnot : ¬ IsUnit w := fun hu ↦ by
    have h0 : MvPowerSeries.constantCoeff w = 0 := by
      simp [w, MvPowerSeries.constantCoeff_X]
    have hu0 : IsUnit (MvPowerSeries.constantCoeff w) :=
      hu.map (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℚ))
    rw [h0] at hu0
    exact not_isUnit_zero hu0
  have hne : Ideal.span {w} ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hnot
  have : Nontrivial (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {w}) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {w}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {w})) Ideal.Quotient.mk_surjective
  exact isCohenMacaulay_quotient_span_singleton w

/-- Example of the local hypersurface bridge:
the nodal power-series hypersurface is Cohen–Macaulay and the reduced cokernel of
`nodalRankOneFactorization` is Gorenstein projective. -/
theorem nodalRankOneFactorization_hypersurface_cohenMacaulay_gorensteinProjective :
    let w : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0 * MvPowerSeries.X 1
    TauCeti.Ring.IsCohenMacaulay (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {w}) ∧
      TauCeti.IsGorensteinProjective (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {w})
        (TauCeti.MatrixFactorization.cokernelFunctor.obj
          ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
            nodalRankOneFactorization)).obj := by
  dsimp only
  exact ⟨nodalQuotient_isCohenMacaulay_rat,
    isGorensteinProjective_cokernelFunctor_obj_baseChangeFunctor_obj
      nodalPotential_mem_nonZeroDivisors nodalRankOneFactorization⟩

/-- The concrete cokernel of `nodalRankOneFactorization` is nontrivial. -/
theorem nodalRankOneFactorization_cokernel_nontrivial :
    Nontrivial (cokernelModuleOfMatrixFactorization nodalRankOneFactorization) := by
  refine (rankOneCokernelEquiv
    (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ)
    (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℚ) rfl).toEquiv.nontrivial_congr.mpr ?_
  refine ⟨⟨Ideal.Quotient.mk _ 0, Ideal.Quotient.mk _ 1, ?_⟩⟩
  intro h
  have hmem : (1 : MvPowerSeries (Fin 2) ℚ) ∈
      Ideal.span {(MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact h.symm
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨f, hf⟩
  have h0 := congrArg (MvPowerSeries.constantCoeff) hf
  simp [MvPowerSeries.constantCoeff_X] at h0

/-- Matrix product identity `!![2, 1; 1, 2] * !![2, -1; -1, 2] = 3 • 1` over `ℤ`. -/
theorem intTwoByTwo_mul_right :
    !![(2 : ℤ), 1; 1, 2] * !![(2 : ℤ), -1; -1, 2] = (3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix product identity `!![2, -1; -1, 2] * !![2, 1; 1, 2] = 3 • 1` over `ℤ`. -/
theorem intTwoByTwo_mul_left :
    !![(2 : ℤ), -1; -1, 2] * !![(2 : ℤ), 1; 1, 2] = (3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear in
/-- Concrete `2 × 2` matrix factorization of `3` over `ℤ` given by `!![2, 1; 1, 2]` and
`!![2, -1; -1, 2]`. -/
@[expose]
noncomputable def intTwoByTwoMatrixFactorization :
    TauCeti.MatrixFactorization ℤ (3 : ℤ) :=
  matrixFactorizationOfMatrices !![(2 : ℤ), 1; 1, 2] !![(2 : ℤ), -1; -1, 2]
    intTwoByTwo_mul_right intTwoByTwo_mul_left

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear in
/-- Determinant power witness for `intTwoByTwoMatrixFactorization`: `det(φ) * det(ψ) = 3 ^ 2 = 9`.
-/
theorem intTwoByTwoMatrixFactorization_det_mul :
    (LinearMap.toMatrix (Pi.basisFun ℤ (Fin 2)) (Pi.basisFun ℤ (Fin 2))
        intTwoByTwoMatrixFactorization.obj.d₀.hom.hom).det *
      (LinearMap.toMatrix (Pi.basisFun ℤ (Fin 2)) (Pi.basisFun ℤ (Fin 2))
        intTwoByTwoMatrixFactorization.obj.d₁.hom.hom).det = (3 : ℤ) ^ 2 ∧
      (3 : ℤ) ^ 2 = 9 := by
  refine ⟨?_, by norm_num⟩
  exact determinant_power_of_matrixFactorizationOfMatrices
    !![(2 : ℤ), 1; 1, 2] !![(2 : ℤ), -1; -1, 2]
    intTwoByTwo_mul_right intTwoByTwo_mul_left

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear in
/-- Concrete positive witness: `intTwoByTwoMatrixFactorization` induces an exact 2-periodic free
resolution over `ℤ ⧸ Ideal.span {(3 : ℤ)}`. -/
theorem intTwoByTwoMatrixFactorization_twoPeriodicFreeResolution :
    let Xbar := (baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {(3 : ℤ)}))).obj
      intTwoByTwoMatrixFactorization
    Module.Free (ℤ ⧸ Ideal.span {(3 : ℤ)}) Xbar.obj.X₀ ∧
      Module.Free (ℤ ⧸ Ideal.span {(3 : ℤ)}) Xbar.obj.X₁ ∧
      Function.Exact Xbar.obj.d₁.hom.hom Xbar.obj.d₀.hom.hom ∧
      Function.Exact Xbar.obj.d₀.hom.hom Xbar.obj.d₁.hom.hom ∧
      Function.Exact Xbar.obj.d₀.hom.hom (cokernelQuotMk Xbar) ∧
      Function.Surjective (cokernelQuotMk Xbar) := by
  dsimp only
  have h3 : (3 : ℤ) ∈ nonZeroDivisors ℤ := mem_nonZeroDivisors_of_ne_zero (by norm_num)
  have hfree₀ : Module.Free ℤ intTwoByTwoMatrixFactorization.obj.X₀ := by
    change Module.Free ℤ (Fin 2 → ℤ)
    infer_instance
  have hfree₁ : Module.Free ℤ intTwoByTwoMatrixFactorization.obj.X₁ := by
    change Module.Free ℤ (Fin 2 → ℤ)
    infer_instance
  exact twoPeriodicFreeResolution_of_nonZeroDivisor h3 intTwoByTwoMatrixFactorization

/-- Negative sharpness witness: quotienting `MvPowerSeries (Fin 2) ℚ` by the unit potential `1`
does not yield a local hypersurface ring. -/
theorem not_isLocalRing_mvPowerSeries_quotient_span_one :
    ¬ IsLocalRing (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {(1 : MvPowerSeries (Fin 2) ℚ)}) := by
  intro h
  have htop : Ideal.span {(1 : MvPowerSeries (Fin 2) ℚ)} = ⊤ :=
    Ideal.span_singleton_eq_top.mpr isUnit_one
  exact (Ideal.Quotient.nontrivial_iff.mp h.toNontrivial) htop

/-- Negative sharpness witness: the zero potential `0` is not a nonzerodivisor in `ℤ`, so the
regular-element hypothesis in Eisenbud's 2-periodic resolution theorems cannot be dropped. -/
theorem zero_not_mem_nonZeroDivisors_int : (0 : ℤ) ∉ nonZeroDivisors ℤ := by
  intro h
  have h1 : (1 : ℤ) = 0 := (mem_nonZeroDivisors_iff.mp h).1 1 (zero_mul 1)
  exact one_ne_zero h1

end ConcreteWitnesses

end RingTheory.MatrixFactorizationInterop
