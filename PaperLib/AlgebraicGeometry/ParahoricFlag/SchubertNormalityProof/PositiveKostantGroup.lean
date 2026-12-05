/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.PositiveKostant
public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.WeightOperatorRelations
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.HopfAlgebra.Antipode

import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Group of Group-Like Elements in the Completed Positive Kostant Form

For a field `k : Type u`, an index type `B : Type` with `[DecidableEq B]`, and a generalized
Cartan matrix `A : Matrix B B ℤ`, this module constructs the group `PosKostantGroupLike A k` of
group-like formal series `∏_{β} u_β` in `∏_{β : B →₀ ℕ} k ⊗[ℤ] posKostantDeg A β`, equipped with
convolution multiplication, unit, and graded antipode inversion.

## Main declarations

* `AlgebraicGeometry.Parahoric.PosKostantGroupLike`: group of group-like formal positive Kostant
  series, equipped with `Group (PosKostantGroupLike A k)`, `one_coeff`, `mul_coeff`, `inv_coeff`.
* `AlgebraicGeometry.Parahoric.posKostantDegOne`, `AlgebraicGeometry.Parahoric.posKostantDegCast`,
  `AlgebraicGeometry.Parahoric.posKostantComulK`, `AlgebraicGeometry.Parahoric.posKostantMulK`,
  `AlgebraicGeometry.Parahoric.posKostantAntipodeK`,
  `AlgebraicGeometry.Parahoric.posKostantCounitK`: base-changed graded Hopf algebra operations.
-/

public section

open scoped DirectSum TensorProduct

namespace AlgebraicGeometry.Parahoric

open TauCeti TauCeti.UniversalEnvelopingAlgebra

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

section BaseChangeGradedHopf

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ) (k : Type u) [Field k]

/-- Multiplicative identity `1` in `posKostantDeg A 0`. -/
noncomputable def posKostantDegOne : posKostantDeg A 0 :=
  ⟨1, (mem_posKostantDeg_iff A 0 1).mpr (by
    simpa [natToIntRootDeg_zero] using SetLike.one_mem_graded (serreUEADeg A))⟩

@[simp]
theorem coe_posKostantDegOne :
    ((posKostantDegOne A : posKostantDeg A 0) : SerreUEA A) = 1 := by
  rw [posKostantDegOne]; rfl

@[simp]
theorem posKostantCounit_posKostantDegOne :
    posKostantCounit A (posKostantDegOne A) = 1 := by
  have hq : ((posKostantCounit A (posKostantDegOne A) : ℤ) : ℚ) = 1 := by
    rw [intCast_posKostantCounit, coe_posKostantDegOne, Bialgebra.counit_one]
  exact_mod_cast hq

@[simp]
theorem posKostantComulComponent_posKostantDegOne :
    posKostantComulComponent A 0 0
        ⟨(posKostantDegOne A).1, by simp⟩ =
      posKostantDegOne A ⊗ₜ[ℤ] posKostantDegOne A := by
  apply posKostantDegTensorMap_injective A 0 0
  rw [posKostantDegTensorMap_comulComponent, posKostantDegTensorMap_tmul, coe_posKostantDegOne]
  have h1 : Coalgebra.comul (R := ℚ) (1 : SerreUEA A) = 1 ⊗ₜ[ℚ] 1 := by
    rw [← Bialgebra.comulAlgHom_apply (R := ℚ), map_one]; rfl
  rw [h1, TensorProduct.map_tmul,
    serreUEAProj_of_mem A (by simpa [natToIntRootDeg_zero] using SetLike.one_mem_graded _)]

/-- Cast equivalence along equal degrees for `posKostantDeg A`. -/
noncomputable def posKostantDegCast {β₁ β₂ : B →₀ ℕ} (h : β₁ = β₂) :
    posKostantDeg A β₁ ≃ₗ[ℤ] posKostantDeg A β₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_posKostantDegCast {β₁ β₂ : B →₀ ℕ} (h : β₁ = β₂) (x : posKostantDeg A β₁) :
    ((posKostantDegCast A h x : posKostantDeg A β₂) : SerreUEA A) = (x : SerreUEA A) := by
  subst h; rfl

@[simp]
theorem posKostantDegCast_refl (β : B →₀ ℕ) (h : β = β) :
    posKostantDegCast A h = LinearEquiv.refl ℤ (posKostantDeg A β) := by
  ext; rfl

/-- Base-changed graded comultiplication component over `k`. -/
noncomputable def posKostantComulK (β₁ β₂ : B →₀ ℕ) :
    (k ⊗[ℤ] posKostantDeg A (β₁ + β₂)) →ₗ[k]
      ((k ⊗[ℤ] posKostantDeg A β₁) ⊗[k] (k ⊗[ℤ] posKostantDeg A β₂)) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
      (posKostantDeg A β₁) (posKostantDeg A β₂)).toLinearMap.comp
    ((posKostantComulComponent A β₁ β₂).baseChange k)

/-- Base-changed graded multiplication component over `k`. -/
noncomputable def posKostantMulK (β₁ β₂ : B →₀ ℕ) :
    ((k ⊗[ℤ] posKostantDeg A β₁) ⊗[k] (k ⊗[ℤ] posKostantDeg A β₂)) →ₗ[k]
      (k ⊗[ℤ] posKostantDeg A (β₁ + β₂)) :=
  ((posKostantMulComponent A β₁ β₂).baseChange k).comp
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
      (posKostantDeg A β₁) (posKostantDeg A β₂)).symm.toLinearMap

/-- Base-changed graded antipode component over `k`. -/
noncomputable def posKostantAntipodeK (β : B →₀ ℕ) :
    (k ⊗[ℤ] posKostantDeg A β) →ₗ[k] (k ⊗[ℤ] posKostantDeg A β) :=
  (posKostantAntipodeComponent A β).baseChange k

/-- Base-changed graded counit over `k`. -/
noncomputable def posKostantCounitK : (k ⊗[ℤ] posKostantDeg A 0) →ₗ[k] k :=
  (TensorProduct.AlgebraTensorModule.rid ℤ k k).toLinearMap.comp
    ((posKostantCounit A).baseChange k)

@[simp]
theorem posKostantCounitK_tmul (c : k) (x : posKostantDeg A 0) :
    posKostantCounitK A k (c ⊗ₜ[ℤ] x) = ((posKostantCounit A x : ℤ) : k) * c := by
  rw [posKostantCounitK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, zsmul_eq_mul]

@[simp]
theorem posKostantMulK_tmul (β₁ β₂ : B →₀ ℕ) (c₁ c₂ : k)
    (x₁ : posKostantDeg A β₁) (x₂ : posKostantDeg A β₂) :
    posKostantMulK A k β₁ β₂ ((c₁ ⊗ₜ[ℤ] x₁) ⊗ₜ[k] (c₂ ⊗ₜ[ℤ] x₂)) =
      (c₁ * c₂) ⊗ₜ[ℤ] posKostantMulComponent A β₁ β₂ (x₁ ⊗ₜ[ℤ] x₂) := by
  rw [posKostantMulK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
    LinearMap.baseChange_tmul]

@[simp]
theorem posKostantAntipodeK_tmul (β : B →₀ ℕ) (c : k) (x : posKostantDeg A β) :
    posKostantAntipodeK A k β (c ⊗ₜ[ℤ] x) = c ⊗ₜ[ℤ] posKostantAntipodeComponent A β x := by
  rw [posKostantAntipodeK, LinearMap.baseChange_tmul]

@[simp]
theorem posKostantComulK_tmul (β₁ β₂ : B →₀ ℕ) (c : k) (y : posKostantDeg A (β₁ + β₂)) :
    posKostantComulK A k β₁ β₂ (c ⊗ₜ[ℤ] y) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
        (posKostantDeg A β₁) (posKostantDeg A β₂))
        (c ⊗ₜ[ℤ] posKostantComulComponent A β₁ β₂ y) := by
  rw [posKostantComulK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.baseChange_tmul]

private theorem posKostantComulK_smul_tmul (β₁ β₂ : B →₀ ℕ) (c : k)
    (y : posKostantDeg A (β₁ + β₂)) :
    posKostantComulK A k β₁ β₂ (c ⊗ₜ[ℤ] y) =
      c • (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
        (posKostantDeg A β₁) (posKostantDeg A β₂)).toLinearMap
        ((1 : k) ⊗ₜ[ℤ] posKostantComulComponent A β₁ β₂ y) := by
  rw [show c ⊗ₜ[ℤ] y = c • ((1 : k) ⊗ₜ[ℤ] y) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]; rfl

private theorem posKostantDegZeroEquiv_counit (x : posKostantDeg A 0) :
    x = posKostantCounit A x • posKostantDegOne A := by
  obtain ⟨z, rfl⟩ := (posKostantDegZeroEquiv A).symm.surjective x
  have hc : posKostantCounit A ((posKostantDegZeroEquiv A).symm z) = z := by
    have hq : ((posKostantCounit A ((posKostantDegZeroEquiv A).symm z) : ℤ) : ℚ) = (z : ℚ) := by
      rw [intCast_posKostantCounit, posKostantDegZeroEquiv_symm_coe, map_smul,
        Bialgebra.counit_one, smul_eq_mul, mul_one]
    exact_mod_cast hq
  rw [hc]
  apply posKostantDegVal_injective A 0
  rw [posKostantDegVal_apply, posKostantDegVal_apply, posKostantDegZeroEquiv_symm_coe,
    Submodule.coe_smul_of_tower, AddSubgroupClass.coe_zsmul, coe_posKostantDegOne,
    Int.cast_smul_eq_zsmul]

/-- Every element of `k ⊗[ℤ] posKostantDeg A 0` is
`posKostantCounitK A k x ⊗ₜ posKostantDegOne A`. -/
theorem eq_tmul_posKostantDegOne (x : k ⊗[ℤ] posKostantDeg A 0) :
    x = posKostantCounitK A k x ⊗ₜ[ℤ] posKostantDegOne A := by
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    conv_lhs => rw [posKostantDegZeroEquiv_counit A y]
    rw [← TensorProduct.smul_tmul (R := ℤ), zsmul_eq_mul, posKostantCounitK_tmul, mul_comm]
  | add a b ha hb =>
    rw [map_add, TensorProduct.add_tmul, ← ha, ← hb]

private theorem posKostantMulComponent_assoc (β₁ β₂ β₃ : B →₀ ℕ)
    (x₁ : posKostantDeg A β₁) (x₂ : posKostantDeg A β₂) (x₃ : posKostantDeg A β₃) :
    posKostantMulComponent A (β₁ + β₂) β₃
        (posKostantMulComponent A β₁ β₂ (x₁ ⊗ₜ[ℤ] x₂) ⊗ₜ[ℤ] x₃) =
      posKostantDegCast A (add_assoc β₁ β₂ β₃).symm
        (posKostantMulComponent A β₁ (β₂ + β₃)
          (x₁ ⊗ₜ[ℤ] posKostantMulComponent A β₂ β₃ (x₂ ⊗ₜ[ℤ] x₃))) := by
  apply posKostantDegVal_injective A (β₁ + β₂ + β₃)
  simp [posKostantMulComponent_tmul, mul_assoc]

private theorem posKostantMulComponent_one_left (β : B →₀ ℕ) (x : posKostantDeg A β) :
    posKostantMulComponent A 0 β (posKostantDegOne A ⊗ₜ[ℤ] x) =
      posKostantDegCast A (zero_add β).symm x := by
  apply posKostantDegVal_injective A (0 + β)
  simp

private theorem posKostantMulComponent_one_right (β : B →₀ ℕ) (x : posKostantDeg A β) :
    posKostantMulComponent A β 0 (x ⊗ₜ[ℤ] posKostantDegOne A) =
      posKostantDegCast A (add_zero β).symm x := by
  apply posKostantDegVal_injective A (β + 0)
  simp

private theorem posKostantMulK_assoc (β₁ β₂ β₃ : B →₀ ℕ)
    (a : k ⊗[ℤ] posKostantDeg A β₁) (b : k ⊗[ℤ] posKostantDeg A β₂)
    (c : k ⊗[ℤ] posKostantDeg A β₃) :
    posKostantMulK A k (β₁ + β₂) β₃ (posKostantMulK A k β₁ β₂ (a ⊗ₜ[k] b) ⊗ₜ[k] c) =
      (posKostantDegCast A (add_assoc β₁ β₂ β₃).symm).toLinearMap.baseChange k
        (posKostantMulK A k β₁ (β₂ + β₃)
          (a ⊗ₜ[k] posKostantMulK A k β₂ β₃ (b ⊗ₜ[k] c))) := by
  induction a using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  | tmul ca xa =>
    induction b using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h₁, h₂]
    | tmul cb xb =>
      induction c using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | tmul cc xc =>
        simp only [posKostantMulK_tmul, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
          mul_assoc, posKostantMulComponent_assoc]

@[simp]
theorem posKostantMulK_one_left (β : B →₀ ℕ) (x : k ⊗[ℤ] posKostantDeg A β) :
    posKostantMulK A k 0 β (((1 : k) ⊗ₜ[ℤ] posKostantDegOne A) ⊗ₜ[k] x) =
      (posKostantDegCast A (zero_add β).symm).toLinearMap.baseChange k x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  | tmul c y =>
    simp [posKostantMulComponent_one_left]

@[simp]
theorem posKostantMulK_one_right (β : B →₀ ℕ) (x : k ⊗[ℤ] posKostantDeg A β) :
    posKostantMulK A k β 0 (x ⊗ₜ[k] ((1 : k) ⊗ₜ[ℤ] posKostantDegOne A)) =
      (posKostantDegCast A (add_zero β).symm).toLinearMap.baseChange k x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  | tmul c y =>
    simp [posKostantMulComponent_one_right]

private noncomputable def tensorProdMul {γ₁ γ₂ γ₁' γ₂' δ₁ δ₂ : B →₀ ℕ}
    (h₁ : γ₁ + γ₁' = δ₁) (h₂ : γ₂ + γ₂' = δ₂) :
    ((posKostantDeg A γ₁ ⊗[ℤ] posKostantDeg A γ₂) ⊗[ℤ]
        (posKostantDeg A γ₁' ⊗[ℤ] posKostantDeg A γ₂')) →ₗ[ℤ]
      (posKostantDeg A δ₁ ⊗[ℤ] posKostantDeg A δ₂) :=
  (TensorProduct.map
    ((posKostantDegCast A h₁).toLinearMap.comp (posKostantMulComponent A γ₁ γ₁'))
    ((posKostantDegCast A h₂).toLinearMap.comp (posKostantMulComponent A γ₂ γ₂'))).comp
      (TensorProduct.tensorTensorTensorComm ℤ (posKostantDeg A γ₁) (posKostantDeg A γ₂)
        (posKostantDeg A γ₁') (posKostantDeg A γ₂')).toLinearMap

@[simp]
private theorem tensorProdMul_tmul {γ₁ γ₂ γ₁' γ₂' δ₁ δ₂ : B →₀ ℕ}
    (h₁ : γ₁ + γ₁' = δ₁) (h₂ : γ₂ + γ₂' = δ₂)
    (a₁ : posKostantDeg A γ₁) (a₂ : posKostantDeg A γ₂)
    (b₁ : posKostantDeg A γ₁') (b₂ : posKostantDeg A γ₂') :
    tensorProdMul A h₁ h₂ ((a₁ ⊗ₜ[ℤ] a₂) ⊗ₜ[ℤ] (b₁ ⊗ₜ[ℤ] b₂)) =
      (posKostantDegCast A h₁ (posKostantMulComponent A γ₁ γ₁' (a₁ ⊗ₜ[ℤ] b₁))) ⊗ₜ[ℤ]
        (posKostantDegCast A h₂ (posKostantMulComponent A γ₂ γ₂' (a₂ ⊗ₜ[ℤ] b₂))) := rfl

private theorem posKostantComulComponent_mul_term (δ₁ δ₂ : B →₀ ℕ)
    (p q : (B →₀ ℕ) × (B →₀ ℕ))
    (t₁ : posKostantDeg A p.1 ⊗[ℤ] posKostantDeg A p.2)
    (t₂ : posKostantDeg A q.1 ⊗[ℤ] posKostantDeg A q.2) :
    posKostantDegTensorMap A δ₁ δ₂ (if h : p.1 + q.1 = δ₁ ∧ p.2 + q.2 = δ₂ then
        tensorProdMul A h.1 h.2 (t₁ ⊗ₜ[ℤ] t₂) else 0) =
      (TensorProduct.map (serreUEAProj A (natToIntRootDeg δ₁))
        (serreUEAProj A (natToIntRootDeg δ₂)))
        (posKostantDegTensorMap A p.1 p.2 t₁ * posKostantDegTensorMap A q.1 q.2 t₂) := by
  by_cases h : p.1 + q.1 = δ₁ ∧ p.2 + q.2 = δ₂
  · rw [dite_eq_left h]
    induction t₁ using TensorProduct.inductionOn with
    | add x₁' x₂' hx hy =>
      rw [TensorProduct.add_tmul, (tensorProdMul A h.1 h.2).map_add,
        (posKostantDegTensorMap A δ₁ δ₂).map_add,
        (posKostantDegTensorMap A p.1 p.2).map_add, add_mul,
        (TensorProduct.map (serreUEAProj A (natToIntRootDeg δ₁))
          (serreUEAProj A (natToIntRootDeg δ₂))).map_add, hx, hy]
    | tmul a₁ a₂ =>
      induction t₂ using TensorProduct.inductionOn with
      | add y₁' y₂' hx hy =>
        rw [TensorProduct.tmul_add, (tensorProdMul A h.1 h.2).map_add,
          (posKostantDegTensorMap A δ₁ δ₂).map_add,
          (posKostantDegTensorMap A q.1 q.2).map_add, mul_add,
          (TensorProduct.map (serreUEAProj A (natToIntRootDeg δ₁))
            (serreUEAProj A (natToIntRootDeg δ₂))).map_add, hx, hy]
      | tmul b₁ b₂ =>
        have hmul1 : (a₁ : SerreUEA A) * (b₁ : SerreUEA A) ∈
            serreUEADeg A (natToIntRootDeg δ₁) := by
          rw [← h.1, natToIntRootDeg_add]
          exact SetLike.mul_mem_graded ((mem_posKostantDeg_iff A p.1 _).mp a₁.2)
            ((mem_posKostantDeg_iff A q.1 _).mp b₁.2)
        have hmul2 : (a₂ : SerreUEA A) * (b₂ : SerreUEA A) ∈
            serreUEADeg A (natToIntRootDeg δ₂) := by
          rw [← h.2, natToIntRootDeg_add]
          exact SetLike.mul_mem_graded ((mem_posKostantDeg_iff A p.2 _).mp a₂.2)
            ((mem_posKostantDeg_iff A q.2 _).mp b₂.2)
        rw [tensorProdMul_tmul, posKostantDegTensorMap_tmul, coe_posKostantDegCast,
          coe_posKostantDegCast, posKostantMulComponent_tmul, posKostantMulComponent_tmul,
          posKostantDegTensorMap_tmul, posKostantDegTensorMap_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          serreUEAProj_of_mem A hmul1, serreUEAProj_of_mem A hmul2]
  · rw [dite_eq_right h, map_zero]
    induction t₁ using TensorProduct.inductionOn with
    | add x₁' x₂' hx hy =>
      rw [LinearMap.map_add, add_mul, LinearMap.map_add, ← hx, ← hy, add_zero]
    | tmul a₁ a₂ =>
      induction t₂ using TensorProduct.inductionOn with
      | add y₁' y₂' hx hy =>
        rw [LinearMap.map_add, mul_add, LinearMap.map_add, ← hx, ← hy, add_zero]
      | tmul b₁ b₂ =>
        rw [posKostantDegTensorMap_tmul, posKostantDegTensorMap_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul]
        have hmul1 : (a₁ : SerreUEA A) * (b₁ : SerreUEA A) ∈
            serreUEADeg A (natToIntRootDeg (p.1 + q.1)) := by
          rw [natToIntRootDeg_add]
          exact SetLike.mul_mem_graded ((mem_posKostantDeg_iff A p.1 _).mp a₁.2)
            ((mem_posKostantDeg_iff A q.1 _).mp b₁.2)
        have hmul2 : (a₂ : SerreUEA A) * (b₂ : SerreUEA A) ∈
            serreUEADeg A (natToIntRootDeg (p.2 + q.2)) := by
          rw [natToIntRootDeg_add]
          exact SetLike.mul_mem_graded ((mem_posKostantDeg_iff A p.2 _).mp a₂.2)
            ((mem_posKostantDeg_iff A q.2 _).mp b₂.2)
        by_cases h1 : p.1 + q.1 = δ₁
        · have h2 : p.2 + q.2 ≠ δ₂ := fun h2 ↦ h ⟨h1, h2⟩
          rw [serreUEAProj_of_mem_ne A hmul2 (fun hc ↦ h2 (natToIntRootDeg_injective hc)),
            TensorProduct.tmul_zero]
        · rw [serreUEAProj_of_mem_ne A hmul1 (fun hc ↦ h1 (natToIntRootDeg_injective hc)),
            TensorProduct.zero_tmul]

private theorem posKostantComulComponent_mul (β₁ β₂ δ₁ δ₂ : B →₀ ℕ)
    (hsum : β₁ + β₂ = δ₁ + δ₂) (x₁ : posKostantDeg A β₁) (x₂ : posKostantDeg A β₂) :
    posKostantComulComponent A δ₁ δ₂ (posKostantDegCast A hsum
        (posKostantMulComponent A β₁ β₂ (x₁ ⊗ₜ[ℤ] x₂))) =
      ∑ p ∈ (Finset.antidiagonal β₁).attach, ∑ q ∈ (Finset.antidiagonal β₂).attach,
        if h : p.1.1 + q.1.1 = δ₁ ∧ p.1.2 + q.1.2 = δ₂ then
          tensorProdMul A h.1 h.2
            ((posKostantComulComponent A p.1.1 p.1.2
                (posKostantDegCast A (Finset.mem_antidiagonal.mp p.2).symm x₁)) ⊗ₜ[ℤ]
              (posKostantComulComponent A q.1.1 q.1.2
                (posKostantDegCast A (Finset.mem_antidiagonal.mp q.2).symm x₂)))
        else 0 := by
  classical
  apply posKostantDegTensorMap_injective A δ₁ δ₂
  rw [posKostantDegTensorMap_comulComponent, coe_posKostantDegCast,
    posKostantMulComponent_tmul, Bialgebra.comul_mul]
  have hproj_sum : ∀ (γ : B →₀ ℕ) (x : posKostantDeg A γ),
      Coalgebra.comul (R := ℚ) (x : SerreUEA A) =
        ∑ p ∈ Finset.antidiagonal γ,
          (TensorProduct.map (serreUEAProj A (natToIntRootDeg p.1))
            (serreUEAProj A (natToIntRootDeg p.2)))
            (Coalgebra.comul (R := ℚ) (x : SerreUEA A)) := by
    intro γ x
    have h := congrArg (posKostantTensorMap A) (posKostantComul_eq_sum_antidiagonal A γ x)
    rw [posKostantTensorMap_posKostantComul, map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    have hcomm : ∀ t : posKostantSubring A ⊗[ℤ] posKostantSubring A,
        posKostantTensorMap A
            ((TensorProduct.map (posKostantDeg A p.1).subtype (posKostantDeg A p.2).subtype)
              ((TensorProduct.map (posKostantProj A p.1) (posKostantProj A p.2)) t)) =
          (TensorProduct.map (serreUEAProj A (natToIntRootDeg p.1))
            (serreUEAProj A (natToIntRootDeg p.2))) (posKostantTensorMap A t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul a b => simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hcomm, posKostantTensorMap_posKostantComul]
  rw [map_sum]
  conv_lhs =>
    rw [hproj_sum β₁ x₁, hproj_sum β₂ x₂, Finset.sum_mul, map_sum]
    arg 2; ext p
    rw [Finset.mul_sum, map_sum]
  rw [← Finset.sum_attach (Finset.antidiagonal β₁)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum, ← Finset.sum_attach (Finset.antidiagonal β₂)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [posKostantComulComponent_mul_term, posKostantDegTensorMap_comulComponent,
    posKostantDegTensorMap_comulComponent, coe_posKostantDegCast, coe_posKostantDegCast]

private theorem posKostantComulK_mul_comm {γ₁ γ₂ γ₁' γ₂' δ₁ δ₂ : B →₀ ℕ}
    (h₁ : γ₁ + γ₁' = δ₁) (h₂ : γ₂ + γ₂' = δ₂) (ca cb : k)
    (t₁ : posKostantDeg A γ₁ ⊗[ℤ] posKostantDeg A γ₂)
    (t₂ : posKostantDeg A γ₁' ⊗[ℤ] posKostantDeg A γ₂') :
    (ca * cb) • (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
      (posKostantDeg A δ₁) (posKostantDeg A δ₂))
      ((1 : k) ⊗ₜ[ℤ] tensorProdMul A h₁ h₂ (t₁ ⊗ₜ[ℤ] t₂)) =
    ((TensorProduct.map
        ((posKostantDegCast A h₁).toLinearMap.baseChange k ∘ₗ posKostantMulK A k γ₁ γ₁')
        ((posKostantDegCast A h₂).toLinearMap.baseChange k ∘ₗ posKostantMulK A k γ₂ γ₂')).comp
      (TensorProduct.tensorTensorTensorComm k
        (k ⊗[ℤ] posKostantDeg A γ₁) (k ⊗[ℤ] posKostantDeg A γ₂)
        (k ⊗[ℤ] posKostantDeg A γ₁') (k ⊗[ℤ] posKostantDeg A γ₂')).toLinearMap)
      ((ca • (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
          (posKostantDeg A γ₁) (posKostantDeg A γ₂)) ((1 : k) ⊗ₜ[ℤ] t₁)) ⊗ₜ[k]
        (cb • (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
          (posKostantDeg A γ₁') (posKostantDeg A γ₂')) ((1 : k) ⊗ₜ[ℤ] t₂))) := by
  let Dδ := (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
    (posKostantDeg A δ₁) (posKostantDeg A δ₂)).toLinearMap
  let D₁ := (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
    (posKostantDeg A γ₁) (posKostantDeg A γ₂)).toLinearMap
  let D₂ := (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
    (posKostantDeg A γ₁') (posKostantDeg A γ₂')).toLinearMap
  let M : ((k ⊗[ℤ] posKostantDeg A γ₁) ⊗[k] (k ⊗[ℤ] posKostantDeg A γ₂)) ⊗[k]
      ((k ⊗[ℤ] posKostantDeg A γ₁') ⊗[k] (k ⊗[ℤ] posKostantDeg A γ₂')) →ₗ[k]
      (k ⊗[ℤ] posKostantDeg A δ₁) ⊗[k] (k ⊗[ℤ] posKostantDeg A δ₂) :=
    (TensorProduct.map
        ((posKostantDegCast A h₁).toLinearMap.baseChange k ∘ₗ posKostantMulK A k γ₁ γ₁')
        ((posKostantDegCast A h₂).toLinearMap.baseChange k ∘ₗ posKostantMulK A k γ₂ γ₂')).comp
      (TensorProduct.tensorTensorTensorComm k
        (k ⊗[ℤ] posKostantDeg A γ₁) (k ⊗[ℤ] posKostantDeg A γ₂)
        (k ⊗[ℤ] posKostantDeg A γ₁') (k ⊗[ℤ] posKostantDeg A γ₂')).toLinearMap
  change (ca * cb) • Dδ ((1 : k) ⊗ₜ[ℤ] tensorProdMul A h₁ h₂ (t₁ ⊗ₜ[ℤ] t₂)) =
    M ((ca • D₁ ((1 : k) ⊗ₜ[ℤ] t₁)) ⊗ₜ[k] (cb • D₂ ((1 : k) ⊗ₜ[ℤ] t₂)))
  induction t₁ using TensorProduct.inductionOn with
  | add u₁ u₂ hx hy =>
    simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, smul_add, hx, hy]
  | tmul a₁ a₂ =>
    induction t₂ using TensorProduct.inductionOn with
    | add v₁ v₂ hx hy =>
      simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
    | tmul b₁ b₂ =>
      simp only [Dδ, D₁, D₂, M, tensorProdMul_tmul, LinearEquiv.coe_toLinearMap,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        TensorProduct.smul_tmul', LinearMap.comp_apply,
        TensorProduct.tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, posKostantMulK_tmul, LinearMap.baseChange_tmul,
        mul_one, smul_eq_mul]

private theorem posKostantComulK_degCast_tmul {γ₁ γ₂ γ : B →₀ ℕ} (h : γ = γ₁ + γ₂)
    (c : k) (x : posKostantDeg A γ) :
    posKostantComulK A k γ₁ γ₂ ((posKostantDegCast A h).toLinearMap.baseChange k (c ⊗ₜ[ℤ] x)) =
      c • (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
        (posKostantDeg A γ₁) (posKostantDeg A γ₂))
        ((1 : k) ⊗ₜ[ℤ] posKostantComulComponent A γ₁ γ₂ (posKostantDegCast A h x)) := by
  rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
  exact posKostantComulK_smul_tmul A k γ₁ γ₂ c _

private theorem posKostantComulK_mul_term {p₁ q₁ p₂ q₂ β₁ β₂ δ₁ δ₂ : B →₀ ℕ}
    (hp : p₁ + p₂ = β₁) (hq : q₁ + q₂ = β₂) (h1 : p₁ + q₁ = δ₁) (h2 : p₂ + q₂ = δ₂)
    (ca cb : k) (xa : posKostantDeg A β₁) (xb : posKostantDeg A β₂) :
    (ca * cb) • (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
        (posKostantDeg A δ₁) (posKostantDeg A δ₂)).toLinearMap
        ((1 : k) ⊗ₜ[ℤ] tensorProdMul A h1 h2
          (posKostantComulComponent A p₁ p₂ (posKostantDegCast A hp.symm xa) ⊗ₜ[ℤ]
            posKostantComulComponent A q₁ q₂ (posKostantDegCast A hq.symm xb))) =
      ((TensorProduct.map
          ((posKostantDegCast A h1).toLinearMap.baseChange k ∘ₗ posKostantMulK A k p₁ q₁)
          ((posKostantDegCast A h2).toLinearMap.baseChange k ∘ₗ posKostantMulK A k p₂ q₂)).comp
        (TensorProduct.tensorTensorTensorComm k
          (k ⊗[ℤ] posKostantDeg A p₁) (k ⊗[ℤ] posKostantDeg A p₂)
          (k ⊗[ℤ] posKostantDeg A q₁) (k ⊗[ℤ] posKostantDeg A q₂)).toLinearMap)
        ((posKostantComulK A k p₁ p₂ ((posKostantDegCast A hp.symm).toLinearMap.baseChange k
            (ca ⊗ₜ[ℤ] xa))) ⊗ₜ[k]
          (posKostantComulK A k q₁ q₂ ((posKostantDegCast A hq.symm).toLinearMap.baseChange k
            (cb ⊗ₜ[ℤ] xb)))) := by
  rw [posKostantComulK_degCast_tmul A k hp.symm ca xa,
    posKostantComulK_degCast_tmul A k hq.symm cb xb]
  exact posKostantComulK_mul_comm A k h1 h2 ca cb
    (posKostantComulComponent A p₁ p₂ (posKostantDegCast A hp.symm xa))
    (posKostantComulComponent A q₁ q₂ (posKostantDegCast A hq.symm xb))

private noncomputable def posKostantComulMulTermLM {β₁ β₂ : B →₀ ℕ} (δ₁ δ₂ : B →₀ ℕ)
    (p : Finset.antidiagonal β₁) (q : Finset.antidiagonal β₂) :
    ((k ⊗[ℤ] posKostantDeg A β₁) ⊗[k] (k ⊗[ℤ] posKostantDeg A β₂)) →ₗ[k]
      ((k ⊗[ℤ] posKostantDeg A δ₁) ⊗[k] (k ⊗[ℤ] posKostantDeg A δ₂)) :=
  if h : p.1.1 + q.1.1 = δ₁ ∧ p.1.2 + q.1.2 = δ₂ then
    ((TensorProduct.map
        ((posKostantDegCast A h.1).toLinearMap.baseChange k ∘ₗ
          posKostantMulK A k p.1.1 q.1.1)
        ((posKostantDegCast A h.2).toLinearMap.baseChange k ∘ₗ
          posKostantMulK A k p.1.2 q.1.2)).comp
      (TensorProduct.tensorTensorTensorComm k
        (k ⊗[ℤ] posKostantDeg A p.1.1) (k ⊗[ℤ] posKostantDeg A p.1.2)
        (k ⊗[ℤ] posKostantDeg A q.1.1) (k ⊗[ℤ] posKostantDeg A q.1.2)).toLinearMap).comp
      (TensorProduct.map
        (posKostantComulK A k p.1.1 p.1.2 ∘ₗ
          (posKostantDegCast A (Finset.mem_antidiagonal.mp p.2).symm).toLinearMap.baseChange k)
        (posKostantComulK A k q.1.1 q.1.2 ∘ₗ
          (posKostantDegCast A (Finset.mem_antidiagonal.mp q.2).symm).toLinearMap.baseChange k))
  else 0

private theorem posKostantComulMulTermLM_apply {β₁ β₂ : B →₀ ℕ} (δ₁ δ₂ : B →₀ ℕ)
    (p : Finset.antidiagonal β₁) (q : Finset.antidiagonal β₂)
    (a : k ⊗[ℤ] posKostantDeg A β₁) (b : k ⊗[ℤ] posKostantDeg A β₂) :
    posKostantComulMulTermLM A k δ₁ δ₂ p q (a ⊗ₜ[k] b) =
      if h : p.1.1 + q.1.1 = δ₁ ∧ p.1.2 + q.1.2 = δ₂ then
        ((TensorProduct.map
            ((posKostantDegCast A h.1).toLinearMap.baseChange k ∘ₗ
              posKostantMulK A k p.1.1 q.1.1)
            ((posKostantDegCast A h.2).toLinearMap.baseChange k ∘ₗ
              posKostantMulK A k p.1.2 q.1.2)).comp
          (TensorProduct.tensorTensorTensorComm k
            (k ⊗[ℤ] posKostantDeg A p.1.1) (k ⊗[ℤ] posKostantDeg A p.1.2)
            (k ⊗[ℤ] posKostantDeg A q.1.1) (k ⊗[ℤ] posKostantDeg A q.1.2)).toLinearMap)
          ((posKostantComulK A k p.1.1 p.1.2
              ((posKostantDegCast A (Finset.mem_antidiagonal.mp p.2).symm).toLinearMap.baseChange
                k a)) ⊗ₜ[k]
            (posKostantComulK A k q.1.1 q.1.2
              ((posKostantDegCast A (Finset.mem_antidiagonal.mp q.2).symm).toLinearMap.baseChange
                k b)))
      else 0 := by
  unfold posKostantComulMulTermLM
  split_ifs with h <;> rfl

private theorem posKostantComulK_mul_sum (β₁ β₂ δ₁ δ₂ : B →₀ ℕ)
    (hsum : β₁ + β₂ = δ₁ + δ₂) (a : k ⊗[ℤ] posKostantDeg A β₁)
    (b : k ⊗[ℤ] posKostantDeg A β₂) :
    posKostantComulK A k δ₁ δ₂
        ((posKostantDegCast A hsum).toLinearMap.baseChange k
          (posKostantMulK A k β₁ β₂ (a ⊗ₜ[k] b))) =
      ∑ p ∈ (Finset.antidiagonal β₁).attach, ∑ q ∈ (Finset.antidiagonal β₂).attach,
        posKostantComulMulTermLM A k δ₁ δ₂ p q (a ⊗ₜ[k] b) := by
  let L : ((k ⊗[ℤ] posKostantDeg A β₁) ⊗[k] (k ⊗[ℤ] posKostantDeg A β₂)) →ₗ[k]
      (k ⊗[ℤ] posKostantDeg A δ₁) ⊗[k] (k ⊗[ℤ] posKostantDeg A δ₂) :=
    (posKostantComulK A k δ₁ δ₂).comp
      (((posKostantDegCast A hsum).toLinearMap.baseChange k).comp (posKostantMulK A k β₁ β₂))
  let R : ((k ⊗[ℤ] posKostantDeg A β₁) ⊗[k] (k ⊗[ℤ] posKostantDeg A β₂)) →ₗ[k]
      (k ⊗[ℤ] posKostantDeg A δ₁) ⊗[k] (k ⊗[ℤ] posKostantDeg A δ₂) :=
    ∑ p ∈ (Finset.antidiagonal β₁).attach, ∑ q ∈ (Finset.antidiagonal β₂).attach,
      posKostantComulMulTermLM A k δ₁ δ₂ p q
  suffices hLR : ∀ a b, L (a ⊗ₜ[k] b) = R (a ⊗ₜ[k] b) by
    simpa only [L, R, LinearMap.comp_apply, LinearMap.sum_apply] using hLR a b
  intro a b
  induction a using TensorProduct.inductionOn with
  | tmul ca xa =>
    induction b using TensorProduct.inductionOn with
    | tmul cb xb =>
      let Dδ := (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
        (posKostantDeg A δ₁) (posKostantDeg A δ₂)).toLinearMap
      have hL : L ((ca ⊗ₜ[ℤ] xa) ⊗ₜ[k] (cb ⊗ₜ[ℤ] xb)) =
          (ca * cb) • Dδ ((1 : k) ⊗ₜ[ℤ] posKostantComulComponent A δ₁ δ₂
            (posKostantDegCast A hsum (posKostantMulComponent A β₁ β₂ (xa ⊗ₜ[ℤ] xb)))) := by
        dsimp only [L, LinearMap.comp_apply]
        rw [posKostantMulK_tmul]
        exact posKostantComulK_degCast_tmul A k hsum _ _
      rw [hL, posKostantComulComponent_mul A β₁ β₂ δ₁ δ₂ hsum xa xb,
        TensorProduct.tmul_sum, map_sum Dδ, Finset.smul_sum]
      simp only [R, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [TensorProduct.tmul_sum, map_sum Dδ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [posKostantComulMulTermLM_apply]
      by_cases h : p.1.1 + q.1.1 = δ₁ ∧ p.1.2 + q.1.2 = δ₂
      · simp only [dite_eq_left h]
        exact posKostantComulK_mul_term A k (Finset.mem_antidiagonal.mp p.2)
          (Finset.mem_antidiagonal.mp q.2) h.1 h.2 ca cb xa xb
      · simp only [dite_eq_right h, TensorProduct.tmul_zero, Dδ.map_zero, smul_zero]
    | add b₁ b₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add (R := k), L.map_add, R.map_add, h₁, h₂]
  | add a₁ a₂ h₁ h₂ =>
    rw [TensorProduct.add_tmul (R := k), L.map_add, R.map_add, h₁, h₂]

private theorem posKostantComulK_mul (β₁ β₂ δ₁ δ₂ : B →₀ ℕ)
    (hsum : β₁ + β₂ = δ₁ + δ₂) (a : k ⊗[ℤ] posKostantDeg A β₁)
    (b : k ⊗[ℤ] posKostantDeg A β₂) :
    posKostantComulK A k δ₁ δ₂
        ((posKostantDegCast A hsum).toLinearMap.baseChange k
          (posKostantMulK A k β₁ β₂ (a ⊗ₜ[k] b))) =
      ∑ p ∈ (Finset.antidiagonal β₁).attach, ∑ q ∈ (Finset.antidiagonal β₂).attach,
        if h : p.1.1 + q.1.1 = δ₁ ∧ p.1.2 + q.1.2 = δ₂ then
          ((TensorProduct.map
              ((posKostantDegCast A h.1).toLinearMap.baseChange k ∘ₗ
                posKostantMulK A k p.1.1 q.1.1)
              ((posKostantDegCast A h.2).toLinearMap.baseChange k ∘ₗ
                posKostantMulK A k p.1.2 q.1.2)).comp
            (TensorProduct.tensorTensorTensorComm k
              (k ⊗[ℤ] posKostantDeg A p.1.1) (k ⊗[ℤ] posKostantDeg A p.1.2)
              (k ⊗[ℤ] posKostantDeg A q.1.1) (k ⊗[ℤ] posKostantDeg A q.1.2)).toLinearMap)
            ((posKostantComulK A k p.1.1 p.1.2
                ((posKostantDegCast A (Finset.mem_antidiagonal.mp p.2).symm).toLinearMap.baseChange
                  k a)) ⊗ₜ[k]
              (posKostantComulK A k q.1.1 q.1.2
                ((posKostantDegCast A (Finset.mem_antidiagonal.mp q.2).symm).toLinearMap.baseChange
                  k b)))
        else 0 :=
  (posKostantComulK_mul_sum A k β₁ β₂ δ₁ δ₂ hsum a b).trans (Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun q _ ↦ posKostantComulMulTermLM_apply A k δ₁ δ₂ p q a b)

end BaseChangeGradedHopf
section GroupLikeSeries
variable {B : Type} [DecidableEq B]

/-- The group of group-like formal series in the completed positive Kostant form
`∏_{β : B →₀ ℕ} k ⊗[ℤ] posKostantDeg A β`. -/
@[ext]
structure PosKostantGroupLike (A : Matrix B B ℤ) (k : Type u) [Field k] where
  /-- Homogeneous component of degree `β : B →₀ ℕ`. -/
  coeff : ∀ β : B →₀ ℕ, k ⊗[ℤ] posKostantDeg A β
  /-- Normalization at degree `0`: counit equals `1`. -/
  counit_eq_one : posKostantCounitK A k (coeff 0) = 1
  /-- Group-like property at every bidegree `(β₁, β₂)`. -/
  comul_eq : ∀ β₁ β₂ : B →₀ ℕ,
    posKostantComulK A k β₁ β₂ (coeff (β₁ + β₂)) = coeff β₁ ⊗ₜ[k] coeff β₂

namespace PosKostantGroupLike

/-- Composition of two base-changed `posKostantDegCast` equivalences. -/
theorem posKostantDegCast_baseChange_comp (A : Matrix B B ℤ) (k : Type u) [Field k]
    {β₁ β₂ β₃ : B →₀ ℕ} (h₁ : β₁ = β₂) (h₂ : β₂ = β₃) (x : k ⊗[ℤ] posKostantDeg A β₁) :
    (posKostantDegCast A h₂).toLinearMap.baseChange k
        ((posKostantDegCast A h₁).toLinearMap.baseChange k x) =
      (posKostantDegCast A (h₁.trans h₂)).toLinearMap.baseChange k x := by
  subst h₁ h₂; simp

/-- Evaluating a base-changed `posKostantDegCast` on a coefficient family. -/
theorem posKostantDegCast_baseChange_coeff (A : Matrix B B ℤ) (k : Type u) [Field k]
    {β γ : B →₀ ℕ} (h : β = γ) (f : ∀ δ, k ⊗[ℤ] posKostantDeg A δ) :
    (posKostantDegCast A h).toLinearMap.baseChange k (f β) = f γ := by subst h; simp

/-- Graded multiplication component cast to target degree `γ` when `p.1 + p.2 = γ`, and `0`
otherwise. -/
noncomputable def posKostantMulCast (A : Matrix B B ℤ) (k : Type u) [Field k]
    (γ : B →₀ ℕ) (p : (B →₀ ℕ) × (B →₀ ℕ))
    (u : k ⊗[ℤ] posKostantDeg A p.1) (v : k ⊗[ℤ] posKostantDeg A p.2) :
    k ⊗[ℤ] posKostantDeg A γ :=
  if h : p.1 + p.2 = γ then
    (posKostantDegCast A h).toLinearMap.baseChange k (posKostantMulK A k p.1 p.2 (u ⊗ₜ[k] v))
  else 0

/-- Simplification of `posKostantMulCast` when `p.1 + p.2 = γ`. -/
theorem posKostantMulCast_of_eq (A : Matrix B B ℤ) (k : Type u) [Field k]
    {γ : B →₀ ℕ} {p : (B →₀ ℕ) × (B →₀ ℕ)} (h : p.1 + p.2 = γ)
    (u : k ⊗[ℤ] posKostantDeg A p.1) (v : k ⊗[ℤ] posKostantDeg A p.2) :
    posKostantMulCast A k γ p u v =
      (posKostantDegCast A h).toLinearMap.baseChange k
        (posKostantMulK A k p.1 p.2 (u ⊗ₜ[k] v)) := by
  unfold posKostantMulCast; rw [dite_eq_left h]

/-- Simplification of `posKostantMulCast` when `p.1 + p.2 ≠ γ`. -/
theorem posKostantMulCast_of_ne (A : Matrix B B ℤ) (k : Type u) [Field k]
    {γ : B →₀ ℕ} {p : (B →₀ ℕ) × (B →₀ ℕ)} (h : p.1 + p.2 ≠ γ)
    (u : k ⊗[ℤ] posKostantDeg A p.1) (v : k ⊗[ℤ] posKostantDeg A p.2) :
    posKostantMulCast A k γ p u v = 0 := by unfold posKostantMulCast; rw [dite_eq_right h]

@[simp]
theorem posKostantMulCast_zero_left {A : Matrix B B ℤ} {k : Type u} [Field k]
    {γ : B →₀ ℕ} (p : (B →₀ ℕ) × (B →₀ ℕ)) (v : k ⊗[ℤ] posKostantDeg A p.2) :
    posKostantMulCast A k γ p 0 v = 0 := by
  by_cases h : p.1 + p.2 = γ
  · rw [posKostantMulCast_of_eq A k h, TensorProduct.zero_tmul, LinearMap.map_zero]
    rw [LinearMap.map_zero]
  · rw [posKostantMulCast_of_ne A k h]

@[simp]
theorem posKostantMulCast_zero_right {A : Matrix B B ℤ} {k : Type u} [Field k]
    {γ : B →₀ ℕ} (p : (B →₀ ℕ) × (B →₀ ℕ)) (u : k ⊗[ℤ] posKostantDeg A p.1) :
    posKostantMulCast A k γ p u 0 = 0 := by
  by_cases h : p.1 + p.2 = γ
  · rw [posKostantMulCast_of_eq A k h, TensorProduct.tmul_zero, LinearMap.map_zero]
    rw [LinearMap.map_zero]
  · rw [posKostantMulCast_of_ne A k h]

@[simp]
theorem coeff_zero {A : Matrix B B ℤ} {k : Type u} [Field k] (g : PosKostantGroupLike A k) :
    g.coeff 0 = (1 : k) ⊗ₜ[ℤ] posKostantDegOne A := by
  rw [eq_tmul_posKostantDegOne A k (g.coeff 0), g.counit_eq_one]

/-- Multiplicative identity series in `PosKostantGroupLike A k`. -/
noncomputable def oneSeries {A : Matrix B B ℤ} {k : Type u} [Field k] :
    PosKostantGroupLike A k where
  coeff β := if h : β = 0 then
    (posKostantDegCast A h.symm).toLinearMap.baseChange k
      ((1 : k) ⊗ₜ[ℤ] posKostantDegOne A) else 0
  counit_eq_one := by
    rw [dite_eq_left (rfl : (0 : B →₀ ℕ) = 0)]
    simp only [posKostantDegCast_refl, LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id,
      LinearMap.id_apply, posKostantCounitK_tmul, posKostantCounit_posKostantDegOne, Int.cast_one,
      mul_one]
  comul_eq β₁ β₂ := by
    by_cases h : β₁ + β₂ = 0
    · obtain ⟨rfl, rfl⟩ := add_eq_zero.mp h
      have h00 : (0 : B →₀ ℕ) + 0 = 0 := add_zero 0
      change posKostantComulK A k 0 0
          (if h : (0 : B →₀ ℕ) + 0 = 0 then
            (posKostantDegCast A h.symm).toLinearMap.baseChange k
              ((1 : k) ⊗ₜ[ℤ] posKostantDegOne A)
          else 0) =
        (if h : (0 : B →₀ ℕ) = 0 then _ else 0) ⊗ₜ[k] (if h : (0 : B →₀ ℕ) = 0 then _ else 0)
      rw [dite_eq_left h00, dite_eq_left (rfl : (0 : B →₀ ℕ) = 0),
        posKostantDegCast_refl, LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id,
        LinearMap.id_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
      have h1_eq : posKostantDegCast A h00.symm (posKostantDegOne A) =
          ⟨(posKostantDegOne A).1, by simp⟩ := rfl
      rw [h1_eq, posKostantComulK_tmul, posKostantComulComponent_posKostantDegOne,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
    · have h12 : β₁ ≠ 0 ∨ β₂ ≠ 0 := by
        by_contra hc; rw [not_or, not_ne_iff, not_ne_iff] at hc
        exact h (by rw [hc.1, hc.2, add_zero])
      change posKostantComulK A k β₁ β₂ (if h' : β₁ + β₂ = 0 then _ else 0) =
        (if h' : β₁ = 0 then _ else 0) ⊗ₜ[k] (if h' : β₂ = 0 then _ else 0)
      rw [dite_eq_right h, LinearMap.map_zero]
      rcases h12 with h1' | h2'
      · rw [dite_eq_right h1', TensorProduct.zero_tmul]
      · rw [dite_eq_right h2', TensorProduct.tmul_zero]

@[simp]
theorem oneSeries_coeff {A : Matrix B B ℤ} {k : Type u} [Field k] (β : B →₀ ℕ) :
    (oneSeries (A := A) (k := k)).coeff β =
      if h : β = 0 then
        (posKostantDegCast A h.symm).toLinearMap.baseChange k ((1 : k) ⊗ₜ[ℤ] posKostantDegOne A)
      else 0 := by
  rfl

private theorem posKostantComulK_mulCast_term (A : Matrix B B ℤ) (k : Type u) [Field k]
    {δ₁ δ₂ p₁ q₁ p₂ q₂ : B →₀ ℕ} (h1 : p₁ + q₁ = δ₁) (h2 : p₂ + q₂ = δ₂)
    (u₁ : k ⊗[ℤ] posKostantDeg A p₁) (u₂ : k ⊗[ℤ] posKostantDeg A p₂)
    (v₁ : k ⊗[ℤ] posKostantDeg A q₁) (v₂ : k ⊗[ℤ] posKostantDeg A q₂) :
    (TensorProduct.map
        ((posKostantDegCast A h1).toLinearMap.baseChange k ∘ₗ posKostantMulK A k p₁ q₁)
        ((posKostantDegCast A h2).toLinearMap.baseChange k ∘ₗ posKostantMulK A k p₂ q₂))
      ((TensorProduct.tensorTensorTensorComm k
        (k ⊗[ℤ] posKostantDeg A p₁) (k ⊗[ℤ] posKostantDeg A p₂)
        (k ⊗[ℤ] posKostantDeg A q₁) (k ⊗[ℤ] posKostantDeg A q₂))
        ((u₁ ⊗ₜ[k] u₂) ⊗ₜ[k] (v₁ ⊗ₜ[k] v₂))) =
      posKostantMulCast A k δ₁ (p₁, q₁) u₁ v₁ ⊗ₜ[k] posKostantMulCast A k δ₂ (p₂, q₂) u₂ v₂ := by
  rw [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    LinearMap.comp_apply, LinearMap.comp_apply,
    posKostantMulCast_of_eq A k h1, posKostantMulCast_of_eq A k h2]

private theorem posKostantComulK_mulCast (A : Matrix B B ℤ) (k : Type u) [Field k]
    (δ₁ δ₂ a b : B →₀ ℕ) (g h : PosKostantGroupLike A k) :
    posKostantComulK A k δ₁ δ₂ (posKostantMulCast A k (δ₁ + δ₂) (a, b) (g.coeff a) (h.coeff b)) =
      ∑ p₁ ∈ Finset.antidiagonal a, ∑ q₁ ∈ Finset.antidiagonal b,
        (posKostantMulCast A k δ₁ (p₁.1, q₁.1) (g.coeff p₁.1) (h.coeff q₁.1)) ⊗ₜ[k]
          (posKostantMulCast A k δ₂ (p₁.2, q₁.2) (g.coeff p₁.2) (h.coeff q₁.2)) := by
  classical
  by_cases hsum : a + b = δ₁ + δ₂
  · rw [posKostantMulCast_of_eq A k hsum, posKostantComulK_mul A k a b δ₁ δ₂ hsum]
    rw [← Finset.sum_attach (Finset.antidiagonal a)]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [← Finset.sum_attach (Finset.antidiagonal b)]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    have hg : posKostantComulK A k p₁.1.1 p₁.1.2
        ((posKostantDegCast A (Finset.mem_antidiagonal.mp p₁.2).symm).toLinearMap.baseChange k
          (g.coeff a)) = g.coeff p₁.1.1 ⊗ₜ[k] g.coeff p₁.1.2 := by
      rw [posKostantDegCast_baseChange_coeff A k (Finset.mem_antidiagonal.mp p₁.2).symm g.coeff,
        g.comul_eq p₁.1.1 p₁.1.2]
    have hh : posKostantComulK A k q₁.1.1 q₁.1.2
        ((posKostantDegCast A (Finset.mem_antidiagonal.mp q₁.2).symm).toLinearMap.baseChange k
          (h.coeff b)) = h.coeff q₁.1.1 ⊗ₜ[k] h.coeff q₁.1.2 := by
      rw [posKostantDegCast_baseChange_coeff A k (Finset.mem_antidiagonal.mp q₁.2).symm h.coeff,
        h.comul_eq q₁.1.1 q₁.1.2]
    by_cases hc : p₁.1.1 + q₁.1.1 = δ₁ ∧ p₁.1.2 + q₁.1.2 = δ₂
    · rw [dite_eq_left hc, hg, hh]
      exact posKostantComulK_mulCast_term A k hc.1 hc.2
        (g.coeff p₁.1.1) (g.coeff p₁.1.2) (h.coeff q₁.1.1) (h.coeff q₁.1.2)
    · rw [dite_eq_right hc]
      by_cases hc1 : p₁.1.1 + q₁.1.1 = δ₁
      · have hc2 : p₁.1.2 + q₁.1.2 ≠ δ₂ := fun h2 ↦ hc ⟨hc1, h2⟩
        rw [posKostantMulCast_of_ne A k (p := (p₁.1.2, q₁.1.2)) hc2, TensorProduct.tmul_zero]
      · rw [posKostantMulCast_of_ne A k (p := (p₁.1.1, q₁.1.1)) hc1, TensorProduct.zero_tmul]
  · rw [posKostantMulCast_of_ne A k hsum, LinearMap.map_zero]
    symm
    refine Finset.sum_eq_zero fun p₁ hp₁ ↦ Finset.sum_eq_zero fun q₁ hq₁ ↦ ?_
    by_cases hc1 : p₁.1 + q₁.1 = δ₁
    · have hc2 : p₁.2 + q₁.2 ≠ δ₂ := by
        intro hc2
        apply hsum
        rw [← Finset.mem_antidiagonal.mp hp₁, ← Finset.mem_antidiagonal.mp hq₁]
        calc p₁.1 + p₁.2 + (q₁.1 + q₁.2) = (p₁.1 + q₁.1) + (p₁.2 + q₁.2) := by abel
          _ = δ₁ + δ₂ := by rw [hc1, hc2]
      rw [posKostantMulCast_of_ne A k (p := (p₁.2, q₁.2)) hc2, TensorProduct.tmul_zero]
    · rw [posKostantMulCast_of_ne A k (p := (p₁.1, q₁.1)) hc1, TensorProduct.zero_tmul]

/-- Convolution product of two group-like series in `PosKostantGroupLike A k`. -/
noncomputable def mulSeries {A : Matrix B B ℤ} {k : Type u} [Field k]
    (g h : PosKostantGroupLike A k) : PosKostantGroupLike A k where
  coeff γ := ∑ p ∈ Finset.antidiagonal γ, posKostantMulCast A k γ p (g.coeff p.1) (h.coeff p.2)
  counit_eq_one := by
    rw [Finsupp.antidiagonal_zero, Finset.sum_singleton,
      posKostantMulCast_of_eq A k (add_zero 0), g.coeff_zero, h.coeff_zero, posKostantMulK_tmul,
      LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, mul_one]
    have h11 : posKostantDegCast A (add_zero (0 : B →₀ ℕ))
        (posKostantMulComponent A (0, 0).1 (0, 0).2
          (posKostantDegOne A ⊗ₜ[ℤ] posKostantDegOne A)) = posKostantDegOne A := by
      apply posKostantDegVal_injective A 0; simp
    rw [h11, posKostantCounitK_tmul, posKostantCounit_posKostantDegOne, Int.cast_one, mul_one]
  comul_eq δ₁ δ₂ := by
    classical
    rw [map_sum]
    simp_rw [posKostantComulK_mulCast A k δ₁ δ₂ _ _ g h]
    let G : (B →₀ ℕ) → (B →₀ ℕ) → (B →₀ ℕ) → (B →₀ ℕ) →
        (k ⊗[ℤ] posKostantDeg A δ₁) ⊗[k] (k ⊗[ℤ] posKostantDeg A δ₂) := fun a₁ a₂ b₁ b₂ ↦
      (posKostantMulCast A k δ₁ (a₁, b₁) (g.coeff a₁) (h.coeff b₁)) ⊗ₜ[k]
        (posKostantMulCast A k δ₂ (a₂, b₂) (g.coeff a₂) (h.coeff b₂))
    let T := (Finset.antidiagonal (δ₁ + δ₂)).sigma fun p ↦
      Finset.antidiagonal p.1 ×ˢ Finset.antidiagonal p.2
    let Tf := T.filter fun x ↦ x.2.1.1 + x.2.2.1 = δ₁ ∧ x.2.1.2 + x.2.2.2 = δ₂
    have hL : (∑ p ∈ Finset.antidiagonal (δ₁ + δ₂),
          ∑ p₁ ∈ Finset.antidiagonal p.1, ∑ q₁ ∈ Finset.antidiagonal p.2,
            G p₁.1 p₁.2 q₁.1 q₁.2) =
        ∑ x ∈ Tf, G x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 := by
      have h1 : (∑ p ∈ Finset.antidiagonal (δ₁ + δ₂),
            ∑ p₁ ∈ Finset.antidiagonal p.1, ∑ q₁ ∈ Finset.antidiagonal p.2,
              G p₁.1 p₁.2 q₁.1 q₁.2) =
          ∑ x ∈ T, G x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 := by
        symm
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_product]
      rw [h1, ← Finset.sum_filter_add_sum_filter_not T
        (fun x ↦ x.2.1.1 + x.2.2.1 = δ₁ ∧ x.2.1.2 + x.2.2.2 = δ₂)]
      refine add_eq_left.mpr (Finset.sum_eq_zero fun x hx ↦ ?_)
      have hnot := (Finset.mem_filter.mp hx).2
      dsimp only [G]
      by_cases h1' : x.2.1.1 + x.2.2.1 = δ₁
      · have h2 : x.2.1.2 + x.2.2.2 ≠ δ₂ := fun hh ↦ hnot ⟨h1', hh⟩
        rw [posKostantMulCast_of_ne A k (p := (x.2.1.2, x.2.2.2)) h2,
          TensorProduct.tmul_zero]
      · rw [posKostantMulCast_of_ne A k (p := (x.2.1.1, x.2.2.1)) h1',
          TensorProduct.zero_tmul]
    have hR : (∑ r ∈ Finset.antidiagonal δ₁,
          posKostantMulCast A k δ₁ r (g.coeff r.1) (h.coeff r.2)) ⊗ₜ[k]
          (∑ s ∈ Finset.antidiagonal δ₂,
          posKostantMulCast A k δ₂ s (g.coeff s.1) (h.coeff s.2)) =
        ∑ rs ∈ Finset.antidiagonal δ₁ ×ˢ Finset.antidiagonal δ₂,
          G rs.1.1 rs.2.1 rs.1.2 rs.2.2 := by
      rw [TensorProduct.sum_tmul]
      simp_rw [TensorProduct.tmul_sum]
      exact (Finset.sum_product (Finset.antidiagonal δ₁) (Finset.antidiagonal δ₂)
        (fun rs ↦ G rs.1.1 rs.2.1 rs.1.2 rs.2.2)).symm
    rw [hL, hR]
    refine Finset.sum_bij'
      (fun x _ ↦ ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2)))
      (fun rs _ ↦ ⟨(rs.1.1 + rs.2.1, rs.1.2 + rs.2.2), ((rs.1.1, rs.2.1), (rs.1.2, rs.2.2))⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hf := (Finset.mem_filter.mp hx).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_antidiagonal.mpr hf.1, Finset.mem_antidiagonal.mpr hf.2⟩
    · intro rs hrs
      obtain ⟨hr, hs⟩ := Finset.mem_product.mp hrs
      rw [Finset.mem_antidiagonal] at hr hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩, ?_⟩
      · rw [Finset.mem_antidiagonal, add_add_add_comm, hr, hs]
      · exact Finset.mem_antidiagonal.mpr rfl
      · exact Finset.mem_antidiagonal.mpr rfl
      · exact ⟨hr, hs⟩
    · intro x hx
      rcases x with ⟨⟨p1, p2⟩, ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩⟩
      have hT := Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hT.2
      rw [Finset.mem_antidiagonal] at ha hb
      simp only [ha, hb]
    · intro rs _; rfl
    · intro x _; rfl

private theorem mulSeries_coeff {A : Matrix B B ℤ} {k : Type u} [Field k]
    (g h : PosKostantGroupLike A k) (γ : B →₀ ℕ) :
    (mulSeries g h).coeff γ = ∑ p ∈ Finset.antidiagonal γ,
      posKostantMulCast A k γ p (g.coeff p.1) (h.coeff p.2) := by
  unfold mulSeries; rfl

private theorem comul_antipode_serreUEA (A : Matrix B B ℤ) (u : SerreUEA A) :
    Coalgebra.comul (R := ℚ) (HopfAlgebra.antipode ℚ u) =
      (TensorProduct.map (HopfAlgebra.antipode ℚ (A := SerreUEA A))
        (HopfAlgebra.antipode ℚ (A := SerreUEA A)))
        ((TensorProduct.comm ℚ (SerreUEA A) (SerreUEA A)).toLinearMap
          (Coalgebra.comul (R := ℚ) u)) :=
  TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply (R := ℚ) u

private theorem serreUEAProj_antipode (A : Matrix B B ℤ) (δ : B →₀ ℤ) (w : SerreUEA A) :
    serreUEAProj A δ (HopfAlgebra.antipode ℚ w) =
      HopfAlgebra.antipode ℚ (serreUEAProj A δ w) := by
  classical
  have hmem : ∀ u : SerreUEA A,
      ∀ γ : B →₀ ℤ, serreUEAProj A γ (UniversalEnvelopingAlgebra.antipode ℚ u) =
        UniversalEnvelopingAlgebra.antipode ℚ (serreUEAProj A γ u) := by
    let S : Subalgebra ℚ (SerreUEA A) :=
      { carrier := {u | ∀ γ, serreUEAProj A γ (UniversalEnvelopingAlgebra.antipode ℚ u) =
          UniversalEnvelopingAlgebra.antipode ℚ (serreUEAProj A γ u)}
        one_mem' := fun γ ↦ by
          rw [UniversalEnvelopingAlgebra.antipode_one]
          by_cases h0 : γ = 0
          · subst h0; simp [serreUEAProj_of_mem A (SetLike.one_mem_graded _)]
          · simp [serreUEAProj_of_mem_ne A (SetLike.one_mem_graded _) (Ne.symm h0)]
        mul_mem' := fun {a b} ha hb γ ↦ by
          change serreUEAProj A γ (UniversalEnvelopingAlgebra.antipode ℚ (a * b)) = _
          rw [UniversalEnvelopingAlgebra.antipode_mul_antidistrib]
          have ha_d : a = ∑ γ₁ ∈ (DirectSum.decompose (serreUEADeg A) a).support,
              serreUEAProj A γ₁ a := by
            conv_lhs => rw [← DirectSum.sum_support_decompose (serreUEADeg A) a]
            exact Finset.sum_congr rfl fun γ₁ _ ↦ (serreUEAProj_apply A γ₁ a).symm
          have hb_d : b = ∑ γ₂ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
              serreUEAProj A γ₂ b := by
            conv_lhs => rw [← DirectSum.sum_support_decompose (serreUEADeg A) b]
            exact Finset.sum_congr rfl fun γ₂ _ ↦ (serreUEAProj_apply A γ₂ b).symm
          have hL_eq : (∑ γ₂ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
                UniversalEnvelopingAlgebra.antipode ℚ (serreUEAProj A γ₂ b)) *
              (∑ γ₁ ∈ (DirectSum.decompose (serreUEADeg A) a).support,
                UniversalEnvelopingAlgebra.antipode ℚ (serreUEAProj A γ₁ a)) =
              ∑ γ₂ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
                ∑ γ₁ ∈ (DirectSum.decompose (serreUEADeg A) a).support,
                  UniversalEnvelopingAlgebra.antipode ℚ (serreUEAProj A γ₂ b) *
                    UniversalEnvelopingAlgebra.antipode ℚ (serreUEAProj A γ₁ a) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          have hR_eq : (∑ γ₁ ∈ (DirectSum.decompose (serreUEADeg A) a).support,
                serreUEAProj A γ₁ a) *
              (∑ γ₂ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
                serreUEAProj A γ₂ b) =
              ∑ γ₁ ∈ (DirectSum.decompose (serreUEADeg A) a).support,
                ∑ γ₂ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
                  serreUEAProj A γ₁ a * serreUEAProj A γ₂ b := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          conv_lhs =>
            rw [ha_d, hb_d, map_sum, map_sum, hL_eq, map_sum]
            arg 2; ext γ₂; rw [map_sum]
          have hR_proj : serreUEAProj A γ (a * b) =
              ∑ γ₁ ∈ (DirectSum.decompose (serreUEADeg A) a).support,
                ∑ γ₂ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
                  serreUEAProj A γ (serreUEAProj A γ₁ a * serreUEAProj A γ₂ b) := by
            conv_lhs => rw [ha_d, hb_d, hR_eq]
            rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_sum _ _ _
          rw [hR_proj, map_sum]
          have hR_map : ∑ γ₁ ∈ (DirectSum.decompose (serreUEADeg A) a).support,
              UniversalEnvelopingAlgebra.antipode ℚ
                (∑ γ₂ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
                  serreUEAProj A γ (serreUEAProj A γ₁ a * serreUEAProj A γ₂ b)) =
              ∑ γ₁ ∈ (DirectSum.decompose (serreUEADeg A) a).support,
                ∑ γ₂ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
                  UniversalEnvelopingAlgebra.antipode ℚ
                    (serreUEAProj A γ (serreUEAProj A γ₁ a * serreUEAProj A γ₂ b)) :=
            Finset.sum_congr rfl fun _ _ ↦ map_sum _ _ _
          rw [hR_map, Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦ ?_
          have hmul_deg : serreUEAProj A γ₁ a * serreUEAProj A γ₂ b ∈ serreUEADeg A (γ₁ + γ₂) :=
            SetLike.mul_mem_graded (serreUEAProj_mem A _) (serreUEAProj_mem A _)
          have hanti : UniversalEnvelopingAlgebra.antipode ℚ (serreUEAProj A γ₂ b) *
              UniversalEnvelopingAlgebra.antipode ℚ (serreUEAProj A γ₁ a) =
              UniversalEnvelopingAlgebra.antipode ℚ
                (serreUEAProj A γ₁ a * serreUEAProj A γ₂ b) := by
            rw [UniversalEnvelopingAlgebra.antipode_mul_antidistrib]
          have hterm' : UniversalEnvelopingAlgebra.antipode ℚ (serreUEAProj A γ₂ b) *
              UniversalEnvelopingAlgebra.antipode ℚ (serreUEAProj A γ₁ a) ∈
              serreUEADeg A (γ₁ + γ₂) := by
            rw [← ha γ₁, ← hb γ₂, add_comm]
            exact SetLike.mul_mem_graded (serreUEAProj_mem A _) (serreUEAProj_mem A _)
          rw [hanti]
          by_cases hsum : γ₁ + γ₂ = γ
          · subst hsum
            rw [serreUEAProj_of_mem A (hanti ▸ hterm'), serreUEAProj_of_mem A hmul_deg]
          · rw [serreUEAProj_of_mem_ne A (hanti ▸ hterm') hsum,
              serreUEAProj_of_mem_ne A hmul_deg hsum, map_zero]
        zero_mem' := fun γ ↦ by simp
        add_mem' := fun {a b} ha hb γ ↦ by
          change serreUEAProj A γ (UniversalEnvelopingAlgebra.antipode ℚ (a + b)) = _
          rw [map_add, map_add, ha, hb, map_add,
            ← (UniversalEnvelopingAlgebra.antipode ℚ (L := Matrix.ToLieAlgebra ℚ A)).map_add]
        algebraMap_mem' := fun r γ ↦ by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul,
            UniversalEnvelopingAlgebra.antipode_one]
          by_cases h0 : γ = 0
          · subst h0; simp [serreUEAProj_of_mem A (SetLike.one_mem_graded _)]
          · simp [serreUEAProj_of_mem_ne A (SetLike.one_mem_graded _) (Ne.symm h0)] }
    have htop : S = ⊤ := by
      rw [eq_top_iff]
      intro u _
      have hu := TauCeti.UniversalEnvelopingAlgebra.adjoin_range_ι ℚ (Matrix.ToLieAlgebra ℚ A)
      have hu' : u ∈ Algebra.adjoin ℚ (Set.range (UniversalEnvelopingAlgebra.ι ℚ :
          Matrix.ToLieAlgebra ℚ A → SerreUEA A)) := hu ▸ trivial
      refine Algebra.adjoin_induction ?_ (fun r ↦ S.algebraMap_mem r)
        (fun _ _ _ _ ↦ S.add_mem) (fun _ _ _ _ ↦ S.mul_mem) hu'
      rintro _ ⟨l, rfl⟩
      intro γ
      rw [UniversalEnvelopingAlgebra.antipode_ι, map_neg]
      let ιL := (UniversalEnvelopingAlgebra.ι ℚ :
        Matrix.ToLieAlgebra ℚ A →ₗ⁅ℚ⁆ SerreUEA A).toLinearMap
      have hdecomp : (UniversalEnvelopingAlgebra.ι ℚ l : SerreUEA A) =
          ∑ η ∈ (DirectSum.decompose (serreLieDeg A) l).support,
            UniversalEnvelopingAlgebra.ι ℚ
              ((DirectSum.decompose (serreLieDeg A) l η : serreLieDeg A η) :
                Matrix.ToLieAlgebra ℚ A) := by
        conv_lhs => rw [← DirectSum.sum_support_decompose (serreLieDeg A) l]
        exact map_sum ιL _ _
      rw [hdecomp]
      simp_rw [map_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      have hdeg := ι_mem_serreUEADeg A (DirectSum.decompose (serreLieDeg A) l η).property
      by_cases hη : η = γ
      · subst hη
        rw [serreUEAProj_of_mem A hdeg, UniversalEnvelopingAlgebra.antipode_ι]
      · rw [serreUEAProj_of_mem_ne A hdeg hη, neg_zero, map_zero]
    exact fun u ↦ (eq_top_iff.mp htop) trivial
  exact hmem w δ

private theorem distribBaseChange_antipode_comm (A : Matrix B B ℤ) (k : Type u) [Field k]
    (β₁ β₂ : B →₀ ℕ) (t : posKostantDeg A β₂ ⊗[ℤ] posKostantDeg A β₁) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
        (posKostantDeg A β₁) (posKostantDeg A β₂)).toLinearMap
        ((1 : k) ⊗ₜ[ℤ] TensorProduct.map (posKostantAntipodeComponent A β₁)
          (posKostantAntipodeComponent A β₂)
          ((TensorProduct.comm ℤ _ _).toLinearMap t)) =
      TensorProduct.map (posKostantAntipodeK A k β₁) (posKostantAntipodeK A k β₂)
        ((TensorProduct.comm k _ _).toLinearMap
          ((TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
            (posKostantDeg A β₂) (posKostantDeg A β₁)).toLinearMap ((1 : k) ⊗ₜ[ℤ] t))) := by
  let D₁ := (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
    (posKostantDeg A β₁) (posKostantDeg A β₂)).toLinearMap
  let D₂ := (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
    (posKostantDeg A β₂) (posKostantDeg A β₁)).toLinearMap
  let C₁ := (TensorProduct.comm ℤ (posKostantDeg A β₂) (posKostantDeg A β₁)).toLinearMap
  let C₂ := (TensorProduct.comm k (k ⊗[ℤ] posKostantDeg A β₂)
    (k ⊗[ℤ] posKostantDeg A β₁)).toLinearMap
  let M₁ := TensorProduct.map (posKostantAntipodeComponent A β₁) (posKostantAntipodeComponent A β₂)
  let M₂ := TensorProduct.map (posKostantAntipodeK A k β₁) (posKostantAntipodeK A k β₂)
  change D₁ ((1 : k) ⊗ₜ[ℤ] M₁ (C₁ t)) = M₂ (C₂ (D₂ ((1 : k) ⊗ₜ[ℤ] t)))
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    dsimp only [D₁, D₂, C₁, C₂, M₁, M₂]
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, TensorProduct.map_tmul,
      TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
      TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
      TensorProduct.comm_tmul, TensorProduct.map_tmul,
      posKostantAntipodeK_tmul, posKostantAntipodeK_tmul]
  | add u₁ u₂ h₁ h₂ =>
    simp only [map_add, TensorProduct.tmul_add, h₁, h₂]

/-- Formal inverse series of a group-like series via the graded antipode `posKostantAntipodeK`. -/
noncomputable def invSeries {A : Matrix B B ℤ} {k : Type u} [Field k]
    (g : PosKostantGroupLike A k) : PosKostantGroupLike A k where
  coeff β := posKostantAntipodeK A k β (g.coeff β)
  counit_eq_one := by
    rw [g.coeff_zero, posKostantAntipodeK_tmul]
    have hS1 : posKostantAntipodeComponent A 0 (posKostantDegOne A) = posKostantDegOne A := by
      apply posKostantDegVal_injective A 0
      rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantAntipodeComponent,
        coe_posKostantDegOne]
      exact HopfAlgebra.antipode_one (R := ℚ) (A := SerreUEA A)
    rw [hS1, posKostantCounitK_tmul, posKostantCounit_posKostantDegOne, Int.cast_one, mul_one]
  comul_eq β₁ β₂ := by
    have hcomm : ∀ x : posKostantDeg A (β₁ + β₂),
        posKostantComulComponent A β₁ β₂ (posKostantAntipodeComponent A (β₁ + β₂) x) =
          TensorProduct.map (posKostantAntipodeComponent A β₁)
            (posKostantAntipodeComponent A β₂)
            ((TensorProduct.comm ℤ _ _).toLinearMap
              (posKostantComulComponent A β₂ β₁
                (posKostantDegCast A (add_comm β₁ β₂) x))) := by
      intro x
      apply posKostantDegTensorMap_injective A β₁ β₂
      rw [posKostantDegTensorMap_comulComponent, coe_posKostantAntipodeComponent]
      have hcommT : ∀ t : posKostantDeg A β₂ ⊗[ℤ] posKostantDeg A β₁,
          posKostantDegTensorMap A β₁ β₂
            (TensorProduct.map (posKostantAntipodeComponent A β₁)
              (posKostantAntipodeComponent A β₂)
              ((TensorProduct.comm ℤ _ _).toLinearMap t)) =
            (TensorProduct.map (HopfAlgebra.antipode ℚ) (HopfAlgebra.antipode ℚ))
              ((TensorProduct.comm ℚ (SerreUEA A) (SerreUEA A)).toLinearMap
                (posKostantDegTensorMap A β₂ β₁ t)) := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul a b => simp
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      rw [hcommT, posKostantDegTensorMap_comulComponent, coe_posKostantDegCast,
        comul_antipode_serreUEA A (x : SerreUEA A)]
      have hprojComm : (TensorProduct.map (serreUEAProj A (natToIntRootDeg β₁))
            (serreUEAProj A (natToIntRootDeg β₂))).comp
          ((TensorProduct.map (HopfAlgebra.antipode ℚ (A := SerreUEA A))
              (HopfAlgebra.antipode ℚ (A := SerreUEA A))).comp
            (TensorProduct.comm ℚ (SerreUEA A) (SerreUEA A)).toLinearMap) =
          (TensorProduct.map (HopfAlgebra.antipode ℚ (A := SerreUEA A))
              (HopfAlgebra.antipode ℚ (A := SerreUEA A))).comp
            ((TensorProduct.comm ℚ (SerreUEA A) (SerreUEA A)).toLinearMap.comp
              (TensorProduct.map (serreUEAProj A (natToIntRootDeg β₂))
                (serreUEAProj A (natToIntRootDeg β₁)))) := by
        apply TensorProduct.ext'; intro u v
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
          TensorProduct.map_tmul]
        rw [serreUEAProj_antipode, serreUEAProj_antipode]
      exact LinearMap.congr_fun hprojComm (Coalgebra.comul (R := ℚ) (x : SerreUEA A))
    have hcommK : ∀ z : k ⊗[ℤ] posKostantDeg A (β₁ + β₂),
        posKostantComulK A k β₁ β₂ (posKostantAntipodeK A k (β₁ + β₂) z) =
          TensorProduct.map (posKostantAntipodeK A k β₁) (posKostantAntipodeK A k β₂)
            ((TensorProduct.comm k _ _).toLinearMap
              (posKostantComulK A k β₂ β₁
                ((posKostantDegCast A (add_comm β₁ β₂)).toLinearMap.baseChange k z))) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul c y =>
        rw [posKostantAntipodeK_tmul, posKostantComulK_smul_tmul, hcomm y,
          LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
          posKostantComulK_smul_tmul, map_smul, map_smul]
        exact congrArg (c • ·) (distribBaseChange_antipode_comm A k β₁ β₂ _)
    rw [hcommK (g.coeff (β₁ + β₂)),
      posKostantDegCast_baseChange_coeff A k (add_comm β₁ β₂) g.coeff, g.comul_eq β₂ β₁,
      LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, TensorProduct.map_tmul]

private theorem invSeries_coeff {A : Matrix B B ℤ} {k : Type u} [Field k]
    (g : PosKostantGroupLike A k) (β : B →₀ ℕ) :
    (invSeries g).coeff β = posKostantAntipodeK A k β (g.coeff β) := by
  unfold invSeries; rfl

private theorem posKostantMulCast_add_left (A : Matrix B B ℤ) (k : Type u) [Field k]
    (γ : B →₀ ℕ) (p : (B →₀ ℕ) × (B →₀ ℕ))
    (u₁ u₂ : k ⊗[ℤ] posKostantDeg A p.1) (v : k ⊗[ℤ] posKostantDeg A p.2) :
    posKostantMulCast A k γ p (u₁ + u₂) v =
      posKostantMulCast A k γ p u₁ v + posKostantMulCast A k γ p u₂ v := by
  by_cases h : p.1 + p.2 = γ <;>
    simp [posKostantMulCast_of_eq, posKostantMulCast_of_ne, h, TensorProduct.add_tmul]

private theorem posKostantMulCast_add_right (A : Matrix B B ℤ) (k : Type u) [Field k]
    (γ : B →₀ ℕ) (p : (B →₀ ℕ) × (B →₀ ℕ))
    (u : k ⊗[ℤ] posKostantDeg A p.1) (v₁ v₂ : k ⊗[ℤ] posKostantDeg A p.2) :
    posKostantMulCast A k γ p u (v₁ + v₂) =
      posKostantMulCast A k γ p u v₁ + posKostantMulCast A k γ p u v₂ := by
  by_cases h : p.1 + p.2 = γ <;>
    simp [posKostantMulCast_of_eq, posKostantMulCast_of_ne, h, TensorProduct.tmul_add]

private theorem posKostantMulCast_sum_left (A : Matrix B B ℤ) (k : Type u) [Field k]
    {ι : Type*} (s : Finset ι) (γ : B →₀ ℕ) (p : (B →₀ ℕ) × (B →₀ ℕ))
    (f : ι → k ⊗[ℤ] posKostantDeg A p.1) (v : k ⊗[ℤ] posKostantDeg A p.2) :
    posKostantMulCast A k γ p (∑ i ∈ s, f i) v =
      ∑ i ∈ s, posKostantMulCast A k γ p (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [posKostantMulCast_zero_left]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, posKostantMulCast_add_left, ih]

private theorem posKostantMulCast_sum_right (A : Matrix B B ℤ) (k : Type u) [Field k]
    {ι : Type*} (s : Finset ι) (γ : B →₀ ℕ) (p : (B →₀ ℕ) × (B →₀ ℕ))
    (u : k ⊗[ℤ] posKostantDeg A p.1) (f : ι → k ⊗[ℤ] posKostantDeg A p.2) :
    posKostantMulCast A k γ p u (∑ i ∈ s, f i) =
      ∑ i ∈ s, posKostantMulCast A k γ p u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [posKostantMulCast_zero_right]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, posKostantMulCast_add_right, ih]

private theorem posKostantMulCast_assoc {A : Matrix B B ℤ} {k : Type u} [Field k]
    (γ a b c : B →₀ ℕ)
    (x : k ⊗[ℤ] posKostantDeg A a) (y : k ⊗[ℤ] posKostantDeg A b)
    (z : k ⊗[ℤ] posKostantDeg A c) :
    posKostantMulCast A k γ (a + b, c) (posKostantMulCast A k (a + b) (a, b) x y) z =
      posKostantMulCast A k γ (a, b + c) x (posKostantMulCast A k (b + c) (b, c) y z) := by
  by_cases h : a + b + c = γ
  · have h' : a + (b + c) = γ := (add_assoc a b c).symm.trans h
    rw [posKostantMulCast_of_eq A k h, posKostantMulCast_of_eq A k (p := (a, b)) rfl,
      posKostantMulCast_of_eq A k h', posKostantMulCast_of_eq A k (p := (b, c)) rfl]
    simp only [posKostantDegCast_refl, LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id,
      LinearMap.id_apply]
    rw [posKostantMulK_assoc, posKostantDegCast_baseChange_comp A k (add_assoc a b c).symm h]
  · have h' : a + (b + c) ≠ γ := fun hh ↦ h ((add_assoc a b c).trans hh)
    rw [posKostantMulCast_of_ne A k h, posKostantMulCast_of_ne A k h']

/-- Convolution multiplication of group-like formal positive Kostant series is associative. -/
theorem mulSeries_assoc {A : Matrix B B ℤ} {k : Type u} [Field k]
    (g h f : PosKostantGroupLike A k) :
    mulSeries (mulSeries g h) f = mulSeries g (mulSeries h f) := by
  classical
  ext γ; dsimp only [mulSeries]
  have hLsum : (∑ q ∈ Finset.antidiagonal γ,
        posKostantMulCast A k γ q
          (∑ p ∈ Finset.antidiagonal q.1,
            posKostantMulCast A k q.1 p (g.coeff p.1) (h.coeff p.2))
          (f.coeff q.2)) =
      ∑ q ∈ Finset.antidiagonal γ, ∑ p ∈ Finset.antidiagonal q.1,
        posKostantMulCast A k γ q
          (posKostantMulCast A k q.1 p (g.coeff p.1) (h.coeff p.2)) (f.coeff q.2) :=
    Finset.sum_congr rfl fun q _ ↦ posKostantMulCast_sum_left A k _ γ q _ _
  have hRsum : (∑ p ∈ Finset.antidiagonal γ,
        posKostantMulCast A k γ p (g.coeff p.1)
          (∑ q ∈ Finset.antidiagonal p.2,
            posKostantMulCast A k p.2 q (h.coeff q.1) (f.coeff q.2))) =
      ∑ p ∈ Finset.antidiagonal γ, ∑ q ∈ Finset.antidiagonal p.2,
        posKostantMulCast A k γ p (g.coeff p.1)
          (posKostantMulCast A k p.2 q (h.coeff q.1) (f.coeff q.2)) :=
    Finset.sum_congr rfl fun p _ ↦ posKostantMulCast_sum_right A k _ γ p _ _
  rw [hLsum, hRsum]
  let TL := (Finset.antidiagonal γ).sigma fun q ↦ Finset.antidiagonal q.1
  let TR := (Finset.antidiagonal γ).sigma fun p ↦ Finset.antidiagonal p.2
  have hL : (∑ q ∈ Finset.antidiagonal γ, ∑ p ∈ Finset.antidiagonal q.1,
        posKostantMulCast A k γ q (posKostantMulCast A k q.1 p (g.coeff p.1) (h.coeff p.2))
          (f.coeff q.2)) =
      ∑ x ∈ TL, posKostantMulCast A k γ (x.2.1 + x.2.2, x.1.2)
        (posKostantMulCast A k (x.2.1 + x.2.2) (x.2.1, x.2.2)
          (g.coeff x.2.1) (h.coeff x.2.2)) (f.coeff x.1.2) := by
    symm
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    have hpeq := Finset.mem_antidiagonal.mp hp
    rcases q with ⟨q1, q2⟩
    dsimp only at hpeq ⊢
    rw [hpeq]
  have hR : (∑ p ∈ Finset.antidiagonal γ, ∑ q ∈ Finset.antidiagonal p.2,
        posKostantMulCast A k γ p (g.coeff p.1)
          (posKostantMulCast A k p.2 q (h.coeff q.1) (f.coeff q.2))) =
      ∑ y ∈ TR, posKostantMulCast A k γ (y.1.1, y.2.1 + y.2.2) (g.coeff y.1.1)
        (posKostantMulCast A k (y.2.1 + y.2.2) (y.2.1, y.2.2)
          (h.coeff y.2.1) (f.coeff y.2.2)) := by
    symm
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    have hqeq := Finset.mem_antidiagonal.mp hq
    rcases p with ⟨p1, p2⟩
    dsimp only at hqeq ⊢
    rw [hqeq]
  rw [hL, hR]
  refine Finset.sum_bij'
    (fun x _ ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun y _ ↦ ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hq, hp⟩ := Finset.mem_sigma.mp hx
    rw [Finset.mem_antidiagonal] at hq hp
    refine Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr ?_, Finset.mem_antidiagonal.mpr rfl⟩
    rw [← add_assoc, hp, hq]
  · intro y hy
    obtain ⟨hp, hq⟩ := Finset.mem_sigma.mp hy
    rw [Finset.mem_antidiagonal] at hp hq
    refine Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr ?_, Finset.mem_antidiagonal.mpr rfl⟩
    rw [add_assoc, hq, hp]
  · intro x hx
    rcases x with ⟨⟨q1, q2⟩, ⟨a, b⟩⟩
    have hp := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).2
    refine Sigma.ext (Prod.ext hp rfl) ?_
    apply heq_of_eq; rfl
  · intro y hy
    rcases y with ⟨⟨p1, p2⟩, ⟨b, c⟩⟩
    have hq := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hy).2
    refine Sigma.ext (Prod.ext rfl hq) ?_
    apply heq_of_eq; rfl
  · intro x _
    exact posKostantMulCast_assoc _ _ _ _ _ _ _

/-- Left unit law for convolution of group-like formal positive Kostant series. -/
theorem oneSeries_mul {A : Matrix B B ℤ} {k : Type u} [Field k] (g : PosKostantGroupLike A k) :
    mulSeries oneSeries g = g := by
  classical
  ext γ; dsimp only [mulSeries]; rw [Finset.sum_eq_single (0, γ)]
  · rw [oneSeries_coeff, dite_eq_left (rfl : (0 : B →₀ ℕ) = 0),
      posKostantMulCast_of_eq A k (p := (0, γ)) (zero_add γ)]
    simp [posKostantDegCast_baseChange_comp]
  · intro p hp hne
    have hp1 : p.1 ≠ 0 := fun h0 ↦ hne <| Prod.ext h0 (by
      have hsum := Finset.mem_antidiagonal.mp hp; rwa [h0, zero_add] at hsum)
    rw [oneSeries_coeff, dite_eq_right hp1, posKostantMulCast_zero_left]
  · exact fun habs ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add γ)) habs

/-- Right unit law for convolution of group-like formal positive Kostant series. -/
theorem mul_oneSeries {A : Matrix B B ℤ} {k : Type u} [Field k] (g : PosKostantGroupLike A k) :
    mulSeries g oneSeries = g := by
  classical
  ext γ; dsimp only [mulSeries]; rw [Finset.sum_eq_single (γ, 0)]
  · rw [oneSeries_coeff, dite_eq_left (rfl : (0 : B →₀ ℕ) = 0),
      posKostantMulCast_of_eq A k (p := (γ, 0)) (add_zero γ)]
    simp [posKostantDegCast_baseChange_comp]
  · intro p hp hne
    have hp2 : p.2 ≠ 0 := fun h0 ↦ hne <| Prod.ext (by
      have hsum := Finset.mem_antidiagonal.mp hp; rwa [h0, add_zero] at hsum) h0
    rw [oneSeries_coeff, dite_eq_right hp2, posKostantMulCast_zero_right]
  · exact fun habs ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero γ)) habs

private theorem sum_antidiagonal_antipode_mul_id_ℤ (A : Matrix B B ℤ) (γ : B →₀ ℕ) (hγ : γ ≠ 0)
    (y : posKostantDeg A γ) :
    ∑ p ∈ Finset.antidiagonal γ,
      (if h : p.1 + p.2 = γ then
        posKostantDegCast A h (posKostantMulComponent A p.1 p.2
          (TensorProduct.map (posKostantAntipodeComponent A p.1) LinearMap.id
            (posKostantComulComponent A p.1 p.2 (posKostantDegCast A h.symm y))))
      else 0) = 0 := by
  apply posKostantDegVal_injective A γ
  rw [map_sum (posKostantDegVal A γ), map_zero]
  simp_rw [posKostantDegVal_apply]
  have hterm : ∀ p ∈ Finset.antidiagonal γ,
      ((if h : p.1 + p.2 = γ then
          posKostantDegCast A h (posKostantMulComponent A p.1 p.2
            (TensorProduct.map (posKostantAntipodeComponent A p.1) LinearMap.id
              (posKostantComulComponent A p.1 p.2 (posKostantDegCast A h.symm y))))
        else 0 : posKostantDeg A γ) : SerreUEA A) =
        (LinearMap.mul' ℚ (SerreUEA A) ∘ₗ
          (HopfAlgebra.antipode ℚ (A := SerreUEA A)).rTensor (SerreUEA A))
          ((TensorProduct.map (serreUEAProj A (natToIntRootDeg p.1))
            (serreUEAProj A (natToIntRootDeg p.2)))
              (Coalgebra.comul (R := ℚ) (y : SerreUEA A))) := by
    intro p hp
    have hpeq := Finset.mem_antidiagonal.mp hp
    rw [dite_eq_left hpeq, coe_posKostantDegCast]
    have hmul : ∀ t : posKostantDeg A p.1 ⊗[ℤ] posKostantDeg A p.2,
        ((posKostantMulComponent A p.1 p.2
          (TensorProduct.map (posKostantAntipodeComponent A p.1) LinearMap.id t) :
            posKostantDeg A (p.1 + p.2)) : SerreUEA A) =
          (LinearMap.mul' ℚ (SerreUEA A) ∘ₗ
            (HopfAlgebra.antipode ℚ (A := SerreUEA A)).rTensor (SerreUEA A))
            (posKostantDegTensorMap A p.1 p.2 t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul a b => simp [LinearMap.rTensor_tmul]
      | add x₁ x₂ h₁ h₂ =>
        rw [LinearMap.map_add, LinearMap.map_add, ← posKostantDegVal_apply A (p.1 + p.2),
          map_add, posKostantDegVal_apply, posKostantDegVal_apply, h₁, h₂,
          ← LinearMap.map_add, ← LinearMap.map_add]
    rw [hmul, posKostantDegTensorMap_comulComponent, coe_posKostantDegCast]
  have hproj_sum : ∑ p ∈ Finset.antidiagonal γ,
      (TensorProduct.map (serreUEAProj A (natToIntRootDeg p.1))
        (serreUEAProj A (natToIntRootDeg p.2))) (Coalgebra.comul (R := ℚ) (y : SerreUEA A)) =
      Coalgebra.comul (R := ℚ) (y : SerreUEA A) := by
    have h := congrArg (posKostantTensorMap A) (posKostantComul_eq_sum_antidiagonal A γ y)
    rw [posKostantTensorMap_posKostantComul, map_sum] at h
    refine (h.trans (Finset.sum_congr rfl fun p _ ↦ ?_)).symm
    have hcomm : ∀ t : posKostantSubring A ⊗[ℤ] posKostantSubring A,
        posKostantTensorMap A
            ((TensorProduct.map (posKostantDeg A p.1).subtype (posKostantDeg A p.2).subtype)
              ((TensorProduct.map (posKostantProj A p.1) (posKostantProj A p.2)) t)) =
          (TensorProduct.map (serreUEAProj A (natToIntRootDeg p.1))
            (serreUEAProj A (natToIntRootDeg p.2))) (posKostantTensorMap A t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul a b => simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hcomm, posKostantTensorMap_posKostantComul]
  have hL_deg : (∑ p ∈ Finset.antidiagonal γ,
      ((if h : p.1 + p.2 = γ then
          posKostantDegCast A h (posKostantMulComponent A p.1 p.2
            (TensorProduct.map (posKostantAntipodeComponent A p.1) LinearMap.id
              (posKostantComulComponent A p.1 p.2 (posKostantDegCast A h.symm y))))
        else 0 : posKostantDeg A γ) : SerreUEA A)) ∈
      serreUEADeg A (natToIntRootDeg γ) :=
    Submodule.sum_mem _ fun p hp ↦ by
      have hpeq := Finset.mem_antidiagonal.mp hp
      rw [dite_eq_left hpeq]
      exact (mem_posKostantDeg_iff A γ _).mp (posKostantDegCast A hpeq _).2
  have heq : (∑ p ∈ Finset.antidiagonal γ,
      ((if h : p.1 + p.2 = γ then
          posKostantDegCast A h (posKostantMulComponent A p.1 p.2
            (TensorProduct.map (posKostantAntipodeComponent A p.1) LinearMap.id
              (posKostantComulComponent A p.1 p.2 (posKostantDegCast A h.symm y))))
        else 0 : posKostantDeg A γ) : SerreUEA A)) =
      algebraMap ℚ (SerreUEA A) (Coalgebra.counit (R := ℚ) (y : SerreUEA A)) := by
    rw [Finset.sum_congr rfl hterm, ← map_sum, hproj_sum, LinearMap.comp_apply,
      HopfAlgebra.mul_antipode_rTensor_comul_apply]
  have hproj := congrArg (serreUEAProj A (natToIntRootDeg γ)) heq
  rw [serreUEAProj_of_mem A hL_deg, Algebra.algebraMap_eq_smul_one, map_smul,
    serreUEAProj_of_mem_ne A (SetLike.one_mem_graded _) (fun hh ↦ hγ (by
      rw [← natToIntRootDeg_zero] at hh
      exact natToIntRootDeg_injective hh.symm)), smul_zero] at hproj
  exact hproj

/-- Left inverse law for convolution of group-like formal positive Kostant series. -/
theorem invSeries_mul {A : Matrix B B ℤ} {k : Type u} [Field k] (g : PosKostantGroupLike A k) :
    mulSeries (invSeries g) g = oneSeries := by
  classical
  ext γ; dsimp only [mulSeries, invSeries]
  by_cases hγ : γ = 0
  · subst hγ
    rw [Finsupp.antidiagonal_zero, Finset.sum_singleton, oneSeries_coeff,
      dite_eq_left (rfl : (0 : B →₀ ℕ) = 0),
      posKostantDegCast_refl, LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id,
      LinearMap.id_apply, posKostantMulCast_of_eq A k (add_zero 0), g.coeff_zero,
      posKostantAntipodeK_tmul]
    have hS1 : posKostantAntipodeComponent A 0 (posKostantDegOne A) = posKostantDegOne A := by
      apply posKostantDegVal_injective A 0
      rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantAntipodeComponent,
        coe_posKostantDegOne]
      exact HopfAlgebra.antipode_one (R := ℚ) (A := SerreUEA A)
    have h11 : posKostantDegCast A (add_zero (0 : B →₀ ℕ))
        (posKostantMulComponent A (0, 0).1 (0, 0).2
          (posKostantDegOne A ⊗ₜ[ℤ] posKostantDegOne A)) = posKostantDegOne A := by
      apply posKostantDegVal_injective A 0; simp
    rw [hS1, posKostantMulK_tmul, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
      mul_one, h11]
  · rw [oneSeries_coeff, dite_eq_right hγ]
    have hconv : ∀ p ∈ Finset.antidiagonal γ,
        posKostantMulCast A k γ p (posKostantAntipodeK A k p.1 (g.coeff p.1)) (g.coeff p.2) =
          (if h : p.1 + p.2 = γ then
            ((posKostantDegCast A h).toLinearMap.baseChange k ∘ₗ posKostantMulK A k p.1 p.2 ∘ₗ
              TensorProduct.map (posKostantAntipodeK A k p.1) LinearMap.id ∘ₗ
                posKostantComulK A k p.1 p.2 ∘ₗ
                  (posKostantDegCast A h.symm).toLinearMap.baseChange k) (g.coeff γ)
          else 0) := by
      intro p hp
      have hpeq := Finset.mem_antidiagonal.mp hp
      rw [dite_eq_left hpeq, posKostantMulCast_of_eq A k hpeq]
      simp only [LinearMap.comp_apply,
        posKostantDegCast_baseChange_coeff A k hpeq.symm g.coeff,
        g.comul_eq p.1 p.2, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [Finset.sum_congr rfl hconv]
    let z := g.coeff γ
    change (∑ p ∈ Finset.antidiagonal γ,
      if h : p.1 + p.2 = γ then
        ((posKostantDegCast A h).toLinearMap.baseChange k ∘ₗ posKostantMulK A k p.1 p.2 ∘ₗ
          TensorProduct.map (posKostantAntipodeK A k p.1) LinearMap.id ∘ₗ
            posKostantComulK A k p.1 p.2 ∘ₗ
              (posKostantDegCast A h.symm).toLinearMap.baseChange k) z
      else 0) = 0
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      have hsplit : ∀ p ∈ Finset.antidiagonal γ,
          (if h : p.1 + p.2 = γ then
            ((posKostantDegCast A h).toLinearMap.baseChange k ∘ₗ posKostantMulK A k p.1 p.2 ∘ₗ
              TensorProduct.map (posKostantAntipodeK A k p.1) LinearMap.id ∘ₗ
                posKostantComulK A k p.1 p.2 ∘ₗ
                  (posKostantDegCast A h.symm).toLinearMap.baseChange k) (z₁ + z₂)
          else 0) =
            (if h : p.1 + p.2 = γ then
              ((posKostantDegCast A h).toLinearMap.baseChange k ∘ₗ posKostantMulK A k p.1 p.2 ∘ₗ
                TensorProduct.map (posKostantAntipodeK A k p.1) LinearMap.id ∘ₗ
                  posKostantComulK A k p.1 p.2 ∘ₗ
                    (posKostantDegCast A h.symm).toLinearMap.baseChange k) z₁
            else 0) +
            (if h : p.1 + p.2 = γ then
              ((posKostantDegCast A h).toLinearMap.baseChange k ∘ₗ posKostantMulK A k p.1 p.2 ∘ₗ
                TensorProduct.map (posKostantAntipodeK A k p.1) LinearMap.id ∘ₗ
                  posKostantComulK A k p.1 p.2 ∘ₗ
                    (posKostantDegCast A h.symm).toLinearMap.baseChange k) z₂
            else 0) := fun p hp ↦ by
        have hpeq := Finset.mem_antidiagonal.mp hp
        rw [dite_eq_left hpeq, dite_eq_left hpeq, dite_eq_left hpeq, map_add]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, h₁, h₂, add_zero]
    | tmul c y =>
      have hstep : ∀ p ∈ Finset.antidiagonal γ,
          (if h : p.1 + p.2 = γ then
            ((posKostantDegCast A h).toLinearMap.baseChange k ∘ₗ posKostantMulK A k p.1 p.2 ∘ₗ
              TensorProduct.map (posKostantAntipodeK A k p.1) LinearMap.id ∘ₗ
                posKostantComulK A k p.1 p.2 ∘ₗ
                  (posKostantDegCast A h.symm).toLinearMap.baseChange k) (c ⊗ₜ[ℤ] y)
          else 0) =
            c ⊗ₜ[ℤ] (if h : p.1 + p.2 = γ then
              posKostantDegCast A h (posKostantMulComponent A p.1 p.2
                (TensorProduct.map (posKostantAntipodeComponent A p.1) LinearMap.id
                  (posKostantComulComponent A p.1 p.2 (posKostantDegCast A h.symm y))))
            else 0) := fun p hp ↦ by
        have hpeq := Finset.mem_antidiagonal.mp hp
        rw [dite_eq_left hpeq, dite_eq_left hpeq]
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
          posKostantComulK_smul_tmul]
        have hinner : ∀ t : posKostantDeg A p.1 ⊗[ℤ] posKostantDeg A p.2,
            (posKostantDegCast A hpeq).toLinearMap.baseChange k (posKostantMulK A k p.1 p.2
              (TensorProduct.map (posKostantAntipodeK A k p.1) LinearMap.id
                (c • (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
                  (posKostantDeg A p.1) (posKostantDeg A p.2)).toLinearMap
                    ((1 : k) ⊗ₜ[ℤ] t)))) =
              c ⊗ₜ[ℤ] posKostantDegCast A hpeq (posKostantMulComponent A p.1 p.2
                (TensorProduct.map (posKostantAntipodeComponent A p.1) LinearMap.id t)) := by
          intro t
          let D := (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
            (posKostantDeg A p.1) (posKostantDeg A p.2)).toLinearMap
          let M₁ := TensorProduct.map (posKostantAntipodeK A k p.1) (LinearMap.id (R := k)
            (M := k ⊗[ℤ] posKostantDeg A p.2))
          let L := ((posKostantDegCast A hpeq).toLinearMap.baseChange k).comp
            (posKostantMulK A k p.1 p.2)
          change L (M₁ (c • D ((1 : k) ⊗ₜ[ℤ] t))) = _
          induction t using TensorProduct.inductionOn with
          | tmul a b =>
            dsimp only [L, M₁, D]
            simp only [LinearMap.comp_apply,
              TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
              TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.map_tmul,
              posKostantAntipodeK_tmul, LinearMap.id_apply, posKostantMulK_tmul,
              LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
          | add u₁ u₂ hu₁ hu₂ =>
            rw [TensorProduct.tmul_add, D.map_add, smul_add, M₁.map_add, L.map_add, hu₁, hu₂,
              LinearMap.map_add, LinearMap.map_add, LinearEquiv.map_add, TensorProduct.tmul_add]
        exact hinner _
      rw [Finset.sum_congr rfl hstep, ← TensorProduct.tmul_sum,
        sum_antidiagonal_antipode_mul_id_ℤ A γ hγ y, TensorProduct.tmul_zero]

/-- Group structure on `PosKostantGroupLike A k` via convolution and the graded antipode. -/
noncomputable instance instGroupPosKostantGroupLike {A : Matrix B B ℤ} {k : Type u} [Field k] :
    Group (PosKostantGroupLike A k) where
  mul := mulSeries; one := oneSeries; inv := invSeries; mul_assoc := mulSeries_assoc
  one_mul := oneSeries_mul; mul_one := mul_oneSeries; inv_mul_cancel := invSeries_mul

@[simp] theorem one_coeff {A : Matrix B B ℤ} {k : Type u} [Field k] (β : B →₀ ℕ) :
    (1 : PosKostantGroupLike A k).coeff β = if h : β = 0 then
        (posKostantDegCast A h.symm).toLinearMap.baseChange k ((1 : k) ⊗ₜ[ℤ] posKostantDegOne A)
      else 0 := oneSeries_coeff β

@[simp] theorem mul_coeff {A : Matrix B B ℤ} {k : Type u} [Field k]
    (g h : PosKostantGroupLike A k) (γ : B →₀ ℕ) : (g * h).coeff γ =
      ∑ p ∈ Finset.antidiagonal γ, posKostantMulCast A k γ p (g.coeff p.1) (h.coeff p.2) :=
  mulSeries_coeff g h γ

@[simp] theorem inv_coeff {A : Matrix B B ℤ} {k : Type u} [Field k] (g : PosKostantGroupLike A k)
    (β : B →₀ ℕ) : g⁻¹.coeff β = posKostantAntipodeK A k β (g.coeff β) := invSeries_coeff g β
end PosKostantGroupLike
end GroupLikeSeries
end AlgebraicGeometry.Parahoric
