/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ParabolicHarishChandra
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.AdjointAction.Matrix
import TauCeti.Algebra.Lie.AdjointAction.SymmetricInvariants
import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.AssociatedGraded
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Center
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.DegreeFiltration
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.RingTheory.MvPolynomial.Dominant
import TauCeti.RingTheory.MvPolynomial.MatrixExponential

/-!
# Borel Cartan Projection and PBW-Symbol Injectivity on `parabolicLevi`

For the block-diagonal Levi subalgebra `parabolicLevi n j` of `𝔤𝔩ₙ(ℂ)`, we construct the triangular
Poincaré–Birkhoff–Witt projection `leviPolyProj n j` onto `MvPolynomial (Fin n) ℂ` (identified with
the enveloping algebra of `diagonalCartan ℂ (Fin n)`), establish its generator multiplication rules
and PBW-symbol compatibility, and prove that `leviPolyProj n j` has trivial kernel on the center
`Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (parabolicLevi n j))`.

## Main declarations

* `leviPolyProj`
* `leviPolyProj_algebraMap`
* `leviPolyProj_ι_mul_of_strictUpper`
* `leviPolyProj_mul_ι_of_strictLower`
* `leviPolyProj_ι_diag_mul`
* `leviPolyProj_eq_zero_imp_eq_zero`
-/

public section

namespace PaperLib


namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ParabolicCapelli

open Finset Matrix
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Triangular PBW Decomposition of `parabolicLevi` and `leviPolyProj` -/

private theorem strictUpper_mul_mem {n : ℕ} {A B : GlMat n}
    (hA : ∀ a b : Fin n, b ≤ a → A a b = 0)
    (hB : ∀ a b : Fin n, b ≤ a → B a b = 0)
    (a b : Fin n) (hba : b ≤ a) :
    (A * B) a b = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rcases le_or_gt c a with hca | hac
  · rw [hA a c hca, zero_mul]
  · rw [hB c b (hba.trans hac.le), mul_zero]

private theorem strictLower_mul_mem {n : ℕ} {A B : GlMat n}
    (hA : ∀ a b : Fin n, a ≤ b → A a b = 0)
    (hB : ∀ a b : Fin n, a ≤ b → B a b = 0)
    (a b : Fin n) (hab : a ≤ b) :
    (A * B) a b = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rcases le_or_gt a c with hac | hca
  · rw [hA a c hac, zero_mul]
  · rw [hB c b (hca.le.trans hab), mul_zero]

private def leviUpperNil (n j : ℕ) : LieSubalgebra ℂ (parabolicLevi n j) where
  carrier := { X | ∀ a b : Fin n, b ≤ a → X.1 a b = 0 }
  add_mem' {X Y} hX hY a b hba := by
    change (X.1 + Y.1) a b = 0
    rw [Matrix.add_apply, hX a b hba, hY a b hba, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c {X} hX a b hba := by
    change (c • X.1) a b = 0
    rw [Matrix.smul_apply, hX a b hba, smul_zero]
  lie_mem' {X Y} hX hY a b hba := by
    change (X.1 * Y.1 - Y.1 * X.1) a b = 0
    rw [Matrix.sub_apply, strictUpper_mul_mem hX hY a b hba,
      strictUpper_mul_mem hY hX a b hba, sub_zero]

private def leviLowerNil (n j : ℕ) : LieSubalgebra ℂ (parabolicLevi n j) where
  carrier := { X | ∀ a b : Fin n, a ≤ b → X.1 a b = 0 }
  add_mem' {X Y} hX hY a b hab := by
    change (X.1 + Y.1) a b = 0
    rw [Matrix.add_apply, hX a b hab, hY a b hab, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c {X} hX a b hab := by
    change (c • X.1) a b = 0
    rw [Matrix.smul_apply, hX a b hab, smul_zero]
  lie_mem' {X Y} hX hY a b hab := by
    change (X.1 * Y.1 - Y.1 * X.1) a b = 0
    rw [Matrix.sub_apply, strictLower_mul_mem hX hY a b hab,
      strictLower_mul_mem hY hX a b hab, sub_zero]

private def leviLowerBorel (n j : ℕ) : LieSubalgebra ℂ (parabolicLevi n j) where
  carrier := { X | ∀ a b : Fin n, a < b → X.1 a b = 0 }
  add_mem' {X Y} hX hY a b hab := by
    change (X.1 + Y.1) a b = 0
    rw [Matrix.add_apply, hX a b hab, hY a b hab, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c {X} hX a b hab := by
    change (c • X.1) a b = 0
    rw [Matrix.smul_apply, hX a b hab, smul_zero]
  lie_mem' {X Y} hX hY a b hab := by
    have hmul : ∀ {A B : GlMat n},
        (∀ p q : Fin n, p < q → A p q = 0) →
        (∀ p q : Fin n, p < q → B p q = 0) →
        (A * B) a b = 0 := by
      intro A B hA hB
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rcases lt_or_ge a c with hac | hca
      · rw [hA a c hac, zero_mul]
      · rw [hB c b (lt_of_le_of_lt hca hab), mul_zero]
    change (X.1 * Y.1 - Y.1 * X.1) a b = 0
    rw [Matrix.sub_apply, hmul hX hY, hmul hY hX, sub_zero]

private def leviCartan (n j : ℕ) : LieSubalgebra ℂ (parabolicLevi n j) where
  carrier := { X | X.1 ∈ TauCeti.diagonalCartan ℂ (Fin n) }
  add_mem' hX hY := (TauCeti.diagonalCartan ℂ (Fin n)).add_mem hX hY
  zero_mem' := (TauCeti.diagonalCartan ℂ (Fin n)).zero_mem
  smul_mem' c _ hX := (TauCeti.diagonalCartan ℂ (Fin n)).smul_mem c hX
  lie_mem' hX hY := (TauCeti.diagonalCartan ℂ (Fin n)).lie_mem hX hY

private theorem diagonalCartan_le_parabolicLevi (n j : ℕ) :
    TauCeti.diagonalCartan ℂ (Fin n) ≤ parabolicLevi n j := by
  intro X hX
  rw [mem_parabolicLevi_iff]
  intro a b hab
  have hne : a ≠ b := fun h ↦ hab (h ▸ Iff.rfl)
  exact TauCeti.mem_diagonalCartan_iff.mp hX a b hne

private def leviCartanEquiv (n j : ℕ) :
    TauCeti.diagonalCartan ℂ (Fin n) ≃ₗ⁅ℂ⁆ leviCartan n j where
  toFun D := ⟨⟨D.1, diagonalCartan_le_parabolicLevi n j D.2⟩, D.2⟩
  invFun X := ⟨X.1.1, X.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private def leviCartanIncl (n j : ℕ) :
    TauCeti.diagonalCartan ℂ (Fin n) →ₗ⁅ℂ⁆ parabolicLevi n j :=
  (leviCartan n j).incl.comp (leviCartanEquiv n j).toLieHom

private theorem leviCartan_le_lowerBorel (n j : ℕ) :
    leviCartan n j ≤ leviLowerBorel n j :=
  fun _ hX a b hab ↦ TauCeti.mem_diagonalCartan_iff.mp hX a b hab.ne

private theorem leviLowerNil_le_lowerBorel (n j : ℕ) :
    leviLowerNil n j ≤ leviLowerBorel n j :=
  fun _ hX a b hab ↦ hX a b hab.le

private def cartanInLowerBorel (n j : ℕ) : LieSubalgebra ℂ (leviLowerBorel n j) where
  carrier := { X | X.1 ∈ leviCartan n j }
  add_mem' hX hY := (leviCartan n j).add_mem hX hY
  zero_mem' := (leviCartan n j).zero_mem
  smul_mem' c _ hX := (leviCartan n j).smul_mem c hX
  lie_mem' hX hY := (leviCartan n j).lie_mem hX hY

private def lowerNilInLowerBorel (n j : ℕ) : LieSubalgebra ℂ (leviLowerBorel n j) where
  carrier := { X | X.1 ∈ leviLowerNil n j }
  add_mem' hX hY := (leviLowerNil n j).add_mem hX hY
  zero_mem' := (leviLowerNil n j).zero_mem
  smul_mem' c _ hX := (leviLowerNil n j).smul_mem c hX
  lie_mem' hX hY := (leviLowerNil n j).lie_mem hX hY

private def cartanEquivInLowerBorel (n j : ℕ) :
    TauCeti.diagonalCartan ℂ (Fin n) ≃ₗ⁅ℂ⁆ cartanInLowerBorel n j where
  toFun D := ⟨⟨⟨D.1, diagonalCartan_le_parabolicLevi n j D.2⟩,
    leviCartan_le_lowerBorel n j D.2⟩, D.2⟩
  invFun Y := ⟨Y.1.1.1, Y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private def lowerNilEquivInLowerBorel (n j : ℕ) :
    leviLowerNil n j ≃ₗ⁅ℂ⁆ lowerNilInLowerBorel n j where
  toFun X := ⟨⟨X.1, leviLowerNil_le_lowerBorel n j X.2⟩, X.2⟩
  invFun Y := ⟨Y.1.1, Y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem isCompl_leviUpperNil_lowerBorel (n j : ℕ) :
    IsCompl (leviUpperNil n j : Submodule ℂ (parabolicLevi n j))
      (leviLowerBorel n j : Submodule ℂ (parabolicLevi n j)) := by
  refine ⟨Submodule.disjoint_def.mpr fun X hU hB ↦ ?_, codisjoint_iff.mpr ?_⟩
  · apply Subtype.ext
    ext a b
    rcases lt_or_ge a b with hab | hba
    · exact hB a b hab
    · exact hU a b hba
  · rw [eq_top_iff]
    intro X _
    let X₁ : GlMat n := Matrix.of fun a b ↦ if a < b then X.1 a b else 0
    have h₁L : X₁ ∈ parabolicLevi n j := mem_parabolicLevi_iff.mpr fun a b hab ↦ by
      simp [X₁, mem_parabolicLevi_iff.mp X.2 a b hab]
    have h₁ : (⟨X₁, h₁L⟩ : parabolicLevi n j) ∈ leviUpperNil n j := by
      intro a b hba
      change X₁ a b = 0
      simp [X₁, not_lt.mpr hba]
    have h₂ : X - ⟨X₁, h₁L⟩ ∈ leviLowerBorel n j := by
      intro a b hab
      change X.1 a b - X₁ a b = 0
      simp [X₁, hab]
    exact Submodule.mem_sup.mpr ⟨⟨X₁, h₁L⟩, h₁, X - ⟨X₁, h₁L⟩, h₂, add_sub_cancel _ _⟩

private theorem isCompl_cartanInLowerBorel_lowerNilInLowerBorel (n j : ℕ) :
    IsCompl (cartanInLowerBorel n j : Submodule ℂ (leviLowerBorel n j))
      (lowerNilInLowerBorel n j : Submodule ℂ (leviLowerBorel n j)) := by
  refine ⟨Submodule.disjoint_def.mpr fun X hC hN ↦ ?_, codisjoint_iff.mpr ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · exact hN a a le_rfl
    · exact TauCeti.mem_diagonalCartan_iff.mp hC a b hab
  · rw [eq_top_iff]
    intro X _
    let X_D : GlMat n := Matrix.diagonal (Matrix.diag X.1.1)
    have hDC : X_D ∈ TauCeti.diagonalCartan ℂ (Fin n) := TauCeti.diagonal_mem_diagonalCartan _
    have hDL : X_D ∈ parabolicLevi n j := diagonalCartan_le_parabolicLevi n j hDC
    let dElt : parabolicLevi n j := ⟨X_D, hDL⟩
    have hdB : dElt ∈ leviLowerBorel n j := leviCartan_le_lowerBorel n j hDC
    have hnN : X.1 - dElt ∈ leviLowerNil n j := by
      intro a b hab
      change X.1.1 a b - X_D a b = 0
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp [X_D]
      · simp [X_D, Matrix.diagonal_apply_ne _ hlt.ne, X.2 a b hlt]
    refine Submodule.mem_sup.mpr
      ⟨⟨dElt, hdB⟩, hDC,
        ⟨X.1 - dElt, leviLowerNil_le_lowerBorel n j hnN⟩, hnN, ?_⟩
    apply Subtype.ext
    exact add_sub_cancel dElt X.1

private noncomputable def leviLowerBorelMulEquiv (n j : ℕ) :
    UniversalEnvelopingAlgebra ℂ (TauCeti.diagonalCartan ℂ (Fin n)) ⊗[ℂ]
      UniversalEnvelopingAlgebra ℂ (leviLowerNil n j) ≃ₗ[ℂ]
    UniversalEnvelopingAlgebra ℂ (leviLowerBorel n j) :=
  (TensorProduct.congr
    (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (cartanEquivInLowerBorel n j)).toLinearEquiv
    (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (lowerNilEquivInLowerBorel n j)).toLinearEquiv
  ).trans (LieSubalgebra.mulEquiv _ _ (isCompl_cartanInLowerBorel_lowerNilInLowerBorel n j))

private noncomputable def leviTriangularEquiv (n j : ℕ) :
    UniversalEnvelopingAlgebra ℂ (leviUpperNil n j) ⊗[ℂ]
      (UniversalEnvelopingAlgebra ℂ (TauCeti.diagonalCartan ℂ (Fin n)) ⊗[ℂ]
        UniversalEnvelopingAlgebra ℂ (leviLowerNil n j)) ≃ₗ[ℂ]
    UniversalEnvelopingAlgebra ℂ (parabolicLevi n j) :=
  (TensorProduct.congr (LinearEquiv.refl ℂ _) (leviLowerBorelMulEquiv n j)).trans
    (LieSubalgebra.mulEquiv _ _ (isCompl_leviUpperNil_lowerBorel n j))

private theorem leviTriangularEquiv_tmul (n j : ℕ)
    (uPos : UniversalEnvelopingAlgebra ℂ (leviUpperNil n j))
    (uCartan : UniversalEnvelopingAlgebra ℂ (TauCeti.diagonalCartan ℂ (Fin n)))
    (uNeg : UniversalEnvelopingAlgebra ℂ (leviLowerNil n j)) :
    leviTriangularEquiv n j (uPos ⊗ₜ (uCartan ⊗ₜ uNeg)) =
      ueaMap (leviUpperNil n j).incl uPos *
        ueaMap (leviCartanIncl n j) uCartan *
        ueaMap (leviLowerNil n j).incl uNeg := by
  have hcC :
      (ueaMap (leviLowerBorel n j).incl).comp
        ((ueaMap (cartanInLowerBorel n j).incl).comp
          (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
            (cartanEquivInLowerBorel n j)).toAlgHom) =
        ueaMap (leviCartanIncl n j) := by
    rw [mapEquiv_toAlgHom_eq_ueaMap, ueaMap_comp, ueaMap_comp]
    rfl
  have hcN :
      (ueaMap (leviLowerBorel n j).incl).comp
        ((ueaMap (lowerNilInLowerBorel n j).incl).comp
          (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
            (lowerNilEquivInLowerBorel n j)).toAlgHom) =
        ueaMap (leviLowerNil n j).incl := by
    rw [mapEquiv_toAlgHom_eq_ueaMap, ueaMap_comp, ueaMap_comp]
    rfl
  have h1 := AlgHom.congr_fun hcC uCartan
  have h2 := AlgHom.congr_fun hcN uNeg
  simp only [AlgHom.comp_apply] at h1 h2
  simp only [leviTriangularEquiv, leviLowerBorelMulEquiv, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, LieSubalgebra.mulEquiv_tmul,
    AlgEquiv.toLinearEquiv_apply]
  rw [map_mul]
  change TauCeti.UniversalEnvelopingAlgebra.map ℂ (leviUpperNil n j).incl uPos *
    (ueaMap (leviLowerBorel n j).incl
      (ueaMap (cartanInLowerBorel n j).incl
        ((TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (cartanEquivInLowerBorel n j)).toAlgHom
          uCartan)) *
    ueaMap (leviLowerBorel n j).incl
      (ueaMap (lowerNilInLowerBorel n j).incl
        ((TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (lowerNilEquivInLowerBorel n j)).toAlgHom
          uNeg))) = _
  rw [h1, h2, mul_assoc]

private noncomputable def leviCartanProj (n j : ℕ) :
    UniversalEnvelopingAlgebra ℂ (parabolicLevi n j) →ₗ[ℂ]
      UniversalEnvelopingAlgebra ℂ (TauCeti.diagonalCartan ℂ (Fin n)) :=
  (TensorProduct.lid ℂ _).toLinearMap ∘ₗ
    TensorProduct.map (Coalgebra.counit (R := ℂ))
      ((TensorProduct.rid ℂ _).toLinearMap ∘ₗ
        (Coalgebra.counit (R := ℂ)).lTensor _) ∘ₗ
    (leviTriangularEquiv n j).symm.toLinearMap

private theorem leviCartanProj_tmul (n j : ℕ)
    (uPos : UniversalEnvelopingAlgebra ℂ (leviUpperNil n j))
    (uCartan : UniversalEnvelopingAlgebra ℂ (TauCeti.diagonalCartan ℂ (Fin n)))
    (uNeg : UniversalEnvelopingAlgebra ℂ (leviLowerNil n j)) :
    leviCartanProj n j
        (ueaMap (leviUpperNil n j).incl uPos *
          ueaMap (leviCartanIncl n j) uCartan *
          ueaMap (leviLowerNil n j).incl uNeg) =
      (Coalgebra.counit (R := ℂ) uPos * Coalgebra.counit (R := ℂ) uNeg) • uCartan := by
  rw [← leviTriangularEquiv_tmul]
  simp [leviCartanProj, mul_smul, smul_comm (Coalgebra.counit (R := ℂ) uPos)]

private theorem leviCartanProj_algebraMap (n j : ℕ) (r : ℂ) :
    leviCartanProj n j (algebraMap ℂ _ r) = algebraMap ℂ _ r := by
  rw [← AlgHom.commutes (ueaMap (leviCartanIncl n j)) r]
  simpa using leviCartanProj_tmul n j 1 (algebraMap ℂ _ r) 1

private theorem linearMap_ext_leviTriangular {n j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {g₁ g₂ : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j) →ₗ[ℂ] M}
    (hg : ∀ uPos uCartan uNeg,
      g₁ (ueaMap (leviUpperNil n j).incl uPos *
          ueaMap (leviCartanIncl n j) uCartan *
          ueaMap (leviLowerNil n j).incl uNeg) =
      g₂ (ueaMap (leviUpperNil n j).incl uPos *
          ueaMap (leviCartanIncl n j) uCartan *
          ueaMap (leviLowerNil n j).incl uNeg)) :
    g₁ = g₂ := by
  have hcomp : g₁ ∘ₗ (leviTriangularEquiv n j).toLinearMap =
      g₂ ∘ₗ (leviTriangularEquiv n j).toLinearMap :=
    TensorProduct.ext_threefold' fun uPos uCartan uNeg ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, leviTriangularEquiv_tmul] using
        hg uPos uCartan uNeg
  refine LinearMap.ext fun u ↦ ?_
  obtain ⟨t, rfl⟩ := (leviTriangularEquiv n j).surjective u
  exact LinearMap.congr_fun hcomp t

private theorem leviCartanProj_ι_mul_of_mem_upperNil {n j : ℕ} {x : parabolicLevi n j}
    (hx : x ∈ leviUpperNil n j) (u : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) :
    leviCartanProj n j (UniversalEnvelopingAlgebra.ι ℂ x * u) = 0 := by
  have hι : UniversalEnvelopingAlgebra.ι ℂ x =
      ueaMap (leviUpperNil n j).incl
        (UniversalEnvelopingAlgebra.ι ℂ (⟨x, hx⟩ : leviUpperNil n j)) := by
    rw [ueaMap_ι, LieSubalgebra.coe_incl]
  have hlin : leviCartanProj n j ∘ₗ LinearMap.mulLeft ℂ (UniversalEnvelopingAlgebra.ι ℂ x) = 0 := by
    refine linearMap_ext_leviTriangular fun uPos uCartan uNeg ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, ← mul_assoc, hι, ← map_mul,
      leviCartanProj_tmul]
    simp
  simpa using LinearMap.congr_fun hlin u

private theorem leviCartanProj_mul_ι_of_mem_lowerNil {n j : ℕ} {x : parabolicLevi n j}
    (hx : x ∈ leviLowerNil n j) (u : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) :
    leviCartanProj n j (u * UniversalEnvelopingAlgebra.ι ℂ x) = 0 := by
  have hι : UniversalEnvelopingAlgebra.ι ℂ x =
      ueaMap (leviLowerNil n j).incl
        (UniversalEnvelopingAlgebra.ι ℂ (⟨x, hx⟩ : leviLowerNil n j)) := by
    rw [ueaMap_ι, LieSubalgebra.coe_incl]
  have hlin :
      leviCartanProj n j ∘ₗ LinearMap.mulRight ℂ (UniversalEnvelopingAlgebra.ι ℂ x) = 0 := by
    refine linearMap_ext_leviTriangular fun uPos uCartan uNeg ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc, hι, ← map_mul,
      leviCartanProj_tmul]
    simp
  simpa using LinearMap.congr_fun hlin u

private theorem leviCartanProj_ι_cartan_mul {n j : ℕ}
    (h : TauCeti.diagonalCartan ℂ (Fin n))
    (u : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) :
    leviCartanProj n j (UniversalEnvelopingAlgebra.ι ℂ (leviCartanIncl n j h) * u) =
      UniversalEnvelopingAlgebra.ι ℂ h * leviCartanProj n j u := by
  have hcomm_pos : ∀ uPos : UniversalEnvelopingAlgebra ℂ (leviUpperNil n j),
      ∃ g : UniversalEnvelopingAlgebra ℂ (leviUpperNil n j),
        Coalgebra.counit (R := ℂ) g = 0 ∧
        UniversalEnvelopingAlgebra.ι ℂ (leviCartanIncl n j h) *
            ueaMap (leviUpperNil n j).incl uPos =
          ueaMap (leviUpperNil n j).incl uPos *
              UniversalEnvelopingAlgebra.ι ℂ (leviCartanIncl n j h) +
            ueaMap (leviUpperNil n j).incl g := by
    intro uPos
    induction uPos using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι y =>
        have hy : ⁅leviCartanIncl n j h, (y : parabolicLevi n j)⁆ ∈ leviUpperNil n j := by
          intro a b hba
          change ⁅h.1, y.1.1⁆ a b = 0
          rw [TauCeti.lie_apply_of_mem_diagonalCartan h.2, y.2 a b hba, mul_zero]
        refine ⟨UniversalEnvelopingAlgebra.ι ℂ ⟨_, hy⟩,
          TauCeti.UniversalEnvelopingAlgebra.counit_ι ℂ _ _, ?_⟩
        simp only [ueaMap_ι, LieSubalgebra.coe_incl, LieHom.map_lie,
          LieRing.of_associative_ring_bracket]
        abel
    | algebraMap r =>
        exact ⟨0, map_zero _, by simp [Algebra.commutes]⟩
    | add a b ha hb =>
        obtain ⟨ga, hga0, hga⟩ := ha
        obtain ⟨gb, hgb0, hgb⟩ := hb
        refine ⟨ga + gb, by simp [hga0, hgb0], ?_⟩
        simp only [map_add, mul_add, add_mul, hga, hgb]
        abel
    | mul a b ha hb =>
        obtain ⟨ga, hga0, hga⟩ := ha
        obtain ⟨gb, hgb0, hgb⟩ := hb
        refine ⟨ga * b + a * gb, by simp [hga0, hgb0], ?_⟩
        rw [map_mul, ← mul_assoc, hga, add_mul, mul_assoc, hgb]
        simp only [map_add, map_mul]
        noncomm_ring
  have hι : UniversalEnvelopingAlgebra.ι ℂ (leviCartanIncl n j h) =
      ueaMap (leviCartanIncl n j) (UniversalEnvelopingAlgebra.ι ℂ h) := by
    rw [ueaMap_ι]
  let hU : UniversalEnvelopingAlgebra ℂ (TauCeti.diagonalCartan ℂ (Fin n)) :=
    UniversalEnvelopingAlgebra.ι ℂ h
  have hlin :
      leviCartanProj n j ∘ₗ
          LinearMap.mulLeft ℂ (UniversalEnvelopingAlgebra.ι ℂ (leviCartanIncl n j h)) =
        LinearMap.mulLeft ℂ hU ∘ₗ leviCartanProj n j := by
    refine linearMap_ext_leviTriangular fun uPos uCartan uNeg ↦ ?_
    obtain ⟨g, hg0, hfg⟩ := hcomm_pos uPos
    have hmul :
        UniversalEnvelopingAlgebra.ι ℂ (leviCartanIncl n j h) *
            (ueaMap (leviUpperNil n j).incl uPos *
              ueaMap (leviCartanIncl n j) uCartan *
              ueaMap (leviLowerNil n j).incl uNeg) =
          ueaMap (leviUpperNil n j).incl uPos *
              ueaMap (leviCartanIncl n j) (hU * uCartan) *
              ueaMap (leviLowerNil n j).incl uNeg +
            ueaMap (leviUpperNil n j).incl g *
              ueaMap (leviCartanIncl n j) uCartan *
              ueaMap (leviLowerNil n j).incl uNeg := by
      rw [← mul_assoc, ← mul_assoc, hfg, add_mul, add_mul,
        mul_assoc _ (UniversalEnvelopingAlgebra.ι ℂ _), hι, ← map_mul]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hmul, map_add, leviCartanProj_tmul, leviCartanProj_tmul, leviCartanProj_tmul]
    simp [hg0]
  simpa [hU] using LinearMap.congr_fun hlin u

private noncomputable def cartanToPoly (n : ℕ) :
    UniversalEnvelopingAlgebra ℂ (TauCeti.diagonalCartan ℂ (Fin n)) ≃ₐ[ℂ]
      MvPolynomial (Fin n) ℂ :=
  (TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv ℂ
    (TauCeti.diagonalCartan ℂ (Fin n))
    (TauCeti.diagonalCartanBasis ℂ (Fin n))).symm

/-- The Borel Cartan PBW projection `U(parabolicLevi n j) →ₗ[ℂ] MvPolynomial (Fin n) ℂ` along
`leviUpperNil ⊕ diagonalCartan ⊕ leviLowerNil`, sending diagonal units `E_{i, i}` to `X i`. -/
noncomputable def leviPolyProj (n j : ℕ) :
    UniversalEnvelopingAlgebra ℂ (parabolicLevi n j) →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  (cartanToPoly n).toLinearMap ∘ₗ leviCartanProj n j

/-- `leviPolyProj n j` preserves scalars. -/
theorem leviPolyProj_algebraMap (n j : ℕ) (r : ℂ) :
    leviPolyProj n j (algebraMap ℂ _ r) = MvPolynomial.C r := by
  rw [leviPolyProj, LinearMap.comp_apply, leviCartanProj_algebraMap, AlgEquiv.toLinearMap_apply,
    AlgEquiv.commutes, MvPolynomial.algebraMap_eq]

/-- `leviPolyProj n j` maps `1` to `1`. -/
@[simp]
theorem leviPolyProj_one (n j : ℕ) :
    leviPolyProj n j 1 = 1 := by
  simpa using leviPolyProj_algebraMap n j 1

/-- Left multiplication by a strictly upper-triangular Levi element lies in the kernel of
`leviPolyProj n j`. -/
theorem leviPolyProj_ι_mul_of_strictUpper {n j : ℕ} {x : parabolicLevi n j}
    (hx : ∀ a b : Fin n, b ≤ a → x.1 a b = 0)
    (u : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) :
    leviPolyProj n j (UniversalEnvelopingAlgebra.ι ℂ x * u) = 0 := by
  rw [leviPolyProj, LinearMap.comp_apply, leviCartanProj_ι_mul_of_mem_upperNil hx, map_zero]

/-- Right multiplication by a strictly lower-triangular Levi element lies in the kernel of
`leviPolyProj n j`. -/
theorem leviPolyProj_mul_ι_of_strictLower {n j : ℕ} {x : parabolicLevi n j}
    (hx : ∀ a b : Fin n, a ≤ b → x.1 a b = 0)
    (u : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) :
    leviPolyProj n j (u * UniversalEnvelopingAlgebra.ι ℂ x) = 0 := by
  rw [leviPolyProj, LinearMap.comp_apply, leviCartanProj_mul_ι_of_mem_lowerNil hx, map_zero]

/-- Left multiplication by a diagonal Levi element acts on `leviPolyProj n j` as multiplication by
its diagonal linear form `∑ i, xᵢᵢ Xᵢ`. -/
theorem leviPolyProj_ι_diag_mul {n j : ℕ} {x : parabolicLevi n j}
    (hx : x.1 ∈ TauCeti.diagonalCartan ℂ (Fin n))
    (u : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) :
    leviPolyProj n j (UniversalEnvelopingAlgebra.ι ℂ x * u) =
      (∑ i : Fin n, x.1 i i • MvPolynomial.X i) * leviPolyProj n j u := by
  let h : TauCeti.diagonalCartan ℂ (Fin n) := ⟨x.1, hx⟩
  have hxeq : x = leviCartanIncl n j h := Subtype.ext rfl
  rw [hxeq, leviPolyProj, LinearMap.comp_apply, leviCartanProj_ι_cartan_mul,
    AlgEquiv.toLinearMap_apply, map_mul]
  congr 1
  conv_lhs => rw [← TauCeti.sum_smul_diagonalCartanBasis h]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, cartanToPoly,
    TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv_symm_ι]
  rfl

/-- Left multiplication by `parabolicLeviCenterInLevi n j` acts on `leviPolyProj n j` as
multiplication by `∑_{a < j} Xₐ`. -/
theorem leviPolyProj_parabolicLeviCenterInLevi_mul (n j : ℕ)
    (u : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) :
    leviPolyProj n j
        ((parabolicLeviCenterInLevi n j : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) * u) =
      (∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < j), MvPolynomial.X a) *
        leviPolyProj n j u := by
  let cMat : GlMat n := ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < j), Matrix.single a a 1
  have hcDiag : cMat ∈ TauCeti.diagonalCartan ℂ (Fin n) :=
    Submodule.sum_mem (TauCeti.diagonalCartan ℂ (Fin n)).toSubmodule
      fun a _ ↦ TauCeti.single_self_mem_diagonalCartan a 1
  let cElt : parabolicLevi n j := ⟨cMat, diagonalCartan_le_parabolicLevi n j hcDiag⟩
  have hce : (parabolicLeviCenterInLevi n j : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) =
      UniversalEnvelopingAlgebra.ι ℂ cElt := by
    rw [← parabolicProj_map_incl n j (parabolicLeviCenterInLevi n j : _),
      ← parabolicProj_map_incl n j (UniversalEnvelopingAlgebra.ι ℂ cElt),
      map_incl_parabolicLeviCenterInLevi, TauCeti.UniversalEnvelopingAlgebra.map_ι,
      LieSubalgebra.coe_incl, show (cElt : GlMat n) = cMat from rfl]
    dsimp only [cMat]
    rw [map_sum, parabolicLeviCenter_def]
  rw [hce, leviPolyProj_ι_diag_mul hcDiag]
  congr 1
  have hdiag : ∀ i : Fin n, cElt.1 i i = if i.1 < j then 1 else 0 := by
    intro i
    simp [cElt, cMat, Matrix.sum_apply, Matrix.single_apply]
  simp_rw [hdiag, ite_smul, one_smul, zero_smul, ← Finset.sum_filter]

/-! ### Section 2: PBW Leading Symbol and Root-Exponential Injectivity -/

private def leviDiagProj (n j : ℕ) :
    parabolicLevi n j →ₗ[ℂ] TauCeti.diagonalCartan ℂ (Fin n) where
  toFun X := ⟨Matrix.diagonal (Matrix.diag X.1), TauCeti.diagonal_mem_diagonalCartan _⟩
  map_add' X Y := Subtype.ext <| by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp
    · simp [Matrix.diagonal_apply_ne _ hab]
  map_smul' c X := Subtype.ext <| by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp
    · simp [Matrix.diagonal_apply_ne _ hab]

private theorem exists_leviCartanProj_ι_mul_eq {n j : ℕ}
    (x : parabolicLevi n j) (w : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) :
    ∃ f ∈ leviLowerNil n j,
      leviCartanProj n j (UniversalEnvelopingAlgebra.ι ℂ x * w) =
        UniversalEnvelopingAlgebra.ι ℂ (leviDiagProj n j x) * leviCartanProj n j w +
          leviCartanProj n j (UniversalEnvelopingAlgebra.ι ℂ f * w -
            w * UniversalEnvelopingAlgebra.ι ℂ f) := by
  let xPosMat : GlMat n := Matrix.of fun a b ↦ if a < b then x.1 a b else 0
  let xNegMat : GlMat n := Matrix.of fun a b ↦ if b < a then x.1 a b else 0
  have hxPosL : xPosMat ∈ parabolicLevi n j := mem_parabolicLevi_iff.mpr fun a b hab ↦ by
    simp [xPosMat, mem_parabolicLevi_iff.mp x.2 a b hab]
  have hxNegL : xNegMat ∈ parabolicLevi n j := mem_parabolicLevi_iff.mpr fun a b hab ↦ by
    simp [xNegMat, mem_parabolicLevi_iff.mp x.2 a b hab]
  let e : parabolicLevi n j := ⟨xPosMat, hxPosL⟩
  let f : parabolicLevi n j := ⟨xNegMat, hxNegL⟩
  have he : e ∈ leviUpperNil n j := by
    intro a b hba
    change xPosMat a b = 0
    simp [xPosMat, not_lt.mpr hba]
  have hf : f ∈ leviLowerNil n j := by
    intro a b hab
    change xNegMat a b = 0
    simp [xNegMat, not_lt.mpr hab]
  have hsplit : x = e + leviCartanIncl n j (leviDiagProj n j x) + f := by
    apply Subtype.ext
    ext a b
    change x.1 a b = xPosMat a b + Matrix.diagonal (Matrix.diag x.1) a b + xNegMat a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [xPosMat, xNegMat, hab, not_lt_of_gt hab, Matrix.diagonal_apply_ne _ hab.ne]
    · simp [xPosMat, xNegMat]
    · simp [xPosMat, xNegMat, hba, not_lt_of_gt hba, Matrix.diagonal_apply_ne _ hba.ne']
  refine ⟨f, hf, ?_⟩
  conv_lhs => rw [hsplit]
  rw [map_add, map_add, add_mul, add_mul, map_add, map_add,
    leviCartanProj_ι_mul_of_mem_upperNil he, zero_add,
    leviCartanProj_ι_cartan_mul, map_sub,
    leviCartanProj_mul_ι_of_mem_lowerNil hf, sub_zero]

private theorem leviCartanProj_mem_pbwFiltration {n j m : ℕ}
    {u : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ (parabolicLevi n j) m) :
    leviCartanProj n j u ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ
        (TauCeti.diagonalCartan ℂ (Fin n)) m := by
  induction m generalizing u with
  | zero =>
      rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_zero] at hu
      obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu
      rw [leviCartanProj_algebraMap]
      exact TauCeti.UniversalEnvelopingAlgebra.algebraMap_mem_pbwFiltration ℂ
        (TauCeti.diagonalCartan ℂ (Fin n)) r 0
  | succ m ih =>
      refine (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_le_iff ℂ (parabolicLevi n j)
        (p := (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ
          (TauCeti.diagonalCartan ℂ (Fin n)) (m + 1)).comap
          (leviCartanProj n j))).2 (fun l hl ↦ ?_) hu
      rcases l with _ | ⟨x, l⟩
      · rw [Submodule.mem_comap, List.map_nil, List.prod_nil,
          show (1 : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) = algebraMap ℂ _ 1 from
            (map_one _).symm,
          leviCartanProj_algebraMap, map_one]
        exact TauCeti.UniversalEnvelopingAlgebra.one_mem_pbwFiltration ℂ
          (TauCeti.diagonalCartan ℂ (Fin n)) (m + 1)
      · have hw := TauCeti.UniversalEnvelopingAlgebra.prod_map_ι_mem_pbwFiltration ℂ
          (parabolicLevi n j) (k := m) (l := l) (by simpa using hl)
        obtain ⟨f, _, heq⟩ := exists_leviCartanProj_ι_mul_eq x (l.map _).prod
        rw [Submodule.mem_comap, List.map_cons, List.prod_cons, heq]
        refine add_mem ?_
          (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono ℂ
            (TauCeti.diagonalCartan ℂ (Fin n)) m.le_succ (ih ?_))
        · simpa [add_comm] using TauCeti.UniversalEnvelopingAlgebra.mul_mem_pbwFiltration ℂ
            (TauCeti.diagonalCartan ℂ (Fin n))
            (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one ℂ
              (TauCeti.diagonalCartan ℂ (Fin n)) _)
            (ih hw)
        · simpa [add_comm] using
            TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_mem_pbwFiltrationPrevious ℂ
              (parabolicLevi n j)
              (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one ℂ
                (parabolicLevi n j) f) hw

private theorem leviCartanProj_mem_pbwFiltrationPrevious {n j m : ℕ}
    {u : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious ℂ (parabolicLevi n j) m) :
    leviCartanProj n j u ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious ℂ
        (TauCeti.diagonalCartan ℂ (Fin n)) m := by
  cases m with
  | zero =>
      rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_zero, Submodule.mem_bot] at hu
      simp [hu]
  | succ m =>
      rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ] at hu ⊢
      exact leviCartanProj_mem_pbwFiltration hu

private theorem leviCartanProj_prod_map_ι_sub_mem_pbwFiltrationPrevious {n j : ℕ}
    (l : List (parabolicLevi n j)) :
    leviCartanProj n j (l.map (UniversalEnvelopingAlgebra.ι ℂ)).prod -
        (l.map fun x ↦ UniversalEnvelopingAlgebra.ι ℂ (leviDiagProj n j x)).prod ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious ℂ
        (TauCeti.diagonalCartan ℂ (Fin n)) l.length := by
  induction l with
  | nil =>
      rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil,
        show (1 : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) = algebraMap ℂ _ 1 from
          (map_one _).symm,
        leviCartanProj_algebraMap, map_one, sub_self]
      exact zero_mem _
  | cons x l ih =>
      obtain ⟨f, _, heq⟩ := exists_leviCartanProj_ι_mul_eq x (l.map _).prod
      have hw := TauCeti.UniversalEnvelopingAlgebra.prod_map_ι_mem_pbwFiltration ℂ
        (parabolicLevi n j) (l := l) le_rfl
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [heq, add_sub_right_comm, ← mul_sub]
      refine add_mem ?_ ?_
      · simpa [add_comm] using
          TauCeti.UniversalEnvelopingAlgebra.mul_mem_pbwFiltrationPrevious_right ℂ
            (TauCeti.diagonalCartan ℂ (Fin n))
            (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one ℂ
              (TauCeti.diagonalCartan ℂ (Fin n)) _) ih
      · rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ]
        refine leviCartanProj_mem_pbwFiltration ?_
        have hcomm :=
          TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_mem_pbwFiltrationPrevious ℂ
            (parabolicLevi n j)
            (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one ℂ
              (parabolicLevi n j) f) hw
        rwa [Nat.add_comm 1 l.length,
          TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ] at hcomm

private theorem leviCartanProj_pbwSym_sub_mem_pbwFiltrationPrevious {n j m : ℕ}
    (hm : IsUnit (m.factorial : ℂ))
    (p : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (parabolicLevi n j) m) :
    leviCartanProj n j
        (TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization ℂ
          (parabolicLevi n j) m hm p) -
      TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv ℂ
        (TauCeti.diagonalCartan ℂ (Fin n))
        (SymmetricAlgebra.map ℂ (leviDiagProj n j) (p : SymmetricAlgebra ℂ (parabolicLevi n j))) ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious ℂ
        (TauCeti.diagonalCartan ℂ (Fin n)) m := by
  obtain ⟨t, rfl⟩ :=
    (TauCeti.SymmetricPower.equivHomogeneous (R := ℂ) (M := parabolicLevi n j) m).surjective p
  rw [TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization_equivHomogeneous,
    TauCeti.SymmetricPower.coe_equivHomogeneous_apply]
  refine LinearMap.apply_mem_of_forall_symmetricPower_tprod
    (leviCartanProj n j ∘ₗ
        TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrization ℂ (parabolicLevi n j) m hm -
      (TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv ℂ
        (TauCeti.diagonalCartan ℂ (Fin n))).toLinearMap ∘ₗ
        (SymmetricAlgebra.map ℂ (leviDiagProj n j)).toLinearMap ∘ₗ
        TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (parabolicLevi n j) m)
    _ (fun w ↦ ?_) t
  have hres :
      TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv ℂ
        (TauCeti.diagonalCartan ℂ (Fin n))
        (SymmetricAlgebra.map ℂ (leviDiagProj n j)
          (TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (parabolicLevi n j) m (⨂ₛ[ℂ] i, w i))) =
      (List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι ℂ (leviDiagProj n j (w i))).prod := by
    simp [List.prod_ofFn]
  have hsym :
      leviCartanProj n j
          (TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrization ℂ (parabolicLevi n j) m hm
            (⨂ₛ[ℂ] i, w i)) -
        leviCartanProj n j (List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι ℂ (w i)).prod ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious ℂ
        (TauCeti.diagonalCartan ℂ (Fin n)) m := by
    rw [← map_sub]
    exact leviCartanProj_mem_pbwFiltrationPrevious
      (TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrization_tprod_sub_mem_pbwFiltrationPrevious ℂ
        (parabolicLevi n j) m hm w)
  have hword := leviCartanProj_prod_map_ι_sub_mem_pbwFiltrationPrevious (n := n) (j := j)
    (List.ofFn w)
  rw [List.map_ofFn, List.map_ofFn, List.length_ofFn] at hword
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, hres]
  simpa only [sub_add_sub_cancel, Function.comp_def] using add_mem hsym hword

private theorem map_cubeZero_exp_of_lieModuleDerivation_eq_zero {L : Type*}
    [LieRing L] [LieAlgebra ℂ L] {x : L}
    (hx3 : ∀ v : L, ⁅x, ⁅x, ⁅x, v⁆⁆⁆ = 0) {p : SymmetricAlgebra ℂ L}
    (hp : TauCeti.SymmetricAlgebra.lieModuleDerivation ℂ L L x p = 0) (t : ℂ) :
    SymmetricAlgebra.map ℂ
      (LinearMap.id + t • LieAlgebra.ad ℂ L x +
        (2⁻¹ * t ^ 2) • (LieAlgebra.ad ℂ L x ∘ₗ LieAlgebra.ad ℂ L x)) p = p := by
  let S := SymmetricAlgebra ℂ L
  let f := LieAlgebra.ad ℂ L x
  let ψ : L →ₗ[ℂ] Polynomial S :=
    { toFun := fun v ↦
        Polynomial.C (SymmetricAlgebra.ι ℂ L v) +
          Polynomial.C (SymmetricAlgebra.ι ℂ L (f v)) * Polynomial.X +
          Polynomial.C ((2⁻¹ : ℂ) • SymmetricAlgebra.ι ℂ L (f (f v))) * Polynomial.X ^ 2
      map_add' := fun u v ↦ by
        simp only [map_add, smul_add, add_mul]
        ring
      map_smul' := fun c v ↦ by
        simp only [map_smul, RingHom.id_apply]
        rw [smul_comm (2⁻¹ : ℂ) c, ← Polynomial.smul_C, ← Polynomial.smul_C, ← Polynomial.smul_C,
          smul_mul_assoc, smul_mul_assoc, ← smul_add, ← smul_add] }
  let Ψ : S →ₐ[ℂ] Polynomial S := SymmetricAlgebra.lift ψ
  have hderiv : ∀ q : S,
      Polynomial.derivative (Ψ q) =
        Ψ (TauCeti.SymmetricAlgebra.lieModuleDerivation ℂ L L x q) := by
    intro q
    induction q using SymmetricAlgebra.induction with
    | algebraMap c =>
        have hc : Ψ (algebraMap ℂ S c) = Polynomial.C (algebraMap ℂ S c) := by
          rw [AlgHom.commutes]
          rfl
        rw [hc, Polynomial.derivative_C, Derivation.map_algebraMap, map_zero]
    | ι v =>
        have h1 : Ψ (SymmetricAlgebra.ι ℂ L v) = ψ v := SymmetricAlgebra.lift_ι_apply ψ v
        have h2 : TauCeti.SymmetricAlgebra.lieModuleDerivation ℂ L L x (SymmetricAlgebra.ι ℂ L v) =
            SymmetricAlgebra.ι ℂ L (f v) :=
          TauCeti.SymmetricAlgebra.lieModuleDerivation_ι ℂ L L x v
        have h3 : Ψ (SymmetricAlgebra.ι ℂ L (f v)) = ψ (f v) :=
          SymmetricAlgebra.lift_ι_apply ψ (f v)
        rw [h1, h2, h3]
        dsimp [ψ]
        have hf3v : f (f (f v)) = 0 := hx3 v
        rw [hf3v, map_zero, smul_zero, Polynomial.C_0, zero_mul, add_zero, sq,
          map_add, map_add, Polynomial.derivative_C, zero_add,
          Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one,
          Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_X,
          one_mul, mul_one, mul_add, ← add_mul, ← Polynomial.C_add, ← add_smul]
        have hhalf : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
        rw [hhalf, one_smul]
    | add a b ha hb =>
        rw [map_add, map_add, ha, hb, ← map_add, ← Derivation.map_add]
    | mul a b ha hb =>
        rw [map_mul, Polynomial.derivative_mul, ha, hb, Derivation.leibniz, map_add,
          smul_eq_mul, smul_eq_mul, map_mul, map_mul, mul_comm (Ψ b), add_comm]
  have hp0 : Polynomial.derivative (Ψ p) = 0 := by
    rw [hderiv p, hp, map_zero]
  have hconst : Ψ p = Polynomial.C ((Ψ p).coeff 0) := by
    ext k
    cases k with
    | zero => simp
    | succ d =>
        rw [Polynomial.coeff_C_succ]
        have hd := congrArg (fun P : Polynomial S ↦ P.coeff d) hp0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hd
        have hcast : ((d : S) + 1) = algebraMap ℂ S ((d + 1 : ℕ) : ℂ) := by
          rw [Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
        rw [hcast] at hd
        have hne : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        have hmul := congrArg (· * algebraMap ℂ S ((d + 1 : ℕ) : ℂ)⁻¹) hd
        rw [zero_mul, mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, mul_one] at hmul
        exact hmul
  let ev (s : ℂ) : Polynomial S →ₐ[ℂ] S :=
    (Polynomial.aeval (algebraMap ℂ S s)).restrictScalars ℂ
  have hev_comp : ∀ s : ℂ,
      (ev s).comp Ψ =
        SymmetricAlgebra.map ℂ (LinearMap.id + s • f + (2⁻¹ * s ^ 2) • (f ∘ₗ f)) := by
    intro s
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun v ↦ ?_)
    change ev s (Ψ (SymmetricAlgebra.ι ℂ L v)) =
      SymmetricAlgebra.map ℂ (LinearMap.id + s • f + (2⁻¹ * s ^ 2) • (f ∘ₗ f))
        (SymmetricAlgebra.ι ℂ L v)
    rw [SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.map_apply_ι]
    dsimp only [ev, ψ, AlgHom.restrictScalars_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [map_add, map_add, map_mul, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_C,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, RingHom.id_apply, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, map_add, map_add, map_smul, map_smul]
    simp only [mul_smul_comm, mul_one, smul_pow, one_pow, smul_smul]
    rw [mul_comm (2⁻¹ : ℂ) (s ^ 2)]
  have ht := AlgHom.congr_fun (hev_comp t) p
  have h0 := AlgHom.congr_fun (hev_comp 0) p
  simp only [AlgHom.comp_apply] at ht h0
  have hevC : ∀ s : ℂ, ev s (Ψ p) = (Ψ p).coeff 0 := by
    intro s
    rw [hconst]
    simp [ev]
  rw [hevC t] at ht
  rw [hevC 0] at h0
  simp only [zero_smul, add_zero, sq, mul_zero, SymmetricAlgebra.map_id] at h0
  exact ht.symm.trans h0

private abbrev LeviIdx (n j : ℕ) : Type :=
  { q : Fin n × Fin n // q.1.1 < j ↔ q.2.1 < j }

private abbrev LeviOffDiagIdx (n j : ℕ) : Type :=
  { q : Fin n × Fin n // q.1 ≠ q.2 ∧ (q.1.1 < j ↔ q.2.1 < j) }

private def leviCoordEquiv (n j : ℕ) :
    parabolicLevi n j ≃ₗ[ℂ] (LeviIdx n j → ℂ) where
  toFun X q := X.1 q.1.1 q.1.2
  invFun g := ⟨Matrix.of fun a b ↦ if h : a.1 < j ↔ b.1 < j then g ⟨(a, b), h⟩ else 0,
    mem_parabolicLevi_iff.mpr fun a b hab ↦ by simp [hab]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := Subtype.ext <| Matrix.ext fun a b ↦ by
    by_cases h : a.1 < j ↔ b.1 < j
    · simp [h]
    · simp [h, mem_parabolicLevi_iff.mp X.2 a b h]
  right_inv g := funext fun q ↦ by simp [q.2]

private noncomputable def leviBasis (n j : ℕ) :
    Module.Basis (LeviIdx n j) ℂ (parabolicLevi n j) :=
  Module.Basis.ofEquivFun (leviCoordEquiv n j)

private theorem leviBasis_apply (n j : ℕ) (q : LeviIdx n j) :
    ((leviBasis n j q : parabolicLevi n j) : GlMat n) = Matrix.single q.1.1 q.1.2 (1 : ℂ) := by
  have hmem : Matrix.single q.1.1 q.1.2 (1 : ℂ) ∈ parabolicLevi n j := by
    rw [mem_parabolicLevi_iff]
    intro a b hab
    by_cases ha : q.1.1 = a
    · subst ha
      by_cases hb : q.1.2 = b
      · subst hb
        exact absurd q.2 hab
      · simp [hb]
    · simp [ha]
  suffices hsub : leviBasis n j q = ⟨Matrix.single q.1.1 q.1.2 (1 : ℂ), hmem⟩ from
    congrArg Subtype.val hsub
  apply (leviCoordEquiv n j).injective
  ext r
  have hlhs : leviCoordEquiv n j (leviBasis n j q) r =
      (Pi.single q (1 : ℂ) : LeviIdx n j → ℂ) r := by
    rw [leviBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
  rw [hlhs]
  change (Pi.single q (1 : ℂ) : LeviIdx n j → ℂ) r =
    Matrix.single q.1.1 q.1.2 (1 : ℂ) r.1.1 r.1.2
  by_cases hrq : r = q
  · subst hrq
    simp
  · have hne : ¬ (q.1.1 = r.1.1 ∧ q.1.2 = r.1.2) := by
      rintro ⟨h1, h2⟩
      exact hrq (Subtype.ext (Prod.ext h1.symm h2.symm))
    rw [Pi.single_eq_of_ne hrq, Matrix.single_apply]
    simp [hne]

private theorem single_one_mul_single_one {n : ℕ} (a b c d : Fin n) :
    Matrix.single a b (1 : ℂ) * Matrix.single c d (1 : ℂ) =
      if b = c then Matrix.single a d (1 : ℂ) else 0 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single b
    (fun m _ hm ↦ by simp [Matrix.single_apply, hm.symm])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  by_cases hbc : b = c
  · subst hbc
    by_cases hap : a = p
    · subst hap
      by_cases hdq : d = q
      · subst hdq
        simp
      · simp [hdq]
    · simp [hap]
  · simp [Matrix.single_apply, hbc, Ne.symm hbc]

private def leviOffDiagUnit {n j : ℕ} (α : LeviOffDiagIdx n j) : parabolicLevi n j :=
  ⟨Matrix.single α.1.1 α.1.2 (1 : ℂ), mem_parabolicLevi_iff.mpr fun a b hab ↦ by
    by_cases ha : α.1.1 = a
    · subst ha
      by_cases hb : α.1.2 = b
      · subst hb
        exact absurd α.2.2 hab
      · simp [hb]
    · simp [ha]⟩

private theorem ad_leviOffDiagUnit_cube_zero {n j : ℕ} (α : LeviOffDiagIdx n j)
    (Y : parabolicLevi n j) :
    ⁅leviOffDiagUnit α, ⁅leviOffDiagUnit α, ⁅leviOffDiagUnit α, Y⁆⁆⁆ = 0 := by
  apply Subtype.ext
  let E : GlMat n := Matrix.single α.1.1 α.1.2 (1 : ℂ)
  have hE2 : E * E = 0 := by
    dsimp only [E]
    rw [single_one_mul_single_one, ite_eq_right_iff.mpr fun h ↦ absurd h.symm α.2.1]
  change E * (E * (E * Y.1 - Y.1 * E) - (E * Y.1 - Y.1 * E) * E) -
      (E * (E * Y.1 - Y.1 * E) - (E * Y.1 - Y.1 * E) * E) * E = 0
  have hcalc :
      E * (E * (E * Y.1 - Y.1 * E) - (E * Y.1 - Y.1 * E) * E) -
        (E * (E * Y.1 - Y.1 * E) - (E * Y.1 - Y.1 * E) * E) * E =
      (E * E) * (E * Y.1) - 3 • ((E * E) * (Y.1 * E)) +
        3 • ((E * Y.1) * (E * E)) - (Y.1 * E) * (E * E) := by
    noncomm_ring
  rw [hcalc, hE2]
  simp

private theorem eq_zero_of_mem_lieInvariants_of_map_leviDiagProj_eq_zero {n j : ℕ}
    {p : SymmetricAlgebra ℂ (parabolicLevi n j)}
    (hp : p ∈ TauCeti.SymmetricAlgebra.lieInvariants ℂ (parabolicLevi n j) (parabolicLevi n j))
    (hdiag : SymmetricAlgebra.map ℂ (leviDiagProj n j) p = 0) :
    p = 0 := by
  classical
  let bL := leviBasis n j
  let qPoly : MvPolynomial (LeviIdx n j) ℂ := SymmetricAlgebra.equivMvPolynomial bL p
  suffices hq0 : qPoly = 0 from (SymmetricAlgebra.equivMvPolynomial bL).injective
    (hq0.trans (map_zero _).symm)
  let cVec : Fin n → LeviIdx n j → ℂ := fun i ↦ Pi.single ⟨(i, i), Iff.rfl⟩ 1
  have heval_diag : ∀ s : Fin n → ℂ, MvPolynomial.eval (∑ i, s i • cVec i) qPoly = 0 := by
    intro s
    let ψ : TauCeti.diagonalCartan ℂ (Fin n) →ₗ[ℂ] ℂ :=
      { toFun := fun D ↦ ∑ i : Fin n, s i * D.1 i i
        map_add' := fun D₁ D₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c D ↦ by simp [mul_left_comm, Finset.mul_sum] }
    have hconstr : bL.constr ℂ (∑ i, s i • cVec i) = ψ ∘ₗ leviDiagProj n j := by
      apply bL.ext
      intro r
      rw [Module.Basis.constr_basis, LinearMap.comp_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ψ, LinearMap.coe_mk,
        AddHom.coe_mk, leviDiagProj, Matrix.diagonal_apply_eq, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (s i * ·) ?_
      dsimp only [bL, cVec]
      rw [leviBasis_apply, Pi.single_apply, Matrix.single_apply]
      by_cases hri : r.1.1 = i ∧ r.1.2 = i
      · have hreq : r = ⟨(i, i), Iff.rfl⟩ := Subtype.ext (Prod.ext hri.1 hri.2)
        simp [hreq]
      · have hrne : r ≠ ⟨(i, i), Iff.rfl⟩ := fun h ↦
          hri ⟨congrArg (fun x : LeviIdx n j ↦ x.1.1) h,
            congrArg (fun x : LeviIdx n j ↦ x.1.2) h⟩
        simp [hrne, hri]
    have hlift := bL.lift_apply_eq_eval_equivMvPolynomial (bL.constr ℂ (∑ i, s i • cVec i)) p
    have hfun : (fun r ↦ bL.constr ℂ (∑ i, s i • cVec i) (bL r)) = ∑ i, s i • cVec i :=
      funext fun r ↦ Module.Basis.constr_basis bL ℂ _ r
    rw [hfun] at hlift
    rw [← hlift, hconstr]
    have hcomp :
        SymmetricAlgebra.lift (ψ ∘ₗ leviDiagProj n j) =
          (SymmetricAlgebra.lift ψ).comp (SymmetricAlgebra.map ℂ (leviDiagProj n j)) :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun X ↦ by simp)
    rw [hcomp, AlgHom.comp_apply, hdiag, map_zero]
  let A : LeviOffDiagIdx n j → Matrix (LeviIdx n j) (LeviIdx n j) ℂ := fun α ↦
    (LinearMap.toMatrix bL bL
      (LieAlgebra.ad ℂ (parabolicLevi n j) (leviOffDiagUnit α))).transpose
  have hexp_inv : ∀ (α : LeviOffDiagIdx n j) (t : ℂ) (φ : LeviIdx n j → ℂ),
      MvPolynomial.eval (Matrix.expSeries (A α) 3 t *ᵥ φ) qPoly = MvPolynomial.eval φ qPoly := by
    intro α t φ
    let f := LieAlgebra.ad ℂ (parabolicLevi n j) (leviOffDiagUnit α)
    let g := LinearMap.id + t • f + (2⁻¹ * t ^ 2) • (f ∘ₗ f)
    have hfix : SymmetricAlgebra.map ℂ g p = p :=
      map_cubeZero_exp_of_lieModuleDerivation_eq_zero (ad_leviOffDiagUnit_cube_zero α)
        (TauCeti.SymmetricAlgebra.mem_lieInvariants.mp hp (leviOffDiagUnit α)) t
    have hmat_g : (LinearMap.toMatrix bL bL g).transpose = Matrix.expSeries (A α) 3 t := by
      have hf2 : ((LinearMap.toMatrix bL bL (f ∘ₗ f)).transpose) = A α ^ 2 := by
        rw [LinearMap.toMatrix_comp bL bL bL, Matrix.transpose_mul, sq]
      have hmap_id : (A α).map (algebraMap ℂ ℂ) = A α := by
        ext r₁ r₂
        simp
      rw [Matrix.expSeries_def, hmap_id, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      dsimp only [g]
      rw [map_add, map_add, map_smul, map_smul, LinearMap.toMatrix_id,
        Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_one, hf2]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_one, Nat.cast_ofNat, inv_one, mul_one, one_smul]
      rw [mul_comm (2⁻¹ : ℂ) (t ^ 2)]
    have hvec : (fun r ↦ bL.constr ℂ φ (g (bL r))) = Matrix.expSeries (A α) 3 t *ᵥ φ := by
      ext r
      rw [← hmat_g, Matrix.mulVec, dotProduct]
      conv_lhs => rw [← bL.sum_repr (g (bL r))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, Module.Basis.constr_basis, smul_eq_mul, Matrix.transpose_apply,
        LinearMap.toMatrix_apply]
    have hl₁ := bL.lift_apply_eq_eval_equivMvPolynomial (bL.constr ℂ φ) p
    have hf₁ : (fun r ↦ bL.constr ℂ φ (bL r)) = φ := funext fun r ↦ bL.constr_basis ℂ φ r
    rw [hf₁] at hl₁
    have hl₂ := bL.lift_apply_eq_eval_equivMvPolynomial (bL.constr ℂ φ ∘ₗ g) p
    rw [LinearMap.coe_comp, Function.comp_def, hvec] at hl₂
    have hcomp_lift :
        SymmetricAlgebra.lift (bL.constr ℂ φ ∘ₗ g) =
          (SymmetricAlgebra.lift (bL.constr ℂ φ)).comp (SymmetricAlgebra.map ℂ g) :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun X ↦ by simp)
    rw [← hl₂, hcomp_lift, AlgHom.comp_apply, hfix, hl₁]
  let l := (Finset.univ : Finset (LeviOffDiagIdx n j)).toList
  have hlist_inv : ∀ (L_list : List (LeviOffDiagIdx n j)) (t_fn : LeviOffDiagIdx n j → ℂ)
      (φ : LeviIdx n j → ℂ),
      MvPolynomial.eval ((L_list.map fun α ↦ Matrix.expSeries (A α) 3 (t_fn α)).prod *ᵥ φ)
        qPoly = MvPolynomial.eval φ qPoly := by
    intro L_list t_fn
    induction L_list with
    | nil =>
        intro φ
        rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]
    | cons α tail ih =>
        intro φ
        rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, hexp_inv, ih]
  let s₀ : Fin n → ℂ := fun i ↦ (i.1 : ℂ)
  have hJ : (TauCeti.jacobiMatrixAt
      (List.expProdPoly l A (fun _ ↦ 3) cVec) (Sum.elim 0 s₀)).mulVec.Surjective := by
    have hA_diag : ∀ (α : LeviOffDiagIdx n j),
        A α *ᵥ (∑ i, s₀ i • cVec i) =
          ((α.1.1.1 : ℂ) - (α.1.2.1 : ℂ)) •
            Pi.single ⟨(α.1.2, α.1.1), α.2.2.symm⟩ (1 : ℂ) := by
      intro α
      ext r
      rw [Matrix.mulVec, dotProduct]
      simp only [A, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, cVec,
        Pi.single_apply, smul_eq_mul]
      have hrepr : ∀ k : LeviIdx n j,
          LinearMap.toMatrix bL bL
            (LieAlgebra.ad ℂ (parabolicLevi n j) (leviOffDiagUnit α)) k r =
            (Matrix.single α.1.1 α.1.2 (1 : ℂ) * ((leviBasis n j r : parabolicLevi n j) : GlMat n) -
              ((leviBasis n j r : parabolicLevi n j) : GlMat n) *
                Matrix.single α.1.1 α.1.2 (1 : ℂ)) k.1.1 k.1.2 := by
        intro k
        rw [LinearMap.toMatrix_apply]
        rfl
      simp_rw [hrepr, leviBasis_apply]
      have hdiag_sum : ∀ k : LeviIdx n j,
          (∑ i : Fin n, s₀ i * if k = ⟨(i, i), Iff.rfl⟩ then (1 : ℂ) else 0) =
            if k.1.1 = k.1.2 then s₀ k.1.1 else 0 := by
        intro k
        by_cases hkk : k.1.1 = k.1.2
        · rw [Finset.sum_eq_single k.1.1
            (fun i _ hi ↦ by
              have hne : k ≠ ⟨(i, i), Iff.rfl⟩ := fun h ↦
                hi (congrArg (fun x : LeviIdx n j ↦ x.1.1) h).symm
              simp [hne])
            (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
          have hkeq : (⟨(k.1.1, k.1.1), Iff.rfl⟩ : LeviIdx n j) = k :=
            Subtype.ext (Prod.ext rfl hkk)
          simp only [hkeq, ↓reduceIte, mul_one]
          simp [hkk]
        · simp only [hkk, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : k ≠ ⟨(i, i), Iff.rfl⟩ := fun h ↦
            hkk ((congrArg (fun x : LeviIdx n j ↦ x.1.1) h).trans
              (congrArg (fun x : LeviIdx n j ↦ x.1.2) h).symm)
          simp [hne]
      simp_rw [hdiag_sum]
      by_cases hmatch : r = ⟨(α.1.2, α.1.1), α.2.2.symm⟩
      · subst hmatch
        have h1 : (Matrix.single α.1.1 α.1.2 (1 : ℂ) * Matrix.single α.1.2 α.1.1 (1 : ℂ)) =
            Matrix.single α.1.1 α.1.1 (1 : ℂ) := by
          rw [single_one_mul_single_one]
          simp
        have h2 : (Matrix.single α.1.2 α.1.1 (1 : ℂ) * Matrix.single α.1.1 α.1.2 (1 : ℂ)) =
            Matrix.single α.1.2 α.1.2 (1 : ℂ) := by
          rw [single_one_mul_single_one]
          simp
        simp_rw [h1, h2]
        let k₁ : LeviIdx n j := ⟨(α.1.1, α.1.1), Iff.rfl⟩
        let k₂ : LeviIdx n j := ⟨(α.1.2, α.1.2), Iff.rfl⟩
        have hk_ne : k₁ ≠ k₂ := fun h ↦ α.2.1 (congrArg (fun x : LeviIdx n j ↦ x.1.1) h)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ k₂⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase k₁).erase k₂,
            (Matrix.single α.1.1 α.1.1 (1 : ℂ) - Matrix.single α.1.2 α.1.2 (1 : ℂ)) x.1.1 x.1.2 *
              (if x.1.1 = x.1.2 then s₀ x.1.1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          by_cases hxx : x.1.1 = x.1.2
          · have hx1 : x.1.1 ≠ α.1.1 := fun h ↦ hx.2.1
              (Subtype.ext (Prod.ext h (hxx.symm.trans h)))
            have hx2 : x.1.1 ≠ α.1.2 := fun h ↦ hx.1
              (Subtype.ext (Prod.ext h (hxx.symm.trans h)))
            simp [hx1.symm, hx2.symm]
          · simp [hxx]
        rw [hrest, add_zero]
        simp [k₁, k₂, α.2.1, α.2.1.symm, s₀]
        ring
      · simp only [hmatch, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkk : k.1.1 = k.1.2
        · have hprod1 :
            (Matrix.single α.1.1 α.1.2 (1 : ℂ) * Matrix.single r.1.1 r.1.2 (1 : ℂ))
              k.1.1 k.1.2 = 0 := by
            rw [single_one_mul_single_one]
            by_cases hmid : α.1.2 = r.1.1
            · simp only [hmid, ↓reduceIte, Matrix.single_apply]
              have hne : ¬ (α.1.1 = k.1.1 ∧ r.1.2 = k.1.2) := by
                rintro ⟨h1, h2⟩
                exact hmatch (Subtype.ext (Prod.ext hmid.symm (h2.trans (hkk.symm.trans h1.symm))))
              simp [hne]
            · simp [hmid]
          have hprod2 :
            (Matrix.single r.1.1 r.1.2 (1 : ℂ) * Matrix.single α.1.1 α.1.2 (1 : ℂ))
              k.1.1 k.1.2 = 0 := by
            rw [single_one_mul_single_one]
            by_cases hmid : r.1.2 = α.1.1
            · simp only [hmid, ↓reduceIte, Matrix.single_apply]
              have hne : ¬ (r.1.1 = k.1.1 ∧ α.1.2 = k.1.2) := by
                rintro ⟨h1, h2⟩
                exact hmatch (Subtype.ext (Prod.ext (h1.trans (hkk.trans h2.symm)) hmid))
              simp [hne]
            · simp [hmid]
          rw [Matrix.sub_apply, hprod1, hprod2, sub_zero, zero_mul]
        · simp [hkk]
    intro y
    let w : LeviOffDiagIdx n j ⊕ Fin n → ℂ := Sum.elim
      (fun α ↦ ((α.1.1.1 : ℂ) - (α.1.2.1 : ℂ))⁻¹ * y ⟨(α.1.2, α.1.1), α.2.2.symm⟩)
      (fun i ↦ y ⟨(i, i), Iff.rfl⟩)
    refine ⟨w, ?_⟩
    rw [List.jacobiMatrixAt_expProdPoly_mulVec l A (fun _ ↦ by omega) cVec s₀ w]
    have hsum_l :
        (l.map fun α ↦ w (Sum.inl α) • A α).sum *ᵥ (∑ i, s₀ i • cVec i) =
          ∑ α : LeviOffDiagIdx n j,
            w (Sum.inl α) • (A α *ᵥ (∑ i, s₀ i • cVec i)) := by
      have hl_sum : (l.map fun α ↦ w (Sum.inl α) • A α).sum =
          ∑ α : LeviOffDiagIdx n j, w (Sum.inl α) • A α := by
        simp [l, Finset.sum_map_toList]
      rw [hl_sum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Matrix.smul_mulVec]
    rw [hsum_l]
    ext r
    simp only [Pi.add_apply, Finset.sum_apply, hA_diag, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, cVec, w, Sum.elim_inl, Sum.elim_inr]
    by_cases hrr : r.1.1 = r.1.2
    · have h1 : ∑ α : LeviOffDiagIdx n j,
          ((α.1.1.1 : ℂ) - (α.1.2.1 : ℂ))⁻¹ * y ⟨(α.1.2, α.1.1), α.2.2.symm⟩ *
            (((α.1.1.1 : ℂ) - (α.1.2.1 : ℂ)) *
              if r = ⟨(α.1.2, α.1.1), α.2.2.symm⟩ then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        have hne : r ≠ ⟨(α.1.2, α.1.1), α.2.2.symm⟩ := by
          intro h
          have h11 := congrArg (fun x : LeviIdx n j ↦ x.1.1) h
          have h12 := congrArg (fun x : LeviIdx n j ↦ x.1.2) h
          exact α.2.1 (h12.symm.trans (hrr.symm.trans h11))
        simp [hne]
      rw [h1, zero_add, Finset.sum_eq_single r.1.1
        (fun i _ hi ↦ by
          have hne : r ≠ ⟨(i, i), Iff.rfl⟩ := fun h ↦
            hi (congrArg (fun x : LeviIdx n j ↦ x.1.1) h).symm
          simp [hne])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      have hreq : (⟨(r.1.1, r.1.1), Iff.rfl⟩ : LeviIdx n j) = r :=
        Subtype.ext (Prod.ext rfl hrr)
      simp [hreq]
    · let α₀ : LeviOffDiagIdx n j := ⟨(r.1.2, r.1.1), Ne.symm hrr, r.2.symm⟩
      have h2 : ∑ i : Fin n, y ⟨(i, i), Iff.rfl⟩ *
          (if r = ⟨(i, i), Iff.rfl⟩ then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : r ≠ ⟨(i, i), Iff.rfl⟩ := fun h ↦
          hrr ((congrArg (fun x : LeviIdx n j ↦ x.1.1) h).trans
            (congrArg (fun x : LeviIdx n j ↦ x.1.2) h).symm)
        simp [hne]
      rw [h2, add_zero, Finset.sum_eq_single α₀
        (fun α _ hα ↦ by
          have hne : r ≠ ⟨(α.1.2, α.1.1), α.2.2.symm⟩ := by
            intro h
            apply hα
            apply Subtype.ext
            exact Prod.ext (congrArg (fun x : LeviIdx n j ↦ x.1.2) h).symm
              (congrArg (fun x : LeviIdx n j ↦ x.1.1) h).symm
          simp [hne])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      have hsub_ne : (r.1.2.1 : ℂ) - (r.1.1.1 : ℂ) ≠ 0 := by
        rw [sub_ne_zero]
        exact fun h ↦ hrr (Fin.ext (Nat.cast_injective h).symm)
      have hreq : (⟨(α₀.1.2, α₀.1.1), α₀.2.2.symm⟩ : LeviIdx n j) = r :=
        Subtype.ext (Prod.ext rfl rfl)
      simp only [hreq, ↓reduceIte, mul_one, α₀]
      rw [mul_right_comm, inv_mul_cancel₀ hsub_ne, one_mul]
  refine TauCeti.eq_zero_of_forall_eval_eq_zero_of_mulVec_surjective_jacobiMatrixAt hJ fun x ↦ ?_
  have hev : (fun r ↦ MvPolynomial.eval x (List.expProdPoly l A (fun _ ↦ 3) cVec r)) =
      (l.map fun α ↦ Matrix.expSeries (A α) 3 (x (Sum.inl α))).prod *ᵥ
        ∑ i, x (Sum.inr i) • cVec i :=
    funext fun r ↦ List.eval_expProdPoly l A (fun _ ↦ 3) cVec x r
  rw [hev, hlist_inv, heval_diag]

/-- **Injectivity of the Levi Borel Cartan Projection on the Center.** Every central element of
`U(parabolicLevi n j)` annihilated by `leviPolyProj n j` vanishes identically. -/
theorem leviPolyProj_eq_zero_imp_eq_zero {n j : ℕ}
    {z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (parabolicLevi n j))}
    (hz_poly : leviPolyProj n j (z : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) = 0) :
    (z : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) = 0 := by
  have hz : leviCartanProj n j (z : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) = 0 :=
    (cartanToPoly n).injective (hz_poly.trans (map_zero _).symm)
  have hstep : ∀ {m : ℕ},
      (z : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) ∈
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ (parabolicLevi n j) m →
      (z : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) ∈
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious ℂ (parabolicLevi n j) m := by
    intro m hzm
    have hm : IsUnit (m.factorial : ℂ) := (Nat.cast_ne_zero.mpr m.factorial_ne_zero).isUnit
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_def] at hzm
    obtain ⟨p, hp⟩ := TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousComponentMap_surjective ℂ
      (parabolicLevi n j) m (Submodule.Quotient.mk ⟨z, hzm⟩)
    have hinv :=
      TauCeti.UniversalEnvelopingAlgebra.mem_lieInvariants_of_pbwHomogeneousComponentMap_eq_mk hm
        z.2 hzm hp
    let s := TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousSymmetrization ℂ
      (parabolicLevi n j) m hm p
    have hsz : s - (z : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) ∈
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious ℂ (parabolicLevi n j) m := by
      have h :=
        (TauCeti.UniversalEnvelopingAlgebra.mk_pbwHomogeneousSymmetrization ℂ
          (parabolicLevi n j) m hm p).trans hp
      rwa [Submodule.Quotient.eq, TauCeti.Algebra.wordFiltration.mem_previousRestricted_iff,
        ← TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_def] at h
    have hres_mem :
        SymmetricAlgebra.map ℂ (leviDiagProj n j) (p : SymmetricAlgebra ℂ (parabolicLevi n j)) ∈
          TauCeti.Algebra.wordFiltrationPrevious
            (SymmetricAlgebra.ι ℂ (TauCeti.diagonalCartan ℂ (Fin n))) m := by
      let eCD := TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv ℂ
        (TauCeti.diagonalCartan ℂ (Fin n))
      rw [← AlgEquiv.symm_apply_apply eCD
        (SymmetricAlgebra.map ℂ (leviDiagProj n j) (p : SymmetricAlgebra ℂ (parabolicLevi n j))),
        TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_mem_wordFiltrationPrevious_iff
          (R := ℂ) (L := TauCeti.diagonalCartan ℂ (Fin n)) (k := m)]
      have hlead := leviCartanProj_pbwSym_sub_mem_pbwFiltrationPrevious (n := n) (j := j) hm p
      have hdiff := leviCartanProj_mem_pbwFiltrationPrevious hsz
      rw [map_sub, hz, sub_zero] at hdiff
      dsimp only [s] at hdiff
      simpa only [sub_sub_cancel] using sub_mem hdiff hlead
    have hres_hom :
        SymmetricAlgebra.map ℂ (leviDiagProj n j) (p : SymmetricAlgebra ℂ (parabolicLevi n j)) ∈
          TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
            (TauCeti.diagonalCartan ℂ (Fin n)) m :=
      TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule (leviDiagProj n j) p.2
    have hres0 :
        SymmetricAlgebra.map ℂ (leviDiagProj n j) (p : SymmetricAlgebra ℂ (parabolicLevi n j)) =
          0 :=
      Submodule.disjoint_def.mp
        (TauCeti.SymmetricAlgebra.disjoint_homogeneousSubmodule_wordFiltrationPrevious m)
        _ hres_hom hres_mem
    have hp0 : p = 0 := Subtype.ext
      (eq_zero_of_mem_lieInvariants_of_map_leviDiagProj_eq_zero hinv hres0)
    have hs0 : s = 0 := by simp [s, hp0]
    rw [hs0, zero_sub] at hsz
    simpa using (TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious ℂ
      (parabolicLevi n j) m).neg_mem hsz
  obtain ⟨m, hm⟩ := TauCeti.UniversalEnvelopingAlgebra.exists_mem_pbwFiltration ℂ
    (parabolicLevi n j) (z : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j))
  have h0 : (z : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ (parabolicLevi n j) 0 := by
    induction m with
    | zero => exact hm
    | succ m ih =>
        rw [← TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ] at ih
        exact ih (hstep hm)
  have hprev0 := hstep h0
  rwa [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_zero, Submodule.mem_bot] at hprev0

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ParabolicCapelli

end PaperLib
