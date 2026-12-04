/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.PositiveKostantGroup
public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.PositiveKostantSplit
public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.SerreWeylAut
public import Mathlib.GroupTheory.Coxeter.Basic

import Mathlib.Data.Finsupp.Antidiagonal

/-!
# Excluding Subgroups, Simple Root Subgroups, and Rank-One Levi Factorization

For a field `k : Type u`, an index type `B : Type` with `[DecidableEq B]`, and a generalized
Cartan matrix `A : Matrix B B ℤ`, this module constructs the core subgroup structure of
`PosKostantGroupLike A k`:

1. **Excluding subgroups `posKostantExclSubgroup A k i`**: via the characteristic-independent
   `ℤ`-linear splitting retraction `posKostantExclRetract`, `posKostantExclDegIncl` remains
   injective after base change to any field `k`, and its image defines the subgroup
   `posKostantExclSubgroup A k i ≤ PosKostantGroupLike A k`.
2. **Weyl conjugation on `posKostantExclSubgroup A k i`** (`weylConjSeries`): conjugating an
   element of `posKostantExclSubgroup A k i` by the simple Weyl automorphism `serreWeylUEAEquiv A i`
   yields another element of `PosKostantGroupLike A k`.
3. **Simple root one-parameter subgroups** (`expX`): additive homomorphisms
   `k →+ PosKostantGroupLike A k`.
4. **Rank-one Levi factorization** (`exists_excl_mul_expX`, `exists_expX_mul_excl`):
   characteristic-independent factorization `U = U^i · X_i = X_i · U^i` over an arbitrary field `k`.

## Main declarations

* `AlgebraicGeometry.Parahoric.PosKostantGroupLike.posKostantExclSubgroup`: excluding root-group
  subgroup `U^i ≤ PosKostantGroupLike A k`.
* `AlgebraicGeometry.Parahoric.PosKostantGroupLike.weylConjSeries`: simple Weyl reflection image
  of elements in `posKostantExclSubgroup A k i`.
* `AlgebraicGeometry.Parahoric.PosKostantGroupLike.expX`: simple positive root one-parameter
  elements in `PosKostantGroupLike A k`.
* `AlgebraicGeometry.Parahoric.PosKostantGroupLike.exists_excl_mul_expX`,
  `AlgebraicGeometry.Parahoric.PosKostantGroupLike.exists_expX_mul_excl`: rank-one Levi
  factorizations over an arbitrary field `k`.
-/

public section

open scoped DirectSum TensorProduct

namespace AlgebraicGeometry.Parahoric

open TauCeti TauCeti.UniversalEnvelopingAlgebra

universe u

section ExclSubgroup

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

/-- Cast equivalence along equal degrees for `posKostantExclDeg A i`. -/
noncomputable def posKostantExclDegCast {i : B} {β₁ β₂ : B →₀ ℕ} (h : β₁ = β₂) :
    posKostantExclDeg A i β₁ ≃ₗ[ℤ] posKostantExclDeg A i β₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_posKostantExclDegCast {i : B} {β₁ β₂ : B →₀ ℕ} (h : β₁ = β₂)
    (x : posKostantExclDeg A i β₁) :
    ((posKostantExclDegCast A h x : posKostantExclDeg A i β₂) : SerreUEA A) =
      (x : SerreUEA A) := by
  subst h; rfl

@[simp]
theorem posKostantExclDegCast_refl {i : B} (β : B →₀ ℕ) (h : β = β) :
    posKostantExclDegCast A (i := i) h = LinearEquiv.refl ℤ (posKostantExclDeg A i β) := by
  ext; rfl

/-- Multiplicative identity `1` in `posKostantExclDeg A i 0`. -/
noncomputable def posKostantExclDegOne (i : B) : posKostantExclDeg A i 0 :=
  ⟨1, (mem_posKostantExclDeg_iff A i 0 1).mpr (by
    simpa [natToIntRootDeg_zero] using SetLike.one_mem_graded (serreUEADeg A))⟩

@[simp]
theorem coe_posKostantExclDegOne (i : B) :
    ((posKostantExclDegOne A i : posKostantExclDeg A i 0) : SerreUEA A) = 1 := by
  rw [posKostantExclDegOne]; rfl

@[simp]
theorem posKostantExclDegIncl_one (i : B) :
    posKostantExclDegIncl A i 0 (posKostantExclDegOne A i) = posKostantDegOne A := by
  apply posKostantDegVal_injective A 0
  rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantExclDegIncl,
    coe_posKostantExclDegOne, coe_posKostantDegOne]

/-- Characteristic-independent `ℤ`-linear retraction onto `posKostantExclDeg A i β` given by
the `m = 0` coordinate of `posKostantDegSplitEquiv`. -/
noncomputable def posKostantExclRetract
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (i : B) (β : B →₀ ℕ) :
    posKostantDeg A β →ₗ[ℤ] posKostantExclDeg A i β :=
  (posKostantExclDegCast A (by simp : β - 0 • Finsupp.single i 1 = β)).toLinearMap.comp
    ((LinearMap.proj (R := ℤ) (ι := Finset.Iic (β i))
      (φ := fun m ↦ posKostantExclDeg A i (β - m.1 • Finsupp.single i 1))
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩).comp
      (posKostantDegSplitEquiv A hdiag hoff hsymm i β).toLinearMap)

/-- `posKostantExclRetract` is a left inverse to `posKostantExclDegIncl`. -/
theorem posKostantExclRetract_comp_incl
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (i : B) (β : B →₀ ℕ) :
    (posKostantExclRetract A hdiag hoff hsymm i β).comp (posKostantExclDegIncl A i β) =
      LinearMap.id := by
  classical
  apply LinearMap.ext; intro x
  let y : ∀ m : Finset.Iic (β i), posKostantExclDeg A i (β - m.1 • Finsupp.single i 1) :=
    fun m ↦ if h : m.1 = 0 then posKostantExclDegCast A (by simp [h]) x else 0
  have hy_eq : posKostantDegSplitMap A i β y = posKostantExclDegIncl A i β x := by
    apply posKostantDegVal_injective A β
    rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantDegSplitMap,
      coe_posKostantExclDegIncl,
      Finset.sum_eq_single (⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩ : Finset.Iic (β i))]
    · simp [y, Associative.dividedPower_zero]
    · intro m _ hm
      have hm0 : m.1 ≠ 0 := fun h0 ↦ hm (Subtype.ext h0)
      simp [y, hm0]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hsplit : posKostantDegSplitEquiv A hdiag hoff hsymm i β
      (posKostantExclDegIncl A i β x) = y := by
    apply (posKostantDegSplitEquiv A hdiag hoff hsymm i β).symm.injective
    rw [LinearEquiv.symm_apply_apply, posKostantDegSplitEquiv_symm_apply, hy_eq]
  apply posKostantExclDegVal_injective A i β
  rw [posKostantExclDegVal_apply, posKostantExclDegVal_apply]
  simp only [LinearMap.comp_apply, LinearMap.id_apply, posKostantExclRetract,
    LinearEquiv.coe_toLinearMap, LinearMap.proj_apply]
  rw [coe_posKostantExclDegCast, hsplit]
  simp [y]

/-- Base change of `posKostantExclDegIncl A i β` to `k` is injective. -/
theorem posKostantExclDegIncl_baseChange_injective
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (k : Type u) [Field k] (i : B) (β : B →₀ ℕ) :
    Function.Injective ((posKostantExclDegIncl A i β).baseChange k) := by
  have hcomp : ((posKostantExclRetract A hdiag hoff hsymm i β).baseChange k).comp
      ((posKostantExclDegIncl A i β).baseChange k) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, posKostantExclRetract_comp_incl, LinearMap.baseChange_id]
  intro a b hab
  have ha := LinearMap.congr_fun hcomp a
  have hb := LinearMap.congr_fun hcomp b
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb
  rw [← ha, ← hb, hab]

/-- Tensor product of base-changed `posKostantExclDegIncl` maps over `k` is injective. -/
theorem posKostantExclDegIncl_tensor_injective
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (k : Type u) [Field k] (i : B) (β₁ β₂ : B →₀ ℕ) :
    Function.Injective (TensorProduct.map
      ((posKostantExclDegIncl A i β₁).baseChange k)
      ((posKostantExclDegIncl A i β₂).baseChange k)) := by
  have hcomp : (TensorProduct.map
        ((posKostantExclRetract A hdiag hoff hsymm i β₁).baseChange k)
        ((posKostantExclRetract A hdiag hoff hsymm i β₂).baseChange k)).comp
      (TensorProduct.map
        ((posKostantExclDegIncl A i β₁).baseChange k)
        ((posKostantExclDegIncl A i β₂).baseChange k)) = LinearMap.id := by
    rw [← TensorProduct.map_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      posKostantExclRetract_comp_incl, posKostantExclRetract_comp_incl,
      LinearMap.baseChange_id, LinearMap.baseChange_id, TensorProduct.map_id]
  intro a b hab
  have ha := LinearMap.congr_fun hcomp a
  have hb := LinearMap.congr_fun hcomp b
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb
  rw [← ha, ← hb, hab]

private theorem posKostantExclDegIncl_mul (i : B) (β₁ β₂ : B →₀ ℕ)
    (x₁ : posKostantExclDeg A i β₁) (x₂ : posKostantExclDeg A i β₂) :
    posKostantMulComponent A β₁ β₂
        (posKostantExclDegIncl A i β₁ x₁ ⊗ₜ[ℤ] posKostantExclDegIncl A i β₂ x₂) =
      posKostantExclDegIncl A i (β₁ + β₂)
        (posKostantExclMulComponent A i β₁ β₂ (x₁ ⊗ₜ[ℤ] x₂)) := by
  apply posKostantDegVal_injective A (β₁ + β₂)
  rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantExclDegIncl,
    posKostantMulComponent_tmul, posKostantExclMulComponent_tmul,
    coe_posKostantExclDegIncl, coe_posKostantExclDegIncl]

private theorem posKostantExclDegIncl_antipode (i : B) (β : B →₀ ℕ)
    (x : posKostantExclDeg A i β) :
    posKostantAntipodeComponent A β (posKostantExclDegIncl A i β x) =
      posKostantExclDegIncl A i β (posKostantExclAntipodeComponent A i β x) := by
  apply posKostantDegVal_injective A β
  rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantAntipodeComponent,
    coe_posKostantExclDegIncl, coe_posKostantExclDegIncl, coe_posKostantExclAntipodeComponent]

private theorem posKostantExclDegIncl_comul (i : B) (β₁ β₂ : B →₀ ℕ)
    (x : posKostantExclDeg A i (β₁ + β₂)) :
    posKostantComulComponent A β₁ β₂ (posKostantExclDegIncl A i (β₁ + β₂) x) =
      TensorProduct.map (posKostantExclDegIncl A i β₁) (posKostantExclDegIncl A i β₂)
        (posKostantExclComulComponent A i β₁ β₂ x) := by
  apply posKostantDegTensorMap_injective A β₁ β₂
  rw [posKostantDegTensorMap_comulComponent, coe_posKostantExclDegIncl]
  have hcomm : ∀ t : posKostantExclDeg A i β₁ ⊗[ℤ] posKostantExclDeg A i β₂,
      posKostantDegTensorMap A β₁ β₂
        (TensorProduct.map (posKostantExclDegIncl A i β₁) (posKostantExclDegIncl A i β₂) t) =
      posKostantExclDegTensorMap A i β₁ β₂ t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul, posKostantDegTensorMap_tmul, coe_posKostantExclDegIncl,
        coe_posKostantExclDegIncl, posKostantExclDegTensorMap_tmul]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hcomm, posKostantExclDegTensorMap_comulComponent]

private theorem distribBaseChange_map_tmul {M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁] [AddCommGroup N₂]
    (f₁ : M₁ →ₗ[ℤ] N₁) (f₂ : M₂ →ₗ[ℤ] N₂) (k : Type u) [Field k]
    (c : k) (t : M₁ ⊗[ℤ] M₂) :
    TensorProduct.map (f₁.baseChange k) (f₂.baseChange k)
      ((TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k M₁ M₂) (c ⊗ₜ[ℤ] t)) =
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k N₁ N₂)
      (c ⊗ₜ[ℤ] TensorProduct.map f₁ f₂ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
      TensorProduct.map_tmul, LinearMap.baseChange_tmul]
  | add x y hx hy =>
    simp only [TensorProduct.tmul_add, map_add, hx, hy]

private theorem serreUEAProj_eq_zero_on_excl {γ : B →₀ ℤ}
    (hneg : ¬ ∀ j : B, 0 ≤ γ j) (i : B) {u : SerreUEA A}
    (hu : u ∈ posKostantExclSubring A i) :
    serreUEAProj A γ u = 0 := by
  apply serreUEAProj_eq_zero_of_not_nat A
  · exact ((mem_posKostantSubring_iff A).mp (posKostantExclSubring_le A i hu)).2
  · intro δ hδ
    apply hneg; intro j
    have hj := congrArg (fun f : B →₀ ℤ ↦ f j) hδ
    rw [← hj, natToIntRootDeg_apply]
    exact Int.natCast_nonneg _

private theorem posKostantComulComponent_eq_zero_of_weylConj_excl
    (hdiag : ∀ j, A j j = 2) (i : B) (β₁ β₂ β' δ : B →₀ ℕ)
    (hneg : ¬ ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β') j)
    (hβ : β' = β₁ ∨ β' = β₂)
    (h' : natToIntRootDeg (β₁ + β₂) = cartanRootRefl A i (natToIntRootDeg δ))
    (y : posKostantExclDeg A i δ) :
    posKostantComulComponent A β₁ β₂
      (posKostantExclDegWeylConjLinear A hdiag i h' y) = 0 := by
  classical
  apply posKostantDegTensorMap_injective A β₁ β₂
  rw [posKostantDegTensorMap_comulComponent, map_zero,
    coe_posKostantExclDegWeylConjLinear, comul_serreWeylUEAEquiv]
  have hproj_comm : ∀ (ε γ : B →₀ ℤ) (hε : ε = cartanRootRefl A i γ) (u : SerreUEA A),
      serreUEAProj A ε (serreWeylUEAEquiv A i u) =
        serreWeylUEAEquiv A i (serreUEAProj A γ u) := by
    intro ε γ hε u
    conv_lhs => rw [← DirectSum.sum_support_decompose (serreUEADeg A) u, map_sum, map_sum]
    conv_rhs => rw [← DirectSum.sum_support_decompose (serreUEADeg A) u, map_sum, map_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    have hmem : (DirectSum.decompose (serreUEADeg A) u η : SerreUEA A) ∈ serreUEADeg A η :=
      (DirectSum.decompose (serreUEADeg A) u η).property
    have hmem' := serreWeylUEAEquiv_mem_serreUEADeg A hdiag i hmem
    by_cases hη : η = γ
    · subst hη
      rw [serreUEAProj_of_mem A hmem, serreUEAProj_of_mem A (hε ▸ hmem')]
    · have hne : cartanRootRefl A i η ≠ ε := fun heq ↦ hη <| by
        have hinj := Function.Involutive.injective (cartanRootRefl_apply_self hdiag i)
        exact hinj (heq.trans hε)
      rw [serreUEAProj_of_mem_ne A hmem hη, map_zero, serreUEAProj_of_mem_ne A hmem' hne]
  have hcomm : (TensorProduct.map (serreUEAProj A (natToIntRootDeg β₁))
        (serreUEAProj A (natToIntRootDeg β₂))).comp
      (TensorProduct.map (serreWeylUEAEquiv A i).toLinearMap
        (serreWeylUEAEquiv A i).toLinearMap) =
      (TensorProduct.map (serreWeylUEAEquiv A i).toLinearMap
        (serreWeylUEAEquiv A i).toLinearMap).comp
        (TensorProduct.map
          (serreUEAProj A (cartanRootRefl A i (natToIntRootDeg β₁)))
          (serreUEAProj A (cartanRootRefl A i (natToIntRootDeg β₂)))) := by
    apply TensorProduct.ext'; intro u v
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply]
    exact congrArg₂ (· ⊗ₜ[ℚ] ·)
      (hproj_comm _ _ (cartanRootRefl_apply_self hdiag i _).symm u)
      (hproj_comm _ _ (cartanRootRefl_apply_self hdiag i _).symm v)
  rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply]
  have hy_com := posKostantExclTensorMap_posKostantExclComul A i y.1
  have hzero : (TensorProduct.map
      (serreUEAProj A (cartanRootRefl A i (natToIntRootDeg β₁)))
      (serreUEAProj A (cartanRootRefl A i (natToIntRootDeg β₂))))
      (Coalgebra.comul (R := ℚ) (y : SerreUEA A)) = 0 := by
    rw [← hy_com]
    let t := posKostantExclComul A i y.1
    change (TensorProduct.map _ _) (posKostantExclTensorMap A i t) = 0
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [posKostantExclTensorMap_tmul, TensorProduct.map_tmul]
      rcases hβ with rfl | rfl
      · rw [serreUEAProj_eq_zero_on_excl A hneg i a.2, TensorProduct.zero_tmul]
      · rw [serreUEAProj_eq_zero_on_excl A hneg i b.2, TensorProduct.tmul_zero]
    | add _ _ ha hb => simp only [map_add, ha, hb, add_zero]
  rw [hzero, map_zero]

end ExclSubgroup

namespace PosKostantGroupLike

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ) (k : Type u) [Field k]

/-- The excluding subgroup `U^i` of `PosKostantGroupLike A k` consisting of series whose
coefficients lie in the base-changed image of `posKostantExclDeg A i β` for all `β`. -/
@[expose] noncomputable def posKostantExclSubgroup (i : B) :
    Subgroup (PosKostantGroupLike A k) where
  carrier := {g | ∀ β : B →₀ ℕ,
    g.coeff β ∈ LinearMap.range ((posKostantExclDegIncl A i β).baseChange k)}
  one_mem' β := by
    by_cases h0 : β = 0
    · subst h0
      refine ⟨(1 : k) ⊗ₜ[ℤ] posKostantExclDegOne A i, ?_⟩
      rw [LinearMap.baseChange_tmul, posKostantExclDegIncl_one, one_coeff,
        dite_eq_left (rfl : (0 : B →₀ ℕ) = 0), posKostantDegCast_refl,
        LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id, LinearMap.id_apply]
    · rw [one_coeff, dite_eq_right h0]; exact zero_mem _
  mul_mem' {g h} hg hh γ := by
    rw [mul_coeff]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases hsum : p.1 + p.2 = γ
    · obtain ⟨u, hu⟩ := hg p.1
      obtain ⟨v, hv⟩ := hh p.2
      have hu' : ∀ (a : k ⊗[ℤ] posKostantExclDeg A i p.1)
          (b : k ⊗[ℤ] posKostantExclDeg A i p.2),
          posKostantMulK A k p.1 p.2
              (((posKostantExclDegIncl A i p.1).baseChange k a) ⊗ₜ[k]
                ((posKostantExclDegIncl A i p.2).baseChange k b)) ∈
            LinearMap.range ((posKostantExclDegIncl A i (p.1 + p.2)).baseChange k) := by
        intro a b
        induction a using TensorProduct.inductionOn with
        | add _ _ ha hb =>
          rw [map_add, TensorProduct.add_tmul, map_add]
          exact add_mem ha hb
        | tmul ca xa =>
          induction b using TensorProduct.inductionOn with
          | add _ _ ha hb =>
            rw [map_add, TensorProduct.tmul_add, map_add]
            exact add_mem ha hb
          | tmul cb xb =>
            refine ⟨(ca * cb) ⊗ₜ[ℤ] posKostantExclMulComponent A i p.1 p.2 (xa ⊗ₜ[ℤ] xb), ?_⟩
            rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
              posKostantMulK_tmul, posKostantExclDegIncl_mul]
      obtain ⟨w, hw⟩ := hu' u v
      have hcastK : ∀ (β₁ β₂ : B →₀ ℕ) (heq : β₁ = β₂)
          (z : k ⊗[ℤ] posKostantExclDeg A i β₁),
          (posKostantDegCast A heq).toLinearMap.baseChange k
              ((posKostantExclDegIncl A i β₁).baseChange k z) =
            (posKostantExclDegIncl A i β₂).baseChange k
              ((posKostantExclDegCast A heq).toLinearMap.baseChange k z) := by
        intro β₁ β₂ heq z; subst heq; simp
      refine ⟨(posKostantExclDegCast A hsum).toLinearMap.baseChange k w, ?_⟩
      rw [← hcastK (p.1 + p.2) γ hsum w, hw, ← hu, ← hv]
      exact (posKostantMulCast_of_eq A k hsum _ _).symm
    · rw [posKostantMulCast_of_ne A k hsum]; exact zero_mem _
  inv_mem' {g} hg β := by
    obtain ⟨u, hu⟩ := hg β
    refine ⟨(posKostantExclAntipodeComponent A i β).baseChange k u, ?_⟩
    rw [inv_coeff, ← hu]
    have hcomm : ∀ z : k ⊗[ℤ] posKostantExclDeg A i β,
        posKostantAntipodeK A k β ((posKostantExclDegIncl A i β).baseChange k z) =
          (posKostantExclDegIncl A i β).baseChange k
            ((posKostantExclAntipodeComponent A i β).baseChange k z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        rw [LinearMap.baseChange_tmul, posKostantAntipodeK_tmul,
          posKostantExclDegIncl_antipode, LinearMap.baseChange_tmul,
          LinearMap.baseChange_tmul]
      | add _ _ ha hb => simp only [map_add, ha, hb]
    exact (hcomm u).symm

section WeylConjOnExcl

/-- Natural-number truncation of the simple reflection `cartanRootRefl A i (natToIntRootDeg β)`. -/
noncomputable def weylReflNat (i : B) (β : B →₀ ℕ) : B →₀ ℕ :=
  (cartanRootRefl A i (natToIntRootDeg β)).mapRange Int.toNat rfl

omit [DecidableEq B] in
/-- Embedding `weylReflNat A i β` into `B →₀ ℤ` recovers `cartanRootRefl` when nonnegative. -/
theorem natToIntRootDeg_weylReflNat {i : B} {β : B →₀ ℕ}
    (h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j) :
    natToIntRootDeg (weylReflNat A i β) = cartanRootRefl A i (natToIntRootDeg β) := by
  ext j
  simp only [weylReflNat, natToIntRootDeg_apply, Finsupp.mapRange_apply]
  exact Int.toNat_of_nonneg (h j)

omit [DecidableEq B] in
/-- `weylReflNat A i` is involutive on degrees whose simple reflection remains nonnegative. -/
theorem weylReflNat_invol (hdiag : ∀ j, A j j = 2) {i : B} {β : B →₀ ℕ}
    (h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j) :
    weylReflNat A i (weylReflNat A i β) = β := by
  apply natToIntRootDeg_injective
  have h1 : natToIntRootDeg (weylReflNat A i β) = cartanRootRefl A i (natToIntRootDeg β) :=
    natToIntRootDeg_weylReflNat A h
  have h2 : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg (weylReflNat A i β)) j := by
    rw [h1, cartanRootRefl_apply_self hdiag i]
    intro j; simp
  rw [natToIntRootDeg_weylReflNat A h2, h1, cartanRootRefl_apply_self hdiag i]

private theorem serreWeylUEAEquiv_mem_posKostantDeg_zero (hdiag : ∀ j, A j j = 2)
    (i : B) (x : posKostantExclDeg A i 0) :
    posKostantExclDegWeylConjLinear A hdiag i (by simp) x = posKostantExclDegIncl A i 0 x := by
  apply posKostantDegVal_injective A 0
  have hmemN := envelopingSubalgebra_mono ℚ (serreNPlusExcluding_le_serreNPlus A i)
    ((mem_posKostantExclSubring_iff A i).mp x.1.2).2
  have hspan := envelopingSubalgebra_serreNPlus_deg_zero_le_span A hmemN
    (by simpa [natToIntRootDeg_zero] using (mem_posKostantExclDeg_iff A i 0 _).mp x.2)
  rw [Submodule.mem_span_singleton] at hspan
  obtain ⟨q, hq⟩ := hspan
  rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantExclDegWeylConjLinear,
    coe_posKostantExclDegIncl, ← hq, map_smul, Algebra.smul_def, map_one]
  rfl

private noncomputable def weylConjCoeff
    (hdiag : ∀ j, A j j = 2) (i : B)
    (e : ∀ γ : B →₀ ℕ, k ⊗[ℤ] posKostantExclDeg A i γ) (β : B →₀ ℕ) :
    k ⊗[ℤ] posKostantDeg A β :=
  @dite (k ⊗[ℤ] posKostantDeg A β)
    (∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j) (Classical.propDecidable _)
    (fun h ↦ (posKostantExclDegWeylConjLinear A hdiag i (by
      rw [natToIntRootDeg_weylReflNat A h, cartanRootRefl_apply_self hdiag i])).baseChange
        k (e (weylReflNat A i β)))
    (fun _ ↦ 0)

private theorem weylConjCoeff_of_nonneg
    (hdiag : ∀ j, A j j = 2) (i : B)
    (e : ∀ γ : B →₀ ℕ, k ⊗[ℤ] posKostantExclDeg A i γ) {β : B →₀ ℕ}
    (h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j) :
    weylConjCoeff A k hdiag i e β =
      (posKostantExclDegWeylConjLinear A hdiag i (by
        rw [natToIntRootDeg_weylReflNat A h, cartanRootRefl_apply_self hdiag i])).baseChange
          k (e (weylReflNat A i β)) := by
  classical
  unfold weylConjCoeff
  exact dite_eq_left h

private theorem weylConjCoeff_of_not_nonneg
    (hdiag : ∀ j, A j j = 2) (i : B)
    (e : ∀ γ : B →₀ ℕ, k ⊗[ℤ] posKostantExclDeg A i γ) {β : B →₀ ℕ}
    (h : ¬ ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j) :
    weylConjCoeff A k hdiag i e β = 0 := by
  classical
  unfold weylConjCoeff
  exact dite_eq_right h

private theorem weylConjCoeff_comul_pos
    (hdiag : ∀ j, A j j = 2) (i : B)
    (e : ∀ γ : B →₀ ℕ, k ⊗[ℤ] posKostantExclDeg A i γ)
    (he_comul : ∀ β₁ β₂ : B →₀ ℕ,
      (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
          (posKostantExclDeg A i β₁) (posKostantExclDeg A i β₂)).toLinearMap
        ((posKostantExclComulComponent A i β₁ β₂).baseChange k (e (β₁ + β₂))) =
        e β₁ ⊗ₜ[k] e β₂)
    {β₁ β₂ : B →₀ ℕ}
    (h12 : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg (β₁ + β₂)) j)
    (h1 : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β₁) j)
    (h2 : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β₂) j) :
    posKostantComulK A k β₁ β₂ (weylConjCoeff A k hdiag i e (β₁ + β₂)) =
      weylConjCoeff A k hdiag i e β₁ ⊗ₜ[k] weylConjCoeff A k hdiag i e β₂ := by
  have hw_add : weylReflNat A i (β₁ + β₂) = weylReflNat A i β₁ + weylReflNat A i β₂ := by
    apply natToIntRootDeg_injective
    rw [natToIntRootDeg_add, natToIntRootDeg_weylReflNat A h1,
      natToIntRootDeg_weylReflNat A h2, natToIntRootDeg_weylReflNat A h12,
      natToIntRootDeg_add, map_add]
  have h1' : natToIntRootDeg β₁ = cartanRootRefl A i (natToIntRootDeg (weylReflNat A i β₁)) := by
    rw [natToIntRootDeg_weylReflNat A h1, cartanRootRefl_apply_self hdiag i]
  have h2' : natToIntRootDeg β₂ = cartanRootRefl A i (natToIntRootDeg (weylReflNat A i β₂)) := by
    rw [natToIntRootDeg_weylReflNat A h2, cartanRootRefl_apply_self hdiag i]
  let W₁ := posKostantExclDegWeylConjLinear A hdiag i h1'
  let W₂ := posKostantExclDegWeylConjLinear A hdiag i h2'
  rw [weylConjCoeff_of_nonneg A k hdiag i e h12,
    weylConjCoeff_of_nonneg A k hdiag i e h1,
    weylConjCoeff_of_nonneg A k hdiag i e h2]
  have hL_aux : ∀ (δ : B →₀ ℕ) (hδ : δ = weylReflNat A i β₁ + weylReflNat A i β₂)
      (h' : natToIntRootDeg (β₁ + β₂) = cartanRootRefl A i (natToIntRootDeg δ)),
      posKostantComulK A k β₁ β₂
        ((posKostantExclDegWeylConjLinear A hdiag i h').baseChange k (e δ)) =
      W₁.baseChange k (e (weylReflNat A i β₁)) ⊗ₜ[k]
        W₂.baseChange k (e (weylReflNat A i β₂)) := by
    intro δ hδ h'; subst hδ
    have hL' : ∀ u : k ⊗[ℤ] posKostantExclDeg A i
          (weylReflNat A i β₁ + weylReflNat A i β₂),
        posKostantComulK A k β₁ β₂
          ((posKostantExclDegWeylConjLinear A hdiag i h').baseChange k u) =
        TensorProduct.map (W₁.baseChange k) (W₂.baseChange k)
          ((TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
            (posKostantExclDeg A i (weylReflNat A i β₁))
            (posKostantExclDeg A i (weylReflNat A i β₂))).toLinearMap
            ((posKostantExclComulComponent A i
              (weylReflNat A i β₁) (weylReflNat A i β₂)).baseChange k u)) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | add _ _ ha hb =>
        simp only [map_add, ha, hb]
      | tmul c x =>
        rw [LinearMap.baseChange_tmul, posKostantComulK_tmul,
          LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
          posKostantExclDegWeylConjLinear_comul A hdiag i h1' h2' x]
        exact (distribBaseChange_map_tmul W₁ W₂ k c _).symm
    rw [hL', he_comul (weylReflNat A i β₁) (weylReflNat A i β₂), TensorProduct.map_tmul]
  exact hL_aux (weylReflNat A i (β₁ + β₂)) hw_add _

private theorem weylConj_he0
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    (i : B) (g : PosKostantGroupLike A k)
    (e : ∀ γ : B →₀ ℕ, k ⊗[ℤ] posKostantExclDeg A i γ)
    (he : ∀ γ, (posKostantExclDegIncl A i γ).baseChange k (e γ) = g.coeff γ) :
    e 0 = (1 : k) ⊗ₜ[ℤ] posKostantExclDegOne A i := by
  apply posKostantExclDegIncl_baseChange_injective A hdiag hoff hsymm k i 0
  rw [he 0, g.coeff_zero, LinearMap.baseChange_tmul, posKostantExclDegIncl_one]

private theorem weylConj_he_comul
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    (i : B) (g : PosKostantGroupLike A k)
    (e : ∀ γ : B →₀ ℕ, k ⊗[ℤ] posKostantExclDeg A i γ)
    (he : ∀ γ, (posKostantExclDegIncl A i γ).baseChange k (e γ) = g.coeff γ)
    (β₁ β₂ : B →₀ ℕ) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
        (posKostantExclDeg A i β₁) (posKostantExclDeg A i β₂)).toLinearMap
      ((posKostantExclComulComponent A i β₁ β₂).baseChange k (e (β₁ + β₂))) =
      e β₁ ⊗ₜ[k] e β₂ := by
  apply posKostantExclDegIncl_tensor_injective A hdiag hoff hsymm k i β₁ β₂
  have hL : ∀ z : k ⊗[ℤ] posKostantExclDeg A i (β₁ + β₂),
      TensorProduct.map ((posKostantExclDegIncl A i β₁).baseChange k)
        ((posKostantExclDegIncl A i β₂).baseChange k)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
          (posKostantExclDeg A i β₁) (posKostantExclDeg A i β₂)).toLinearMap
          ((posKostantExclComulComponent A i β₁ β₂).baseChange k z)) =
      posKostantComulK A k β₁ β₂
        ((posKostantExclDegIncl A i (β₁ + β₂)).baseChange k z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb =>
      simp only [map_add, ha, hb]
    | tmul c x =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, posKostantComulK_tmul,
        posKostantExclDegIncl_comul, LinearEquiv.coe_toLinearMap]
      exact distribBaseChange_map_tmul
        (posKostantExclDegIncl A i β₁) (posKostantExclDegIncl A i β₂) k c _
  rw [hL (e (β₁ + β₂)), he (β₁ + β₂), g.comul_eq β₁ β₂, ← he β₁, ← he β₂,
    TensorProduct.map_tmul]

private theorem weylConjCoeff_counit
    (hdiag : ∀ j, A j j = 2) (i : B)
    (e : ∀ γ : B →₀ ℕ, k ⊗[ℤ] posKostantExclDeg A i γ)
    (he0 : e 0 = (1 : k) ⊗ₜ[ℤ] posKostantExclDegOne A i) :
    posKostantCounitK A k (weylConjCoeff A k hdiag i e 0) = 1 := by
  have h0 : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg (0 : B →₀ ℕ)) j := by
    intro j; simp [natToIntRootDeg_zero]
  have hw0 : weylReflNat A i 0 = 0 := by simp [weylReflNat, natToIntRootDeg_zero]
  rw [weylConjCoeff_of_nonneg A k hdiag i e h0]
  have haux : ∀ (δ : B →₀ ℕ) (hδ : δ = 0)
      (h' : natToIntRootDeg 0 = cartanRootRefl A i (natToIntRootDeg δ)),
      posKostantCounitK A k
        ((posKostantExclDegWeylConjLinear A hdiag i h').baseChange k (e δ)) = 1 := by
    intro δ hδ h'; subst hδ
    rw [he0, LinearMap.baseChange_tmul]
    have h1' : posKostantExclDegWeylConjLinear A hdiag i h' (posKostantExclDegOne A i) =
        posKostantDegOne A := by
      apply posKostantDegVal_injective A 0
      rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantExclDegWeylConjLinear,
        coe_posKostantExclDegOne, coe_posKostantDegOne, map_one]
    rw [h1', posKostantCounitK_tmul, posKostantCounit_posKostantDegOne, Int.cast_one, mul_one]
  exact haux (weylReflNat A i 0) hw0 _

private theorem weylConjCoeff_comul_neg_aux
    (hdiag : ∀ j, A j j = 2) (i : B)
    {β₁ β₂ β' : B →₀ ℕ}
    (hneg : ¬ ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β') j)
    (hβ : β' = β₁ ∨ β' = β₂)
    (h' : natToIntRootDeg (β₁ + β₂) =
      cartanRootRefl A i (natToIntRootDeg (weylReflNat A i (β₁ + β₂))))
    (z : k ⊗[ℤ] posKostantExclDeg A i (weylReflNat A i (β₁ + β₂))) :
    posKostantComulK A k β₁ β₂
      ((posKostantExclDegWeylConjLinear A hdiag i h').baseChange k z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb =>
    rw [LinearMap.map_add, LinearMap.map_add, ha, hb, add_zero]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul, posKostantComulK_tmul,
      posKostantComulComponent_eq_zero_of_weylConj_excl A hdiag i β₁ β₂ β' _ hneg hβ h' x,
      TensorProduct.tmul_zero, ← LinearEquiv.coe_toLinearMap, LinearMap.map_zero]

private theorem weylConjCoeff_comul
    (hdiag : ∀ j, A j j = 2) (i : B)
    (e : ∀ γ : B →₀ ℕ, k ⊗[ℤ] posKostantExclDeg A i γ)
    (he_comul : ∀ β₁ β₂ : B →₀ ℕ,
      (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ k
          (posKostantExclDeg A i β₁) (posKostantExclDeg A i β₂)).toLinearMap
        ((posKostantExclComulComponent A i β₁ β₂).baseChange k (e (β₁ + β₂))) =
        e β₁ ⊗ₜ[k] e β₂)
    (β₁ β₂ : B →₀ ℕ) :
    posKostantComulK A k β₁ β₂ (weylConjCoeff A k hdiag i e (β₁ + β₂)) =
      weylConjCoeff A k hdiag i e β₁ ⊗ₜ[k] weylConjCoeff A k hdiag i e β₂ := by
  by_cases h12 : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg (β₁ + β₂)) j
  · by_cases h1 : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β₁) j
    · by_cases h2 : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β₂) j
      · exact weylConjCoeff_comul_pos A k hdiag i e he_comul h12 h1 h2
      · rw [weylConjCoeff_of_nonneg A k hdiag i e h12,
          weylConjCoeff_of_not_nonneg A k hdiag i e h2, TensorProduct.tmul_zero]
        exact weylConjCoeff_comul_neg_aux A k hdiag i h2 (Or.inr rfl) _ _
    · rw [weylConjCoeff_of_nonneg A k hdiag i e h12,
        weylConjCoeff_of_not_nonneg A k hdiag i e h1, TensorProduct.zero_tmul]
      exact weylConjCoeff_comul_neg_aux A k hdiag i h1 (Or.inl rfl) _ _
  · rw [weylConjCoeff_of_not_nonneg A k hdiag i e h12, map_zero]
    have hnot : (¬ ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β₁) j) ∨
        (¬ ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β₂) j) := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      apply h12; intro j
      rw [natToIntRootDeg_add, map_add, Finsupp.add_apply]
      exact add_nonneg (hc.1 j) (hc.2 j)
    rcases hnot with h1' | h2'
    · rw [weylConjCoeff_of_not_nonneg A k hdiag i e h1', TensorProduct.zero_tmul]
    · rw [weylConjCoeff_of_not_nonneg A k hdiag i e h2', TensorProduct.tmul_zero]

/-- Simple Weyl conjugation of a group-like series `g ∈ posKostantExclSubgroup A k i`
into `PosKostantGroupLike A k`. -/
noncomputable def weylConjSeries
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    (i : B) (g : PosKostantGroupLike A k) (hg : g ∈ posKostantExclSubgroup A k i) :
    PosKostantGroupLike A k where
  coeff := weylConjCoeff A k hdiag i (fun β ↦ Classical.choose (hg β))
  counit_eq_one := weylConjCoeff_counit A k hdiag i _
    (weylConj_he0 A k hdiag hoff hsymm i g _ (fun β ↦ Classical.choose_spec (hg β)))
  comul_eq := weylConjCoeff_comul A k hdiag i _
    (weylConj_he_comul A k hdiag hoff hsymm i g _ (fun β ↦ Classical.choose_spec (hg β)))

/-- Coefficient formula for the Weyl-conjugated series `weylConjSeries`. -/
theorem weylConjSeries_coeff_apply
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    (i : B) (g : PosKostantGroupLike A k) (hg : g ∈ posKostantExclSubgroup A k i)
    (β : B →₀ ℕ) :
    (weylConjSeries A k hdiag hoff hsymm i g hg).coeff β =
      @dite (k ⊗[ℤ] posKostantDeg A β)
        (∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j) (Classical.propDecidable _)
        (fun h ↦ (posKostantExclDegWeylConjLinear A hdiag i (by
          rw [natToIntRootDeg_weylReflNat A h, cartanRootRefl_apply_self hdiag i])).baseChange
            k (Classical.choose (@id (∀ γ : B →₀ ℕ,
              g.coeff γ ∈ LinearMap.range ((posKostantExclDegIncl A i γ).baseChange k))
              hg (weylReflNat A i β))))
        (fun _ ↦ 0) := by
  by_cases h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j
  · change weylConjCoeff A k hdiag i (fun γ ↦ Classical.choose (hg γ)) β = _
    rw [weylConjCoeff_of_nonneg A k hdiag i _ h, dite_eq_left h]
  · change weylConjCoeff A k hdiag i (fun γ ↦ Classical.choose (hg γ)) β = _
    rw [weylConjCoeff_of_not_nonneg A k hdiag i _ h, dite_eq_right h]

/-- Elements of `posKostantExclSubgroup A k i` have vanishing `γ`-coefficient whenever `s_i(γ)`
is not nonnegative. -/
theorem excl_coeff_eq_zero_of_not_refl_nonneg
    (hdiag : ∀ j, A j j = 2) (i : B) (g : PosKostantGroupLike A k)
    (hg : g ∈ posKostantExclSubgroup A k i) {γ : B →₀ ℕ}
    (hnot : ¬ ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg γ) j) :
    g.coeff γ = 0 := by
  obtain ⟨u, hu⟩ := hg γ
  have hbot : posKostantExclDeg A i γ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    by_contra hx0
    have hx0' : (⟨x, hx⟩ : posKostantExclDeg A i γ) ≠ 0 :=
      fun h ↦ hx0 (congrArg Subtype.val h)
    exact hnot (cartanRootRefl_nonneg_of_posKostantExclDeg_ne_bot A hdiag i hx0')
  have hsub : Subsingleton (posKostantExclDeg A i γ) := by
    rw [hbot]; infer_instance
  have hu0 : u = 0 := by
    clear hu
    induction u using TensorProduct.inductionOn with
    | tmul c x =>
      rw [Subsingleton.elim x 0, TensorProduct.tmul_zero]
    | add _ _ ha hb => rw [ha, hb, add_zero]
  rw [← hu, hu0, map_zero]

end WeylConjOnExcl

section SimpleRootSubgroup

/-- The `exp(c e_i)` simple positive root one-parameter series in `PosKostantGroupLike A k`. -/
noncomputable def expX (i : B) (c : k) : PosKostantGroupLike A k where
  coeff β :=
    if h : β = (β i) • Finsupp.single i 1 then
      (posKostantDegCast A h.symm).toLinearMap.baseChange k
        ((c ^ (β i)) ⊗ₜ[ℤ] posKostantEPow A i (β i))
    else 0
  counit_eq_one := by
    have h0 : (0 : B →₀ ℕ) = ((0 : B →₀ ℕ) i) • Finsupp.single i 1 := by simp
    have hi0 : (0 : B →₀ ℕ) i = 0 := rfl
    rw [dite_eq_left h0]
    have hcast : ∀ (n : ℕ) (hn : n = 0) (h' : n • Finsupp.single i 1 = 0),
        (posKostantDegCast A h').toLinearMap.baseChange k
          ((c ^ n) ⊗ₜ[ℤ] posKostantEPow A i n) = (1 : k) ⊗ₜ[ℤ] posKostantDegOne A := by
      intro n hn h'; subst hn
      rw [pow_zero, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
      congr 1
      apply posKostantDegVal_injective A 0
      rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantDegCast,
        coe_posKostantDegOne, coe_posKostantEPow, Associative.dividedPower_zero]
    rw [hcast _ hi0 h0.symm, posKostantCounitK_tmul, posKostantCounit_posKostantDegOne,
      Int.cast_one, mul_one]
  comul_eq β₁ β₂ := by
    by_cases h1 : β₁ = (β₁ i) • Finsupp.single i 1
    · by_cases h2 : β₂ = (β₂ i) • Finsupp.single i 1
      · have h12 : β₁ + β₂ = ((β₁ + β₂) i) • Finsupp.single i 1 := by
          conv_lhs => rw [h1, h2]
          rw [← add_smul, Finsupp.add_apply]
        rw [dite_eq_left h12, dite_eq_left h1, dite_eq_left h2]
        have hcast : ∀ (n₁ n₂ : ℕ) (heq12 : (n₁ + n₂) • Finsupp.single i 1 =
              n₁ • Finsupp.single i 1 + n₂ • Finsupp.single i 1)
            (heq : β₁ + β₂ = (n₁ + n₂) • Finsupp.single i 1)
            (heq1 : β₁ = n₁ • Finsupp.single i 1)
            (heq2 : β₂ = n₂ • Finsupp.single i 1),
            posKostantComulK A k β₁ β₂
              ((posKostantDegCast A heq.symm).toLinearMap.baseChange k
                ((c ^ (n₁ + n₂)) ⊗ₜ[ℤ] posKostantEPow A i (n₁ + n₂))) =
            ((posKostantDegCast A heq1.symm).toLinearMap.baseChange k
              ((c ^ n₁) ⊗ₜ[ℤ] posKostantEPow A i n₁)) ⊗ₜ[k]
            ((posKostantDegCast A heq2.symm).toLinearMap.baseChange k
              ((c ^ n₂) ⊗ₜ[ℤ] posKostantEPow A i n₂)) := by
          intro n₁ n₂ _ heq heq1 heq2
          subst heq1; subst heq2
          rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
            LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
            LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
            posKostantComulK_tmul]
          have hcast1 : posKostantDegCast A (rfl : n₁ • Finsupp.single i 1 = _)
              (posKostantEPow A i n₁) = posKostantEPow A i n₁ := by
            apply posKostantDegVal_injective A _; simp
          have hcast2 : posKostantDegCast A (rfl : n₂ • Finsupp.single i 1 = _)
              (posKostantEPow A i n₂) = posKostantEPow A i n₂ := by
            apply posKostantDegVal_injective A _; simp
          rw [hcast1, hcast2]
          have hepow : posKostantDegCast A heq.symm (posKostantEPow A i (n₁ + n₂)) =
              ⟨(posKostantEPow A i (n₁ + n₂) : posKostantSubring A), by
                rw [← add_smul]; exact (posKostantEPow A i (n₁ + n₂)).2⟩ := by
            apply posKostantDegVal_injective A _; simp
          rw [hepow, posKostantComulComponent_epow, pow_add,
            TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
            show (c ^ n₁ * c ^ n₂) ⊗ₜ[ℤ] posKostantEPow A i n₁ =
                (c ^ n₂) • ((c ^ n₁) ⊗ₜ[ℤ] posKostantEPow A i n₁) by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm],
            TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        exact hcast (β₁ i) (β₂ i) (add_smul _ _ _) h12 h1 h2
      · have h12 : β₁ + β₂ ≠ ((β₁ + β₂) i) • Finsupp.single i 1 := by
          intro h12; apply h2; ext j
          by_cases hj : j = i
          · subst hj; simp
          · have h0 : (β₁ + β₂) j = 0 := by rw [h12]; simp [Ne.symm hj]
            rw [Finsupp.add_apply, add_eq_zero] at h0
            simp [Ne.symm hj, h0.2]
        rw [dite_eq_right h12, dite_eq_right h2, map_zero, TensorProduct.tmul_zero]
    · have h12 : β₁ + β₂ ≠ ((β₁ + β₂) i) • Finsupp.single i 1 := by
        intro h12; apply h1; ext j
        by_cases hj : j = i
        · subst hj; simp
        · have h0 : (β₁ + β₂) j = 0 := by rw [h12]; simp [Ne.symm hj]
          rw [Finsupp.add_apply, add_eq_zero] at h0
          simp [Ne.symm hj, h0.1]
      rw [dite_eq_right h12, dite_eq_right h1, map_zero, TensorProduct.zero_tmul]

/-- Coefficient of `expX A k i c` along a multiple of `Finsupp.single i 1`. -/
theorem expX_coeff_of_eq (i : B) (c : k) {β : B →₀ ℕ}
    (h : β = (β i) • Finsupp.single i 1) :
    (expX A k i c).coeff β =
      (posKostantDegCast A h.symm).toLinearMap.baseChange k
        ((c ^ (β i)) ⊗ₜ[ℤ] posKostantEPow A i (β i)) :=
  dite_eq_left h

/-- Coefficient of `expX A k i c` at `m • Finsupp.single i 1` equals `c ^ m ⊗ₜ posKostantEPow m`. -/
theorem expX_coeff_nsmul_single (i : B) (c : k) (m : ℕ) :
    (expX A k i c).coeff (m • Finsupp.single i 1) =
      (c ^ m) ⊗ₜ[ℤ] posKostantEPow A i m := by
  have hm : m • Finsupp.single i 1 = ((m • Finsupp.single i 1) i) • Finsupp.single i 1 := by
    simp
  rw [expX_coeff_of_eq A k i c hm]
  have hm_eq : (m • Finsupp.single i 1) i = m := by simp
  have hcast : ∀ (n : ℕ) (hn : n = m) (h' : n • Finsupp.single i 1 = m • Finsupp.single i 1),
      (posKostantDegCast A h').toLinearMap.baseChange k
        ((c ^ n) ⊗ₜ[ℤ] posKostantEPow A i n) =
      (c ^ m) ⊗ₜ[ℤ] posKostantEPow A i m := by
    intro n hn h'; subst hn; simp
  exact hcast ((m • Finsupp.single i 1) i) hm_eq hm.symm

/-- Coefficient of `expX A k i c` vanishes outside multiples of `Finsupp.single i 1`. -/
theorem expX_coeff_eq_zero (i : B) (c : k) {β : B →₀ ℕ}
    (h : β ≠ (β i) • Finsupp.single i 1) :
    (expX A k i c).coeff β = 0 :=
  dite_eq_right h

/-- `expX A k i 0` equals the identity series `1`. -/
theorem expX_zero (i : B) : expX A k i 0 = 1 := by
  ext β
  by_cases h0 : β = 0
  · subst h0
    have hs : (0 : B →₀ ℕ) = ((0 : B →₀ ℕ) i) • Finsupp.single i 1 := by simp
    rw [expX_coeff_of_eq A k i 0 hs, one_coeff, dite_eq_left (rfl : (0 : B →₀ ℕ) = 0)]
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, LinearMap.baseChange_tmul,
      LinearEquiv.coe_toLinearMap]
    congr 1
    apply posKostantDegVal_injective A 0
    simp [posKostantDegVal_apply]
  · rw [one_coeff, dite_eq_right h0]
    by_cases h : β = (β i) • Finsupp.single i 1
    · have hne : β i ≠ 0 := fun hi ↦ h0 (by rw [h, hi, zero_smul])
      rw [expX_coeff_of_eq A k i 0 h, zero_pow hne, TensorProduct.zero_tmul, map_zero]
    · exact expX_coeff_eq_zero A k i 0 h

/-- Exponential addition law `expX (c₁ + c₂) = expX c₁ * expX c₂`. -/
theorem expX_add (i : B) (c₁ c₂ : k) :
    expX A k i (c₁ + c₂) = expX A k i c₁ * expX A k i c₂ := by
  classical
  ext γ
  rw [mul_coeff]
  by_cases hγ : γ = (γ i) • Finsupp.single i 1
  · let m := γ i
    have hsum_single : ∑ p ∈ Finset.antidiagonal γ,
        posKostantMulCast A k γ p ((expX A k i c₁).coeff p.1) ((expX A k i c₂).coeff p.2) =
      ∑ ab ∈ Finset.antidiagonal m,
        posKostantMulCast A k γ (ab.1 • Finsupp.single i 1, ab.2 • Finsupp.single i 1)
          ((expX A k i c₁).coeff (ab.1 • Finsupp.single i 1))
          ((expX A k i c₂).coeff (ab.2 • Finsupp.single i 1)) := by
      let f : ℕ × ℕ → (B →₀ ℕ) × (B →₀ ℕ) :=
        fun ab ↦ (ab.1 • Finsupp.single i 1, ab.2 • Finsupp.single i 1)
      have hsub : (Finset.antidiagonal m).image f ⊆ Finset.antidiagonal γ := by
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨ab, hn, hpair⟩ := hp
        rw [← hpair, Finset.mem_antidiagonal]
        change ab.1 • Finsupp.single i 1 + ab.2 • Finsupp.single i 1 = γ
        rw [← add_smul, Finset.mem_antidiagonal.mp hn]
        exact hγ.symm
      symm
      rw [← Finset.sum_image (f := fun p : (B →₀ ℕ) × (B →₀ ℕ) ↦
        posKostantMulCast A k γ p ((expX A k i c₁).coeff p.1) ((expX A k i c₂).coeff p.2))
        (g := f) (by
          rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
          have hfst := DFunLike.congr_fun (congrArg Prod.fst heq) i
          have hsnd := DFunLike.congr_fun (congrArg Prod.snd heq) i
          simp only [f, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
            at hfst hsnd
          exact Prod.ext hfst hsnd)]
      refine Finset.sum_subset hsub fun p hp hnot ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = (p.1 i) • Finsupp.single i 1
      · by_cases hp2 : p.2 = (p.2 i) • Finsupp.single i 1
        · exfalso; apply hnot
          rw [Finset.mem_image]
          refine ⟨(p.1 i, p.2 i), Finset.mem_antidiagonal.mpr ?_,
            Prod.ext hp1.symm hp2.symm⟩
          rw [← Finsupp.add_apply, hsum]
        · rw [expX_coeff_eq_zero A k i c₂ hp2, posKostantMulCast_zero_right]
      · rw [expX_coeff_eq_zero A k i c₁ hp1, posKostantMulCast_zero_left]
    rw [hsum_single]
    have hterm : ∀ ab ∈ Finset.antidiagonal m,
        posKostantMulCast A k γ (ab.1 • Finsupp.single i 1, ab.2 • Finsupp.single i 1)
          ((expX A k i c₁).coeff (ab.1 • Finsupp.single i 1))
          ((expX A k i c₂).coeff (ab.2 • Finsupp.single i 1)) =
          (posKostantDegCast A hγ.symm).toLinearMap.baseChange k
            (((m.choose ab.1 : k) * (c₁ ^ ab.1 * c₂ ^ ab.2)) ⊗ₜ[ℤ] posKostantEPow A i m) := by
      intro ab hab
      have hm_ab := Finset.mem_antidiagonal.mp hab
      have hcast_eq : ab.1 • Finsupp.single i 1 + ab.2 • Finsupp.single i 1 = γ := by
        rw [← add_smul, hm_ab]; exact hγ.symm
      rw [posKostantMulCast_of_eq A k hcast_eq, expX_coeff_nsmul_single,
        expX_coeff_nsmul_single, posKostantMulK_tmul]
      have hmul_epow : posKostantMulComponent A (ab.1 • Finsupp.single i 1)
          (ab.2 • Finsupp.single i 1) (posKostantEPow A i ab.1 ⊗ₜ[ℤ] posKostantEPow A i ab.2) =
          (m.choose ab.1 : ℤ) • posKostantDegCast A (by rw [← hm_ab, add_smul] :
              m • Finsupp.single i 1 = ab.1 • Finsupp.single i 1 + ab.2 • Finsupp.single i 1)
            (posKostantEPow A i m) := by
        apply posKostantDegVal_injective A (ab.1 • Finsupp.single i 1 + ab.2 • Finsupp.single i 1)
        rw [posKostantDegVal_apply, posKostantDegVal_apply, posKostantMulComponent_tmul,
          coe_posKostantEPow, coe_posKostantEPow, coe_zsmul_posKostantDeg, coe_posKostantDegCast,
          coe_posKostantEPow, Associative.mul_dividedPower, hm_ab]
        norm_cast
      rw [hmul_epow, ← TensorProduct.smul_tmul (R := ℤ), zsmul_eq_mul, Int.cast_natCast,
        LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
      have hcast_comp : (posKostantDegCast A hcast_eq)
          (posKostantDegCast A (by rw [← hm_ab, add_smul]) (posKostantEPow A i m)) =
          posKostantDegCast A hγ.symm (posKostantEPow A i m) := by
        apply posKostantDegVal_injective A γ; simp
      rw [hcast_comp, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    have hsum_tmul : ∑ x ∈ Finset.antidiagonal m,
          ((m.choose x.1 : k) * (c₁ ^ x.1 * c₂ ^ x.2)) ⊗ₜ[ℤ] posKostantEPow A i m =
        ((c₁ + c₂) ^ m) ⊗ₜ[ℤ] posKostantEPow A i m := by
      rw [← TensorProduct.sum_tmul]
      congr 1
      rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (m.choose a : k) * (c₁ ^ a * c₂ ^ b))]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsum_tmul, expX_coeff_of_eq A k i (c₁ + c₂) hγ]
  · refine (expX_coeff_eq_zero A k i (c₁ + c₂) hγ).trans ?_
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    by_cases h1 : p.1 = (p.1 i) • Finsupp.single i 1
    · by_cases h2 : p.2 = (p.2 i) • Finsupp.single i 1
      · exfalso; apply hγ
        rw [← Finset.mem_antidiagonal.mp hp, h1, h2, ← add_smul]
        ext j; by_cases hj : j = i <;> simp [hj]
      · rw [expX_coeff_eq_zero A k i c₂ h2, posKostantMulCast_zero_right]
    · rw [expX_coeff_eq_zero A k i c₁ h1, posKostantMulCast_zero_left]

@[simp]
theorem expX_neg (i : B) (c : k) : expX A k i (-c) = (expX A k i c)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← expX_add, neg_add_cancel, expX_zero]

end SimpleRootSubgroup

section RankOneLeviFactorization

private theorem posKostantComulComponent_epow_pred (i : B) (m : ℕ) :
    posKostantComulComponent A (m • Finsupp.single i 1) (1 • Finsupp.single i 1)
        ⟨(posKostantEPow A i (m + 1) : posKostantSubring A), by
          rw [← add_smul]; exact (posKostantEPow A i (m + 1)).2⟩ =
      posKostantEPow A i m ⊗ₜ[ℤ] posKostantEPow A i 1 :=
  posKostantComulComponent_epow A i m 1

private theorem coeff_nsmul_single_eq_zero_of_single_eq_zero
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    (u : PosKostantGroupLike A k) (i : B) (hu : u.coeff (Finsupp.single i 1) = 0)
    (m : ℕ) (hm : 0 < m) :
    u.coeff (m • Finsupp.single i 1) = 0 := by
  let φ : ∀ n : ℕ, (k ⊗[ℤ] posKostantDeg A (n • Finsupp.single i 1)) ≃ₗ[k] k := fun n ↦
    ((posKostantDegNsmulSingleEquiv A hdiag hoff hsymm i n).baseChange ℤ k _ _).trans
      (TensorProduct.AlgebraTensorModule.rid ℤ k k)
  have hφ_epow : ∀ n : ℕ, φ n ((1 : k) ⊗ₜ[ℤ] posKostantEPow A i n) = 1 := fun n ↦ by
    have h1 : posKostantDegNsmulSingleEquiv A hdiag hoff hsymm i n (posKostantEPow A i n) = 1 := by
      apply (posKostantDegNsmulSingleEquiv A hdiag hoff hsymm i n).symm.injective
      rw [LinearEquiv.symm_apply_apply, posKostantDegNsmulSingleEquiv_symm_apply, one_smul]
    simp only [φ, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, h1,
      TensorProduct.AlgebraTensorModule.rid_tmul, one_zsmul]
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [zero_add, one_smul]; exact hu
    · have ih_m := ih (Nat.pos_of_ne_zero hm0)
      have hadd : m • Finsupp.single i 1 + 1 • Finsupp.single i 1 =
          (m + 1) • Finsupp.single i 1 := (add_smul m 1 _).symm
      have hcom := u.comul_eq (m • Finsupp.single i 1) (1 • Finsupp.single i 1)
      rw [ih_m, TensorProduct.zero_tmul] at hcom
      let z := (posKostantDegCast A hadd.symm).toLinearMap.baseChange k
        (u.coeff ((m + 1) • Finsupp.single i 1))
      have hz_com :
          posKostantComulK A k (m • Finsupp.single i 1) (1 • Finsupp.single i 1) z = 0 := by
        dsimp only [z]
        rw [posKostantDegCast_baseChange_coeff A k hadd.symm u.coeff]
        exact hcom
      have hmap : ∀ w : k ⊗[ℤ] posKostantDeg A ((m + 1) • Finsupp.single i 1),
          (TensorProduct.lid k k).toLinearMap
            ((TensorProduct.map (φ m).toLinearMap (φ 1).toLinearMap)
              (posKostantComulK A k (m • Finsupp.single i 1) (1 • Finsupp.single i 1)
                ((posKostantDegCast A hadd.symm).toLinearMap.baseChange k w))) = φ (m + 1) w := by
        intro w
        induction w using TensorProduct.inductionOn with
        | add _ _ ha hb =>
          rw [map_add, map_add, map_add, map_add, ha, hb, (φ (m + 1)).map_add]
        | tmul c x =>
          obtain ⟨a, rfl⟩ := posKostantDeg_nsmul_single_mem_zspan A hdiag hoff hsymm i (m + 1) x
          rw [← TensorProduct.smul_tmul (R := ℤ), zsmul_eq_mul,
            show ((a : ℤ) : k) * c = (((a : ℤ) : k) * c) • (1 : k) from by simp [smul_eq_mul],
            ← TensorProduct.smul_tmul']
          rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
            LinearEquiv.map_smul]
          congr 1
          simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
          have hcast_epow : posKostantDegCast A hadd.symm (posKostantEPow A i (m + 1)) =
              ⟨(posKostantEPow A i (m + 1) : posKostantSubring A), by
                rw [← add_smul]; exact (posKostantEPow A i (m + 1)).2⟩ := by
            apply posKostantDegVal_injective A _; simp
          have hcom_1 : posKostantComulK A k (m • Finsupp.single i 1) (1 • Finsupp.single i 1)
              ((1 : k) ⊗ₜ[ℤ] (posKostantDegCast A hadd.symm) (posKostantEPow A i (m + 1))) =
              ((1 : k) ⊗ₜ[ℤ] posKostantEPow A i m) ⊗ₜ[k]
                ((1 : k) ⊗ₜ[ℤ] posKostantEPow A i 1) := by
            rw [hcast_epow, posKostantComulK_tmul, posKostantComulComponent_epow_pred,
              TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
          rw [hcom_1, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
            LinearEquiv.coe_toLinearMap, hφ_epow m, hφ_epow 1, hφ_epow (m + 1),
            TensorProduct.lid_tmul, smul_eq_mul, mul_one]
      have hφ0 : φ (m + 1) (u.coeff ((m + 1) • Finsupp.single i 1)) = 0 := by
        rw [← hmap (u.coeff ((m + 1) • Finsupp.single i 1))]
        have hz' : posKostantComulK A k (m • Finsupp.single i 1) (1 • Finsupp.single i 1) z = 0 :=
          hz_com
        change (TensorProduct.lid k k).toLinearMap
          ((TensorProduct.map (φ m).toLinearMap (φ 1).toLinearMap)
            (posKostantComulK A k (m • Finsupp.single i 1) (1 • Finsupp.single i 1) z)) = 0
        rw [hz']
        change (TensorProduct.lid k k).toLinearMap
          ((TensorProduct.map (φ m).toLinearMap (φ 1).toLinearMap) 0) = 0
        rw [LinearMap.map_zero, LinearMap.map_zero]
      exact (φ (m + 1)).injective (hφ0.trans (φ (m + 1)).map_zero.symm)

private noncomputable def splitCoord
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    (i : B) (β : B →₀ ℕ) (m : Finset.Iic (β i)) :
    posKostantDeg A β →ₗ[ℤ] posKostantExclDeg A i (β - m.1 • Finsupp.single i 1) :=
  (LinearMap.proj m).comp (posKostantDegSplitEquiv A hdiag hoff hsymm i β).toLinearMap

private noncomputable def splitIncl (i : B) (β : B →₀ ℕ) (m : Finset.Iic (β i)) :
    posKostantExclDeg A i (β - m.1 • Finsupp.single i 1) →ₗ[ℤ] posKostantDeg A β :=
  (posKostantDegSplitMap A i β).comp (LinearMap.single ℤ
    (fun r : Finset.Iic (β i) ↦ posKostantExclDeg A i (β - r.1 • Finsupp.single i 1)) m)

private theorem splitIncl_coe_val (i : B) (β : B →₀ ℕ) (s : Finset.Iic (β i))
    (x : posKostantExclDeg A i (β - s.1 • Finsupp.single i 1)) :
    ((splitIncl A i β s x : posKostantDeg A β) : SerreUEA A) =
      (x : SerreUEA A) * Associative.dividedPower s.1
        (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) := by
  change ((posKostantDegSplitMap A i β (LinearMap.single ℤ
    (fun r : Finset.Iic (β i) ↦ posKostantExclDeg A i (β - r.1 • Finsupp.single i 1)) s x) :
    posKostantDeg A β) : SerreUEA A) = _
  rw [coe_posKostantDegSplitMap, Finset.sum_eq_single s]
  · simp [LinearMap.single_apply]
  · intro m _ hm; simp [LinearMap.single_apply, hm]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private theorem split_decomp_K
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    (i : B) (β : B →₀ ℕ) (z : k ⊗[ℤ] posKostantDeg A β) :
    z = ∑ m : Finset.Iic (β i),
      (splitIncl A i β m).baseChange k ((splitCoord A hdiag hoff hsymm i β m).baseChange k z) := by
  have hdecompℤ : ∀ x : posKostantDeg A β,
      x = ∑ m : Finset.Iic (β i),
        splitIncl A i β m (splitCoord A hdiag hoff hsymm i β m x) := fun x ↦ by
    have h1 := (posKostantDegSplitEquiv A hdiag hoff hsymm i β).symm_apply_apply x
    rw [posKostantDegSplitEquiv_symm_apply] at h1
    conv_lhs => rw [← h1]
    have hpi : ∀ f : ∀ m : Finset.Iic (β i), posKostantExclDeg A i (β - m.1 • Finsupp.single i 1),
        f = ∑ m : Finset.Iic (β i), LinearMap.single ℤ
          (fun r : Finset.Iic (β i) ↦ posKostantExclDeg A i (β - r.1 • Finsupp.single i 1)) m
          (f m) := by
      intro f; ext r; simp [LinearMap.single_apply]
    conv_lhs => arg 2; rw [hpi (posKostantDegSplitEquiv A hdiag hoff hsymm i β x)]
    rw [map_sum]; rfl
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb =>
    conv_lhs => rw [ha, hb]
    simp_rw [map_add]
    exact (Finset.sum_add_distrib).symm
  | tmul c x =>
    simp only [LinearMap.baseChange_tmul]
    rw [← TensorProduct.tmul_sum]
    congr 1; exact hdecompℤ x

private theorem split_comul_term (i : B) (β : B →₀ ℕ) (r : ℕ)
    (hsub : (β - r • Finsupp.single i 1) + r • Finsupp.single i 1 = β)
    (s : Finset.Iic (β i)) (hs : s.1 ≤ r)
    (w : k ⊗[ℤ] posKostantExclDeg A i (β - s.1 • Finsupp.single i 1)) :
    posKostantComulK A k (β - r • Finsupp.single i 1) (r • Finsupp.single i 1)
        ((posKostantDegCast A hsub.symm).toLinearMap.baseChange k
          ((splitIncl A i β s).baseChange k w)) =
      if hs' : s.1 = r then
        ((posKostantExclDegIncl A i (β - r • Finsupp.single i 1)).baseChange k
          ((posKostantExclDegCast A (by rw [hs'])).toLinearMap.baseChange k w)) ⊗ₜ[k]
            ((1 : k) ⊗ₜ[ℤ] posKostantEPow A i r)
      else 0 := by
  induction w using TensorProduct.inductionOn with
  | add _ _ ha hb =>
    rw [map_add, map_add, map_add, ha, hb]
    split_ifs with hs'
    · rw [map_add, map_add, TensorProduct.add_tmul]
    · rw [add_zero]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
      posKostantComulK_tmul]
    have hcomℤ : posKostantComulComponent A (β - r • Finsupp.single i 1)
        (r • Finsupp.single i 1) (posKostantDegCast A hsub.symm (splitIncl A i β s x)) =
        if hs' : s.1 = r then
          (posKostantExclDegIncl A i (β - r • Finsupp.single i 1)
            (posKostantExclDegCast A (by rw [hs']) x)) ⊗ₜ[ℤ] posKostantEPow A i r
        else 0 := by
      apply posKostantDegTensorMap_injective A
      rw [posKostantDegTensorMap_comulComponent, coe_posKostantDegCast]
      rw [splitIncl_coe_val, comul_excl_mul_dividedPower_proj A i β r s.1 hs
        ((mem_posKostantExclSubring_iff A i).mp x.1.2).2
        ((mem_posKostantExclDeg_iff A i _ _).mp x.2)]
      split_ifs with hs'
      · rw [posKostantDegTensorMap_tmul, coe_posKostantExclDegIncl,
          coe_posKostantExclDegCast, coe_posKostantEPow]
      · simp
    rw [hcomℤ]
    split_ifs with hs'
    · rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
    · rw [TensorProduct.tmul_zero, ← LinearEquiv.coe_toLinearMap, LinearMap.map_zero]

private theorem split_coord_eq_zero_step
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    (u : PosKostantGroupLike A k) (i : B) (hu : u.coeff (Finsupp.single i 1) = 0)
    (β : B →₀ ℕ) (r : ℕ) (hr1 : 1 ≤ r) (hr_le : r ≤ β i)
    (habove : ∀ s : Finset.Iic (β i), r < s.1 →
      (splitCoord A hdiag hoff hsymm i β s).baseChange k (u.coeff β) = 0) :
    (splitCoord A hdiag hoff hsymm i β ⟨r, Finset.mem_Iic.mpr hr_le⟩).baseChange k (u.coeff β) =
      0 := by
  have hsub : (β - r • Finsupp.single i 1) + r • Finsupp.single i 1 = β := by
    ext j; by_cases hj : j = i
    · subst hj; simp [Nat.sub_add_cancel hr_le]
    · simp [hj]
  have hcom_L : posKostantComulK A k (β - r • Finsupp.single i 1) (r • Finsupp.single i 1)
      ((posKostantDegCast A hsub.symm).toLinearMap.baseChange k (u.coeff β)) = 0 := by
    rw [posKostantDegCast_baseChange_coeff A k hsub.symm u.coeff, u.comul_eq,
      coeff_nsmul_single_eq_zero_of_single_eq_zero A k hdiag hoff hsymm u i hu r hr1,
      TensorProduct.tmul_zero]
  have hcom_R : posKostantComulK A k (β - r • Finsupp.single i 1) (r • Finsupp.single i 1)
      ((posKostantDegCast A hsub.symm).toLinearMap.baseChange k (u.coeff β)) =
      ((posKostantExclDegIncl A i (β - r • Finsupp.single i 1)).baseChange k
        ((splitCoord A hdiag hoff hsymm i β ⟨r, Finset.mem_Iic.mpr hr_le⟩).baseChange k
          (u.coeff β))) ⊗ₜ[k]
        ((1 : k) ⊗ₜ[ℤ] posKostantEPow A i r) := by
    conv_lhs => rw [split_decomp_K A k hdiag hoff hsymm i β (u.coeff β)]
    rw [map_sum, map_sum, Finset.sum_eq_single ⟨r, Finset.mem_Iic.mpr hr_le⟩]
    · rw [split_comul_term A k i β r hsub ⟨r, Finset.mem_Iic.mpr hr_le⟩ le_rfl,
        dite_eq_left (rfl : r = r)]
      have hcast_id : ((posKostantExclDegCast A
          (by rfl : (β - r • Finsupp.single i 1) = _)).toLinearMap.baseChange k
          ((splitCoord A hdiag hoff hsymm i β ⟨r, Finset.mem_Iic.mpr hr_le⟩).baseChange k
            (u.coeff β))) =
          (splitCoord A hdiag hoff hsymm i β ⟨r, Finset.mem_Iic.mpr hr_le⟩).baseChange k
            (u.coeff β) := by
        rw [posKostantExclDegCast_refl, LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id,
          LinearMap.id_apply]
      rw [hcast_id]
    · intro s _ hne
      by_cases hs_le : s.1 ≤ r
      · have hs_ne : s.1 ≠ r := fun hh ↦ hne (Subtype.ext hh)
        rw [split_comul_term A k i β r hsub s hs_le, dite_eq_right hs_ne]
      · rw [habove s (lt_of_not_ge hs_le), map_zero, map_zero, map_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hcom_L] at hcom_R
  let φr : (k ⊗[ℤ] posKostantDeg A (r • Finsupp.single i 1)) ≃ₗ[k] k :=
    ((posKostantDegNsmulSingleEquiv A hdiag hoff hsymm i r).baseChange ℤ k _ _).trans
      (TensorProduct.AlgebraTensorModule.rid ℤ k k)
  have hφr : φr ((1 : k) ⊗ₜ[ℤ] posKostantEPow A i r) = 1 := by
    have h1 :
        posKostantDegNsmulSingleEquiv A hdiag hoff hsymm i r (posKostantEPow A i r) = 1 := by
      apply (posKostantDegNsmulSingleEquiv A hdiag hoff hsymm i r).symm.injective
      rw [LinearEquiv.symm_apply_apply, posKostantDegNsmulSingleEquiv_symm_apply, one_smul]
    simp only [φr, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, h1,
      TensorProduct.AlgebraTensorModule.rid_tmul, one_zsmul]
  have hrid := congrArg (fun t ↦ (TensorProduct.rid k _).toLinearMap
    (TensorProduct.map LinearMap.id φr.toLinearMap t)) hcom_R
  rw [LinearMap.map_zero, LinearMap.map_zero, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hφr, TensorProduct.rid_tmul,
    one_smul] at hrid
  exact posKostantExclDegIncl_baseChange_injective A hdiag hoff hsymm k i
    (β - r • Finsupp.single i 1) (hrid.symm.trans (map_zero _).symm)

/-- A group-like series `u` belongs to `posKostantExclSubgroup A k i` whenever its simple-root
coefficient `u.coeff (Finsupp.single i 1)` vanishes. -/
theorem isPosExcl_of_coeff_single_eq_zero
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    (u : PosKostantGroupLike A k) (i : B) (hu : u.coeff (Finsupp.single i 1) = 0) :
    u ∈ posKostantExclSubgroup A k i := by
  intro β
  have hy_zero : ∀ d r : ℕ, β i - r ≤ d → 1 ≤ r → (hr : r ≤ β i) →
      (splitCoord A hdiag hoff hsymm i β ⟨r, Finset.mem_Iic.mpr hr⟩).baseChange k (u.coeff β) =
        0 := by
    intro d
    induction d with
    | zero =>
      intro r hdr hr1 hr_le
      refine split_coord_eq_zero_step A k hdiag hoff hsymm u i hu β r hr1 hr_le fun s hlt ↦ ?_
      have := Finset.mem_Iic.mp s.2
      omega
    | succ d ih_d =>
      intro r hdr hr1 hr_le
      refine split_coord_eq_zero_step A k hdiag hoff hsymm u i hu β r hr1 hr_le fun s hlt ↦ ?_
      have hs_le := Finset.mem_Iic.mp s.2
      have h_eq := ih_d s.1 (by omega) (by omega) hs_le
      have hs_eta : (⟨s.1, Finset.mem_Iic.mpr hs_le⟩ : Finset.Iic (β i)) = s := by ext; rfl
      rwa [hs_eta] at h_eq
  have h0_eq : u.coeff β =
      (splitIncl A i β ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩).baseChange k
        ((splitCoord A hdiag hoff hsymm i β
          ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩).baseChange k (u.coeff β)) := by
    conv_lhs => rw [split_decomp_K A k hdiag hoff hsymm i β (u.coeff β)]
    rw [Finset.sum_eq_single ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩]
    · intro m _ hm
      have hm_pos : 1 ≤ m.1 := Nat.pos_of_ne_zero fun h0 ↦ hm (Subtype.ext h0)
      have hm_le := Finset.mem_Iic.mp m.2
      have hym := hy_zero (β i - m.1) m.1 le_rfl hm_pos hm_le
      have hm_eta : (⟨m.1, Finset.mem_Iic.mpr hm_le⟩ : Finset.Iic (β i)) = m := by ext; rfl
      rw [hm_eta] at hym
      rw [hym, map_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hincl : splitIncl A i β ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩ =
      (posKostantExclDegIncl A i β).comp
        (posKostantExclDegCast A (by simp : β - 0 • Finsupp.single i 1 = β)).toLinearMap := by
    apply LinearMap.ext; intro x
    apply posKostantDegVal_injective A β
    rw [posKostantDegVal_apply, posKostantDegVal_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, coe_posKostantExclDegIncl, coe_posKostantExclDegCast,
      splitIncl_coe_val, Associative.dividedPower_zero, mul_one]
  rw [h0_eq, hincl, LinearMap.baseChange_comp]
  exact ⟨_, rfl⟩

/-- Characteristic-independent rank-one Levi factorization `g = u * expX A k i c` with
`u ∈ posKostantExclSubgroup A k i`. -/
theorem exists_excl_mul_expX
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    (g : PosKostantGroupLike A k) (i : B) :
    ∃ (c : k) (u : PosKostantGroupLike A k),
      u ∈ posKostantExclSubgroup A k i ∧ g = u * expX A k i c := by
  let φ : (k ⊗[ℤ] posKostantDeg A (1 • Finsupp.single i 1)) ≃ₗ[k] k :=
    ((posKostantDegNsmulSingleEquiv A hdiag hoff hsymm i 1).baseChange ℤ k _ _).trans
      (TensorProduct.AlgebraTensorModule.rid ℤ k k)
  let c : k := φ ((posKostantDegCast A (one_smul ℕ _).symm).toLinearMap.baseChange k
    (g.coeff (Finsupp.single i 1)))
  have hφ_symm : ∀ a : k, φ.symm a = a ⊗ₜ[ℤ] posKostantEPow A i 1 := fun a ↦ by
    apply φ.injective
    rw [LinearEquiv.apply_symm_apply]
    have h1 : posKostantDegNsmulSingleEquiv A hdiag hoff hsymm i 1 (posKostantEPow A i 1) = 1 := by
      apply (posKostantDegNsmulSingleEquiv A hdiag hoff hsymm i 1).symm.injective
      rw [LinearEquiv.symm_apply_apply, posKostantDegNsmulSingleEquiv_symm_apply]
      simp
    simp only [φ, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, h1,
      TensorProduct.AlgebraTensorModule.rid_tmul, one_zsmul]
  have hg1 : g.coeff (Finsupp.single i 1) =
      (posKostantDegCast A (one_smul ℕ (Finsupp.single i 1))).toLinearMap.baseChange k
        (c ⊗ₜ[ℤ] posKostantEPow A i 1) := by
    have hc_val : φ ((posKostantDegCast A
        (one_smul ℕ (Finsupp.single i 1)).symm).toLinearMap.baseChange k
        (g.coeff (Finsupp.single i 1))) = c := rfl
    have h : ((posKostantDegCast A
        (one_smul ℕ (Finsupp.single i 1)).symm).toLinearMap.baseChange k
        (g.coeff (Finsupp.single i 1))) = c ⊗ₜ[ℤ] posKostantEPow A i 1 := by
      rw [← hφ_symm c, ← hc_val, LinearEquiv.symm_apply_apply]
    have hcomp := congrArg
      ((posKostantDegCast A (one_smul ℕ (Finsupp.single i 1))).toLinearMap.baseChange k) h
    simpa [posKostantDegCast_baseChange_comp] using hcomp
  refine ⟨c, g * expX A k i (-c), ?_, ?_⟩
  · apply isPosExcl_of_coeff_single_eq_zero A k hdiag hoff hsymm _ i
    rw [mul_coeff]
    have hanti : Finset.antidiagonal (Finsupp.single i 1) =
        {(0, Finsupp.single i 1), (Finsupp.single i 1, 0)} := by
      ext ⟨a, b⟩
      rw [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        have hi := DFunLike.congr_fun h i
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
        rcases (by omega : a i = 0 ∧ b i = 1 ∨ a i = 1 ∧ b i = 0) with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
        · left
          refine Prod.ext (Finsupp.ext fun j ↦ ?_) (Finsupp.ext fun j ↦ ?_)
          · by_cases hj : j = i
            · subst hj; simp [ha0]
            · have h0 := DFunLike.congr_fun h j
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_eq_zero] at h0
              exact h0.1
          · by_cases hj : j = i
            · subst hj; simp [hb1]
            · have h0 := DFunLike.congr_fun h j
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_eq_zero] at h0
              rw [h0.2, Finsupp.single_eq_of_ne hj]
        · right
          refine Prod.ext (Finsupp.ext fun j ↦ ?_) (Finsupp.ext fun j ↦ ?_)
          · by_cases hj : j = i
            · subst hj; simp [ha1]
            · have h0 := DFunLike.congr_fun h j
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_eq_zero] at h0
              rw [h0.1, Finsupp.single_eq_of_ne hj]
          · by_cases hj : j = i
            · subst hj; simp [hb0]
            · have h0 := DFunLike.congr_fun h j
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_eq_zero] at h0
              exact h0.2
      · rintro (h | h) <;> rw [h] <;> simp
    have hexp1 : (expX A k i (-c)).coeff (Finsupp.single i 1) =
        (posKostantDegCast A (one_smul ℕ (Finsupp.single i 1))).toLinearMap.baseChange k
          ((-c) ⊗ₜ[ℤ] posKostantEPow A i 1) := by
      have h1 : Finsupp.single i 1 = ((Finsupp.single i 1 : B →₀ ℕ) i) • Finsupp.single i 1 := by
        simp
      rw [expX_coeff_of_eq A k i (-c) h1]
      have hi1 : (Finsupp.single i 1 : B →₀ ℕ) i = 1 := Finsupp.single_eq_same
      have hcast : ∀ (n : ℕ) (hn : n = 1) (h' : n • Finsupp.single i 1 = Finsupp.single i 1),
          (posKostantDegCast A h').toLinearMap.baseChange k
            (((-c) ^ n) ⊗ₜ[ℤ] posKostantEPow A i n) =
          (posKostantDegCast A (one_smul ℕ (Finsupp.single i 1))).toLinearMap.baseChange k
            ((-c) ⊗ₜ[ℤ] posKostantEPow A i 1) := by
        intro n hn h'; subst hn; simp
      exact hcast ((Finsupp.single i 1 : B →₀ ℕ) i) hi1 h1.symm
    rw [hanti, Finset.sum_pair (by
      intro h; exact Finsupp.single_ne_zero.mpr one_ne_zero (congrArg Prod.fst h).symm)]
    rw [posKostantMulCast_of_eq A k (zero_add _), posKostantMulCast_of_eq A k (add_zero _),
      g.coeff_zero, (expX A k i (-c)).coeff_zero, hexp1,
      hg1, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
      LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
      posKostantMulK_tmul, posKostantMulK_tmul, one_mul, mul_one,
      LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
      LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
    have hmul1 : posKostantDegCast A (zero_add (Finsupp.single i 1))
        (posKostantMulComponent A 0 (Finsupp.single i 1)
          (posKostantDegOne A ⊗ₜ[ℤ] posKostantDegCast A (one_smul ℕ _) (posKostantEPow A i 1))) =
        posKostantDegCast A (one_smul ℕ _) (posKostantEPow A i 1) := by
      apply posKostantDegVal_injective A (Finsupp.single i 1); simp
    have hmul2 : posKostantDegCast A (add_zero (Finsupp.single i 1))
        (posKostantMulComponent A (Finsupp.single i 1) 0
          (posKostantDegCast A (one_smul ℕ _) (posKostantEPow A i 1) ⊗ₜ[ℤ] posKostantDegOne A)) =
        posKostantDegCast A (one_smul ℕ _) (posKostantEPow A i 1) := by
      apply posKostantDegVal_injective A (Finsupp.single i 1); simp
    rw [hmul1, hmul2, ← TensorProduct.add_tmul, neg_add_cancel, TensorProduct.zero_tmul]
  · rw [mul_assoc, ← expX_add, neg_add_cancel, expX_zero, mul_one]

/-- Characteristic-independent rank-one Levi factorization `g = expX A k i c * u` with
`u ∈ posKostantExclSubgroup A k i`. -/
theorem exists_expX_mul_excl
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    (g : PosKostantGroupLike A k) (i : B) :
    ∃ (c : k) (u : PosKostantGroupLike A k),
      u ∈ posKostantExclSubgroup A k i ∧ g = expX A k i c * u := by
  obtain ⟨c, v, hv, hinv⟩ := exists_excl_mul_expX A k hdiag hoff hsymm g⁻¹ i
  refine ⟨-c, v⁻¹, (posKostantExclSubgroup A k i).inv_mem hv, ?_⟩
  have hg := congrArg Inv.inv hinv
  rw [inv_inv, mul_inv_rev, ← expX_neg] at hg
  exact hg

end RankOneLeviFactorization

end PosKostantGroupLike

end AlgebraicGeometry.Parahoric
