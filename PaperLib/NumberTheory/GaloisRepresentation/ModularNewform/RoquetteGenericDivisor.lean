/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteGenericTower

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Normalized Generic Divisors, `q`-Invariant, and Avoidance Lemmas

Over an algebraically closed field `Ω`, function fields `M / Ω` and `F / Ω` of genus `g = g(F)`,
and the generic constant-field extension `K = (genericStage hF g).K`, this module establishes:

1. Constant-field degree invariance `algFinrank (doubleMapRight (M := K) f) = algFinrank f`
   and base-change invariance of `rosatiTrace` on graphs `Γ_f^T ∘ Γ_h`.
2. Support duality between `specDiv P D` and `specDiv Q (transposeDiv D)` for effective divisors.
3. The unique effective normalized representative `normCorrDiv` with `specDiv P₀_g A_ψ = B_gen` and
   its quadratic invariant `qInvariant ψ = deg (transposeDiv A_ψ) ≥ 0` (`qInvariant ψ = 0 ↔ ψ = 0`).
4. The four transcendence-avoidance properties for `D_P = specDiv P A_ψ` when `ψ` is a `ℤ`-linear
   combination of base-changed graphs.

## References

* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Hermann, 1948.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators TensorProduct

universe u

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

section GenericDivisor

variable {Ω M F K : Type u} [Field Ω] [IsAlgClosed Ω]
  [Field M] [Algebra Ω M] [Field F] [Algebra Ω F]
  [Field K] [IsAlgClosed K] [Algebra Ω K]

/-! ### 1. Support Duality Between `specDiv` and `transposeDiv` -/

private theorem specDiv_ofPoint_nonConst_coeff_eq_zero_iff {M₀ F₀ : Type u}
    [Field M₀] [Algebra Ω M₀] [Field F₀] [Algebra Ω F₀]
    (hM₀ : IsFunctionField Ω M₀) (hF₀ : IsFunctionField Ω F₀) [IsDomain (M₀ ⊗[Ω] F₀)]
    (v : NonConstPlace Ω M₀ F₀) (P : Place Ω M₀) (Q : Place Ω F₀) :
    (specDiv hM₀ hF₀ P (WeilDivisor.ofPoint v.1)).coeff Q = 0 ↔
      ∀ w : Place Ω (PrimeCorrField v),
        placeRestrictAlgHom hM₀ (PrimeCorrField.isFunctionField v hM₀ hF₀)
          (PrimeCorrField.leftHom v) w = P →
        placeRestrictAlgHom hF₀ (PrimeCorrField.isFunctionField v hM₀ hF₀)
          (PrimeCorrField.rightHom v) w ≠ Q := by
  classical
  let hEv := PrimeCorrField.isFunctionField v hM₀ hF₀
  rw [specDiv_ofPoint_nonConst, specDivPrime_def, spanDivisorHom_apply]
  let _ := (PrimeCorrField.rightHom v).toRingHom.toAlgebra
  have _ : IsScalarTower Ω F₀ (PrimeCorrField v) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.rightHom v).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF₀ hEv (PrimeCorrField.rightHom v)
  let D := algConormDiv hM₀ hEv (PrimeCorrField.leftHom v) (WeilDivisor.ofPoint P)
  change (Divisor.norm F₀ D).coeff Q = 0 ↔ _
  rw [Divisor.coeff_norm]
  have hnn : ∀ w ∈ D.support.filter (fun w ↦ Place.restrict Ω F₀ w = Q),
      0 ≤ (Place.relativeDegree Ω F₀ w : ℤ) * D.coeff w := fun w _ ↦
    mul_nonneg (Nat.cast_nonneg _)
      (algConormDiv_nonneg hM₀ hEv (PrimeCorrField.leftHom v) (WeilDivisor.ofPoint_nonneg P) w)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  have hD_pos : ∀ w : Place Ω (PrimeCorrField v),
      placeRestrictAlgHom hM₀ hEv (PrimeCorrField.leftHom v) w = P → D.coeff w ≠ 0 := fun w hL ↦ by
    let _ := (PrimeCorrField.leftHom v).toRingHom.toAlgebra
    have _ : IsScalarTower Ω M₀ (PrimeCorrField v) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.leftHom v).commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hM₀ hEv (PrimeCorrField.leftHom v)
    change (Divisor.conorm Ω (PrimeCorrField v) (WeilDivisor.ofPoint P)).coeff w ≠ 0
    rw [Divisor.coeff_conorm, show w.restrict Ω M₀ = P from hL,
      WeilDivisor.coeff_ofPoint_self, mul_one]
    exact fun h0 ↦ (Place.ramificationIdx_pos M₀ w).ne' (Int.ofNat_eq_zero.mp h0)
  constructor
  · intro hall w hL hR
    have hmem : w ∈ D.support.filter (fun w ↦ Place.restrict Ω F₀ w = Q) :=
      Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (hD_pos w hL), hR⟩
    have h0 := hall w hmem
    rw [relativeDegree_eq_one_of_isAlgClosed hF₀ hEv w, Nat.cast_one, one_mul] at h0
    exact hD_pos w hL h0
  · intro hall w hw
    have hR : placeRestrictAlgHom hF₀ hEv (PrimeCorrField.rightHom v) w = Q :=
      (Finset.mem_filter.mp hw).2
    have hLne : placeRestrictAlgHom hM₀ hEv (PrimeCorrField.leftHom v) w ≠ P :=
      fun hL ↦ hall w hL hR
    let _ := (PrimeCorrField.leftHom v).toRingHom.toAlgebra
    have _ : IsScalarTower Ω M₀ (PrimeCorrField v) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.leftHom v).commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hM₀ hEv (PrimeCorrField.leftHom v)
    change _ * (Divisor.conorm Ω (PrimeCorrField v) (WeilDivisor.ofPoint P)).coeff w = 0
    rw [Divisor.coeff_conorm,
      WeilDivisor.coeff_ofPoint_of_ne (show Place.restrict Ω M₀ w ≠ P from hLne),
      mul_zero, mul_zero]

/-- For an effective divisor `D` with `D.coeff (constPlace Q) = 0`, `P` lies in the support of
`specDiv Q (transposeDiv D)` iff `Q` lies in the support of `specDiv P D`. -/
theorem specDiv_transposeDiv_coeff_eq_zero_iff (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    {D : Divisor M (DoubleField Ω M F)} (hD : 0 ≤ D) (P : Place Ω M) (Q : Place Ω F)
    (hDQ : D.coeff (constPlace M hF Q) = 0) :
    (specDiv hF hM Q (transposeDiv hM hF D)).coeff P = 0 ↔
      (specDiv hM hF P D).coeff Q = 0 := by
  classical
  have hsingle : ∀ v : NonConstPlace Ω M F,
      (specDiv hF hM Q (WeilDivisor.ofPoint (swapNonConstPlace hM hF v).1)).coeff P = 0 ↔
        (specDiv hM hF P (WeilDivisor.ofPoint v.1)).coeff Q = 0 := fun v ↦ by
    let u := swapNonConstPlace hM hF v
    let hEv := PrimeCorrField.isFunctionField v hM hF
    let hEu := PrimeCorrField.isFunctionField u hF hM
    let e : PrimeCorrField v ≃ₐ[Ω] PrimeCorrField u := swapPrimeCorrField hM hF v
    rw [specDiv_ofPoint_nonConst_coeff_eq_zero_iff hF hM u Q P,
      specDiv_ofPoint_nonConst_coeff_eq_zero_iff hM hF v P Q]
    have hL_map : ∀ w : Place Ω (PrimeCorrField v),
        placeRestrictAlgHom hM hEu (PrimeCorrField.rightHom u) (Place.mapEquiv e w) =
          placeRestrictAlgHom hM hEv (PrimeCorrField.leftHom v) w := fun w ↦ by
      have hcomp : PrimeCorrField.rightHom u = e.toAlgHom.comp (PrimeCorrField.leftHom v) :=
        AlgHom.ext fun m ↦ (swapPrimeCorrField_leftHom hM hF v m).symm
      rw [hcomp, placeRestrictAlgHom_comp hM hEv hEu (PrimeCorrField.leftHom v) e.toAlgHom]
      congr 1
      let _ := e.toAlgHom.toRingHom.toAlgebra
      have _ : IsScalarTower Ω (PrimeCorrField v) (PrimeCorrField u) :=
        IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
      have _ := finiteDimensional_of_isFunctionField hEv hEu e.toAlgHom
      refine Place.eq_of_integers_le fun y hy ↦ ?_
      have h1 := (Place.mem_integers_restrict_iff (k := Ω) (F := PrimeCorrField v)
        (Place.mapEquiv e w) y).mp hy
      change e y ∈ (Place.mapEquiv e w).integers at h1
      rw [Place.mem_integers_iff, Place.mapEquiv_apply, Place.valuation_map,
        AlgEquiv.symm_apply_apply] at h1
      exact w.mem_integers_iff.mpr h1
    have hR_map : ∀ w : Place Ω (PrimeCorrField v),
        placeRestrictAlgHom hF hEu (PrimeCorrField.leftHom u) (Place.mapEquiv e w) =
          placeRestrictAlgHom hF hEv (PrimeCorrField.rightHom v) w := fun w ↦ by
      have hcomp : PrimeCorrField.leftHom u = e.toAlgHom.comp (PrimeCorrField.rightHom v) :=
        AlgHom.ext fun x ↦ (swapPrimeCorrField_rightHom hM hF v x).symm
      rw [hcomp, placeRestrictAlgHom_comp hF hEv hEu (PrimeCorrField.rightHom v) e.toAlgHom]
      congr 1
      let _ := e.toAlgHom.toRingHom.toAlgebra
      have _ : IsScalarTower Ω (PrimeCorrField v) (PrimeCorrField u) :=
        IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
      have _ := finiteDimensional_of_isFunctionField hEv hEu e.toAlgHom
      refine Place.eq_of_integers_le fun y hy ↦ ?_
      have h1 := (Place.mem_integers_restrict_iff (k := Ω) (F := PrimeCorrField v)
        (Place.mapEquiv e w) y).mp hy
      change e y ∈ (Place.mapEquiv e w).integers at h1
      rw [Place.mem_integers_iff, Place.mapEquiv_apply, Place.valuation_map,
        AlgEquiv.symm_apply_apply] at h1
      exact w.mem_integers_iff.mpr h1
    constructor
    · intro hall w hL hR
      exact hall (Place.mapEquiv e w) ((hR_map w).trans hR) ((hL_map w).trans hL)
    · intro hall w' hL hR
      let w := (Place.mapEquiv e).symm w'
      have hw' : Place.mapEquiv e w = w' := (Place.mapEquiv e).apply_symm_apply w'
      exact hall w ((hL_map w).symm.trans (hw'.symm ▸ hR)) ((hR_map w).symm.trans (hw'.symm ▸ hL))
  -- Reduce general effective `D` to a sum over `D.support`.
  conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D]
  conv_rhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D]
  rw [map_sum, map_sum, map_sum, weilDivisor_coeff_finset_sum, weilDivisor_coeff_finset_sum]
  have hnn_L : ∀ v ∈ D.support, 0 ≤ (specDiv hF hM Q (transposeDiv hM hF
      (D.coeff v • WeilDivisor.ofPoint v))).coeff P := fun v _ ↦ by
    rw [map_zsmul, map_zsmul, WeilDivisor.coeff_zsmul]
    exact mul_nonneg (hD v) (specDiv_nonneg hF hM Q
      (transposeDiv_nonneg hM hF (WeilDivisor.ofPoint_nonneg v)) P)
  have hnn_R : ∀ v ∈ D.support, 0 ≤ (specDiv hM hF P
      (D.coeff v • WeilDivisor.ofPoint v)).coeff Q := fun v _ ↦ by
    rw [map_zsmul, WeilDivisor.coeff_zsmul]
    exact mul_nonneg (hD v) (specDiv_nonneg hM hF P (WeilDivisor.ofPoint_nonneg v) Q)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn_L, Finset.sum_eq_zero_iff_of_nonneg hnn_R]
  refine forall₂_congr fun v hv ↦ ?_
  have hDv_ne : D.coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
  rw [map_zsmul, map_zsmul, map_zsmul, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul,
    mul_eq_zero, mul_eq_zero, or_iff_right hDv_ne, or_iff_right hDv_ne]
  by_cases hvc : v ∈ Set.range (constPlace M hF)
  · rcases hvc with ⟨Q', rfl⟩
    have hQ'ne : Q' ≠ Q := fun heq ↦ hDv_ne (heq ▸ hDQ)
    rw [← constConorm_ofPoint, transposeDiv_constConorm, map_zero, WeilDivisor.coeff_zero,
      specDiv_constConorm, WeilDivisor.coeff_ofPoint_of_ne hQ'ne.symm]
  · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hvc⟩
    change (specDiv hF hM Q (transposeDiv hM hF (WeilDivisor.ofPoint vnc.1))).coeff P = 0 ↔
      (specDiv hM hF P (WeilDivisor.ofPoint vnc.1)).coeff Q = 0
    rw [transposeDiv_ofPoint_nonConst]
    exact hsingle vnc

/-! ### 2. Normalized Effective Representative `normCorrDiv` and `qInvariant` -/

private theorem eq_principal_add_constConorm_of_mkDivCorr_eq_zero {K₀ M₀ F₀ : Type u}
    [Field K₀] [IsAlgClosed K₀] [Field M₀] [Algebra K₀ M₀] [Field F₀] [Algebra K₀ F₀]
    (hM₀ : IsFunctionField K₀ M₀) (hF₀ : IsFunctionField K₀ F₀) [IsDomain (M₀ ⊗[K₀] F₀)]
    {D : Divisor M₀ (DoubleField K₀ M₀ F₀)} (h0 : mkDivCorr hM₀ hF₀ D = 0) :
    ∃ (u : (DoubleField K₀ M₀ F₀)ˣ) (C : Divisor K₀ F₀),
      D = Divisor.principal (isFunctionField_doubleField (K := M₀) hF₀) u +
        constConorm M₀ hF₀ C := by
  rw [mkDivCorr_eq_zero_iff] at h0
  exact (mem_trivialDivSubgroup_iff hM₀ hF₀ D).mp h0

private theorem specDiv_principal_of_unit {K₀ M₀ F₀ : Type u}
    [Field K₀] [IsAlgClosed K₀] [Field M₀] [Algebra K₀ M₀] [Field F₀] [Algebra K₀ F₀]
    (hM₀ : IsFunctionField K₀ M₀) (hF₀ : IsFunctionField K₀ F₀)
    [IsDomain (M₀ ⊗[K₀] F₀)] [IsDomain (F₀ ⊗[K₀] M₀)]
    (P : Place K₀ M₀) (u : (DoubleField K₀ M₀ F₀)ˣ) :
    ∃ (u₁ : (DoubleField K₀ M₀ F₀)ˣ)
      (hr_ne : reduceAtP hM₀ P u₁.1 ≠ 0),
      Divisor.principal (isFunctionField_doubleField (K := M₀) hF₀) u₁ =
        Divisor.principal (isFunctionField_doubleField (K := M₀) hF₀) u ∧
      specDiv hM₀ hF₀ P (Divisor.principal (isFunctionField_doubleField (K := M₀) hF₀) u) =
        Divisor.principal hF₀ (Units.mk0 (reduceAtP hM₀ P u₁.1) hr_ne) := by
  let hE := isFunctionField_doubleField (K := M₀) hF₀
  obtain ⟨π, hπ_ne, hπ_ord⟩ := P.exists_ne_zero_ord_eq 1
  let m : ℤ := (constPlace F₀ hM₀ P).ord (swapDF K₀ M₀ F₀ u.1)
  let u₁ : (DoubleField K₀ M₀ F₀)ˣ :=
    Units.mk0 (includeLeftDF K₀ M₀ F₀ (π ^ (-m)) * u.1)
      (mul_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hπ_ne)) u.ne_zero)
  have hu₁_div : Divisor.principal hE u₁ = Divisor.principal hE u := by
    refine WeilDivisor.ext fun v ↦ ?_
    rw [Divisor.coeff_principal, Divisor.coeff_principal, Units.val_mk0, v.ord_mul
      ((map_ne_zero _).mpr (zpow_ne_zero _ hπ_ne)) u.ne_zero, includeLeftDF_apply,
      v.ord_algebraMap (π ^ (-m)), zero_add]
  have hu₁_ord : (constPlace F₀ hM₀ P).ord (swapDF K₀ M₀ F₀ u₁.1) = 0 := by
    rw [Units.val_mk0, map_mul, swapDF_includeLeft,
      (constPlace F₀ hM₀ P).ord_mul
        ((map_ne_zero _).mpr (zpow_ne_zero _ hπ_ne)) ((map_ne_zero _).mpr u.ne_zero),
      constPlace_ord_includeRight, P.ord_zpow π (-m), hπ_ord]
    dsimp only [m]; ring
  have hu₁_int : swapDF K₀ M₀ F₀ u₁.1 ∈ (constPlace F₀ hM₀ P).integers :=
    (constPlace F₀ hM₀ P).mem_integers_iff_ord_nonneg.mpr hu₁_ord.ge
  have hr_ne : reduceAtP hM₀ P u₁.1 ≠ 0 :=
    (reduceAtP_ne_zero_iff hM₀ P hu₁_int u₁.ne_zero).mpr hu₁_ord
  refine ⟨u₁, hr_ne, hu₁_div, ?_⟩
  rw [← hu₁_div]
  have hsp := specDiv_principal hM₀ hF₀ P u₁.1 u₁.ne_zero hu₁_int hr_ne
  rwa [show Units.mk0 u₁.1 u₁.ne_zero = u₁ from Units.ext rfl] at hsp

private theorem exists_unique_normCorrDiv_aux {K₀ M₀ F₀ : Type u}
    [Field K₀] [IsAlgClosed K₀] [Field M₀] [Algebra K₀ M₀] [Field F₀] [Algebra K₀ F₀]
    (hM₀ : IsFunctionField K₀ M₀) (hF₀ : IsFunctionField K₀ F₀)
    [IsDomain (M₀ ⊗[K₀] F₀)] [IsDomain (F₀ ⊗[K₀] M₀)]
    (P₀ : Place K₀ M₀) (B : Divisor K₀ F₀)
    (hB_nn : 0 ≤ B) (hB_deg : Divisor.degree B = genus K₀ F₀) (hB_dim : B.dim = 1)
    (ψ : DivCorrHom hM₀ hF₀) :
    ∃! A : Divisor M₀ (DoubleField K₀ M₀ F₀),
      0 ≤ A ∧ mkDivCorr hM₀ hF₀ A = ψ ∧ specDiv hM₀ hF₀ P₀ A = B := by
  let hE := isFunctionField_doubleField (K := M₀) hF₀
  obtain ⟨D, rfl⟩ := mkDivCorr_surjective hM₀ hF₀ ψ
  let D₀ := D - constConorm M₀ hF₀ (specDiv hM₀ hF₀ P₀ D) + constConorm M₀ hF₀ B
  have hmkD₀ : mkDivCorr hM₀ hF₀ D₀ = mkDivCorr hM₀ hF₀ D := by
    simp only [D₀, map_add, map_sub, mkDivCorr_constConorm, sub_zero, add_zero]
  have hspecD₀ : specDiv hM₀ hF₀ P₀ D₀ = B := by
    simp only [D₀, map_add, map_sub, specDiv_constConorm, sub_self, zero_add]
  have hdegD₀ : Divisor.degree D₀ = genus K₀ F₀ := by
    rw [← degree_specDiv hM₀ hF₀ P₀ D₀, hspecD₀, hB_deg]
  have hdimD₀_ge : 1 ≤ D₀.dim := by
    obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hE (isIntegrallyClosedIn_doubleField hF₀)
    have hRR := Divisor.isRiemannRochDivisor_iff.mp hW D₀
    rw [genus_doubleField hF₀, hdegD₀] at hRR
    omega
  have hdimD₀_le : D₀.dim ≤ 1 := by
    have h1 := dim_le_dim_specDiv hM₀ hF₀ P₀ D₀
    rwa [hspecD₀, hB_dim] at h1
  have hdim_eq : D₀.dim = (specDiv hM₀ hF₀ P₀ D₀).dim := by
    rw [hspecD₀, hB_dim]; omega
  have h1_mem : (1 : F₀) ∈ riemannRochSpace (specDiv hM₀ hF₀ P₀ D₀) := by
    rw [hspecD₀, mem_riemannRochSpace_iff]
    intro v; rw [map_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
    exact WeilDivisor.coeff_nonneg hB_nn v
  obtain ⟨z, hz_mem, hz_ne, hz_int, _, hz_red⟩ :=
    exists_reduceAtP_eq_of_dim_eq hM₀ hF₀ P₀ D₀ hdim_eq h1_mem one_ne_zero
  let A := Divisor.principal hE (Units.mk0 z hz_ne) + D₀
  have hA_nonneg : 0 ≤ A := fun v ↦ by
    change 0 ≤ (Divisor.principal hE (Units.mk0 z hz_ne) + D₀).coeff v
    rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
    have h1 := mem_riemannRochSpace_iff.mp hz_mem v
    rw [v.valuation_eq_exp_neg_ord hz_ne, WithZero.exp_le_exp] at h1
    omega
  have hA_mk : mkDivCorr hM₀ hF₀ A = mkDivCorr hM₀ hF₀ D := by
    rw [show A = Divisor.principal hE (Units.mk0 z hz_ne) + D₀ from rfl, map_add,
      mkDivCorr_principal, zero_add, hmkD₀]
  have hA_spec : specDiv hM₀ hF₀ P₀ A = B := by
    rw [show A = Divisor.principal hE (Units.mk0 z hz_ne) + D₀ from rfl, map_add,
      specDiv_principal hM₀ hF₀ P₀ z hz_ne hz_int (by rw [hz_red]; exact one_ne_zero), hspecD₀]
    have h1 : Divisor.principal hF₀ (Units.mk0 (reduceAtP hM₀ P₀ z)
        (by rw [hz_red]; exact one_ne_zero)) = 0 := by
      refine WeilDivisor.ext fun v ↦ ?_
      rw [Divisor.coeff_principal, Units.val_mk0, hz_red, v.ord_one, WeilDivisor.coeff_zero]
    rw [h1, zero_add]
  refine ⟨A, ⟨hA_nonneg, hA_mk, hA_spec⟩, fun A' ⟨hA'_nonneg, hA'_mk, hA'_spec⟩ ↦ ?_⟩
  have hdiff_zero : mkDivCorr hM₀ hF₀ (A' - A) = 0 := by rw [map_sub, hA'_mk, hA_mk, sub_self]
  obtain ⟨u, C, huC⟩ := eq_principal_add_constConorm_of_mkDivCorr_eq_zero hM₀ hF₀ hdiff_zero
  obtain ⟨u₁, hr_ne, hu₁_div, hsp_u⟩ := specDiv_principal_of_unit hM₀ hF₀ P₀ u
  have hsp_diff : specDiv hM₀ hF₀ P₀ (A' - A) = 0 := by rw [map_sub, hA'_spec, hA_spec, sub_self]
  rw [huC, map_add, hsp_u, specDiv_constConorm] at hsp_diff
  have hC : C = -Divisor.principal hF₀ (Units.mk0 (reduceAtP hM₀ P₀ u₁.1) hr_ne) := by
    rw [eq_neg_of_add_eq_zero_right hsp_diff]
  let w : (DoubleField K₀ M₀ F₀)ˣ :=
    u₁ * (Units.map (includeRightDF K₀ M₀ F₀).toRingHom.toMonoidHom
      (Units.mk0 (reduceAtP hM₀ P₀ u₁.1) hr_ne))⁻¹
  have hA'_eq : A' = A + Divisor.principal hE w := by
    have h1 : A' - A = Divisor.principal hE w := by
      rw [huC, ← hu₁_div, hC, map_neg, constConorm_principal, Divisor.principal_mul,
        Divisor.principal_inv]; abel
    rw [← h1]; abel
  have hdimA : A.dim = 1 := by
    have hge : 1 ≤ A.dim := by
      rw [Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hE A]
      exact (Submodule.ne_bot_iff _).mpr ⟨1, by
        rw [mem_riemannRochSpace_iff]; intro v; rw [map_one, ← WithZero.exp_zero,
          WithZero.exp_le_exp]
        exact WeilDivisor.coeff_nonneg hA_nonneg v, one_ne_zero⟩
    have hle : A.dim ≤ 1 := by
      have := dim_le_dim_specDiv hM₀ hF₀ P₀ A
      rwa [hA_spec, hB_dim] at this
    omega
  exact eq_of_nonneg_of_principal_add_of_dim_eq_one hE hA_nonneg hA'_nonneg hdimA hA'_eq

/-- Existence and uniqueness of the effective divisor `A_ψ ≥ 0` representing `ψ` over the generic
constant field `K = (genericStage hF g).K` with specialization `specDiv P₀_g A_ψ = B_gen`. -/
theorem exists_unique_normCorrDiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    (ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)) :
    let Kg := (genericStage hF (genus Ω F)).K
    let hMg := isFunctionField_doubleField (K := Kg) hM
    let hFg := isFunctionField_doubleField (K := Kg) hF
    ∃! A : Divisor (DoubleField Ω Kg M)
        (DoubleField Kg (DoubleField Ω Kg M) (DoubleField Ω Kg F)),
      0 ≤ A ∧ mkDivCorr hMg hFg A = ψ ∧
      specDiv hMg hFg (constPlace Kg hM P₀) A = genericDivisor hF (genus Ω F) :=
  exists_unique_normCorrDiv_aux
    (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
    (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
    (constPlace (genericStage hF (genus Ω F)).K hM P₀)
    (genericDivisor hF (genus Ω F)) (genericDivisor_nonneg hF _)
    ((degree_genericDivisor hF _).trans (congrArg Nat.cast (genus_doubleField hF).symm))
    (dim_genericDivisor_eq_one hF) ψ

/-- The unique effective normalized representative `A_ψ ≥ 0` of `ψ` over the generic constant
field `(genericStage hF (genus Ω F)).K`. -/
noncomputable def normCorrDiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    (ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)) :
    Divisor (DoubleField Ω (genericStage hF (genus Ω F)).K M)
      (DoubleField (genericStage hF (genus Ω F)).K
        (DoubleField Ω (genericStage hF (genus Ω F)).K M)
        (DoubleField Ω (genericStage hF (genus Ω F)).K F)) :=
  (exists_unique_normCorrDiv hM hF P₀ ψ).choose

@[simp]
theorem normCorrDiv_nonneg (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    (ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)) :
    0 ≤ normCorrDiv hM hF P₀ ψ :=
  (exists_unique_normCorrDiv hM hF P₀ ψ).choose_spec.1.1

@[simp]
theorem mkDivCorr_normCorrDiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    (ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)) :
    mkDivCorr (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
      (normCorrDiv hM hF P₀ ψ) = ψ :=
  (exists_unique_normCorrDiv hM hF P₀ ψ).choose_spec.1.2.1

@[simp]
theorem specDiv_normCorrDiv_base (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    (ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)) :
    specDiv (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
      (constPlace (genericStage hF (genus Ω F)).K hM P₀) (normCorrDiv hM hF P₀ ψ) =
      genericDivisor hF (genus Ω F) :=
  (exists_unique_normCorrDiv hM hF P₀ ψ).choose_spec.1.2.2

@[simp]
theorem degree_normCorrDiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    (ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)) :
    Divisor.degree (normCorrDiv hM hF P₀ ψ) = genus Ω F := by
  let Kg := (genericStage hF (genus Ω F)).K
  rw [← degree_specDiv (isFunctionField_doubleField (K := Kg) hM)
      (isFunctionField_doubleField (K := Kg) hF) (constPlace Kg hM P₀),
    specDiv_normCorrDiv_base, degree_genericDivisor]

/-- Roquette's quadratic invariant `q(ψ) = deg (transposeDiv A_ψ) ≥ 0`. -/
noncomputable def qInvariant (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    (ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)) : ℤ :=
  Divisor.degree (transposeDiv
    (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
    (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
    (normCorrDiv hM hF P₀ ψ))

theorem qInvariant_def (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    (ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)) :
    qInvariant hM hF P₀ ψ = Divisor.degree (transposeDiv
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
      (normCorrDiv hM hF P₀ ψ)) := by
  rw [qInvariant]

theorem qInvariant_nonneg (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    (ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)) :
    0 ≤ qInvariant hM hF P₀ ψ :=
  Divisor.degree_nonneg (transposeDiv_nonneg _ _ (normCorrDiv_nonneg hM hF P₀ ψ))

@[simp]
theorem qInvariant_zero (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M) : qInvariant hM hF P₀ 0 = 0 := by
  let Kg := (genericStage hF (genus Ω F)).K
  let hMg := isFunctionField_doubleField (K := Kg) hM
  let hFg := isFunctionField_doubleField (K := Kg) hF
  have huniq : normCorrDiv hM hF P₀ 0 =
      constConorm (DoubleField Ω Kg M) hFg (genericDivisor hF (genus Ω F)) :=
    ((exists_unique_normCorrDiv hM hF P₀ 0).choose_spec.2 _
      ⟨fun v ↦ by
        change 0 ≤ (constConorm (DoubleField Ω Kg M) hFg _).coeff v
        by_cases hv : v ∈ Set.range (constPlace (DoubleField Ω Kg M) hFg)
        · rcases hv with ⟨Q, rfl⟩
          rw [coeff_constConorm_constPlace]; exact genericDivisor_nonneg hF _ Q
        · rw [coeff_constConorm_of_not_mem_range hFg _ hv],
      mkDivCorr_constConorm hMg hFg _, specDiv_constConorm hMg hFg _ _⟩).symm
  rw [qInvariant, huniq, transposeDiv_constConorm, map_zero]

theorem qInvariant_eq_zero_iff (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    (ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)) :
    qInvariant hM hF P₀ ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ qInvariant_zero hM hF P₀⟩
  let Kg := (genericStage hF (genus Ω F)).K
  let hMg := isFunctionField_doubleField (K := Kg) hM
  let hFg := isFunctionField_doubleField (K := Kg) hF
  let A := normCorrDiv hM hF P₀ ψ
  have htr_nn : 0 ≤ transposeDiv hMg hFg A :=
    transposeDiv_nonneg hMg hFg (normCorrDiv_nonneg hM hF P₀ ψ)
  have htr0 : transposeDiv hMg hFg A = 0 := by
    refine WeilDivisor.ext fun v ↦ ?_
    rw [WeilDivisor.coeff_zero]
    by_contra hne
    have hpos : 1 ≤ (transposeDiv hMg hFg A).coeff v := by
      have := WeilDivisor.coeff_nonneg htr_nn v; omega
    have hdeg_pos : 0 < Divisor.degree (transposeDiv hMg hFg A) := by
      have h1 : 1 ≤ (transposeDiv hMg hFg A).coeff v * (v.degree : ℤ) := by
        have hv1 : (1 : ℤ) ≤ v.degree := by
          exact_mod_cast v.one_le_degree_of_isFunctionField (isFunctionField_doubleField hMg)
        nlinarith
      rw [Divisor.degree_apply, Finsupp.sum]
      have hmem : v ∈ (transposeDiv hMg hFg A).support := Finsupp.mem_support_iff.mpr hne
      have hle := Finset.single_le_sum (f := fun w ↦ (transposeDiv hMg hFg A) w * (w.degree : ℤ))
        (fun w _ ↦ mul_nonneg (htr_nn w) (Nat.cast_nonneg _)) hmem
      change 1 ≤ (transposeDiv hMg hFg A) v * (v.degree : ℤ) at h1
      linarith
    exact hdeg_pos.ne' h0
  have hnc0 : nonConstPart (M := DoubleField Ω Kg M) hFg A = 0 := by
    have h1 := congrArg (transposeDiv hFg hMg) htr0
    rwa [transposeDiv_transposeDiv hMg hFg, map_zero] at h1
  rw [← mkDivCorr_normCorrDiv hM hF P₀ ψ]
  change mkDivCorr hMg hFg A = 0
  rw [← constConorm_constPart_add_nonConstPart hFg A, hnc0, add_zero, mkDivCorr_constConorm]

/-! ### 3. Coordinate Finsets and the Three Avoidance Lemmas -/

/-- A finset of cardinality `≤ 1` containing the coordinate of `Q : Place K (DoubleField Ω K F)`
with respect to a transcendental element `t ∈ F` (empty if `1 ⊗ t` has a pole at `Q`). -/
noncomputable def coordOfPlace (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (t : F)
    (Q : Place K (DoubleField Ω K F)) : Finset K := by
  classical
  exact if hmem : includeRightDF Ω K F t ∈ Q.integers then
    {evalAtPlace (isFunctionField_doubleField (K := K) hF) Q ⟨_, hmem⟩}
  else ∅

omit [IsAlgClosed Ω] in
theorem card_coordOfPlace_le_one (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (t : F)
    (Q : Place K (DoubleField Ω K F)) : (coordOfPlace hF t Q).card ≤ 1 := by
  classical
  rw [coordOfPlace]; split_ifs <;> simp

omit [IsAlgClosed Ω] in
theorem mem_range_constBasePlace_of_coordOfPlace_subset (hF : IsFunctionField Ω F)
    [IsDomain (K ⊗[Ω] F)] {t : F} (ht : Transcendental Ω t)
    (S : Finset K) [IsDomain ((algClosureSubfield (Ω := Ω) S) ⊗[Ω] F)]
    [IsDomain (K ⊗[algClosureSubfield (Ω := Ω) S]
      DoubleField Ω (algClosureSubfield (Ω := Ω) S) F)]
    (Q : Place K (DoubleField Ω K F)) (hsub : coordOfPlace hF t Q ⊆ S) :
    Q ∈ Set.range (constBasePlace (K₁ := algClosureSubfield (Ω := Ω) S) (K₂ := K) hF) := by
  classical
  refine mem_range_constBasePlace_of_eval_mem hF ht Q fun hmem ↦ ?_
  have hin : evalAtPlace (isFunctionField_doubleField (K := K) hF) Q ⟨_, hmem⟩ ∈ S := by
    apply hsub
    rw [coordOfPlace, dite_eq_left hmem]
    exact Finset.mem_singleton_self _
  exact ⟨⟨_, mem_algClosureSubfield hin⟩, rfl⟩

omit [IsAlgClosed Ω] in
/-- Every divisor whose support lies in `Set.range (constBasePlace hF)` lies in the range of
`constBaseDivisor hF`. -/
theorem mem_range_constBaseDivisor_of_support_subset {K₁ K₂ : Type u} [Field K₁] [IsAlgClosed K₁]
    [Algebra Ω K₁] [Field K₂] [Algebra Ω K₂] [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] (hF : IsFunctionField Ω F)
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)]
    (D : Divisor K₂ (DoubleField Ω K₂ F))
    (hsupp : ∀ Q ∈ D.support, Q ∈ Set.range (constBasePlace (K₁ := K₁) (K₂ := K₂) hF)) :
    D ∈ Set.range (constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF) := by
  classical
  refine ⟨∑ Q ∈ D.support, D.coeff Q • WeilDivisor.ofPoint
    (if hQ : Q ∈ D.support then (hsupp Q hQ).choose else Classical.choice
      (Place.nonempty (isFunctionField_doubleField (K := K₁) hF))), ?_⟩
  rw [map_sum]
  conv_rhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D]
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  rw [map_zsmul, constBaseDivisor_ofPoint, dite_eq_left hQ, (hsupp Q hQ).choose_spec]

/-- A correspondence `ψ_g` over `K = (genericStage hF g).K` obtained by base-changing a finite
`ℤ`-linear combination of graphs `∑ i ∈ I, c i • graphCorr hM hF (f i)`. -/
@[expose] def IsBaseChangedGraphSum (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    (ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℤ) (fs : Fin n → (F →ₐ[Ω] M)),
    ψ = ∑ i : Fin n, c i • graphCorr
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
      (doubleMapRight (M := (genericStage hF (genus Ω F)).K) (fs i))

theorem isBaseChangedGraphSum_sub_graph (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    {ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)}
    (hψ : IsBaseChangedGraphSum hM hF ψ) (f : F →ₐ[Ω] M) :
    IsBaseChangedGraphSum hM hF (ψ - graphCorr
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
      (doubleMapRight (M := (genericStage hF (genus Ω F)).K) f)) := by
  rcases hψ with ⟨n, c, fs, rfl⟩
  refine ⟨n + 1, Fin.lastCases (-1) c, Fin.lastCases f fs, ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp [sub_eq_add_neg]

private theorem specDiv_linearlyEquiv_of_mkDivCorr_eq {K₀ M₀ F₀ : Type u}
    [Field K₀] [IsAlgClosed K₀] [Field M₀] [Algebra K₀ M₀] [Field F₀] [Algebra K₀ F₀]
    (hM₀ : IsFunctionField K₀ M₀) (hF₀ : IsFunctionField K₀ F₀)
    [IsDomain (M₀ ⊗[K₀] F₀)] [IsDomain (F₀ ⊗[K₀] M₀)]
    (P₀ P : Place K₀ M₀) (A D_ψ : Divisor M₀ (DoubleField K₀ M₀ F₀))
    (hmk : mkDivCorr hM₀ hF₀ (A - D_ψ) = 0) :
    ∃ z : F₀ˣ,
      specDiv hM₀ hF₀ P₀ A =
        Divisor.principal hF₀ z +
          (specDiv hM₀ hF₀ P A - specDiv hM₀ hF₀ P D_ψ + specDiv hM₀ hF₀ P₀ D_ψ) := by
  obtain ⟨u, C, huC⟩ := eq_principal_add_constConorm_of_mkDivCorr_eq_zero hM₀ hF₀ hmk
  have hspec_eq : ∀ R : Place K₀ M₀,
      ∃ r : F₀ˣ, specDiv hM₀ hF₀ R A - specDiv hM₀ hF₀ R D_ψ = Divisor.principal hF₀ r + C :=
    fun R ↦ by
      obtain ⟨u₁, hr_ne, _, hsp_u⟩ := specDiv_principal_of_unit hM₀ hF₀ R u
      refine ⟨Units.mk0 (reduceAtP hM₀ R u₁.1) hr_ne, ?_⟩
      rw [← map_sub, huC, map_add, hsp_u, specDiv_constConorm]
  obtain ⟨r₁, hr₁⟩ := hspec_eq P
  obtain ⟨r₀, hr₀⟩ := hspec_eq P₀
  refine ⟨r₀ * r₁⁻¹, ?_⟩
  rw [Divisor.principal_mul, Divisor.principal_inv]
  have h1 : specDiv hM₀ hF₀ P₀ A = Divisor.principal hF₀ r₀ + C + specDiv hM₀ hF₀ P₀ D_ψ := by
    rw [← hr₀]; abel
  have h2 : C = specDiv hM₀ hF₀ P A - specDiv hM₀ hF₀ P D_ψ - Divisor.principal hF₀ r₁ := by
    rw [hr₁]; abel
  rw [h1, h2]; abel

/-- Linear equivalence linking `B_gen` and `specDiv P (normCorrDiv ψ)` for any base-changed graph
sum `ψ`. -/
theorem genericDivisor_linearlyEquiv_specDiv_normCorrDiv (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    {ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)}
    {n : ℕ} {c : Fin n → ℤ} {fs : Fin n → (F →ₐ[Ω] M)}
    (hψ : ψ = ∑ i : Fin n, c i • graphCorr
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
      (doubleMapRight (M := (genericStage hF (genus Ω F)).K) (fs i)))
    (P : Place (genericStage hF (genus Ω F)).K
      (DoubleField Ω (genericStage hF (genus Ω F)).K M)) :
    let Kg := (genericStage hF (genus Ω F)).K
    let hMg := isFunctionField_doubleField (K := Kg) hM
    let hFg := isFunctionField_doubleField (K := Kg) hF
    let D_ψ := ∑ i : Fin n, c i • WeilDivisor.ofPoint
      (graphPlace hMg hFg (doubleMapRight (M := Kg) (fs i))).1
    ∃ z : (DoubleField Ω Kg F)ˣ,
      genericDivisor hF (genus Ω F) =
        Divisor.principal hFg z +
          (specDiv hMg hFg P (normCorrDiv hM hF P₀ ψ) -
            specDiv hMg hFg P D_ψ + specDiv hMg hFg (constPlace Kg hM P₀) D_ψ) := by
  dsimp only
  let Kg := (genericStage hF (genus Ω F)).K
  let hMg := isFunctionField_doubleField (K := Kg) hM
  let hFg := isFunctionField_doubleField (K := Kg) hF
  let D_ψ := ∑ i : Fin n, c i • WeilDivisor.ofPoint
    (graphPlace hMg hFg (doubleMapRight (M := Kg) (fs i))).1
  have hmk_diff : mkDivCorr hMg hFg (normCorrDiv hM hF P₀ ψ - D_ψ) = 0 := by
    rw [map_sub, mkDivCorr_normCorrDiv, hψ, show mkDivCorr hMg hFg D_ψ =
      ∑ i : Fin n, c i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i)) from by
        simp only [D_ψ, map_sum, map_zsmul, graphCorr_def], sub_self]
  obtain ⟨z, hz⟩ := specDiv_linearlyEquiv_of_mkDivCorr_eq hMg hFg (constPlace Kg hM P₀) P
    (normCorrDiv hM hF P₀ ψ) D_ψ hmk_diff
  rw [specDiv_normCorrDiv_base] at hz
  exact ⟨z, hz⟩

private theorem support_card_le_degree_of_nonneg {K₀ F₀ : Type u} [Field K₀] [IsAlgClosed K₀]
    [Field F₀] [Algebra K₀ F₀] (hF₀ : IsFunctionField K₀ F₀) {E : Divisor K₀ F₀} (hE : 0 ≤ E) :
    (E.support.card : ℤ) ≤ Divisor.degree E := by
  rw [Divisor.degree_apply, Finsupp.sum]
  calc (E.support.card : ℤ) = ∑ _ ∈ E.support, (1 : ℤ) := by simp
    _ ≤ ∑ Q ∈ E.support, E.coeff Q * (Q.degree : ℤ) := Finset.sum_le_sum fun Q hQ ↦ by
      have hQpos : 1 ≤ E.coeff Q := by
        have h1 := WeilDivisor.coeff_nonneg hE Q
        have h2 : E.coeff Q ≠ 0 := Finsupp.mem_support_iff.mp hQ
        omega
      rw [place_degree_eq_one hF₀ Q]; omega

omit [IsAlgClosed Ω] in
private theorem specDiv_graphSum_mem_range_constBaseDivisor {K₁ K₂ : Type u} [Field K₁]
    [IsAlgClosed K₁] [Algebra Ω K₁] [Field K₂] [IsAlgClosed K₂] [Algebra Ω K₂] [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₂ ⊗[Ω] F)] [IsDomain (K₁ ⊗[Ω] M)] [IsDomain (K₂ ⊗[Ω] M)]
    [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)] [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ M)]
    [IsDomain ((DoubleField Ω K₂ M) ⊗[K₂] (DoubleField Ω K₂ F))]
    {n : ℕ} (c : Fin n → ℤ) (fs : Fin n → (F →ₐ[Ω] M))
    {P : Place K₂ (DoubleField Ω K₂ M)} {P₁ : Place K₁ (DoubleField Ω K₁ M)}
    (hP : constBasePlace (K₁ := K₁) (K₂ := K₂) hM P₁ = P) :
    let hM₂ := isFunctionField_doubleField (K := K₂) hM
    let hF₂ := isFunctionField_doubleField (K := K₂) hF
    specDiv hM₂ hF₂ P (∑ i : Fin n, c i • WeilDivisor.ofPoint
        (graphPlace hM₂ hF₂ (doubleMapRight (M := K₂) (fs i))).1) ∈
      Set.range (constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF) := by
  dsimp only
  let _hM₂ := isFunctionField_doubleField (K := K₂) hM
  let _hF₂ := isFunctionField_doubleField (K := K₂) hF
  refine ⟨∑ i : Fin n, c i • WeilDivisor.ofPoint (placeRestrictAlgHom
    (isFunctionField_doubleField (K := K₁) hF) (isFunctionField_doubleField (K := K₁) hM)
    (doubleMapRight (M := K₁) (fs i)) P₁), ?_⟩
  simp only [map_sum, map_zsmul, constBaseDivisor_ofPoint, specDiv_ofPoint_graphPlace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hP, placeRestrictAlgHom_constBasePlace hF hM (fs i) P₁]

private theorem false_of_specDiv_normCorrDiv_constBase (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    {ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)}
    (hψ : IsBaseChangedGraphSum hM hF ψ)
    (P : Place (genericStage hF (genus Ω F)).K
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))
    {K₁ : Type u} [Field K₁] [IsAlgClosed K₁] [Algebra Ω K₁]
    [Algebra K₁ (genericStage hF (genus Ω F)).K]
    [IsScalarTower Ω K₁ (genericStage hF (genus Ω F)).K]
    (htr : Algebra.trdeg Ω K₁ < (genus Ω F : Cardinal.{u}))
    [IsDomain (K₁ ⊗[Ω] F)] [IsDomain (K₁ ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[K₁] DoubleField Ω K₁ F)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[K₁] DoubleField Ω K₁ M)]
    (hP : P ∈ Set.range (constBasePlace (K₁ := K₁) (K₂ := (genericStage hF (genus Ω F)).K) hM))
    (u : (DoubleField Ω (genericStage hF (genus Ω F)).K F)ˣ)
    (D₀ : Divisor K₁ (DoubleField Ω K₁ F))
    (hDP : specDiv (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
        (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
        P (normCorrDiv hM hF P₀ ψ) =
      Divisor.principal (isFunctionField_doubleField hF) u +
        constBaseDivisor (K₁ := K₁) (K₂ := (genericStage hF (genus Ω F)).K) hF D₀) : False := by
  let Kg := (genericStage hF (genus Ω F)).K
  rcases hψ with ⟨n, c, fs, hψ_eq⟩
  rcases hP with ⟨P_S, hP_S⟩
  obtain ⟨DPψ_S, hDPψ_S⟩ := specDiv_graphSum_mem_range_constBaseDivisor (K₁ := K₁) hM hF c fs hP_S
  obtain ⟨DP₀ψ_S, hDP₀ψ_S⟩ := specDiv_graphSum_mem_range_constBaseDivisor (K₁ := K₁) hM hF c fs
    (constBasePlace_constPlace (K₁ := K₁) (K₂ := Kg) hM P₀)
  obtain ⟨z, hz⟩ := genericDivisor_linearlyEquiv_specDiv_normCorrDiv hM hF P₀ hψ_eq P
  let D_S := D₀ - DPψ_S + DP₀ψ_S
  have hfinal : genericDivisor hF (genus Ω F) =
      Divisor.principal (isFunctionField_doubleField (K := Kg) hF) (z * u) +
        constBaseDivisor (K₁ := K₁) (K₂ := Kg) hF D_S := by
    simp only [D_S, map_add, map_sub, hDPψ_S, hDP₀ψ_S, Divisor.principal_mul]
    rw [hz, hDP]; abel
  exact not_linearlyEquiv_constBaseDivisor_of_trdeg_lt hF (K₁ := K₁) htr D_S (z * u) hfinal

private theorem false_of_specDiv_normCorrDiv_finset (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    {ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)}
    (hψ : IsBaseChangedGraphSum hM hF ψ)
    (P : Place (genericStage hF (genus Ω F)).K
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))
    (S : Finset (genericStage hF (genus Ω F)).K) (hS_card : S.card < genus Ω F)
    (hdesc : ∀ [IsDomain (algClosureSubfield (Ω := Ω) S ⊗[Ω] F)]
      [IsDomain (algClosureSubfield (Ω := Ω) S ⊗[Ω] M)]
      [IsDomain ((genericStage hF (genus Ω F)).K ⊗[algClosureSubfield (Ω := Ω) S]
        DoubleField Ω (algClosureSubfield (Ω := Ω) S) F)]
      [IsDomain ((genericStage hF (genus Ω F)).K ⊗[algClosureSubfield (Ω := Ω) S]
        DoubleField Ω (algClosureSubfield (Ω := Ω) S) M)],
      P ∈ Set.range (constBasePlace (K₁ := algClosureSubfield (Ω := Ω) S)
          (K₂ := (genericStage hF (genus Ω F)).K) hM) ∧
      ∃ (u : (DoubleField Ω (genericStage hF (genus Ω F)).K F)ˣ)
        (D_S : Divisor (algClosureSubfield (Ω := Ω) S)
          (DoubleField Ω (algClosureSubfield (Ω := Ω) S) F)),
        specDiv (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
          (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
          P (normCorrDiv hM hF P₀ ψ) =
          Divisor.principal
            (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF) u +
            constBaseDivisor (K₁ := algClosureSubfield (Ω := Ω) S)
              (K₂ := (genericStage hF (genus Ω F)).K) hF D_S) :
    False := by
  let Kg := (genericStage hF (genus Ω F)).K
  let KS := algClosureSubfield (Ω := Ω) S
  have _ : IsDomain (KS ⊗[Ω] F) := isDomain_tensorProduct_of_isAlgClosed (K := KS) hF
  have _ : IsDomain (KS ⊗[Ω] M) := isDomain_tensorProduct_of_isAlgClosed (K := KS) hM
  have _ : IsDomain (Kg ⊗[KS] DoubleField Ω KS F) :=
    isDomain_tensorProduct_of_isAlgClosed (K := Kg) (isFunctionField_doubleField (K := KS) hF)
  have _ : IsDomain (Kg ⊗[KS] DoubleField Ω KS M) :=
    isDomain_tensorProduct_of_isAlgClosed (K := Kg) (isFunctionField_doubleField (K := KS) hM)
  have htr : Algebra.trdeg Ω KS < (genus Ω F : Cardinal.{u}) :=
    (trdeg_algClosureSubfield_le (Ω := Ω) S).trans_lt (Nat.cast_lt.mpr hS_card)
  obtain ⟨hP_S, u, D_S, hEq⟩ := hdesc
  exact false_of_specDiv_normCorrDiv_constBase hM hF P₀ hψ P (K₁ := KS) htr hP_S u D_S hEq

/-- **Avoidance #1**: for every base-changed graph sum `ψ` and every place `P : Place K M_g`,
`D_P = specDiv P (normCorrDiv ψ)` is nonspecial (`D_P.dim = 1`). -/
theorem dim_specDiv_normCorrDiv_eq_one (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M)
    {ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)}
    (hψ : IsBaseChangedGraphSum hM hF ψ)
    (P : Place (genericStage hF (genus Ω F)).K
      (DoubleField Ω (genericStage hF (genus Ω F)).K M)) :
    (specDiv (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
      P (normCorrDiv hM hF P₀ ψ)).dim = 1 := by
  classical
  let g := genus Ω F
  let Kg := (genericStage hF g).K
  let hMg := isFunctionField_doubleField (K := Kg) hM
  let hFg := isFunctionField_doubleField (K := Kg) hF
  let DP := specDiv hMg hFg P (normCorrDiv hM hF P₀ ψ)
  have hDP_nn : 0 ≤ DP := specDiv_nonneg hMg hFg P (normCorrDiv_nonneg hM hF P₀ ψ)
  have hDP_deg : Divisor.degree DP = g := by
    rw [show DP = specDiv hMg hFg P (normCorrDiv hM hF P₀ ψ) from rfl,
      degree_specDiv, degree_normCorrDiv]
  have hge1 : 1 ≤ DP.dim := by
    rw [Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hFg DP]
    exact (Submodule.ne_bot_iff _).mpr ⟨1, by
      rw [mem_riemannRochSpace_iff]; intro v; rw [map_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
      exact WeilDivisor.coeff_nonneg hDP_nn v, one_ne_zero⟩
  by_contra hne1
  change DP.dim ≠ 1 at hne1
  have hge2 : 2 ≤ DP.dim := by omega
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF isIntegrallyClosedIn_of_isAlgClosed
  have hWg := isRiemannRochDivisor_constConorm (K := Kg) hF hW
  have hRR := Divisor.isRiemannRochDivisor_iff.mp hWg DP
  rw [hDP_deg] at hRR
  have hW_dim : 1 ≤ (constConorm Kg hF W - DP).dim := by omega
  have hne_bot := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hFg _).mp hW_dim
  obtain ⟨u, hu_mem, hu_ne⟩ := (Submodule.ne_bot_iff _).mp hne_bot
  let E := Divisor.principal hFg (Units.mk0 u hu_ne) + (constConorm Kg hF W - DP)
  have hE_nn : 0 ≤ E := fun v ↦ by
    change 0 ≤ (Divisor.principal hFg (Units.mk0 u hu_ne) + _).coeff v
    rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
    have h1 := mem_riemannRochSpace_iff.mp hu_mem v
    rw [v.valuation_eq_exp_neg_ord hu_ne, WithZero.exp_le_exp] at h1
    omega
  have hE_deg : Divisor.degree E = (g : ℤ) - 2 := by
    rw [show E = Divisor.principal hFg (Units.mk0 u hu_ne) + (constConorm Kg hF W - DP) from rfl,
      map_add, Divisor.degree_principal, zero_add, map_sub, degree_constConorm,
      hW.degree_eq hF isIntegrallyClosedIn_of_isAlgClosed, hDP_deg]
    omega
  have hE_card : E.support.card ≤ g - 2 := by
    have := support_card_le_degree_of_nonneg hFg hE_nn; omega
  have hg2 : 2 ≤ g := by have := Divisor.degree_nonneg hE_nn; omega
  obtain ⟨tM, htM⟩ := hM.exists_transcendental
  obtain ⟨tF, htF⟩ := hF.exists_transcendental
  let S : Finset Kg := coordOfPlace hM tM P ∪ E.support.biUnion (coordOfPlace hF tF)
  have hS_card : S.card < g := by
    have h1 : S.card ≤ (coordOfPlace hM tM P).card +
        (E.support.biUnion (coordOfPlace hF tF)).card :=
      Finset.card_union_le (coordOfPlace hM tM P) (E.support.biUnion (coordOfPlace hF tF))
    have h2 : (E.support.biUnion (coordOfPlace hF tF)).card ≤ E.support.card := by
      calc (E.support.biUnion (coordOfPlace hF tF)).card
          ≤ ∑ Q ∈ E.support, (coordOfPlace hF tF Q).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ E.support, 1 := Finset.sum_le_sum fun Q _ ↦ card_coordOfPlace_le_one hF tF Q
        _ = E.support.card := by simp
    have h3 := card_coordOfPlace_le_one hM tM P
    omega
  refine false_of_specDiv_normCorrDiv_finset hM hF P₀ hψ P S hS_card ?_
  intro _ _ _ _
  let KS := algClosureSubfield (Ω := Ω) S
  have hP_S := mem_range_constBasePlace_of_coordOfPlace_subset hM htM S P Finset.subset_union_left
  obtain ⟨E_S, hE_S⟩ := mem_range_constBaseDivisor_of_support_subset (K₁ := KS) hF E fun Q hQ ↦
    mem_range_constBasePlace_of_coordOfPlace_subset hF htF S Q
      ((Finset.subset_biUnion_of_mem _ hQ).trans Finset.subset_union_right)
  have hW_S := constBaseDivisor_constConorm (K₁ := KS) (K₂ := Kg) hF W
  have hsub_S := map_sub (constBaseDivisor (K₁ := KS) (K₂ := Kg) hF) (constConorm KS hF W) E_S
  exact ⟨hP_S, Units.mk0 u hu_ne, constConorm KS hF W - E_S, by
    rw [hsub_S, hW_S, hE_S]; change DP = _; simp only [E]; abel⟩

omit [IsAlgClosed Ω] in
private theorem constBaseDivisor_add_ofPoint_add_ofPoint {K₁ K₂ : Type u} [Field K₁]
    [IsAlgClosed K₁] [Algebra Ω K₁] [Field K₂] [Algebra Ω K₂] [Algebra K₁ K₂]
    [IsScalarTower Ω K₁ K₂] (hF : IsFunctionField Ω F) [IsDomain (K₁ ⊗[Ω] F)]
    [IsDomain (K₂ ⊗[Ω] F)] [IsDomain (K₂ ⊗[K₁] DoubleField Ω K₁ F)]
    {E_S : Divisor K₁ (DoubleField Ω K₁ F)} {E : Divisor K₂ (DoubleField Ω K₂ F)}
    {Q₁ Q₂ : Place K₁ (DoubleField Ω K₁ F)} {R₁ R₂ : Place K₂ (DoubleField Ω K₂ F)}
    (hE : constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF E_S = E)
    (hQ₁ : constBasePlace (K₁ := K₁) (K₂ := K₂) hF Q₁ = R₁)
    (hQ₂ : constBasePlace (K₁ := K₁) (K₂ := K₂) hF Q₂ = R₂) :
    constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF
        (E_S + WeilDivisor.ofPoint Q₁ + WeilDivisor.ofPoint Q₂) =
      E + WeilDivisor.ofPoint R₁ + WeilDivisor.ofPoint R₂ := by
  simp only [map_add, constBaseDivisor_ofPoint, hE, hQ₁, hQ₂]

/-- **Avoidance #2**: if `Q = f_g^* P ≠ Q₀_g`, then `D_P = specDiv P A_ψ` cannot contain both `Q`
and `Q₀_g` in its support. -/
theorem not_supp_both_of_ne (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M) (f : F →ₐ[Ω] M)
    {ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)}
    (hψ : IsBaseChangedGraphSum hM hF ψ)
    (P : Place (genericStage hF (genus Ω F)).K
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))
    (hne : placeRestrictAlgHom
        (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
        (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
        (doubleMapRight (M := (genericStage hF (genus Ω F)).K) f) P ≠
      constPlace (genericStage hF (genus Ω F)).K hF (placeRestrictAlgHom hF hM f P₀)) :
    let Kg := (genericStage hF (genus Ω F)).K
    let hMg := isFunctionField_doubleField (K := Kg) hM
    let hFg := isFunctionField_doubleField (K := Kg) hF
    let DP := specDiv hMg hFg P (normCorrDiv hM hF P₀ ψ)
    let Q := placeRestrictAlgHom hFg hMg (doubleMapRight (M := Kg) f) P
    let Q₀g := constPlace Kg hF (placeRestrictAlgHom hF hM f P₀)
    ¬(1 ≤ DP.coeff Q ∧ 1 ≤ DP.coeff Q₀g) := by
  classical
  dsimp only
  rintro ⟨hQ, hQ₀⟩
  let Kg := (genericStage hF (genus Ω F)).K
  let hMg := isFunctionField_doubleField (K := Kg) hM
  let hFg := isFunctionField_doubleField (K := Kg) hF
  let DP := specDiv hMg hFg P (normCorrDiv hM hF P₀ ψ)
  let Q := placeRestrictAlgHom hFg hMg (doubleMapRight (M := Kg) f) P
  let Q₀g := constPlace Kg hF (placeRestrictAlgHom hF hM f P₀)
  let g := genus Ω F
  change 1 ≤ DP.coeff Q at hQ
  change 1 ≤ DP.coeff Q₀g at hQ₀
  let E := DP - WeilDivisor.ofPoint Q - WeilDivisor.ofPoint Q₀g
  have hDP_nn : 0 ≤ DP := specDiv_nonneg hMg hFg P (normCorrDiv_nonneg hM hF P₀ ψ)
  have hE_nn : 0 ≤ E := fun v ↦ by
    change 0 ≤ (DP - WeilDivisor.ofPoint Q - WeilDivisor.ofPoint Q₀g).coeff v
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub]
    by_cases hv1 : v = Q
    · subst hv1
      rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hne]; omega
    · by_cases hv2 : v = Q₀g
      · subst hv2
        rw [WeilDivisor.coeff_ofPoint_of_ne hne.symm, WeilDivisor.coeff_ofPoint_self]; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hv1, WeilDivisor.coeff_ofPoint_of_ne hv2]
        have := WeilDivisor.coeff_nonneg hDP_nn v; omega
  have hE_deg : Divisor.degree E = (g : ℤ) - 2 := by
    rw [show E = specDiv hMg hFg P (normCorrDiv hM hF P₀ ψ) -
        WeilDivisor.ofPoint Q - WeilDivisor.ofPoint Q₀g from rfl,
      map_sub, map_sub, degree_specDiv, degree_normCorrDiv, Divisor.degree_ofPoint,
      Divisor.degree_ofPoint, place_degree_eq_one hFg Q, place_degree_eq_one hFg Q₀g]
    ring
  have hg2 : 2 ≤ g := by have := Divisor.degree_nonneg hE_nn; omega
  have hE_card : E.support.card ≤ g - 2 := by
    have := support_card_le_degree_of_nonneg hFg hE_nn; omega
  obtain ⟨tM, htM⟩ := hM.exists_transcendental
  obtain ⟨tF, htF⟩ := hF.exists_transcendental
  let S : Finset Kg := coordOfPlace hM tM P ∪ E.support.biUnion (coordOfPlace hF tF)
  have hS_card : S.card < g := by
    have h1 : S.card ≤ (coordOfPlace hM tM P).card +
        (E.support.biUnion (coordOfPlace hF tF)).card :=
      Finset.card_union_le (coordOfPlace hM tM P) (E.support.biUnion (coordOfPlace hF tF))
    have h2 : (E.support.biUnion (coordOfPlace hF tF)).card ≤ E.support.card := by
      calc (E.support.biUnion (coordOfPlace hF tF)).card
          ≤ ∑ R ∈ E.support, (coordOfPlace hF tF R).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ E.support, 1 := Finset.sum_le_sum fun R _ ↦ card_coordOfPlace_le_one hF tF R
        _ = E.support.card := by simp
    have h3 := card_coordOfPlace_le_one hM tM P
    omega
  refine false_of_specDiv_normCorrDiv_finset hM hF P₀ hψ P S hS_card ?_
  intro _ _ _ _
  let KS := algClosureSubfield (Ω := Ω) S
  obtain ⟨P_S, hP_S⟩ :=
    mem_range_constBasePlace_of_coordOfPlace_subset hM htM S P Finset.subset_union_left
  obtain ⟨E_S, hE_S⟩ := mem_range_constBaseDivisor_of_support_subset (K₁ := KS) hF E fun R hR ↦
    mem_range_constBasePlace_of_coordOfPlace_subset hF htF S R
      ((Finset.subset_biUnion_of_mem _ hR).trans Finset.subset_union_right)
  let Q_S := placeRestrictAlgHom (isFunctionField_doubleField (K := KS) hF)
    (isFunctionField_doubleField (K := KS) hM) (doubleMapRight (M := KS) f) P_S
  have hQ_S : constBasePlace (K₁ := KS) (K₂ := Kg) hF Q_S = Q := by
    rw [← placeRestrictAlgHom_constBasePlace hF hM f P_S, hP_S]
  let Q₀_S := constPlace KS hF (placeRestrictAlgHom hF hM f P₀)
  have hQ₀_S : constBasePlace (K₁ := KS) (K₂ := Kg) hF Q₀_S = Q₀g :=
    constBasePlace_constPlace hF _
  have hcb := constBaseDivisor_add_ofPoint_add_ofPoint (K₁ := KS) (K₂ := Kg) hF hE_S hQ_S hQ₀_S
  exact ⟨⟨P_S, hP_S⟩, 1, E_S + WeilDivisor.ofPoint Q_S + WeilDivisor.ofPoint Q₀_S, by
    rw [Divisor.principal_one, zero_add, hcb]; change DP = _; simp only [E]; abel⟩

/-- **Avoidance #3**: if `f_g^* P = Q₀_g`, then `Q₀_g ∉ supp (specDiv P A_ψ)`. -/
theorem coeff_specDiv_normCorrDiv_Q0_eq_zero_of_eq (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M) (f : F →ₐ[Ω] M)
    {ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)}
    (hψ : IsBaseChangedGraphSum hM hF ψ)
    (P : Place (genericStage hF (genus Ω F)).K
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))
    (heq : placeRestrictAlgHom
        (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
        (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
        (doubleMapRight (M := (genericStage hF (genus Ω F)).K) f) P =
      constPlace (genericStage hF (genus Ω F)).K hF (placeRestrictAlgHom hF hM f P₀)) :
    (specDiv (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
      P (normCorrDiv hM hF P₀ ψ)).coeff
        (constPlace (genericStage hF (genus Ω F)).K hF (placeRestrictAlgHom hF hM f P₀)) = 0 := by
  classical
  by_contra hne0
  let Kg := (genericStage hF (genus Ω F)).K
  let hMg := isFunctionField_doubleField (K := Kg) hM
  let hFg := isFunctionField_doubleField (K := Kg) hF
  let DP := specDiv hMg hFg P (normCorrDiv hM hF P₀ ψ)
  let Q₀g := constPlace Kg hF (placeRestrictAlgHom hF hM f P₀)
  let g := genus Ω F
  have hDP_nn : 0 ≤ DP := specDiv_nonneg hMg hFg P (normCorrDiv_nonneg hM hF P₀ ψ)
  change DP.coeff Q₀g ≠ 0 at hne0
  have hpos : 1 ≤ DP.coeff Q₀g := by have := WeilDivisor.coeff_nonneg hDP_nn Q₀g; omega
  let E := DP - WeilDivisor.ofPoint Q₀g
  have hE_nn : 0 ≤ E := fun v ↦ by
    change 0 ≤ (DP - WeilDivisor.ofPoint Q₀g).coeff v
    rw [WeilDivisor.coeff_sub]
    by_cases hv : v = Q₀g
    · subst hv; rw [WeilDivisor.coeff_ofPoint_self]; omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne hv]; have := WeilDivisor.coeff_nonneg hDP_nn v; omega
  have hE_deg : Divisor.degree E = (g : ℤ) - 1 := by
    rw [show E = specDiv hMg hFg P (normCorrDiv hM hF P₀ ψ) - WeilDivisor.ofPoint Q₀g from rfl,
      map_sub, degree_specDiv, degree_normCorrDiv, Divisor.degree_ofPoint,
      place_degree_eq_one hFg Q₀g]
    ring
  have hg1 : 1 ≤ g := by have := Divisor.degree_nonneg hE_nn; omega
  have hE_card : E.support.card ≤ g - 1 := by
    have := support_card_le_degree_of_nonneg hFg hE_nn; omega
  obtain ⟨tF, htF⟩ := hF.exists_transcendental
  let S : Finset Kg := E.support.biUnion (coordOfPlace hF tF)
  have hS_card : S.card < g := by
    have h2 : S.card ≤ E.support.card := by
      calc S.card ≤ ∑ R ∈ E.support, (coordOfPlace hF tF R).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ E.support, 1 := Finset.sum_le_sum fun R _ ↦ card_coordOfPlace_le_one hF tF R
        _ = E.support.card := by simp
    omega
  refine false_of_specDiv_normCorrDiv_finset hM hF P₀ hψ P S hS_card ?_
  intro _ _ _ _
  let KS := algClosureSubfield (Ω := Ω) S
  have hP_S := mem_range_constBasePlace_of_restrict_mem (K₁ := KS) (K₂ := Kg) hF hM f P
    ⟨constPlace KS hF (placeRestrictAlgHom hF hM f P₀),
      (constBasePlace_constPlace hF _).trans heq.symm⟩
  obtain ⟨E_S, hE_S⟩ := mem_range_constBaseDivisor_of_support_subset (K₁ := KS) hF E fun R hR ↦
    mem_range_constBasePlace_of_coordOfPlace_subset hF htF S R (Finset.subset_biUnion_of_mem _ hR)
  let Q₀_S := constPlace KS hF (placeRestrictAlgHom hF hM f P₀)
  have hQ₀_S : constBasePlace (K₁ := KS) (K₂ := Kg) hF Q₀_S = Q₀g :=
    constBasePlace_constPlace hF _
  have hadd := map_add (constBaseDivisor (K₁ := KS) (K₂ := Kg) hF) E_S (WeilDivisor.ofPoint Q₀_S)
  have hpt := constBaseDivisor_ofPoint (K₁ := KS) (K₂ := Kg) hF Q₀_S
  exact ⟨hP_S, 1, E_S + WeilDivisor.ofPoint Q₀_S, by
    rw [Divisor.principal_one, zero_add, hadd, hpt, hE_S, hQ₀_S]
    change DP = _; simp only [E]; abel⟩

end GenericDivisor

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
