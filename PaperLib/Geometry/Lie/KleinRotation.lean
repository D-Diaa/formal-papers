/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.SpecialOrthogonalThree
public import PaperLib.GroupTheory.SpecialLinearTwo.DihedralSubgroups
public import PaperLib.GroupTheory.SpecialLinearTwo.PlatonicSubgroups
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import PaperLib.GroupTheory.SpecialLinearTwo.Burnside
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain

/-!
# Euler's Rotation Axis Theorem and Klein's Classification of Finite Rotation Subgroups

This module proves under standard Lean axioms (`0` megatheorems):

1. **Euler's rotation axis theorem and projective spin embedding (`SO(3) ↪* PSL(2, ℂ)`)**:
   - `Matrix.specialOrthogonalGroup.det_sub_one_eq_zero` and
     `Matrix.specialOrthogonalGroup.exists_unit_fixed_vec`: every `R ∈ SO(3)` satisfies
     `(R.1 - 1).det = 0` and admits a unit vector `u : Fin 3 → ℝ` (`dotProduct u u = 1`) with
     `R.1 *ᵥ u = u`.
   - `Quaternion.sq_eq_one_iff_unitary`: `q ^ 2 = 1 ↔ q = 1 ∨ q = -1` in `unitary ℍ[ℝ]`.
   - `Quaternion.unitaryToSL2Complex`, `Quaternion.unitaryToPSL2Complex`,
     `Quaternion.ker_unitaryToPSL2Complex`, `Matrix.specialOrthogonalGroup.toPSL2ComplexHom`, and
     `Matrix.specialOrthogonalGroup.toPSL2ComplexHom_injective`: canonical injective group
     homomorphism `SO(3) →* PSL(2, ℂ)` induced by `unitary ℍ[ℝ] ≃* SU(2) ≤ SL(2, ℂ) →* PSL(2, ℂ)`.
2. **Klein's classification of finite subgroups of `SO(3)`**:
   - `Matrix.specialOrthogonalGroup.klein_finite_subgroup_classification`: every finite subgroup
     `G ≤ SO(3)` is isomorphic to `Multiplicative (ZMod n)` (`1 ≤ n`), `DihedralGroup n` (`2 ≤ n`),
     `alternatingGroup (Fin 4)`, `Equiv.Perm (Fin 4)`, or `alternatingGroup (Fin 5)`.

## Main declarations

* `Matrix.specialOrthogonalGroup.det_sub_one_eq_zero`,
  `Matrix.specialOrthogonalGroup.exists_unit_fixed_vec`
* `Quaternion.sq_eq_one_iff_unitary`, `Quaternion.unitaryToSL2Complex`,
  `Quaternion.unitaryToPSL2Complex`, `Quaternion.ker_unitaryToPSL2Complex`
* `Matrix.specialOrthogonalGroup.toPSL2ComplexHom`,
  `Matrix.specialOrthogonalGroup.toPSL2ComplexHom_toSO3Hom`,
  `Matrix.specialOrthogonalGroup.toPSL2ComplexHom_injective`
* `Matrix.specialOrthogonalGroup.klein_finite_subgroup_classification`
-/

public section

open scoped Matrix MatrixGroups Quaternion
open OnePoint

/-! ### 1. Euler's Rotation Axis Theorem and `SO(3) ↪* PSL(2, ℂ)` -/

namespace Matrix.specialOrthogonalGroup

/-- For every `R ∈ SO(3)`, `1` is an eigenvalue of `R`: `(R.1 - 1).det = 0`. -/
theorem det_sub_one_eq_zero (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (R.1 - 1).det = 0 := by
  have horth : R.1ᵀ * R.1 = 1 :=
    (_root_.Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.2.1
  have hdet1 : (R.1).det = 1 := R.2.2
  have hrel : R.1ᵀ * (R.1 - 1) = -(R.1 - 1)ᵀ := by
    rw [Matrix.mul_sub, horth, Matrix.mul_one, Matrix.transpose_sub, Matrix.transpose_one,
      neg_sub]
  have hd := congrArg Matrix.det hrel
  rw [Matrix.det_mul, Matrix.det_transpose, hdet1, one_mul, Matrix.det_neg, Fintype.card_fin,
    Matrix.det_transpose] at hd
  linarith [show ((-1 : ℝ) ^ 3) = -1 by norm_num]

/-- **Euler's rotation axis theorem**: every rotation `R ∈ SO(3)` fixes a unit vector in `ℝ³`. -/
theorem exists_unit_fixed_vec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ u : Fin 3 → ℝ, dotProduct u u = 1 ∧ R.1 *ᵥ u = u := by
  obtain ⟨q, rfl⟩ := Quaternion.toSO3Hom_surjective R
  have hnorm : Quaternion.normSq q.1 = 1 := (Quaternion.mem_unitary_iff_normSq_eq_one q.1).mp q.2
  let v : Fin 3 → ℝ := Quaternion.vecOfQuat q.1
  by_cases hv : dotProduct v v = 0
  · have hsum : q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 0 := by
      simpa [v, dotProduct, Fin.sum_univ_three, sq] using hv
    have hI : q.1.imI = 0 := by nlinarith [sq_nonneg q.1.imJ, sq_nonneg q.1.imK]
    have hJ : q.1.imJ = 0 := by nlinarith [sq_nonneg q.1.imI, sq_nonneg q.1.imK]
    have hK : q.1.imK = 0 := by nlinarith [sq_nonneg q.1.imI, sq_nonneg q.1.imJ]
    have hre2 : q.1.re ^ 2 = 1 := by
      rw [Quaternion.normSq_def', hI, hJ, hK] at hnorm; linarith
    have hq1 : q = 1 ∨ q = -1 := by
      rcases sq_eq_one_iff.mp hre2 with h1 | hm1
      · left; exact Subtype.ext (by ext <;> simp [h1, hI, hJ, hK])
      · right; exact Subtype.ext (by ext <;> simp [Unitary.coe_neg, hm1, hI, hJ, hK])
    have hR1 : Quaternion.toSO3Hom q = 1 := (Quaternion.toSO3Hom_eq_one_iff q).mpr hq1
    refine ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
    rw [hR1, OneMemClass.coe_one, Matrix.one_mulVec]
  · have hv_pos : 0 < dotProduct v v := by
      have hnn : 0 ≤ dotProduct v v := by
        simp only [dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      exact lt_of_le_of_ne hnn (Ne.symm hv)
    set s : ℝ := (Real.sqrt (dotProduct v v))⁻¹
    have hu_unit : dotProduct (s • v) (s • v) = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
        inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
    have hv_fix : Quaternion.rotMatrix q.1 *ᵥ v = v := by
      apply Quaternion.pureOfVec_injective
      rw [Quaternion.pureOfVec_rotMatrix_mulVec]
      have hpure : Quaternion.pureOfVec v = q.1 - (q.1.re : ℍ[ℝ]) := by
        ext <;> simp [v, Quaternion.pureOfVec_def, Quaternion.vecOfQuat_def]
      have hqstar : q.1 * star q.1 = 1 := by
        rw [Quaternion.self_mul_star, hnorm, Quaternion.coe_one]
      have hcomm : q.1 * (q.1.re : ℍ[ℝ]) = (q.1.re : ℍ[ℝ]) * q.1 := by
        ext <;> simp <;> ring
      rw [hpure, mul_sub, sub_mul, hcomm, mul_assoc, hqstar, mul_one, mul_assoc, hqstar, mul_one]
    refine ⟨s • v, hu_unit, ?_⟩
    rw [Quaternion.toSO3Hom_val, Matrix.mulVec_smul, hv_fix]

end Matrix.specialOrthogonalGroup

namespace Quaternion

/-- In `unitary ℍ[ℝ]`, `-1` is the unique element of order `2`: `q ^ 2 = 1 ↔ q = 1 ∨ q = -1`. -/
theorem sq_eq_one_iff_unitary (q : unitary ℍ[ℝ]) :
    q ^ 2 = 1 ↔ q = 1 ∨ q = -1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hval : (q : ℍ[ℝ]) * (q : ℍ[ℝ]) = 1 := by
      have h1 := congrArg Subtype.val h
      rwa [SubmonoidClass.coe_pow, sq, OneMemClass.coe_one] at h1
    have hprod : ((q : ℍ[ℝ]) - 1) * ((q : ℍ[ℝ]) + 1) = 0 := by
      rw [sub_mul, mul_add, mul_one, one_mul, hval]; abel
    rcases mul_eq_zero.mp hprod with h1 | hm1
    · left; exact Subtype.ext (sub_eq_zero.mp h1)
    · right; exact Subtype.ext (eq_neg_of_add_eq_zero_left hm1)
  · rintro (rfl | rfl)
    · exact one_pow 2
    · ext <;> simp [sq]

private noncomputable def unitaryToSL2Aux (q : unitary ℍ[ℝ]) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨toComplexMatrix q.1, by
    rw [det_toComplexMatrix, (mem_unitary_iff_normSq_eq_one q.1).mp q.2, Complex.ofReal_one]⟩

/-- Canonical injective group homomorphism `unitary ℍ[ℝ] →* SL(2, ℂ)` via `toComplexMatrix`. -/
noncomputable def unitaryToSL2Complex :
    unitary ℍ[ℝ] →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun := unitaryToSL2Aux
  map_one' := by ext i j; simp [unitaryToSL2Aux]
  map_mul' p q := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    change toComplexMatrix (p * q).1 = toComplexMatrix p.1 * toComplexMatrix q.1
    rw [Submonoid.coe_mul, map_mul]

@[simp]
private lemma coe_unitaryToSL2Complex (q : unitary ℍ[ℝ]) :
    (unitaryToSL2Complex q : Matrix (Fin 2) (Fin 2) ℂ) = toComplexMatrix q.1 := rfl

private lemma unitaryToSL2Complex_injective :
    Function.Injective unitaryToSL2Complex := fun _ _ h ↦
  Subtype.ext (toComplexMatrix_injective
    (congrArg (fun M : SL(2, ℂ) ↦ (M : Matrix (Fin 2) (Fin 2) ℂ)) h))

/-- Canonical group homomorphism `unitary ℍ[ℝ] →* PSL(2, ℂ)` composing `unitaryToSL2Complex` with
the quotient modulo `{±I}`. -/
noncomputable def unitaryToPSL2Complex :
    unitary ℍ[ℝ] →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℂ))).comp
    unitaryToSL2Complex

/-- The kernel of `unitaryToPSL2Complex` equals `{±1} = toSO3Hom.ker`. -/
theorem ker_unitaryToPSL2Complex :
    unitaryToPSL2Complex.ker = toSO3Hom.ker := by
  ext q
  rw [MonoidHom.mem_ker, mem_ker_toSO3Hom_iff, unitaryToPSL2Complex, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  have hmat : (unitaryToSL2Complex (-1) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((-1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [coe_unitaryToSL2Complex, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one, Unitary.coe_neg, OneMemClass.coe_one, map_neg, map_one]
  have hneg : unitaryToSL2Complex (-1) = -1 :=
    Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ congr_fun (congr_fun hmat i) j
  refine ⟨?_, ?_⟩
  · rintro (h1 | hm1)
    · left; exact unitaryToSL2Complex_injective (h1.trans unitaryToSL2Complex.map_one.symm)
    · right; exact unitaryToSL2Complex_injective (hm1.trans hneg.symm)
  · rintro (rfl | rfl)
    · left; exact unitaryToSL2Complex.map_one
    · right; exact hneg

end Quaternion

namespace Matrix.specialOrthogonalGroup

private noncomputable def liftToPSL2 :
    unitary ℍ[ℝ] ⧸ Quaternion.toSO3Hom.ker →*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  QuotientGroup.lift Quaternion.toSO3Hom.ker Quaternion.unitaryToPSL2Complex
    fun q hq ↦ by rwa [← Quaternion.ker_unitaryToPSL2Complex] at hq

/-- Canonical injective group homomorphism `SO(3) →* PSL(2, ℂ)` induced by descending
`Quaternion.unitaryToPSL2Complex` along `Quaternion.unitaryQuotientKerToSO3`. -/
noncomputable def toPSL2ComplexHom :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  liftToPSL2.comp Quaternion.unitaryQuotientKerToSO3.symm.toMonoidHom

/-- Compatibility of `toPSL2ComplexHom` with the double cover `Quaternion.toSO3Hom`. -/
@[simp]
theorem toPSL2ComplexHom_toSO3Hom (q : unitary ℍ[ℝ]) :
    toPSL2ComplexHom (Quaternion.toSO3Hom q) = Quaternion.unitaryToPSL2Complex q := by
  have hsymm : Quaternion.unitaryQuotientKerToSO3.symm.toMonoidHom (Quaternion.toSO3Hom q) =
      (q : unitary ℍ[ℝ] ⧸ Quaternion.toSO3Hom.ker) :=
    Quaternion.unitaryQuotientKerToSO3_symm_apply q
  rw [toPSL2ComplexHom, MonoidHom.comp_apply, hsymm, liftToPSL2, QuotientGroup.lift_mk]

/-- `toPSL2ComplexHom : SO(3) →* PSL(2, ℂ)` is injective. -/
theorem toPSL2ComplexHom_injective : Function.Injective toPSL2ComplexHom := by
  rw [injective_iff_map_eq_one]
  intro R hR
  obtain ⟨q, rfl⟩ := Quaternion.toSO3Hom_surjective R
  rw [toPSL2ComplexHom_toSO3Hom] at hR
  have hmem : q ∈ Quaternion.toSO3Hom.ker := by
    rw [← Quaternion.ker_unitaryToPSL2Complex]; exact hR
  exact hmem

/-! ### 2. Klein's Classification of Finite Subgroups of `SO(3)` -/

private lemma psl2_infty_stab_isCyclic {G : Type*} [Group G] [Finite G]
    (ψ : G →* PSL(2, ℂ)) (hψ : Function.Injective ψ)
    (hfix : ∀ g : G, ψ g • (∞ : OnePoint ℂ) = ∞) :
    IsCyclic G := by
  classical
  let sqDiagSL : TauCeti.SL2Borel ℂ →* ℂˣ :=
    { toFun := fun B ↦ (TauCeti.SL2Borel.diag B) ^ 2
      map_one' := by simp
      map_mul' := fun B₁ B₂ ↦ by rw [map_mul, mul_pow] }
  let fPSL : PSL(2, ℂ) → ℂˣ := fun p ↦ Quotient.liftOn' p
    (fun A : SL(2, ℂ) ↦ if hA : A ∈ TauCeti.SL2Borel ℂ then sqDiagSL ⟨A, hA⟩ else 1)
    (fun A B hAB ↦ by
      rw [QuotientGroup.leftRel_apply,
        Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hAB
      rcases hAB with heq | hneg
      · rw [inv_mul_eq_one.mp heq]
      · have hBA : B = -A := by
          calc B = A * (A⁻¹ * B) := (mul_inv_cancel_left A B).symm
            _ = A * (-1) := by rw [hneg]
            _ = -A := by simp
        rw [hBA]
        have hiff : -A ∈ TauCeti.SL2Borel ℂ ↔ A ∈ TauCeti.SL2Borel ℂ := by
          simp [TauCeti.SL2Borel.mem_iff]
        by_cases hA : A ∈ TauCeti.SL2Borel ℂ
        · have hmA : -A ∈ TauCeti.SL2Borel ℂ := hiff.mpr hA
          simp only [hA, hmA, ↓reduceDIte, sqDiagSL, MonoidHom.coe_mk, OneHom.coe_mk]
          have hd : TauCeti.SL2Borel.diag ⟨-A, hmA⟩ = -TauCeti.SL2Borel.diag ⟨A, hA⟩ := by
            ext; simp
          rw [hd, neg_sq]
        · have hmA : -A ∉ TauCeti.SL2Borel ℂ := fun hm ↦ hA (hiff.mp hm)
          simp [hA, hmA])
  have hfPSL_mk : ∀ (A : SL(2, ℂ)) (hA : A ∈ TauCeti.SL2Borel ℂ),
      fPSL (A : PSL(2, ℂ)) = sqDiagSL ⟨A, hA⟩ := fun A hA ↦ by
    change (if h : A ∈ TauCeti.SL2Borel ℂ then sqDiagSL ⟨A, h⟩ else 1) = sqDiagSL ⟨A, hA⟩
    simp only [hA, ↓reduceDIte]
  let sqDiagInf : MulAction.stabilizer PSL(2, ℂ) (∞ : OnePoint ℂ) →* ℂˣ :=
    { toFun := fun h ↦ fPSL h.1
      map_one' := (hfPSL_mk 1 (one_mem _)).trans (map_one sqDiagSL)
      map_mul' := fun h₁ h₂ ↦ by
        obtain ⟨A₁, hA₁_eq⟩ := QuotientGroup.mk_surjective h₁.1
        obtain ⟨A₂, hA₂_eq⟩ := QuotientGroup.mk_surjective h₂.1
        have h1_inf : (A₁ : PSL(2, ℂ)) • (∞ : OnePoint ℂ) = ∞ := hA₁_eq.symm ▸ h₁.2
        have h2_inf : (A₂ : PSL(2, ℂ)) • (∞ : OnePoint ℂ) = ∞ := hA₂_eq.symm ▸ h₂.2
        have hB₁ : A₁ ∈ TauCeti.SL2Borel ℂ := TauCeti.SL2Borel.mem_iff.mpr
          ((Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff A₁).mp h1_inf)
        have hB₂ : A₂ ∈ TauCeti.SL2Borel ℂ := TauCeti.SL2Borel.mem_iff.mpr
          ((Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff A₂).mp h2_inf)
        have hB₁₂ : A₁ * A₂ ∈ TauCeti.SL2Borel ℂ := mul_mem hB₁ hB₂
        change fPSL (h₁.1 * h₂.1) = fPSL h₁.1 * fPSL h₂.1
        rw [← hA₁_eq, ← hA₂_eq, ← QuotientGroup.mk_mul,
          hfPSL_mk _ hB₁₂, hfPSL_mk _ hB₁, hfPSL_mk _ hB₂]
        exact map_mul sqDiagSL ⟨A₁, hB₁⟩ ⟨A₂, hB₂⟩ }
  let φ : G →* ℂˣ := sqDiagInf.comp
    { toFun := fun g ↦ ⟨ψ g, hfix g⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ψ a b) }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ψ g)
    have hA_inf : (A : PSL(2, ℂ)) • (∞ : OnePoint ℂ) = ∞ := hA.symm ▸ hfix g
    have hB : A ∈ TauCeti.SL2Borel ℂ := TauCeti.SL2Borel.mem_iff.mpr
      ((Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff A).mp hA_inf)
    have hsq1 : (TauCeti.SL2Borel.diag ⟨A, hB⟩) ^ 2 = 1 := by
      have heval : fPSL (ψ g) = 1 := hg
      rw [← hA, hfPSL_mk A hB] at heval
      exact heval
    have h00_sq : ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ^ 2 = 1 := by
      have hv := congrArg Units.val hsq1
      simpa [Units.val_pow_eq_pow_val] using hv
    have hA10 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := TauCeti.SL2Borel.mem_iff.mp hB
    let A' : SL(2, ℂ) := if (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 then A else -A
    have hA'_mk : (A' : PSL(2, ℂ)) = ψ g := by
      dsimp only [A']; split_ifs
      · exact hA
      · rw [← hA]
        exact Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mpr (Or.inr (neg_neg A).symm)
    have hA'10 : (A' : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      dsimp only [A']; split_ifs <;> simp [hA10]
    have hA'00 : (A' : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
      rcases sq_eq_one_iff.mp h00_sq with h1 | hm1
      · simp [A', h1]
      · have hne : (-1 : ℂ) ≠ 1 := by norm_num
        simp [A', hm1, hne]
    have hA'11 : (A' : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
      have hdet := A'.fin_two_mul_sub_mul_eq_one
      rwa [hA'00, one_mul, hA'10, mul_zero, sub_zero] at hdet
    have hup : ψ g = Matrix.ProjectiveSpecialLinearGroup.upperRightHom
        ((A' : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
      rw [← hA'_mk]
      simpa [hA'00] using Matrix.ProjectiveSpecialLinearGroup.mk_eq_upperRightHom A' hA'10
        (hA'00.trans hA'11.symm)
    have h01 : (A' : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      by_contra hne
      have hpar : Matrix.ProjectiveSpecialLinearGroup.IsParabolic (ψ g) := by
        rw [hup]; exact Matrix.ProjectiveSpecialLinearGroup.isParabolic_upperRightHom_iff.mpr hne
      exact (orderOf_pos_iff.mpr (ψ.isOfFinOrder (isOfFinOrder_of_finite g))).ne'
        hpar.orderOf_eq_zero
    rw [h01, AddChar.map_zero_eq_one] at hup
    exact hψ (hup.trans (map_one ψ).symm)
  exact isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp φ) (Units.val_injective.comp hφ_inj)

private lemma psl2_point_stab_isCyclic {G : Type*} [Group G] [Finite G]
    (ψ : G →* PSL(2, ℂ)) (hψ : Function.Injective ψ) (x : OnePoint ℂ) :
    let _ : MulAction G (OnePoint ℂ) := MulAction.compHom (OnePoint ℂ) ψ
    IsCyclic (MulAction.stabilizer G x) := by
  classical
  let _ : MulAction G (OnePoint ℂ) := MulAction.compHom (OnePoint ℂ) ψ
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, ℂ) (∞ : OnePoint ℂ) x
  let ψ' : MulAction.stabilizer G x →* PSL(2, ℂ) :=
    ((MulAut.conj σ⁻¹).toMonoidHom.comp ψ).comp (MulAction.stabilizer G x).subtype
  have hψ'_inj : Function.Injective ψ' :=
    (MulAut.conj σ⁻¹).injective.comp (hψ.comp (MulAction.stabilizer G x).subtype_injective)
  refine psl2_infty_stab_isCyclic ψ' hψ'_inj fun c ↦ ?_
  simp only [ψ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
    MulAut.conj_apply]
  have hc : ψ c.1 • x = x := c.2
  rw [inv_inv, mul_smul, mul_smul, hσ, hc, ← hσ, inv_smul_smul]

private lemma mulEquiv_zmod_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    Nonempty (G ≃* Multiplicative (ZMod (Nat.card G))) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  exact ⟨(zmodMulEquivOfGenerator hg rfl).symm⟩

private lemma dihedral_of_index_two_pole {G : Type*} [Group G] [Finite G]
    (ψ : G →* PSL(2, ℂ)) (hψ : Function.Injective ψ)
    (hfix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy (OnePoint ℂ) (ψ g)) = 2)
    {x : OnePoint ℂ} (hx_nt : ∃ g : G, g ≠ 1 ∧ ψ g • x = x)
    (hidx2 : (@MulAction.stabilizer G (OnePoint ℂ) _ (MulAction.compHom (OnePoint ℂ) ψ) x).index =
      2) :
    ∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃* DihedralGroup n) := by
  classical
  let _ : MulAction G (OnePoint ℂ) := MulAction.compHom (OnePoint ℂ) ψ
  set C := MulAction.stabilizer G x
  have _ : IsCyclic C := psl2_point_stab_isCyclic ψ hψ x
  obtain ⟨g₀, hg₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  obtain ⟨g_wit, hg_wit1, hg_wit_fix⟩ := hx_nt
  have hn_ge2 : 2 ≤ Nat.card C := by
    have : Nontrivial C := ⟨1, ⟨g_wit, hg_wit_fix⟩, fun h ↦ hg_wit1 (congrArg Subtype.val h).symm⟩
    exact Finite.one_lt_card
  have hg₀_ne1 : (g₀ : G) ≠ 1 := fun h1 ↦ by
    have : g₀ = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hg₀_ord; omega
  have hg₀_fix : ψ g₀.1 • x = x := g₀.2
  have hF2 : Nat.card (MulAction.fixedBy (OnePoint ℂ) (ψ g₀.1)) = 2 := hfix2 g₀.1 hg₀_ne1
  have hnc2 : (MulAction.fixedBy (OnePoint ℂ) (ψ g₀.1)).ncard = 2 := by
    rwa [← Nat.card_coe_set_eq]
  obtain ⟨u, v, huv, hF_eq⟩ := Set.ncard_eq_two.mp hnc2
  have hx_in_F : x ∈ ({u, v} : Set (OnePoint ℂ)) := hF_eq ▸ hg₀_fix
  let y : OnePoint ℂ := if x = u then v else u
  have hxy : y ≠ x := by
    dsimp only [y]; split_ifs with hxu
    · subst hxu; exact huv.symm
    · rcases Set.mem_insert_iff.mp hx_in_F with h1 | h2
      · exact absurd h1 hxu
      · rw [Set.mem_singleton_iff.mp h2]; exact huv
  have hF_pair : MulAction.fixedBy (OnePoint ℂ) (ψ g₀.1) = {x, y} := by
    rw [hF_eq]; dsimp only [y]
    rcases Set.mem_insert_iff.mp hx_in_F with rfl | hxv
    · simp
    · rw [Set.mem_singleton_iff.mp hxv]
      ext z; simp [huv.symm, or_comm]
  have hzpow_fix : ∀ (k : ℤ) (w : OnePoint ℂ), ψ g₀.1 • w = w → ψ (g₀.1 ^ k) • w = w := by
    have hpow : ∀ (m : ℕ) (w : OnePoint ℂ), ψ g₀.1 • w = w → ψ (g₀.1 ^ m) • w = w := by
      intro m w hw
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', map_mul, mul_smul, ih, hw]
    intro k w hw
    cases k with
    | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow m w hw
    | negSucc m =>
        rw [zpow_negSucc, map_inv, inv_smul_eq_iff]
        exact (hpow (m + 1) w hw).symm
  have hC_fix_y : ∀ c ∈ C, ψ c • y = y := by
    have hzC : Subgroup.zpowers g₀ = ⊤ :=
      Subgroup.eq_of_le_of_card_ge le_top (by rw [Nat.card_zpowers, hg₀_ord, Subgroup.card_top])
    intro c hc
    have hcz : (⟨c, hc⟩ : C) ∈ Subgroup.zpowers g₀ := by rw [hzC]; trivial
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hcz
    have hck : c = g₀.1 ^ k := (congrArg Subtype.val hk).symm
    rw [hck]
    exact hzpow_fix k y (by rw [← MulAction.mem_fixedBy, hF_pair]; simp)
  have hC_ne_top : C ≠ ⊤ := fun ht ↦ by rw [ht, Subgroup.index_top] at hidx2; omega
  obtain ⟨τ, hτC⟩ : ∃ τ : G, τ ∉ C := by
    by_contra hall; push Not at hall
    exact hC_ne_top (eq_top_iff.mpr fun g _ ↦ hall g)
  have hC_norm : C.Normal := Subgroup.normal_of_index_eq_two hidx2
  have hswap : ∀ γ : G, γ ∉ C → ψ γ • x = y := fun γ hγC ↦ by
    have hc2_mem : γ * g₀.1 * γ⁻¹ ∈ C := hC_norm.conj_mem g₀.1 g₀.2 γ
    have hc2_ne1 : γ * g₀.1 * γ⁻¹ ≠ 1 := fun h1 ↦ hg₀_ne1 <| by
      calc g₀.1 = γ⁻¹ * (γ * g₀.1 * γ⁻¹) * γ := by group
        _ = 1 := by rw [h1]; group
    have hfix2_sub : ({x, y} : Set (OnePoint ℂ)) ⊆
        MulAction.fixedBy (OnePoint ℂ) (ψ (γ * g₀.1 * γ⁻¹)) := by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hwy
      · exact hc2_mem
      · rw [Set.mem_singleton_iff.mp hwy]; exact hC_fix_y _ hc2_mem
    have hfix2_eq : MulAction.fixedBy (OnePoint ℂ) (ψ (γ * g₀.1 * γ⁻¹)) = {x, y} := by
      have hfin' : (MulAction.fixedBy (OnePoint ℂ) (ψ (γ * g₀.1 * γ⁻¹))).Finite :=
        Nat.finite_of_card_ne_zero (by rw [hfix2 _ hc2_ne1]; decide)
      exact (Set.eq_of_subset_of_ncard_le hfix2_sub
        (by rw [Set.ncard_pair hxy.symm, ← Nat.card_coe_set_eq, hfix2 _ hc2_ne1]) hfin').symm
    have h_in : ψ γ • x ∈ ({x, y} : Set (OnePoint ℂ)) := by
      rw [← hfix2_eq, MulAction.mem_fixedBy, map_mul, map_mul, map_inv, mul_smul, mul_smul,
        inv_smul_smul, hg₀_fix]
    rcases Set.mem_insert_iff.mp h_in with hxx | hxy'
    · exact absurd hxx hγC
    · exact Set.mem_singleton_iff.mp hxy'
  have hτ_x : ψ τ • x = y := hswap τ hτC
  have hτ_y : ψ τ • y = x := by
    have hτinv_x : ψ τ⁻¹ • x = y := hswap τ⁻¹ (fun h ↦ hτC (inv_inv τ ▸ C.inv_mem h))
    rw [map_inv, inv_smul_eq_iff] at hτinv_x
    exact hτinv_x.symm
  obtain ⟨gGL, hgGL_det, hgGL_0, hgGL_inf⟩ := OnePoint.exists_smul_zero_infty_eq hxy
  let Mσ : SL(2, ℂ) := ⟨(gGL : Matrix (Fin 2) (Fin 2) ℂ), hgGL_det⟩
  let σ : PSL(2, ℂ) := (Mσ : PSL(2, ℂ))
  have hσ0 : σ • ((0 : ℂ) : OnePoint ℂ) = y := by
    change (Mσ : GL (Fin 2) ℂ) • ((0 : ℂ) : OnePoint ℂ) = y
    have hM : (Mσ : GL (Fin 2) ℂ) = gGL := Units.ext rfl
    rw [hM, hgGL_0]
  have hσinf : σ • (∞ : OnePoint ℂ) = x := by
    change (Mσ : GL (Fin 2) ℂ) • (∞ : OnePoint ℂ) = x
    have hM : (Mσ : GL (Fin 2) ℂ) = gGL := Units.ext rfl
    rw [hM, hgGL_inf]
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (σ⁻¹ * ψ τ * σ)
  have hB_inf : (B : PSL(2, ℂ)) • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hB, mul_smul, mul_smul, hσinf, hτ_x, ← hσ0, inv_smul_smul]
  have hB_0 : (B : PSL(2, ℂ)) • ((0 : ℂ) : OnePoint ℂ) = ∞ := by
    rw [hB, mul_smul, mul_smul, hσ0, hτ_y, ← hσinf, inv_smul_smul]
  have hB00 : (B : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
    obtain ⟨_, h⟩ := (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff.mp hB_inf)
    simpa using h
  have hB11 : (B : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 :=
    Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff B |>.mp hB_0
  have hB_det : -(B : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
    have hd := B.fin_two_mul_sub_mul_eq_one
    rw [hB00, hB11, zero_mul] at hd; linear_combination hd
  have hB_sq : B ^ 2 = -1 := by
    apply Subtype.ext
    rw [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hB00, hB11] <;> linear_combination -hB_det
  have hτ2 : τ ^ 2 = 1 := by
    have h1 : σ⁻¹ * ψ (τ ^ 2) * σ = 1 := by
      calc σ⁻¹ * ψ (τ ^ 2) * σ = (σ⁻¹ * ψ τ * σ) ^ 2 := by rw [map_pow, sq, sq]; group
        _ = ((B ^ 2 : SL(2, ℂ)) : PSL(2, ℂ)) := by rw [← hB, QuotientGroup.mk_pow]
        _ = 1 := by
            rw [hB_sq, QuotientGroup.eq_one_iff]
            exact Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl)
    have hψ1 : ψ (τ ^ 2) = 1 := by
      calc ψ (τ ^ 2) = σ * (σ⁻¹ * ψ (τ ^ 2) * σ) * σ⁻¹ := by group
        _ = 1 := by rw [h1]; group
    exact hψ (hψ1.trans (map_one ψ).symm)
  have hconj : ∀ c ∈ C, τ * c * τ⁻¹ = c⁻¹ := fun c hc ↦ by
    have hc_fix : ψ c • x = x := hc
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (σ⁻¹ * ψ c * σ)
    have hA_inf : (A : PSL(2, ℂ)) • (∞ : OnePoint ℂ) = ∞ := by
      rw [hA, mul_smul, mul_smul, hσinf, hc_fix, ← hσinf, inv_smul_smul]
    have hA_0 : (A : PSL(2, ℂ)) • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [hA, mul_smul, mul_smul, hσ0, hC_fix_y c hc, ← hσ0, inv_smul_smul]
    have hA10 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
      (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff A).mp hA_inf
    have hA01 : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      obtain ⟨_, h⟩ := Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff.mp hA_0
      simpa using h
    have hAdet : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
      have hd := A.fin_two_mul_sub_mul_eq_one
      rwa [hA01, zero_mul, sub_zero] at hd
    have hB_inv : B⁻¹ = -B :=
      inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, hB_sq, neg_neg])
    have hB_conj : B * A * B⁻¹ = A⁻¹ := by
      rw [hB_inv]
      apply eq_inv_of_mul_eq_one_left
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.SpecialLinearGroup.coe_one]
      ext i j; fin_cases i <;> fin_cases j
      · suffices -((B : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
            (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 by
          simpa [Matrix.mul_apply, Fin.sum_univ_two, hA10, hA01, hB00, hB11] using this
        calc -((B : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
                (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0
            = (-(B : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
                ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
                ring
          _ = 1 := by rw [hB_det, hAdet, one_mul]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hA10, hA01, hB00, hB11]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hA10, hA01, hB00, hB11]
      · suffices -((B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
            (B : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 by
          simpa [Matrix.mul_apply, Fin.sum_univ_two, hA10, hA01, hB00, hB11] using this
        calc -((B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
                (B : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1
            = (-(B : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
                ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
                ring
          _ = 1 := by rw [hB_det, hAdet, one_mul]
    have hpsl : σ⁻¹ * ψ (τ * c * τ⁻¹) * σ = σ⁻¹ * ψ c⁻¹ * σ := by
      calc σ⁻¹ * ψ (τ * c * τ⁻¹) * σ
          = (σ⁻¹ * ψ τ * σ) * (σ⁻¹ * ψ c * σ) * (σ⁻¹ * ψ τ * σ)⁻¹ := by
              rw [map_mul, map_mul, map_inv]; group
        _ = ((B * A * B⁻¹ : SL(2, ℂ)) : PSL(2, ℂ)) := by
              rw [← hB, ← hA, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        _ = (A⁻¹ : PSL(2, ℂ)) := by rw [hB_conj, QuotientGroup.mk_inv]
        _ = σ⁻¹ * ψ c⁻¹ * σ := by rw [hA, map_inv]; group
    have hψ_eq : ψ (τ * c * τ⁻¹) = ψ c⁻¹ := by
      calc ψ (τ * c * τ⁻¹) = σ * (σ⁻¹ * ψ (τ * c * τ⁻¹) * σ) * σ⁻¹ := by group
        _ = σ * (σ⁻¹ * ψ c⁻¹ * σ) * σ⁻¹ := by rw [hpsl]
        _ = ψ c⁻¹ := by group
    exact hψ hψ_eq
  exact ⟨Nat.card C, hn_ge2, DihedralGroup.mulEquiv_of_index_two_isCyclic hidx2 hτC hτ2 hconj⟩

private lemma three_reciprocals_platonic {N n₁ n₂ n₃ : ℕ}
    (h2₁ : 2 ≤ n₁) (hle₁ : n₁ ≤ n₂) (hle₂ : n₂ ≤ n₃) (hNpos : 0 < N) (hneq : N ≠ 2 * n₃)
    (hsum : (1 : ℚ) / n₁ + 1 / n₂ + 1 / n₃ = 1 + 2 / N) :
    (N = 12 ∧ n₁ = 2 ∧ n₂ = 3 ∧ n₃ = 3) ∨
    (N = 24 ∧ n₁ = 2 ∧ n₂ = 3 ∧ n₃ = 4) ∨
    (N = 60 ∧ n₁ = 2 ∧ n₂ = 3 ∧ n₃ = 5) := by
  have hNne : (N : ℚ) ≠ 0 := by positivity
  have hgt1 : (1 : ℚ) < 1 / n₁ + 1 / n₂ + 1 / n₃ := by
    have : (0 : ℚ) < 2 / N := by positivity
    linarith
  have hn₁ : n₁ = 2 := by
    by_contra hne; have hge : 3 ≤ n₁ := by omega
    have h1 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge : (3 : ℚ) ≤ n₁)
    have h2 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast hge.trans hle₁ : (3 : ℚ) ≤ n₂)
    have h3 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast hge.trans (hle₁.trans hle₂) : (3 : ℚ) ≤ n₃)
    linarith
  subst hn₁
  have hn₂_cases : n₂ = 2 ∨ n₂ = 3 := by
    by_contra hne; have hge : 4 ≤ n₂ := by omega
    have h2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge : (4 : ℚ) ≤ n₂)
    have h3 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast hge.trans hle₂ : (4 : ℚ) ≤ n₃)
    have h2' : (1 : ℚ) / (2 : ℕ) = 1 / 2 := by norm_num
    linarith
  rcases hn₂_cases with rfl | rfl
  · norm_num at hsum
    have hn₃_ne : (n₃ : ℚ) ≠ 0 := by positivity
    have hEq : (N : ℚ) = 2 * (n₃ : ℚ) := by field_simp [hn₃_ne, hNne] at hsum; linarith
    exact absurd (by exact_mod_cast hEq) hneq
  · have hn₃_cases : n₃ = 3 ∨ n₃ = 4 ∨ n₃ = 5 := by
      by_contra hne; have hge : 6 ≤ n₃ := by omega
      have h3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge : (6 : ℚ) ≤ n₃)
      have h2' : (1 : ℚ) / (2 : ℕ) + 1 / (3 : ℕ) = 5 / 6 := by norm_num
      linarith
    rcases hn₃_cases with rfl | rfl | rfl
    · left; refine ⟨?_, rfl, rfl, rfl⟩
      exact_mod_cast (show (N : ℚ) = 12 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
    · right; left; refine ⟨?_, rfl, rfl, rfl⟩
      exact_mod_cast (show (N : ℚ) = 24 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
    · right; right; refine ⟨?_, rfl, rfl, rfl⟩
      exact_mod_cast (show (N : ℚ) = 60 by norm_num at hsum; field_simp [hNne] at hsum; linarith)

private lemma not_normal_zpowers_of_index_gt_two {G S : Type*} [Group G] [Finite G] [Finite S]
    [MulAction G S] (hS_fix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy S g) = 2)
    (hidx_gt2 : ∀ x : S, 2 < (MulAction.stabilizer G x).index)
    {z : G} (hz1 : z ≠ 1) (hnorm : (Subgroup.zpowers z).Normal) : False := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype S := Fintype.ofFinite S
  have hF2 : Nat.card (MulAction.fixedBy S z) = 2 := hS_fix2 z hz1
  obtain ⟨x, hxF⟩ : (MulAction.fixedBy S z).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty] at hF2; omega
  have hzpow_fix : ∀ (k : ℤ) {w : S}, z • w = w → (z ^ k) • w = w := by
    have hp : ∀ (m : ℕ) {w : S}, z • w = w → (z ^ m) • w = w := fun m {w} hw ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', mul_smul, ih, hw]
    intro k w hw
    cases k with
    | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hp m hw
    | negSucc m => rw [zpow_negSucc, inv_smul_eq_iff]; exact (hp (m + 1) hw).symm
  have horb_sub : MulAction.orbit G x ⊆ MulAction.fixedBy S z := by
    rintro _ ⟨g, rfl⟩
    have hconj : g⁻¹ * z * g ∈ Subgroup.zpowers z := by
      have := hnorm.conj_mem z (Subgroup.mem_zpowers z) g⁻¹; simpa using this
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
    have hzk : (z ^ k) • x = x := hzpow_fix k hxF
    rw [hk] at hzk
    change z • (g • x) = g • x
    calc z • (g • x) = g • ((g⁻¹ * z * g) • x) := by rw [mul_smul, mul_smul, smul_inv_smul]
      _ = g • x := by rw [hzk]
  have horb_le2 : Nat.card (MulAction.orbit G x) ≤ 2 := by
    rw [Nat.card_coe_set_eq]
    rw [Nat.card_coe_set_eq] at hF2
    exact (Set.ncard_le_ncard horb_sub (Set.toFinite _)).trans_eq hF2
  have hidx_eq : (MulAction.stabilizer G x).index = Nat.card (MulAction.orbit G x) := by
    have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
    have h2 := (MulAction.stabilizer G x).card_mul_index
    rw [← Nat.card_eq_fintype_card (α := MulAction.orbit G x),
      ← Nat.card_eq_fintype_card (α := MulAction.stabilizer G x),
      ← Nat.card_eq_fintype_card (α := G)] at h1
    have hpos : 0 < Nat.card (MulAction.stabilizer G x) := Nat.card_pos
    nlinarith
  have hgt := hidx_gt2 x
  omega

private lemma platonic_of_all_stab_index_gt_two {G S : Type*} [Group G] [Finite G] [Finite S]
    [MulAction G S] (hG2 : 2 ≤ Nat.card G)
    (hS_fix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy S g) = 2)
    (hS_act : ∀ x : S, ∃ g : G, g ≠ 1 ∧ g • x = x)
    (hidx_gt2 : ∀ x : S, 2 < (MulAction.stabilizer G x).index) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
    Nonempty (G ≃* Equiv.Perm (Fin 4)) ∨
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype S := Fintype.ofFinite S
  let Ω := Quotient (MulAction.orbitRel G S)
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hG2_ft : 2 ≤ Fintype.card G := by rwa [← Nat.card_eq_fintype_card]
  have hform := Matrix.SpecialLinearGroup.burnside_generalized_orbit_formula
    (G := G) (X := S) ∅ (by simp) (by simp) (fun g hg _ ↦ hS_fix2 g hg)
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hform
  have hstab_ge2 : ∀ ω : Ω, 2 ≤ Nat.card (MulAction.stabilizer G ω.out) := fun ω ↦ by
    obtain ⟨g, hg1, hgx⟩ := hS_act ω.out
    have : Nontrivial (MulAction.stabilizer G ω.out) :=
      ⟨⟨1, one_mem _⟩, ⟨g, hgx⟩, fun h ↦ hg1 (congrArg Subtype.val h).symm⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hstab_pos : ∀ ω : Ω, 0 < Nat.card (MulAction.stabilizer G ω.out) := fun ω ↦ by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hstab_lt_G : ∀ ω : Ω, Nat.card (MulAction.stabilizer G ω.out) < Fintype.card G := fun ω ↦ by
    have := Subgroup.card_mul_index (MulAction.stabilizer G ω.out)
    rw [Nat.card_eq_fintype_card (α := G)] at this
    have := hidx_gt2 ω.out; have := hstab_pos ω; nlinarith
  have hstab_not_half : ∀ ω : Ω,
      Fintype.card G ≠ 2 * Nat.card (MulAction.stabilizer G ω.out) := fun ω h2 ↦ by
    have := Subgroup.card_mul_index (MulAction.stabilizer G ω.out)
    rw [Nat.card_eq_fintype_card (α := G), h2] at this
    have := hidx_gt2 ω.out; have := hstab_pos ω; nlinarith
  have hΩ_le3 : Fintype.card Ω ≤ 3 := by
    have hsum_ge : (Fintype.card Ω : ℚ) / 2 ≤
        ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) := by
      calc (Fintype.card Ω : ℚ) / 2 = ∑ _ω : Ω, (1 / 2 : ℚ) := by simp [div_eq_mul_inv]
        _ ≤ _ := Finset.sum_le_sum fun ω _ ↦ by
            have h2 : (2 : ℚ) ≤ Nat.card (MulAction.stabilizer G ω.out) := by
              exact_mod_cast hstab_ge2 ω
            linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h2]
    have hpos : (0 : ℚ) < 2 / (Fintype.card G : ℚ) := by
      have := Fintype.card_pos (α := G); positivity
    have : Fintype.card Ω < 4 := by exact_mod_cast (show (Fintype.card Ω : ℚ) < 4 by linarith)
    omega
  have hΩ_ge2 : 2 ≤ Fintype.card Ω := by
    by_contra hlt2; push Not at hlt2
    have h1_le : (1 : ℚ) ≤ (2 : ℚ) - 2 / (Fintype.card G : ℚ) := by
      have : (2 : ℚ) ≤ Fintype.card G := by exact_mod_cast hG2_ft
      linarith [(div_le_one (by linarith : (0 : ℚ) < Fintype.card G)).mpr this]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : Fintype.card Ω ≤ 1) with h0 | h1
    · have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp h0
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hform; linarith
    · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq h1
      have hsum1 : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) =
          1 - 1 / (Nat.card (MulAction.stabilizer G (e.symm 0).out) : ℚ) := by
        rw [← Equiv.sum_comp e.symm, Fin.sum_univ_one]
      have hpos : (0 : ℚ) < 1 / (Nat.card (MulAction.stabilizer G (e.symm 0).out) : ℚ) := by
        have := hstab_pos (e.symm 0); positivity
      linarith
  have hΩ3 : Fintype.card Ω = 3 := by
    rcases (show Fintype.card Ω = 2 ∨ Fintype.card Ω = 3 by omega) with h2 | h3
    · exfalso; obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq h2
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two] at hform
      have hlt0 := one_div_lt_one_div_of_lt (by exact_mod_cast hstab_pos (e.symm 0))
        (by exact_mod_cast hstab_lt_G (e.symm 0) : (Nat.card _ : ℚ) < Fintype.card G)
      have hlt1 := one_div_lt_one_div_of_lt (by exact_mod_cast hstab_pos (e.symm 1))
        (by exact_mod_cast hstab_lt_G (e.symm 1) : (Nat.card _ : ℚ) < Fintype.card G)
      linarith [show (2 : ℚ) / Fintype.card G = 1 / Fintype.card G + 1 / Fintype.card G by ring]
    · exact h3
  obtain ⟨e₀⟩ := Fintype.truncEquivFinOfCardEq hΩ3
  have hex_sorted : ∃ (e : Ω ≃ Fin 3),
      Nat.card (MulAction.stabilizer G (e.symm 0).out) ≤
        Nat.card (MulAction.stabilizer G (e.symm 1).out) ∧
      Nat.card (MulAction.stabilizer G (e.symm 1).out) ≤
        Nat.card (MulAction.stabilizer G (e.symm 2).out) := by
    let f : Fin 3 → ℕ := fun i ↦ Nat.card (MulAction.stabilizer G (e₀.symm i).out)
    have hsort3 : ∃ σ : Equiv.Perm (Fin 3), f (σ 0) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 2) := by
      rcases le_total (f 0) (f 1) with h01 | h10
      · rcases le_total (f 1) (f 2) with h12 | h21
        · exact ⟨1, h01, h12⟩
        · rcases le_total (f 0) (f 2) with h02 | h20
          · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
            · rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide,
                show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide]; exact h02
            · rw [show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide,
                show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide]; exact h21
          · refine ⟨(Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2), ?_, ?_⟩
            · rw [show ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 0 = 2 by decide,
                show ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 1 = 0 by decide]; exact h20
            · rw [show ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 1 = 0 by decide,
                show ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 2 = 1 by decide]; exact h01
      · rcases le_total (f 0) (f 2) with h02 | h20
        · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
          · rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide,
              show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide]; exact h10
          · rw [show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide,
              show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]; exact h02
        · rcases le_total (f 1) (f 2) with h12 | h21
          · refine ⟨(Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1), ?_, ?_⟩
            · rw [show ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 0 = 1 by decide,
                show ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 2 by decide]; exact h12
            · rw [show ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 2 by decide,
                show ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 2 = 0 by decide]; exact h20
          · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
            · rw [show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide,
                show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]; exact h21
            · rw [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
                show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide]; exact h10
    obtain ⟨σ, h1, h2⟩ := hsort3
    exact ⟨e₀.trans σ.symm, h1, h2⟩
  obtain ⟨e, hle01, hle12⟩ := hex_sorted
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_three] at hform
  have hcases := three_reciprocals_platonic (hstab_ge2 (e.symm 0)) hle01 hle12 Fintype.card_pos
    (hstab_not_half (e.symm 2)) (by linarith)
  have hcardG_eq : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  rcases hcases with ⟨h12, _, hn₂, _⟩ | ⟨h24, _, _, _⟩ | ⟨h60, hn₁, hn₂, hn₃⟩
  · left
    have hcardG : Nat.card G = 12 := hcardG_eq.trans h12
    let x := (e.symm 1).out
    have horb4 : Nat.card (MulAction.orbit G x) = 4 := by
      have hm := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
      rw [← Nat.card_eq_fintype_card (α := MulAction.orbit G x),
        ← Nat.card_eq_fintype_card (α := MulAction.stabilizer G x), h12, hn₂] at hm
      omega
    refine Equiv.Perm.mulEquiv_alternating_fin_four_of_card_twelve_orbit_four hcardG horb4
      fun g hg1 ↦ ?_
    let fInj : MulAction.fixedBy (MulAction.orbit G x) g → MulAction.fixedBy S g :=
      fun ⟨y, hy⟩ ↦ ⟨y.1, congrArg Subtype.val hy⟩
    have hfInj : Function.Injective fInj := by
      rintro ⟨⟨y₁, hy₁⟩, hgy₁⟩ ⟨⟨y₂, hy₂⟩, hgy₂⟩ h
      have hv : y₁ = y₂ := congrArg Subtype.val h
      subst hv; rfl
    exact (Nat.card_le_card_of_injective fInj hfInj).trans_eq (hS_fix2 g hg1)
  · right; left
    have hcardG : Nat.card G = 24 := hcardG_eq.trans h24
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let P₀ : Sylow 3 G := Classical.arbitrary (Sylow 3 G)
    have hP₀_card : Nat.card P₀ = 3 := by
      rw [P₀.card_eq_multiplicity, hcardG]
      have hf : (24 : ℕ).factorization 3 = 1 := by
        rw [show (24 : ℕ) = 3 ^ 1 * 8 by decide,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide)]
      rw [hf, pow_one]
    have hidx3 : (P₀ : Subgroup G).index = 8 := by
      have hm := (P₀ : Subgroup G).card_mul_index; rw [hP₀_card, hcardG] at hm; omega
    have hdvd8 : Nat.card (Sylow 3 G) ∣ 8 := hidx3 ▸ P₀.card_dvd_index
    have hmod3 : Nat.card (Sylow 3 G) % 3 = 1 := card_sylow_modEq_one 3 G
    have hne1 : Nat.card (Sylow 3 G) ≠ 1 := fun h1 ↦ by
      have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp h1).1
      have hnormP : (P₀ : Subgroup G).Normal := P₀.normal_of_subsingleton
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P₀) 3 ⟨1, by rw [hP₀_card, mul_one]⟩
      have hzG : orderOf (z : G) = 3 :=
        (orderOf_injective (P₀ : Subgroup G).subtype Subtype.val_injective z).trans hz
      have hz_ne1 : (z : G) ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hzG; omega
      have hzp_eq : Subgroup.zpowers (z : G) = (P₀ : Subgroup G) :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.2)
          (by rw [Nat.card_zpowers, hzG]; exact hP₀_card.le)
      rw [← hzp_eq] at hnormP
      exact not_normal_zpowers_of_index_gt_two hS_fix2 hidx_gt2 hz_ne1 hnormP
    have hsyl4 : Nat.card (Sylow 3 G) = 4 := by
      have hpos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
      have hle8 : Nat.card (Sylow 3 G) ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
      interval_cases Nat.card (Sylow 3 G) <;>
        first | rfl | exact absurd rfl hne1 | (exfalso; revert hdvd8 hmod3; decide)
    refine Equiv.Perm.mulEquiv_perm_fin_four_of_card_twenty_four_sylow_three hcardG hsyl4
      fun z hz2 hz_cent ↦ ?_
    have hz_ne1 : z ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hz2; omega
    have hz_norm : (Subgroup.zpowers z).Normal :=
      ⟨fun x hx g ↦ by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have hcomm : g * z = z * g := Subgroup.mem_center_iff.mp hz_cent g
        have hgk : g * z ^ k * g⁻¹ = z ^ k := by
          calc g * z ^ k * g⁻¹ = MulAut.conj g (z ^ k) := rfl
            _ = (MulAut.conj g z) ^ k := map_zpow (MulAut.conj g) z k
            _ = z ^ k := by simp [MulAut.conj_apply, hcomm]
        rw [hgk]; exact ⟨k, rfl⟩⟩
    exact not_normal_zpowers_of_index_gt_two hS_fix2 hidx_gt2 hz_ne1 hz_norm
  · right; right
    have hcardG : Nat.card G = 60 := hcardG_eq.trans h60
    refine Equiv.Perm.mulEquiv_alternating_fin_five_of_card_sixty_prime_orders hcardG
      fun g hg1 ↦ ?_
    have hF2 : Nat.card (MulAction.fixedBy S g) = 2 := hS_fix2 g hg1
    obtain ⟨x, hxg⟩ : (MulAction.fixedBy S g).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty] at hF2; omega
    let ω : Ω := Quotient.mk'' x
    obtain ⟨c, hc⟩ : ∃ c : G, c • x = ω.out := Quotient.exact' (Quotient.out_eq' ω)
    have hstab_card_eq :
        Nat.card (MulAction.stabilizer G x) = Nat.card (MulAction.stabilizer G ω.out) := by
      rw [← hc, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      exact Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj c) _).toEquiv
    have hord_dvd : orderOf g ∣ Nat.card (MulAction.stabilizer G ω.out) := by
      rw [← hstab_card_eq]
      have hd := orderOf_dvd_natCard (⟨g, hxg⟩ : MulAction.stabilizer G x)
      have heq : orderOf g = orderOf (⟨g, hxg⟩ : MulAction.stabilizer G x) :=
        orderOf_injective (MulAction.stabilizer G x).subtype Subtype.val_injective ⟨g, hxg⟩
      rwa [heq]
    have hω_cases : ω = e.symm 0 ∨ ω = e.symm 1 ∨ ω = e.symm 2 := by
      have hi : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases hi (e ω) with h0 | h1 | h2
      · left; exact (e.symm_apply_apply ω).symm.trans (congrArg e.symm h0)
      · right; left; exact (e.symm_apply_apply ω).symm.trans (congrArg e.symm h1)
      · right; right; exact (e.symm_apply_apply ω).symm.trans (congrArg e.symm h2)
    have hord_ne1 : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hg1
    rcases hω_cases with hω | hω | hω
    · rw [hω, hn₁] at hord_dvd
      left; exact (Nat.prime_two.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
    · rw [hω, hn₂] at hord_dvd
      right; left; exact (Nat.prime_three.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
    · rw [hω, hn₃] at hord_dvd
      right; right; exact (Nat.prime_five.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1

/-- **Klein's classification of finite subgroups of `SO(3)`**: every finite subgroup `G ≤ SO(3)` is
isomorphic to a cyclic group `Multiplicative (ZMod n)` (`n ≥ 1`), a dihedral group
`DihedralGroup n` (`n ≥ 2`), the tetrahedral group `alternatingGroup (Fin 4)`, the octahedral group
`Equiv.Perm (Fin 4)`, or the icosahedral group `alternatingGroup (Fin 5)`. -/
theorem klein_finite_subgroup_classification
    (G : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) [Finite G] :
    (∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod n))) ∨
    (∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃* DihedralGroup n)) ∨
    Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
    Nonempty (G ≃* Equiv.Perm (Fin 4)) ∨
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  have hpos : 1 ≤ Nat.card G := Nat.card_pos
  by_cases hG1 : Nat.card G = 1
  · left
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG1).1
    have : IsCyclic G := isCyclic_of_subsingleton
    exact ⟨Nat.card G, hpos, mulEquiv_zmod_of_isCyclic⟩
  · have hG2 : 2 ≤ Nat.card G := by omega
    let ψ : G →* PSL(2, ℂ) := toPSL2ComplexHom.comp G.subtype
    have hψ_inj : Function.Injective ψ := toPSL2ComplexHom_injective.comp G.subtype_injective
    have hfix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy (OnePoint ℂ) (ψ g)) = 2 := by
      intro g hg1
      have hψg_ne1 : ψ g ≠ 1 := fun h1 ↦ hg1 (hψ_inj (h1.trans (map_one ψ).symm))
      have hnpar : ¬ Matrix.ProjectiveSpecialLinearGroup.IsParabolic (ψ g) := fun hpar ↦
        (orderOf_pos_iff.mpr (ψ.isOfFinOrder (isOfFinOrder_of_finite g))).ne' hpar.orderOf_eq_zero
      exact (Matrix.SpecialLinearGroup.natCard_fixedBy_eq_one_or_two_algClosed hψg_ne1).2 hnpar
    let Sset : Set (OnePoint ℂ) := {x : OnePoint ℂ | ∃ g : G, g ≠ 1 ∧ ψ g • x = x}
    have hS_fin : Sset.Finite := by
      let _ : Fintype {g : G // g ≠ 1} := Fintype.ofFinite _
      have heq : Sset = ⋃ g : {g : G // g ≠ 1}, MulAction.fixedBy (OnePoint ℂ) (ψ g.1) := by
        ext x; simp [Sset, MulAction.mem_fixedBy]
      rw [heq]
      exact Set.finite_iUnion fun g ↦
        Nat.finite_of_card_ne_zero (by rw [hfix2 g.1 g.2]; decide)
    let _ : Finite Sset := hS_fin.to_subtype
    let instActS : MulAction G Sset :=
      { smul := fun h x ↦ ⟨ψ h • x.1, by
          obtain ⟨g, hg1, hgx⟩ := x.2
          refine ⟨h * g * h⁻¹, fun hc ↦ hg1 (by
            calc g = h⁻¹ * (h * g * h⁻¹) * h := by group
              _ = 1 := by rw [hc]; group), ?_⟩
          rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul, hgx]⟩
        one_smul := fun x ↦ Subtype.ext (by change ψ 1 • x.1 = x.1; rw [map_one, one_smul])
        mul_smul := fun a b x ↦ Subtype.ext (by
          change ψ (a * b) • x.1 = ψ a • (ψ b • x.1); rw [map_mul, mul_smul]) }
    let _ : MulAction G Sset := instActS
    let _ : MulAction G (OnePoint ℂ) := MulAction.compHom (OnePoint ℂ) ψ
    have hstab_eq : ∀ x : Sset, MulAction.stabilizer G x = MulAction.stabilizer G x.1 := fun x ↦ by
      ext g; exact Subtype.ext_iff
    have hS_fix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy Sset g) = 2 := fun g hg1 ↦ by
      let eqF : MulAction.fixedBy Sset g ≃ MulAction.fixedBy (OnePoint ℂ) (ψ g) :=
        { toFun := fun y ↦ ⟨y.1.1, congrArg Subtype.val y.2⟩
          invFun := fun z ↦ ⟨⟨z.1, ⟨g, hg1, z.2⟩⟩, Subtype.ext z.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Nat.card_congr eqF).trans (hfix2 g hg1)
    have hS_act : ∀ x : Sset, ∃ g : G, g ≠ 1 ∧ g • x = x := fun x ↦ by
      obtain ⟨g, hg1, hgx⟩ := x.2
      exact ⟨g, hg1, Subtype.ext hgx⟩
    by_cases hidx1 : ∃ x : Sset, (MulAction.stabilizer G x).index = 1
    · left
      obtain ⟨x, hx1⟩ := hidx1
      have htop : MulAction.stabilizer G x.1 = ⊤ := by
        rw [← hstab_eq x]; exact Subgroup.index_eq_one.mp hx1
      have hcyc_stab : IsCyclic (MulAction.stabilizer G x.1) :=
        psl2_point_stab_isCyclic ψ hψ_inj x.1
      have eqTop : MulAction.stabilizer G x.1 ≃* G :=
        (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
      have : IsCyclic G := eqTop.isCyclic.mp hcyc_stab
      exact ⟨Nat.card G, hpos, mulEquiv_zmod_of_isCyclic⟩
    · by_cases hidx2 : ∃ x : Sset, (MulAction.stabilizer G x).index = 2
      · right; left
        obtain ⟨x, hx2⟩ := hidx2
        rw [hstab_eq x] at hx2
        exact dihedral_of_index_two_pole ψ hψ_inj hfix2 x.2 hx2
      · right; right
        refine platonic_of_all_stab_index_gt_two hG2 hS_fix2 hS_act fun x ↦ ?_
        push Not at hidx1 hidx2
        have h0 : (MulAction.stabilizer G x).index ≠ 0 := Subgroup.index_ne_zero_of_finite
        have h1 := hidx1 x
        have h2 := hidx2 x
        omega

end Matrix.specialOrthogonalGroup

end
