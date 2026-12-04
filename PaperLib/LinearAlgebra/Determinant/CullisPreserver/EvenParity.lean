/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Determinant.CullisPreserver.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Determinant.CullisPreserver.RankOne
import PaperLib.LinearAlgebra.Determinant.CullisPreserver.SymplecticForm
import Mathlib.Algebra.Field.ZMod

/-!
# Linear Preservers of Cullis' Determinant in Even Parity

This module classifies linear preservers of `Matrix.cullisDet` on rectangular matrices
`Matrix (Fin n) (Fin k) F` in even parity `Even (n + k)` (`3 ≤ k`, `k + 2 ≤ n`,
`(k : ENat) < ENat.card F`) over an arbitrary field `F` (including characteristic `2`).

Under `(k : ENat) < ENat.card F`, any linear map `T` preserving `Matrix.cullisDet` preserves the
polynomial pencil `t ↦ cullisDet (A + t • B)`. In even parity `Even (n + k)` with `2 ≤ k ≤ n`,
triviality of the additive translation radical forces `T` to be bijective over every field.
For `4 ≤ k`, preserved degree-`≤ 1` pencils directly characterize matrices of rank at most `1`.
For `k = 3` (`Odd n`, `5 ≤ n`), matrices whose columns span an isotropic subspace of
`LinearMap.ker (Matrix.cullisOneForm n F)` of dimension at least `2` also have degree-`≤ 1`
pencils, and are separated from rank-`1` matrices in every characteristic by the dimension
(`3 * n - 6` versus `n + 2` or `3 * n - 4`) of the radical of the polarized linear pencil
coefficient. Consequently `T` preserves rank-one matrices and factors as `T X = A * X * B` with
invertible `A` and `B` satisfying the Cauchy–Binet minor identities.

## Main declarations

* `Matrix.cullisDet_add_X_smul_map_eq`: polynomial-pencil invariance for linear maps preserving
  `Matrix.cullisDet` when `(k : ENat) < ENat.card F`.
* `Matrix.bijective_of_cullisDet_map_eq_even`: characteristic-free bijectivity of linear
  `Matrix.cullisDet` preservers in even parity `Even (n + k)` for `2 ≤ k ≤ n`.
* `Matrix.rank_eq_one_iff_of_cullisDet_map_eq_even`: rank-one preservation
  `(T X).rank = 1 ↔ X.rank = 1` for linear `Matrix.cullisDet` preservers in even parity.
* `Matrix.exists_isUnit_mul_mul_of_cullisDet_map_eq_even`: two-sided invertible factorization
  `T X = A * X * B` (`IsUnit A`, `IsUnit B`) with Cauchy–Binet minor identities in even parity.
* `Matrix.cullisDet_linear_preserver_even_iff`: necessary and sufficient characterization of linear
  `Matrix.cullisDet` preservers in even parity (`Even (n + k)`, `3 ≤ k`, `k + 2 ≤ n`,
  `(k : ENat) < ENat.card F`) over any field `F`.
* `Matrix.exists_nonidentity_cullisDet_preserver_fin_five_three_zmod_five`,
  `Matrix.exists_nonidentity_cullisDet_preserver_fin_five_three_rat`,
  `Matrix.exists_nonidentity_cullisDet_preserver_fin_six_four_rat`: concrete non-identity preserver
  witnesses on `5 × 3` matrices over `ZMod 5` and `ℚ` and on `6 × 4` matrices over `ℚ`.
-/

public section

namespace Matrix

/-! ### 1. Polynomial-pencil invariance and characteristic-free bijectivity -/

section PencilAndBijectivity

private lemma eq_of_eval_eq_of_natDegree_le_lt_card {F : Type*} [Field F] {k : ℕ}
    (hF : (k : ENat) < ENat.card F) {p q : Polynomial F}
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) (heval : ∀ t : F, p.eval t = q.eval t) :
    p = q := by
  classical
  by_contra hne
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hne
  let s : Finset F := (p - q).roots.toFinset
  have hmem : ∀ t : F, t ∈ s := fun t ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd).mpr
      (by simp [Polynomial.IsRoot, heval t]))
  have hcard1 : ENat.card F ≤ (s.card : ENat) := by
    have hinj : Function.Injective (fun t : F ↦ (⟨t, hmem t⟩ : s)) :=
      fun _ _ h ↦ Subtype.mk.inj h
    simpa [ENat.card_eq_coe_fintype_card] using ENat.card_le_card_of_injective hinj
  have hcard2 : s.card ≤ k :=
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (p - q))).trans
      ((Polynomial.natDegree_sub_le p q).trans (max_le hp hq))
  exact not_le_of_gt hF (hcard1.trans (Nat.cast_le.mpr hcard2))

/-- Over any field `F` with `(k : ENat) < ENat.card F`, a linear map `T` on
`Matrix (Fin n) (Fin k) F` preserving `Matrix.cullisDet` preserves the polynomial pencil
`cullisDet (A.map Polynomial.C + Polynomial.X • B.map Polynomial.C)` for all `A` and `B`. -/
theorem cullisDet_add_X_smul_map_eq {n k : ℕ} {F : Type*} [Field F]
    (hF : (k : ENat) < ENat.card F)
    (T : Matrix (Fin n) (Fin k) F →ₗ[F] Matrix (Fin n) (Fin k) F)
    (hT : ∀ X, cullisDet (T X) = cullisDet X) (A B : Matrix (Fin n) (Fin k) F) :
    cullisDet ((T A).map Polynomial.C + (Polynomial.X : Polynomial F) • (T B).map Polynomial.C) =
      cullisDet (A.map Polynomial.C + (Polynomial.X : Polynomial F) • B.map Polynomial.C) :=
  eq_of_eval_eq_of_natDegree_le_lt_card hF
    (natDegree_cullisDet_add_X_smul_le (T A) (T B))
    (natDegree_cullisDet_add_X_smul_le A B) fun t ↦ by
      rw [eval_cullisDet_add_X_smul, eval_cullisDet_add_X_smul, ← map_smul, ← map_add, hT]

/-- Over any field `F` (without cardinality restrictions), every linear map `T` on
`Matrix (Fin n) (Fin k) F` preserving `Matrix.cullisDet` in even parity `Even (n + k)` with
`2 ≤ k ≤ n` is bijective. -/
theorem bijective_of_cullisDet_map_eq_even {n k : ℕ} {F : Type*} [Field F]
    (heven : Even (n + k)) (hk : 2 ≤ k) (hkn : k ≤ n)
    (T : Matrix (Fin n) (Fin k) F →ₗ[F] Matrix (Fin n) (Fin k) F)
    (hT : ∀ X, cullisDet (T X) = cullisDet X) : Function.Bijective T := by
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro W hW
    rw [LinearMap.mem_ker] at hW
    exact eq_zero_of_forall_cullisDet_add_eq_of_even heven hk hkn fun A ↦ by
      rw [← hT (A + W), map_add, hW, add_zero, hT A]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end PencilAndBijectivity

/-! ### 2. Characteristic-free polarization radical for `k = 3` -/

section ThreeColumnPolarization

variable {n : ℕ} {F : Type*} [Field F]

private def singleCol (j : Fin 3) (v : Fin n → F) : Matrix (Fin n) (Fin 3) F :=
  (0 : Matrix (Fin n) (Fin 3) F).updateCol j v

private lemma col_singleCol (j c : Fin 3) (v : Fin n → F) :
    (singleCol j v).col c = if c = j then v else 0 := by
  ext i; by_cases h : c = j <;> simp [singleCol, h]

private noncomputable def cullisCoeffOne (Z A : Matrix (Fin n) (Fin 3) F) : F :=
  (cullisDet (A.map Polynomial.C + (Polynomial.X : Polynomial F) • Z.map Polynomial.C)).coeff 1

private noncomputable def cullisPolar (Z A B : Matrix (Fin n) (Fin 3) F) : F :=
  cullisCoeffOne Z (A + B) - cullisCoeffOne Z A - cullisCoeffOne Z B

private lemma cullisDetAlt_three_eq (v : Fin 3 → Fin n → F) :
    cullisDetAlt n 3 F v =
      -(cullisOneForm n F (v 0) * cullisBilinForm n F (v 1) (v 2) -
        cullisOneForm n F (v 1) * cullisBilinForm n F (v 0) (v 2) +
        cullisOneForm n F (v 2) * cullisBilinForm n F (v 0) (v 1)) := by
  rw [cullisDetAlt_two_mul_add_one_apply n 1 F v, Fin.sum_univ_three]
  simp only [AlternatingMap.dividedPow_one, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
    pow_one, one_mul, Fin.succAbove]
  have h1 : (-1 : F) ^ (1 * (2 * 1 + 1)) = -1 := by norm_num
  have h2 : (-1 : F) ^ 2 = 1 := by norm_num
  have hs0 : (fun j : Fin 2 ↦ v (if j.castSucc < 0 then j.castSucc else j.succ)) =
      ![v 1, v 2] := by ext j; fin_cases j <;> rfl
  have hs1 : (fun j : Fin 2 ↦ v (if j.castSucc < 1 then j.castSucc else j.succ)) =
      ![v 0, v 2] := by ext j; fin_cases j <;> rfl
  have hs2 : (fun j : Fin 2 ↦ v (if j.castSucc < 2 then j.castSucc else j.succ)) =
      ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  rw [h1, h2, hs0, hs1, hs2, cullisTwoForm_apply, cullisTwoForm_apply, cullisTwoForm_apply]
  change -1 * (cullisOneForm n F (v 0) * cullisBilinForm n F (v 1) (v 2) +
    -1 * cullisOneForm n F (v 1) * cullisBilinForm n F (v 0) (v 2) +
    1 * cullisOneForm n F (v 2) * cullisBilinForm n F (v 0) (v 1)) = _
  ring

private lemma cullisCoeffOne_eq (Z A : Matrix (Fin n) (Fin 3) F) :
    cullisCoeffOne Z A =
      cullisDetAlt n 3 F ![Z.col 0, A.col 1, A.col 2] +
      cullisDetAlt n 3 F ![A.col 0, Z.col 1, A.col 2] +
      cullisDetAlt n 3 F ![A.col 0, A.col 1, Z.col 2] := by
  unfold cullisCoeffOne
  rw [coeff_one_cullisDet_add_X_smul, Fin.sum_univ_three, cullisDet_eq_cullisDetAlt,
    cullisDet_eq_cullisDetAlt, cullisDet_eq_cullisDetAlt]
  have h0 : (fun c ↦ (A.updateCol 0 (Z.col 0)).col c) = ![Z.col 0, A.col 1, A.col 2] := by
    ext c i; fin_cases c <;> rfl
  have h1 : (fun c ↦ (A.updateCol 1 (Z.col 1)).col c) = ![A.col 0, Z.col 1, A.col 2] := by
    ext c i; fin_cases c <;> rfl
  have h2 : (fun c ↦ (A.updateCol 2 (Z.col 2)).col c) = ![A.col 0, A.col 1, Z.col 2] := by
    ext c i; fin_cases c <;> rfl
  rw [h0, h1, h2]

private lemma cullisPolar_eq (Z A B : Matrix (Fin n) (Fin 3) F) :
    cullisPolar Z A B =
      (cullisDetAlt n 3 F ![Z.col 0, A.col 1, B.col 2] +
        cullisDetAlt n 3 F ![Z.col 0, B.col 1, A.col 2]) +
      (cullisDetAlt n 3 F ![A.col 0, Z.col 1, B.col 2] +
        cullisDetAlt n 3 F ![B.col 0, Z.col 1, A.col 2]) +
      (cullisDetAlt n 3 F ![A.col 0, B.col 1, Z.col 2] +
        cullisDetAlt n 3 F ![B.col 0, A.col 1, Z.col 2]) := by
  unfold cullisPolar
  simp only [cullisCoeffOne_eq, cullisDetAlt_three_eq]
  have hc : ∀ j : Fin 3, (A + B).col j = A.col j + B.col j := fun _ ↦ rfl
  have hv2 : ∀ x y z : Fin n → F, (![x, y, z] : Fin 3 → Fin n → F) 2 = z := fun _ _ _ ↦ rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hv2, hc, map_add, LinearMap.add_apply]
  ring

private lemma cullisPolar_singleCol_zero (Z B : Matrix (Fin n) (Fin 3) F) (a : Fin n → F) :
    cullisPolar Z (singleCol 0 a) B =
      -(cullisOneForm n F a * cullisBilinForm n F (Z.col 1) (B.col 2) -
        cullisOneForm n F (Z.col 1) * cullisBilinForm n F a (B.col 2) +
        cullisOneForm n F (B.col 2) * cullisBilinForm n F a (Z.col 1)) -
      (cullisOneForm n F a * cullisBilinForm n F (B.col 1) (Z.col 2) -
        cullisOneForm n F (B.col 1) * cullisBilinForm n F a (Z.col 2) +
        cullisOneForm n F (Z.col 2) * cullisBilinForm n F a (B.col 1)) := by
  have hc0 : (singleCol 0 a).col 0 = a := by simp [col_singleCol]
  have hc1 : (singleCol 0 a).col 1 = 0 := by simp [col_singleCol]
  have hc2 : (singleCol 0 a).col 2 = 0 := by simp [col_singleCol]
  have hv2 : ∀ x y z : Fin n → F, (![x, y, z] : Fin 3 → Fin n → F) 2 = z := fun _ _ _ ↦ rfl
  rw [cullisPolar_eq, hc0, hc1, hc2]
  simp only [cullisDetAlt_three_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hv2, map_zero,
    LinearMap.zero_apply]
  ring

private lemma cullisPolar_singleCol_one (Z B : Matrix (Fin n) (Fin 3) F) (a : Fin n → F) :
    cullisPolar Z (singleCol 1 a) B =
      -(cullisOneForm n F (Z.col 0) * cullisBilinForm n F a (B.col 2) -
        cullisOneForm n F a * cullisBilinForm n F (Z.col 0) (B.col 2) +
        cullisOneForm n F (B.col 2) * cullisBilinForm n F (Z.col 0) a) -
      (cullisOneForm n F (B.col 0) * cullisBilinForm n F a (Z.col 2) -
        cullisOneForm n F a * cullisBilinForm n F (B.col 0) (Z.col 2) +
        cullisOneForm n F (Z.col 2) * cullisBilinForm n F (B.col 0) a) := by
  have hc0 : (singleCol 1 a).col 0 = 0 := by simp [col_singleCol]
  have hc1 : (singleCol 1 a).col 1 = a := by simp [col_singleCol]
  have hc2 : (singleCol 1 a).col 2 = 0 := by simp [col_singleCol]
  have hv2 : ∀ x y z : Fin n → F, (![x, y, z] : Fin 3 → Fin n → F) 2 = z := fun _ _ _ ↦ rfl
  rw [cullisPolar_eq, hc0, hc1, hc2]
  simp only [cullisDetAlt_three_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hv2, map_zero,
    LinearMap.zero_apply]
  ring

private lemma cullisPolar_singleCol_two (Z B : Matrix (Fin n) (Fin 3) F) (a : Fin n → F) :
    cullisPolar Z (singleCol 2 a) B =
      -(cullisOneForm n F (Z.col 0) * cullisBilinForm n F (B.col 1) a -
        cullisOneForm n F (B.col 1) * cullisBilinForm n F (Z.col 0) a +
        cullisOneForm n F a * cullisBilinForm n F (Z.col 0) (B.col 1)) -
      (cullisOneForm n F (B.col 0) * cullisBilinForm n F (Z.col 1) a -
        cullisOneForm n F (Z.col 1) * cullisBilinForm n F (B.col 0) a +
        cullisOneForm n F a * cullisBilinForm n F (B.col 0) (Z.col 1)) := by
  have hc0 : (singleCol 2 a).col 0 = 0 := by simp [col_singleCol]
  have hc1 : (singleCol 2 a).col 1 = 0 := by simp [col_singleCol]
  have hc2 : (singleCol 2 a).col 2 = a := by simp [col_singleCol]
  have hv2 : ∀ x y z : Fin n → F, (![x, y, z] : Fin 3 → Fin n → F) 2 = z := fun _ _ _ ↦ rfl
  rw [cullisPolar_eq, hc0, hc1, hc2]
  simp only [cullisDetAlt_three_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hv2, map_zero,
    LinearMap.zero_apply]
  ring

private noncomputable def cullisPolarRad (Z : Matrix (Fin n) (Fin 3) F) :
    Submodule F (Matrix (Fin n) (Fin 3) F) where
  carrier := {B | ∀ A, cullisPolar Z A B = 0}
  zero_mem' A := by
    have hv2 : ∀ x y z : Fin n → F, (![x, y, z] : Fin 3 → Fin n → F) 2 = z := fun _ _ _ ↦ rfl
    have hz : ∀ j : Fin 3, (0 : Matrix (Fin n) (Fin 3) F).col j = 0 := fun _ ↦ rfl
    simp only [cullisPolar_eq, cullisDetAlt_three_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      hv2, hz, map_zero, LinearMap.zero_apply]
    ring
  add_mem' {B₁ B₂} h₁ h₂ A := by
    have hlin : cullisPolar Z A (B₁ + B₂) = cullisPolar Z A B₁ + cullisPolar Z A B₂ := by
      have hv2 : ∀ x y z : Fin n → F, (![x, y, z] : Fin 3 → Fin n → F) 2 = z := fun _ _ _ ↦ rfl
      have hc : ∀ j : Fin 3, (B₁ + B₂).col j = B₁.col j + B₂.col j := fun _ ↦ rfl
      simp only [cullisPolar_eq, cullisDetAlt_three_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        hv2, hc, map_add, LinearMap.add_apply]
      ring
    rw [hlin, h₁ A, h₂ A, add_zero]
  smul_mem' a {B} hB A := by
    have hsmul : cullisPolar Z A (a • B) = a * cullisPolar Z A B := by
      have hv2 : ∀ x y z : Fin n → F, (![x, y, z] : Fin 3 → Fin n → F) 2 = z := fun _ _ _ ↦ rfl
      have hc : ∀ j : Fin 3, (a • B).col j = a • B.col j := fun _ ↦ rfl
      simp only [cullisPolar_eq, cullisDetAlt_three_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        hv2, hc, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hsmul, hB A, mul_zero]

private lemma finrank_cullisPolarRad_map_eq (hF : (3 : ENat) < ENat.card F)
    (S : Matrix (Fin n) (Fin 3) F ≃ₗ[F] Matrix (Fin n) (Fin 3) F)
    (hS : ∀ X, cullisDet (S X) = cullisDet X) (Z : Matrix (Fin n) (Fin 3) F) :
    Module.finrank F (cullisPolarRad (S Z)) = Module.finrank F (cullisPolarRad Z) := by
  have hcoeff : ∀ M, cullisCoeffOne (S Z) (S M) = cullisCoeffOne Z M := fun M ↦
    congrArg (fun p ↦ p.coeff 1) (cullisDet_add_X_smul_map_eq hF S.toLinearMap hS M Z)
  have hpol : ∀ A B, cullisPolar (S Z) (S A) (S B) = cullisPolar Z A B := fun A B ↦ by
    unfold cullisPolar; rw [← map_add S A B, hcoeff, hcoeff, hcoeff]
  have hmap : (cullisPolarRad Z).map S.toLinearMap = cullisPolarRad (S Z) := by
    ext B'; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨?_, fun hB' ↦ ⟨S.symm B', fun A ↦ by rw [← hpol, S.apply_symm_apply]; exact hB' _,
      S.apply_symm_apply B'⟩⟩
    rintro ⟨B, hB, rfl⟩ A'
    rw [← S.apply_symm_apply A', hpol]
    exact hB _
  rw [← hmap, LinearEquiv.finrank_map_eq]

private lemma finrank_cullisPolarRad_mul_right (Z : Matrix (Fin n) (Fin 3) F)
    {P : Matrix (Fin 3) (Fin 3) F} (hP : IsUnit P) :
    Module.finrank F (cullisPolarRad (Z * P)) = Module.finrank F (cullisPolarRad Z) := by
  obtain ⟨u, rfl⟩ := hP
  let U : Matrix (Fin 3) (Fin 3) F := u
  let RP : Matrix (Fin n) (Fin 3) F ≃ₗ[F] Matrix (Fin n) (Fin 3) F :=
    { toFun := fun M ↦ M * U
      map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ U
      map_smul' := fun c M ↦ by simp [Matrix.smul_mul]
      invFun := fun M ↦ M * (↑u⁻¹ : Matrix (Fin 3) (Fin 3) F)
      left_inv := fun M ↦ by dsimp only [U]; rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      right_inv := fun M ↦ by dsimp only [U]; rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] }
  have hdet : U.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det U).mp u.isUnit).ne_zero
  have hcoeff : ∀ M, cullisCoeffOne (Z * U) (M * U) = U.det * cullisCoeffOne Z M := fun M ↦ by
    unfold cullisCoeffOne
    have hpen :
        (M * U).map Polynomial.C + (Polynomial.X : Polynomial F) • (Z * U).map Polynomial.C =
          (M.map Polynomial.C + (Polynomial.X : Polynomial F) • Z.map Polynomial.C) *
            U.map Polynomial.C := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, map_sum,
        map_mul, Finset.mul_sum, Finset.sum_add_distrib, smul_eq_mul, add_mul, mul_assoc]
    rw [hpen, cullisDet_mul_right,
      show (U.map Polynomial.C).det = Polynomial.C U.det from
        (RingHom.map_det Polynomial.C U).symm,
      mul_comm, Polynomial.coeff_C_mul]
  have hpol : ∀ A B,
      cullisPolar (Z * U) (RP A) (RP B) = U.det * cullisPolar Z A B := fun A B ↦ by
    change cullisCoeffOne (Z * U) (A * U + B * U) - cullisCoeffOne (Z * U) (A * U) -
      cullisCoeffOne (Z * U) (B * U) = U.det * cullisPolar Z A B
    rw [← Matrix.add_mul, hcoeff, hcoeff, hcoeff]; unfold cullisPolar; ring
  have hmap : (cullisPolarRad Z).map RP.toLinearMap = cullisPolarRad (Z * U) := by
    ext B'; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨?_, fun hB' ↦ ⟨RP.symm B', fun A ↦ ?_, RP.apply_symm_apply B'⟩⟩
    · rintro ⟨B, hB, rfl⟩ A'
      rw [← RP.apply_symm_apply A', hpol, hB, mul_zero]
    · have h0 := hB' (RP A)
      rw [← RP.apply_symm_apply B', hpol] at h0
      exact (mul_eq_zero.mp h0).resolve_left hdet
  rw [← hmap, LinearEquiv.finrank_map_eq]

private lemma exists_col_pair_linearIndependent_of_not_rank_le_one
    {Y : Matrix (Fin n) (Fin 3) F} (hrank : ¬ Y.rank ≤ 1) :
    ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ LinearIndependent F ![Y.col j₁, Y.col j₂] := by
  rw [rank_le_one_iff_det_two_submatrix_eq_zero] at hrank
  push Not at hrank
  rcases hrank with ⟨i₁, i₂, j₁, j₂, hdet⟩
  have hj : j₁ ≠ j₂ := fun heq ↦ hdet (by subst heq; ring)
  refine ⟨j₁, j₂, hj, Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_⟩
  rw [Fin.sum_univ_two] at hg
  have heq₁ : g 0 * Y i₁ j₁ + g 1 * Y i₁ j₂ = 0 := by
    simpa [col_apply] using congrFun hg i₁
  have heq₂ : g 0 * Y i₂ j₁ + g 1 * Y i₂ j₂ = 0 := by
    simpa [col_apply] using congrFun hg i₂
  fin_cases k
  · exact (mul_eq_zero.mp (show g 0 * (Y i₁ j₁ * Y i₂ j₂ - Y i₁ j₂ * Y i₂ j₁) = 0 by
      linear_combination Y i₂ j₂ * heq₁ - Y i₁ j₂ * heq₂)).resolve_right hdet
  · exact (mul_eq_zero.mp (show g 1 * (Y i₁ j₁ * Y i₂ j₂ - Y i₁ j₂ * Y i₂ j₁) = 0 by
      linear_combination Y i₁ j₁ * heq₂ - Y i₂ j₁ * heq₁)).resolve_right hdet

private lemma isUnit_perm_col_matrix (π : Equiv.Perm (Fin 3)) :
    IsUnit ((1 : Matrix (Fin 3) (Fin 3) F).submatrix id π) :=
  ⟨⟨(1 : Matrix (Fin 3) (Fin 3) F).submatrix id π,
    (1 : Matrix (Fin 3) (Fin 3) F).submatrix id π.symm,
    by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm j)
        (fun k _ hne ↦ by simp [Matrix.one_apply, hne])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [Matrix.one_apply],
    by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (π j)
        (fun k _ hne ↦ by simp [Matrix.one_apply, hne])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [Matrix.one_apply]⟩, rfl⟩

private def colLinearMap (j : Fin 3) : Matrix (Fin n) (Fin 3) F →ₗ[F] (Fin n → F) where
  toFun B := B.col j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def isoPolarMap (Y : Matrix (Fin n) (Fin 3) F) :
    Matrix (Fin n) (Fin 3) F →ₗ[F] (Fin 6 → F) :=
  LinearMap.pi
    ![cullisOneForm n F ∘ₗ colLinearMap 0,
      cullisOneForm n F ∘ₗ colLinearMap 1,
      cullisOneForm n F ∘ₗ colLinearMap 2,
      cullisBilinForm n F (Y.col 1) ∘ₗ colLinearMap 2 -
        cullisBilinForm n F (Y.col 2) ∘ₗ colLinearMap 1,
      cullisBilinForm n F (Y.col 2) ∘ₗ colLinearMap 0 -
        cullisBilinForm n F (Y.col 0) ∘ₗ colLinearMap 2,
      cullisBilinForm n F (Y.col 0) ∘ₗ colLinearMap 1 -
        cullisBilinForm n F (Y.col 1) ∘ₗ colLinearMap 0]

private lemma isoPolarMap_apply (Y B : Matrix (Fin n) (Fin 3) F) (m : Fin 6) :
    isoPolarMap Y B m =
      (![cullisOneForm n F (B.col 0),
        cullisOneForm n F (B.col 1),
        cullisOneForm n F (B.col 2),
        cullisBilinForm n F (Y.col 1) (B.col 2) - cullisBilinForm n F (Y.col 2) (B.col 1),
        cullisBilinForm n F (Y.col 2) (B.col 0) - cullisBilinForm n F (Y.col 0) (B.col 2),
        cullisBilinForm n F (Y.col 0) (B.col 1) -
          cullisBilinForm n F (Y.col 1) (B.col 0)] : Fin 6 → F) m := by
  fin_cases m <;> rfl

private lemma cullisPolarRad_eq_ker_isoPolarMap (hodd : Odd n)
    {Y : Matrix (Fin n) (Fin 3) F} (hy₀ : cullisOneForm n F (Y.col 0) = 0)
    (hy₁ : cullisOneForm n F (Y.col 1) = 0) (hy₂ : cullisOneForm n F (Y.col 2) = 0)
    (hli : LinearIndependent F ![Y.col 0, Y.col 1]) :
    cullisPolarRad Y = LinearMap.ker (isoPolarMap Y) := by
  let K : Submodule F (Fin n → F) := LinearMap.ker (cullisOneForm n F)
  let BK : LinearMap.BilinForm F K := (cullisBilinForm n F).restrict K
  have hK_nd : BK.Nondegenerate := nondegenerate_cullisBilinForm_restrict_ker_of_odd hodd
  have halt := isAlt_cullisBilinForm n F
  ext B; refine ⟨fun hB ↦ LinearMap.mem_ker.mpr (funext fun m ↦ ?_), fun hB A ↦ ?_⟩
  · have horth0 : ∀ a : K, BK a ⟨-cullisOneForm n F (B.col 2) • Y.col 1 +
        cullisOneForm n F (B.col 1) • Y.col 2,
        Submodule.add_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr hy₁))
          (Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr hy₂))⟩ = 0 := fun ⟨a, ha⟩ ↦ by
      have h0 := hB (singleCol 0 a)
      rw [cullisPolar_singleCol_zero, LinearMap.mem_ker.mp ha, hy₁, hy₂] at h0
      change cullisBilinForm n F a
        (-cullisOneForm n F (B.col 2) • Y.col 1 + cullisOneForm n F (B.col 1) • Y.col 2) = 0
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination h0
    have hrel0 :
        -cullisOneForm n F (B.col 2) • Y.col 1 + cullisOneForm n F (B.col 1) • Y.col 2 = 0 :=
      congrArg Subtype.val (hK_nd.2 _ horth0)
    have horth2 : ∀ a : K, BK a ⟨-cullisOneForm n F (B.col 1) • Y.col 0 +
        cullisOneForm n F (B.col 0) • Y.col 1,
        Submodule.add_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr hy₀))
          (Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr hy₁))⟩ = 0 := fun ⟨a, ha⟩ ↦ by
      have h2 := hB (singleCol 2 a)
      rw [cullisPolar_singleCol_two, LinearMap.mem_ker.mp ha, hy₀, hy₁,
        ← halt.neg_eq a (Y.col 0), ← halt.neg_eq a (Y.col 1)] at h2
      change cullisBilinForm n F a
        (-cullisOneForm n F (B.col 1) • Y.col 0 + cullisOneForm n F (B.col 0) • Y.col 1) = 0
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination h2
    have hrel2 :
        -cullisOneForm n F (B.col 1) • Y.col 0 + cullisOneForm n F (B.col 0) • Y.col 1 = 0 :=
      congrArg Subtype.val (hK_nd.2 _ horth2)
    have hlin := Fintype.linearIndependent_iff.mp hli
      ![-cullisOneForm n F (B.col 1), cullisOneForm n F (B.col 0)]
      (by simpa [Fin.sum_univ_two] using hrel2)
    have hα1 : cullisOneForm n F (B.col 1) = 0 := neg_eq_zero.mp (hlin 0)
    have hα0 : cullisOneForm n F (B.col 0) = 0 := hlin 1
    rw [hα1, zero_smul, add_zero] at hrel0
    have hα2 : cullisOneForm n F (B.col 2) = 0 :=
      neg_eq_zero.mp ((smul_eq_zero.mp hrel0).resolve_right (hli.ne_zero (1 : Fin 2)))
    let e := cullisKernelVec n F
    have heα : cullisOneForm n F e = 1 := cullisOneForm_cullisKernelVec_of_odd hodd
    have heL : ∀ v, cullisBilinForm n F e v = 0 :=
      cullisBilinForm_cullisKernelVec_left_of_odd hodd
    have heR : ∀ v, cullisBilinForm n F v e = 0 :=
      cullisBilinForm_cullisKernelVec_right_of_odd hodd
    have heq3 :
        cullisBilinForm n F (Y.col 1) (B.col 2) -
          cullisBilinForm n F (Y.col 2) (B.col 1) = 0 := by
      have h := hB (singleCol 0 e)
      rw [cullisPolar_singleCol_zero, hy₁, hy₂, hα1, hα2, heα, heL, heL,
        ← halt.neg_eq (Y.col 2) (B.col 1)] at h
      linear_combination -h
    have heq4 :
        cullisBilinForm n F (Y.col 2) (B.col 0) -
          cullisBilinForm n F (Y.col 0) (B.col 2) = 0 := by
      have h := hB (singleCol 1 e)
      rw [cullisPolar_singleCol_one, hy₀, hy₂, hα0, hα2, heα, heR, heR,
        ← halt.neg_eq (Y.col 2) (B.col 0)] at h
      linear_combination -h
    have heq5 :
        cullisBilinForm n F (Y.col 0) (B.col 1) -
          cullisBilinForm n F (Y.col 1) (B.col 0) = 0 := by
      have h := hB (singleCol 2 e)
      rw [cullisPolar_singleCol_two, hy₀, hy₁, hα0, hα1, heα, heR, heR,
        ← halt.neg_eq (Y.col 1) (B.col 0)] at h
      linear_combination -h
    rw [isoPolarMap_apply]; fin_cases m <;> simp [hα0, hα1, hα2, heq3, heq4, heq5]
  · rw [LinearMap.mem_ker] at hB
    have h0 : cullisOneForm n F (B.col 0) = 0 := by simpa [isoPolarMap_apply] using congrFun hB 0
    have h1 : cullisOneForm n F (B.col 1) = 0 := by simpa [isoPolarMap_apply] using congrFun hB 1
    have h2 : cullisOneForm n F (B.col 2) = 0 := by simpa [isoPolarMap_apply] using congrFun hB 2
    have h3 : cullisBilinForm n F (Y.col 1) (B.col 2) -
        cullisBilinForm n F (Y.col 2) (B.col 1) = 0 := by
      simpa [isoPolarMap_apply] using congrFun hB 3
    have h4 : cullisBilinForm n F (Y.col 2) (B.col 0) -
        cullisBilinForm n F (Y.col 0) (B.col 2) = 0 := by
      simpa [isoPolarMap_apply] using congrFun hB 4
    have h5 : cullisBilinForm n F (Y.col 0) (B.col 1) -
        cullisBilinForm n F (Y.col 1) (B.col 0) = 0 := by
      simpa [isoPolarMap_apply] using congrFun hB 5
    have hv2 : ∀ x y z : Fin n → F, (![x, y, z] : Fin 3 → Fin n → F) 2 = z := fun _ _ _ ↦ rfl
    simp only [cullisPolar_eq, cullisDetAlt_three_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, hv2, hy₀, hy₁, hy₂, h0, h1, h2]
    rw [← halt.neg_eq (Y.col 1) (B.col 0), ← halt.neg_eq (Y.col 2) (B.col 1),
      ← halt.neg_eq (Y.col 2) (B.col 0)]
    linear_combination -(cullisOneForm n F (A.col 0)) * h3 -
      cullisOneForm n F (A.col 1) * h4 - cullisOneForm n F (A.col 2) * h5

private lemma range_isoPolarMap_eq_top (hodd : Odd n)
    {Y : Matrix (Fin n) (Fin 3) F} (hy₀ : cullisOneForm n F (Y.col 0) = 0)
    (hy₁ : cullisOneForm n F (Y.col 1) = 0) (hli : LinearIndependent F ![Y.col 0, Y.col 1]) :
    LinearMap.range (isoPolarMap Y) = ⊤ := by
  let K : Submodule F (Fin n → F) := LinearMap.ker (cullisOneForm n F)
  let BK : LinearMap.BilinForm F K := (cullisBilinForm n F).restrict K
  have hK_nd : BK.Nondegenerate := nondegenerate_cullisBilinForm_restrict_ker_of_odd hodd
  have halt := isAlt_cullisBilinForm n F
  let y₀K : K := ⟨Y.col 0, LinearMap.mem_ker.mpr hy₀⟩
  let y₁K : K := ⟨Y.col 1, LinearMap.mem_ker.mpr hy₁⟩
  have hliK : LinearIndependent F ![y₀K, y₁K] :=
    LinearIndependent.of_comp K.subtype (by convert hli using 1; ext i; fin_cases i <;> rfl)
  let R : Submodule F K := Submodule.span F (Set.range ![y₀K, y₁K])
  let eR : Module.Basis (Fin 2) F R := Module.Basis.span hliK
  have heR : ∀ i : Fin 2, (eR i : K) = ![y₀K, y₁K] i := fun i ↦ by
    change ((Module.Basis.span hliK i : R) : K) = ![y₀K, y₁K] i; rw [Module.Basis.span_apply]
  let fK : Fin 2 → K := fun i ↦ (BK.toDual hK_nd).symm (Subspace.dualLift R (eR.coord i))
  have hfK : ∀ i j : Fin 2, BK (fK i) (eR j) = if i = j then 1 else 0 := fun i j ↦ by
    by_cases hij : i = j <;> simp [fK, hij]
  let z₀ : Fin n → F := -(fK 0 : Fin n → F)
  let z₁ : Fin n → F := -(fK 1 : Fin n → F)
  have hz₀α : cullisOneForm n F z₀ = 0 := by
    rw [map_neg, LinearMap.mem_ker.mp (fK 0).2, neg_zero]
  have hz₁α : cullisOneForm n F z₁ = 0 := by
    rw [map_neg, LinearMap.mem_ker.mp (fK 1).2, neg_zero]
  have hy0z0 : cullisBilinForm n F (Y.col 0) z₀ = 1 := by
    have h := hfK 0 0; rw [heR 0] at h
    simpa [z₀, BK, ← halt.neg_eq (fK 0 : Fin n → F) (Y.col 0)] using h
  have hy1z0 : cullisBilinForm n F (Y.col 1) z₀ = 0 := by
    have h := hfK 0 1; rw [heR 1] at h
    simpa [z₀, BK, ← halt.neg_eq (fK 0 : Fin n → F) (Y.col 1)] using h
  have hy0z1 : cullisBilinForm n F (Y.col 0) z₁ = 0 := by
    have h := hfK 1 0; rw [heR 0] at h
    simpa [z₁, BK, ← halt.neg_eq (fK 1 : Fin n → F) (Y.col 0)] using h
  have hy1z1 : cullisBilinForm n F (Y.col 1) z₁ = 1 := by
    have h := hfK 1 1; rw [heR 1] at h
    simpa [z₁, BK, ← halt.neg_eq (fK 1 : Fin n → F) (Y.col 1)] using h
  let e := cullisKernelVec n F
  have heα : cullisOneForm n F e = 1 := cullisOneForm_cullisKernelVec_of_odd hodd
  have heR' : ∀ v, cullisBilinForm n F v e = 0 :=
    cullisBilinForm_cullisKernelVec_right_of_odd hodd
  rw [eq_top_iff]
  intro w _
  have hw_sum : w = ∑ m : Fin 6, w m • Pi.single m (1 : F) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  rw [hw_sum]
  refine Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ (w m) ?_
  fin_cases m
  · refine ⟨singleCol 0 e, funext fun r ↦ ?_⟩
    rw [isoPolarMap_apply]; fin_cases r <;> simp [col_singleCol, heα, heR']
  · refine ⟨singleCol 1 e, funext fun r ↦ ?_⟩
    rw [isoPolarMap_apply]; fin_cases r <;> simp [col_singleCol, heα, heR']
  · refine ⟨singleCol 2 e, funext fun r ↦ ?_⟩
    rw [isoPolarMap_apply]; fin_cases r <;> simp [col_singleCol, heα, heR']
  · refine ⟨singleCol 2 z₁, funext fun r ↦ ?_⟩
    rw [isoPolarMap_apply]; fin_cases r <;> simp [col_singleCol, hz₁α, hy0z1, hy1z1]
  · refine ⟨singleCol 2 (-z₀), funext fun r ↦ ?_⟩
    have hnz₀ : cullisOneForm n F (-z₀) = 0 := by rw [map_neg, hz₀α, neg_zero]
    rw [isoPolarMap_apply]; fin_cases r <;>
      simp only [col_singleCol, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, map_zero, map_neg, hnz₀, hy0z0, hy1z0,
        Pi.single_apply, sub_zero, zero_sub, neg_zero, neg_neg] <;> rfl
  · let c₀ := cullisBilinForm n F (Y.col 2) z₀
    refine ⟨singleCol 1 z₀ + singleCol 2 (c₀ • z₁), funext fun r ↦ ?_⟩
    have hc0 : (singleCol 1 z₀ + singleCol 2 (c₀ • z₁)).col 0 = 0 := by
      change (singleCol 1 z₀).col 0 + (singleCol 2 (c₀ • z₁)).col 0 = 0; simp [col_singleCol]
    have hc1 : (singleCol 1 z₀ + singleCol 2 (c₀ • z₁)).col 1 = z₀ := by
      change (singleCol 1 z₀).col 1 + (singleCol 2 (c₀ • z₁)).col 1 = z₀; simp [col_singleCol]
    have hc2 : (singleCol 1 z₀ + singleCol 2 (c₀ • z₁)).col 2 = c₀ • z₁ := by
      change (singleCol 1 z₀).col 2 + (singleCol 2 (c₀ • z₁)).col 2 = c₀ • z₁
      simp [col_singleCol]
    rw [isoPolarMap_apply]; fin_cases r <;>
      simp [hc0, hc1, hc2, hz₀α, hz₁α, hy0z0, hy0z1, hy1z1, c₀]

private lemma finrank_cullisPolarRad_iso_of_not_rank_le_one (hodd : Odd n) (hn : 5 ≤ n)
    {Y : Matrix (Fin n) (Fin 3) F} (hker : ∀ j : Fin 3, cullisOneForm n F (Y.col j) = 0)
    (hrank : ¬ Y.rank ≤ 1) :
    Module.finrank F (cullisPolarRad Y) = 3 * n - 6 := by
  obtain ⟨j₁, j₂, hj, hli₀⟩ := exists_col_pair_linearIndependent_of_not_rank_le_one hrank
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 j₁
  let j₂' : Fin 3 := σ₁ j₂
  have hj₂' : j₂' ≠ 0 := fun h ↦
    hj.symm (σ₁.injective (h.trans (Equiv.swap_apply_right 0 j₁).symm))
  let π : Equiv.Perm (Fin 3) := (Equiv.swap 1 j₂').trans σ₁
  have hπ0 : π 0 = j₁ := by
    simp [π, σ₁, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) hj₂'.symm]
  have hπ1 : π 1 = j₂ := by simp [π, j₂', σ₁]
  let P : Matrix (Fin 3) (Fin 3) F := (1 : Matrix (Fin 3) (Fin 3) F).submatrix id π
  let Y' : Matrix (Fin n) (Fin 3) F := Y * P
  have hY'col : ∀ j : Fin 3, Y'.col j = Y.col (π j) := fun j ↦ by
    ext i; simp [Y', P, Matrix.mul_apply, Matrix.one_apply, col_apply]
  rw [← finrank_cullisPolarRad_mul_right Y (isUnit_perm_col_matrix π)]
  change Module.finrank F (cullisPolarRad Y') = 3 * n - 6
  have hy₀ : cullisOneForm n F (Y'.col 0) = 0 := by rw [hY'col]; exact hker (π 0)
  have hy₁ : cullisOneForm n F (Y'.col 1) = 0 := by rw [hY'col]; exact hker (π 1)
  have hy₂ : cullisOneForm n F (Y'.col 2) = 0 := by rw [hY'col]; exact hker (π 2)
  have hli : LinearIndependent F ![Y'.col 0, Y'.col 1] := by
    convert hli₀ using 1; ext a i; fin_cases a <;> simp [hY'col, hπ0, hπ1]
  have hdim := LinearMap.finrank_range_add_finrank_ker (isoPolarMap Y')
  rw [range_isoPolarMap_eq_top hodd hy₀ hy₁ hli, finrank_top, Module.finrank_fin_fun,
    ← cullisPolarRad_eq_ker_isoPolarMap hodd hy₀ hy₁ hy₂ hli, Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self] at hdim
  omega

private lemma finrank_cullisPolarRad_ne_of_rank_eq_one (hodd : Odd n) (hn : 5 ≤ n)
    {X : Matrix (Fin n) (Fin 3) F} (hX : X.rank = 1) :
    Module.finrank F (cullisPolarRad X) ≠ 3 * n - 6 := by
  obtain ⟨u, v, _, hv, rfl⟩ := (rank_eq_one_iff_exists_vecMulVec X).mp hX
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  let v' : Fin 3 → F := v ∘ Equiv.swap 0 j₀
  have hv'0 : v' 0 ≠ 0 := by simpa [v'] using hj₀
  let U : Matrix (Fin 3) (Fin 3) F :=
    Matrix.of fun i j ↦ if i = 0 then v' j else if i = j then 1 else 0
  have hU : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, show U.det = v' 0 by rw [det_fin_three]; dsimp [U]; ring]
    exact hv'0.isUnit
  let P : Matrix (Fin 3) (Fin 3) F :=
    U * (1 : Matrix (Fin 3) (Fin 3) F).submatrix id (Equiv.swap 0 j₀)
  have hP : IsUnit P := hU.mul (isUnit_perm_col_matrix (Equiv.swap 0 j₀))
  let X₀ : Matrix (Fin n) (Fin 3) F := singleCol 0 u
  have hX₀c0 : X₀.col 0 = u := by simp [X₀, col_singleCol]
  have hX₀c1 : X₀.col 1 = 0 := by simp [X₀, col_singleCol]
  have hX₀c2 : X₀.col 2 = 0 := by simp [X₀, col_singleCol]
  have hX₀P : X₀ * P = vecMulVec u v := by
    ext i j
    simp [X₀, singleCol, P, U, v', Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      vecMulVec_apply]
  rw [← hX₀P, finrank_cullisPolarRad_mul_right X₀ hP]
  by_cases hαu : cullisOneForm n F u = 0
  · let Ψ : Matrix (Fin n) (Fin 3) F →ₗ[F] (Fin 4 → F) :=
      LinearMap.pi
        ![cullisOneForm n F ∘ₗ colLinearMap 1, cullisBilinForm n F u ∘ₗ colLinearMap 1,
          cullisOneForm n F ∘ₗ colLinearMap 2, cullisBilinForm n F u ∘ₗ colLinearMap 2]
    have hker_le : LinearMap.ker Ψ ≤ cullisPolarRad X₀ := fun B hB A ↦ by
      rw [LinearMap.mem_ker] at hB
      have h1 : cullisOneForm n F (B.col 1) = 0 := congrFun hB 0
      have h2 : cullisBilinForm n F u (B.col 1) = 0 := congrFun hB 1
      have h3 : cullisOneForm n F (B.col 2) = 0 := congrFun hB 2
      have h4 : cullisBilinForm n F u (B.col 2) = 0 := congrFun hB 3
      have hv2 : ∀ x y z : Fin n → F, (![x, y, z] : Fin 3 → Fin n → F) 2 = z := fun _ _ _ ↦ rfl
      rw [cullisPolar_eq, hX₀c0, hX₀c1, hX₀c2]
      simp only [cullisDetAlt_three_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hv2,
        map_zero, LinearMap.zero_apply, hαu, h1, h2, h3, h4]
      ring
    have hdim := LinearMap.finrank_range_add_finrank_ker Ψ
    have hrng : Module.finrank F (LinearMap.range Ψ) ≤ 4 := by
      simpa using Submodule.finrank_le (LinearMap.range Ψ)
    have hle := Submodule.finrank_mono hker_le
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self] at hdim
    omega
  · let K : Submodule F (Fin n → F) := LinearMap.ker (cullisOneForm n F)
    let BK : LinearMap.BilinForm F K := (cullisBilinForm n F).restrict K
    have hK_nd : BK.Nondegenerate := nondegenerate_cullisBilinForm_restrict_ker_of_odd hodd
    have halt := isAlt_cullisBilinForm n F
    let Ξ : ((Fin n → F) × F × F) →ₗ[F] Matrix (Fin n) (Fin 3) F :=
      { toFun := fun p ↦ singleCol 0 p.1 + p.2.1 • singleCol 1 u + p.2.2 • singleCol 2 u
        map_add' := fun p q ↦ by ext i j; fin_cases j <;> simp [singleCol] <;> ring
        map_smul' := fun c p ↦ by ext i j; fin_cases j <;> simp [singleCol] <;> ring }
    have hΞ : ∀ (b₀ : Fin n → F) (c₁ c₂ : F) (i : Fin n),
        Ξ (b₀, c₁, c₂) i 0 = b₀ i ∧ Ξ (b₀, c₁, c₂) i 1 = c₁ * u i ∧
          Ξ (b₀, c₁, c₂) i 2 = c₂ * u i :=
      fun _ _ _ _ ↦ ⟨by simp [Ξ, singleCol], by simp [Ξ, singleCol], by simp [Ξ, singleCol]⟩
    have hrad_le : cullisPolarRad X₀ ≤ LinearMap.range Ξ := fun B hB ↦ by
      have horth2 : ∀ a : K, BK a ⟨cullisOneForm n F u • B.col 2 -
          cullisOneForm n F (B.col 2) • u, by
          rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            mul_comm, sub_self]⟩ = 0 := fun ⟨a, ha⟩ ↦ by
        have h := hB (singleCol 1 a)
        have ha0 : cullisOneForm n F a = 0 := LinearMap.mem_ker.mp ha
        rw [cullisPolar_singleCol_one, hX₀c0, hX₀c2, ha0, ← halt.neg_eq a u] at h
        simp only [map_zero] at h
        change cullisBilinForm n F a
          (cullisOneForm n F u • B.col 2 - cullisOneForm n F (B.col 2) • u) = 0
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        linear_combination -h
      have hrel2 : cullisOneForm n F u • B.col 2 - cullisOneForm n F (B.col 2) • u = 0 :=
        congrArg Subtype.val (hK_nd.2 _ horth2)
      have hcol2 : B.col 2 = ((cullisOneForm n F u)⁻¹ * cullisOneForm n F (B.col 2)) • u := by
        have h := congrArg ((cullisOneForm n F u)⁻¹ • ·) (sub_eq_zero.mp hrel2)
        rwa [smul_smul, inv_mul_cancel₀ hαu, one_smul, smul_smul] at h
      have horth1 : ∀ a : K, BK a ⟨cullisOneForm n F u • B.col 1 -
          cullisOneForm n F (B.col 1) • u, by
          rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            mul_comm, sub_self]⟩ = 0 := fun ⟨a, ha⟩ ↦ by
        have h := hB (singleCol 2 a)
        have ha0 : cullisOneForm n F a = 0 := LinearMap.mem_ker.mp ha
        rw [cullisPolar_singleCol_two, hX₀c0, hX₀c1, ha0, ← halt.neg_eq a (B.col 1),
          ← halt.neg_eq a u] at h
        simp only [map_zero, LinearMap.zero_apply] at h
        change cullisBilinForm n F a
          (cullisOneForm n F u • B.col 1 - cullisOneForm n F (B.col 1) • u) = 0
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        linear_combination h
      have hrel1 : cullisOneForm n F u • B.col 1 - cullisOneForm n F (B.col 1) • u = 0 :=
        congrArg Subtype.val (hK_nd.2 _ horth1)
      have hcol1 : B.col 1 = ((cullisOneForm n F u)⁻¹ * cullisOneForm n F (B.col 1)) • u := by
        have h := congrArg ((cullisOneForm n F u)⁻¹ • ·) (sub_eq_zero.mp hrel1)
        rwa [smul_smul, inv_mul_cancel₀ hαu, one_smul, smul_smul] at h
      refine ⟨(B.col 0, (cullisOneForm n F u)⁻¹ * cullisOneForm n F (B.col 1),
        (cullisOneForm n F u)⁻¹ * cullisOneForm n F (B.col 2)), ?_⟩
      ext i j; fin_cases j <;> dsimp only
      · exact (hΞ _ _ _ i).1
      · exact (hΞ _ _ _ i).2.1.trans (congrFun hcol1 i).symm
      · exact (hΞ _ _ _ i).2.2.trans (congrFun hcol2 i).symm
    have hle1 := Submodule.finrank_mono hrad_le
    have hle2 := LinearMap.finrank_range_le Ξ
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_self] at hle2
    omega

end ThreeColumnPolarization

/-! ### 3. Main even-parity linear preserver classification -/

section MainClassification

private lemma rank_eq_zero_iff {n k : ℕ} {F : Type*} [Field F] (X : Matrix (Fin n) (Fin k) F) :
    X.rank = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ h ▸ rank_zero⟩
  have hmem : X.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule F (Fin n → F)) :=
    Submodule.finrank_eq_zero.mp h ▸ ⟨Pi.single j 1, rfl⟩
  rw [Submodule.mem_bot] at hmem
  simpa [mulVecLin_apply, mulVec, dotProduct, Pi.single_apply] using congrFun hmem i

private lemma forall_natDegree_le_one_iff_of_equiv {n k : ℕ} {F : Type*} [Field F]
    (hF : (k : ENat) < ENat.card F)
    (S : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F)
    (hS : ∀ X, cullisDet (S X) = cullisDet X) (X : Matrix (Fin n) (Fin k) F) :
    (∀ A : Matrix (Fin n) (Fin k) F,
      (cullisDet (A.map Polynomial.C +
        (Polynomial.X : Polynomial F) • (S X).map Polynomial.C)).natDegree ≤ 1) ↔
      ∀ A : Matrix (Fin n) (Fin k) F,
        (cullisDet (A.map Polynomial.C +
          (Polynomial.X : Polynomial F) • X.map Polynomial.C)).natDegree ≤ 1 := by
  refine ⟨fun h A ↦ ?_, fun h A ↦ ?_⟩
  · rw [← cullisDet_add_X_smul_map_eq hF S.toLinearMap hS A X]
    exact h (S A)
  · have heq := cullisDet_add_X_smul_map_eq hF S.toLinearMap hS (S.symm A) X
    simp only [LinearEquiv.coe_coe, S.apply_symm_apply] at heq
    rw [heq]; exact h (S.symm A)

private lemma rank_eq_one_of_equiv_cullisDet_even {n k : ℕ} {F : Type*} [Field F]
    (hF : (k : ENat) < ENat.card F) (hk : 3 ≤ k) (hnk : k + 2 ≤ n) (heven : Even (n + k))
    (S : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F)
    (hS : ∀ X, cullisDet (S X) = cullisDet X) {X : Matrix (Fin n) (Fin k) F} (hX : X.rank = 1) :
    (S X).rank = 1 := by
  have hXne : X ≠ 0 := fun h0 ↦ by rw [h0, rank_zero] at hX; exact zero_ne_one hX
  have hSXne : S X ≠ 0 := fun h0 ↦ hXne (S.injective (by simpa using h0))
  have hSX0 : (S X).rank ≠ 0 := mt (rank_eq_zero_iff (S X)).mp hSXne
  rcases eq_or_lt_of_le hk with rfl | hk4
  · have hodd : Odd n := by rcases heven with ⟨t, ht⟩; exact ⟨t - 2, by omega⟩
    have hdegX : ∀ A : Matrix (Fin n) (Fin 3) F,
        (cullisDet (A.map Polynomial.C +
          (Polynomial.X : Polynomial F) • X.map Polynomial.C)).natDegree ≤ 1 :=
      (natDegree_cullisDet_three_add_X_smul_le_one_iff hodd (by omega) X).mpr (Or.inl hX.le)
    have hdegSX := (forall_natDegree_le_one_iff_of_equiv hF S hS X).mpr hdegX
    rcases (natDegree_cullisDet_three_add_X_smul_le_one_iff hodd (by omega) (S X)).mp hdegSX with
      hle | ⟨hker, -⟩
    · omega
    · by_contra hne1
      have hnotle : ¬ (S X).rank ≤ 1 := fun hle ↦ hne1 (by omega)
      have hdim1 := finrank_cullisPolarRad_iso_of_not_rank_le_one hodd (by omega) hker hnotle
      have hdim2 := finrank_cullisPolarRad_map_eq hF S hS X
      exact finrank_cullisPolarRad_ne_of_rank_eq_one hodd (by omega) hX (hdim2.symm.trans hdim1)
  · have hle : (S X).rank ≤ 1 := by
      rw [← natDegree_cullisDet_add_X_smul_le_one_iff_rank_le_one heven hk4 (by omega),
        forall_natDegree_le_one_iff_of_equiv hF S hS X,
        natDegree_cullisDet_add_X_smul_le_one_iff_rank_le_one heven hk4 (by omega)]
      exact hX.le
    omega

/-- Over any field `F` with `(k : ENat) < ENat.card F`, any linear map `T` on
`Matrix (Fin n) (Fin k) F` (`3 ≤ k`, `k + 2 ≤ n`, `Even (n + k)`) preserving `Matrix.cullisDet`
satisfies `(T X).rank = 1 ↔ X.rank = 1` for every `X`. -/
theorem rank_eq_one_iff_of_cullisDet_map_eq_even {n k : ℕ} {F : Type*} [Field F]
    (hF : (k : ENat) < ENat.card F) (hk : 3 ≤ k) (hnk : k + 2 ≤ n) (heven : Even (n + k))
    (T : Matrix (Fin n) (Fin k) F →ₗ[F] Matrix (Fin n) (Fin k) F)
    (hT : ∀ X, cullisDet (T X) = cullisDet X) (X : Matrix (Fin n) (Fin k) F) :
    (T X).rank = 1 ↔ X.rank = 1 := by
  let Te : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F :=
    LinearEquiv.ofBijective T (bijective_of_cullisDet_map_eq_even heven (by omega) (by omega) T hT)
  have hTe : ∀ Y, cullisDet (Te Y) = cullisDet Y := hT
  have hTesymm : ∀ Y, cullisDet (Te.symm Y) = cullisDet Y := fun Y ↦ by
    simpa [Te.apply_symm_apply] using (hTe (Te.symm Y)).symm
  refine ⟨fun h ↦ ?_, rank_eq_one_of_equiv_cullisDet_even hF hk hnk heven Te hTe⟩
  rw [← Te.symm_apply_apply X]
  exact rank_eq_one_of_equiv_cullisDet_even hF hk hnk heven Te.symm hTesymm h

/-- Over any field `F` with `(k : ENat) < ENat.card F`, any linear map `T` on
`Matrix (Fin n) (Fin k) F` (`3 ≤ k`, `k + 2 ≤ n`, `Even (n + k)`) preserving `Matrix.cullisDet`
has the form `T X = A * X * B` for invertible matrices `A` and `B` satisfying
`cullisDet (A.submatrix id σ) * B.det = cullisSign σ` for every `σ : Fin k ↪o Fin n`. -/
theorem exists_isUnit_mul_mul_of_cullisDet_map_eq_even {n k : ℕ} {F : Type*} [Field F]
    (hF : (k : ENat) < ENat.card F) (hk : 3 ≤ k) (hnk : k + 2 ≤ n) (heven : Even (n + k))
    (T : Matrix (Fin n) (Fin k) F →ₗ[F] Matrix (Fin n) (Fin k) F)
    (hT : ∀ X, cullisDet (T X) = cullisDet X) :
    ∃ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin k) (Fin k) F),
      IsUnit A ∧ IsUnit B ∧
      (∀ σ : Fin k ↪o Fin n, cullisDet (A.submatrix id σ) * B.det = (cullisSign σ : F)) ∧
      ∀ X, T X = A * X * B := by
  let Te : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F :=
    LinearEquiv.ofBijective T (bijective_of_cullisDet_map_eq_even heven (by omega) (by omega) T hT)
  obtain ⟨A, B, hA, hB, hmul⟩ := exists_mul_mul_of_bijective_preserves_rank_one
    (by omega) (by omega) (by omega) Te
    (rank_eq_one_iff_of_cullisDet_map_eq_even hF hk hnk heven T hT)
  have hTX : ∀ X, T X = A * X * B := hmul
  exact ⟨A, B, hA, hB, (cullisDet_mul_mul_eq_iff A B).mp fun X ↦ by rw [← hTX X, hT X], hTX⟩

/-- **Guterman–Yurkov linear preserver theorem for Cullis' determinant in even parity.**
Over any field `F` (including characteristic `2`) with `(k : ENat) < ENat.card F`, when `3 ≤ k`,
`k + 2 ≤ n`, and `Even (n + k)`, a linear map `T : Matrix (Fin n) (Fin k) F →ₗ[F]
Matrix (Fin n) (Fin k) F` preserves `Matrix.cullisDet` if and only if there exist matrices
`A : Matrix (Fin n) (Fin n) F` and `B : Matrix (Fin k) (Fin k) F` such that
`cullisDet (A.submatrix id σ) * B.det = cullisSign σ` for all `σ : Fin k ↪o Fin n` and
`T X = A * X * B` for all `X`. -/
theorem cullisDet_linear_preserver_even_iff {n k : ℕ} {F : Type*} [Field F]
    (hF : (k : ENat) < ENat.card F) (hk : 3 ≤ k) (hnk : k + 2 ≤ n) (heven : Even (n + k))
    (T : Matrix (Fin n) (Fin k) F →ₗ[F] Matrix (Fin n) (Fin k) F) :
    (∀ X, cullisDet (T X) = cullisDet X) ↔
      ∃ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin k) (Fin k) F),
        (∀ σ : Fin k ↪o Fin n, cullisDet (A.submatrix id σ) * B.det = (cullisSign σ : F)) ∧
        ∀ X, T X = A * X * B := by
  refine ⟨fun hT ↦ ?_, ?_⟩
  · obtain ⟨A, B, -, -, hσ, hTX⟩ :=
      exists_isUnit_mul_mul_of_cullisDet_map_eq_even hF hk hnk heven T hT
    exact ⟨A, B, hσ, hTX⟩
  · rintro ⟨A, B, hσ, hTX⟩ X
    rw [hTX X]
    exact (cullisDet_mul_mul_eq_iff A B).mpr hσ X

end MainClassification

/-! ### 4. Concrete non-identity witnesses over finite fields and `ℚ` -/

section ConcreteWitnesses

private lemma exists_nonidentity_even_preserver {n k : ℕ} {F : Type*} [Field F]
    (hk : 2 ≤ k) (hkn : k ≤ n) (heven : Even (n + k)) :
    ∃ (T : Matrix (Fin n) (Fin k) F →ₗ[F] Matrix (Fin n) (Fin k) F),
      (∀ X, cullisDet (T X) = cullisDet X) ∧ Function.Bijective T ∧
      ∃ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin k) (Fin k) F),
        A ≠ 1 ∧ B ≠ 1 ∧
        (∀ σ : Fin k ↪o Fin n, cullisDet (A.submatrix id σ) * B.det = (cullisSign σ : F)) ∧
        ∀ X, T X = A * X * B := by
  let A : Matrix (Fin n) (Fin n) F := Matrix.of fun r s ↦
    if (s : ℕ) = ((r : ℕ) + 1) % n then
      (-1 : F) ^ (n - 2) * (if (r : ℕ) + 1 < n then 1 else -1)
    else 0
  let B : Matrix (Fin k) (Fin k) F := Matrix.of fun i j ↦
    if i = j then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else 0
  have hAX : ∀ X : Matrix (Fin n) (Fin k) F,
      A * X = cullisShiftEven ⟨1, by omega⟩ ⟨0, by omega⟩ X := fun X ↦ by
    ext r c
    let s₀ : Fin n := ⟨((r : ℕ) + 1) % n, Nat.mod_lt _ (by omega)⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single s₀
      (fun s _ hne ↦ by
        have hval : (s : ℕ) ≠ ((r : ℕ) + 1) % n := fun h ↦ hne (Fin.ext h)
        simp [A, hval])
      (fun h ↦ (h (Finset.mem_univ s₀)).elim), cullisShiftEven_apply]
    simp [A, s₀, show n - 1 - 1 = n - 2 by omega]
  have hBdet : B.det = 1 := by
    rw [det_of_isUpperTriangular (M := B) fun i j hij ↦ by
      have hji : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp (show j < i from hij)
      have hij_ne : i ≠ j := ne_of_gt (show j < i from hij)
      have hi0 : (i : ℕ) ≠ 0 := by omega
      simp [B, hij_ne, hi0]]
    simp [B]
  let T : Matrix (Fin n) (Fin k) F →ₗ[F] Matrix (Fin n) (Fin k) F :=
    { toFun := fun X ↦ A * X * B
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hT : ∀ X, cullisDet (T X) = cullisDet X := fun X ↦ by
    change cullisDet (A * X * B) = cullisDet X
    rw [cullisDet_mul_right, hBdet, mul_one, hAX, cullisDet_cullisShiftEven heven hkn]
  have hAne : A ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    have hmod : (0 : ℕ) ≠ (0 + 1) % n := by rw [Nat.mod_eq_of_lt (by omega)]; decide
    simp [A, hmod] at h00
  have hBne : B ≠ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
    have hne01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun heq ↦ by
      simpa using congrArg Fin.val heq
    simp [B, hne01] at h01
  exact ⟨T, hT, bijective_of_cullisDet_map_eq_even heven hk hkn T hT,
    A, B, hAne, hBne, (cullisDet_mul_mul_eq_iff A B).mp hT, fun _ ↦ rfl⟩

/-- Concrete non-identity witness for `Matrix.cullisDet_linear_preserver_even_iff` on
`Matrix (Fin 5) (Fin 3) (ZMod 5)` (`(3 : ENat) < ENat.card (ZMod 5)`). -/
theorem exists_nonidentity_cullisDet_preserver_fin_five_three_zmod_five :
    (3 : ENat) < ENat.card (ZMod 5) ∧
    ∃ (T : Matrix (Fin 5) (Fin 3) (ZMod 5) →ₗ[ZMod 5] Matrix (Fin 5) (Fin 3) (ZMod 5)),
      (∀ X, cullisDet (T X) = cullisDet X) ∧ Function.Bijective T ∧
      ∃ (A : Matrix (Fin 5) (Fin 5) (ZMod 5)) (B : Matrix (Fin 3) (Fin 3) (ZMod 5)),
        A ≠ 1 ∧ B ≠ 1 ∧
        (∀ σ : Fin 3 ↪o Fin 5, cullisDet (A.submatrix id σ) * B.det = (cullisSign σ : ZMod 5)) ∧
        ∀ X, T X = A * X * B := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, ZMod.card 5]; decide,
    exists_nonidentity_even_preserver (by omega) (by omega) (⟨4, by omega⟩ : Even (5 + 3))⟩

/-- Concrete non-identity witness for `Matrix.cullisDet_linear_preserver_even_iff` on
`Matrix (Fin 5) (Fin 3) ℚ` (`k = 3`, `n = 5`). -/
theorem exists_nonidentity_cullisDet_preserver_fin_five_three_rat :
    ∃ (T : Matrix (Fin 5) (Fin 3) ℚ →ₗ[ℚ] Matrix (Fin 5) (Fin 3) ℚ),
      (∀ X, cullisDet (T X) = cullisDet X) ∧ Function.Bijective T ∧
      ∃ (A : Matrix (Fin 5) (Fin 5) ℚ) (B : Matrix (Fin 3) (Fin 3) ℚ),
        A ≠ 1 ∧ B ≠ 1 ∧
        (∀ σ : Fin 3 ↪o Fin 5, cullisDet (A.submatrix id σ) * B.det = (cullisSign σ : ℚ)) ∧
        ∀ X, T X = A * X * B :=
  exists_nonidentity_even_preserver (by omega) (by omega) (⟨4, by omega⟩ : Even (5 + 3))

/-- Concrete non-identity witness for `Matrix.cullisDet_linear_preserver_even_iff` on
`Matrix (Fin 6) (Fin 4) ℚ` (`k = 4`, `n = 6`). -/
theorem exists_nonidentity_cullisDet_preserver_fin_six_four_rat :
    ∃ (T : Matrix (Fin 6) (Fin 4) ℚ →ₗ[ℚ] Matrix (Fin 6) (Fin 4) ℚ),
      (∀ X, cullisDet (T X) = cullisDet X) ∧ Function.Bijective T ∧
      ∃ (A : Matrix (Fin 6) (Fin 6) ℚ) (B : Matrix (Fin 4) (Fin 4) ℚ),
        A ≠ 1 ∧ B ≠ 1 ∧
        (∀ σ : Fin 4 ↪o Fin 6, cullisDet (A.submatrix id σ) * B.det = (cullisSign σ : ℚ)) ∧
        ∀ X, T X = A * X * B :=
  exists_nonidentity_even_preserver (by omega) (by omega) (⟨5, by omega⟩ : Even (6 + 4))

end ConcreteWitnesses

end Matrix
