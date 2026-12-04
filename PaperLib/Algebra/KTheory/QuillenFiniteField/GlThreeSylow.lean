/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlBlockWreath
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomTorus
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlExtField
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlMonomialLift
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlOddSetup
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlQuatAlg
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlSylowWreath

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semidihedral & Quaternion Sylow `2`-Subgroups of `GL_N(𝔽_q)` (`q ≡ 3 (mod 4)`)

Constructs the rank-`2` semidihedral Sylow `2`-subgroup `SD_{2^{b+2}} ≤ GL_2(F)` (conjugated so it
contains the standard diagonal elementary abelian `2`-subgroup `E_2 = {diag(±1, ±1)}`), its
generalized quaternion Sylow `2`-subgroup `Q_{2^{b+1}} ≤ SL_2(F)` equipped with an explicit
`QuatPresentation`, and the all-rank Sylow `2`-subgroup
`P_N = SylowBlockWreath SD_{2^{b+2}} 2 (N / 2) × C_2^{N % 2} ≤ GL_N(F)` for every finite field `F`
with `4 ∣ |F| + 1` (`b = v_2(|F| + 1) ≥ 2`):

* `dyadicThreeSD`, `dyadicThreeSD_card`: `|SD| = 2^{b + 2}`, `E_2 ≤ SD`.
* `dyadicThreeQuat`, `dyadicThreeQuatPres`: `Q_{2^{b+1}} ≤ SL_2(F)` with `QuatPresentation`.
* `dyadicThreeElemTwoHom`: standard diagonal embedding `E_N = (C_2)^N →* GL_N(F)`.
* `dyadicThreeSylowSubgroup`, `dyadicThreeSylow_coprime_index`, `dyadicThreeSylow_isMonomialIn`:
  all-rank odd-index Sylow `2`-subgroup `P_N ≤ GL_N(F)` containing `E_N` and simultaneously
  monomialized over `AlgebraicClosure F`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §7.
-/

public noncomputable section

open Matrix
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Arithmetic Helpers for `4 ∣ q + 1` -/

section DyadicThreeArith

variable (F : Type) [Field F] [Fintype F]

omit [Field F] in
theorem not_two_dvd_card_of_four_dvd_succ (hq4 : 4 ∣ Fintype.card F + 1) :
    ¬ 2 ∣ Fintype.card F := by
  intro h2
  rcases h2 with ⟨a, ha⟩
  rcases hq4 with ⟨b, hb⟩
  omega

theorem two_cast_ne_zero_of_four_dvd_succ (hq4 : 4 ∣ Fintype.card F + 1) :
    (2 : F) ≠ 0 := by
  intro h0
  have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h0
  have hprime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hchar : ringChar F = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd).resolve_left hprime.ne_one
  have hchar_dvd : ringChar F ∣ Fintype.card F := by
    rcases FiniteField.card F (ringChar F) with ⟨k, hk⟩
    rw [hk.2]; exact dvd_pow_self _ k.ne_zero
  exact not_two_dvd_card_of_four_dvd_succ F hq4 (hchar ▸ hchar_dvd)

theorem two_cast_ne_zero_algClos_of_four_dvd_succ (hq4 : 4 ∣ Fintype.card F + 1) :
    (2 : AlgebraicClosure F) ≠ 0 := fun h0 ↦ by
  have h2 : algebraMap F (AlgebraicClosure F) 2 = 0 := by rw [map_ofNat]; exact h0
  exact two_cast_ne_zero_of_four_dvd_succ F hq4
    ((algebraMap F (AlgebraicClosure F)).injective (h2.trans (map_zero _).symm))

private lemma le_multiplicity_two_of_pow_dvd' {n k : ℕ} (hn : n ≠ 0) (h : 2 ^ k ∣ n) :
    k ≤ multiplicity 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : ∀ m : ℕ, m ≤ multiplicity 2 (2 ^ m) := fun m ↦ by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [pow_succ, Nat.multiplicity_mul (pow_ne_zero m (by decide)) (by decide)]
      have h1 : 1 ≤ multiplicity 2 2 := one_le_multiplicity_of_dvd (by decide) (dvd_refl 2)
      omega
  rcases h with ⟨c, rfl⟩
  have hc : c ≠ 0 := right_ne_zero_of_mul hn
  rw [Nat.multiplicity_mul (pow_ne_zero k (by decide)) hc]
  have := hpow k; omega

/-- `2`-adic valuation `b = v_2(|F| + 1) ≥ 2` when `4 ∣ |F| + 1`. -/
def dyadicThreeExp : ℕ :=
  multiplicity 2 (Fintype.card F + 1)

omit [Field F] in
theorem dyadicThreeExp_eq : dyadicThreeExp F = multiplicity 2 (Fintype.card F + 1) := by rfl

omit [Field F] in
theorem two_le_dyadicThreeExp (hq4 : 4 ∣ Fintype.card F + 1) :
    2 ≤ dyadicThreeExp F := by
  exact le_multiplicity_two_of_pow_dvd' (Nat.succ_ne_zero _) (by simpa using hq4)

/-- Half-order `m = 2^{b - 1} ≥ 2` (even) of the quaternion Sylow subgroup `Q_{4m}`. -/
abbrev dyadicThreeHalfOrder : ℕ :=
  2 ^ (dyadicThreeExp F - 1)

omit [Field F] in
theorem two_le_dyadicThreeHalfOrder (hq4 : 4 ∣ Fintype.card F + 1) :
    2 ≤ dyadicThreeHalfOrder F := by
  have hb := two_le_dyadicThreeExp F hq4
  have h : 2 ^ 1 ≤ 2 ^ (dyadicThreeExp F - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  simpa [dyadicThreeHalfOrder] using h

omit [Field F] in
theorem even_dyadicThreeHalfOrder (hq4 : 4 ∣ Fintype.card F + 1) :
    Even (dyadicThreeHalfOrder F) := by
  have hb := two_le_dyadicThreeExp F hq4
  have hdvd : 2 ∣ 2 ^ (dyadicThreeExp F - 1) := dvd_pow_self 2 (by omega)
  exact even_iff_two_dvd.mpr hdvd

/-- Order `2^{b + 1}` of the cyclic subgroup `⟨x⟩ ≤ SD_{2^{b+2}}`. -/
abbrev dyadicThreeCycOrder : ℕ :=
  2 ^ (dyadicThreeExp F + 1)

theorem dyadicThreeCycOrder_dvd_sq_sub_one (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeCycOrder F ∣ Fintype.card F ^ 2 - 1 := by
  have h2_q1 : 2 ∣ Fintype.card F - 1 := by
    rcases hq4 with ⟨t, ht⟩; exact ⟨2 * t - 1, by omega⟩
  have hb_dvd : 2 ^ dyadicThreeExp F ∣ Fintype.card F + 1 := pow_multiplicity_dvd _ _
  have hfac : (Fintype.card F - 1) * (Fintype.card F + 1) = Fintype.card F ^ 2 - 1 := by
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    zify [hq1, Nat.one_le_pow 2 (Fintype.card F) hq1]; ring
  rw [← hfac, dyadicThreeCycOrder, pow_succ']
  exact mul_dvd_mul h2_q1 hb_dvd

omit [Field F] in
theorem dyadicThree_odd_cofactor (_hq4 : 4 ∣ Fintype.card F + 1) :
    ∃ u : ℕ, Fintype.card F + 1 = 2 ^ dyadicThreeExp F * u ∧ ¬ 2 ∣ u := by
  rcases (pow_multiplicity_dvd 2 (Fintype.card F + 1)) with ⟨u, hu⟩
  refine ⟨u, hu, fun h2u ↦ ?_⟩
  have hpow : 2 ^ (dyadicThreeExp F + 1) ∣ Fintype.card F + 1 := by
    rw [hu, pow_succ]; exact mul_dvd_mul_left _ h2u
  have hle := le_multiplicity_two_of_pow_dvd' (Nat.succ_ne_zero _) hpow
  rw [← dyadicThreeExp_eq] at hle; omega

end DyadicThreeArith

/-! ### 2. Rank-`2` Semidihedral Subgroup `SD_{2^{b+2}}` Containing `E_2` -/

section DyadicThreeRankTwo

variable (F : Type) [Field F] [Fintype F]

/-- Primitive `2^{b+1}`-th root of unity `t ∈ (FiniteExtField F 2)ˣ`. -/
def dyadicThreeExtUnit (_hq4 : 4 ∣ Fintype.card F + 1) : (FiniteExtField F 2)ˣ :=
  extPrimElem F 2 (by decide) ^ ((Fintype.card F ^ 2 - 1) / dyadicThreeCycOrder F)

theorem orderOf_dyadicThreeExtUnit (hq4 : 4 ∣ Fintype.card F + 1) :
    orderOf (dyadicThreeExtUnit F hq4) = dyadicThreeCycOrder F := by
  let _ : Fintype (FiniteExtField F 2) := fintypeFiniteExtField F 2 (by decide)
  have hdvd := dyadicThreeCycOrder_dvd_sq_sub_one F hq4
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hsq4 : 4 ≤ Fintype.card F ^ 2 := by nlinarith
  have hne : Fintype.card F ^ 2 - 1 ≠ 0 := by omega
  rw [dyadicThreeExtUnit, orderOf_pow, orderOf_extPrimElem F 2 (by decide),
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd), Nat.div_div_self hdvd hne]

theorem dyadicThreeExtUnit_pow_half (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeExtUnit F hq4 ^ (2 ^ dyadicThreeExp F) = (-1 : (FiniteExtField F 2)ˣ) := by
  let _ : Fintype (FiniteExtField F 2) := fintypeFiniteExtField F 2 (by decide)
  set u := dyadicThreeExtUnit F hq4 ^ (2 ^ dyadicThreeExp F)
  have hmul : 2 ^ dyadicThreeExp F * 2 = dyadicThreeCycOrder F := by
    rw [dyadicThreeCycOrder, pow_succ]
  have hord : orderOf u = 2 := by
    rw [orderOf_pow, orderOf_dyadicThreeExtUnit F hq4,
      Nat.gcd_eq_right ⟨2, hmul.symm⟩, ← hmul,
      Nat.mul_div_cancel_left 2 (Nat.pow_pos (by decide))]
  have hpow2 : u ^ 2 = 1 := by
    have h := pow_orderOf_eq_one u
    rw [hord] at h
    exact h
  have hsq : (u : FiniteExtField F 2) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hpow2, Units.val_one]
  have hne : (u : FiniteExtField F 2) ≠ 1 := fun h1 ↦ by
    have hu1 : u = 1 := Units.ext h1
    rw [hu1, orderOf_one] at hord; omega
  have hfac : ((u : FiniteExtField F 2) - 1) * ((u : FiniteExtField F 2) + 1) = 0 := by
    linear_combination hsq
  have hadd : (u : FiniteExtField F 2) + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  exact Units.ext (eq_neg_of_add_eq_zero_left hadd)

theorem dyadicThreeExtUnit_pow_card_add_one (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeExtUnit F hq4 ^ (Fintype.card F + 1) = (-1 : (FiniteExtField F 2)ˣ) := by
  rcases dyadicThree_odd_cofactor F hq4 with ⟨u, hu, hu_odd⟩
  rw [hu, pow_mul, dyadicThreeExtUnit_pow_half F hq4]
  have hmod : u % 2 = 1 := by omega
  conv_lhs => rw [← Nat.div_add_mod u 2]
  rw [pow_add, pow_mul, show (-1 : (FiniteExtField F 2)ˣ) ^ 2 = 1 by simp,
    one_pow, one_mul, hmod, pow_one]

/-- Exact Frobenius matrix entries of `extFrobMat F 2`: upper-triangular with diagonal `(1, -1)`. -/
theorem extFrobMat_two_entries (_hq4 : 4 ∣ Fintype.card F + 1) :
    (extFrobMat F 2 (by decide)).1 0 0 = 1 ∧
    (extFrobMat F 2 (by decide)).1 1 0 = 0 ∧
    (extFrobMat F 2 (by decide)).1 1 1 = -1 := by
  let ι := algebraMap F (AlgebraicClosure F)
  let y := (extFrobMat F 2 (by decide)).1
  let α₀ := extPrimConj F 2 (by decide) 0
  let α₁ := extPrimConj F 2 (by decide) 1
  have hα_ne : α₀ ≠ α₁ := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (extPrimConj_injective F 2 (by decide) h)
  have hsub_ne : α₀ - α₁ ≠ 0 := sub_ne_zero.mpr hα_ne
  have hmat := extDiagMat_mul_extFrobMat F 2 (by decide)
  have hσ_ne1 : (extCyclePerm 2 (by decide))⁻¹ ≠ 1 := fun h1 ↦ by
    have hmon1 :
        monomialMatrix (1 : Equiv.Perm (Fin 2)) (fun _ ↦ (1 : AlgebraicClosure F)) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [monomialMatrix_apply, Matrix.one_apply, hij]
    rw [h1, hmon1, Matrix.one_mul] at hmat
    have hy1 : (extFrobMat F 2 (by decide)).1.map ι = 1 := by
      have hU := congrArg ((extDiagMat F 2 (by decide))⁻¹.1 * ·) hmat
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at hU
      exact hU
    have hy_one : extFrobMat F 2 (by decide) = 1 := Units.ext <| by
      ext i j
      apply ι.injective
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (AlgebraicClosure F) ↦ M i j) hy1
      simpa [Matrix.one_apply] using h
    have hconj := extFrobMat_conj_extBlockHom F 2 (by decide) (extPrimElem F 2 (by decide))
    rw [hy_one, inv_one, one_mul, mul_one] at hconj
    have heq := extBlockHom_injective F 2 (by decide) hconj
    have hpow : (extPrimElem F 2 (by decide)) ^ (Fintype.card F - 1) = 1 := by
      apply mul_right_cancel (b := extPrimElem F 2 (by decide))
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos, ← heq]
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    rw [orderOf_extPrimElem F 2 (by decide)] at hdvd
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hq1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
    have hle := Nat.le_of_dvd (by omega : 0 < Fintype.card F - 1) hdvd
    zify [show 1 ≤ Fintype.card F by omega, hq1] at hle
    nlinarith
  have hinv0 : (extCyclePerm 2 (by decide))⁻¹ 0 = 1 := by
    set σ := (extCyclePerm 2 (by decide))⁻¹
    have h0 := (σ 0).isLt
    by_contra hne
    have hσ0 : σ 0 = 0 := Fin.ext (by
      have h1 : (σ 0).val ≠ 1 := fun h ↦ hne (Fin.ext h)
      omega)
    have hσ1 : σ 1 = 1 := by
      by_contra h1ne
      have h10 : σ 1 = 0 := Fin.ext (by
        have := (σ 1).isLt; have : (σ 1).val ≠ 1 := fun h ↦ h1ne (Fin.ext h); omega)
      exact (by decide : (0 : Fin 2) ≠ 1) (σ.injective (hσ0.trans h10.symm))
    exact hσ_ne1 (Equiv.ext fun i ↦ by fin_cases i <;> [exact hσ0; exact hσ1])
  have hinv1 : (extCyclePerm 2 (by decide))⁻¹ 1 = 0 := by
    set σ := (extCyclePerm 2 (by decide))⁻¹
    by_contra hne
    have hσ1 : σ 1 = 1 := Fin.ext (by
      have := (σ 1).isLt
      have h0 : (σ 1).val ≠ 0 := fun h ↦ hne (Fin.ext h)
      omega)
    exact (by decide : (0 : Fin 2) ≠ 1) (σ.injective (hinv0.trans hσ1.symm))
  have hE : ∀ i j : Fin 2,
      (extDiagMat F 2 (by decide)).1 i 0 * ι (y 0 j) +
        (extDiagMat F 2 (by decide)).1 i 1 * ι (y 1 j) =
      (monomialMatrix (extCyclePerm 2 (by decide))⁻¹ (fun _ ↦ (1 : AlgebraicClosure F)) *
        (extDiagMat F 2 (by decide)).1) i j := fun i j ↦ by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (AlgebraicClosure F) ↦ M i j) hmat
    simpa [y, ι, Matrix.mul_apply, Fin.sum_univ_two] using h
  have h00 := hE 0 0
  have h10 := hE 1 0
  have h01 := hE 0 1
  have h11 := hE 1 1
  simp only [extDiagMat_val, Matrix.mul_apply, Fin.sum_univ_two, monomialMatrix_apply, hinv0, hinv1,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, zero_mul, add_zero,
    zero_add] at h00 h10 h01 h11
  change ι (y 0 0) + α₀ * ι (y 1 0) = 1 at h00
  change ι (y 0 0) + α₁ * ι (y 1 0) = 1 at h10
  change ι (y 0 1) + α₀ * ι (y 1 1) = α₁ at h01
  change ι (y 0 1) + α₁ * ι (y 1 1) = α₀ at h11
  have hy10 : y 1 0 = 0 := ι.injective <| by
    rw [map_zero]
    have hdiff : (α₀ - α₁) * ι (y 1 0) = 0 := by linear_combination h00 - h10
    exact (mul_eq_zero.mp hdiff).resolve_left hsub_ne
  have hy00 : y 0 0 = 1 := ι.injective <| by
    rw [hy10, map_zero, mul_zero, add_zero] at h00
    exact h00.trans (map_one ι).symm
  have hy11 : y 1 1 = -1 := ι.injective <| by
    rw [map_neg, map_one]
    have hdiff : (α₀ - α₁) * (ι (y 1 1) + 1) = 0 := by linear_combination h01 - h11
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hdiff).resolve_left hsub_ne)
  exact ⟨hy00, hy10, hy11⟩

/-- Upper-unitriangular basis-change matrix `C = ![![1, t₀/2], ![0, 1]] ∈ GL_2(F)` conjugating
`extFrobMat F 2` to `diag(1, -1)`. -/
def dyadicThreeConjMat (_hq4 : 4 ∣ Fintype.card F + 1) :
    Matrix.GeneralLinearGroup (Fin 2) F :=
  let c : F := (2 : F)⁻¹ * (extFrobMat F 2 (by decide)).1 0 1
  { val := Matrix.of ![![1, c], ![0, 1]]
    inv := Matrix.of ![![1, -c], ![0, 1]]
    val_inv := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    inv_val := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }

theorem dyadicThreeConjMat_conj_frob (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeConjMat F hq4 * extFrobMat F 2 (by decide) * (dyadicThreeConjMat F hq4)⁻¹ =
      glDiagUnits ![(1 : Fˣ), (-1 : Fˣ)] := by
  have hent := extFrobMat_two_entries F hq4
  have h2ne := two_cast_ne_zero_of_four_dvd_succ F hq4
  apply Units.ext; rw [Units.val_mul, Units.val_mul, glDiagUnits_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dyadicThreeConjMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      hent.1, hent.2.1, hent.2.2]
  field_simp [h2ne]; ring

/-- Conjugated rank-`2` cyclic generator `x = C * extBlockHom(t) * C⁻¹ ∈ GL_2(F)` of order
`2^{b+1}`. -/
def dyadicThreeX (hq4 : 4 ∣ Fintype.card F + 1) : Matrix.GeneralLinearGroup (Fin 2) F :=
  dyadicThreeConjMat F hq4 *
    extBlockHom F 2 (by decide) (dyadicThreeExtUnit F hq4) *
    (dyadicThreeConjMat F hq4)⁻¹

/-- Conjugated Frobenius reflection `y = C * extFrobMat * C⁻¹ = diag(1, -1) ∈ GL_2(F)`. -/
def dyadicThreeY (_hq4 : 4 ∣ Fintype.card F + 1) : Matrix.GeneralLinearGroup (Fin 2) F :=
  glDiagUnits ![(1 : Fˣ), (-1 : Fˣ)]

theorem dyadicThreeY_eq_conj_frob (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeY F hq4 =
      dyadicThreeConjMat F hq4 * extFrobMat F 2 (by decide) * (dyadicThreeConjMat F hq4)⁻¹ :=
  (dyadicThreeConjMat_conj_frob F hq4).symm

theorem orderOf_dyadicThreeX (hq4 : 4 ∣ Fintype.card F + 1) :
    orderOf (dyadicThreeX F hq4) = dyadicThreeCycOrder F := by
  have hord0 : orderOf (extBlockHom F 2 (by decide) (dyadicThreeExtUnit F hq4)) =
      dyadicThreeCycOrder F := by
    rw [orderOf_injective _ (extBlockHom_injective F 2 (by decide)),
      orderOf_dyadicThreeExtUnit F hq4]
  have hpow_iff : ∀ k : ℕ, dyadicThreeX F hq4 ^ k = 1 ↔
      extBlockHom F 2 (by decide) (dyadicThreeExtUnit F hq4) ^ k = 1 := fun k ↦ by
    unfold dyadicThreeX
    rw [conj_pow]
    constructor
    · intro h
      have h1 := congrArg (fun M ↦ (dyadicThreeConjMat F hq4)⁻¹ * M * dyadicThreeConjMat F hq4) h
      simpa [mul_assoc] using h1
    · intro h; rw [h, mul_one, mul_inv_cancel]
  have hdvd1 : orderOf (dyadicThreeX F hq4) ∣ dyadicThreeCycOrder F :=
    orderOf_dvd_of_pow_eq_one ((hpow_iff _).mpr (by rw [← hord0, pow_orderOf_eq_one]))
  have hdvd2 : dyadicThreeCycOrder F ∣ orderOf (dyadicThreeX F hq4) :=
    hord0 ▸ orderOf_dvd_of_pow_eq_one ((hpow_iff _).mp (pow_orderOf_eq_one _))
  exact Nat.dvd_antisymm hdvd1 hdvd2

theorem dyadicThreeX_pow_half (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeX F hq4 ^ (2 ^ dyadicThreeExp F) = (-1 : Matrix.GeneralLinearGroup (Fin 2) F) := by
  have hpow : dyadicThreeX F hq4 ^ (2 ^ dyadicThreeExp F) =
      dyadicThreeConjMat F hq4 *
        extBlockHom F 2 (by decide) (dyadicThreeExtUnit F hq4 ^ (2 ^ dyadicThreeExp F)) *
        (dyadicThreeConjMat F hq4)⁻¹ := by
    unfold dyadicThreeX; rw [conj_pow, map_pow]
  rw [hpow, dyadicThreeExtUnit_pow_half F hq4]
  have hneg : extBlockHom F 2 (by decide) (-1 : (FiniteExtField F 2)ˣ) =
      (-1 : Matrix.GeneralLinearGroup (Fin 2) F) := by
    apply Units.ext
    rw [extBlockHom_val]
    have h1 : extMulMat F 2 (by decide) (-1 : FiniteExtField F 2) =
        -(1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [map_neg, map_one]
    exact h1
  rw [hneg]
  apply Units.ext
  simp

theorem dyadicThreeY_sq (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeY F hq4 ^ 2 = 1 := by
  apply Units.ext; rw [dyadicThreeY, Units.val_pow_eq_pow_val, sq, glDiagUnits_val,
    Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem dyadicThreeY_conj_X (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeY F hq4 * dyadicThreeX F hq4 * (dyadicThreeY F hq4)⁻¹ =
      dyadicThreeX F hq4 ^ (Fintype.card F) := by
  have hraw := extFrobMat_conj_extBlockHom F 2 (by decide) (dyadicThreeExtUnit F hq4)
  rw [dyadicThreeY_eq_conj_frob, dyadicThreeX]
  have h1 : (dyadicThreeConjMat F hq4 * extFrobMat F 2 (by decide) *
        (dyadicThreeConjMat F hq4)⁻¹) *
      (dyadicThreeConjMat F hq4 * extBlockHom F 2 (by decide) (dyadicThreeExtUnit F hq4) *
        (dyadicThreeConjMat F hq4)⁻¹) *
      (dyadicThreeConjMat F hq4 * extFrobMat F 2 (by decide) *
        (dyadicThreeConjMat F hq4)⁻¹)⁻¹ =
      dyadicThreeConjMat F hq4 *
        (extFrobMat F 2 (by decide) *
          extBlockHom F 2 (by decide) (dyadicThreeExtUnit F hq4) *
          (extFrobMat F 2 (by decide))⁻¹) *
        (dyadicThreeConjMat F hq4)⁻¹ := by group
  rw [h1, hraw, map_pow, conj_pow]

theorem det_dyadicThreeY (hq4 : 4 ∣ Fintype.card F + 1) :
    Matrix.GeneralLinearGroup.det (dyadicThreeY F hq4) = (-1 : Fˣ) := by
  apply Units.ext
  change Matrix.det (dyadicThreeY F hq4).1 = -1
  rw [dyadicThreeY, glDiagUnits_val, Matrix.det_diagonal, Fin.prod_univ_two]
  simp

theorem det_dyadicThreeX (hq4 : 4 ∣ Fintype.card F + 1) :
    Matrix.GeneralLinearGroup.det (dyadicThreeX F hq4) = (-1 : Fˣ) := by
  have hdet_conj : Matrix.GeneralLinearGroup.det (dyadicThreeX F hq4) =
      Matrix.GeneralLinearGroup.det (extBlockHom F 2 (by decide) (dyadicThreeExtUnit F hq4)) := by
    unfold dyadicThreeX; simp [map_mul, mul_comm, mul_left_comm]
  rw [hdet_conj]
  apply Units.ext
  apply (algebraMap F (AlgebraicClosure F)).injective
  have hdet_val : ((Matrix.GeneralLinearGroup.det
        (extBlockHom F 2 (by decide) (dyadicThreeExtUnit F hq4)) : Fˣ) : F) =
      Matrix.det (extMulMat F 2 (by decide) (dyadicThreeExtUnit F hq4).1) := by
    change Matrix.det (extBlockHom F 2 (by decide) (dyadicThreeExtUnit F hq4)).1 = _
    rw [extBlockHom_val]
  rw [Units.val_neg, Units.val_one, map_neg, map_one, hdet_val,
    RingHom.map_det (algebraMap F (AlgebraicClosure F))]
  have hdiag := extDiagMat_mul_extMulMat F 2 (by decide) (dyadicThreeExtUnit F hq4).1
  have hdet_eq := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two] at hdet_eq
  have hU_ne : (extDiagMat F 2 (by decide)).1.det ≠ 0 :=
    isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp (extDiagMat F 2 (by decide)).isUnit)
  have hval : Matrix.det ((extMulMat F 2 (by decide) (dyadicThreeExtUnit F hq4).1).map
      (algebraMap F (AlgebraicClosure F))) =
      ((dyadicThreeExtUnit F hq4).1 : AlgebraicClosure F) ^ (Fintype.card F + 1) := by
    have hmul : (extDiagMat F 2 (by decide)).1.det *
        Matrix.det ((extMulMat F 2 (by decide) (dyadicThreeExtUnit F hq4).1).map
          (algebraMap F (AlgebraicClosure F))) =
        (extDiagMat F 2 (by decide)).1.det *
          (((dyadicThreeExtUnit F hq4).1 : AlgebraicClosure F) ^ (Fintype.card F + 1)) := by
      rw [hdet_eq, mul_comm]
      congr 1
      simp only [Fin.val_zero, pow_zero, pow_one, Fin.val_one, mul_one, pow_succ']
    exact mul_left_cancel₀ hU_ne hmul
  change ((extMulMat F 2 (by decide) (dyadicThreeExtUnit F hq4).1).map
      (algebraMap F (AlgebraicClosure F))).det = -1
  rw [hval]
  have hpow := congrArg (fun u : (FiniteExtField F 2)ˣ ↦ (u.1 : AlgebraicClosure F))
    (dyadicThreeExtUnit_pow_card_add_one F hq4)
  simpa [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow] using hpow

/-- Rank-`2` semidihedral Sylow `2`-subgroup `SD_{2^{b+2}} = ⟨x, y⟩ ≤ GL_2(F)`, containing the
standard diagonal `E_2 = {diag(±1, ±1)}`. -/
def dyadicThreeSD (hq4 : 4 ∣ Fintype.card F + 1) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) F) :=
  Subgroup.closure {dyadicThreeX F hq4, dyadicThreeY F hq4}

theorem dyadicThreeX_mem_SD (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeX F hq4 ∈ dyadicThreeSD F hq4 :=
  Subgroup.subset_closure (Set.mem_insert _ _)

theorem dyadicThreeY_mem_SD (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeY F hq4 ∈ dyadicThreeSD F hq4 :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

theorem dyadicThreeY_notMem_zpowers_X (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeY F hq4 ∉ Subgroup.zpowers (dyadicThreeX F hq4) := by
  intro hmem
  rcases hmem with ⟨k, hk⟩
  have hcomm : dyadicThreeY F hq4 * dyadicThreeX F hq4 =
      dyadicThreeX F hq4 * dyadicThreeY F hq4 := by
    rw [← hk]; group
  have hconj := dyadicThreeY_conj_X F hq4
  rw [hcomm, mul_inv_cancel_right] at hconj
  have hq1 : dyadicThreeX F hq4 ^ (Fintype.card F - 1) = 1 := by
    have hq_pos : 1 ≤ Fintype.card F := Fintype.card_pos
    apply mul_left_cancel (a := dyadicThreeX F hq4)
    rw [← pow_succ', Nat.sub_add_cancel hq_pos, mul_one, ← hconj]
  have hdvd : dyadicThreeCycOrder F ∣ Fintype.card F - 1 := by
    rw [← orderOf_dyadicThreeX F hq4]; exact orderOf_dvd_of_pow_eq_one hq1
  have hb := two_le_dyadicThreeExp F hq4
  have h4_sub : 4 ∣ Fintype.card F - 1 :=
    dvd_trans (show 2 ^ 2 ∣ dyadicThreeCycOrder F from Nat.pow_dvd_pow 2 (by omega)) hdvd
  rcases h4_sub with ⟨a, ha⟩; rcases hq4 with ⟨b, hb'⟩; omega

theorem dyadicThreeSD_mem_iff (hq4 : 4 ∣ Fintype.card F + 1)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    g ∈ dyadicThreeSD F hq4 ↔
      ∃ s : Fin (dyadicThreeCycOrder F),
        g = dyadicThreeX F hq4 ^ s.val ∨ g = dyadicThreeX F hq4 ^ s.val * dyadicThreeY F hq4 := by
  let x := dyadicThreeX F hq4
  let y := dyadicThreeY F hq4
  let n := dyadicThreeCycOrder F
  have hn_pos : 0 < n := Nat.pow_pos (by decide)
  have hx_pow_n : x ^ n = 1 := by
    change dyadicThreeX F hq4 ^ dyadicThreeCycOrder F = 1
    rw [← orderOf_dyadicThreeX F hq4, pow_orderOf_eq_one]
  have hx_mod : ∀ k : ℕ, x ^ (k % n) = x ^ k := fun k ↦ by
    conv_rhs => rw [← Nat.div_add_mod k n]
    rw [pow_add, pow_mul, hx_pow_n, one_pow, one_mul]
  have hy_x_pow : ∀ k : ℕ, y * x ^ k = x ^ (k * Fintype.card F) * y := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hyx : y * x = x ^ Fintype.card F * y := by
        have h := congrArg (· * y) (dyadicThreeY_conj_X F hq4)
        dsimp only [x, y] at h ⊢
        simpa [mul_assoc] using h
      rw [pow_succ', ← mul_assoc, hyx, mul_assoc, ih, ← mul_assoc, ← pow_add,
        Nat.succ_mul, add_comm]
  let S : Subgroup (Matrix.GeneralLinearGroup (Fin 2) F) :=
    { carrier := {g | ∃ s : Fin n, g = x ^ s.val ∨ g = x ^ s.val * y}
      one_mem' := ⟨⟨0, hn_pos⟩, Or.inl (by simp)⟩
      mul_mem' := by
        rintro g₁ g₂ ⟨s₁, rfl | rfl⟩ ⟨s₂, rfl | rfl⟩
        · refine ⟨⟨(s₁.val + s₂.val) % n, Nat.mod_lt _ hn_pos⟩, Or.inl ?_⟩
          rw [hx_mod, pow_add]
        · refine ⟨⟨(s₁.val + s₂.val) % n, Nat.mod_lt _ hn_pos⟩, Or.inr ?_⟩
          rw [hx_mod, pow_add, mul_assoc]
        · refine ⟨⟨(s₁.val + s₂.val * Fintype.card F) % n, Nat.mod_lt _ hn_pos⟩, Or.inr ?_⟩
          rw [hx_mod, pow_add, mul_assoc, hy_x_pow, ← mul_assoc]
        · refine ⟨⟨(s₁.val + s₂.val * Fintype.card F) % n, Nat.mod_lt _ hn_pos⟩, Or.inl ?_⟩
          rw [hx_mod, pow_add, mul_assoc, ← mul_assoc y, hy_x_pow, mul_assoc, ← sq,
            dyadicThreeY_sq F hq4, mul_one]
      inv_mem' := by
        rintro g ⟨s, rfl | rfl⟩
        · refine ⟨⟨(n - s.val) % n, Nat.mod_lt _ hn_pos⟩, Or.inl ?_⟩
          rw [hx_mod]
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt s.isLt), hx_pow_n]
        · refine ⟨⟨((n - s.val) * Fintype.card F) % n, Nat.mod_lt _ hn_pos⟩, Or.inr ?_⟩
          rw [hx_mod]
          apply inv_eq_of_mul_eq_one_right
          rw [mul_assoc, ← mul_assoc y, hy_x_pow, mul_assoc, ← sq, dyadicThreeY_sq F hq4, mul_one,
            ← pow_add]
          have hq_sq : x ^ (Fintype.card F ^ 2) = x := by
            have hq2 : 1 ≤ Fintype.card F ^ 2 := by
              have := Fintype.one_lt_card (α := F); nlinarith
            have hdvd : n ∣ Fintype.card F ^ 2 - 1 :=
              dyadicThreeCycOrder_dvd_sq_sub_one F hq4
            rcases hdvd with ⟨k, hk⟩
            have hqeq : Fintype.card F ^ 2 = n * k + 1 := by omega
            rw [hqeq, pow_succ, pow_mul, hx_pow_n, one_pow, one_mul]
          have hexp : s.val + (n - s.val) * Fintype.card F * Fintype.card F =
              s.val + Fintype.card F ^ 2 * (n - s.val) := by ring
          rw [hexp, pow_add, pow_mul, hq_sq, ← pow_add, Nat.add_sub_of_le (le_of_lt s.isLt),
            hx_pow_n] }
  have hSD_eq : dyadicThreeSD F hq4 = S := by
    apply le_antisymm
    · rw [dyadicThreeSD, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · have h1n : 1 < n := by
          have hb := two_le_dyadicThreeExp F hq4
          change 1 < 2 ^ (dyadicThreeExp F + 1)
          have h8 : 2 ^ 3 ≤ 2 ^ (dyadicThreeExp F + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact ⟨⟨1, h1n⟩, Or.inl (by simp [x])⟩
      · exact ⟨⟨0, hn_pos⟩, Or.inr (by simp [y])⟩
    · rintro g ⟨s, rfl | rfl⟩
      · exact Subgroup.pow_mem _ (dyadicThreeX_mem_SD F hq4) _
      · exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (dyadicThreeX_mem_SD F hq4) _)
          (dyadicThreeY_mem_SD F hq4)
  rw [hSD_eq]
  rfl

/-- Canonical bijection `Fin (2^{b+1}) ⊕ Fin (2^{b+1}) ≃ dyadicThreeSD F hq4`. -/
def dyadicThreeSDEquiv (hq4 : 4 ∣ Fintype.card F + 1) :
    Fin (dyadicThreeCycOrder F) ⊕ Fin (dyadicThreeCycOrder F) ≃ dyadicThreeSD F hq4 :=
  Equiv.ofBijective
    (fun p ↦ match p with
      | Sum.inl s => ⟨dyadicThreeX F hq4 ^ s.val,
          Subgroup.pow_mem _ (dyadicThreeX_mem_SD F hq4) _⟩
      | Sum.inr s => ⟨dyadicThreeX F hq4 ^ s.val * dyadicThreeY F hq4,
          Subgroup.mul_mem _ (Subgroup.pow_mem _ (dyadicThreeX_mem_SD F hq4) _)
            (dyadicThreeY_mem_SD F hq4)⟩)
    ⟨fun p₁ p₂ hp ↦ by
      have hval := congrArg Subtype.val hp
      have hinj : ∀ {s t : Fin (dyadicThreeCycOrder F)},
          dyadicThreeX F hq4 ^ s.val = dyadicThreeX F hq4 ^ t.val → s = t := fun {s t} h ↦ by
        apply Fin.ext
        have hmod := pow_eq_pow_iff_modEq.mp h
        rw [orderOf_dyadicThreeX F hq4, Nat.ModEq, Nat.mod_eq_of_lt s.isLt,
          Nat.mod_eq_of_lt t.isLt] at hmod
        exact hmod
      have hdisj : ∀ (s t : Fin (dyadicThreeCycOrder F)),
          dyadicThreeX F hq4 ^ s.val ≠ dyadicThreeX F hq4 ^ t.val * dyadicThreeY F hq4 :=
          fun s t heq ↦ dyadicThreeY_notMem_zpowers_X F hq4 (by
            have hy : dyadicThreeY F hq4 =
                (dyadicThreeX F hq4 ^ t.val)⁻¹ * dyadicThreeX F hq4 ^ s.val := by
              rw [heq, inv_mul_cancel_left]
            rw [hy]
            exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers _ t.val))
              (Subgroup.npow_mem_zpowers _ s.val))
      rcases p₁ with s | s <;> rcases p₂ with t | t
      · exact congrArg Sum.inl (hinj hval)
      · exact absurd hval (hdisj s t)
      · exact absurd hval.symm (hdisj t s)
      · exact congrArg Sum.inr (hinj (mul_right_cancel hval)),
    fun ⟨g, hg⟩ ↦ by
      rcases (dyadicThreeSD_mem_iff F hq4 g).mp hg with ⟨s, hs | hs⟩
      · exact ⟨Sum.inl s, Subtype.ext hs.symm⟩
      · exact ⟨Sum.inr s, Subtype.ext hs.symm⟩⟩

theorem dyadicThreeSD_card (hq4 : 4 ∣ Fintype.card F + 1) :
    Nat.card (dyadicThreeSD F hq4) = 2 ^ (dyadicThreeExp F + 2) := by
  rw [← Nat.card_congr (dyadicThreeSDEquiv F hq4), Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_fin]
  change 2 ^ (dyadicThreeExp F + 1) + 2 ^ (dyadicThreeExp F + 1) = 2 ^ (dyadicThreeExp F + 2)
  rw [← two_mul, ← pow_succ']

/-! ### 3. Generalized Quaternion Sylow `2`-Subgroup `Q_{2^{b+1}} ≤ SL_2(F)` and Two `Q_8`s -/

/-- Generalized quaternion Sylow `2`-subgroup `Q = ⟨x^2, x * y⟩ ≤ SL_2(F) ∩ SD`. -/
@[expose] def dyadicThreeQuat (hq4 : 4 ∣ Fintype.card F + 1) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) F) :=
  Subgroup.closure {dyadicThreeX F hq4 ^ 2, dyadicThreeX F hq4 * dyadicThreeY F hq4}

theorem dyadicThreeQuat_le_SD (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeQuat F hq4 ≤ dyadicThreeSD F hq4 := by
  rw [dyadicThreeQuat, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · exact Subgroup.pow_mem _ (dyadicThreeX_mem_SD F hq4) 2
  · exact Subgroup.mul_mem _ (dyadicThreeX_mem_SD F hq4) (dyadicThreeY_mem_SD F hq4)

theorem dyadicThreeQuat_det_one (hq4 : 4 ∣ Fintype.card F + 1)
    {g : Matrix.GeneralLinearGroup (Fin 2) F} (hg : g ∈ dyadicThreeQuat F hq4) :
    Matrix.GeneralLinearGroup.det g = 1 := by
  refine Subgroup.closure_induction (p := fun h _ ↦ Matrix.GeneralLinearGroup.det h = 1)
    ?_ ?_ ?_ ?_ hg
  · rintro h (rfl | rfl)
    · rw [map_pow, det_dyadicThreeX F hq4]; simp
    · rw [map_mul, det_dyadicThreeX F hq4, det_dyadicThreeY F hq4]; simp
  · exact map_one _
  · intro a b _ _ ha hb; rw [map_mul, ha, hb, one_mul]
  · intro a _ ha; rw [map_inv, ha, inv_one]

theorem dyadicThreeX_pow_card_add_one (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeX F hq4 ^ (Fintype.card F + 1) = (-1 : Matrix.GeneralLinearGroup (Fin 2) F) := by
  let b := dyadicThreeExp F
  let u := (Fintype.card F + 1) / 2 ^ b
  have hdvd : 2 ^ b ∣ Fintype.card F + 1 := pow_multiplicity_dvd _ _
  have hmul : 2 ^ b * u = Fintype.card F + 1 := Nat.mul_div_cancel' hdvd
  have hu_odd : Odd u := by
    rw [Nat.odd_iff]
    by_contra heven
    have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2u with ⟨v, hv⟩
    have hdvd2 : 2 ^ (b + 1) ∣ Fintype.card F + 1 := ⟨v, by rw [← hmul, hv, pow_succ]; ring⟩
    have hle : b + 1 ≤ multiplicity 2 (Fintype.card F + 1) :=
      le_multiplicity_two_of_pow_dvd' (Nat.succ_ne_zero _) hdvd2
    change b + 1 ≤ b at hle
    omega
  rw [← hmul, pow_mul, dyadicThreeX_pow_half F hq4]
  rcases hu_odd with ⟨k, hk⟩
  rw [hk, pow_add, pow_mul, pow_one]
  simp

/-- Explicit `QuatPresentation` for `Q = dyadicThreeQuat F hq4` of order `2^{b+1}`
(`m = 2^{b-1} ≥ 2` even, `a = x^2`, `j = x * y`). -/
def dyadicThreeQuatPres (hq4 : 4 ∣ Fintype.card F + 1) :
    QuatPresentation (dyadicThreeQuat F hq4) :=
  let b := dyadicThreeExp F
  have hb : 2 ≤ b := two_le_dyadicThreeExp F hq4
  let m := 2 ^ (b - 1)
  have hm : 2 ≤ m := by
    have h1 : 2 ^ 1 ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [m] using h1
  have hm_even : Even m := by
    refine ⟨2 ^ (b - 2), ?_⟩
    have : b - 1 = (b - 2) + 1 := by omega
    change 2 ^ (b - 1) = 2 ^ (b - 2) + 2 ^ (b - 2)
    rw [this, pow_succ, mul_two]
  let a : dyadicThreeQuat F hq4 :=
    ⟨dyadicThreeX F hq4 ^ 2, Subgroup.subset_closure (Set.mem_insert _ _)⟩
  let j : dyadicThreeQuat F hq4 :=
    ⟨dyadicThreeX F hq4 * dyadicThreeY F hq4,
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩
  have h2m : 2 * m = 2 ^ b := by
    change 2 * 2 ^ (b - 1) = 2 ^ b
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have ha_ord : orderOf a = 2 * m := by
    have hval_a : (dyadicThreeQuat F hq4).subtype a = dyadicThreeX F hq4 ^ 2 := rfl
    rw [← orderOf_injective (dyadicThreeQuat F hq4).subtype Subtype.val_injective a, hval_a,
      orderOf_pow, orderOf_dyadicThreeX F hq4]
    change 2 ^ (b + 1) / Nat.gcd (2 ^ (b + 1)) 2 = 2 * m
    have h2d : 2 ∣ 2 ^ (b + 1) := dvd_pow_self 2 (by omega)
    rw [Nat.gcd_eq_right h2d, pow_succ, Nat.mul_div_cancel _ (by decide), h2m]
  have hj_sq : j ^ 2 = a ^ m := by
    apply Subtype.ext
    change (dyadicThreeX F hq4 * dyadicThreeY F hq4) ^ 2 = (dyadicThreeX F hq4 ^ 2) ^ m
    have hyx : dyadicThreeY F hq4 * dyadicThreeX F hq4 =
        dyadicThreeX F hq4 ^ Fintype.card F * dyadicThreeY F hq4 := by
      have h := congrArg (· * dyadicThreeY F hq4) (dyadicThreeY_conj_X F hq4)
      simpa [mul_assoc] using h
    rw [sq, mul_assoc, ← mul_assoc (dyadicThreeY F hq4), hyx, mul_assoc, ← sq,
      dyadicThreeY_sq F hq4, mul_one, ← pow_succ', dyadicThreeX_pow_card_add_one F hq4,
      ← pow_mul, h2m, dyadicThreeX_pow_half F hq4]
  have hja : j * a * j⁻¹ = a⁻¹ := by
    apply Subtype.ext
    change (dyadicThreeX F hq4 * dyadicThreeY F hq4) * dyadicThreeX F hq4 ^ 2 *
        (dyadicThreeX F hq4 * dyadicThreeY F hq4)⁻¹ = (dyadicThreeX F hq4 ^ 2)⁻¹
    have hy_a : dyadicThreeY F hq4 * dyadicThreeX F hq4 ^ 2 * (dyadicThreeY F hq4)⁻¹ =
        dyadicThreeX F hq4 ^ (2 * Fintype.card F) := by
      have h := congrArg (· ^ 2) (dyadicThreeY_conj_X F hq4)
      rw [conj_pow, ← pow_mul, mul_comm (Fintype.card F) 2] at h
      exact h
    have h1 : (dyadicThreeX F hq4 * dyadicThreeY F hq4) * dyadicThreeX F hq4 ^ 2 *
          (dyadicThreeX F hq4 * dyadicThreeY F hq4)⁻¹ =
        dyadicThreeX F hq4 * (dyadicThreeY F hq4 * dyadicThreeX F hq4 ^ 2 *
          (dyadicThreeY F hq4)⁻¹) * (dyadicThreeX F hq4)⁻¹ := by group
    rw [h1, hy_a]
    have hcomm : dyadicThreeX F hq4 * dyadicThreeX F hq4 ^ (2 * Fintype.card F) *
        (dyadicThreeX F hq4)⁻¹ = dyadicThreeX F hq4 ^ (2 * Fintype.card F) := by
      rw [← pow_succ', pow_succ, mul_inv_cancel_right]
    rw [hcomm]
    symm
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_add]
    have hdvd : dyadicThreeCycOrder F ∣ 2 * Fintype.card F + 2 := by
      rcases pow_multiplicity_dvd 2 (Fintype.card F + 1) with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      change 2 * Fintype.card F + 2 = 2 ^ (b + 1) * u
      have hb_eq : b = multiplicity 2 (Fintype.card F + 1) := rfl
      rw [hb_eq, pow_succ', mul_assoc, ← hu]; ring
    rcases hdvd with ⟨u, hu⟩
    rw [hu, pow_mul, ← orderOf_dyadicThreeX F hq4, pow_orderOf_eq_one, one_pow]
  have hj_not_mem : j ∉ Subgroup.zpowers a := fun hmem ↦ by
    rcases hmem with ⟨k, hk⟩
    have hval := congrArg Subtype.val hk
    change (dyadicThreeX F hq4 ^ 2) ^ k = dyadicThreeX F hq4 * dyadicThreeY F hq4 at hval
    apply dyadicThreeY_notMem_zpowers_X F hq4
    have hy : dyadicThreeY F hq4 =
        (dyadicThreeX F hq4)⁻¹ * (dyadicThreeX F hq4 ^ 2) ^ k := by
      rw [hval, inv_mul_cancel_left]
    rw [hy]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
      (Subgroup.zpow_mem _ (Subgroup.npow_mem_zpowers _ 2) k)
  { m, hm, hm_even, a, j, ha_ord, hj_sq, hja, hj_not_mem,
    hgen := fun g ↦ by
      have ha_pow : a ^ (2 * m) = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
      have ha_mod : ∀ k : ℕ, a ^ (k % (2 * m)) = a ^ k := fun k ↦ by
        conv_rhs => rw [← Nat.div_add_mod k (2 * m)]
        rw [pow_add, pow_mul, ha_pow, one_pow, one_mul]
      have ha_inv : a⁻¹ = a ^ (2 * m - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel (by omega), ha_pow]
      have hja' : j * a = a⁻¹ * j := by
        have h := congrArg (· * j) hja; simpa [mul_assoc] using h
      have hj_pow : ∀ k : ℕ, j * a ^ k = a ^ ((2 * m - 1) * k) * j := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← mul_assoc, hja', ha_inv, mul_assoc, ih, ← mul_assoc, ← pow_add,
            Nat.mul_succ, add_comm]
      let SQ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) F) :=
        { carrier := {h | ∃ s : Fin (2 * m), h = (a ^ s.val).1 ∨ h = (a ^ s.val * j).1}
          one_mem' := ⟨⟨0, by omega⟩, Or.inl (by simp)⟩
          mul_mem' := by
            rintro h₁ h₂ ⟨s₁, rfl | rfl⟩ ⟨s₂, rfl | rfl⟩
            · refine ⟨⟨(s₁.val + s₂.val) % (2 * m), Nat.mod_lt _ (by omega)⟩, Or.inl ?_⟩
              rw [ha_mod, pow_add]; rfl
            · refine ⟨⟨(s₁.val + s₂.val) % (2 * m), Nat.mod_lt _ (by omega)⟩, Or.inr ?_⟩
              rw [ha_mod, pow_add, mul_assoc]; rfl
            · refine ⟨⟨(s₁.val + (2 * m - 1) * s₂.val) % (2 * m), Nat.mod_lt _ (by omega)⟩,
                Or.inr ?_⟩
              rw [ha_mod]
              have heq : a ^ s₁.val * j * a ^ s₂.val =
                  a ^ (s₁.val + (2 * m - 1) * s₂.val) * j := by
                rw [mul_assoc, hj_pow, ← mul_assoc, ← pow_add]
              exact congrArg Subtype.val heq
            · refine ⟨⟨(s₁.val + (2 * m - 1) * s₂.val + m) % (2 * m), Nat.mod_lt _ (by omega)⟩,
                Or.inl ?_⟩
              rw [ha_mod]
              have heq : a ^ s₁.val * j * (a ^ s₂.val * j) =
                  a ^ (s₁.val + (2 * m - 1) * s₂.val + m) := by
                rw [mul_assoc, ← mul_assoc j, hj_pow, mul_assoc, ← sq, hj_sq, ← mul_assoc,
                  ← pow_add, ← pow_add]
              exact congrArg Subtype.val heq
          inv_mem' := by
            rintro h ⟨s, rfl | rfl⟩
            · refine ⟨⟨(2 * m - s.val) % (2 * m), Nat.mod_lt _ (by omega)⟩, Or.inl ?_⟩
              rw [ha_mod]
              have heq : (a ^ s.val)⁻¹ = a ^ (2 * m - s.val) := by
                apply inv_eq_of_mul_eq_one_right
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt s.isLt), ha_pow]
              exact congrArg Subtype.val heq
            · refine ⟨⟨(s.val + m) % (2 * m), Nat.mod_lt _ (by omega)⟩, Or.inr ?_⟩
              rw [ha_mod]
              have heq : (a ^ s.val * j)⁻¹ = a ^ (s.val + m) * j := by
                apply inv_eq_of_mul_eq_one_right
                have h2 : (a ^ s.val * j) * (a ^ (s.val + m) * j) =
                    a ^ (s.val + (2 * m - 1) * (s.val + m) + m) := by
                  rw [mul_assoc, ← mul_assoc j, hj_pow, mul_assoc, ← sq, hj_sq, ← mul_assoc,
                    ← pow_add, ← pow_add]
                rw [h2]
                have hdvd : 2 * m ∣ s.val + (2 * m - 1) * (s.val + m) + m := by
                  refine ⟨s.val + m, ?_⟩
                  have h1 : (2 * m - 1) * (s.val + m) + (s.val + m) = 2 * m * (s.val + m) := by
                    have h2m1 : (2 * m - 1).succ = 2 * m := by omega
                    rw [← Nat.succ_mul, h2m1]
                  omega
                rcases hdvd with ⟨q, hq⟩
                rw [hq, pow_mul, ha_pow, one_pow]
              exact congrArg Subtype.val heq }
      have hQ_le : dyadicThreeQuat F hq4 ≤ SQ := by
        rw [dyadicThreeQuat, Subgroup.closure_le]
        rintro h (rfl | rfl)
        · exact ⟨⟨1, by omega⟩, Or.inl (by simp [a])⟩
        · exact ⟨⟨0, by omega⟩, Or.inr (by simp [j])⟩
      rcases hQ_le g.2 with ⟨s, hs | hs⟩
      · exact ⟨s, Or.inl (Subtype.ext hs)⟩
      · exact ⟨s, Or.inr (Subtype.ext hs)⟩ }

@[simp]
theorem dyadicThreeQuatPres_m (hq4 : 4 ∣ Fintype.card F + 1) :
    (dyadicThreeQuatPres F hq4).m = 2 ^ (dyadicThreeExp F - 1) := by rfl

@[simp]
theorem dyadicThreeQuatPres_a_val (hq4 : 4 ∣ Fintype.card F + 1) :
    ((dyadicThreeQuatPres F hq4).a : Matrix.GeneralLinearGroup (Fin 2) F) =
      dyadicThreeX F hq4 ^ 2 := by rfl

@[simp]
theorem dyadicThreeQuatPres_j_val (hq4 : 4 ∣ Fintype.card F + 1) :
    ((dyadicThreeQuatPres F hq4).j : Matrix.GeneralLinearGroup (Fin 2) F) =
      dyadicThreeX F hq4 * dyadicThreeY F hq4 := by rfl

theorem dyadicThreeQuat_card (hq4 : 4 ∣ Fintype.card F + 1) :
    Nat.card (dyadicThreeQuat F hq4) = 2 ^ (dyadicThreeExp F + 1) := by
  let P := dyadicThreeQuatPres F hq4
  have _ : Fintype (dyadicThreeQuat F hq4) := Fintype.ofEquiv _ P.elemEquiv
  rw [Nat.card_eq_fintype_card, P.card_Q]
  have hb := two_le_dyadicThreeExp F hq4
  change 4 * 2 ^ (dyadicThreeExp F - 1) = 2 ^ (dyadicThreeExp F + 1)
  have h1 : dyadicThreeExp F + 1 = (dyadicThreeExp F - 1) + 2 := by omega
  rw [h1, pow_add]; ring

/-- The two `Q_8` subgroups `Q₈(0) = ⟨i₀, j⟩` and `Q₈(1) = ⟨i₀, a * j⟩` inside `Q_{2^{b+1}}`,
where `i₀ = a^{m/2}` has order `4`. -/
def dyadicThreeQ8 (hq4 : 4 ∣ Fintype.card F + 1) (k : Fin 2) :
    Subgroup (dyadicThreeQuat F hq4) :=
  let P := dyadicThreeQuatPres F hq4
  let i₀ := P.a ^ (P.m / 2)
  let jk := if k = 0 then P.j else P.a * P.j
  Subgroup.closure {i₀, jk}

/-- Explicit `QuatPresentation` (with `m = 2`, order `8`) for both `Q_8` subgroups inside `Q`. -/
def dyadicThreeQ8Pres (hq4 : 4 ∣ Fintype.card F + 1) (k : Fin 2) :
    QuatPresentation (dyadicThreeQ8 F hq4 k) :=
  let P := dyadicThreeQuatPres F hq4
  let i₀ : dyadicThreeQuat F hq4 := P.a ^ (P.m / 2)
  let jk : dyadicThreeQuat F hq4 := if k = 0 then P.j else P.a * P.j
  let a8 : dyadicThreeQ8 F hq4 k := ⟨i₀, Subgroup.subset_closure (Set.mem_insert _ _)⟩
  let j8 : dyadicThreeQ8 F hq4 k := ⟨jk, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩
  have hm2 : 2 * (P.m / 2) = P.m := by
    rcases P.hm_even with ⟨r, hr⟩; omega
  have hi₀_sq : i₀ ^ 2 = P.a ^ P.m := by
    dsimp only [i₀]; rw [← pow_mul, mul_comm, hm2]
  have hi₀_ord : orderOf i₀ = 4 := by
    dsimp only [i₀]
    rw [orderOf_pow, P.ha_ord]
    have hdiv : P.m / 2 ∣ 2 * P.m := ⟨4, by omega⟩
    rw [Nat.gcd_eq_right hdiv]
    have hpos : 0 < P.m / 2 := by have := P.hm; omega
    exact Nat.div_eq_of_eq_mul_left hpos (by omega)
  have ha8_ord : orderOf a8 = 2 * 2 := by
    rw [← orderOf_injective (dyadicThreeQ8 F hq4 k).subtype Subtype.val_injective a8]
    exact hi₀_ord
  have hjk_sq : jk ^ 2 = i₀ ^ 2 := by
    rw [hi₀_sq]
    dsimp only [jk]
    split_ifs
    · exact P.hj_sq
    · exact P.aj_sq
  have hjk_conj : jk * i₀ * jk⁻¹ = i₀⁻¹ := by
    have hj_i : P.j * i₀ * P.j⁻¹ = i₀⁻¹ := by
      dsimp only [i₀]
      have h := congrArg (· ^ (P.m / 2)) P.hja
      rw [conj_pow, inv_pow] at h
      exact h
    dsimp only [jk]
    split_ifs
    · exact hj_i
    · have hcomm : P.a * i₀ = i₀ * P.a := by
        dsimp only [i₀]; rw [← pow_succ', ← pow_succ]
      have h1 : (P.a * P.j) * i₀ * (P.a * P.j)⁻¹ =
          P.a * (P.j * i₀ * P.j⁻¹) * P.a⁻¹ := by group
      rw [h1, hj_i]
      have hcomm_inv : P.a * i₀⁻¹ = i₀⁻¹ * P.a := by
        apply mul_left_cancel (a := i₀)
        rw [← mul_assoc, ← hcomm, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc, mul_inv_cancel,
          one_mul]
      rw [hcomm_inv, mul_inv_cancel_right]
  have hj8_not_mem : j8 ∉ Subgroup.zpowers a8 := fun ⟨z, hz⟩ ↦ by
    have hval := congrArg Subtype.val hz
    change i₀ ^ z = jk at hval
    have hjk_in : jk ∈ Subgroup.zpowers P.a := by
      rw [← hval]
      exact Subgroup.zpow_mem _ (Subgroup.npow_mem_zpowers P.a (P.m / 2)) z
    dsimp only [jk] at hjk_in
    split_ifs at hjk_in
    · exact P.hj_not_mem hjk_in
    · exact P.hj_not_mem (by
        have : P.j = P.a⁻¹ * (P.a * P.j) := by group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers P.a)) hjk_in)
  { m := 2, hm := le_refl 2, hm_even := ⟨1, rfl⟩, a := a8, j := j8,
    ha_ord := ha8_ord, hj_sq := Subtype.ext hjk_sq, hja := Subtype.ext hjk_conj,
    hj_not_mem := hj8_not_mem,
    hgen := fun g ↦ by
      have ha4 : a8 ^ 4 = 1 := by simpa [ha8_ord] using pow_orderOf_eq_one a8
      have ha_mod : ∀ t : ℕ, a8 ^ (t % 4) = a8 ^ t := fun t ↦ by
        conv_rhs => rw [← Nat.div_add_mod t 4]
        rw [pow_add, pow_mul, ha4, one_pow, one_mul]
      have ha_inv : a8⁻¹ = a8 ^ 3 := by
        apply inv_eq_of_mul_eq_one_right; rw [← pow_succ', ha4]
      have hja' : j8 * a8 = a8 ^ 3 * j8 := by
        have h := congrArg (· * j8) (Subtype.ext hjk_conj : j8 * a8 * j8⁻¹ = a8⁻¹)
        simpa [mul_assoc, ha_inv] using h
      have hj_pow : ∀ t : ℕ, j8 * a8 ^ t = a8 ^ (3 * t) * j8 := fun t ↦ by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', ← mul_assoc, hja', mul_assoc, ih, ← mul_assoc, ← pow_add,
            Nat.mul_succ, add_comm]
      have hj2 : j8 ^ 2 = a8 ^ 2 := Subtype.ext hjk_sq
      let S8 : Subgroup (dyadicThreeQuat F hq4) :=
        { carrier := {h | ∃ s : Fin 4, h = (a8 ^ s.val).1 ∨ h = (a8 ^ s.val * j8).1}
          one_mem' := ⟨⟨0, by decide⟩, Or.inl (by simp)⟩
          mul_mem' := by
            rintro h₁ h₂ ⟨s₁, rfl | rfl⟩ ⟨s₂, rfl | rfl⟩
            · refine ⟨⟨(s₁.val + s₂.val) % 4, Nat.mod_lt _ (by decide)⟩, Or.inl ?_⟩
              rw [ha_mod, pow_add]; rfl
            · refine ⟨⟨(s₁.val + s₂.val) % 4, Nat.mod_lt _ (by decide)⟩, Or.inr ?_⟩
              rw [ha_mod, pow_add, mul_assoc]; rfl
            · refine ⟨⟨(s₁.val + 3 * s₂.val) % 4, Nat.mod_lt _ (by decide)⟩, Or.inr ?_⟩
              rw [ha_mod]
              have heq : a8 ^ s₁.val * j8 * a8 ^ s₂.val = a8 ^ (s₁.val + 3 * s₂.val) * j8 := by
                rw [mul_assoc, hj_pow, ← mul_assoc, ← pow_add]
              exact congrArg Subtype.val heq
            · refine ⟨⟨(s₁.val + 3 * s₂.val + 2) % 4, Nat.mod_lt _ (by decide)⟩, Or.inl ?_⟩
              rw [ha_mod]
              have heq : a8 ^ s₁.val * j8 * (a8 ^ s₂.val * j8) =
                  a8 ^ (s₁.val + 3 * s₂.val + 2) := by
                rw [mul_assoc, ← mul_assoc j8, hj_pow, mul_assoc, ← sq, hj2, ← mul_assoc,
                  ← pow_add, ← pow_add]
              exact congrArg Subtype.val heq
          inv_mem' := by
            rintro h ⟨s, rfl | rfl⟩
            · refine ⟨⟨(4 - s.val) % 4, Nat.mod_lt _ (by decide)⟩, Or.inl ?_⟩
              rw [ha_mod]
              have heq : (a8 ^ s.val)⁻¹ = a8 ^ (4 - s.val) := by
                apply inv_eq_of_mul_eq_one_right
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt s.isLt), ha4]
              exact congrArg Subtype.val heq
            · refine ⟨⟨(s.val + 2) % 4, Nat.mod_lt _ (by decide)⟩, Or.inr ?_⟩
              rw [ha_mod]
              have heq : (a8 ^ s.val * j8)⁻¹ = a8 ^ (s.val + 2) * j8 := by
                apply inv_eq_of_mul_eq_one_right
                have h2 : (a8 ^ s.val * j8) * (a8 ^ (s.val + 2) * j8) =
                    a8 ^ (4 * (s.val + 2)) := by
                  rw [mul_assoc, ← mul_assoc j8, hj_pow, mul_assoc, ← sq, hj2, ← mul_assoc,
                    ← pow_add, ← pow_add]
                  congr 1; omega
                rw [h2, pow_mul, ha4, one_pow]
              exact congrArg Subtype.val heq }
      have h8_le : dyadicThreeQ8 F hq4 k ≤ S8 := by
        rw [dyadicThreeQ8, Subgroup.closure_le]
        rintro h (rfl | rfl)
        · exact ⟨⟨1, by decide⟩, Or.inl (by simp [a8]; rfl)⟩
        · exact ⟨⟨0, by decide⟩, Or.inr (by simp [j8]; rfl)⟩
      rcases h8_le g.2 with ⟨s, hs | hs⟩
      · exact ⟨s, Or.inl (Subtype.ext hs)⟩
      · exact ⟨s, Or.inr (Subtype.ext hs)⟩ }

@[simp]
theorem dyadicThreeQ8Pres_m (hq4 : 4 ∣ Fintype.card F + 1) (k : Fin 2) :
    (dyadicThreeQ8Pres F hq4 k).m = 2 := by
  simp [dyadicThreeQ8Pres]

theorem dyadicThreeQ8Pres_a_sq_val (hq4 : 4 ∣ Fintype.card F + 1) (k : Fin 2) :
    ((dyadicThreeQ8Pres F hq4 k).a ^ 2).1.1 = (-1 : Matrix.GeneralLinearGroup (Fin 2) F) := by
  dsimp only [dyadicThreeQ8Pres]
  have h1 : ((dyadicThreeQuatPres F hq4).a ^ ((dyadicThreeQuatPres F hq4).m / 2)) ^ 2 =
      (dyadicThreeQuatPres F hq4).a ^ (dyadicThreeQuatPres F hq4).m := by
    rw [← pow_mul]; congr 1
    rcases (dyadicThreeQuatPres F hq4).hm_even with ⟨r, hr⟩; omega
  have h2 : ((dyadicThreeQuatPres F hq4).a ^ (dyadicThreeQuatPres F hq4).m).1 =
      (-1 : Matrix.GeneralLinearGroup (Fin 2) F) := by
    rw [Subgroup.coe_pow]
    change (dyadicThreeX F hq4 ^ 2) ^ (2 ^ (dyadicThreeExp F - 1)) = -1
    have hb := two_le_dyadicThreeExp F hq4
    rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel (by omega), dyadicThreeX_pow_half F hq4]
  exact (congrArg Subtype.val h1).trans h2

theorem mem_dyadicThreeQ8_zero_j (hq4 : 4 ∣ Fintype.card F + 1) :
    (dyadicThreeQuatPres F hq4).j ∈ dyadicThreeQ8 F hq4 0 :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

theorem mem_dyadicThreeQ8_one_aj (hq4 : 4 ∣ Fintype.card F + 1) :
    (dyadicThreeQuatPres F hq4).a * (dyadicThreeQuatPres F hq4).j ∈ dyadicThreeQ8 F hq4 1 :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (by simp))

/-! ### 4. Standard Elementary Abelian `E_N` and All-Rank Sylow `2`-Subgroup `P_N ≤ GL_N(F)` -/

/-- Sign homomorphism `C_2 →* Fˣ` sending `cyclicGrpGen 2 ↦ -1`. -/
def dyadicThreeSignUnit (_hq4 : 4 ∣ Fintype.card F + 1) : CyclicGrp 2 →* Fˣ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul]
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases h01 (Multiplicative.toAdd a) with ha | ha <;>
      rcases h01 (Multiplicative.toAdd b) with hb | hb <;>
      simp [ha, hb, h11, h10]

theorem dyadicThreeSignUnit_apply (hq4 : 4 ∣ Fintype.card F + 1) (g : CyclicGrp 2) :
    dyadicThreeSignUnit F hq4 g = if Multiplicative.toAdd g = 0 then 1 else -1 := by rfl

theorem dyadicThreeSignUnit_injective (hq4 : 4 ∣ Fintype.card F + 1) :
    Function.Injective (dyadicThreeSignUnit F hq4) := by
  intro a b hab
  have hneg1 : (-1 : Fˣ) ≠ 1 := fun h ↦ by
    have h2 : (2 : F) = 0 := by
      have hv := congrArg Units.val h
      change (-1 : F) = 1 at hv; linear_combination -hv
    exact two_cast_ne_zero_of_four_dvd_succ F hq4 h2
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  apply Multiplicative.toAdd.injective
  dsimp only [dyadicThreeSignUnit, MonoidHom.coe_mk, OneHom.coe_mk] at hab
  rcases h01 (Multiplicative.toAdd a) with ha | ha <;>
    rcases h01 (Multiplicative.toAdd b) with hb | hb
  · rw [ha, hb]
  · rw [ha, hb, ite_eq_left rfl, ite_eq_right h10] at hab; exact absurd hab.symm hneg1
  · rw [ha, hb, ite_eq_left rfl, ite_eq_right h10] at hab; exact absurd hab hneg1
  · rw [ha, hb]

/-- Standard diagonal elementary abelian `2`-subgroup embedding
`E_N = (C_2)^N →* GL (Fin N) F` sending `f ↦ diag((±1)_i)`. -/
def dyadicThreeElemTwoHom (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    ElemAbelianTwo N →* Matrix.GeneralLinearGroup (Fin N) F where
  toFun f := glDiagUnits (fun i ↦ dyadicThreeSignUnit F hq4 (f i))
  map_one' := by
    apply Units.ext; rw [glDiagUnits_val]
    ext i j; by_cases hij : i = j <;> simp [hij]
  map_mul' f g := by
    apply Units.ext; rw [Units.val_mul, glDiagUnits_val, glDiagUnits_val, glDiagUnits_val,
      Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij]

theorem dyadicThreeElemTwoHom_apply (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ)
    (f : ElemAbelianTwo N) :
    dyadicThreeElemTwoHom F hq4 N f = glDiagUnits (fun i ↦ dyadicThreeSignUnit F hq4 (f i)) := by
  rfl

theorem dyadicThreeElemTwoHom_injective (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    Function.Injective (dyadicThreeElemTwoHom F hq4 N) := by
  intro f g hfg
  funext i
  apply dyadicThreeSignUnit_injective F hq4
  apply Units.ext
  have h := congrArg (fun M : Matrix.GeneralLinearGroup (Fin N) F ↦ M.1 i i) hfg
  simpa [dyadicThreeElemTwoHom, glDiagUnits_val] using h

/-- Every element of the standard diagonal `E_2` lies inside `dyadicThreeSD F hq4`. -/
theorem dyadicThreeElemTwo_mem_SD (hq4 : 4 ∣ Fintype.card F + 1) (f : ElemAbelianTwo 2) :
    dyadicThreeElemTwoHom F hq4 2 f ∈ dyadicThreeSD F hq4 := by
  have h0 : Multiplicative.toAdd (f 0) = 0 ∨ Multiplicative.toAdd (f 0) = 1 := by
    generalize Multiplicative.toAdd (f 0) = x; fin_cases x <;> [left; right] <;> rfl
  have h1 : Multiplicative.toAdd (f 1) = 0 ∨ Multiplicative.toAdd (f 1) = 1 := by
    generalize Multiplicative.toAdd (f 1) = x; fin_cases x <;> [left; right] <;> rfl
  have hneg1 : (-1 : Matrix.GeneralLinearGroup (Fin 2) F) ∈ dyadicThreeSD F hq4 := by
    rw [← dyadicThreeX_pow_half F hq4]
    exact Subgroup.pow_mem _ (dyadicThreeX_mem_SD F hq4) _
  have hSD_y := dyadicThreeY_mem_SD F hq4
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hsign : ∀ g : CyclicGrp 2,
      (Multiplicative.toAdd g = 0 → dyadicThreeSignUnit F hq4 g = 1) ∧
      (Multiplicative.toAdd g = 1 → dyadicThreeSignUnit F hq4 g = -1) := fun g ↦
    ⟨fun h ↦ by
       dsimp only [dyadicThreeSignUnit, MonoidHom.coe_mk, OneHom.coe_mk]
       rw [ite_eq_left h],
     fun h ↦ by
       dsimp only [dyadicThreeSignUnit, MonoidHom.coe_mk, OneHom.coe_mk]
       rw [ite_eq_right (h ▸ h10)]⟩
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · have hs0 := (hsign (f 0)).1 h0
    have hs1 := (hsign (f 1)).1 h1
    have heq : dyadicThreeElemTwoHom F hq4 2 f = 1 := by
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [dyadicThreeElemTwoHom, glDiagUnits_val, hs0, hs1]
    rw [heq]; exact Subgroup.one_mem _
  · have hs0 := (hsign (f 0)).1 h0
    have hs1 := (hsign (f 1)).2 h1
    have heq : dyadicThreeElemTwoHom F hq4 2 f = dyadicThreeY F hq4 := by
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dyadicThreeElemTwoHom, dyadicThreeY, glDiagUnits_val, hs0, hs1]
    rw [heq]; exact hSD_y
  · have hs0 := (hsign (f 0)).2 h0
    have hs1 := (hsign (f 1)).1 h1
    have heq : dyadicThreeElemTwoHom F hq4 2 f = (-1) * dyadicThreeY F hq4 := by
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dyadicThreeElemTwoHom, dyadicThreeY, glDiagUnits_val, hs0, hs1]
    rw [heq]; exact Subgroup.mul_mem _ hneg1 hSD_y
  · have hs0 := (hsign (f 0)).2 h0
    have hs1 := (hsign (f 1)).2 h1
    have heq : dyadicThreeElemTwoHom F hq4 2 f = (-1 : Matrix.GeneralLinearGroup (Fin 2) F) := by
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [dyadicThreeElemTwoHom, glDiagUnits_val, hs0, hs1]
    rw [heq]; exact hneg1

/-- Rank-`2` embedding `E_2 →* dyadicThreeSD F hq4`. -/
@[expose] def dyadicThreeElemTwoToSD (hq4 : 4 ∣ Fintype.card F + 1) :
    ElemAbelianTwo 2 →* dyadicThreeSD F hq4 where
  toFun f := ⟨dyadicThreeElemTwoHom F hq4 2 f, dyadicThreeElemTwo_mem_SD F hq4 f⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)

/-- Abstract all-rank Sylow `2`-subgroup type
`SylowBlockWreath SD 2 (N / 2) × ElemAbelianTwo (N - (N / 2) * 2)`. -/
abbrev DyadicThreeSylowGrp (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) : Type :=
  SylowBlockWreath (dyadicThreeSD F hq4) 2 (N / 2) × ElemAbelianTwo (N - (N / 2) * 2)

/-- Faithful matrix embedding of `DyadicThreeSylowGrp F hq4 N` into `GL_N(F)`. -/
def dyadicThreeSylowHom (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    DyadicThreeSylowGrp F hq4 N →* Matrix.GeneralLinearGroup (Fin N) F :=
  (glBlockPad ((N / 2) * 2) N (Nat.div_mul_le_self N 2)).comp
    (MonoidHom.prodMap
      (sylowBlockWreathMatHom 2 (N / 2) 2 (dyadicThreeSD F hq4).subtype)
      (dyadicThreeElemTwoHom F hq4 (N - (N / 2) * 2)))

theorem dyadicThreeSylowHom_eq (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    dyadicThreeSylowHom F hq4 N =
      (glBlockPad ((N / 2) * 2) N (Nat.div_mul_le_self N 2)).comp (MonoidHom.prodMap
        (sylowBlockWreathMatHom 2 (N / 2) 2 (dyadicThreeSD F hq4).subtype)
        (dyadicThreeElemTwoHom F hq4 (N - (N / 2) * 2))) := by rfl

theorem dyadicThreeSylowHom_injective (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    Function.Injective (dyadicThreeSylowHom F hq4 N) := by
  intro ⟨w₁, r₁⟩ ⟨w₂, r₂⟩ h
  have hp := glBlockPad_injective ((N / 2) * 2) N (Nat.div_mul_le_self N 2) h
  have hw := sylowBlockWreathMatHom_injective 2 (N / 2) 2 (by decide)
    (ι₀ := (dyadicThreeSD F hq4).subtype) Subtype.val_injective (congrArg Prod.fst hp)
  have hr := dyadicThreeElemTwoHom_injective F hq4 _ (congrArg Prod.snd hp)
  exact Prod.ext hw hr

/-- All-rank Sylow `2`-subgroup `P_N ≤ GL_N(F)` (`4 ∣ |F| + 1`). -/
@[expose] def dyadicThreeSylowSubgroup (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin N) F) :=
  (dyadicThreeSylowHom F hq4 N).range

theorem dyadicThreeSylowSubgroup_card (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    Nat.card (dyadicThreeSylowSubgroup F hq4 N) =
      2 ^ ((N / 2) * (dyadicThreeExp F + 2) + N % 2 + multiplicity 2 (N / 2).factorial) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : DyadicThreeSylowGrp F hq4 N ≃ dyadicThreeSylowSubgroup F hq4 N :=
    Equiv.ofBijective (dyadicThreeSylowHom F hq4 N).rangeRestrict
      ⟨fun _ _ h ↦ dyadicThreeSylowHom_injective F hq4 N (congrArg Subtype.val h),
        (dyadicThreeSylowHom F hq4 N).rangeRestrict_surjective⟩
  rw [← Nat.card_congr e, Nat.card_prod, card_sylowBlockWreath, dyadicThreeSD_card F hq4]
  have hrem : N - (N / 2) * 2 = N % 2 := by omega
  have hE : Nat.card (ElemAbelianTwo (N - (N / 2) * 2)) = 2 ^ (N % 2) := by
    rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, natCard_cyclicGrp, hrem]
  rw [hE, ← pow_mul, ← pow_add, ← pow_add]
  congr 1; ring

/-- **Odd-Index Sylow Theorem**: `[GL_N(F) : P_N]` is odd for ALL `N` and `4 ∣ |F| + 1`! -/
theorem dyadicThreeSylow_coprime_index (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    Nat.Coprime (dyadicThreeSylowSubgroup F hq4 N).index 2 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG_pos : 0 < Nat.card (Matrix.GeneralLinearGroup (Fin N) F) := Nat.card_pos
  have hP_pos : 0 < Nat.card (dyadicThreeSylowSubgroup F hq4 N) := Nat.card_pos
  have hlag := Subgroup.index_mul_card (dyadicThreeSylowSubgroup F hq4 N)
  have hidx_ne : (dyadicThreeSylowSubgroup F hq4 N).index ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hlag; exact hG_pos.ne' hlag.symm
  have hval := congrArg (multiplicity 2) hlag
  rw [Nat.multiplicity_mul hidx_ne hP_pos.ne', padicValNat_card_GL_dyadic_three F N hq4,
    dyadicThreeSylowSubgroup_card F hq4 N] at hval
  have hpow_mult : ∀ k : ℕ, multiplicity 2 (2 ^ k) = k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.multiplicity_mul (pow_ne_zero k (by decide)) (by decide), ih]
      have h2 : multiplicity 2 2 = 1 := by
        have h1 : 1 ≤ multiplicity 2 2 := one_le_multiplicity_of_dvd (by decide) (dvd_refl 2)
        have hlt : multiplicity 2 2 < 2 := by
          by_contra hge; push Not at hge
          have h4 := (multiplicity_dvd_iff_le (by decide : (2 : ℕ) ≠ 0)).mpr hge
          omega
        omega
      omega
  rw [hpow_mult] at hval
  have hv0 : multiplicity 2 (dyadicThreeSylowSubgroup F hq4 N).index = 0 := by
    change _ + _ = _ at hval
    have : dyadicThreeExp F = multiplicity 2 (Fintype.card F + 1) := rfl
    rw [this] at hval; omega
  rw [Nat.coprime_comm]
  exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr fun h2d ↦ by
    have h1 : 1 ≤ multiplicity 2 (dyadicThreeSylowSubgroup F hq4 N).index :=
      one_le_multiplicity_of_dvd hidx_ne h2d
    omega

/-- Embedding `E_N →* DyadicThreeSylowGrp F hq4 N` whose composition with `dyadicThreeSylowHom`
equals `dyadicThreeElemTwoHom F hq4 N`! -/
def dyadicThreeElemTwoToSylowGrp (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    ElemAbelianTwo N →* DyadicThreeSylowGrp F hq4 N :=
  let m := N / 2
  let hm : m * 2 ≤ N := Nat.div_mul_le_self N 2
  let ePad : Fin (m * 2) ⊕ Fin (N - m * 2) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  let toBlocks : ElemAbelianTwo N →* (Fin m → dyadicThreeSD F hq4) :=
    MonoidHom.pi fun q ↦ (dyadicThreeElemTwoToSD F hq4).comp
      (MonoidHom.pi fun r : Fin 2 ↦
        Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2)
          (ePad (Sum.inl (finProdFinEquiv (q, r)))))
  let toRem : ElemAbelianTwo N →* ElemAbelianTwo (N - m * 2) :=
    MonoidHom.pi fun t ↦
      Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) (ePad (Sum.inr t))
  MonoidHom.prod ((sylowBlockWreathBaseIncl (dyadicThreeSD F hq4) 2 m).comp toBlocks) toRem

theorem dyadicThreeSylowHom_comp_elemTwo (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    (dyadicThreeSylowHom F hq4 N).comp (dyadicThreeElemTwoToSylowGrp F hq4 N) =
      dyadicThreeElemTwoHom F hq4 N := by
  ext f i j
  rw [MonoidHom.comp_apply]
  dsimp only [dyadicThreeSylowHom, dyadicThreeElemTwoToSylowGrp, MonoidHom.comp_apply,
    MonoidHom.prodMap, MonoidHom.prod_apply]
  let ePad : Fin ((N / 2) * 2) ⊕ Fin (N - (N / 2) * 2) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.div_mul_le_self N 2)))
  let toBlocks : ElemAbelianTwo N →* (Fin (N / 2) → dyadicThreeSD F hq4) :=
    MonoidHom.pi fun q ↦ (dyadicThreeElemTwoToSD F hq4).comp
      (MonoidHom.pi fun r : Fin 2 ↦
        Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2)
          (ePad (Sum.inl (finProdFinEquiv (q, r)))))
  let toRem : ElemAbelianTwo N →* ElemAbelianTwo (N - (N / 2) * 2) :=
    MonoidHom.pi fun t ↦
      Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) (ePad (Sum.inr t))
  have hblk : sylowBlockWreathMatHom 2 (N / 2) 2 (dyadicThreeSD F hq4).subtype
        (sylowBlockWreathBaseIncl (dyadicThreeSD F hq4) 2 (N / 2) (toBlocks f)) =
      blockDiagMatHom (N / 2) 2 (dyadicThreeSD F hq4).subtype (toBlocks f) :=
    congrArg (fun φ ↦ φ (toBlocks f))
      (sylowBlockWreathMatHom_comp_baseIncl 2 (N / 2) 2 (dyadicThreeSD F hq4).subtype)
  change (glBlockPad ((N / 2) * 2) N (Nat.div_mul_le_self N 2)
      (sylowBlockWreathMatHom 2 (N / 2) 2 (dyadicThreeSD F hq4).subtype
        (sylowBlockWreathBaseIncl (dyadicThreeSD F hq4) 2 (N / 2) (toBlocks f)),
       dyadicThreeElemTwoHom F hq4 (N - (N / 2) * 2) (toRem f))).1 i j =
    (dyadicThreeElemTwoHom F hq4 N f).1 i j
  rw [hblk, glBlockPad_val_apply]
  change Matrix.fromBlocks (blockDiagMatHom (N / 2) 2 (dyadicThreeSD F hq4).subtype (toBlocks f)).1
      0 0 (dyadicThreeElemTwoHom F hq4 (N - (N / 2) * 2) (toRem f)).1
      (ePad.symm i) (ePad.symm j) = _
  cases hi : ePad.symm i with
  | inr ti =>
    cases hj : ePad.symm j with
    | inl pj =>
      have hij : i ≠ j := fun h ↦ by rw [h, hj] at hi; cases hi
      simp [dyadicThreeElemTwoHom, glDiagUnits_val, hij]
    | inr tj =>
      simp only [Matrix.fromBlocks_apply₂₂, dyadicThreeElemTwoHom]
      by_cases ht : ti = tj
      · subst ht
        have hij : i = j := ePad.symm.injective (hi.trans hj.symm)
        subst hij
        have heq : ePad (Sum.inr ti) = i := by rw [← hi, ePad.apply_symm_apply]
        simp [glDiagUnits_val, toRem, heq]
      · have hij : i ≠ j := fun h ↦ ht (Sum.inr.inj (hi.symm.trans (h ▸ hj)))
        simp [glDiagUnits_val, ht, hij]
  | inl pi =>
    cases hj : ePad.symm j with
    | inr tj =>
      have hij : i ≠ j := fun h ↦ by rw [h, hj] at hi; cases hi
      simp [dyadicThreeElemTwoHom, glDiagUnits_val, hij]
    | inl pj =>
      simp only [Matrix.fromBlocks_apply₁₁, blockDiagMatHom_val_apply]
      rcases hpi : finProdFinEquiv.symm pi with ⟨qi, ri⟩
      rcases hpj : finProdFinEquiv.symm pj with ⟨qj, rj⟩
      by_cases hq : qi = qj
      · subst hq
        rw [ite_eq_left rfl]
        change (dyadicThreeElemTwoHom F hq4 2 _).1 ri rj = (dyadicThreeElemTwoHom F hq4 N f).1 i j
        simp only [dyadicThreeElemTwoHom]
        by_cases hr : ri = rj
        · subst hr
          have hpij : pi = pj := finProdFinEquiv.symm.injective (hpi.trans hpj.symm)
          subst hpij
          have hij : i = j := ePad.symm.injective (hi.trans hj.symm)
          subst hij
          have heq : ePad (Sum.inl (finProdFinEquiv (qi, ri))) = i := by
            have h1 : finProdFinEquiv (qi, ri) = pi := by
              rw [← hpi, finProdFinEquiv.apply_symm_apply]
            rw [h1, ← hi, ePad.apply_symm_apply]
          simp [glDiagUnits_val, heq]
        · have hij : i ≠ j := fun h ↦ by
            have hpij : pi = pj := Sum.inl.inj (hi.symm.trans (h ▸ hj))
            rw [hpij, hpj] at hpi
            exact hr (congrArg Prod.snd hpi).symm
          simp [glDiagUnits_val, hr, hij]
      · rw [ite_eq_right hq]
        have hij : i ≠ j := fun h ↦ by
          have hpij : pi = pj := Sum.inl.inj (hi.symm.trans (h ▸ hj))
          rw [hpij, hpj] at hpi
          exact hq (congrArg Prod.fst hpi).symm
        simp [dyadicThreeElemTwoHom, glDiagUnits_val, hij]

/-! ### 5. Simultaneous Monomialization of `P_N` over `AlgebraicClosure F` -/

/-- Rank-`2` monomializing matrix `S₀ = extDiagMat * C⁻¹ ∈ GL_2(F̄)` turning `SD_{2^{b+2}}` into
monomial matrices over `rootsOfUnitySubgroup (AlgebraicClosure F) (2^{b+1})`. -/
def dyadicThreeMonomialConjTwo (hq4 : 4 ∣ Fintype.card F + 1) :
    Matrix.GeneralLinearGroup (Fin 2) (AlgebraicClosure F) :=
  extDiagMat F 2 (by decide) *
    (Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F))
      (dyadicThreeConjMat F hq4))⁻¹

/-- Explicit diagonalization of `x` under `S₀`. -/
theorem dyadicThreeMonomialConjTwo_conj_X (hq4 : 4 ∣ Fintype.card F + 1) :
    (dyadicThreeMonomialConjTwo F hq4 *
        Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F)) (dyadicThreeX F hq4) *
        (dyadicThreeMonomialConjTwo F hq4)⁻¹).1 =
      Matrix.diagonal (fun t : Fin 2 ↦
        ((dyadicThreeExtUnit F hq4).1 : AlgebraicClosure F) ^ (Fintype.card F ^ t.val)) := by
  have h1 : dyadicThreeMonomialConjTwo F hq4 *
        Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F)) (dyadicThreeX F hq4) *
        (dyadicThreeMonomialConjTwo F hq4)⁻¹ =
      extDiagMat F 2 (by decide) *
        Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F))
          (extBlockHom F 2 (by decide) (dyadicThreeExtUnit F hq4)) *
        (extDiagMat F 2 (by decide))⁻¹ := by
    unfold dyadicThreeMonomialConjTwo dyadicThreeX
    rw [map_mul, map_mul, map_inv]
    group
  rw [h1, Units.val_mul, Units.val_mul]
  have hmap_val : (Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F))
      (extBlockHom F 2 (by decide) (dyadicThreeExtUnit F hq4))).1 =
      (extMulMat F 2 (by decide) (dyadicThreeExtUnit F hq4).1).map
        (algebraMap F (AlgebraicClosure F)) := by
    ext i j; simp [Matrix.GeneralLinearGroup.map_apply, extBlockHom_val]
  rw [hmap_val, extDiagMat_mul_extMulMat F 2 (by decide) (dyadicThreeExtUnit F hq4).1,
    Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Explicit monomialization of `y = diag(1, -1)` under `S₀` into the swap permutation matrix! -/
theorem dyadicThreeMonomialConjTwo_conj_Y (hq4 : 4 ∣ Fintype.card F + 1) :
    (dyadicThreeMonomialConjTwo F hq4 *
        Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F)) (dyadicThreeY F hq4) *
        (dyadicThreeMonomialConjTwo F hq4)⁻¹).1 =
      monomialMatrix (extCyclePerm 2 (by decide))⁻¹ (fun _ ↦ (1 : AlgebraicClosure F)) := by
  have h1 : dyadicThreeMonomialConjTwo F hq4 *
        Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F)) (dyadicThreeY F hq4) *
        (dyadicThreeMonomialConjTwo F hq4)⁻¹ =
      extDiagMat F 2 (by decide) *
        Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F))
          (extFrobMat F 2 (by decide)) *
        (extDiagMat F 2 (by decide))⁻¹ := by
    rw [dyadicThreeY_eq_conj_frob]
    unfold dyadicThreeMonomialConjTwo
    rw [map_mul, map_mul, map_inv]
    group
  rw [h1, Units.val_mul, Units.val_mul]
  have hmap_val : (Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F))
      (extFrobMat F 2 (by decide))).1 =
      (extFrobMat F 2 (by decide)).1.map (algebraMap F (AlgebraicClosure F)) := by
    ext i j; simp [Matrix.GeneralLinearGroup.map_apply]
  rw [hmap_val, extDiagMat_mul_extFrobMat F 2 (by decide), Matrix.mul_assoc, Units.mul_inv,
    Matrix.mul_one]

/-- Every element of `SD_{2^{b+2}}` is conjugated by `S₀` into a monomial matrix over
`rootsOfUnitySubgroup (AlgebraicClosure F) (2^{b+1})`. -/
theorem dyadicThreeSD_isMonomialIn (hq4 : 4 ∣ Fintype.card F + 1) (g : dyadicThreeSD F hq4) :
    IsMonomialIn (rootsOfUnitySubgroup (AlgebraicClosure F) (dyadicThreeCycOrder F))
      (dyadicThreeMonomialConjTwo F hq4 *
        Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F)) g.1 *
        (dyadicThreeMonomialConjTwo F hq4)⁻¹).1 := by
  let U := rootsOfUnitySubgroup (AlgebraicClosure F) (dyadicThreeCycOrder F)
  let ι := algebraMap F (AlgebraicClosure F)
  have hX_mon : IsMonomialIn U (dyadicThreeMonomialConjTwo F hq4 *
      Matrix.GeneralLinearGroup.map ι (dyadicThreeX F hq4) *
      (dyadicThreeMonomialConjTwo F hq4)⁻¹).1 := by
    rw [dyadicThreeMonomialConjTwo_conj_X F hq4]
    let w : Fin 2 → U := fun t ↦
      let u : (AlgebraicClosure F)ˣ :=
        Units.mk0 (((dyadicThreeExtUnit F hq4).1 : AlgebraicClosure F) ^ (Fintype.card F ^ t.val))
          (pow_ne_zero (Fintype.card F ^ t.val) (fun h0 ↦
            (dyadicThreeExtUnit F hq4).ne_zero (Subtype.ext h0)))
      ⟨u, by
        rw [mem_rootsOfUnitySubgroup]
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← pow_mul, mul_comm, pow_mul]
        have hpow : ((dyadicThreeExtUnit F hq4).1 : AlgebraicClosure F) ^
            dyadicThreeCycOrder F = 1 := by
          have h := congrArg (fun x : (FiniteExtField F 2)ˣ ↦ (x.1 : AlgebraicClosure F))
            (by rw [← orderOf_dyadicThreeExtUnit F hq4, pow_orderOf_eq_one] :
              dyadicThreeExtUnit F hq4 ^ dyadicThreeCycOrder F = 1)
          simpa [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow] using h
        rw [hpow, one_pow]⟩
    exact isMonomialIn_diagonal w
  have hY_mon : IsMonomialIn U (dyadicThreeMonomialConjTwo F hq4 *
      Matrix.GeneralLinearGroup.map ι (dyadicThreeY F hq4) *
      (dyadicThreeMonomialConjTwo F hq4)⁻¹).1 := by
    rw [dyadicThreeMonomialConjTwo_conj_Y F hq4]
    exact ⟨(extCyclePerm 2 (by decide))⁻¹, fun _ ↦ 1, rfl⟩
  have hX_pow : ∀ k : ℕ, IsMonomialIn U (dyadicThreeMonomialConjTwo F hq4 *
      Matrix.GeneralLinearGroup.map ι (dyadicThreeX F hq4 ^ k) *
      (dyadicThreeMonomialConjTwo F hq4)⁻¹).1 := fun k ↦ by
    induction k with
    | zero =>
      simp only [pow_zero, map_one, mul_one, mul_inv_cancel, Units.val_one]
      exact isMonomialIn_one U
    | succ k ih =>
      rw [pow_succ, map_mul]
      have hsplit : dyadicThreeMonomialConjTwo F hq4 *
            (Matrix.GeneralLinearGroup.map ι (dyadicThreeX F hq4 ^ k) *
              Matrix.GeneralLinearGroup.map ι (dyadicThreeX F hq4)) *
            (dyadicThreeMonomialConjTwo F hq4)⁻¹ =
          (dyadicThreeMonomialConjTwo F hq4 *
            Matrix.GeneralLinearGroup.map ι (dyadicThreeX F hq4 ^ k) *
            (dyadicThreeMonomialConjTwo F hq4)⁻¹) *
          (dyadicThreeMonomialConjTwo F hq4 *
            Matrix.GeneralLinearGroup.map ι (dyadicThreeX F hq4) *
            (dyadicThreeMonomialConjTwo F hq4)⁻¹) := by group
      rw [hsplit, Units.val_mul]
      exact isMonomialIn_mul ih hX_mon
  rcases (dyadicThreeSD_mem_iff F hq4 g.1).mp g.2 with ⟨s, hs | hs⟩
  · rw [hs]; exact hX_pow s.val
  · rw [hs, map_mul]
    have hsplit : dyadicThreeMonomialConjTwo F hq4 *
          (Matrix.GeneralLinearGroup.map ι (dyadicThreeX F hq4 ^ s.val) *
            Matrix.GeneralLinearGroup.map ι (dyadicThreeY F hq4)) *
          (dyadicThreeMonomialConjTwo F hq4)⁻¹ =
        (dyadicThreeMonomialConjTwo F hq4 *
          Matrix.GeneralLinearGroup.map ι (dyadicThreeX F hq4 ^ s.val) *
          (dyadicThreeMonomialConjTwo F hq4)⁻¹) *
        (dyadicThreeMonomialConjTwo F hq4 *
          Matrix.GeneralLinearGroup.map ι (dyadicThreeY F hq4) *
          (dyadicThreeMonomialConjTwo F hq4)⁻¹) := by group
    rw [hsplit, Units.val_mul]
    exact isMonomialIn_mul (hX_pow s.val) hY_mon

/-- All-rank monomializing matrix `S_N = blockDiag(S₀, …, S₀) ⊕ I_{N%2} ∈ GL_N(F̄)`. -/
def dyadicThreeMonomialConj (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    Matrix.GeneralLinearGroup (Fin N) (AlgebraicClosure F) :=
  glBlockPad ((N / 2) * 2) N (Nat.div_mul_le_self N 2)
    (blockDiagMatHom (N / 2) 2 (MonoidHom.id _) (fun _ ↦ dyadicThreeMonomialConjTwo F hq4), 1)

/-- **All-Rank Monomialization of `P_N`**: `S_N * g.map ι * S_N⁻¹` is monomial over
`rootsOfUnitySubgroup (AlgebraicClosure F) (2^{b+1})` for EVERY `g ∈ P_N`! -/
theorem dyadicThreeSylow_isMonomialIn (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ)
    (g : dyadicThreeSylowSubgroup F hq4 N) :
    IsMonomialIn (rootsOfUnitySubgroup (AlgebraicClosure F) (dyadicThreeCycOrder F))
      (dyadicThreeMonomialConj F hq4 N *
        Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F)) g.1 *
        (dyadicThreeMonomialConj F hq4 N)⁻¹).1 := by
  let U := rootsOfUnitySubgroup (AlgebraicClosure F) (dyadicThreeCycOrder F)
  let ι := algebraMap F (AlgebraicClosure F)
  rcases g.2 with ⟨⟨w, rem⟩, hg⟩
  rw [← hg]
  dsimp only [dyadicThreeSylowHom, dyadicThreeMonomialConj, MonoidHom.comp_apply,
    MonoidHom.prodMap, MonoidHom.prod_apply]
  rw [glBlockPad_map_ring, ← map_inv, ← map_mul, ← map_mul]
  apply isMonomialIn_glBlockPad
  · change IsMonomialIn U (blockDiagMatHom (N / 2) 2 (MonoidHom.id _)
        (fun _ ↦ dyadicThreeMonomialConjTwo F hq4) *
      Matrix.GeneralLinearGroup.map ι
        (sylowBlockWreathMatHom 2 (N / 2) 2 (dyadicThreeSD F hq4).subtype w) *
      (blockDiagMatHom (N / 2) 2 (MonoidHom.id _)
        (fun _ ↦ dyadicThreeMonomialConjTwo F hq4))⁻¹).1
    rw [sylowBlockWreathMatHom_map_ring ι 2 (N / 2) 2 (dyadicThreeSD F hq4).subtype w,
      sylowBlockWreath_conj_blockDiag]
    exact isMonomialIn_sylowBlockWreathMatHom 2 (N / 2) 2 _ (dyadicThreeSD_isMonomialIn F hq4) w
  · change IsMonomialIn U (1 * Matrix.GeneralLinearGroup.map ι
        (dyadicThreeElemTwoHom F hq4 (N - (N / 2) * 2) rem) * 1⁻¹).1
    rw [one_mul, inv_one, mul_one]
    have hdiag : (Matrix.GeneralLinearGroup.map ι
        (dyadicThreeElemTwoHom F hq4 (N - (N / 2) * 2) rem)).1 =
        Matrix.diagonal (fun t : Fin (N - (N / 2) * 2) ↦
          ((⟨Units.map ι.toMonoidHom (dyadicThreeSignUnit F hq4 (rem t)), by
              rw [mem_rootsOfUnitySubgroup, ← map_pow]
              have h2 : (dyadicThreeSignUnit F hq4 (rem t)) ^ 2 = 1 := by
                change (if _ then _ else (-1 : Fˣ)) ^ 2 = 1; split_ifs <;> simp
              rcases dvd_pow_self 2 (Nat.succ_ne_zero (dyadicThreeExp F)) with ⟨c, hc⟩
              rw [show dyadicThreeCycOrder F = 2 * c from hc, pow_mul, h2, one_pow,
                map_one]⟩ : U).1 : AlgebraicClosure F)) := by
      ext a b; by_cases hab : a = b <;> simp [dyadicThreeElemTwoHom, glDiagUnits_val, hab]
    rw [hdiag]; exact isMonomialIn_diagonal _

end DyadicThreeRankTwo

end PaperLib.Algebra.KTheory.QuillenFiniteField
