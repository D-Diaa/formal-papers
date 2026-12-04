/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ReducibleGMARibetExtension.EisensteinLatticeExtraction
public import PaperLib.NumberTheory.ReducibleGMARibetExtension.PadicSemidirectCharacters
public import Mathlib.Topology.Instances.Matrix

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

/-!
# Irreducible Profinite Semidirect GMA Witnesses

Constructive family of irreducible `2`-dimensional continuous profinite semidirect representations
`G ≃* (Multiplicative ℤ_[p] ⋊[legendrePadicMulAut p ℓ] (ZMod ℓ)ˣ)` with surjective
`ℤ_[p][G] ↠ blockGMA (Fin 1) (Fin 1) B C`, mod-`p^m` Eisenstein congruence to
`(1, legendreSym ℓ)`, and simultaneous injective embeddings `ZMod (p ^ m) →+ H¹` in
`FirstCohomology`, `TauCeti.ContCohomology.H1`, and condensed `continuousCohomology 1`, instantiated
at `(3, 1, 7)` and `(5, 1, 11)`.

## Main declarations

* `GaloisDeformation.profiniteSemidirectGMA_witness`,
  `GaloisDeformation.profiniteSemidirectGMA_witness_three_seven`,
  `GaloisDeformation.profiniteSemidirectGMA_witness_five_eleven`.
-/

universe u

public section

open IsLocalRing Matrix NumberTheory
open scoped MonoidAlgebra TensorProduct

namespace GaloisDeformation
open Representation (ofMatrixGL ofMatrixGL_apply_apply)

/-! ### 1. Constructive profinite semidirect GMA family -/

section ProfiniteWitness

private lemma odd_prime_of_modEq_one {p m ℓ : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) [hℓp : Fact ℓ.Prime] (hℓ : ℓ ≡ 1 [MOD p ^ m]) : ℓ ≠ 2 := by
  intro rfl
  have h1 : p ^ m ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hℓ.symm
  have h2 : p ^ m ≤ 1 := Nat.le_of_dvd Nat.one_pos h1
  have h3 : 3 ≤ p := by have := hp.out.two_le; omega
  have h4 : 3 ≤ p ^ m := (Nat.le_self_pow (by omega) p).trans' h3
  omega

private lemma exists_legendreSym_eq_neg_one {ℓ : ℕ} [hℓp : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    ∃ h₀ : (ZMod ℓ)ˣ, legendreSym ℓ ((h₀ : ZMod ℓ).val : ℤ) = -1 := by
  have hchar : ringChar (ZMod ℓ) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hℓ2
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ ⟨0, by simp⟩)
  refine ⟨Units.mk0 a ha0, ?_⟩
  rw [legendreSym.eq_neg_one_iff, Int.cast_natCast, Units.val_mk0, ZMod.natCast_zmod_val]
  exact ha

private noncomputable def legendreUnit (p ℓ : ℕ) [Fact p.Prime] [hℓp : Fact ℓ.Prime] :
    (ZMod ℓ)ˣ →* ℤ_[p]ˣ where
  toFun a := if legendreSym ℓ ((a : ZMod ℓ).val : ℤ) = 1 then 1 else -1
  map_one' := by
    have h1 : (((1 : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ) = 1 := by
      rw [Units.val_one, @ZMod.val_one ℓ ⟨hℓp.out.one_lt⟩, Nat.cast_one]
    rw [h1, legendreSym.at_one, ite_eq_left rfl]
  map_mul' a b := by
    have ha : (((a : ZMod ℓ).val : ℤ) : ZMod ℓ) ≠ 0 := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact a.ne_zero
    have hb : (((b : ZMod ℓ).val : ℤ) : ZMod ℓ) ≠ 0 := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact b.ne_zero
    have hab : legendreSym ℓ (((a * b : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ) =
        legendreSym ℓ ((a : ZMod ℓ).val : ℤ) * legendreSym ℓ ((b : ZMod ℓ).val : ℤ) := by
      rw [legendreSym.mod ℓ (((a * b : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ),
        (ZMod.intCast_eq_intCast_iff' (((a * b : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ)
          (((a : ZMod ℓ).val : ℤ) * ((b : ZMod ℓ).val : ℤ)) ℓ).mp (by simp),
        ← legendreSym.mod, legendreSym.mul]
    rcases legendreSym.eq_one_or_neg_one ℓ ha with ha1 | ha1 <;>
      rcases legendreSym.eq_one_or_neg_one ℓ hb with hb1 | hb1 <;>
      · rw [hab, ha1, hb1]; simp

private lemma coe_legendreUnit (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (a : (ZMod ℓ)ˣ) :
    ((legendreUnit p ℓ a : ℤ_[p]ˣ) : ℤ_[p]) = (legendreSym ℓ ((a : ZMod ℓ).val : ℤ) : ℤ_[p]) := by
  have ha : (((a : ZMod ℓ).val : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact a.ne_zero
  rcases legendreSym.eq_one_or_neg_one ℓ ha with h1 | h1 <;>
    · dsimp [legendreUnit]; rw [h1]; simp

private lemma legendreUnit_sq (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (a : (ZMod ℓ)ˣ) :
    (legendreUnit p ℓ a : ℤ_[p]) * (legendreUnit p ℓ a : ℤ_[p]) = 1 := by
  have ha : (((a : ZMod ℓ).val : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact a.ne_zero
  rcases legendreSym.eq_one_or_neg_one ℓ ha with h1 | h1 <;>
    · rw [coe_legendreUnit, h1]; simp

private noncomputable abbrev witnessU (p m : ℕ) [Fact p.Prime] : ℤ_[p] := 1 + (p : ℤ_[p]) ^ m

private lemma norm_one_add_p_pow_sub_one_lt_one (p : ℕ) [hp : Fact p.Prime] {m : ℕ}
    (hm : 1 ≤ m) :
    ‖(witnessU p m : ℚ_[p]) - 1‖ < 1 := by
  rw [witnessU, PadicInt.coe_add, PadicInt.coe_one, add_sub_cancel_left, ← PadicInt.norm_def,
    PadicInt.norm_p_pow]
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  exact zpow_lt_one_of_neg₀ hp1 (by omega)

private noncomputable def witnessInv2 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ℤ_[p] :=
  ((PadicInt.isUnit_two (p := p) hp2).unit⁻¹ : ℤ_[p]ˣ)

private lemma two_mul_witnessInv2 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ℤ_[p]) * witnessInv2 p hp2 = 1 :=
  (PadicInt.isUnit_two (p := p) hp2).unit.mul_inv

private lemma witnessInv2_mul_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    witnessInv2 p hp2 * (2 : ℤ_[p]) = 1 := by
  rw [mul_comm, two_mul_witnessInv2]

private noncomputable def witnessEps (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (z : ℤ_[p]) : ℤ_[p]ˣ :=
  padicUnitPow p (witnessU p m) (norm_one_add_p_pow_sub_one_lt_one p hm) (Multiplicative.ofAdd z)

private lemma witnessEps_zero (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    witnessEps p m hm 0 = 1 := map_one _

private lemma witnessEps_add (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (x y : ℤ_[p]) :
    witnessEps p m hm (x + y) = witnessEps p m hm x * witnessEps p m hm y := map_mul _ _ _

private lemma witnessEps_neg (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (x : ℤ_[p]) :
    witnessEps p m hm (-x) = (witnessEps p m hm x)⁻¹ := map_inv _ _

private lemma witnessEps_one (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    (witnessEps p m hm 1 : ℤ_[p]) = witnessU p m :=
  padicUnitPow_ofAdd_one p (witnessU p m) (norm_one_add_p_pow_sub_one_lt_one p hm)

private noncomputable def witnessQBr (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (z : ℤ_[p]) : ℤ_[p] :=
  Padic.lift
    (PadicInt.padicQBracket p (witnessU p m : ℚ_[p]) (norm_one_add_p_pow_sub_one_lt_one p hm) z)
    (PadicInt.norm_padicQBracket_le_one (norm_one_add_p_pow_sub_one_lt_one p hm) z)

private lemma witnessQBr_continuous (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Continuous (witnessQBr p m hm) :=
  PadicInt.isEmbedding_coe_ringHom.continuous_iff.mpr
    (PadicInt.padicQBracket p (witnessU p m : ℚ_[p])
      (norm_one_add_p_pow_sub_one_lt_one p hm)).continuous

private lemma witness_htel (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (z : ℤ_[p]) :
    (witnessEps p m hm z : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ m * witnessQBr p m hm z :=
  PadicInt.ext <| by
    have hq := PadicInt.one_sub_mul_padicQBracket (p := p) (witnessU p m : ℚ_[p])
      (norm_one_add_p_pow_sub_one_lt_one p hm) z
    have h1u : (1 : ℚ_[p]) - (witnessU p m : ℚ_[p]) = -((p : ℚ_[p]) ^ m) := by
      simp [witnessU, PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_pow]
    have hεz : ((witnessEps p m hm z : ℤ_[p]) : ℚ_[p]) =
        PadicInt.padicQPow p (witnessU p m : ℚ_[p]) (norm_one_add_p_pow_sub_one_lt_one p hm) z := by
      rw [witnessEps, padicUnitPow_apply, toAdd_ofAdd]
    rw [h1u, ← hεz] at hq
    change -((p : ℚ_[p]) ^ m) * (witnessQBr p m hm z : ℚ_[p]) =
      1 - ((witnessEps p m hm z : ℤ_[p]) : ℚ_[p]) at hq
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
      PadicInt.coe_one]
    linear_combination hq

private noncomputable def witnessDiagE (p m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (z : ℤ_[p]) : ℤ_[p] :=
  witnessInv2 p hp2 * ((witnessEps p m hm z : ℤ_[p]) + (witnessEps p m hm (-z) : ℤ_[p]))

private noncomputable def witnessUpperE (p m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (z : ℤ_[p]) : ℤ_[p] :=
  witnessInv2 p hp2 * (witnessQBr p m hm z - witnessQBr p m hm (-z))

private noncomputable def witnessLowerE (p m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (z : ℤ_[p]) : ℤ_[p] :=
  (p : ℤ_[p]) ^ (2 * m) * witnessUpperE p m hp2 hm z

private lemma witness_hpm_upper (p m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m) (z : ℤ_[p]) :
    (p : ℤ_[p]) ^ m * witnessUpperE p m hp2 hm z =
      witnessInv2 p hp2 * ((witnessEps p m hm z : ℤ_[p]) - (witnessEps p m hm (-z) : ℤ_[p])) := by
  dsimp [witnessUpperE]
  calc (p : ℤ_[p]) ^ m * (witnessInv2 p hp2 * (witnessQBr p m hm z - witnessQBr p m hm (-z)))
      = witnessInv2 p hp2 * ((p : ℤ_[p]) ^ m * witnessQBr p m hm z -
          (p : ℤ_[p]) ^ m * witnessQBr p m hm (-z)) := by ring
    _ = witnessInv2 p hp2 * ((witnessEps p m hm z : ℤ_[p]) -
          (witnessEps p m hm (-z) : ℤ_[p])) := by
        rw [← witness_htel p m hm z, ← witness_htel p m hm (-z)]; ring

private lemma witnessDiagE_zero (p m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m) :
    witnessDiagE p m hp2 hm 0 = 1 := by
  dsimp [witnessDiagE]
  rw [neg_zero, witnessEps_zero, Units.val_one, ← two_mul 1, mul_one,
    mul_comm (witnessInv2 p hp2), two_mul_witnessInv2]

private lemma witnessUpperE_zero (p m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m) :
    witnessUpperE p m hp2 hm 0 = 0 := by
  dsimp [witnessUpperE]; simp

private lemma witnessDiagE_mod (p m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m) (z : ℤ_[p]) :
    Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m) (witnessDiagE p m hp2 hm z) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m)), ← sub_eq_zero, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  refine ⟨witnessInv2 p hp2 * (witnessQBr p m hm z + witnessQBr p m hm (-z)), ?_⟩
  dsimp [witnessDiagE]
  calc witnessInv2 p hp2 * ((witnessEps p m hm z : ℤ_[p]) + (witnessEps p m hm (-z) : ℤ_[p])) - 1
      = witnessInv2 p hp2 * (((witnessEps p m hm z : ℤ_[p]) - 1) +
          ((witnessEps p m hm (-z) : ℤ_[p]) - 1)) + (witnessInv2 p hp2 * 2 - 1) := by ring
    _ = (p : ℤ_[p]) ^ m * (witnessInv2 p hp2 * (witnessQBr p m hm z + witnessQBr p m hm (-z))) := by
        rw [witness_htel p m hm z, witness_htel p m hm (-z), witnessInv2_mul_two]; ring

private noncomputable def witnessCmat (p m : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  !![1, 1; (p : ℚ_[p]) ^ m, -((p : ℚ_[p]) ^ m)]

private noncomputable def witnessCinv (p m : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  (1 / (2 : ℚ_[p])) • !![1, (p : ℚ_[p]) ^ (-(m : ℤ)); 1, -((p : ℚ_[p]) ^ (-(m : ℤ)))]

private lemma witnessCinv_mul (p m : ℕ) [hp : Fact p.Prime] :
    witnessCinv p m * witnessCmat p m = 1 := by
  have hp_ne0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h2_ne0 : (2 : ℚ_[p]) ≠ 0 := by norm_num
  have hzpow_m : (p : ℚ_[p]) ^ (-(m : ℤ)) = ((p : ℚ_[p]) ^ m)⁻¹ := by
    rw [_root_.zpow_neg, zpow_natCast]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [witnessCinv, witnessCmat, Matrix.mul_apply, Fin.sum_univ_two, hzpow_m]
    field_simp [hp_ne0, h2_ne0]; ring

private lemma witnessC_mul_inv (p m : ℕ) [hp : Fact p.Prime] :
    witnessCmat p m * witnessCinv p m = 1 := by
  have hp_ne0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h2_ne0 : (2 : ℚ_[p]) ≠ 0 := by norm_num
  have hzpow_m : (p : ℚ_[p]) ^ (-(m : ℤ)) = ((p : ℚ_[p]) ^ m)⁻¹ := by
    rw [_root_.zpow_neg, zpow_natCast]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one,
    witnessCinv, witnessCmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    Fin.isValue, Matrix.one_apply]
  · rw [ite_true]; ring
  · rw [ite_eq_right (by decide : ¬ ((0 : Fin 2) = 1))]; ring
  · rw [ite_eq_right (by decide : ¬ ((1 : Fin 2) = 0))]; ring
  · rw [ite_true, hzpow_m]; field_simp [hp_ne0, h2_ne0]; ring

private noncomputable def witnessRmat (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hm : 1 ≤ m)
    (g : PadicLegendreSemidirect p ℓ) : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  let e := padicLegendreSemidirectMulEquiv p ℓ
  let x := (e g).left.toAdd
  let h := (e g).right
  if legendreSym ℓ ((h : ZMod ℓ).val : ℤ) = 1 then
    !![((witnessEps p m hm x : ℤ_[p]) : ℚ_[p]), 0;
       0, ((witnessEps p m hm (-x) : ℤ_[p]) : ℚ_[p])]
  else
    !![0, ((witnessEps p m hm x : ℤ_[p]) : ℚ_[p]);
       ((witnessEps p m hm (-x) : ℤ_[p]) : ℚ_[p]), 0]

private lemma witnessRmat_one (p m ℓ : ℕ) [Fact p.Prime] [hℓp : Fact ℓ.Prime] (hm : 1 ≤ m) :
    witnessRmat p m ℓ hm 1 = 1 := by
  let e := padicLegendreSemidirectMulEquiv p ℓ
  have hL : (e 1).left = 1 := by rw [map_one]; rfl
  have hR : (e 1).right = 1 := by rw [map_one]; rfl
  have h1 : legendreSym ℓ (((1 : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ) = 1 := by
    rw [Units.val_one, @ZMod.val_one ℓ ⟨hℓp.out.one_lt⟩, Nat.cast_one, legendreSym.at_one]
  dsimp only [witnessRmat]
  rw [hL, hR, h1, ite_eq_left rfl, toAdd_one, neg_zero, witnessEps_zero, Units.val_one,
    PadicInt.coe_one]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma witnessRmat_mul (p m ℓ : ℕ) [Fact p.Prime] [hℓp : Fact ℓ.Prime] (hm : 1 ≤ m)
    (g₁ g₂ : PadicLegendreSemidirect p ℓ) :
    witnessRmat p m ℓ hm (g₁ * g₂) = witnessRmat p m ℓ hm g₁ * witnessRmat p m ℓ hm g₂ := by
  let e := padicLegendreSemidirectMulEquiv p ℓ
  have hL : (e (g₁ * g₂)).left.toAdd =
      (e g₁).left.toAdd + legendreSym ℓ (((e g₁).right : ZMod ℓ).val : ℤ) *
        (e g₂).left.toAdd := by
    rw [map_mul, SemidirectProduct.mul_left, toAdd_mul, legendrePadicMulAut_apply,
      toAdd_zpow, zsmul_eq_mul]
  have hR : (e (g₁ * g₂)).right = (e g₁).right * (e g₂).right := by
    rw [map_mul, SemidirectProduct.mul_right]
  have ha : ((((e g₁).right : ZMod ℓ).val : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact (e g₁).right.ne_zero
  have hb : ((((e g₂).right : ZMod ℓ).val : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact (e g₂).right.ne_zero
  have hab : legendreSym ℓ ((((e g₁).right * (e g₂).right : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ) =
      legendreSym ℓ (((e g₁).right : ZMod ℓ).val : ℤ) *
        legendreSym ℓ (((e g₂).right : ZMod ℓ).val : ℤ) := by
    rw [legendreSym.mod ℓ ((((e g₁).right * (e g₂).right : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ),
      (ZMod.intCast_eq_intCast_iff'
        ((((e g₁).right * (e g₂).right : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ)
        ((((e g₁).right : ZMod ℓ).val : ℤ) * (((e g₂).right : ZMod ℓ).val : ℤ)) ℓ).mp (by simp),
      ← legendreSym.mod, legendreSym.mul]
  dsimp only [witnessRmat]
  rw [hL, hR, hab]
  have h11 : (1 : ℤ) * 1 = 1 := rfl
  have hnn : (-1 : ℤ) * -1 = 1 := rfl
  have hn1 : ¬ ((-1 : ℤ) = 1) := by decide
  have h1n : ¬ ((1 : ℤ) * -1 = 1) := by decide
  have hn1m : ¬ ((-1 : ℤ) * 1 = 1) := by decide
  have heps_mul (a b : ℤ_[p]) :
      ((witnessEps p m hm a : ℤ_[p]) : ℚ_[p]) * ((witnessEps p m hm b : ℤ_[p]) : ℚ_[p]) =
        ((witnessEps p m hm (a + b) : ℤ_[p]) : ℚ_[p]) := by
    rw [← PadicInt.coe_mul, ← Units.val_mul, witnessEps_add]
  rcases legendreSym.eq_one_or_neg_one ℓ ha with h1 | h1 <;>
    rcases legendreSym.eq_one_or_neg_one ℓ hb with h2 | h2 <;>
    · rw [h1, h2]
      simp only [ite_true, ite_eq_left h11, ite_eq_left hnn, ite_eq_right hn1, ite_eq_right h1n,
        ite_eq_right hn1m]
      ext i j; fin_cases i <;> fin_cases j <;> dsimp only <;>
        simp only [Fin.zero_eta, Fin.mk_one] <;>
        simp [e, Matrix.mul_apply, heps_mul, -neg_add_rev, neg_add]

private noncomputable def witnessR (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hm : 1 ≤ m) :
    PadicLegendreSemidirect p ℓ →* Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] where
  toFun g :=
    { val := witnessRmat p m ℓ hm g
      inv := witnessRmat p m ℓ hm g⁻¹
      val_inv := by rw [← witnessRmat_mul, mul_inv_cancel, witnessRmat_one]
      inv_val := by rw [← witnessRmat_mul, inv_mul_cancel, witnessRmat_one] }
  map_one' := Units.ext (witnessRmat_one p m ℓ hm)
  map_mul' g₁ g₂ := Units.ext (witnessRmat_mul p m ℓ hm g₁ g₂)

private lemma witnessR_isIrreducible {p m ℓ : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) [hℓp : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    (ofMatrixGL (witnessR p m ℓ hm)).IsIrreducible := by
  let e := padicLegendreSemidirectMulEquiv p ℓ
  obtain ⟨h₀, hh₀⟩ := exists_legendreSym_eq_neg_one hℓ2
  have hp_ne0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let u := witnessU p m
  have hu : ‖(u : ℚ_[p]) - 1‖ < 1 := norm_one_add_p_pow_sub_one_lt_one p hm
  let inv2 := witnessInv2 p hp2
  have h2inv : (2 : ℤ_[p]) * inv2 = 1 := two_mul_witnessInv2 p hp2
  have hnt : Nontrivial (Subrepresentation (ofMatrixGL (witnessR p m ℓ hm))) :=
    ⟨⟨⊥, ⊤, fun h ↦ one_ne_zero (by
      have hv : (fun _ : Fin 2 ↦ (1 : ℚ_[p])) ∈ (⊥ : Subrepresentation
          (ofMatrixGL (witnessR p m ℓ hm))) := by rw [h]; trivial
      exact congrFun ((Submodule.mem_bot ℚ_[p]).mp hv) 0)⟩⟩
  refine IsSimpleOrder.mk fun S ↦ ?_
  by_cases hS : S = ⊥
  · exact Or.inl hS
  · right
    have hne_bot : ∃ v : Fin 2 → ℚ_[p], v ∈ S ∧ v ≠ 0 := by
      by_contra hnone; apply hS; refine eq_bot_iff.mpr fun v hv ↦ ?_
      by_contra hv0; exact hnone ⟨v, hv, hv0⟩
    obtain ⟨v, hvS, hv0⟩ := hne_bot
    let g_x : PadicLegendreSemidirect p ℓ := e.symm ⟨Multiplicative.ofAdd 1, 1⟩
    let g_h0 : PadicLegendreSemidirect p ℓ := e.symm ⟨1, h₀⟩
    have hgx : witnessRmat p m ℓ hm g_x = !![(u : ℚ_[p]), 0; 0, ((u : ℚ_[p]))⁻¹] := by
      have hL : (e g_x).left.toAdd = 1 := by simp [g_x, e]
      have hR : (e g_x).right = 1 := by simp [g_x, e]
      have h1 : legendreSym ℓ (((1 : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ) = 1 := by
        rw [Units.val_one, @ZMod.val_one ℓ ⟨hℓp.out.one_lt⟩, Nat.cast_one, legendreSym.at_one]
      have hε1 : (witnessEps p m hm 1 : ℤ_[p]) = u := witnessEps_one p m hm
      have hεn1 : ((witnessEps p m hm (-1) : ℤ_[p]) : ℚ_[p]) = (u : ℚ_[p])⁻¹ := by
        rw [witnessEps_neg]
        have hmul : ((witnessEps p m hm 1 : ℤ_[p]) : ℚ_[p]) *
            ((((witnessEps p m hm 1)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1 := by
          rw [← PadicInt.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, PadicInt.coe_one]
        rw [hε1] at hmul
        exact eq_inv_of_mul_eq_one_right hmul
      dsimp only [witnessRmat]; rw [hL, hR, h1, ite_eq_left rfl, hε1, hεn1]
    have hgh0 : witnessRmat p m ℓ hm g_h0 = !![0, 1; 1, 0] := by
      have hL : (e g_h0).left.toAdd = 0 := by simp [g_h0, e]
      have hR : (e g_h0).right = h₀ := by simp [g_h0, e]
      have hbad : ¬ legendreSym ℓ ((h₀ : ZMod ℓ).val : ℤ) = 1 := by rw [hh₀]; norm_num
      dsimp only [witnessRmat]; rw [hL, hR, ite_eq_right hbad, neg_zero, witnessEps_zero,
        Units.val_one, PadicInt.coe_one]
    have hu_ne : (u : ℚ_[p]) - (u : ℚ_[p])⁻¹ ≠ 0 := by
      have hu_sub : (u : ℚ_[p]) - 1 ≠ 0 := by
        intro h0
        have hp0 : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m hp_ne0
        apply hp0
        simpa [u, witnessU, PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_pow] using h0
      have hu_add : (u : ℚ_[p]) + 1 ≠ 0 := by
        have hmul2 : (u + 1 : ℤ_[p]) = 2 * (1 + inv2 * (p : ℤ_[p]) ^ m) := by
          calc (u + 1 : ℤ_[p]) = 2 + (2 * inv2) * (p : ℤ_[p]) ^ m := by
                rw [h2inv, one_mul]; dsimp [u, witnessU]; ring
            _ = 2 * (1 + inv2 * (p : ℤ_[p]) ^ m) := by ring
        have hdvd_p : (p : ℤ_[p]) ∣ inv2 * (p : ℤ_[p]) ^ m := ⟨inv2 * (p : ℤ_[p]) ^ (m - 1), by
          calc inv2 * (p : ℤ_[p]) ^ m = inv2 * ((p : ℤ_[p]) ^ (m - 1) * (p : ℤ_[p])) := by
                rw [← pow_succ, Nat.sub_add_cancel hm]
            _ = (p : ℤ_[p]) * (inv2 * (p : ℤ_[p]) ^ (m - 1)) := by ring⟩
        have hu2 : IsUnit (u + 1 : ℤ_[p]) :=
          hmul2 ▸ (PadicInt.isUnit_two hp2).mul (PadicInt.isUnit_one_add_of_dvd hdvd_p)
        intro h0; apply hu2.ne_zero
        exact PadicInt.ext (by simpa [PadicInt.coe_add, PadicInt.coe_one] using h0)
      have hu0 : (u : ℚ_[p]) ≠ 0 := by
        intro h0
        have hnorm : ‖(u : ℚ_[p]) - 1‖ = 1 := by rw [h0, zero_sub, norm_neg, norm_one]
        linarith [hu]
      intro hdiff
      have hsq : ((u : ℚ_[p]) - 1) * ((u : ℚ_[p]) + 1) = 0 := by
        calc ((u : ℚ_[p]) - 1) * ((u : ℚ_[p]) + 1)
            = (u : ℚ_[p]) * ((u : ℚ_[p]) - (u : ℚ_[p])⁻¹) := by field_simp [hu0]; ring
          _ = 0 := by rw [hdiff, mul_zero]
      exact (mul_eq_zero.mp hsq).elim hu_sub hu_add
    have hbasis : (fun i : Fin 2 ↦ if i = 0 then (1 : ℚ_[p]) else 0) ∈ S ∧
        (fun i : Fin 2 ↦ if i = 1 then (1 : ℚ_[p]) else 0) ∈ S := by
      let e₀ : Fin 2 → ℚ_[p] := fun i ↦ if i = 0 then 1 else 0
      let e₁ : Fin 2 → ℚ_[p] := fun i ↦ if i = 1 then 1 else 0
      have he₀_of : e₀ ∈ S → e₀ ∈ S ∧ e₁ ∈ S := fun he₀ ↦ by
        refine ⟨he₀, ?_⟩
        have hact : (ofMatrixGL (witnessR p m ℓ hm) g_h0) e₀ = e₁ := by
          change witnessRmat p m ℓ hm g_h0 *ᵥ e₀ = e₁
          ext i; fin_cases i <;>
            simp [hgh0, Matrix.mulVec_apply, dotProduct, e₀, e₁]
        exact hact ▸ S.apply_mem_toSubmodule g_h0 he₀
      have he₁_of : e₁ ∈ S → e₀ ∈ S ∧ e₁ ∈ S := fun he₁ ↦ by
        refine ⟨?_, he₁⟩
        have hact : (ofMatrixGL (witnessR p m ℓ hm) g_h0) e₁ = e₀ := by
          change witnessRmat p m ℓ hm g_h0 *ᵥ e₁ = e₀
          ext i; fin_cases i <;>
            simp [hgh0, Matrix.mulVec_apply, dotProduct, e₀, e₁]
        exact hact ▸ S.apply_mem_toSubmodule g_h0 he₁
      by_cases hv_0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv0 (funext fun i ↦ by fin_cases i <;> simp [hv_0, h1])
        have hve : (v 1)⁻¹ • v = e₁ := funext fun i ↦ by
          fin_cases i <;> simp [hv_0, e₁, inv_mul_cancel₀ hv1]
        exact he₁_of (hve ▸ S.toSubmodule.smul_mem _ hvS)
      · have hRv : (ofMatrixGL (witnessR p m ℓ hm) g_x) v - ((u : ℚ_[p]))⁻¹ • v =
            (((u : ℚ_[p]) - (u : ℚ_[p])⁻¹) * v 0) • e₀ := by
          change witnessRmat p m ℓ hm g_x *ᵥ v - ((u : ℚ_[p]))⁻¹ • v =
            (((u : ℚ_[p]) - (u : ℚ_[p])⁻¹) * v 0) • e₀
          ext i; fin_cases i <;>
            simp [hgx, dotProduct, Fin.sum_univ_two, e₀]
          ring
        have hmem : (((u : ℚ_[p]) - (u : ℚ_[p])⁻¹) * v 0) • e₀ ∈ S :=
          hRv ▸ S.toSubmodule.sub_mem
            (S.apply_mem_toSubmodule g_x hvS) (S.toSubmodule.smul_mem _ hvS)
        have hne0 : ((u : ℚ_[p]) - (u : ℚ_[p])⁻¹) * v 0 ≠ 0 := mul_ne_zero hu_ne hv_0
        have he0 : e₀ ∈ S := by
          have := S.toSubmodule.smul_mem (((u : ℚ_[p]) - (u : ℚ_[p])⁻¹) * v 0)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at this
        exact he₀_of he0
    refine eq_top_iff.mpr fun w _ ↦ ?_
    have hw : w = w 0 • (fun i : Fin 2 ↦ if i = 0 then (1 : ℚ_[p]) else 0) +
        w 1 • (fun i : Fin 2 ↦ if i = 1 then (1 : ℚ_[p]) else 0) := by
      ext i; fin_cases i <;> simp
    rw [hw]
    exact S.toSubmodule.add_mem (S.toSubmodule.smul_mem _ hbasis.1)
      (S.toSubmodule.smul_mem _ hbasis.2)

private noncomputable def witnessMmat (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (g : PadicLegendreSemidirect p ℓ) : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  let e := padicLegendreSemidirectMulEquiv p ℓ
  let x := (e g).left.toAdd
  let h := (e g).right
  !![witnessDiagE p m hp2 hm x, (legendreUnit p ℓ h : ℤ_[p]) * witnessUpperE p m hp2 hm x;
     witnessLowerE p m hp2 hm x, (legendreUnit p ℓ h : ℤ_[p]) * witnessDiagE p m hp2 hm x]

private lemma witnessMmat_conj (p m ℓ : ℕ) [hp : Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (g : PadicLegendreSemidirect p ℓ) :
    (witnessMmat p m ℓ hp2 hm g).map (PadicInt.Coe.ringHom (p := p)) =
      witnessCmat p m * witnessRmat p m ℓ hm g * witnessCinv p m := by
  let e := padicLegendreSemidirectMulEquiv p ℓ
  have hp_ne0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h2_ne0 : (2 : ℚ_[p]) ≠ 0 := by norm_num
  have hzpow_m : (p : ℚ_[p]) ^ (-(m : ℤ)) = ((p : ℚ_[p]) ^ m)⁻¹ := by
    rw [_root_.zpow_neg, zpow_natCast]
  have hpow : (p : ℚ_[p]) ^ (-(m : ℤ)) * (p : ℚ_[p]) ^ m = 1 := by
    rw [hzpow_m, inv_mul_cancel₀ (pow_ne_zero m hp_ne0)]
  have hinv2Q : (witnessInv2 p hp2 : ℚ_[p]) = 1 / 2 := eq_one_div_of_mul_eq_one_left (by
    change (witnessInv2 p hp2 : ℚ_[p]) * ((2 : ℤ_[p]) : ℚ_[p]) = 1
    rw [← PadicInt.coe_mul, witnessInv2_mul_two p hp2, PadicInt.coe_one])
  have ha : ((((e g).right : ZMod ℓ).val : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact (e g).right.ne_zero
  have huQ : ∀ z : ℤ_[p], (p : ℚ_[p]) ^ (-(m : ℤ)) *
      (((witnessEps p m hm z : ℤ_[p]) : ℚ_[p]) -
        ((witnessEps p m hm (-z) : ℤ_[p]) : ℚ_[p])) * (witnessInv2 p hp2 : ℚ_[p]) =
      (witnessUpperE p m hp2 hm z : ℚ_[p]) := fun z ↦ by
    have hq := congrArg ((↑) : ℤ_[p] → ℚ_[p]) (witness_hpm_upper p m hp2 hm z)
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub] at hq
    calc (p : ℚ_[p]) ^ (-(m : ℤ)) * (((witnessEps p m hm z : ℤ_[p]) : ℚ_[p]) -
          ((witnessEps p m hm (-z) : ℤ_[p]) : ℚ_[p])) * (witnessInv2 p hp2 : ℚ_[p])
        = (p : ℚ_[p]) ^ (-(m : ℤ)) * ((witnessInv2 p hp2 : ℚ_[p]) *
            (((witnessEps p m hm z : ℤ_[p]) : ℚ_[p]) -
              ((witnessEps p m hm (-z) : ℤ_[p]) : ℚ_[p]))) := by ring
      _ = ((p : ℚ_[p]) ^ (-(m : ℤ)) * (p : ℚ_[p]) ^ m) *
            (witnessUpperE p m hp2 hm z : ℚ_[p]) := by rw [← hq]; ring
      _ = (witnessUpperE p m hp2 hm z : ℚ_[p]) := by rw [hpow, one_mul]
  have hlQ : ∀ z : ℤ_[p], (p : ℚ_[p]) ^ m *
      (((witnessEps p m hm z : ℤ_[p]) : ℚ_[p]) -
        ((witnessEps p m hm (-z) : ℤ_[p]) : ℚ_[p])) * (witnessInv2 p hp2 : ℚ_[p]) =
      (witnessLowerE p m hp2 hm z : ℚ_[p]) := fun z ↦ by
    have hq := congrArg ((↑) : ℤ_[p] → ℚ_[p]) (witness_hpm_upper p m hp2 hm z)
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub] at hq
    calc (p : ℚ_[p]) ^ m * (((witnessEps p m hm z : ℤ_[p]) : ℚ_[p]) -
          ((witnessEps p m hm (-z) : ℤ_[p]) : ℚ_[p])) * (witnessInv2 p hp2 : ℚ_[p])
        = (p : ℚ_[p]) ^ m * ((witnessInv2 p hp2 : ℚ_[p]) *
            (((witnessEps p m hm z : ℤ_[p]) : ℚ_[p]) -
              ((witnessEps p m hm (-z) : ℤ_[p]) : ℚ_[p]))) := by ring
      _ = (p : ℚ_[p]) ^ (2 * m) * (witnessUpperE p m hp2 hm z : ℚ_[p]) := by
          rw [← hq, ← mul_assoc, ← pow_add, two_mul]
      _ = (witnessLowerE p m hp2 hm z : ℚ_[p]) := by
          simp [witnessLowerE, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
  have hχ_coe : ((legendreUnit p ℓ (e g).right : ℤ_[p]) : ℚ_[p]) =
      (legendreSym ℓ (((e g).right : ZMod ℓ).val : ℤ) : ℚ_[p]) := by
    rw [coe_legendreUnit]; rfl
  rcases legendreSym.eq_one_or_neg_one ℓ ha with hs | hs <;>
  · dsimp only [witnessMmat, witnessRmat, e]; rw [hs]
    simp only [ite_true, ite_eq_right (by decide : ¬ ((-1 : ℤ) = 1))]
    ext i j; fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp only [witnessCinv, witnessCmat, Matrix.map_apply, PadicInt.Coe.ringHom_apply,
        witnessDiagE, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero,
        add_zero, zero_add, Fin.isValue, PadicInt.coe_mul, PadicInt.coe_add, hinv2Q]; ring
    · simp only [witnessCinv, witnessCmat, Matrix.map_apply, PadicInt.Coe.ringHom_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        mul_zero, add_zero, zero_add, Fin.isValue, PadicInt.coe_mul]
      rw [hχ_coe, hs]; push_cast
      rw [← huQ (padicLegendreSemidirectMulEquiv p ℓ g).left.toAdd, hinv2Q]; ring
    · simp only [witnessCinv, witnessCmat, Matrix.map_apply, PadicInt.Coe.ringHom_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        mul_zero, add_zero, zero_add, Fin.isValue]
      rw [← hlQ (padicLegendreSemidirectMulEquiv p ℓ g).left.toAdd, hinv2Q]; ring
    · simp only [witnessCinv, witnessCmat, Matrix.map_apply, PadicInt.Coe.ringHom_apply,
        witnessDiagE, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hzpow_m,
        mul_zero, add_zero, zero_add, Fin.isValue, PadicInt.coe_mul, PadicInt.coe_add, hinv2Q]
      rw [hχ_coe, hs]; push_cast
      first | (field_simp [hp_ne0, h2_ne0]; done) | (field_simp [hp_ne0, h2_ne0]; ring)

private lemma witnessMmat_one (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) : witnessMmat p m ℓ hp2 hm 1 = 1 := by
  apply Matrix.ext; intro i j; apply PadicInt.ext
  have h1 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℚ_[p] ↦ N i j)
    (witnessMmat_conj p m ℓ hp2 hm 1)
  rw [witnessRmat_one, Matrix.mul_one, witnessC_mul_inv] at h1
  change ((witnessMmat p m ℓ hp2 hm 1).map (PadicInt.Coe.ringHom (p := p))) i j =
    (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j at h1
  rw [Matrix.map_apply, PadicInt.Coe.ringHom_apply] at h1; rw [h1]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma witnessMmat_mul (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (g₁ g₂ : PadicLegendreSemidirect p ℓ) :
    witnessMmat p m ℓ hp2 hm (g₁ * g₂) =
      witnessMmat p m ℓ hp2 hm g₁ * witnessMmat p m ℓ hp2 hm g₂ := by
  apply Matrix.ext; intro i j; apply PadicInt.ext
  have h1 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℚ_[p] ↦ N i j)
    (witnessMmat_conj p m ℓ hp2 hm (g₁ * g₂))
  rw [witnessRmat_mul] at h1
  have hprod : witnessCmat p m * (witnessRmat p m ℓ hm g₁ * witnessRmat p m ℓ hm g₂) *
      witnessCinv p m =
      (witnessCmat p m * witnessRmat p m ℓ hm g₁ * witnessCinv p m) *
        (witnessCmat p m * witnessRmat p m ℓ hm g₂ * witnessCinv p m) := by
    calc witnessCmat p m * (witnessRmat p m ℓ hm g₁ * witnessRmat p m ℓ hm g₂) * witnessCinv p m
        = witnessCmat p m * witnessRmat p m ℓ hm g₁ * 1 * witnessRmat p m ℓ hm g₂ *
            witnessCinv p m := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = witnessCmat p m * witnessRmat p m ℓ hm g₁ * (witnessCinv p m * witnessCmat p m) *
            witnessRmat p m ℓ hm g₂ * witnessCinv p m := by rw [witnessCinv_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hprod, ← witnessMmat_conj p m ℓ hp2 hm g₁, ← witnessMmat_conj p m ℓ hp2 hm g₂] at h1
  simp only [Matrix.map_apply, PadicInt.Coe.ringHom_apply, Matrix.mul_apply, Fin.sum_univ_two] at h1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, PadicInt.coe_mul, PadicInt.coe_add]
  exact h1

private noncomputable def witnessRhoZ (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) : PadicLegendreSemidirect p ℓ →* Matrix.GeneralLinearGroup (Fin 2) ℤ_[p] where
  toFun g :=
    { val := witnessMmat p m ℓ hp2 hm g
      inv := witnessMmat p m ℓ hp2 hm g⁻¹
      val_inv := by rw [← witnessMmat_mul, mul_inv_cancel, witnessMmat_one]
      inv_val := by rw [← witnessMmat_mul, inv_mul_cancel, witnessMmat_one] }
  map_one' := Units.ext (witnessMmat_one p m ℓ hp2 hm)
  map_mul' g₁ g₂ := Units.ext (witnessMmat_mul p m ℓ hp2 hm g₁ g₂)

private noncomputable def witnessRhoQ (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) : PadicLegendreSemidirect p ℓ →* Matrix.GeneralLinearGroup (Fin 2) ℚ_[p] :=
  (Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := p))).comp
    (witnessRhoZ p m ℓ hp2 hm)

private lemma witnessRhoQ_continuous (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) :
    Continuous (fun g : PadicLegendreSemidirect p ℓ ↦
      (witnessRhoQ p m ℓ hp2 hm g : Matrix (Fin 2) (Fin 2) ℚ_[p])) := by
  let e := padicLegendreSemidirectMulEquiv p ℓ
  have hcontL : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦ (e g).left) :=
    (padicLegendreSemidirectHomeoProd p ℓ).continuous.fst
  have hcontR : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦ (e g).right) :=
    (padicLegendreSemidirectHomeoProd p ℓ).continuous.snd
  have hcontL_add : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦ (e g).left.toAdd) :=
    continuous_toAdd.comp hcontL
  have hεL : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦
      ((witnessEps p m hm (e g).left.toAdd : ℤ_[p]) : ℚ_[p])) := by
    have hfn : (fun g : PadicLegendreSemidirect p ℓ ↦
        ((witnessEps p m hm (e g).left.toAdd : ℤ_[p]) : ℚ_[p])) =
        fun g ↦ PadicInt.padicQPow p (witnessU p m : ℚ_[p])
          (norm_one_add_p_pow_sub_one_lt_one p hm) (e g).left.toAdd :=
      funext fun g ↦ by rw [witnessEps, padicUnitPow_apply, toAdd_ofAdd]
    rw [hfn]
    exact (PadicInt.padicQPow p (witnessU p m : ℚ_[p])
      (norm_one_add_p_pow_sub_one_lt_one p hm)).continuous.comp hcontL_add
  have hεLn : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦
      ((witnessEps p m hm (-(e g).left.toAdd) : ℤ_[p]) : ℚ_[p])) := by
    have hfn : (fun g : PadicLegendreSemidirect p ℓ ↦
        ((witnessEps p m hm (-(e g).left.toAdd) : ℤ_[p]) : ℚ_[p])) =
        fun g ↦ PadicInt.padicQPow p (witnessU p m : ℚ_[p])
          (norm_one_add_p_pow_sub_one_lt_one p hm) (-(e g).left.toAdd) :=
      funext fun g ↦ by rw [witnessEps, padicUnitPow_apply, toAdd_ofAdd]
    rw [hfn]
    exact (PadicInt.padicQPow p (witnessU p m : ℚ_[p])
      (norm_one_add_p_pow_sub_one_lt_one p hm)).continuous.comp hcontL_add.neg
  have hχL : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦
      ((legendreUnit p ℓ (e g).right : ℤ_[p]) : ℚ_[p])) :=
    (continuous_of_discreteTopology (f := fun a : (ZMod ℓ)ˣ ↦
      ((legendreUnit p ℓ a : ℤ_[p]) : ℚ_[p]))).comp hcontR
  have hqBrL : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦
      (witnessQBr p m hm (e g).left.toAdd : ℚ_[p])) :=
    (PadicInt.padicQBracket p (witnessU p m : ℚ_[p])
      (norm_one_add_p_pow_sub_one_lt_one p hm)).continuous.comp hcontL_add
  have hqBrLn : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦
      (witnessQBr p m hm (-(e g).left.toAdd) : ℚ_[p])) :=
    (PadicInt.padicQBracket p (witnessU p m : ℚ_[p])
      (norm_one_add_p_pow_sub_one_lt_one p hm)).continuous.comp hcontL_add.neg
  refine continuous_matrix fun i j ↦ ?_
  change Continuous (fun g ↦ ((witnessMmat p m ℓ hp2 hm g i j : ℤ_[p]) : ℚ_[p]))
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have heq : (fun g ↦ ((witnessMmat p m ℓ hp2 hm g 0 0 : ℤ_[p]) : ℚ_[p])) =
        fun g ↦ (witnessInv2 p hp2 : ℚ_[p]) *
          (((witnessEps p m hm (e g).left.toAdd : ℤ_[p]) : ℚ_[p]) +
            ((witnessEps p m hm (-(e g).left.toAdd) : ℤ_[p]) : ℚ_[p])) :=
      funext fun _ ↦ by
        simp [e, witnessMmat, witnessDiagE, PadicInt.coe_mul, PadicInt.coe_add, Fin.isValue]
    rw [heq]; exact continuous_const.mul (hεL.add hεLn)
  · have heq : (fun g ↦ ((witnessMmat p m ℓ hp2 hm g 0 1 : ℤ_[p]) : ℚ_[p])) =
        fun g ↦ ((legendreUnit p ℓ (e g).right : ℤ_[p]) : ℚ_[p]) *
          ((witnessInv2 p hp2 : ℚ_[p]) * ((witnessQBr p m hm (e g).left.toAdd : ℚ_[p]) -
            (witnessQBr p m hm (-(e g).left.toAdd) : ℚ_[p]))) :=
      funext fun _ ↦ by
        simp [e, witnessMmat, witnessUpperE, PadicInt.coe_mul, PadicInt.coe_sub, Fin.isValue]
    rw [heq]; exact hχL.mul (continuous_const.mul (hqBrL.sub hqBrLn))
  · have heq : (fun g ↦ ((witnessMmat p m ℓ hp2 hm g 1 0 : ℤ_[p]) : ℚ_[p])) =
        fun g ↦ ((p : ℚ_[p]) ^ (2 * m)) *
          ((witnessInv2 p hp2 : ℚ_[p]) * ((witnessQBr p m hm (e g).left.toAdd : ℚ_[p]) -
            (witnessQBr p m hm (-(e g).left.toAdd) : ℚ_[p]))) :=
      funext fun _ ↦ by
        simp [e, witnessMmat, witnessLowerE, witnessUpperE, PadicInt.coe_mul, PadicInt.coe_sub,
          PadicInt.coe_pow, PadicInt.coe_natCast, Fin.isValue]
    rw [heq]; exact continuous_const.mul (continuous_const.mul (hqBrL.sub hqBrLn))
  · have heq : (fun g ↦ ((witnessMmat p m ℓ hp2 hm g 1 1 : ℤ_[p]) : ℚ_[p])) =
        fun g ↦ ((legendreUnit p ℓ (e g).right : ℤ_[p]) : ℚ_[p]) *
          ((witnessInv2 p hp2 : ℚ_[p]) *
            (((witnessEps p m hm (e g).left.toAdd : ℤ_[p]) : ℚ_[p]) +
              ((witnessEps p m hm (-(e g).left.toAdd) : ℤ_[p]) : ℚ_[p]))) :=
      funext fun _ ↦ by
        simp [e, witnessMmat, witnessDiagE, PadicInt.coe_mul, PadicInt.coe_add, Fin.isValue]
    rw [heq]; exact hχL.mul (continuous_const.mul (hεL.add hεLn))

private lemma witnessRhoQ_isIrreducible {p m ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (hℓ2 : ℓ ≠ 2) :
    (ofMatrixGL (witnessRhoQ p m ℓ hp2 hm)).IsIrreducible := by
  have hR_irr := witnessR_isIrreducible (m := m) (ℓ := ℓ) hp2 hm hℓ2
  have heq : (ofMatrixGL (witnessR p m ℓ hm)).Equiv
      (ofMatrixGL (witnessRhoQ p m ℓ hp2 hm)) := by
    refine
      { toLinearEquiv :=
          { toFun := fun v ↦ witnessCmat p m *ᵥ v
            invFun := fun v ↦ witnessCinv p m *ᵥ v
            left_inv := fun v ↦ by
              dsimp only; rw [Matrix.mulVec_mulVec, witnessCinv_mul, Matrix.one_mulVec]
            right_inv := fun v ↦ by
              dsimp only; rw [Matrix.mulVec_mulVec, witnessC_mul_inv, Matrix.one_mulVec]
            map_add' := Matrix.mulVec_add _
            map_smul' := Matrix.mulVec_smul _ }
        isIntertwining' := fun g ↦ by
          apply LinearMap.ext; intro v
          change witnessCmat p m *ᵥ (witnessRmat p m ℓ hm g *ᵥ v) =
            ((witnessMmat p m ℓ hp2 hm g).map (PadicInt.Coe.ringHom (p := p))) *ᵥ
              (witnessCmat p m *ᵥ v)
          rw [witnessMmat_conj]
          calc witnessCmat p m *ᵥ (witnessRmat p m ℓ hm g *ᵥ v)
              = (witnessCmat p m * witnessRmat p m ℓ hm g) *ᵥ v := Matrix.mulVec_mulVec _ _ _
            _ = (witnessCmat p m * witnessRmat p m ℓ hm g *
                  (witnessCinv p m * witnessCmat p m)) *ᵥ v := by
                rw [witnessCinv_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec] }
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at hR_irr ⊢
  let eMod :
      (ofMatrixGL (witnessRhoQ p m ℓ hp2 hm)).asModule
        ≃ₗ[ℚ_[p][PadicLegendreSemidirect p ℓ]]
        (ofMatrixGL (witnessR p m ℓ hm)).asModule :=
    { toFun x := (ofMatrixGL (witnessR p m ℓ hm)).asModuleEquiv.symm
        (heq.symm ((ofMatrixGL (witnessRhoQ p m ℓ hp2 hm)).asModuleEquiv x))
      invFun y := (ofMatrixGL (witnessRhoQ p m ℓ hp2 hm)).asModuleEquiv.symm
        (heq ((ofMatrixGL (witnessR p m ℓ hm)).asModuleEquiv y))
      left_inv x := by simp
      right_inv y := by simp
      map_add' x y := by simp
      map_smul' r x := by
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r₁ r₂ h₁ h₂ => simp only [add_smul, map_add, h₁, h₂]
        | single g c =>
          simp only [RingHom.id_apply]
          apply (ofMatrixGL (witnessR p m ℓ hm)).asModuleEquiv.injective
          rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul,
            Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
            LinearMap.smul_apply, LinearEquiv.apply_symm_apply]
          congr 1
          exact LinearMap.congr_fun (heq.symm.toIntertwiningMap.isIntertwining' g) _ }
  exact IsSimpleModule.congr eMod

private noncomputable def witnessB (p : ℕ) [Fact p.Prime] : Submodule ℤ_[p] ℚ_[p] :=
  LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])

private noncomputable def witnessC (p m : ℕ) [Fact p.Prime] : Submodule ℤ_[p] ℚ_[p] :=
  Submodule.span ℤ_[p] {((p : ℚ_[p]) ^ (2 * m))}

private lemma witnessBC (p m : ℕ) [Fact p.Prime] :
    ∀ b ∈ witnessB p, ∀ c ∈ witnessC p m, b * c ∈ Set.range (algebraMap ℤ_[p] ℚ_[p]) := by
  rintro _ ⟨rb, rfl⟩ c hc
  rw [witnessC, Submodule.mem_span_singleton] at hc
  obtain ⟨rc, rfl⟩ := hc
  refine ⟨rb * (rc * (p : ℤ_[p]) ^ (2 * m)), ?_⟩
  simp only [Algebra.linearMap_apply, PadicInt.algebraMap_apply, PadicInt.coe_mul,
    PadicInt.coe_pow, PadicInt.coe_natCast, Algebra.smul_def]

private noncomputable def witnessMkGMA (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (g : PadicLegendreSemidirect p ℓ) :
    blockGMA (Fin 1) (Fin 1) (witnessB p) (witnessC p m) (witnessBC p m) :=
  let e := padicLegendreSemidirectMulEquiv p ℓ
  let x := (e g).left.toAdd
  let h := (e g).right
  blockGMAMk (hBC := witnessBC p m)
    (Matrix.of fun _ _ ↦ witnessDiagE p m hp2 hm x)
    (Matrix.of fun _ _ ↦
      ⟨algebraMap ℤ_[p] ℚ_[p] ((legendreUnit p ℓ h : ℤ_[p]) * witnessUpperE p m hp2 hm x),
        ⟨(legendreUnit p ℓ h : ℤ_[p]) * witnessUpperE p m hp2 hm x, rfl⟩⟩)
    (Matrix.of fun _ _ ↦ ⟨(witnessUpperE p m hp2 hm x) • ((p : ℚ_[p]) ^ (2 * m)),
      Submodule.smul_mem (witnessC p m) _ (Submodule.subset_span (Set.mem_singleton _))⟩)
    (Matrix.of fun _ _ ↦ (legendreUnit p ℓ h : ℤ_[p]) * witnessDiagE p m hp2 hm x)

private lemma witnessMkGMA_coe (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (g : PadicLegendreSemidirect p ℓ) (i j : Fin 1 ⊕ Fin 1) :
    (witnessMkGMA p m ℓ hp2 hm g).1 i j =
      (witnessRhoQ p m ℓ hp2 hm g : Matrix (Fin 2) (Fin 2) ℚ_[p])
        (finSumFinEquiv i) (finSumFinEquiv j) := by
  have hL0 : finSumFinEquiv (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) = (0 : Fin 2) := by decide
  have hR0 : finSumFinEquiv (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) = (1 : Fin 2) := by decide
  dsimp only [witnessMkGMA]; rw [coe_blockGMAMk]
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> dsimp only
  · simp [hL0, Matrix.fromBlocks_apply₁₁, witnessRhoQ, witnessRhoZ, witnessMmat,
      PadicInt.algebraMap_apply, PadicInt.Coe.ringHom_apply, Fin.isValue]
  · simp [hL0, hR0, Matrix.fromBlocks_apply₁₂, witnessRhoQ, witnessRhoZ, witnessMmat,
      PadicInt.algebraMap_apply, PadicInt.Coe.ringHom_apply, Fin.isValue]
  · simp [hL0, hR0, Matrix.fromBlocks_apply₂₁, witnessRhoQ, witnessRhoZ, witnessMmat,
      witnessLowerE, Algebra.smul_def, PadicInt.algebraMap_apply, PadicInt.Coe.ringHom_apply,
      PadicInt.coe_mul, Fin.isValue]
    ring
  · simp [hR0, Matrix.fromBlocks_apply₂₂, witnessRhoQ, witnessRhoZ, witnessMmat,
      PadicInt.algebraMap_apply, PadicInt.Coe.ringHom_apply, Fin.isValue]

private lemma witnessMkGMA_one (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) : witnessMkGMA p m ℓ hp2 hm 1 = 1 :=
  Subtype.ext <| Matrix.ext fun i j ↦ by
    rw [witnessMkGMA_coe, map_one, Units.val_one, OneMemClass.coe_one, Matrix.one_apply,
      Matrix.one_apply]
    simp [Equiv.apply_eq_iff_eq finSumFinEquiv]

private lemma witnessMkGMA_mul (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (g₁ g₂ : PadicLegendreSemidirect p ℓ) :
    witnessMkGMA p m ℓ hp2 hm (g₁ * g₂) =
      witnessMkGMA p m ℓ hp2 hm g₁ * witnessMkGMA p m ℓ hp2 hm g₂ :=
  Subtype.ext <| Matrix.ext fun i j ↦ by
    have hL0 : finSumFinEquiv (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) = (0 : Fin 2) := by decide
    have hR0 : finSumFinEquiv (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) = (1 : Fin 2) := by decide
    rw [witnessMkGMA_coe, map_mul, Units.val_mul, Matrix.mul_apply, Subalgebra.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [witnessMkGMA_coe, hL0, hR0]

private noncomputable def witnessRho (p m ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) :
    PadicLegendreSemidirect p ℓ →*
      (blockGMA (Fin 1) (Fin 1) (witnessB p) (witnessC p m) (witnessBC p m))ˣ where
  toFun g :=
    { val := witnessMkGMA p m ℓ hp2 hm g
      inv := witnessMkGMA p m ℓ hp2 hm g⁻¹
      val_inv := by rw [← witnessMkGMA_mul, mul_inv_cancel, witnessMkGMA_one]
      inv_val := by rw [← witnessMkGMA_mul, inv_mul_cancel, witnessMkGMA_one] }
  map_one' := Units.ext (witnessMkGMA_one p m ℓ hp2 hm)
  map_mul' g₁ g₂ := Units.ext (witnessMkGMA_mul p m ℓ hp2 hm g₁ g₂)

private lemma witness_surj {p m ℓ : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    Function.Surjective (MonoidAlgebra.lift ℤ_[p]
      (blockGMA (Fin 1) (Fin 1) (witnessB p) (witnessC p m) (witnessBC p m))
      (PadicLegendreSemidirect p ℓ)
      ((Units.coeHom _).comp (witnessRho p m ℓ hp2 hm))) := by
  let e := padicLegendreSemidirectMulEquiv p ℓ
  obtain ⟨h₀, hh₀⟩ := exists_legendreSym_eq_neg_one hℓ2
  let inv2 := witnessInv2 p hp2
  have h2inv : (2 : ℤ_[p]) * inv2 = 1 := two_mul_witnessInv2 p hp2
  have hinv2 : inv2 * (2 : ℤ_[p]) = 1 := witnessInv2_mul_two p hp2
  let φ := MonoidAlgebra.lift ℤ_[p]
    (blockGMA (Fin 1) (Fin 1) (witnessB p) (witnessC p m) (witnessBC p m))
    (PadicLegendreSemidirect p ℓ) ((Units.coeHom _).comp (witnessRho p m ℓ hp2 hm))
  let g1 : PadicLegendreSemidirect p ℓ := e.symm ⟨1, 1⟩
  let g0 : PadicLegendreSemidirect p ℓ := e.symm ⟨1, h₀⟩
  let gx : PadicLegendreSemidirect p ℓ := e.symm ⟨Multiplicative.ofAdd 1, 1⟩
  have hdiagE0 : witnessDiagE p m hp2 hm 0 = 1 := witnessDiagE_zero p m hp2 hm
  have hupperE0 : witnessUpperE p m hp2 hm 0 = 0 := witnessUpperE_zero p m hp2 hm
  have hinv2_coe : (inv2 : ℚ_[p]) * (1 + 1) = 1 := by
    rw [← PadicInt.coe_one, ← PadicInt.coe_add, ← PadicInt.coe_mul, ← two_mul 1, mul_one,
      hinv2, PadicInt.coe_one]
  have hinv2_sub : (inv2 : ℚ_[p]) * (1 - -1) = 1 := by
    rw [sub_neg_eq_add]; exact hinv2_coe
  let e11A : MonoidAlgebra ℤ_[p] (PadicLegendreSemidirect p ℓ) :=
    inv2 • (MonoidAlgebra.single g1 1 + MonoidAlgebra.single g0 1)
  let e22A : MonoidAlgebra ℤ_[p] (PadicLegendreSemidirect p ℓ) :=
    inv2 • (MonoidAlgebra.single g1 1 - MonoidAlgebra.single g0 1)
  have hg1L : (padicLegendreSemidirectMulEquiv p ℓ g1).left.toAdd = 0 := by simp [g1, e]
  have hg1R : (padicLegendreSemidirectMulEquiv p ℓ g1).right = 1 := by simp [g1, e]
  have hg0L : (padicLegendreSemidirectMulEquiv p ℓ g0).left.toAdd = 0 := by simp [g0, e]
  have hg0R : (padicLegendreSemidirectMulEquiv p ℓ g0).right = h₀ := by simp [g0, e]
  have hχ1 : (legendreUnit p ℓ 1 : ℤ_[p]) = 1 := by simp
  have hχh0 : (legendreUnit p ℓ h₀ : ℤ_[p]) = -1 := by rw [coe_legendreUnit, hh₀]; simp
  have he11 : φ e11A = blockGMAMk (hBC := witnessBC p m) 1 0 0 0 := by
    apply Subtype.ext
    rw [show (φ e11A : blockGMA _ _ _ _ _) =
        inv2 • (witnessMkGMA p m ℓ hp2 hm g1 + witnessMkGMA p m ℓ hp2 hm g0) from by
      simp [φ, e11A, witnessRho]]
    rw [SetLike.val_smul, Subalgebra.coe_add, coe_blockGMAMk]
    dsimp only [witnessMkGMA]; rw [coe_blockGMAMk, coe_blockGMAMk]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply]
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      dsimp only <;> simp only [Fin.zero_eta]
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.one_apply_eq]
      rw [hg1L, hg0L, hdiagE0, map_one, Algebra.smul_def, PadicInt.algebraMap_apply]
      exact hinv2_coe
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply, ZeroMemClass.coe_zero]
      simp only [hg1L, hg0L, hupperE0, mul_zero, map_zero, add_zero, smul_zero]
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₁]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply, ZeroMemClass.coe_zero]
      simp only [hg1L, hg0L, hupperE0, zero_smul, add_zero, smul_zero]
    · rw [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
      simp only [hg1L, hg1R, hg0L, hg0R, hdiagE0, hχh0, mul_one, map_one, Units.val_one,
        map_neg, add_neg_cancel, smul_zero, map_zero]
  have he22 : φ e22A = blockGMAMk (hBC := witnessBC p m) 0 0 0 1 := by
    apply Subtype.ext
    rw [show (φ e22A : blockGMA _ _ _ _ _) =
        inv2 • (witnessMkGMA p m ℓ hp2 hm g1 - witnessMkGMA p m ℓ hp2 hm g0) from by
      simp [φ, e22A, witnessRho]]
    rw [SetLike.val_smul, Subalgebra.coe_sub, coe_blockGMAMk]
    dsimp only [witnessMkGMA]; rw [coe_blockGMAMk, coe_blockGMAMk]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply]
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      dsimp only <;> simp only [Fin.zero_eta]
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
      rw [hg1L, hg0L, sub_self, smul_zero, map_zero]
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply, ZeroMemClass.coe_zero]
      simp only [hg1L, hg0L, hupperE0, mul_zero, map_zero, sub_self, smul_zero]
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₁]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply, ZeroMemClass.coe_zero]
      simp only [hg1L, hg0L, hupperE0, zero_smul, sub_self, smul_zero]
    · rw [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.one_apply_eq]
      simp only [hg1L, hg1R, hg0L, hg0R, hdiagE0, hχh0, mul_one, map_one, Units.val_one,
        map_neg, Algebra.smul_def, PadicInt.algebraMap_apply]
      exact hinv2_sub
  have hupper1_unit : IsUnit (witnessUpperE p m hp2 hm 1) := by
    have h1 : (p : ℤ_[p]) ^ m * (witnessU p m * witnessUpperE p m hp2 hm 1) =
        (p : ℤ_[p]) ^ m * (1 + inv2 * (p : ℤ_[p]) ^ m) := by
      calc (p : ℤ_[p]) ^ m * (witnessU p m * witnessUpperE p m hp2 hm 1)
          = witnessU p m * ((p : ℤ_[p]) ^ m * witnessUpperE p m hp2 hm 1) := by ring
        _ = witnessU p m * (inv2 * ((witnessEps p m hm 1 : ℤ_[p]) -
              (witnessEps p m hm (-1) : ℤ_[p]))) := by rw [witness_hpm_upper]
        _ = inv2 * (witnessU p m * (witnessU p m - (witnessEps p m hm (-1) : ℤ_[p]))) := by
            rw [witnessEps_one]; ring
        _ = inv2 * (witnessU p m ^ 2 - 1) := by
            have hmul1 : witnessU p m * (witnessEps p m hm (-1) : ℤ_[p]) = 1 := by
              rw [← witnessEps_one p m hm, witnessEps_neg, ← Units.val_mul, mul_inv_cancel,
                Units.val_one]
            rw [mul_sub, ← sq, hmul1]
        _ = inv2 * ((p : ℤ_[p]) ^ m * (2 + (p : ℤ_[p]) ^ m)) := by dsimp [witnessU]; ring
        _ = (p : ℤ_[p]) ^ m * (inv2 * 2 + inv2 * (p : ℤ_[p]) ^ m) := by ring
        _ = (p : ℤ_[p]) ^ m * (1 + inv2 * (p : ℤ_[p]) ^ m) := by rw [hinv2]
    have hpm0 : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have heq := mul_left_cancel₀ hpm0 h1
    have h1u : IsUnit (1 + inv2 * (p : ℤ_[p]) ^ m) := PadicInt.isUnit_one_add_of_dvd (by
      refine ⟨inv2 * (p : ℤ_[p]) ^ (m - 1), ?_⟩
      calc inv2 * (p : ℤ_[p]) ^ m = inv2 * ((p : ℤ_[p]) ^ (m - 1) * (p : ℤ_[p])) := by
            rw [← pow_succ, Nat.sub_add_cancel hm]
        _ = (p : ℤ_[p]) * (inv2 * (p : ℤ_[p]) ^ (m - 1)) := by ring)
    rw [← heq] at h1u
    exact isUnit_of_mul_isUnit_right h1u
  obtain ⟨uInv, huInv⟩ := hupper1_unit
  let invUp1 : ℤ_[p] := (uInv⁻¹ : ℤ_[p]ˣ)
  have hinvUp1 : invUp1 * witnessUpperE p m hp2 hm 1 = 1 := by rw [← huInv]; exact uInv.inv_mul
  have hinvUp1Q : algebraMap ℤ_[p] ℚ_[p] invUp1 *
      algebraMap ℤ_[p] ℚ_[p] (witnessUpperE p m hp2 hm 1) = 1 := by
    rw [← map_mul, hinvUp1, map_one]
  let e12A : MonoidAlgebra ℤ_[p] (PadicLegendreSemidirect p ℓ) :=
    invUp1 • (e11A * MonoidAlgebra.single gx 1 * e22A)
  let e21A : MonoidAlgebra ℤ_[p] (PadicLegendreSemidirect p ℓ) :=
    invUp1 • (e22A * MonoidAlgebra.single gx 1 * e11A)
  have hgxL : (padicLegendreSemidirectMulEquiv p ℓ gx).left.toAdd = 1 := by simp [gx, e]
  have hgxR : (padicLegendreSemidirectMulEquiv p ℓ gx).right = 1 := by simp [gx, e]
  have hφ_gx : φ (MonoidAlgebra.single gx 1) = witnessMkGMA p m ℓ hp2 hm gx := by
    simp [φ, witnessRho]
  have he12 : φ e12A = blockGMAMk (hBC := witnessBC p m) 0
      (Matrix.of fun _ _ ↦ ⟨1, ⟨1, by simp⟩⟩) 0 0 := by
    apply Subtype.ext
    have hφ12 : φ e12A = invUp1 • (blockGMAMk (hBC := witnessBC p m) 1 0 0 0 *
        witnessMkGMA p m ℓ hp2 hm gx * blockGMAMk (hBC := witnessBC p m) 0 0 0 1) := by
      dsimp only [e12A]; rw [map_smul, map_mul, map_mul, he11, he22, hφ_gx]
    rw [hφ12, SetLike.val_smul, Subalgebra.coe_mul, Subalgebra.coe_mul, coe_blockGMAMk]
    dsimp only [witnessMkGMA]; rw [coe_blockGMAMk, coe_blockGMAMk, coe_blockGMAMk]
    ext i j; simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      dsimp only <;> simp only [Fin.zero_eta]
    · simp
    · simp only [Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.of_apply,
        Matrix.one_apply_eq, Matrix.zero_apply, ZeroMemClass.coe_zero, zero_mul, mul_zero,
        add_zero, zero_add, Algebra.smul_def]
      rw [hgxL, hgxR, hχ1, one_mul, map_one, one_mul, mul_one]; exact hinvUp1Q
    · simp
    · simp
  have he21 : φ e21A = blockGMAMk (hBC := witnessBC p m) 0 0
      (Matrix.of fun _ _ ↦ ⟨(p : ℚ_[p]) ^ (2 * m),
        Submodule.subset_span (Set.mem_singleton _)⟩) 0 := by
    apply Subtype.ext
    have hφ21 : φ e21A = invUp1 • (blockGMAMk (hBC := witnessBC p m) 0 0 0 1 *
        witnessMkGMA p m ℓ hp2 hm gx * blockGMAMk (hBC := witnessBC p m) 1 0 0 0) := by
      dsimp only [e21A]; rw [map_smul, map_mul, map_mul, he11, he22, hφ_gx]
    rw [hφ21, SetLike.val_smul, Subalgebra.coe_mul, Subalgebra.coe_mul, coe_blockGMAMk]
    dsimp only [witnessMkGMA]; rw [coe_blockGMAMk, coe_blockGMAMk, coe_blockGMAMk]
    ext i j; simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      dsimp only <;> simp only [Fin.zero_eta]
    · simp
    · simp
    · simp only [Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.of_apply,
        Matrix.one_apply_eq, Matrix.zero_apply, ZeroMemClass.coe_zero, zero_mul, mul_zero,
        add_zero, zero_add, Algebra.smul_def]
      rw [hgxL, map_one, one_mul, mul_one, ← mul_assoc, hinvUp1Q, one_mul]
    · simp
  intro y
  let a := blockGMADiagLeft y 0 0
  let d := blockGMADiagRight y 0 0
  obtain ⟨rb, hrb⟩ := (blockGMAUpperRight y 0 0).2
  have hrc_mem := (blockGMALowerLeft y 0 0).2
  change _ ∈ Submodule.span ℤ_[p] {((p : ℚ_[p]) ^ (2 * m))} at hrc_mem
  rw [Submodule.mem_span_singleton] at hrc_mem
  obtain ⟨rc, hrc⟩ := hrc_mem
  refine ⟨a • e11A + rb • e12A + rc • e21A + d • e22A, ?_⟩
  have hsum : φ (a • e11A + rb • e12A + rc • e21A + d • e22A) =
      a • φ e11A + rb • φ e12A + rc • φ e21A + d • φ e22A := by
    rw [map_add, map_add, map_add, map_smul φ a e11A, map_smul φ rb e12A,
      map_smul φ rc e21A, map_smul φ d e22A]
  apply Subtype.ext
  rw [hsum, he11, he12, he21, he22, Subalgebra.coe_add, Subalgebra.coe_add, Subalgebra.coe_add,
    SetLike.val_smul, SetLike.val_smul, SetLike.val_smul, SetLike.val_smul,
    coe_blockGMAMk, coe_blockGMAMk, coe_blockGMAMk, coe_blockGMAMk]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply]
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    dsimp only <;> simp only [Fin.zero_eta]
  · dsimp only [a]; simp [Matrix.fromBlocks_apply₁₁, Algebra.smul_def, PadicInt.algebraMap_apply]
  · suffices ((rb : ℤ_[p]) • (1 : ℚ_[p])) = y.1 (Sum.inl 0) (Sum.inr 0) by
      simpa [Matrix.fromBlocks_apply₁₂] using this
    rw [Algebra.smul_def, mul_one, ← Algebra.linearMap_apply, hrb, coe_blockGMAUpperRight]
  · suffices ((rc : ℤ_[p]) • ((p : ℚ_[p]) ^ (2 * m))) = y.1 (Sum.inr 0) (Sum.inl 0) by
      simpa [Matrix.fromBlocks_apply₂₁] using this
    rw [hrc, coe_blockGMALowerLeft]
  · dsimp only [d]; simp [Matrix.fromBlocks_apply₂₂, Algebra.smul_def, PadicInt.algebraMap_apply]

private lemma witness_red_le_I (p m : ℕ) [Fact p.Prime] :
    reducibilityIdeal (witnessB p) (witnessC p m) ≤ maximalIdeal ℤ_[p] ^ m := by
  intro r hr
  rw [mem_reducibilityIdeal_iff] at hr
  have hBC_le : witnessB p * witnessC p m ≤ witnessC p m :=
    Submodule.mul_le.mpr fun b ⟨rb, hrb⟩ c hc ↦ by
      rw [← hrb, Algebra.linearMap_apply, ← Algebra.smul_def]
      exact (witnessC p m).smul_mem rb hc
  have hrC := hBC_le hr
  change _ ∈ Submodule.span ℤ_[p] {((p : ℚ_[p]) ^ (2 * m))} at hrC
  rw [Submodule.mem_span_singleton] at hrC
  obtain ⟨s, hs⟩ := hrC
  have hrs : r = s * (p : ℤ_[p]) ^ (2 * m) := IsFractionRing.injective ℤ_[p] ℚ_[p] (by
    rw [← hs, Algebra.smul_def, PadicInt.algebraMap_apply, PadicInt.algebraMap_apply,
      PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast])
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton, hrs]
  exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ_[p]) (by omega : m ≤ 2 * m)) s

private noncomputable def witnessRho1 (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] :
    PadicLegendreSemidirect p ℓ →* Matrix.GeneralLinearGroup (Fin 1) ℤ_[p] := 1

private noncomputable def witnessRho2 (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] :
    PadicLegendreSemidirect p ℓ →* Matrix.GeneralLinearGroup (Fin 1) ℤ_[p] :=
  let e := padicLegendreSemidirectMulEquiv p ℓ
  { toFun g :=
      { val := Matrix.of fun _ _ ↦ (legendreUnit p ℓ (e g).right : ℤ_[p])
        inv := Matrix.of fun _ _ ↦ (legendreUnit p ℓ (e g).right : ℤ_[p])
        val_inv := by
          ext a b; fin_cases a; fin_cases b; dsimp only; simp only [Fin.zero_eta]
          simp [Matrix.mul_apply, legendreUnit_sq]
        inv_val := by
          ext a b; fin_cases a; fin_cases b; dsimp only; simp only [Fin.zero_eta]
          simp [Matrix.mul_apply, legendreUnit_sq] }
    map_one' := Units.ext <| Matrix.ext fun a b ↦ by
      fin_cases a; fin_cases b; dsimp only; simp only [Fin.zero_eta]; simp
    map_mul' g₁ g₂ := Units.ext <| Matrix.ext fun a b ↦ by
      fin_cases a; fin_cases b; dsimp only; simp only [Fin.zero_eta]
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
      simp only [Matrix.of_apply]
      rw [← Units.val_mul, ← map_mul, ← SemidirectProduct.mul_right, ← map_mul] }

private lemma witness_cohom {p m ℓ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    let I := maximalIdeal ℤ_[p] ^ m; let hI := witness_red_le_I p m
    let π := AlgHom.id ℤ_[p] (ℤ_[p] ⧸ I)
    let ρ := witnessRho p m ℓ hp2 hm
    let ρ₁ := witnessRho1 p ℓ; let ρ₂ := witnessRho2 p ℓ
    (∀ (g : PadicLegendreSemidirect p ℓ) (a b : Fin 1),
      π (blockGMADiagLeftMod (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI (ρ g).1 a b) =
        (dvrModRep m ρ₁ g : Matrix (Fin 1) (Fin 1) (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m)) a b) ∧
    (∀ (g : PadicLegendreSemidirect p ℓ) (a b : Fin 1),
      π (blockGMADiagRightMod (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI (ρ g).1 a b) =
        (dvrModRep m ρ₂ g : Matrix (Fin 1) (Fin 1) (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m)) a b) ∧
    (∃ f₁ : ZMod (p ^ m) →+ NumberTheory.FirstCohomology (PadicLegendreSemidirect p ℓ)
        (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])),
      Function.Injective f₁) ∧
    (∀ [TopologicalSpace (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))]
      [DiscreteTopology (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))],
      ContinuousSMul (PadicLegendreSemidirect p ℓ)
        (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])) ∧
      (∀ [ContinuousSMul (PadicLegendreSemidirect p ℓ)
          (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))],
        (∃ f₂ : ZMod (p ^ m) →+ TauCeti.ContCohomology.H1 (PadicLegendreSemidirect p ℓ)
            (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])),
          Function.Injective f₂) ∧
        (∃ f₃ : ZMod (p ^ m) →+ continuousCohomology 1
            (TauCeti.ofDiscreteModule ℤ (PadicLegendreSemidirect p ℓ)
              (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))),
          Function.Injective f₃))) := by
  intro I hI π ρ ρ₁ ρ₂
  let B := witnessB p; let C := witnessC p m; let hBC := witnessBC p m
  let e := padicLegendreSemidirectMulEquiv p ℓ
  have hcontL : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦ (e g).left) :=
    (padicLegendreSemidirectHomeoProd p ℓ).continuous.fst
  have hcontR : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦ (e g).right) :=
    (padicLegendreSemidirectHomeoProd p ℓ).continuous.snd
  obtain ⟨h₀, hh₀⟩ := exists_legendreSym_eq_neg_one hℓ2
  let χ := legendreUnit p ℓ
  let eB : ℤ_[p] ≃ₗ[ℤ_[p]] B :=
    LinearEquiv.ofInjective (Algebra.linearMap ℤ_[p] ℚ_[p]) (IsFractionRing.injective ℤ_[p] ℚ_[p])
  have _ : Module.Finite ℤ_[p] B := Module.Finite.equiv eB
  have _ : FaithfulSMul ℤ_[p] B := ⟨fun {a b} hab ↦ eB.injective (by
    have := congrArg (fun x : B ↦ eB.symm x) (hab (eB 1))
    simpa [map_smul] using this)⟩
  have hdiag₁ : ∀ (g : PadicLegendreSemidirect p ℓ) (a b : Fin 1),
      π (blockGMADiagLeftMod (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI (ρ g).1 a b) =
        (dvrModRep m ρ₁ g : Matrix (Fin 1) (Fin 1) (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m)) a b := by
    intro g a b; fin_cases a; fin_cases b; dsimp only; simp only [Fin.zero_eta]
    rw [AlgHom.id_apply, blockGMADiagLeftMod_apply]
    change Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m)
        (blockGMADiagLeft (witnessMkGMA p m ℓ hp2 hm g) 0 0) = 1
    rw [witnessMkGMA, blockGMADiagLeft_blockGMAMk (IsFractionRing.injective ℤ_[p] ℚ_[p]),
      Matrix.of_apply]
    exact witnessDiagE_mod p m hp2 hm _
  have hdiag₂ : ∀ (g : PadicLegendreSemidirect p ℓ) (a b : Fin 1),
      π (blockGMADiagRightMod (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI (ρ g).1 a b) =
        (dvrModRep m ρ₂ g : Matrix (Fin 1) (Fin 1) (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m)) a b := by
    intro g a b; fin_cases a; fin_cases b; dsimp only; simp only [Fin.zero_eta]
    rw [AlgHom.id_apply, blockGMADiagRightMod_apply]
    change Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m)
        (blockGMADiagRight (witnessMkGMA p m ℓ hp2 hm g) 0 0) =
      Ideal.Quotient.mk _ (χ (e g).right : ℤ_[p])
    rw [witnessMkGMA, blockGMADiagRight_blockGMAMk (IsFractionRing.injective ℤ_[p] ℚ_[p]),
      Matrix.of_apply, map_mul, witnessDiagE_mod, mul_one]
  let ρbar₁ : PadicLegendreSemidirect p ℓ →*
      Matrix.GeneralLinearGroup (Fin 1) (ResidueField ℤ_[p]) :=
    (Matrix.GeneralLinearGroup.map (residue ℤ_[p])).comp ρ₁
  let ρbar₂ : PadicLegendreSemidirect p ℓ →*
      Matrix.GeneralLinearGroup (Fin 1) (ResidueField ℤ_[p]) :=
    (Matrix.GeneralLinearGroup.map (residue ℤ_[p])).comp ρ₂
  have hcompat₁ : ∀ (g : PadicLegendreSemidirect p ℓ) (a b : Fin 1),
      (ρbar₁ g : Matrix (Fin 1) (Fin 1) (ResidueField ℤ_[p])) a b =
        residue ℤ_[p] ((ρ₁ g : Matrix (Fin 1) (Fin 1) ℤ_[p]) a b) := fun _ _ _ ↦ rfl
  have hcompat₂ : ∀ (g : PadicLegendreSemidirect p ℓ) (a b : Fin 1),
      (ρbar₂ g : Matrix (Fin 1) (Fin 1) (ResidueField ℤ_[p])) a b =
        residue ℤ_[p] ((ρ₂ g : Matrix (Fin 1) (Fin 1) ℤ_[p]) a b) := fun _ _ _ ↦ rfl
  have hirrFin1 : ∀ σ : PadicLegendreSemidirect p ℓ →*
      Matrix.GeneralLinearGroup (Fin 1) (ResidueField ℤ_[p]),
      (ofMatrixGL σ).IsIrreducible := fun σ ↦ by
    have hnt : Nontrivial (Subrepresentation (ofMatrixGL σ)) :=
      ⟨⟨⊥, ⊤, fun h ↦ one_ne_zero (by
        have hv : (fun _ : Fin 1 ↦ (1 : ResidueField ℤ_[p])) ∈
            (⊥ : Subrepresentation (ofMatrixGL σ)) := by rw [h]; trivial
        exact congrFun ((Submodule.mem_bot _).mp hv) 0)⟩⟩
    refine IsSimpleOrder.mk fun S ↦ ?_
    by_cases hS : S = ⊥
    · exact Or.inl hS
    · right; refine eq_top_iff.mpr fun w _ ↦ ?_
      have hne : ∃ v : Fin 1 → ResidueField ℤ_[p], v ∈ S ∧ v ≠ 0 := by
        by_contra hnone; apply hS; refine eq_bot_iff.mpr fun v hv ↦ ?_
        by_contra hv0; exact hnone ⟨v, hv, hv0⟩
      obtain ⟨v, hvS, hv0⟩ := hne
      have hv00 : v 0 ≠ 0 := fun h0 ↦ hv0 (funext fun r ↦ by fin_cases r; exact h0)
      have hw : (w 0 * (v 0)⁻¹) • v = w := funext fun r ↦ by
        fin_cases r; simp [mul_assoc, inv_mul_cancel₀ hv00]
      exact hw ▸ S.toSubmodule.smul_mem _ hvS
  have hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible := hirrFin1 ρbar₁
  have hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible := hirrFin1 ρbar₂
  have hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁)) := by
    refine ⟨fun eqv ↦ ?_⟩
    let v : Fin 1 → ResidueField ℤ_[p] := fun _ ↦ 1
    have h0 : eqv v 0 ≠ 0 := fun hz ↦ one_ne_zero (congrFun (eqv.injective
      ((funext fun r ↦ by fin_cases r; exact hz : eqv v = 0).trans (map_zero eqv).symm)) 0)
    let gh0 : PadicLegendreSemidirect p ℓ := e.symm ⟨1, h₀⟩
    have hint := congrFun (LinearMap.congr_fun (eqv.toIntertwiningMap.isIntertwining' gh0) v) 0
    simp only [LinearMap.comp_apply] at hint
    have hχh0 : (χ (e gh0).right : ℤ_[p]) = -1 := by
      have hR : (e gh0).right = h₀ := by simp [gh0, e]
      rw [hR, coe_legendreUnit, hh₀]; simp
    have hL : (ofMatrixGL ρbar₂ gh0) v =
        (-1 : ResidueField ℤ_[p]) • v := funext fun r ↦ by
      fin_cases r; dsimp only; simp only [Fin.zero_eta]
      rw [ofMatrixGL_apply_apply, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_one,
        Matrix.row_apply, hcompat₂]
      change residue ℤ_[p] (χ (e gh0).right : ℤ_[p]) * 1 = (-1 : ResidueField ℤ_[p]) * 1
      rw [hχh0]; simp
    have hR : (ofMatrixGL ρbar₁ gh0) (eqv v) 0 = eqv v 0 := by
      rw [ofMatrixGL_apply_apply, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_one,
        Matrix.row_apply, hcompat₁]
      change residue ℤ_[p] 1 * eqv v 0 = eqv v 0
      simp
    change eqv ((ofMatrixGL ρbar₂) gh0 v) 0 =
      ((ofMatrixGL ρbar₁) gh0) (eqv v) 0 at hint
    rw [hL, map_smul, Pi.smul_apply, hR] at hint
    have h2eq0 : (2 : ResidueField ℤ_[p]) * eqv v 0 = 0 := by
      rw [smul_eq_mul] at hint
      linear_combination -hint
    have h2u : (2 : ResidueField ℤ_[p]) ≠ 0 := by
      rw [← map_ofNat (residue ℤ_[p]) 2]
      exact ((PadicInt.isUnit_two hp2).map (residue ℤ_[p])).ne_zero
    exact h0 ((mul_eq_zero.mp h2eq0).resolve_left h2u)
  have hI_eq : maximalIdeal ℤ_[p] ^ m = Ideal.span {(p : ℤ_[p]) ^ m} := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
  let eZMod : ZMod (p ^ m) ≃+ (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m) :=
    (PadicInt.quotientSpanPowEquivZMod (p := p) m).toAddEquiv.symm.trans
      (Ideal.quotEquivOfEq hI_eq.symm).toAddEquiv
  let φ₀ : B →ₗ[ℤ_[p]] (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m) :=
    (Ideal.Quotient.mkₐ ℤ_[p] (maximalIdeal ℤ_[p] ^ m)).toLinearMap.comp eB.symm.toLinearMap
  have hφ₀ : Function.Surjective φ₀ :=
    Ideal.Quotient.mk_surjective.comp eB.symm.surjective
  have hsurj := witness_surj hp2 hm hℓ2
  obtain ⟨j1, hj1_inj, _⟩ := blockGMA_eisenstein_cyclic_lattice (K_O := ℚ_[p])
    (PadicInt.irreducible_p (p := p)) (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI π φ₀ hφ₀
    ρ hsurj ρ₁ ρ₂ hdiag₁ hdiag₂ hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  refine ⟨hdiag₁, hdiag₂,
    ⟨j1.toAddMonoidHom.comp eZMod.toAddMonoidHom, hj1_inj.comp eZMod.injective⟩, ?_⟩
  intro _ _
  have hcontSMul : ContinuousSMul (PadicLegendreSemidirect p ℓ)
      (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])) := by
    refine ⟨?_⟩
    let actDiv : (ZMod ℓ)ˣ × BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]) →
        BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]) := fun p_1 ↦
      BlockGMAAdjoint.ofMatrix (Matrix.of fun _ _ ↦ (χ p_1.1⁻¹ : ℤ_[p]) • p_1.2.toMatrix 0 0)
    have hact : (fun q : PadicLegendreSemidirect p ℓ ×
          BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]) ↦ q.1 • q.2) =
        fun q ↦ actDiv ((e q.1).right, q.2) := by
      funext ⟨g, X⟩; apply BlockGMAAdjoint.ext; ext a b
      rw [BlockGMAAdjoint.toMatrix_smul_group]
      simp only [matMulRight_apply, matMulLeft_apply, Fin.sum_univ_one]
      fin_cases a; fin_cases b; dsimp only; simp only [Fin.zero_eta]
      have hinv : (↑(ρ₂ g)⁻¹ : Matrix (Fin 1) (Fin 1) ℤ_[p]) 0 0 = (χ (e g).right⁻¹ : ℤ_[p]) := by
        rw [← map_inv ρ₂ g]; simp [ρ₂, witnessRho2, SemidirectProduct.inv_right]; rfl
      rw [hinv]
      simp [actDiv, ρ₁, witnessRho1]
    rw [hact]
    exact (continuous_of_discreteTopology (f := actDiv)).comp
      (Continuous.prodMk (hcontR.comp continuous_fst) continuous_snd)
  refine ⟨hcontSMul, ?_⟩
  intro _
  let Q := ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m
  let _ : TopologicalSpace (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) Q) := ⊥
  have _ : DiscreteTopology (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) Q) := ⟨rfl⟩
  have _ : ContinuousSMul (PadicLegendreSemidirect p ℓ)
      (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) Q) := by
    refine ⟨?_⟩
    let actQ : (ZMod ℓ)ˣ × BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) Q →
        BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) Q := fun p_1 ↦
      BlockGMAAdjoint.ofMatrix (Matrix.of fun _ _ ↦
        Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m) (χ p_1.1⁻¹ : ℤ_[p]) • p_1.2.toMatrix 0 0)
    have hact : (fun q : PadicLegendreSemidirect p ℓ ×
          BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) Q ↦ q.1 • q.2) =
        fun q ↦ actQ ((e q.1).right, q.2) := by
      funext ⟨g, X⟩; apply BlockGMAAdjoint.ext; ext a b
      rw [BlockGMAAdjoint.toMatrix_smul_group]
      simp only [matMulRight_apply, matMulLeft_apply, Fin.sum_univ_one]
      fin_cases a; fin_cases b; dsimp only; simp only [Fin.zero_eta]
      have hinv : (↑(dvrModRep m ρ₂ g)⁻¹ : Matrix (Fin 1) (Fin 1) Q) 0 0 =
          Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m) (χ (e g).right⁻¹ : ℤ_[p]) := by
        rw [← map_inv (dvrModRep m ρ₂) g]; simp [ρ₂, witnessRho2, SemidirectProduct.inv_right]; rfl
      have h1 : (↑(dvrModRep m ρ₁ g) : Matrix (Fin 1) (Fin 1) Q) 0 0 = 1 := by
        change ((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m))).comp
          (1 : PadicLegendreSemidirect p ℓ →* Matrix.GeneralLinearGroup (Fin 1) ℤ_[p]) g :
          Matrix (Fin 1) (Fin 1) Q) 0 0 = 1
        simp
      rw [hinv, h1]
      simp [actQ]
    rw [hact]
    exact (continuous_of_discreteTopology (f := actQ)).comp
      (Continuous.prodMk (hcontR.comp continuous_fst) continuous_snd)
  have hcont : let _ : Algebra ℤ_[p] Q := (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
      let hIQ : ∀ r ∈ I, algebraMap ℤ_[p] Q r = 0 := fun r hr ↦ by
        change π (Ideal.Quotient.mk I r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
      ∀ φ : B →ₗ[ℤ_[p]] Q,
        Continuous (fun g : PadicLegendreSemidirect p ℓ ↦
          (⟨(gmaCocycle (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ φ g).toMatrix⟩ :
            BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) Q)) := by
    intro _ hIQ φ
    let ψQ : ZMod (p ^ m) → Q := fun z ↦
      (Ideal.quotEquivOfEq hI_eq).symm ((PadicInt.quotientSpanPowEquivZMod (p := p) m).symm z)
    have hψQ : ∀ r : ℤ_[p], Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m) r =
        ψQ (PadicInt.toZModPow m r) := fun r ↦ by
      dsimp [ψQ]
      rw [← PadicInt.quotientSpanPowEquivZMod_mk m r, RingEquiv.symm_apply_apply]
      rfl
    let F : ZMod (p ^ m) × (ZMod ℓ)ˣ →
        BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) Q := fun pair ↦
      ⟨fun _ _ ↦ (Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m) (χ pair.2⁻¹ : ℤ_[p])) •
        ((Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m) (χ pair.2 : ℤ_[p]) * ψQ pair.1) •
          φ (eB 1))⟩
    have hfac : (fun g : PadicLegendreSemidirect p ℓ ↦
          (⟨(gmaCocycle (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ φ g).toMatrix⟩ :
            BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) Q)) =
        fun g ↦ F (PadicInt.toZModPow m (witnessUpperE p m hp2 hm (e g).left.toAdd),
          (e g).right) := by
      funext g; apply BlockGMAAdjoint.ext; ext a b; fin_cases a; fin_cases b
      dsimp only; simp only [Fin.zero_eta]
      rw [toMatrix_gmaCocycle, matMulRight_apply, Fin.sum_univ_one, Matrix.map_apply]
      have hdiagInv : (↑(blockGMADiagRightRep (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ
          ρ g)⁻¹ : Matrix (Fin 1) (Fin 1) Q) 0 0 =
          Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m) (χ (e g).right⁻¹ : ℤ_[p]) := by
        have hEqR : blockGMADiagRightRep (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ g =
            dvrModRep m ρ₂ g := Units.ext <| Matrix.ext fun i j ↦ by
          fin_cases i; fin_cases j; dsimp only; simp only [Fin.zero_eta]
          rw [coe_blockGMADiagRightRep]
          change Ideal.Quotient.mk I (blockGMADiagRight (ρ g).1 0 0) = _
          rw [← blockGMADiagRightMod_apply (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI]
          simpa [π] using hdiag₂ g 0 0
        rw [hEqR, ← map_inv (dvrModRep m ρ₂) g]
        simp [ρ₂, witnessRho2, SemidirectProduct.inv_right]; rfl
      have hup : blockGMAUpperRight (ρ g : blockGMA (Fin 1) (Fin 1) B C hBC) 0 0 =
          ((χ (e g).right : ℤ_[p]) * witnessUpperE p m hp2 hm (e g).left.toAdd) • eB 1 := by
        apply Subtype.ext
        change algebraMap ℤ_[p] ℚ_[p]
            ((χ (e g).right : ℤ_[p]) * witnessUpperE p m hp2 hm (e g).left.toAdd) =
          ((χ (e g).right : ℤ_[p]) * witnessUpperE p m hp2 hm (e g).left.toAdd) •
            algebraMap ℤ_[p] ℚ_[p] 1
        rw [Algebra.smul_def, map_one, mul_one]
      rw [hdiagInv, hup, map_smul, ← algebraMap_smul Q]
      change Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m) (χ (e g).right⁻¹ : ℤ_[p]) •
          (Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m) ((χ (e g).right : ℤ_[p]) *
            witnessUpperE p m hp2 hm (e g).left.toAdd) • φ (eB 1)) = _
      rw [map_mul, hψQ (witnessUpperE p m hp2 hm (e g).left.toAdd)]
    have hupper_cont : Continuous (fun z : ℤ_[p] ↦ witnessUpperE p m hp2 hm z) := by
      dsimp [witnessUpperE]
      exact continuous_const.mul ((witnessQBr_continuous p m hm).sub
        ((witnessQBr_continuous p m hm).comp continuous_neg))
    rw [hfac]
    refine (continuous_of_discreteTopology (f := F)).comp (Continuous.prodMk ?_ hcontR)
    exact (PadicInt.continuous_toZModPow m).comp
      (hupper_cont.comp (continuous_toAdd.comp hcontL))
  obtain ⟨fH1, hfH1_inj, _⟩ := blockGMA_eisenstein_profinite_contH1_lattice (K_O := ℚ_[p])
    (PadicInt.irreducible_p (p := p)) (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI π ρ hsurj
    ρ₁ ρ₂ hdiag₁ hdiag₂ hcompat₁ hcompat₂ hirr₁ hirr₂ hne hcont
  let _ : Algebra ℤ_[p] (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m) :=
    (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
  let eQB : ZMod (p ^ m) ≃+ ((ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m) ⊗[ℤ_[p]] B) :=
    eZMod.trans ((TensorProduct.rid ℤ_[p] (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m)).symm.toAddEquiv.trans
      (eB.lTensor (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m)).toAddEquiv)
  let f₂ : ZMod (p ^ m) →+ TauCeti.ContCohomology.H1 (PadicLegendreSemidirect p ℓ)
      (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])) :=
    fH1.comp eQB.toAddMonoidHom
  let eCont := TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology
    (PadicLegendreSemidirect p ℓ)
    (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))
  let f₃ : ZMod (p ^ m) →+ continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ (PadicLegendreSemidirect p ℓ)
        (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))) :=
    eCont.toAddMonoidHom.comp f₂
  exact ⟨⟨f₂, hfH1_inj.comp eQB.injective⟩,
    ⟨f₃, eCont.injective.comp (hfH1_inj.comp eQB.injective)⟩⟩

/-- **Constructive Profinite Semidirect GMA Witness**: for every odd prime `p`, exponent
`m ≥ 1`, and prime `ℓ ≡ 1 [MOD p ^ m]`, constructs an explicit profinite topological group
`G ≃* (Multiplicative ℤ_[p] ⋊[legendrePadicMulAut p ℓ] (ZMod ℓ)ˣ)`, a continuous irreducible
`2`-dimensional `ℚ_[p]`-representation `ρ_Q`, a `ℤ_[p]`-GMA surjection `ℤ_[p][G] ↠
blockGMA (Fin 1) (Fin 1) B C` matching `ρ_Q` with mod-`p ^ m` diagonal congruence to
`(1, legendreSym ℓ)`, and simultaneous injective embeddings `ZMod (p ^ m) →+ H¹` in
`FirstCohomology`, `TauCeti.ContCohomology.H1`, and condensed `continuousCohomology 1`. -/
theorem profiniteSemidirectGMA_witness {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℕ} (hm : 1 ≤ m) {ℓ : ℕ} [hℓp : Fact ℓ.Prime] (hℓ : ℓ ≡ 1 [MOD p ^ m]) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (e : G ≃* (Multiplicative ℤ_[p] ⋊[legendrePadicMulAut p ℓ] (ZMod ℓ)ˣ)),
      Continuous (fun g : G ↦ (e g).left) ∧
      Continuous (fun x : Multiplicative ℤ_[p] ↦ e.symm ⟨x, 1⟩) ∧
      ∃ (B C : Submodule ℤ_[p] ℚ_[p])
        (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap ℤ_[p] ℚ_[p]))
        (_ : Module.Finite ℤ_[p] B) (_ : FaithfulSMul ℤ_[p] B)
        (I : Ideal ℤ_[p]) (_ : reducibilityIdeal B C ≤ I)
        (π : (ℤ_[p] ⧸ I) →ₐ[ℤ_[p]] (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m))
        (ρ : G →* (blockGMA (Fin 1) (Fin 1) B C hBC)ˣ)
        (ρ_Q : G →* Matrix.GeneralLinearGroup (Fin 2) ℚ_[p])
        (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 1) ℤ_[p]),
        Continuous (fun g : G ↦ (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[p])) ∧
        (ofMatrixGL ρ_Q).IsIrreducible ∧
        (∀ (g : G) (i j : Fin 1 ⊕ Fin 1),
          (ρ g).1.1 i j =
            (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[p]) (finSumFinEquiv i) (finSumFinEquiv j)) ∧
        Function.Surjective (MonoidAlgebra.lift ℤ_[p] (blockGMA (Fin 1) (Fin 1) B C hBC) G
          ((Units.coeHom (blockGMA (Fin 1) (Fin 1) B C hBC)).comp ρ)) ∧
        (∀ g : G, (ρ₁ g : Matrix (Fin 1) (Fin 1) ℤ_[p]) 0 0 = 1) ∧
        (∀ g : G, (ρ₂ g : Matrix (Fin 1) (Fin 1) ℤ_[p]) 0 0 =
          (legendreSym ℓ (((e g).right : ZMod ℓ).val : ℤ) : ℤ_[p])) ∧
        (∀ (g : G) (a b : Fin 1),
          π (blockGMADiagLeftMod (IsFractionRing.injective ℤ_[p] ℚ_[p]) ‹_› (ρ g).1 a b) =
            (dvrModRep m ρ₁ g : Matrix (Fin 1) (Fin 1) (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m)) a b) ∧
        (∀ (g : G) (a b : Fin 1),
          π (blockGMADiagRightMod (IsFractionRing.injective ℤ_[p] ℚ_[p]) ‹_› (ρ g).1 a b) =
            (dvrModRep m ρ₂ g : Matrix (Fin 1) (Fin 1) (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m)) a b) ∧
        (∃ f₁ : ZMod (p ^ m) →+ NumberTheory.FirstCohomology G
            (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])),
          Function.Injective f₁) ∧
        (∀ [TopologicalSpace (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))]
          [DiscreteTopology (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))],
          ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])) ∧
          (∀ [ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))],
            (∃ f₂ : ZMod (p ^ m) →+ TauCeti.ContCohomology.H1 G
                (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])),
              Function.Injective f₂) ∧
            (∃ f₃ : ZMod (p ^ m) →+ continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
                (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))),
              Function.Injective f₃))) := by
  have hℓ2 : ℓ ≠ 2 := odd_prime_of_modEq_one hp2 hm hℓ
  let G := PadicLegendreSemidirect p ℓ
  let e := padicLegendreSemidirectMulEquiv p ℓ
  have hcontL : Continuous (fun g : G ↦ (e g).left) :=
    (padicLegendreSemidirectHomeoProd p ℓ).continuous.fst
  have hcont_inl : Continuous (fun x : Multiplicative ℤ_[p] ↦ e.symm ⟨x, 1⟩) :=
    (padicLegendreSemidirectHomeoProd p ℓ).continuous_invFun.comp
      (Continuous.prodMk continuous_id continuous_const)
  let eB : ℤ_[p] ≃ₗ[ℤ_[p]] witnessB p :=
    LinearEquiv.ofInjective (Algebra.linearMap ℤ_[p] ℚ_[p]) (IsFractionRing.injective ℤ_[p] ℚ_[p])
  have hBfin : Module.Finite ℤ_[p] (witnessB p) := Module.Finite.equiv eB
  have hBfaith : FaithfulSMul ℤ_[p] (witnessB p) := ⟨fun {a b} hab ↦ eB.injective (by
    have := congrArg (fun x : witnessB p ↦ eB.symm x) (hab (eB 1))
    simpa [map_smul] using this)⟩
  obtain ⟨hdiag₁, hdiag₂, hcoh1, hcohCont⟩ := witness_cohom hp2 hm hℓ2
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e, hcontL, hcont_inl, witnessB p, witnessC p m, witnessBC p m, hBfin, hBfaith,
    maximalIdeal ℤ_[p] ^ m, witness_red_le_I p m, AlgHom.id ℤ_[p] _,
    witnessRho p m ℓ hp2 hm, witnessRhoQ p m ℓ hp2 hm, witnessRho1 p ℓ, witnessRho2 p ℓ,
    witnessRhoQ_continuous p m ℓ hp2 hm, witnessRhoQ_isIrreducible hp2 hm hℓ2,
    fun g i j ↦ witnessMkGMA_coe p m ℓ hp2 hm g i j, witness_surj hp2 hm hℓ2,
    fun _ ↦ rfl, fun g ↦ coe_legendreUnit p ℓ (e g).right,
    hdiag₁, hdiag₂, hcoh1, hcohCont⟩

/-- Parameter-free profinite semidirect GMA witness at `(p, m, ℓ) = (3, 1, 7)`. -/
theorem profiniteSemidirectGMA_witness_three_seven :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (e : G ≃* (Multiplicative ℤ_[3] ⋊[legendrePadicMulAut 3 7] (ZMod 7)ˣ)),
      Continuous (fun g : G ↦ (e g).left) ∧
      Continuous (fun x : Multiplicative ℤ_[3] ↦ e.symm ⟨x, 1⟩) ∧
      ∃ (B C : Submodule ℤ_[3] ℚ_[3])
        (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap ℤ_[3] ℚ_[3]))
        (_ : Module.Finite ℤ_[3] B) (_ : FaithfulSMul ℤ_[3] B)
        (I : Ideal ℤ_[3]) (_ : reducibilityIdeal B C ≤ I)
        (π : (ℤ_[3] ⧸ I) →ₐ[ℤ_[3]] (ℤ_[3] ⧸ maximalIdeal ℤ_[3] ^ 1))
        (ρ : G →* (blockGMA (Fin 1) (Fin 1) B C hBC)ˣ)
        (ρ_Q : G →* Matrix.GeneralLinearGroup (Fin 2) ℚ_[3])
        (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 1) ℤ_[3]),
        Continuous (fun g : G ↦ (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[3])) ∧
        (ofMatrixGL ρ_Q).IsIrreducible ∧
        (∀ (g : G) (i j : Fin 1 ⊕ Fin 1),
          (ρ g).1.1 i j =
            (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[3]) (finSumFinEquiv i) (finSumFinEquiv j)) ∧
        Function.Surjective (MonoidAlgebra.lift ℤ_[3] (blockGMA (Fin 1) (Fin 1) B C hBC) G
          ((Units.coeHom (blockGMA (Fin 1) (Fin 1) B C hBC)).comp ρ)) ∧
        (∀ g : G, (ρ₁ g : Matrix (Fin 1) (Fin 1) ℤ_[3]) 0 0 = 1) ∧
        (∀ g : G, (ρ₂ g : Matrix (Fin 1) (Fin 1) ℤ_[3]) 0 0 =
          (legendreSym 7 (((e g).right : ZMod 7).val : ℤ) : ℤ_[3])) ∧
        (∀ (g : G) (a b : Fin 1),
          π (blockGMADiagLeftMod (IsFractionRing.injective ℤ_[3] ℚ_[3]) ‹_› (ρ g).1 a b) =
            (dvrModRep 1 ρ₁ g : Matrix (Fin 1) (Fin 1) (ℤ_[3] ⧸ maximalIdeal ℤ_[3] ^ 1)) a b) ∧
        (∀ (g : G) (a b : Fin 1),
          π (blockGMADiagRightMod (IsFractionRing.injective ℤ_[3] ℚ_[3]) ‹_› (ρ g).1 a b) =
            (dvrModRep 1 ρ₂ g : Matrix (Fin 1) (Fin 1) (ℤ_[3] ⧸ maximalIdeal ℤ_[3] ^ 1)) a b) ∧
        (∃ f₁ : ZMod (3 ^ 1) →+ NumberTheory.FirstCohomology G
            (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3])),
          Function.Injective f₁) ∧
        (∀ [TopologicalSpace (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3]))]
          [DiscreteTopology (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3]))],
          ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3])) ∧
          (∀ [ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3]))],
            (∃ f₂ : ZMod (3 ^ 1) →+ TauCeti.ContCohomology.H1 G
                (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3])),
              Function.Injective f₂) ∧
            (∃ f₃ : ZMod (3 ^ 1) →+ continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
                (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3]))),
              Function.Injective f₃))) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact profiniteSemidirectGMA_witness (p := 3) (by decide) (m := 1) (by decide) (ℓ :=
    7) (by decide)

/-- Parameter-free profinite semidirect GMA witness at `(p, m, ℓ) = (5, 1, 11)`. -/
theorem profiniteSemidirectGMA_witness_five_eleven :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (e : G ≃* (Multiplicative ℤ_[5] ⋊[legendrePadicMulAut 5 11] (ZMod 11)ˣ)),
      Continuous (fun g : G ↦ (e g).left) ∧
      Continuous (fun x : Multiplicative ℤ_[5] ↦ e.symm ⟨x, 1⟩) ∧
      ∃ (B C : Submodule ℤ_[5] ℚ_[5])
        (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap ℤ_[5] ℚ_[5]))
        (_ : Module.Finite ℤ_[5] B) (_ : FaithfulSMul ℤ_[5] B)
        (I : Ideal ℤ_[5]) (_ : reducibilityIdeal B C ≤ I)
        (π : (ℤ_[5] ⧸ I) →ₐ[ℤ_[5]] (ℤ_[5] ⧸ maximalIdeal ℤ_[5] ^ 1))
        (ρ : G →* (blockGMA (Fin 1) (Fin 1) B C hBC)ˣ)
        (ρ_Q : G →* Matrix.GeneralLinearGroup (Fin 2) ℚ_[5])
        (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 1) ℤ_[5]),
        Continuous (fun g : G ↦ (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[5])) ∧
        (ofMatrixGL ρ_Q).IsIrreducible ∧
        (∀ (g : G) (i j : Fin 1 ⊕ Fin 1),
          (ρ g).1.1 i j =
            (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[5]) (finSumFinEquiv i) (finSumFinEquiv j)) ∧
        Function.Surjective (MonoidAlgebra.lift ℤ_[5] (blockGMA (Fin 1) (Fin 1) B C hBC) G
          ((Units.coeHom (blockGMA (Fin 1) (Fin 1) B C hBC)).comp ρ)) ∧
        (∀ g : G, (ρ₁ g : Matrix (Fin 1) (Fin 1) ℤ_[5]) 0 0 = 1) ∧
        (∀ g : G, (ρ₂ g : Matrix (Fin 1) (Fin 1) ℤ_[5]) 0 0 =
          (legendreSym 11 (((e g).right : ZMod 11).val : ℤ) : ℤ_[5])) ∧
        (∀ (g : G) (a b : Fin 1),
          π (blockGMADiagLeftMod (IsFractionRing.injective ℤ_[5] ℚ_[5]) ‹_› (ρ g).1 a b) =
            (dvrModRep 1 ρ₁ g : Matrix (Fin 1) (Fin 1) (ℤ_[5] ⧸ maximalIdeal ℤ_[5] ^ 1)) a b) ∧
        (∀ (g : G) (a b : Fin 1),
          π (blockGMADiagRightMod (IsFractionRing.injective ℤ_[5] ℚ_[5]) ‹_› (ρ g).1 a b) =
            (dvrModRep 1 ρ₂ g : Matrix (Fin 1) (Fin 1) (ℤ_[5] ⧸ maximalIdeal ℤ_[5] ^ 1)) a b) ∧
        (∃ f₁ : ZMod (5 ^ 1) →+ NumberTheory.FirstCohomology G
            (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5])),
          Function.Injective f₁) ∧
        (∀ [TopologicalSpace (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5]))]
          [DiscreteTopology (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5]))],
          ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5])) ∧
          (∀ [ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5]))],
            (∃ f₂ : ZMod (5 ^ 1) →+ TauCeti.ContCohomology.H1 G
                (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5])),
              Function.Injective f₂) ∧
            (∃ f₃ : ZMod (5 ^ 1) →+ continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
                (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5]))),
              Function.Injective f₃))) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact profiniteSemidirectGMA_witness (p := 5) (by decide) (m := 1) (by decide) (ℓ :=
    11) (by decide)

end ProfiniteWitness

end GaloisDeformation
