/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FiniteAbelian.Duality
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.UpperNumbering
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# Kronecker–Weber Conductor Bounds and Cyclotomic Artin Surjections for Abelian CM Fields

Establishes the Hasse conductor-discriminant divisibility, wild-inertia radical bound, and
cyclotomic Artin reciprocity homomorphism for finite abelian CM number fields `L / ℚ`:

1. **Prime-Power Unit-Kernel Order Bounds**: proves
   `prime_pow_dvd_eight_mul_halfDegree_of_ker_nontrivial` and
   `conductor_dvd_eight_mul_natRadical_of_forall_ker`, bounding every prime-power factor of a
   minimal cyclotomic level `cond` in terms of `8 * d * CmReflexSubgroup.natRadical (2 * N_disc)`
   when
   `Fintype.card G = 2 * d`.
2. **Kronecker–Weber Conductor Divisibility and Artin Surjection**: proves
   `conductor_dvd_discr_and_wild_radical` and `exists_cm_cyclotomic_artin_surjection` on
   `Ideal.absNorm (TauCeti.ClassFieldTheory.abelianConductor ℚ L).finitePart`.

## Main declarations

In `namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KroneckerConductor`:

* `prime_pow_dvd_eight_mul_halfDegree_of_ker_nontrivial`,
  `conductor_dvd_eight_mul_natRadical_of_forall_ker`.
* `conductor_dvd_discr_and_wild_radical`,
  `exists_cm_cyclotomic_artin_surjection`.
-/

public section

open IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open scoped AdicCompletionExtension IsMulCommutative NumberField Pointwise

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KroneckerConductor

/-! ### 1. Prime-Power Unit-Kernel Order Bounds on `(ZMod cond)ˣ` -/

private theorem odd_prime_pow_units_ker_dvd_order {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) {G : Type*} [CommGroup G]
    (π : (ZMod (p ^ (e + 1)))ˣ →* G)
    (hw : ∃ w ∈ (ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ e))).ker, π w ≠ 1) :
    p ^ e ∣ Nat.card G := by
  obtain ⟨w, hw_ker, hw_ne⟩ := hw
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hp_cop : Nat.Coprime (1 + p) (p ^ (e + 1)) := by
    apply Nat.Coprime.pow_right
    simp [Nat.coprime_add_self_left]
  let u₁ : (ZMod (p ^ (e + 1)))ˣ := ZMod.unitOfCoprime (1 + p) hp_cop
  have hu₁_coe : (u₁ : ZMod (p ^ (e + 1))) = 1 + p := by
    rw [ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_one]
  have hu₁_ord : orderOf u₁ = p ^ e := by
    rw [← orderOf_units, hu₁_coe]
    exact ZMod.orderOf_one_add_prime hp hp2 e
  have hdvd1 : p ^ 1 ∣ p ^ (e + 1) := pow_dvd_pow p (by omega)
  have hu₁_ker1 : u₁ ∈ (ZMod.unitsMap hdvd1).ker := by
    rw [MonoidHom.mem_ker]
    ext
    change ZMod.castHom hdvd1 (ZMod (p ^ 1)) (u₁ : ZMod (p ^ (e + 1))) = 1
    rw [hu₁_coe, map_add, map_one, map_natCast, pow_one, ZMod.natCast_self, add_zero]
  have hcard_ker1 : Nat.card (ZMod.unitsMap hdvd1).ker = p ^ e := by
    have hmul := Subgroup.card_mul_index (ZMod.unitsMap hdvd1).ker
    have hind : (ZMod.unitsMap hdvd1).ker.index = Nat.card (ZMod (p ^ 1))ˣ := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective hdvd1)]
      exact Subgroup.card_top
    have hcard1 : Nat.card (ZMod (p ^ 1))ˣ = p - 1 := by
      rw [pow_one, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hcard_e1 : Nat.card (ZMod (p ^ (e + 1)))ˣ = p ^ e * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp]
    rw [hind, hcard1, hcard_e1] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) hmul
  have hzpow_eq : Subgroup.zpowers u₁ = (ZMod.unitsMap hdvd1).ker := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu₁_ker1)
    rw [Nat.card_zpowers, hu₁_ord, hcard_ker1]
  have hw_ker1 : w ∈ (ZMod.unitsMap hdvd1).ker := by
    rw [MonoidHom.mem_ker] at hw_ker ⊢
    have hcomp := ZMod.unitsMap_comp (pow_dvd_pow p he) (pow_dvd_pow p (Nat.le_succ e))
    rw [← hcomp, MonoidHom.comp_apply, hw_ker, map_one]
  rw [← hzpow_eq] at hw_ker1
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw_ker1
  have hu₁_red_ord : orderOf (ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ e)) u₁) = p ^ (e - 1) := by
    rcases e with _ | m
    · omega
    · have hred_val : ((ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (m + 1))) u₁ : _) :
          ZMod (p ^ (m + 1))) = 1 + p := by
        change ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + 1))) (ZMod (p ^ (m + 1)))
          (u₁ : ZMod (p ^ (m + 1 + 1))) = 1 + p
        rw [hu₁_coe, map_add, map_one, map_natCast]
      rw [Nat.add_sub_cancel, ← orderOf_units, hred_val]
      exact ZMod.orderOf_one_add_prime hp hp2 m
  have hk_dvd : ((p ^ (e - 1) : ℕ) : ℤ) ∣ k := by
    rw [MonoidHom.mem_ker, map_zpow, ← orderOf_dvd_iff_zpow_eq_one, hu₁_red_ord] at hw_ker
    simpa using hw_ker
  obtain ⟨r, rfl⟩ := hk_dvd
  have hpow_ne : (π u₁) ^ (p ^ (e - 1)) ≠ 1 := by
    intro h1
    apply hw_ne
    rw [map_zpow, zpow_mul, zpow_natCast, h1, one_zpow]
  have hpow_eq : (π u₁) ^ (p ^ e) = 1 := by
    rw [← map_pow, ← hu₁_ord, pow_orderOf_eq_one, map_one]
  have hord_pi : orderOf (π u₁) = p ^ e := by
    have hpow_eq' : (π u₁) ^ (p ^ (e - 1 + 1)) = 1 := by
      rw [show e - 1 + 1 = e by omega]
      exact hpow_eq
    have _ : Fact p.Prime := ⟨hp⟩
    exact (orderOf_eq_prime_pow hpow_ne hpow_eq').trans (by rw [show e - 1 + 1 = e by omega])
  rw [← hord_pi]
  exact orderOf_dvd_natCard (π u₁)

private theorem two_pow_units_ker_dvd_order {e : ℕ} (he : 3 ≤ e) {G : Type*} [CommGroup G]
    (π : (ZMod (2 ^ (e + 2)))ˣ →* G)
    (hw : ∃ w ∈ (ZMod.unitsMap (pow_dvd_pow 2 (Nat.le_succ (e + 1)))).ker, π w ≠ 1) :
    2 ^ e ∣ Nat.card G := by
  obtain ⟨w, hw_ker, hw_ne⟩ := hw
  let eqv := TauCeti.ZMod.unitsTwoPowEquiv e
  obtain ⟨⟨s, k⟩, hsk⟩ : ∃ x : ZMod 2 × ZMod (2 ^ e), Multiplicative.ofAdd x = eqv w :=
    ⟨(eqv w).toAdd, rfl⟩
  have hw_rep : w = (-1) ^ s.val * ZMod.unitFive ^ k.val := by
    have h1 := congrArg eqv.symm hsk.symm
    rwa [MulEquiv.symm_apply_apply, TauCeti.ZMod.unitsTwoPowEquiv_symm_apply] at h1
  have hs0 : s.val = 0 := by
    have hdvd4 : 4 ∣ 2 ^ (e + 2) := ⟨2 ^ e, by ring⟩
    have hdvd4' : 4 ∣ 2 ^ (e + 1) := ⟨2 ^ (e - 1), by
      have he1 : e + 1 = 2 + (e - 1) := by omega
      rw [he1, pow_add]
      ring⟩
    have h4 : ZMod.unitsMap hdvd4 w = 1 := by
      have hcomp := ZMod.unitsMap_comp hdvd4' (pow_dvd_pow 2 (Nat.le_succ (e + 1)))
      rw [← hcomp, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw_ker, map_one]
    rw [hw_rep, map_mul, map_pow, map_pow, TauCeti.ZMod.unitsMap_unitFive_eq_one e hdvd4,
      one_pow, mul_one] at h4
    have hm1 : ZMod.unitsMap hdvd4 (-1 : (ZMod (2 ^ (e + 2)))ˣ) = (-1 : (ZMod 4)ˣ) := by
      ext
      change ZMod.castHom hdvd4 (ZMod 4) (-1 : ZMod (2 ^ (e + 2))) = -1
      rw [map_neg, map_one]
    rw [hm1] at h4
    have hlt2 : s.val < 2 := s.val_lt
    interval_cases s.val
    · rfl
    · rw [pow_one] at h4
      exact absurd h4 (by decide)
  rw [hs0, pow_zero, one_mul] at hw_rep
  have hk_dvd : 2 ^ (e - 1) ∣ k.val := by
    rw [MonoidHom.mem_ker, hw_rep, map_pow, ZMod.unitsMap_unitFive,
      ← orderOf_dvd_iff_pow_eq_one, ZMod.orderOf_unitFive (e + 1)] at hw_ker
    simpa [Nat.add_sub_cancel] using hw_ker
  obtain ⟨r, hr⟩ := hk_dvd
  have hpow_ne : (π ZMod.unitFive) ^ (2 ^ (e - 1)) ≠ 1 := by
    intro h1
    apply hw_ne
    rw [hw_rep, hr, pow_mul, map_pow, map_pow, h1, one_pow]
  have hord5 : orderOf (ZMod.unitFive : (ZMod (2 ^ (e + 2)))ˣ) = 2 ^ e := by
    simpa using ZMod.orderOf_unitFive (e + 2)
  have hpow_eq : (π ZMod.unitFive) ^ (2 ^ e) = 1 := by
    rw [← map_pow, ← hord5, pow_orderOf_eq_one, map_one]
  have hord_pi : orderOf (π ZMod.unitFive) = 2 ^ e := by
    have hpow_eq' : (π ZMod.unitFive) ^ (2 ^ (e - 1 + 1)) = 1 := by
      rw [show e - 1 + 1 = e by omega]
      exact hpow_eq
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (orderOf_eq_prime_pow hpow_ne hpow_eq').trans (by rw [show e - 1 + 1 = e by omega])
  rw [← hord_pi]
  exact orderOf_dvd_natCard (π ZMod.unitFive)

/-- **Prime-Power Unit-Kernel Order Bound**: if a finite commutative group `G` of order `2 * d`
receives a homomorphism `π : (ZMod cond)ˣ →* G` that is nontrivial on the kernel of reduction modulo
`cond / p` for a prime `p ∣ cond`, then `p ^ (cond.factorization p) ∣ 8 * d * p`. -/
theorem prime_pow_dvd_eight_mul_halfDegree_of_ker_nontrivial {cond d p : ℕ} [NeZero cond]
    (hp : p.Prime) (hp_dvd : p ∣ cond) {G : Type*} [CommGroup G] [Fintype G]
    (hcard : Fintype.card G = 2 * d) (π : (ZMod cond)ˣ →* G)
    (hker : ∃ u ∈ (ZMod.unitsMap (Nat.div_dvd_of_dvd hp_dvd)).ker, π u ≠ 1) :
    p ^ (cond.factorization p) ∣ 8 * d * p := by
  have hcond_ne : cond ≠ 0 := NeZero.ne cond
  set a : ℕ := cond.factorization p
  have ha1 : 1 ≤ a := hp.factorization_pos_of_dvd hcond_ne hp_dvd
  rcases eq_or_lt_of_le ha1 with ha_eq1 | ha2
  · rw [← ha_eq1, pow_one]
    exact dvd_mul_left p (8 * d)
  · set m : ℕ := cond / p ^ cond.factorization p
    have hm_pos : 0 < m := Nat.ordCompl_pos p hcond_ne
    have hcop_pm : Nat.Coprime (p ^ a) m := (Nat.coprime_ordCompl hp hcond_ne).pow_left a
    have hcond_eq : p ^ a * m = cond := Nat.ordProj_mul_ordCompl_eq_self cond p
    let _ : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
    let _ : NeZero (p ^ (a - 1)) := ⟨pow_ne_zero (a - 1) hp.ne_zero⟩
    let _ : NeZero m := ⟨hm_pos.ne'⟩
    have hdiv_eq : cond / p = p ^ (a - 1) * m := by
      have ha_split : p ^ a = p * p ^ (a - 1) := by
        conv_lhs => rw [show a = 1 + (a - 1) by omega, pow_add, pow_one]
      rw [← hcond_eq, ha_split, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    let _ : NeZero (cond / p) :=
      ⟨hdiv_eq ▸ Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm_pos.ne'⟩
    let crt : ZMod cond ≃+* ZMod (p ^ a) × ZMod m :=
      (ZMod.ringEquivCongr hcond_eq.symm).trans (ZMod.chineseRemainder hcop_pm)
    let crtU : (ZMod cond)ˣ ≃* (ZMod (p ^ a))ˣ × (ZMod m)ˣ :=
      (Units.mapEquiv crt.toMulEquiv).trans MulEquiv.prodUnits
    let ι_p : (ZMod (p ^ a))ˣ →* (ZMod cond)ˣ :=
      crtU.symm.toMonoidHom.comp (MonoidHom.inl (ZMod (p ^ a))ˣ (ZMod m)ˣ)
    obtain ⟨u, hu_ker, hu_ne⟩ := hker
    let w : (ZMod (p ^ a))ˣ := (crtU u).1
    have hcrt_nat : crt (u.1.val : ZMod cond) =
        ((u.1.val : ZMod (p ^ a)), (u.1.val : ZMod m)) := by
      rw [map_natCast]
      rfl
    have hw_ModEq : (u : ZMod cond).val ≡ (w : ZMod (p ^ a)).val [MOD p ^ a] ∧
        (u : ZMod cond).val ≡ ((crtU u).2 : ZMod m).val [MOD m] := by
      have hcrt_u : crt u.1 = ((u.1.val : ZMod (p ^ a)), (u.1.val : ZMod m)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val u.1]
        exact hcrt_nat
      have hfst : (w : ZMod (p ^ a)) = (u.1.val : ZMod (p ^ a)) :=
        (congrArg Prod.fst hcrt_u)
      have hsnd : ((crtU u).2 : ZMod m) = (u.1.val : ZMod m) :=
        (congrArg Prod.snd hcrt_u)
      refine ⟨?_, ?_⟩
      · rw [← ZMod.natCast_eq_natCast_iff, ← hfst, ZMod.natCast_zmod_val]
      · rw [← ZMod.natCast_eq_natCast_iff, ← hsnd, ZMod.natCast_zmod_val]
    have hu_mod_div : ((u : ZMod cond).val : ZMod (cond / p)) = 1 := by
      have h1 := congrArg Units.val (MonoidHom.mem_ker.mp hu_ker)
      change ZMod.castHom (Nat.div_dvd_of_dvd hp_dvd) (ZMod (cond / p)) (u : ZMod cond) = 1 at h1
      conv_lhs at h1 => rw [← ZMod.natCast_zmod_val (u : ZMod cond), map_natCast]
      exact h1
    have hu_val_mod : (u : ZMod cond).val ≡ 1 [MOD p ^ (a - 1) * m] := by
      rw [← hdiv_eq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
      exact hu_mod_div
    have hv_eq1 : (crtU u).2 = 1 := by
      have hm_mod : (u : ZMod cond).val ≡ 1 [MOD m] :=
        hu_val_mod.of_mul_left (p ^ (a - 1))
      have hv_mod : ((crtU u).2 : ZMod m).val ≡ 1 [MOD m] := hw_ModEq.2.symm.trans hm_mod
      ext
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ m).mpr hv_mod
      rw [ZMod.natCast_zmod_val, Nat.cast_one] at hcast
      exact hcast
    have hu_eq_ι : ι_p w = u := by
      apply crtU.injective
      dsimp only [ι_p, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.inl_apply]
      rw [MulEquiv.apply_symm_apply]
      exact Prod.ext rfl hv_eq1.symm
    have hw_ker : w ∈ (ZMod.unitsMap (pow_dvd_pow p (Nat.sub_le a 1))).ker := by
      rw [MonoidHom.mem_ker]
      ext
      change ZMod.castHom (pow_dvd_pow p (Nat.sub_le a 1)) (ZMod (p ^ (a - 1)))
        (w : ZMod (p ^ a)) = 1
      have hp_mod : (u : ZMod cond).val ≡ 1 [MOD p ^ (a - 1)] :=
        hu_val_mod.of_mul_right m
      have hw_m : (w : ZMod (p ^ a)).val ≡ 1 [MOD p ^ (a - 1)] :=
        (hw_ModEq.1.of_dvd (pow_dvd_pow p (Nat.sub_le a 1))).symm.trans hp_mod
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ (p ^ (a - 1))).mpr hw_m
      conv_lhs => rw [← ZMod.natCast_zmod_val (w : ZMod (p ^ a)), map_natCast]
      rwa [Nat.cast_one] at hcast
    have hw_ne : (π.comp ι_p) w ≠ 1 := by
      rw [MonoidHom.comp_apply, hu_eq_ι]
      exact hu_ne
    have hcardG : Nat.card G = 2 * d := by rw [Nat.card_eq_fintype_card, hcard]
    by_cases hp2 : p = 2
    · subst hp2
      by_cases ha4 : a ≤ 4
      · have h2_4 : 2 ^ a ∣ 16 := by
          interval_cases a <;> decide
        exact h2_4.trans ⟨d, by ring⟩
      · set e : ℕ := a - 2
        have he3 : 3 ≤ e := by omega
        have ha_eq : a = e + 2 := by omega
        let eqR : ZMod (2 ^ (e + 2)) ≃+* ZMod (2 ^ a) := ZMod.ringEquivCongr (by rw [ha_eq])
        let eqZ : (ZMod (2 ^ (e + 2)))ˣ ≃* (ZMod (2 ^ a))ˣ := Units.mapEquiv eqR.toMulEquiv
        let π₂ : (ZMod (2 ^ (e + 2)))ˣ →* G := (π.comp ι_p).comp eqZ.toMonoidHom
        have hw₂ : ∃ w₂ ∈ (ZMod.unitsMap (pow_dvd_pow 2 (Nat.le_succ (e + 1)))).ker, π₂ w₂ ≠ 1 := by
          refine ⟨eqZ.symm w, ?_, ?_⟩
          · rw [MonoidHom.mem_ker]
            ext
            change ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (e + 1))) (ZMod (2 ^ (e + 1)))
              ((eqZ.symm w : _) : ZMod (2 ^ (e + 2))) = 1
            have hw_nat : ((eqZ.symm w : _) : ZMod (2 ^ (e + 2))) =
                ((w : ZMod (2 ^ a)).val : ZMod (2 ^ (e + 2))) := by
              change eqR.symm (w : ZMod (2 ^ a)) = _
              conv_lhs => rw [← ZMod.natCast_zmod_val (w : ZMod (2 ^ a)), map_natCast]
            rw [hw_nat, map_natCast]
            have hw_k1 := congrArg Units.val (MonoidHom.mem_ker.mp hw_ker)
            change ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le a 1)) (ZMod (2 ^ (a - 1)))
              (w : ZMod (2 ^ a)) = 1 at hw_k1
            conv_lhs at hw_k1 => rw [← ZMod.natCast_zmod_val (w : ZMod (2 ^ a)), map_natCast]
            have hmod_a1 : (w : ZMod (2 ^ a)).val ≡ 1 [MOD 2 ^ (a - 1)] :=
              (ZMod.natCast_eq_natCast_iff _ _ _).mp (hw_k1.trans Nat.cast_one.symm)
            have he1_eq : 2 ^ (e + 1) = 2 ^ (a - 1) := by rw [show e + 1 = a - 1 by omega]
            exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (he1_eq ▸ hmod_a1)).trans Nat.cast_one
          · dsimp only [π₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
            rw [MulEquiv.apply_symm_apply]
            exact hw_ne
        have hdvd_2e : 2 ^ e ∣ 2 * d := hcardG ▸ two_pow_units_ker_dvd_order he3 π₂ hw₂
        have hdvd_d : 2 ^ (e - 1) ∣ d := by
          have he_split : 2 ^ e = 2 * 2 ^ (e - 1) := by
            conv_lhs => rw [show e = 1 + (e - 1) by omega, pow_add, pow_one]
          rw [he_split] at hdvd_2e
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd_2e
        obtain ⟨k, hk⟩ := hdvd_d
        refine ⟨2 * k, ?_⟩
        rw [ha_eq, hk, show e + 2 = (e - 1) + 3 by omega, pow_add]
        ring
    · set e : ℕ := a - 1
      have he1 : 1 ≤ e := by omega
      have ha_eq : a = e + 1 := by omega
      let eqR : ZMod (p ^ (e + 1)) ≃+* ZMod (p ^ a) := ZMod.ringEquivCongr (by rw [ha_eq])
      let eqZ : (ZMod (p ^ (e + 1)))ˣ ≃* (ZMod (p ^ a))ˣ := Units.mapEquiv eqR.toMulEquiv
      let π_p : (ZMod (p ^ (e + 1)))ˣ →* G := (π.comp ι_p).comp eqZ.toMonoidHom
      have hw_p : ∃ w' ∈ (ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ e))).ker, π_p w' ≠ 1 := by
        refine ⟨eqZ.symm w, ?_, ?_⟩
        · rw [MonoidHom.mem_ker]
          ext
          change ZMod.castHom (pow_dvd_pow p (Nat.le_succ e)) (ZMod (p ^ e))
            ((eqZ.symm w : _) : ZMod (p ^ (e + 1))) = 1
          have hw_nat : ((eqZ.symm w : _) : ZMod (p ^ (e + 1))) =
              ((w : ZMod (p ^ a)).val : ZMod (p ^ (e + 1))) := by
            change eqR.symm (w : ZMod (p ^ a)) = _
            conv_lhs => rw [← ZMod.natCast_zmod_val (w : ZMod (p ^ a)), map_natCast]
          rw [hw_nat, map_natCast]
          have hw_k1 := congrArg Units.val (MonoidHom.mem_ker.mp hw_ker)
          change ZMod.castHom (pow_dvd_pow p (Nat.sub_le a 1)) (ZMod (p ^ (a - 1)))
            (w : ZMod (p ^ a)) = 1 at hw_k1
          conv_lhs at hw_k1 => rw [← ZMod.natCast_zmod_val (w : ZMod (p ^ a)), map_natCast]
          exact hw_k1
        · dsimp only [π_p, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
          rw [MulEquiv.apply_symm_apply]
          exact hw_ne
      have hdvd_pe : p ^ e ∣ 2 * d := hcardG ▸ odd_prime_pow_units_ker_dvd_order hp hp2 he1 π_p hw_p
      have hcop_p2 : Nat.Coprime (p ^ e) 2 :=
        ((hp.coprime_iff_not_dvd).mpr fun hdvd2 ↦
          hp2 ((Nat.le_of_dvd (by decide) hdvd2).antisymm hp.two_le)).pow_left e
      have hdvd_d : p ^ e ∣ d := hcop_p2.dvd_of_dvd_mul_left hdvd_pe
      obtain ⟨k, hk⟩ := hdvd_d
      refine ⟨8 * k, ?_⟩
      rw [ha_eq, hk, pow_succ]
      ring

/-- **Global Wild-Inertia Radical Bound from Minimal Unit Kernels**: if `cond ∣ N_disc` and `π` is
nontrivial on `(ZMod.unitsMap (cond / p ∣ cond)).ker` for every prime `p ∣ cond`, then
`cond ∣ 8 * d * CmReflexSubgroup.natRadical (2 * N_disc)`. -/
theorem conductor_dvd_eight_mul_natRadical_of_forall_ker {cond d N_disc : ℕ} [NeZero cond]
    (hd : 1 ≤ d) (hN : 1 ≤ N_disc) (hcond_dvd : cond ∣ N_disc)
    {G : Type*} [CommGroup G] [Fintype G] (hcard : Fintype.card G = 2 * d)
    (π : (ZMod cond)ˣ →* G)
    (hker : ∀ {p : ℕ} (_hp : p.Prime) (hp_dvd : p ∣ cond),
      ∃ u ∈ (ZMod.unitsMap (Nat.div_dvd_of_dvd hp_dvd)).ker, π u ≠ 1) :
    cond ∣ 8 * d * CmReflexSubgroup.natRadical (2 * N_disc) := by
  have hcond_ne : cond ≠ 0 := NeZero.ne cond
  have hrad_pos : 1 ≤ CmReflexSubgroup.natRadical (2 * N_disc) :=
    CmReflexSubgroup.one_le_natRadical _
  have hrhs_pos : 0 < 8 * d * CmReflexSubgroup.natRadical (2 * N_disc) := by positivity
  have hrhs_ne : 8 * d * CmReflexSubgroup.natRadical (2 * N_disc) ≠ 0 := hrhs_pos.ne'
  rw [← Nat.factorization_le_iff_dvd hcond_ne hrhs_ne, Finsupp.le_def]
  intro p
  by_cases hfp : cond.factorization p = 0
  · rw [hfp]
    exact Nat.zero_le _
  · have hp_mem : p ∈ cond.primeFactors :=
      Nat.support_factorization cond ▸ Finsupp.mem_support_iff.mpr hfp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ cond := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_rad : p ∣ CmReflexSubgroup.natRadical (2 * N_disc) :=
      (CmReflexSubgroup.prime_dvd_natRadical_iff hp (by omega)).mpr
        ((hp_dvd.trans hcond_dvd).trans (dvd_mul_left N_disc 2))
    obtain ⟨r, hr⟩ := hp_rad
    have hpow_dvd := prime_pow_dvd_eight_mul_halfDegree_of_ker_nontrivial hp hp_dvd hcard π
      (hker hp hp_dvd)
    have hdvd_rhs : p ^ (cond.factorization p) ∣ 8 * d * CmReflexSubgroup.natRadical (2 * N_disc)
      := by
      rw [hr, ← mul_assoc]
      exact hpow_dvd.trans (dvd_mul_right (8 * d * p) r)
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hrhs_ne).mpr hdvd_rhs p
    simpa [hp.factorization_pow] using hle

/-! ### 2. Kronecker–Weber Conductor Divisibility and Artin Surjection -/

private theorem absNorm_relDiscr_rat_eq_natAbs_discr (L : Type) [Field L] [NumberField L] :
    Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 L)) = (NumberField.discr L).natAbs := by
  rw [TauCeti.relDiscr_def, Ideal.absNorm_relNorm, TauCeti.differentIdeal_ringOfIntegers_rat_eq_int,
    NumberField.absNorm_differentIdeal L (𝓞 L)]

private theorem abelianConductor_finitePart_dvd_relDiscr (L : Type) [Field L] [NumberField L]
    [IsAbelianGalois ℚ L] :
    (TauCeti.ClassFieldTheory.abelianConductor ℚ L).finitePart ∣
      TauCeti.relDiscr (𝓞 ℚ) (𝓞 L) := by
  classical
  set 𝔪 := TauCeti.ClassFieldTheory.abelianConductor ℚ L
  set J := TauCeti.relDiscr (𝓞 ℚ) (𝓞 L)
  have hJ_bot : J ≠ ⊥ := TauCeti.relDiscr_ne_bot (A := 𝓞 ℚ) (B := 𝓞 L)
  let 𝔫 : TauCeti.GlobalNumberFields.Modulus ℚ := ⟨J, hJ_bot, 𝔪.infinitePart⟩
  rw [Ideal.dvd_iff_le]
  intro y hy
  refine 𝔪.mem_finitePart_of_forall_mem_pow_exponent fun v hv ↦ ?_
  suffices hle : 𝔪.exponent v ≤ 𝔫.exponent v by
    exact (Ideal.dvd_iff_le.mp ((𝔫.pow_dvd_finitePart_iff_le_exponent v).mpr hle)) hy
  rw [𝔫.exponent_eq_multiplicity v]
  rcases Nat.eq_zero_or_pos (𝔪.exponent v) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · set m : ℕ := 𝔪.exponent v - 1
    have hm_succ : 𝔪.exponent v = m + 1 := by omega
    obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 L) v
    have _ : IsAbelianGalois ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion L) :=
      HeightOneSpectrum.isAbelianGalois_adicCompletion (w.under (𝓞 ℚ)) w
    have hexp_eq : 𝔪.exponent (w.under (𝓞 ℚ)) =
        TauCeti.ClassFieldTheory.conductorExponent
          ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion L) :=
      TauCeti.ClassFieldTheory.exponent_abelianConductor (w.under (𝓞 ℚ)) w
    have hnot_le : ¬ TauCeti.ClassFieldTheory.conductorExponent
        ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion L) ≤ m := by
      omega
    rw [TauCeti.ClassFieldTheory.conductorExponent_le_iff_upperRamificationGroup_eq_bot] at hnot_le
    set U_m := TauCeti.LocalFieldsRamification.upperRamificationGroup
      ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion L)
      ⟨m, _root_.Nat.cast_mem_ramificationIndexDomain m⟩
    let e_dec := HeightOneSpectrum.decompositionEquiv (w.under (𝓞 ℚ)) w
    let ι_dec : ((w.adicCompletion L) ≃ₐ[(w.under (𝓞 ℚ)).adicCompletion ℚ] (w.adicCompletion L)) →*
        (L ≃ₐ[ℚ] L) :=
      (MulAction.stabilizer (L ≃ₐ[ℚ] L) w.asIdeal).subtype.comp e_dec.symm.toMonoidHom
    have hι_inj : Function.Injective ι_dec :=
      (Subgroup.subtype_injective _).comp e_dec.symm.injective
    let H_glob : Subgroup (L ≃ₐ[ℚ] L) := U_m.map ι_dec
    have hH_ne_bot : H_glob ≠ ⊥ := by
      intro hbot
      apply hnot_le
      rw [eq_bot_iff]
      intro g hg
      have h1 : ι_dec g ∈ (⊥ : Subgroup (L ≃ₐ[ℚ] L)) := hbot ▸ Subgroup.mem_map_of_mem ι_dec hg
      rw [Subgroup.mem_bot] at h1
      exact Subgroup.mem_bot.mpr (hι_inj (h1.trans (map_one ι_dec).symm))
    have hcard_lt : Nat.card ((L ≃ₐ[ℚ] L) ⧸ H_glob) < Nat.card (L ≃ₐ[ℚ] L) := by
      have h1 : 1 < Nat.card H_glob := Finite.one_lt_card_iff_nontrivial.mpr
        ((Subgroup.nontrivial_iff_ne_bot H_glob).mpr hH_ne_bot)
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H_glob
      have hq_pos : 0 < Nat.card ((L ≃ₐ[ℚ] L) ⧸ H_glob) := Nat.card_pos
      nlinarith
    have hexp_gal : HasEnoughRootsOfUnity ℂ (Monoid.exponent Gal(L/ℚ)) := inferInstance
    let _ : CommGroup (L ≃ₐ[ℚ] L) :=
      { (inferInstance : Group (L ≃ₐ[ℚ] L)) with mul_comm := mul_comm' }
    have hchar_pos : 0 < Nat.card {χ : (L ≃ₐ[ℚ] L) →* ℂˣ // ¬ H_glob ≤ χ.ker} := by
      rw [CommGroup.card_monoidHom_not_le_ker ℂ H_glob]
      omega
    have _ : Nonempty {χ : (L ≃ₐ[ℚ] L) →* ℂˣ // ¬ H_glob ≤ χ.ker} :=
      (Nat.card_pos_iff.mp hchar_pos).1
    obtain ⟨χ₀, hχ₀⟩ := ‹Nonempty {χ : (L ≃ₐ[ℚ] L) →* ℂˣ // ¬ H_glob ≤ χ.ker}›
    have hU_not_ker : ¬ U_m ≤ (χ₀.comp ι_dec).ker := by
      intro hle
      apply hχ₀
      rintro _ ⟨g, hg, rfl⟩
      exact hle hg
    have hart_gt : m + 1 ≤
        TauCeti.LocalFieldsRamification.artinConductorExponent
          ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion L) (χ₀.comp ι_dec) := by
      by_contra hle
      push Not at hle
      exact hU_not_ker ((TauCeti.LocalFieldsRamification.artinConductorExponent_le_iff
        ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion L)
        (χ₀.comp ι_dec)).mp (Nat.lt_succ_iff.mp hle))
    have hχ₀_exp : m + 1 ≤
        (TauCeti.ClassFieldTheory.abelianConductor ℚ (IntermediateField.fixedField χ₀.ker)).exponent
          (w.under (𝓞 ℚ)) := by
      rwa [TauCeti.ClassFieldTheory.exponent_abelianConductor_fixedField_ker (w.under (𝓞 ℚ)) w χ₀]
    have _ : Fintype (Gal(L/ℚ) →* ℂˣ) := Fintype.ofFinite (Gal(L/ℚ) →* ℂˣ)
    rw [TauCeti.ClassFieldTheory.multiplicity_relDiscr_eq_finsum_exponent_abelianConductor ℂ
      (w.under (𝓞 ℚ)), finsum_eq_sum_of_fintype, hm_succ]
    exact hχ₀_exp.trans (Finset.single_le_sum
      (f := fun i : Gal(L/ℚ) →* ℂˣ ↦
        (TauCeti.ClassFieldTheory.abelianConductor ℚ (IntermediateField.fixedField i.ker)).exponent
          (w.under (𝓞 ℚ)))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (χ₀ : Gal(L/ℚ) →* ℂˣ)))

/-- **Kronecker–Weber Conductor Discriminant and Wild-Inertia Bound**: for every abelian number
field `L / ℚ` of even degree `2 * d` (`1 ≤ d`), the least cyclotomic level
`cond = Ideal.absNorm (abelianConductor ℚ L).finitePart` satisfies `3 ≤ cond`,
`cond ∣ (NumberField.discr L).natAbs`, and
`cond ∣ 8 * d * CmReflexSubgroup.natRadical (2 * (NumberField.discr L).natAbs)`. -/
theorem conductor_dvd_discr_and_wild_radical (L : Type) [Field L] [NumberField L]
    [IsAbelianGalois ℚ L] {d : ℕ} (hd : 1 ≤ d) (hrank : 2 * d = Module.finrank ℚ L) :
    let cond : ℕ := Ideal.absNorm (TauCeti.ClassFieldTheory.abelianConductor ℚ L).finitePart
    3 ≤ cond ∧
    cond ∣ (NumberField.discr L).natAbs ∧
    cond ∣ 8 * d * CmReflexSubgroup.natRadical (2 * (NumberField.discr L).natAbs) := by
  intro cond
  obtain ⟨⟨hcond_ne, ⟨ι⟩⟩, _⟩ :=
    TauCeti.ClassFieldTheory.isLeast_absNorm_abelianConductor_finitePart L
  let _ : NeZero cond := ⟨hcond_ne⟩
  let F : Type := CyclotomicField cond ℚ
  let _ : IsCyclotomicExtension {cond} ℚ F := CyclotomicField.isCyclotomicExtension cond ℚ
  let _ : IsGalois ℚ F := IsCyclotomicExtension.isGalois {cond} ℚ F
  have hcond_pos : 0 < cond := Nat.pos_of_ne_zero hcond_ne
  have h3 : 3 ≤ cond := by
    by_contra hlt
    have htot1 : cond.totient = 1 := by
      rcases (by omega : cond = 1 ∨ cond = 2) with h | h <;> rw [h] <;> decide
    have hrankF : Module.finrank ℚ F = 1 := by
      rw [IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat hcond_pos), htot1]
    have hle_rank : Module.finrank ℚ L ≤ Module.finrank ℚ F :=
      LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) ι.injective
    omega
  have hdvd_discr : cond ∣ (NumberField.discr L).natAbs := by
    rw [← absNorm_relDiscr_rat_eq_natAbs_discr L]
    exact Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.le_of_dvd (abelianConductor_finitePart_dvd_relDiscr L))
  have hdiscr_pos : 1 ≤ (NumberField.discr L).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
  let L' : IntermediateField ℚ F := ι.fieldRange
  let eLL' : L ≃ₐ[ℚ] L' := AlgEquiv.ofInjectiveField ι
  have _ : IsGalois ℚ L' := IsGalois.of_algEquiv eLL'
  let _ : CommGroup (L' ≃ₐ[ℚ] L') :=
    { (inferInstance : Group (L' ≃ₐ[ℚ] L')) with
      mul_comm := fun a b ↦ by
        let conjEq : (L ≃ₐ[ℚ] L) ≃* (L' ≃ₐ[ℚ] L') := eLL'.autCongr
        obtain ⟨a₀, rfl⟩ := conjEq.surjective a
        obtain ⟨b₀, rfl⟩ := conjEq.surjective b
        rw [← map_mul, mul_comm' a₀ b₀, map_mul] }
  let instFT : Fintype (L' ≃ₐ[ℚ] L') := Fintype.ofFinite _
  have hcardL' : Fintype.card (L' ≃ₐ[ℚ] L') = 2 * d := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L',
      ← eLL'.toLinearEquiv.finrank_eq, ← hrank]
  let π_gal : (F ≃ₐ[ℚ] F) →* (L' ≃ₐ[ℚ] L') := AlgEquiv.restrictNormalHom L'
  let π : (ZMod cond)ˣ →* (L' ≃ₐ[ℚ] L') :=
    π_gal.comp (IsCyclotomicExtension.Rat.galEquivZMod cond F).symm.toMonoidHom
  refine ⟨h3, hdvd_discr, conductor_dvd_eight_mul_natRadical_of_forall_ker hd hdiscr_pos
    hdvd_discr hcardL' π fun {p} hp hp_dvd ↦ ?_⟩
  by_contra hno
  push Not at hno
  set f' : ℕ := cond / p
  have hf'_mul : f' * p = cond := Nat.div_mul_cancel hp_dvd
  have hf'_pos : 0 < f' := by
    by_contra hf0
    rw [Nat.not_lt, Nat.le_zero] at hf0
    rw [hf0, zero_mul] at hf'_mul
    exact hcond_ne hf'_mul.symm
  let _ : NeZero f' := ⟨hf'_pos.ne'⟩
  let ζ : F := IsCyclotomicExtension.zeta cond ℚ F
  have hζ : IsPrimitiveRoot ζ cond := IsCyclotomicExtension.zeta_spec cond ℚ F
  let ζ' : F := ζ ^ p
  have hζ' : IsPrimitiveRoot ζ' f' := hζ.pow hcond_pos (hf'_mul.symm.trans (mul_comm f' p))
  let F' : IntermediateField ℚ F := IntermediateField.adjoin ℚ ({ζ'} : Set F)
  have _ : NumberField F' := NumberField.of_intermediateField F'
  have _ : IsCyclotomicExtension {f'} ℚ F' := hζ'.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hfix_le : F'.fixingSubgroup ≤ L'.fixingSubgroup := by
    intro τ hτ
    have hτ_ζ' : τ ζ' = ζ' := hτ ⟨ζ', IntermediateField.mem_adjoin_simple_self ℚ ζ'⟩
    let u : (ZMod cond)ˣ := IsCyclotomicExtension.Rat.galEquivZMod cond F τ
    have hτ_eq : τ = (IsCyclotomicExtension.Rat.galEquivZMod cond F).symm u :=
      (MulEquiv.symm_apply_apply _ τ).symm
    have hτ_ζ : τ ζ = ζ ^ (u : ZMod cond).val := by
      have hspec := (hζ.autToPow_spec ℚ τ).symm
      have hu_eq : hζ.autToPow ℚ τ = u := rfl
      rwa [hu_eq] at hspec
    have hpow_eq : ζ ^ (p * (u : ZMod cond).val) = ζ ^ p := by
      calc ζ ^ (p * (u : ZMod cond).val) = (ζ ^ (u : ZMod cond).val) ^ p := by
            rw [mul_comm, pow_mul]
        _ = (τ ζ) ^ p := by rw [hτ_ζ]
        _ = τ (ζ ^ p) := (map_pow τ ζ p).symm
        _ = ζ ^ p := hτ_ζ'
    have hmod_cond : p * (u : ZMod cond).val ≡ p * 1 [MOD cond] := by
      have hmod_ord := ((hζ.isOfFinOrder hcond_ne).pow_eq_pow_iff_modEq).mp hpow_eq
      rw [← hζ.eq_orderOf] at hmod_ord
      rwa [mul_one]
    have hmod_f' : (u : ZMod cond).val ≡ 1 [MOD f'] := by
      have hdvd_int : (cond : ℤ) ∣ ((p * 1 : ℕ) : ℤ) - ((p * (u : ZMod cond).val : ℕ) : ℤ) :=
        Int.modEq_iff_dvd.mp ((Int.natCast_modEq_iff).mpr hmod_cond)
      have hdvd_mul : (p : ℤ) * (f' : ℤ) ∣ (p : ℤ) * ((1 : ℤ) - ((u : ZMod cond).val : ℤ)) := by
        refine (?_ : (p : ℤ) * (f' : ℤ) = (cond : ℤ)) ▸
          (?_ : ((p * 1 : ℕ) : ℤ) - ((p * (u : ZMod cond).val : ℕ) : ℤ) =
            (p : ℤ) * ((1 : ℤ) - ((u : ZMod cond).val : ℤ))) ▸ hdvd_int
        · exact_mod_cast (mul_comm p f').trans hf'_mul
        · push_cast
          ring
      have hdvd_f' : (f' : ℤ) ∣ (1 : ℤ) - ((u : ZMod cond).val : ℤ) :=
        (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hdvd_mul
      exact (Int.natCast_modEq_iff).mp (Int.modEq_iff_dvd.mpr hdvd_f')
    have hu_ker : u ∈ (ZMod.unitsMap (Nat.div_dvd_of_dvd hp_dvd)).ker := by
      rw [MonoidHom.mem_ker]
      ext
      change ZMod.castHom (Nat.div_dvd_of_dvd hp_dvd) (ZMod f') (u : ZMod cond) = 1
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ f').mpr hmod_f'
      conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod cond), map_natCast]
      rwa [Nat.cast_one] at hcast
    have hπ1 : π_gal τ = 1 := by
      have h1 := hno u hu_ker
      rwa [show π u = π_gal τ by simp [π, hτ_eq]] at h1
    intro y
    have hy1 : τ.restrictNormal L' y = y := by
      change (π_gal τ) y = y
      rw [hπ1, AlgEquiv.one_apply]
    exact (AlgEquiv.restrictNormal_commutes τ L' y).symm.trans (congrArg Subtype.val hy1)
  have hL'_le_F' : L' ≤ F' := by
    intro x hx
    rw [← IntermediateField.fixedField_fixingSubgroup F', IntermediateField.mem_fixedField_iff]
    intro τ hτ
    exact hfix_le hτ ⟨x, hx⟩
  let ι_F' : L →ₐ[ℚ] F' := (IntermediateField.inclusion hL'_le_F').comp ι.rangeRestrict
  have hdvd_f' : cond ∣ f' :=
    (TauCeti.ClassFieldTheory.nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd L f'
      F').mp ⟨ι_F'⟩
  have hle_f' : cond ≤ f' := Nat.le_of_dvd hf'_pos hdvd_f'
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

private theorem isArithFrobAt_restrict_algHom {L F : Type*} [Field L] [NumberField L]
    [Field F] [NumberField F] (ι : L →ₐ[ℚ] F) {P : Ideal (𝓞 F)} {σ : F ≃ₐ[ℚ] F} {τ : L ≃ₐ[ℚ] L}
    (hcomm : ∀ x : L, ι (τ x) = σ (ι x)) (hσ : IsArithFrobAt ℤ σ P) :
    IsArithFrobAt ℤ τ (P.comap (RingOfIntegers.mapRingHom ι.toRingHom)) := by
  set fO : 𝓞 L →+* 𝓞 F := RingOfIntegers.mapRingHom ι.toRingHom
  set Q : Ideal (𝓞 L) := P.comap fO
  have hunder : Q.under ℤ = P.under ℤ := by
    ext n
    simp only [Ideal.mem_comap, Q, Ideal.under]
    change fO (algebraMap ℤ (𝓞 L) n) ∈ P ↔ algebraMap ℤ (𝓞 F) n ∈ P
    rw [eq_intCast, eq_intCast, map_intCast]
  intro x
  rw [Ideal.mem_comap, map_sub, map_pow, hunder]
  have hsmul : fO (MulSemiringAction.toAlgHom ℤ (𝓞 L) τ x) =
      MulSemiringAction.toAlgHom ℤ (𝓞 F) σ (fO x) := by
    apply Subtype.ext
    change ι (τ x.1) = σ (ι x.1)
    exact hcomm x.1
  rw [hsmul]
  exact hσ (fO x)

/-- **Cyclotomic Artin Reciprocity Surjection on Abelian CM Fields**: for every abelian CM number
field `L / ℚ`, the least cyclotomic level `cond = Ideal.absNorm (abelianConductor ℚ L).finitePart`
is nonzero and admits a surjective Artin homomorphism `π : (ZMod cond)ˣ →* (L ≃ₐ[ℚ] L)` sending
`-1` to `cmConjAut L` and `ZMod.unitOfCoprime p hcop` to any arithmetic Frobenius at `Q ∣ (p)`. -/
theorem exists_cm_cyclotomic_artin_surjection (L : Type) [Field L] [NumberField L]
    [IsCMField L] [IsAbelianGalois ℚ L] :
    let cond : ℕ := Ideal.absNorm (TauCeti.ClassFieldTheory.abelianConductor ℚ L).finitePart
    ∃ (_ : NeZero cond) (π : (ZMod cond)ˣ →* (L ≃ₐ[ℚ] L)),
      Function.Surjective π ∧
      π (-1) = cmConjAut L ∧
      ∀ {p : ℕ} [Fact p.Prime] (hcop : p.Coprime cond) (Q : Ideal (𝓞 L)) [Q.IsPrime]
        [Q.LiesOver (Ideal.span {(p : ℤ)})] (τ : L ≃ₐ[ℚ] L),
        IsArithFrobAt ℤ τ Q → π (ZMod.unitOfCoprime p hcop) = τ := by
  intro cond
  obtain ⟨⟨hcond_ne, ⟨ι⟩⟩, _⟩ :=
    TauCeti.ClassFieldTheory.isLeast_absNorm_abelianConductor_finitePart L
  let instNZ : NeZero cond := ⟨hcond_ne⟩
  let F : Type := CyclotomicField cond ℚ
  let _ : IsCyclotomicExtension {cond} ℚ F := CyclotomicField.isCyclotomicExtension cond ℚ
  let _ : IsGalois ℚ F := IsCyclotomicExtension.isGalois {cond} ℚ F
  have hcond_pos : 0 < cond := Nat.pos_of_ne_zero hcond_ne
  have hrankL_ge2 : 2 ≤ Module.finrank ℚ L := by
    by_contra hlt
    have hle1 : Module.finrank ℚ L ≤ 1 := by omega
    have hcard1 : Nat.card (L ≃ₐ[ℚ] L) ≤ 1 := by
      rwa [IsGalois.card_aut_eq_finrank ℚ L]
    have hsub : Subsingleton (L ≃ₐ[ℚ] L) := Finite.card_le_one_iff_subsingleton.mp hcard1
    exact NumberField.IsCMField.complexConj_ne_one L
      (AlgEquiv.ext fun x ↦ DFunLike.congr_fun (Subsingleton.elim (cmConjAut L) 1) x)
  have hcond_ge3 : 3 ≤ cond := by
    by_contra hlt
    have htot1 : cond.totient = 1 := by
      rcases (by omega : cond = 1 ∨ cond = 2) with h | h <;> rw [h] <;> decide
    have hrankF : Module.finrank ℚ F = 1 := by
      rw [IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat hcond_pos), htot1]
    have hle_rank : Module.finrank ℚ L ≤ Module.finrank ℚ F :=
      LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) ι.injective
    omega
  let L' : IntermediateField ℚ F := ι.fieldRange
  let eLL' : L ≃ₐ[ℚ] L' := AlgEquiv.ofInjectiveField ι
  have _ : IsGalois ℚ L' := IsGalois.of_algEquiv eLL'
  let π_F : (F ≃ₐ[ℚ] F) →* (L ≃ₐ[ℚ] L) :=
    eLL'.symm.autCongr.toMonoidHom.comp (AlgEquiv.restrictNormalHom L')
  let π : (ZMod cond)ˣ →* (L ≃ₐ[ℚ] L) :=
    π_F.comp (IsCyclotomicExtension.Rat.galEquivZMod cond F).symm.toMonoidHom
  have hπ_F_comm : ∀ (σ : F ≃ₐ[ℚ] F) (x : L), ι (π_F σ x) = σ (ι x) := fun σ x ↦ by
    have h1 : eLL' (π_F σ x) = (σ.restrictNormal L') (eLL' x) := by
      change eLL' (eLL'.symm ((σ.restrictNormal L') (eLL'.symm.symm x))) =
        (σ.restrictNormal L') (eLL' x)
      rw [eLL'.apply_symm_apply, AlgEquiv.symm_symm]
    exact (congrArg Subtype.val h1).trans (AlgEquiv.restrictNormal_commutes σ L' (eLL' x))
  refine ⟨instNZ, π, ?_, ?_, ?_⟩
  · exact eLL'.symm.autCongr.surjective.comp
      ((AlgEquiv.restrictNormalHom_surjective F).comp (MulEquiv.surjective _))
  · let c_F : F ≃ₐ[ℚ] F := (IsCyclotomicExtension.Rat.galEquivZMod cond F).symm (-1)
    let ζ : F := IsCyclotomicExtension.zeta cond ℚ F
    have hζ : IsPrimitiveRoot ζ cond := IsCyclotomicExtension.zeta_spec cond ℚ F
    let φ₀ : F →+* ℂ := Classical.arbitrary (F →+* ℂ)
    let ψ₀ : L →+* ℂ := φ₀.comp ι.toRingHom
    have hc_ζ : c_F ζ = ζ⁻¹ := by
      have hspec := (hζ.autToPow_spec ℚ c_F).symm
      have hu_eq : hζ.autToPow ℚ c_F = -1 :=
        MulEquiv.apply_symm_apply (IsCyclotomicExtension.Rat.galEquivZMod cond F) (-1)
      have hspec' : c_F ζ = ζ ^ ((-1 : (ZMod cond)ˣ) : ZMod cond).val := by
        rwa [hu_eq] at hspec
      let _ : Fact (1 < cond) := ⟨by omega⟩
      have hval : ((-1 : (ZMod cond)ˣ) : ZMod cond).val = cond - 1 := by
        change (-1 : ZMod cond).val = cond - 1
        rw [ZMod.neg_val, ZMod.val_one cond]
        have hne : (1 : ZMod cond) ≠ 0 := by
          intro h0
          have hdvd1 : cond ∣ 1 :=
            (ZMod.natCast_eq_zero_iff 1 cond).mp (Nat.cast_one.trans h0)
          have hle1 : cond ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd1
          omega
        simp [hne]
      rw [hspec', hval]
      apply mul_left_cancel₀ (hζ.ne_zero hcond_ne)
      rw [mul_inv_cancel₀ (hζ.ne_zero hcond_ne), ← pow_succ',
        show cond - 1 + 1 = cond by omega, hζ.pow_eq_one]
    have hφ_ζ : φ₀ (c_F ζ) = star (φ₀ ζ) := by
      have hn : ‖φ₀ ζ‖ ^ cond = 1 := by
        rw [← norm_pow, ← map_pow, hζ.pow_eq_one, map_one, norm_one]
      have hn1 : ‖φ₀ ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hcond_ne).mp hn
      have hmul : star (φ₀ ζ) * φ₀ ζ = 1 := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_eq_one,
          Complex.normSq_eq_norm_sq, hn1, one_pow]
      rw [hc_ζ, map_inv₀]
      exact (eq_inv_of_mul_eq_one_left hmul).symm
    let M_conj : Subalgebra ℚ F :=
      { carrier := {y : F | φ₀ (c_F y) = star (φ₀ y)}
        zero_mem' := by simp
        one_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change φ₀ (c_F a) = star (φ₀ a) at ha
          change φ₀ (c_F b) = star (φ₀ b) at hb
          change φ₀ (c_F (a + b)) = star (φ₀ (a + b))
          rw [map_add c_F, map_add φ₀, map_add φ₀, star_add, ha, hb]
        mul_mem' := fun {a b} ha hb ↦ by
          change φ₀ (c_F a) = star (φ₀ a) at ha
          change φ₀ (c_F b) = star (φ₀ b) at hb
          change φ₀ (c_F (a * b)) = star (φ₀ (a * b))
          rw [map_mul c_F, map_mul φ₀, map_mul φ₀, star_mul, ha, hb, mul_comm]
        algebraMap_mem' := fun q ↦ by simp }
    have hM_top : M_conj = ⊤ := by
      rw [eq_top_iff, ← IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := cond) hζ,
        Algebra.adjoin_le_iff]
      rintro y rfl
      exact hφ_ζ
    refine AlgEquiv.ext fun x ↦ ψ₀.injective ?_
    have h1 : ψ₀ (π (-1) x) = φ₀ (c_F (ι x)) := by
      change φ₀ (ι (π_F c_F x)) = φ₀ (c_F (ι x))
      rw [hπ_F_comm]
    have h2 : φ₀ (c_F (ι x)) = star (ψ₀ x) :=
      (hM_top.symm ▸ Algebra.mem_top : ι x ∈ M_conj)
    have h3 : ψ₀ (cmConjAut L x) = star (ψ₀ x) := by
      rw [cmConjAut_apply, RCLike.star_def, NumberField.IsCMField.complexEmbedding_complexConj]
    exact h1.trans (h2.trans h3.symm)
  · intro p hp_fact hcop Q hQ_prime hQ_over τ hτ
    have hp : p.Prime := Fact.out
    have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
      (p := Ideal.span {(p : ℤ)}) (by simpa using hp.ne_zero) Q
    let 𝔭 : HeightOneSpectrum (𝓞 ℚ) :=
      ⟨Q.under (𝓞 ℚ), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 ℚ) hQ_ne_bot⟩
    let _ : Q.LiesOver 𝔭.asIdeal := Ideal.over_under Q
    have hnorm_𝔭 : Ideal.absNorm 𝔭.asIdeal = p := by
      rw [Ideal.absNorm_under_ringOfIntegers_rat, ← Q.over_def (Ideal.span {(p : ℤ)}),
        Ideal.absNorm_span_singleton]
      simp
    have hnot_supp : 𝔭 ∉ (TauCeti.ClassFieldTheory.abelianConductor ℚ L).support := by
      intro hmem
      have hdvd_fin : 𝔭.asIdeal ∣ (TauCeti.ClassFieldTheory.abelianConductor ℚ L).finitePart :=
        (TauCeti.GlobalNumberFields.Modulus.mem_support_iff _ _).mp hmem
      have hdvd_norm : p ∣ cond := by
        rw [← hnorm_𝔭]
        exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd_fin)
      exact hp.coprime_iff_not_dvd.mp hcop hdvd_norm
    have _ : Algebra.IsUnramifiedAt (𝓞 ℚ) Q :=
      (TauCeti.ClassFieldTheory.isAdmissibleModulus_abelianConductor ℚ
        L).isUnramifiedAt_of_notMem_support hnot_supp ⟨Q, inferInstance, hQ_ne_bot⟩
    let _ : NumberField L' := NumberField.of_intermediateField L'
    let Q' : Ideal (𝓞 L') := Q.comap (RingOfIntegers.mapAlgEquiv eLL').symm.toRingHom
    have _ : Q'.IsPrime := Ideal.comap_isPrime _ Q
    have hInt : Algebra.IsIntegral (𝓞 L') (𝓞 F) := Algebra.IsIntegral.of_finite (𝓞 L') (𝓞 F)
    obtain ⟨P_F, _, hPF_prime, hPF_under⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral Q' (⊥ : Ideal (𝓞 F))
        (by
          rw [Ideal.under, Ideal.comap_bot_of_injective (algebraMap (𝓞 L') (𝓞 F))]
          · exact bot_le
          · intro a b hab
            apply Subtype.ext
            apply Subtype.ext
            exact congrArg (fun z : 𝓞 F ↦ (z : F)) hab)
    let _ : P_F.IsPrime := hPF_prime
    let _ : P_F.LiesOver Q' := ⟨hPF_under.symm⟩
    have hQ'_under : Q'.under ℤ = Q.under ℤ := by
      ext n
      simp only [Q', Ideal.under, Ideal.mem_comap]
      change ((RingOfIntegers.mapAlgEquiv eLL').symm (algebraMap ℤ (𝓞 L') n)) ∈ Q ↔
        algebraMap ℤ (𝓞 L) n ∈ Q
      rw [eq_intCast, eq_intCast, map_intCast]
    have hQ'_over_p : Q'.LiesOver (Ideal.span {(p : ℤ)}) :=
      ⟨(Q.over_def (Ideal.span {(p : ℤ)})).trans hQ'_under.symm⟩
    let _ : Q'.LiesOver (Ideal.span {(p : ℤ)}) := hQ'_over_p
    let _ : P_F.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans P_F Q' _
    let σ_F : F ≃ₐ[ℚ] F :=
      (IsCyclotomicExtension.Rat.galEquivZMod cond F).symm (ZMod.unitOfCoprime p hcop)
    have hσ_F : IsArithFrobAt ℤ σ_F P_F :=
      (TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime hcop P_F σ_F).mpr
        (MulEquiv.apply_symm_apply _ _)
    have hcomap_eq : P_F.comap (RingOfIntegers.mapRingHom ι.toRingHom) = Q := by
      have hPF_comap : P_F.comap (algebraMap (𝓞 L') (𝓞 F)) = Q' := hPF_under
      ext x
      rw [Ideal.mem_comap]
      have hmap_eq : RingOfIntegers.mapRingHom ι.toRingHom x =
          algebraMap (𝓞 L') (𝓞 F) (RingOfIntegers.mapAlgEquiv eLL' x) := by
        apply Subtype.ext
        rfl
      rw [hmap_eq, ← Ideal.mem_comap, hPF_comap]
      simp only [Q', Ideal.mem_comap]
      change (RingOfIntegers.mapAlgEquiv eLL').symm (RingOfIntegers.mapAlgEquiv eLL' x) ∈ Q ↔
        x ∈ Q
      rw [AlgEquiv.symm_apply_apply]
    have hπ_frob : IsArithFrobAt ℤ (π (ZMod.unitOfCoprime p hcop)) Q := by
      rw [← hcomap_eq]
      exact isArithFrobAt_restrict_algHom ι (hπ_F_comm σ_F) hσ_F
    exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt
      ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ Q).mpr hπ_frob)
      ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ Q).mpr hτ)

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KroneckerConductor
