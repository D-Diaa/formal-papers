/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.HasseOrdinaryLocus
public import PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.IgusaDiamondAction
public import PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.KatzPadicRing

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-!
# Split Ordinary Igusa Tower Realization and Katz Weight Congruences

This module constructs the concrete split ordinary Igusa tower `splitOrdinaryIgusaTower` over
`OrdinaryBaseRing R p A m` for any `p`-torsion-free ring `R`, and proves Katz's `p`-adic
weight congruence theorem on `KatzModularRing T` for any `T : PadicIgusaTower p`:

* **Odd prime `p`**: if `f₁, f₂ ∈ V` have integer weights `k₁, k₂ : ℤ` with `f₁ ≡ f₂ (mod p^m V)`
  (`1 ≤ m`) and `proj 1 f₁ ≠ 0` (`f₁ ∉ p V`), then `(p - 1) p^{m - 1} ∣ (k₁ - k₂)`.
* **Prime `p = 2`**: if `f₁, f₂ ∈ V` have integer weights `k₁, k₂ : ℤ` with `f₁ ≡ f₂ (mod 2^m V)`
  (`2 ≤ m`) and `proj 1 f₁ ≠ 0` (`f₁ ∉ 2 V`), then `2^{m - 2} ∣ (k₁ - k₂)` and `2 ∣ (k₁ - k₂)`.

## Main definitions

* `PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.KatzWeightCongruence`:
  * `splitOrdinaryIgusaTower`: concrete realization of `PadicIgusaTower p` over
    `OrdinaryBaseRing R p A m` when `p` is regular in `R`.

## Main results

* `katz_weight_congruence_odd`: weight congruence modulo `(p - 1) p^{m - 1}` for odd primes `p`.
* `katz_weight_congruence_two`: weight congruence modulo `2^{m - 2}` and `2` for `p = 2`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular Functions of
  One Variable III*, Lecture Notes in Math. 350, Springer, 1973, 69–190.
* N. M. Katz, *Higher congruences between modular forms*, Ann. of Math. (2) 101 (1975), 332–367.
* J.-P. Serre, *Formes modulaires et fonctions zêta `p`-adiques*, Lecture Notes in Math. 350,
  Springer, 1973, 191–268.
-/

public section

namespace PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.KatzWeightCongruence

open HasseOrdinaryLocus IgusaDiamondAction KatzPadicRing

/-! ### 1. Split Ordinary Igusa Tower over `OrdinaryBaseRing` -/

section SplitOrdinaryTower

private lemma modPowQuot_ker_transition {R : Type*} [CommRing R] (p : ℕ) {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) (x : ModPowQuot R p m₂) :
    modPowTransition R p h x = 0 ↔ x ∈ Ideal.span {(p : ModPowQuot R p m₂) ^ m₁} := by
  obtain ⟨r, rfl⟩ := modPowMk_surjective R p m₂ x
  rw [modPowTransition_mk]
  constructor
  · intro hx
    rw [modPowMk_eq_zero_iff] at hx
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hx
    refine Ideal.mem_span_singleton.mpr ⟨modPowMk R p m₂ s, ?_⟩
    rw [← map_natCast (modPowMk R p m₂), ← map_pow, ← map_mul, hs]
  · intro hx
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hx
    rw [← modPowTransition_mk R p h, hq, map_mul, map_pow, map_natCast, natCast_pow_modPowMk,
      zero_mul]

private lemma modPowQuot_p_flat {R : Type*} [CommRing R] {p : ℕ} (hp_reg : IsSMulRegular R (p : R))
    {m k : ℕ} (hk : k ≤ m) (x : ModPowQuot R p m)
    (hx : (p : ModPowQuot R p m) ^ k * x = 0) :
    x ∈ Ideal.span {(p : ModPowQuot R p m) ^ (m - k)} := by
  obtain ⟨r, rfl⟩ := modPowMk_surjective R p m x
  have hx' : modPowMk R p m ((p : R) ^ k * r) = 0 := by
    simpa [map_mul, map_pow, map_natCast] using hx
  rw [modPowMk_eq_zero_iff] at hx'
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hx'
  have hpow : (p : R) ^ m = (p : R) ^ k * (p : R) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow, mul_assoc] at hs
  have hreg_k : IsSMulRegular R ((p : R) ^ k) := hp_reg.pow k
  have hr : r = (p : R) ^ (m - k) * s := hreg_k hs
  refine Ideal.mem_span_singleton.mpr ⟨modPowMk R p m s, ?_⟩
  rw [← map_natCast (modPowMk R p m), ← map_pow, ← map_mul, hr]

private lemma ordinaryBaseRing_transition_ker {R : Type*} [CommRing R] (p : ℕ) (A : R)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : OrdinaryBaseRing R p A m₂) :
    ordinaryBaseTransition R p A h x = 0 ↔
      x ∈ Ideal.span {(p : OrdinaryBaseRing R p A m₂) ^ m₁} := by
  constructor
  · intro hx
    obtain ⟨e, y, hy⟩ := IsLocalization.Away.surj (modPowMk R p m₂ A) x
    have hy' : ordinaryBaseTransition R p A h (algebraMap (ModPowQuot R p m₂) _ y) = 0 := by
      rw [← hy, map_mul, hx, zero_mul]
    rw [ordinaryBaseTransition_algebraMap] at hy'
    have hzero : (0 : OrdinaryBaseRing R p A m₁) =
        algebraMap (ModPowQuot R p m₁) _ 0 := (map_zero _).symm
    rw [hzero] at hy'
    obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (modPowMk R p m₁ A))
        (OrdinaryBaseRing R p A m₁)).mp hy'
    simp only [mul_zero] at hj
    have hj' : modPowTransition R p h ((modPowMk R p m₂ A) ^ j * y) = 0 := by
      simpa [map_mul, map_pow, modPowTransition_mk] using hj
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ((modPowQuot_ker_transition p h _).mp hj')
    have hmul : x * algebraMap (ModPowQuot R p m₂) _ ((modPowMk R p m₂ A) ^ (e + j)) =
        (p : OrdinaryBaseRing R p A m₂) ^ m₁ *
          algebraMap (ModPowQuot R p m₂) _ q := by
      calc
        x * algebraMap (ModPowQuot R p m₂) _ ((modPowMk R p m₂ A) ^ (e + j))
          = (x * (algebraMap (ModPowQuot R p m₂) _ (modPowMk R p m₂ A)) ^ e) *
              algebraMap (ModPowQuot R p m₂) _ ((modPowMk R p m₂ A) ^ j) := by
                rw [pow_add, map_mul, map_pow, map_pow, mul_assoc]
        _ = algebraMap (ModPowQuot R p m₂) _ (y * (modPowMk R p m₂ A) ^ j) := by
              rw [hy, ← map_mul]
        _ = (p : OrdinaryBaseRing R p A m₂) ^ m₁ * algebraMap (ModPowQuot R p m₂) _ q := by
              rw [mul_comm y, hq, map_mul, map_pow, map_natCast]
    let u := ordinaryHasseUnit R p A m₂
    have hu : (u : OrdinaryBaseRing R p A m₂) =
        algebraMap (ModPowQuot R p m₂) _ (modPowMk R p m₂ A) := by
      rw [coe_ordinaryHasseUnit, ordinaryBaseStructureMap_apply]
    refine Ideal.mem_span_singleton.mpr
      ⟨((u⁻¹ : (OrdinaryBaseRing R p A m₂)ˣ) : OrdinaryBaseRing R p A m₂) ^ (e + j) *
        algebraMap (ModPowQuot R p m₂) _ q, ?_⟩
    calc
      x = x * ((u : OrdinaryBaseRing R p A m₂) ^ (e + j) *
          ((u⁻¹ : (OrdinaryBaseRing R p A m₂)ˣ) : OrdinaryBaseRing R p A m₂) ^ (e + j)) := by
            rw [← mul_pow, Units.mul_inv, one_pow, mul_one]
      _ = (x * algebraMap (ModPowQuot R p m₂) _ ((modPowMk R p m₂ A) ^ (e + j))) *
          ((u⁻¹ : (OrdinaryBaseRing R p A m₂)ˣ) : OrdinaryBaseRing R p A m₂) ^ (e + j) := by
            rw [hu, ← map_pow, mul_assoc]
      _ = (p : OrdinaryBaseRing R p A m₂) ^ m₁ *
          (((u⁻¹ : (OrdinaryBaseRing R p A m₂)ˣ) : OrdinaryBaseRing R p A m₂) ^ (e + j) *
            algebraMap (ModPowQuot R p m₂) _ q) := by
            rw [hmul]
            ring
  · intro hx
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_pow, map_natCast, natCast_pow_eq_zero_ordinaryBaseRing, zero_mul]

private lemma ordinaryBaseRing_p_flat {R : Type*} [CommRing R] {p : ℕ}
    (hp_reg : IsSMulRegular R (p : R)) (A : R) {m k : ℕ} (hk : k ≤ m)
    (x : OrdinaryBaseRing R p A m) (hx : (p : OrdinaryBaseRing R p A m) ^ k * x = 0) :
    x ∈ Ideal.span {(p : OrdinaryBaseRing R p A m) ^ (m - k)} := by
  obtain ⟨e, y, hy⟩ := IsLocalization.Away.surj (modPowMk R p m A) x
  have h0 : algebraMap (ModPowQuot R p m) (OrdinaryBaseRing R p A m)
      ((p : ModPowQuot R p m) ^ k * y) = 0 := by
    rw [map_mul, map_pow, map_natCast, ← hy, ← mul_assoc, hx, zero_mul]
  rw [show (0 : OrdinaryBaseRing R p A m) = algebraMap (ModPowQuot R p m) _ 0 by simp] at h0
  obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers (modPowMk R p m A))
      (OrdinaryBaseRing R p A m)).mp h0
  simp only [mul_zero] at hj
  have hj' : (p : ModPowQuot R p m) ^ k * ((modPowMk R p m A) ^ j * y) = 0 := by
    simpa [mul_left_comm, mul_assoc] using hj
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (modPowQuot_p_flat hp_reg hk _ hj')
  let u := ordinaryHasseUnit R p A m
  have hu : (u : OrdinaryBaseRing R p A m) =
      algebraMap (ModPowQuot R p m) _ (modPowMk R p m A) := by
    rw [coe_ordinaryHasseUnit, ordinaryBaseStructureMap_apply]
  refine Ideal.mem_span_singleton.mpr
    ⟨((u⁻¹ : (OrdinaryBaseRing R p A m)ˣ) : OrdinaryBaseRing R p A m) ^ (e + j) *
      algebraMap (ModPowQuot R p m) _ q, ?_⟩
  have hmul : x * algebraMap (ModPowQuot R p m) _ ((modPowMk R p m A) ^ (e + j)) =
      (p : OrdinaryBaseRing R p A m) ^ (m - k) * algebraMap (ModPowQuot R p m) _ q := by
    calc
      x * algebraMap (ModPowQuot R p m) _ ((modPowMk R p m A) ^ (e + j))
        = (x * (algebraMap (ModPowQuot R p m) _ (modPowMk R p m A)) ^ e) *
            algebraMap (ModPowQuot R p m) _ ((modPowMk R p m A) ^ j) := by
              rw [pow_add, map_mul, map_pow, map_pow, mul_assoc]
      _ = algebraMap (ModPowQuot R p m) _ (y * (modPowMk R p m A) ^ j) := by
            rw [hy, ← map_mul]
      _ = (p : OrdinaryBaseRing R p A m) ^ (m - k) * algebraMap (ModPowQuot R p m) _ q := by
            rw [mul_comm y, hq, map_mul, map_pow, map_natCast]
  calc
    x = x * ((u : OrdinaryBaseRing R p A m) ^ (e + j) *
        ((u⁻¹ : (OrdinaryBaseRing R p A m)ˣ) : OrdinaryBaseRing R p A m) ^ (e + j)) := by
          rw [← mul_pow, Units.mul_inv, one_pow, mul_one]
    _ = (x * algebraMap (ModPowQuot R p m) _ ((modPowMk R p m A) ^ (e + j))) *
        ((u⁻¹ : (OrdinaryBaseRing R p A m)ˣ) : OrdinaryBaseRing R p A m) ^ (e + j) := by
          rw [hu, ← map_pow, mul_assoc]
    _ = (p : OrdinaryBaseRing R p A m) ^ (m - k) *
        (((u⁻¹ : (OrdinaryBaseRing R p A m)ˣ) : OrdinaryBaseRing R p A m) ^ (e + j) *
          algebraMap (ModPowQuot R p m) _ q) := by
          rw [hmul]
          ring

/-- Concrete realization of `PadicIgusaTower p` over `OrdinaryBaseRing R p A m` via
the split `(ZMod (p^n))ˣ`-torsor coordinate rings `(ZMod (p^n))ˣ → OrdinaryBaseRing R p A m`. -/
noncomputable def splitOrdinaryIgusaTower (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    (A : R) (hp_reg : IsSMulRegular R (p : R)) : PadicIgusaTower p where
  base m := OrdinaryBaseRing R p A m
  ring n m := (ZMod (p ^ n))ˣ → OrdinaryBaseRing R p A m
  baseCommRing m := inferInstance
  ringCommRing n m := Pi.commRing
  ringAlgebra n m := Pi.algebra _ _
  baseTrans h := ordinaryBaseTransition R p A h
  baseTrans_self m := ordinaryBaseTransition_self R p A m
  baseTrans_comp h₁₂ h₂₃ := ordinaryBaseTransition_comp R p A h₁₂ h₂₃
  baseTrans_surjective h := ordinaryBaseTransition_surjective R p A h
  base_natCast_pow_eq_zero m := natCast_pow_eq_zero_ordinaryBaseRing R p A m
  baseTrans_ker h x := ordinaryBaseRing_transition_ker p A h x
  base_p_flat hk x hx := ordinaryBaseRing_p_flat hp_reg A hk x hx
  horiz h :=
    { toFun := fun f u ↦ f (zmodPowUnitsMap p h u)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  horiz_self n m := by
    ext f u
    simp [zmodPowUnitsMap_self]
  horiz_comp h₁₂ h₂₃ := by
    ext f u
    change f (zmodPowUnitsMap p h₁₂ (zmodPowUnitsMap p h₂₃ u)) =
      f (zmodPowUnitsMap p (h₁₂.trans h₂₃) u)
    rw [← MonoidHom.comp_apply, zmodPowUnitsMap_comp]
  horiz_injective h f g hfg := by
    ext u
    obtain ⟨v, rfl⟩ := zmodPowUnitsMap_surjective p h u
    exact congrFun hfg v
  vert h :=
    { toFun := fun f u ↦ ordinaryBaseTransition R p A h (f u)
      map_one' := by ext u; exact map_one _
      map_mul' := fun _ _ ↦ by ext u; exact map_mul _ _ _
      map_zero' := by ext u; exact map_zero _
      map_add' := fun _ _ ↦ by ext u; exact map_add _ _ _ }
  vert_self n m := by
    ext f u
    simp [ordinaryBaseTransition_self]
  vert_comp h₁₂ h₂₃ := by
    ext f u
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk]
    rw [← RingHom.comp_apply, ordinaryBaseTransition_comp]
  vert_surjective h g := by
    choose lift hlift using fun u ↦ ordinaryBaseTransition_surjective R p A h (g u)
    exact ⟨lift, funext hlift⟩
  vert_algebraMap h b := by
    ext u
    rfl
  vert_horiz hn hm x := by
    ext u
    rfl
  vert_ker h x := by
    constructor
    · intro hx
      have hpt : ∀ u : (ZMod (p ^ _))ˣ,
          ∃ q : OrdinaryBaseRing R p A _, x u = (p : OrdinaryBaseRing R p A _) ^ _ * q := fun u ↦
        Ideal.mem_span_singleton.mp
          ((ordinaryBaseRing_transition_ker p A h (x u)).mp (congrFun hx u))
      choose q hq using hpt
      exact Ideal.mem_span_singleton.mpr ⟨q, funext hq⟩
    · intro hx
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
      ext u
      simp [natCast_pow_eq_zero_ordinaryBaseRing]
  ring_p_flat hk x hx := by
    have hpt : ∀ u : (ZMod (p ^ _))ˣ,
        ∃ q : OrdinaryBaseRing R p A _, x u = (p : OrdinaryBaseRing R p A _) ^ (_ - _) * q :=
      fun u ↦ Ideal.mem_span_singleton.mp
        (ordinaryBaseRing_p_flat hp_reg A hk (x u) (congrFun hx u))
    choose q hq using hpt
    exact Ideal.mem_span_singleton.mpr ⟨q, funext hq⟩
  algebraMap_injective n m b₁ b₂ h := congrFun h 1
  diamond n m :=
    { toFun := fun a ↦
        { toFun := fun f u ↦ f (a * u)
          invFun := fun f u ↦ f (a⁻¹ * u)
          left_inv := fun f ↦ by ext u; simp [← mul_assoc]
          right_inv := fun f ↦ by ext u; simp [← mul_assoc]
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
      map_one' := by ext f u; simp
      map_mul' := fun a b ↦ by
        ext f u
        change f (a * b * u) = f (b * (a * u))
        rw [mul_assoc, mul_left_comm a b u] }
  diamond_horiz h a x := by
    ext u
    change x (zmodPowUnitsMap p h (a * u)) = x (zmodPowUnitsMap p h a * zmodPowUnitsMap p h u)
    rw [map_mul]
  diamond_vert h a x := rfl
  diamond_invariant_iff x := by
    constructor
    · intro hx
      refine ⟨x 1, funext fun u ↦ ?_⟩
      have hu : x (u * 1) = x 1 := congrFun (hx u) 1
      simpa using hu.symm
    · rintro ⟨b, rfl⟩ a
      ext u
      rfl

end SplitOrdinaryTower

/-! ### 2. Lifting-the-Exponent Lemmas and Katz Weight Congruences -/

section WeightCongruences

private lemma prime_dvd_choose_pow_mul {p r j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 2 ≤ j) :
    p ^ (r + 3) ∣ p.choose j * (p ^ (r + 1)) ^ j := by
  have hj3 : 3 ≤ j ∨ j = 2 := by omega
  rcases hj3 with hj3 | rfl
  · have hpow : r + 3 ≤ (r + 1) * j := by nlinarith
    have hdvd : p ^ (r + 3) ∣ (p ^ (r + 1)) ^ j := by
      rw [← pow_mul]
      exact pow_dvd_pow p hpow
    exact hdvd.trans (dvd_mul_left _ _)
  · have h2p : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
    have hch : p ∣ p.choose 2 := hp.dvd_choose (by omega) (by omega) (le_refl p)
    have hexp : p ^ (r + 3) ∣ p * (p ^ (r + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_succ']
      exact pow_dvd_pow p (by omega)
    exact hexp.trans (mul_dvd_mul_right hch _)

private lemma one_add_prime_pow_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (r : ℕ) :
    ∃ c : ℕ, (1 + p) ^ (p ^ r) = 1 + p ^ (r + 1) + p ^ (r + 2) * c := by
  induction r with
  | zero =>
    refine ⟨0, by simp [add_comm]⟩
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    let t := 1 + p * c
    have hbase : (1 + p) ^ (p ^ r) = 1 + p ^ (r + 1) * t := by
      rw [hc]
      dsimp [t]
      ring
    rw [pow_succ, pow_mul, hbase, add_comm 1 (p ^ (r + 1) * t), add_pow]
    simp only [Nat.cast_id]
    have hp_ge1 : 1 ≤ p := hp.pos
    have hsplit : ∑ m ∈ Finset.range (p + 1),
        (p ^ (r + 1) * t) ^ m * 1 ^ (p - m) * p.choose m =
        1 + p * (p ^ (r + 1) * t) +
        ∑ m ∈ Finset.Ico 2 (p + 1), (p ^ (r + 1) * t) ^ m * p.choose m := by
      rw [Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 2) (by omega : 2 ≤ p + 1)]
      have h02 : ∑ m ∈ Finset.Ico 0 2, (p ^ (r + 1) * t) ^ m * 1 ^ (p - m) * p.choose m =
          1 + p * (p ^ (r + 1) * t) := by
        rw [show Finset.Ico 0 2 = {0, 1} by decide]
        rw [Finset.sum_pair (by decide)]
        simp [mul_comm]
      rw [h02]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ by simp
    rw [hsplit]
    have hdvd_sum : p ^ (r + 3) ∣
        ∑ m ∈ Finset.Ico 2 (p + 1), (p ^ (r + 1) * t) ^ m * p.choose m := by
      refine Finset.dvd_sum fun m hm ↦ ?_
      have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
      have h1 := prime_dvd_choose_pow_mul hp hp2 (r := r) hm2
      rw [mul_pow]
      rw [mul_comm (p.choose m)] at h1
      calc
        p ^ (r + 3) ∣ (p ^ (r + 1)) ^ m * p.choose m := h1
        _ ∣ (p ^ (r + 1)) ^ m * t ^ m * p.choose m := by
          rw [mul_assoc, mul_comm (t ^ m), ← mul_assoc]
          exact dvd_mul_right _ _
    obtain ⟨S, hS⟩ := hdvd_sum
    refine ⟨c + S, ?_⟩
    rw [hS]
    dsimp [t]
    have hp_exp : p * (p ^ (r + 1) * (1 + p * c)) = p ^ (r + 2) + p ^ (r + 3) * c := by
      calc
        p * (p ^ (r + 1) * (1 + p * c)) = p * p ^ (r + 1) + (p * p * p ^ (r + 1)) * c := by ring
        _ = p ^ (r + 2) + p ^ (r + 3) * c := by
          rw [← pow_succ', show p * p * p ^ (r + 1) = p ^ (r + 3) by
            rw [← pow_two, ← pow_add]; ring_nf]
    rw [hp_exp]
    ring

private lemma prime_pow_dvd_of_one_add_prime_pow_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ (m k : ℕ), p ^ m ∣ ((1 + p) ^ k - 1) → p ^ (m - 1) ∣ k := by
  intro m
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hk
    rcases m with _ | m
    · simp
    · have hk_prev : p ^ (m + 1) ∣ ((1 + p) ^ k - 1) :=
        (pow_dvd_pow p (Nat.le_succ _)).trans hk
      have hdiv_prev : p ^ m ∣ k := ih k hk_prev
      obtain ⟨q, rfl⟩ := hdiv_prev
      obtain ⟨c, hc⟩ := one_add_prime_pow_prime_pow hp hp2 m
      let u := 1 + p * c
      have hbase : (1 + p) ^ (p ^ m) = 1 + p ^ (m + 1) * u := by
        rw [hc]; dsimp [u]; ring
      rw [pow_mul, hbase, add_comm 1 (p ^ (m + 1) * u), add_pow] at hk
      simp only [Nat.cast_id] at hk
      rcases q with _ | q
      · simp
      · have hsplit : ∑ j ∈ Finset.range (q + 1 + 1),
            (p ^ (m + 1) * u) ^ j * 1 ^ (q + 1 - j) * (q + 1).choose j =
            1 + (q + 1) * (p ^ (m + 1) * u) +
            ∑ j ∈ Finset.Ico 2 (q + 2), (p ^ (m + 1) * u) ^ j * (q + 1).choose j := by
          rw [Finset.range_eq_Ico,
            ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 2) (by omega : 2 ≤ q + 2)]
          have h02 : ∑ j ∈ Finset.Ico 0 2,
              (p ^ (m + 1) * u) ^ j * 1 ^ (q + 1 - j) * (q + 1).choose j =
              1 + (q + 1) * (p ^ (m + 1) * u) := by
            rw [show Finset.Ico 0 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
            simp [mul_comm]
          rw [h02]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by simp
        rw [hsplit, add_assoc 1, Nat.add_sub_cancel_left] at hk
        have hdvd_tail : p ^ (m + 2) ∣
            ∑ j ∈ Finset.Ico 2 (q + 2), (p ^ (m + 1) * u) ^ j * (q + 1).choose j := by
          refine Finset.dvd_sum fun j hj ↦ ?_
          have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
          have hpow : m + 2 ≤ (m + 1) * j := by nlinarith
          have hd : p ^ (m + 2) ∣ (p ^ (m + 1)) ^ j := by
            rw [← pow_mul]; exact pow_dvd_pow p hpow
          rw [mul_pow]
          exact hd.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
        have hdvd_lin : p ^ (m + 2) ∣ (q + 1) * (p ^ (m + 1) * u) :=
          (Nat.dvd_add_left hdvd_tail).mp hk
        have hlin_eq : p ^ (m + 1) * ((q + 1) * u) = (q + 1) * (p ^ (m + 1) * u) := by ring
        have hpow_eq : p ^ (m + 2) = p ^ (m + 1) * p := pow_succ p (m + 1)
        rw [← hlin_eq, hpow_eq] at hdvd_lin
        have hp_dvd : p ∣ (q + 1) * u :=
          Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hdvd_lin
        have hcop_u : Nat.Coprime p u := by
          dsimp [u]
          refine hp.coprime_iff_not_dvd.mpr fun hpu ↦ ?_
          have hp1 : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_right p c)).mp hpu
          exact hp.not_dvd_one hp1
        have hp_dvd_q : p ∣ (q + 1) := hcop_u.dvd_of_dvd_mul_right hp_dvd
        obtain ⟨q', hq'⟩ := hp_dvd_q
        rw [hq']
        change p ^ (m + 1) ∣ p ^ m * (p * q')
        exact ⟨q', by rw [pow_succ']; ring⟩

private lemma two_pow_five_pow_two_pow (r : ℕ) :
    ∃ c : ℕ, 5 ^ (2 ^ r) = 1 + 2 ^ (r + 2) + 2 ^ (r + 3) * c := by
  induction r with
  | zero => exact ⟨0, by norm_num⟩
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    let t := 1 + 2 * c
    have hbase : 5 ^ (2 ^ r) = 1 + 2 ^ (r + 2) * t := by
      rw [hc]; dsimp [t]; ring
    rw [pow_succ, pow_mul, hbase]
    have hexp : (1 + 2 ^ (r + 2) * t) ^ 2 =
        1 + 2 ^ (r + 3) * t + 2 ^ (r + 4) * (2 ^ r * t ^ 2) := by
      have h2 : 2 * 2 ^ (r + 2) = 2 ^ (r + 3) := by
        rw [mul_comm, ← pow_succ]
      have h4 : (2 ^ (r + 2)) ^ 2 = 2 ^ (r + 4) * 2 ^ r := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      calc
        (1 + 2 ^ (r + 2) * t) ^ 2 = 1 + 2 * 2 ^ (r + 2) * t + (2 ^ (r + 2)) ^ 2 * t ^ 2 := by ring
        _ = 1 + 2 ^ (r + 3) * t + 2 ^ (r + 4) * (2 ^ r * t ^ 2) := by
          rw [h2, h4]; ring
    rw [hexp]
    refine ⟨c + 2 ^ r * t ^ 2, ?_⟩
    have h34 : 2 ^ (r + 4) = 2 ^ (r + 3) * 2 := pow_succ 2 (r + 3)
    have h3 : 2 ^ (r + 3) * t = 2 ^ (r + 3) + 2 ^ (r + 4) * c := by
      dsimp [t]
      rw [h34]
      ring
    rw [h3]
    ring

private lemma two_pow_dvd_of_five_pow_dvd :
    ∀ (m k : ℕ), 2 ^ m ∣ (5 ^ k - 1) → 2 ^ (m - 2) ∣ k := by
  intro m
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hk
    rcases m with _ | _ | m
    · simp
    · simp
    · have hk_prev : 2 ^ (m + 2) ∣ (5 ^ k - 1) :=
        (pow_dvd_pow 2 (Nat.le_succ _)).trans hk
      have hdiv_prev : 2 ^ m ∣ k := ih k hk_prev
      obtain ⟨q, rfl⟩ := hdiv_prev
      obtain ⟨c, hc⟩ := two_pow_five_pow_two_pow m
      let u := 1 + 2 * c
      have hbase : 5 ^ (2 ^ m) = 1 + 2 ^ (m + 2) * u := by
        rw [hc]; dsimp [u]; ring
      rw [pow_mul, hbase, add_comm 1 (2 ^ (m + 2) * u), add_pow] at hk
      simp only [Nat.cast_id] at hk
      rcases q with _ | q
      · simp
      · have hsplit : ∑ j ∈ Finset.range (q + 1 + 1),
            (2 ^ (m + 2) * u) ^ j * 1 ^ (q + 1 - j) * (q + 1).choose j =
            1 + (q + 1) * (2 ^ (m + 2) * u) +
            ∑ j ∈ Finset.Ico 2 (q + 2), (2 ^ (m + 2) * u) ^ j * (q + 1).choose j := by
          rw [Finset.range_eq_Ico,
            ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 2) (by omega : 2 ≤ q + 2)]
          have h02 : ∑ j ∈ Finset.Ico 0 2,
              (2 ^ (m + 2) * u) ^ j * 1 ^ (q + 1 - j) * (q + 1).choose j =
              1 + (q + 1) * (2 ^ (m + 2) * u) := by
            rw [show Finset.Ico 0 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
            simp [mul_comm]
          rw [h02]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by simp
        rw [hsplit, add_assoc 1, Nat.add_sub_cancel_left] at hk
        have hdvd_tail : 2 ^ (m + 3) ∣
            ∑ j ∈ Finset.Ico 2 (q + 2), (2 ^ (m + 2) * u) ^ j * (q + 1).choose j := by
          refine Finset.dvd_sum fun j hj ↦ ?_
          have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
          have hpow : m + 3 ≤ (m + 2) * j := by nlinarith
          have hd : 2 ^ (m + 3) ∣ (2 ^ (m + 2)) ^ j := by
            rw [← pow_mul]; exact pow_dvd_pow 2 hpow
          rw [mul_pow]
          exact hd.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
        have hdvd_lin : 2 ^ (m + 3) ∣ (q + 1) * (2 ^ (m + 2) * u) :=
          (Nat.dvd_add_left hdvd_tail).mp hk
        have hlin_eq : 2 ^ (m + 2) * ((q + 1) * u) = (q + 1) * (2 ^ (m + 2) * u) := by ring
        have hpow_eq : 2 ^ (m + 3) = 2 ^ (m + 2) * 2 := pow_succ 2 (m + 2)
        rw [← hlin_eq, hpow_eq] at hdvd_lin
        have h2_dvd : 2 ∣ (q + 1) * u :=
          Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < 2) _) hdvd_lin
        have hcop_u : Nat.Coprime 2 u := by
          dsimp [u]
          refine Nat.prime_two.coprime_iff_not_dvd.mpr fun h2u ↦ ?_
          have h21 : 2 ∣ 1 := (Nat.dvd_add_left (dvd_mul_right 2 c)).mp h2u
          omega
        have h2_dvd_q : 2 ∣ (q + 1) := hcop_u.dvd_of_dvd_mul_right h2_dvd
        obtain ⟨q', hq'⟩ := h2_dvd_q
        rw [hq']
        change 2 ^ (m + 1) ∣ 2 ^ m * (2 * q')
        exact ⟨q', by rw [pow_succ']; ring⟩

private lemma padicInt_pow_dvd_of_smul_mem_span {p : ℕ} {T : PadicIgusaTower p} [Fact p.Prime]
    {m : ℕ} (_hm : 1 ≤ m) {f : KatzModularRing T} (hf_prim : KatzModularRing.proj 1 f ≠ 0)
    (c : ℤ_[p]) (hc : c • f ∈ Ideal.span {(p : KatzModularRing T) ^ m}) :
    (p : ℤ_[p]) ^ m ∣ c := by
  by_cases hc0 : c = 0
  · subst hc0; exact dvd_zero _
  · let u := PadicInt.unitCoeff hc0
    have hspec : c = (u : ℤ_[p]) * (p : ℤ_[p]) ^ c.valuation := PadicInt.unitCoeff_spec hc0
    by_contra hndvd
    have hlt : c.valuation < m := by
      by_contra hge
      push Not at hge
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
      apply hndvd
      refine ⟨(u : ℤ_[p]) * (p : ℤ_[p]) ^ d, ?_⟩
      rw [hspec, hd, pow_add]
      ring
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hc
    have hsub : (p : KatzModularRing T) ^ c.valuation *
        ((u : ℤ_[p]) • f - (p : KatzModularRing T) ^ (m - c.valuation) * g) = 0 := by
      have hm_eq : (p : KatzModularRing T) ^ m =
          (p : KatzModularRing T) ^ c.valuation * (p : KatzModularRing T) ^ (m - c.valuation) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      rw [mul_sub, ← mul_assoc, ← hm_eq, ← hg]
      have hlhs : (p : KatzModularRing T) ^ c.valuation * ((u : ℤ_[p]) • f) = c • f := by
        conv_rhs => rw [hspec, mul_comm (u : ℤ_[p]), mul_smul]
        rw [Algebra.smul_def ((p : ℤ_[p]) ^ c.valuation), map_pow, map_natCast]
      rw [hlhs, sub_self]
    have hzero := KatzModularRing.pPow_torsionFree c.valuation _ hsub
    have huf : (u : ℤ_[p]) • f = (p : KatzModularRing T) ^ (m - c.valuation) * g :=
      sub_eq_zero.mp hzero
    have hf_mem : f ∈ Ideal.span {(p : KatzModularRing T) ^ 1} := by
      have hm1 : 1 ≤ m - c.valuation := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm1
      refine Ideal.mem_span_singleton.mpr
        ⟨((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((p : KatzModularRing T) ^ d * g), ?_⟩
      calc
        f = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((u : ℤ_[p]) • f) := by
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        _ = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((p : KatzModularRing T) ^ (1 + d) * g) := by rw [huf, hd]
        _ = (p : KatzModularRing T) ^ 1 *
            (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((p : KatzModularRing T) ^ d * g)) := by
          rw [pow_add, mul_assoc, Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]
    exact hf_prim ((KatzModularRing.proj_ker T 1 f).mpr hf_mem)

private lemma isUnit_one_add_prime_padicInt {p : ℕ} [Fact p.Prime] :
    IsUnit (1 + (p : ℤ_[p])) := by
  refine PadicInt.isUnit_iff.mpr ?_
  have hp_lt : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact inv_lt_one_of_one_lt₀ hp1
  by_contra hne
  have hlt : ‖(1 + (p : ℤ_[p]))‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
  have h1 : (1 : ℤ_[p]) = (1 + (p : ℤ_[p])) + (-(p : ℤ_[p])) := by ring
  have hneg : ‖-(p : ℤ_[p])‖ < 1 := by rwa [norm_neg]
  have hsum := lt_of_le_of_lt (PadicInt.nonarchimedean (1 + (p : ℤ_[p])) (-(p : ℤ_[p])))
    (max_lt hlt hneg)
  rw [← h1, norm_one] at hsum
  exact lt_irrefl 1 hsum

private lemma isUnit_five_padicInt : IsUnit (5 : ℤ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine PadicInt.isUnit_iff.mpr ?_
  have h4_lt : ‖((2 : ℕ) : ℤ_[2]) ^ 2‖ < 1 := by
    rw [norm_pow, PadicInt.norm_p]
    norm_num
  by_contra hne
  have hlt : ‖(5 : ℤ_[2])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
  have h1 : (1 : ℤ_[2]) = 5 + (-(((2 : ℕ) : ℤ_[2]) ^ 2)) := by norm_num
  have hneg : ‖-(((2 : ℕ) : ℤ_[2]) ^ 2)‖ < 1 := by rwa [norm_neg]
  have hsum := lt_of_le_of_lt
    (PadicInt.nonarchimedean (5 : ℤ_[2]) (-(((2 : ℕ) : ℤ_[2]) ^ 2)))
    (max_lt hlt hneg)
  rw [← h1, norm_one] at hsum
  exact lt_irrefl 1 hsum

private lemma unit_zpow_sub_dvd_iff {p m : ℕ} {T : PadicIgusaTower p} [Fact p.Prime]
    {f₁ f₂ : KatzModularRing T} {k₁ k₂ : ℤ} (hm : 1 ≤ m)
    (hf_prim : KatzModularRing.proj 1 f₁ ≠ 0) (hw₁ : IsIntWeight f₁ k₁) (hw₂ : IsIntWeight f₂ k₂)
    (hcongr : f₁ - f₂ ∈ Ideal.span {(p : KatzModularRing T) ^ m}) (a : ℤ_[p]ˣ) :
    (p : ℤ_[p]) ^ m ∣ ((a ^ (k₁ - k₂) : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  have ha_diff : (((a ^ k₁ : ℤ_[p]ˣ) : ℤ_[p]) - ((a ^ k₂ : ℤ_[p]ˣ) : ℤ_[p])) • f₁ ∈
      Ideal.span {(p : KatzModularRing T) ^ m} := by
    have hdiam : KatzModularRing.diamond T a (f₁ - f₂) ∈
        Ideal.span {(p : KatzModularRing T) ^ m} := by
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hcongr
      refine Ideal.mem_span_singleton.mpr ⟨KatzModularRing.diamond T a q, ?_⟩
      rw [hq, map_mul, map_pow, map_natCast]
    have hid : (((a ^ k₁ : ℤ_[p]ˣ) : ℤ_[p]) - ((a ^ k₂ : ℤ_[p]ˣ) : ℤ_[p])) • f₁ =
        (KatzModularRing.diamond T a (f₁ - f₂) - ((a ^ k₂ : ℤ_[p]ˣ) : ℤ_[p]) • (f₁ - f₂)) := by
      rw [map_sub, hw₁ a, hw₂ a, smul_sub, sub_smul]
      abel
    rw [hid]
    refine Ideal.sub_mem _ hdiam ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hcongr
  have hdvd := padicInt_pow_dvd_of_smul_mem_span hm hf_prim _ ha_diff
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨((a ^ (-k₂) : ℤ_[p]ˣ) : ℤ_[p]) * q, ?_⟩
  calc
    ((a ^ (k₁ - k₂) : ℤ_[p]ˣ) : ℤ_[p]) - 1
      = ((a ^ (-k₂) : ℤ_[p]ˣ) : ℤ_[p]) * (((a ^ k₁ : ℤ_[p]ˣ) : ℤ_[p]) -
          ((a ^ k₂ : ℤ_[p]ˣ) : ℤ_[p])) := by
            rw [mul_sub, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
            simp [add_comm (-k₂) k₁, sub_eq_add_neg]
    _ = (p : ℤ_[p]) ^ m * (((a ^ (-k₂) : ℤ_[p]ˣ) : ℤ_[p]) * q) := by
          rw [hq]; ring

private lemma padic_dvd_zpow_sub_one_nat {p m : ℕ} [Fact p.Prime] (a : ℤ_[p]ˣ) {n : ℤ} :
    ((p : ℤ_[p]) ^ m ∣ ((a ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1) →
      (p : ℤ_[p]) ^ m ∣ ((a ^ n.natAbs : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  intro ⟨q, hq⟩
  rcases Int.natAbs_eq n with hn | hn
  · have hn' : n = (n.natAbs : ℤ) := hn
    rw [hn', zpow_natCast] at hq
    exact ⟨q, hq⟩
  · have hn' : n = -(n.natAbs : ℤ) := hn
    rw [hn', zpow_neg, zpow_natCast] at hq
    refine ⟨-(((a ^ n.natAbs : ℤ_[p]ˣ) : ℤ_[p]) * q), ?_⟩
    calc
      ((a ^ n.natAbs : ℤ_[p]ˣ) : ℤ_[p]) - 1
        = -(((a ^ n.natAbs : ℤ_[p]ˣ) : ℤ_[p]) *
            ((((a ^ n.natAbs)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1)) := by
              rw [mul_sub, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
              ring
      _ = (p : ℤ_[p]) ^ m * (-(((a ^ n.natAbs : ℤ_[p]ˣ) : ℤ_[p]) * q)) := by
            rw [hq]; ring

/-- **Katz's Weight Congruence Theorem (odd primes)**: for any odd prime `p`, integer `m ≥ 1`,
and generalized `p`-adic modular forms `f₁, f₂ : KatzModularRing T` of integer weights `k₁, k₂ : ℤ`,
if `f₁ - f₂ ∈ p^m V` and `proj 1 f₁ ≠ 0` (`f₁ ∉ p V`), then `(p - 1) p^{m - 1} ∣ (k₁ - k₂)`. -/
theorem katz_weight_congruence_odd {p : ℕ} {T : PadicIgusaTower p} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) {m : ℕ} (hm : 1 ≤ m) {f₁ f₂ : KatzModularRing T} {k₁ k₂ : ℤ}
    (hf_prim : KatzModularRing.proj 1 f₁ ≠ 0) (hw₁ : IsIntWeight f₁ k₁) (hw₂ : IsIntWeight f₂ k₂)
    (hcongr : f₁ - f₂ ∈ Ideal.span {(p : KatzModularRing T) ^ m}) :
    (((p - 1) * p ^ (m - 1) : ℕ) : ℤ) ∣ (k₁ - k₂) := by
  let n := (k₁ - k₂).natAbs
  suffices hn : (p - 1) * p ^ (m - 1) ∣ n by
    exact Int.natCast_dvd.mpr hn
  have h_pm1 : p ^ (m - 1) ∣ n := by
    let u₁ : ℤ_[p]ˣ := isUnit_one_add_prime_padicInt.unit
    have hdvd := padic_dvd_zpow_sub_one_nat u₁
      (unit_zpow_sub_dvd_iff hm hf_prim hw₁ hw₂ hcongr u₁)
    have hu₁_eq : ((u₁ ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1 = ((((1 + p) ^ n - 1 : ℕ) : ℤ) : ℤ_[p]) := by
      rw [Units.val_pow_eq_pow_val]
      simp only [u₁, IsUnit.unit_spec]
      rw [Int.ofNat_sub (Nat.one_le_pow n (1 + p) (by omega))]
      push_cast
      rfl
    rw [hu₁_eq, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      PadicInt.norm_int_le_pow_iff_dvd] at hdvd
    exact prime_pow_dvd_of_one_add_prime_pow_dvd hp.out hp2 m n (Int.natCast_dvd_natCast.mp hdvd)
  have h_pm_sub1 : p - 1 ∣ n := by
    have : Fact (Nat.Prime (p ^ 1)) := ⟨by simpa using hp.out⟩
    obtain ⟨g₁, hg₁⟩ := IsCyclic.exists_generator (α := (ZMod (p ^ 1))ˣ)
    obtain ⟨g, hg⟩ := padicUnitsToZModPow_surjective p 1 g₁
    have hdvd := padic_dvd_zpow_sub_one_nat g
      (unit_zpow_sub_dvd_iff hm hf_prim hw₁ hw₂ hcongr g)
    have hdvd1 : (p : ℤ_[p]) ^ 1 ∣ ((g ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1 :=
      (pow_dvd_pow (p : ℤ_[p]) hm).trans hdvd
    obtain ⟨q, hq⟩ := hdvd1
    have hmod : PadicInt.toZModPow 1 ((g ^ n : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      have hz : PadicInt.toZModPow 1 (((g ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1) = 0 := by
        rw [hq, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
      rw [map_sub, map_one, sub_eq_zero] at hz
      exact hz
    have hg1_n : g₁ ^ n = 1 := by
      ext
      simpa [← hg, coe_padicUnitsToZModPow, Units.val_pow_eq_pow_val] using hmod
    have hord : orderOf g₁ = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg₁, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, pow_one, Nat.totient_prime hp.out]
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hg1_n
  have hcop : Nat.Coprime (p - 1) (p ^ (m - 1)) := by
    refine Nat.Coprime.pow_right (m - 1) ?_
    refine (hp.out.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_).symm
    have hp2_le : 2 ≤ p := hp.out.two_le
    have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) hdiv
    omega
  exact hcop.mul_dvd_of_dvd_of_dvd h_pm_sub1 h_pm1

/-- **Katz's Weight Congruence Theorem (`p = 2`)**: for `m ≥ 2` and generalized `2`-adic
modular forms `f₁, f₂ : KatzModularRing T` of integer weights `k₁, k₂ : ℤ`, if
`f₁ - f₂ ∈ 2^m V` and `proj 1 f₁ ≠ 0` (`f₁ ∉ 2 V`), then `2^{m - 2} ∣ (k₁ - k₂)` and
`2 ∣ (k₁ - k₂)`. -/
theorem katz_weight_congruence_two {T : PadicIgusaTower 2} {m : ℕ} (hm : 2 ≤ m)
    {f₁ f₂ : KatzModularRing T} {k₁ k₂ : ℤ} (hf_prim : KatzModularRing.proj 1 f₁ ≠ 0)
    (hw₁ : IsIntWeight f₁ k₁) (hw₂ : IsIntWeight f₂ k₂)
    (hcongr : f₁ - f₂ ∈ Ideal.span {(2 : KatzModularRing T) ^ m}) :
    ((2 ^ (m - 2) : ℕ) : ℤ) ∣ (k₁ - k₂) ∧ (2 : ℤ) ∣ (k₁ - k₂) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let n := (k₁ - k₂).natAbs
  have hm1 : 1 ≤ m := by omega
  constructor
  · suffices hn : 2 ^ (m - 2) ∣ n by exact Int.natCast_dvd.mpr hn
    let u₅ : ℤ_[2]ˣ := isUnit_five_padicInt.unit
    have hdvd := padic_dvd_zpow_sub_one_nat u₅
      (unit_zpow_sub_dvd_iff hm1 hf_prim hw₁ hw₂ hcongr u₅)
    have hu₅_eq : ((u₅ ^ n : ℤ_[2]ˣ) : ℤ_[2]) - 1 = ((((5 ^ n - 1 : ℕ) : ℤ) : ℤ_[2])) := by
      rw [Units.val_pow_eq_pow_val]
      simp only [u₅, IsUnit.unit_spec]
      rw [Int.ofNat_sub (Nat.one_le_pow n 5 (by decide))]
      push_cast
      rfl
    rw [hu₅_eq, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      PadicInt.norm_int_le_pow_iff_dvd] at hdvd
    exact two_pow_dvd_of_five_pow_dvd m n (Int.natCast_dvd_natCast.mp hdvd)
  · suffices hn : 2 ∣ n by exact Int.natCast_dvd.mpr hn
    have hdvd := padic_dvd_zpow_sub_one_nat (-1 : ℤ_[2]ˣ)
      (unit_zpow_sub_dvd_iff hm1 hf_prim hw₁ hw₂ hcongr (-1 : ℤ_[2]ˣ))
    have h4 : ((2 : ℕ) : ℤ_[2]) ^ 2 ∣ ((2 : ℤ_[2]) ^ m) := pow_dvd_pow (2 : ℤ_[2]) hm
    have hdvd4 := h4.trans hdvd
    have hneg_pow : ((((-1 : ℤ_[2]ˣ) ^ n : ℤ_[2]ˣ) : ℤ_[2]) - 1) =
        ((((-1 : ℤ) ^ n - 1 : ℤ)) : ℤ_[2]) := by
      rw [Units.val_pow_eq_pow_val]
      push_cast
      rfl
    rw [hneg_pow, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      PadicInt.norm_int_le_pow_iff_dvd] at hdvd4
    by_contra hodd
    have hmod2 : n % 2 = 1 := by omega
    have hpow_neg1 : (-1 : ℤ) ^ n = -1 := by
      rw [← Nat.div_add_mod n 2, hmod2, pow_add, pow_mul]
      norm_num
    rw [hpow_neg1] at hdvd4
    norm_num at hdvd4

end WeightCongruences

section Witnesses

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/- Non-vacuity witness: `splitOrdinaryIgusaTower ℤ_[5] 5 1` gives a genuine non-degenerate
`KatzModularRing` in which `proj 1 1 ≠ 0` (witnessed by `ZMod 5`), so Katz's weight congruence
hypotheses are simultaneously satisfiable. -/
example :
    let T := splitOrdinaryIgusaTower ℤ_[5] 5 1 fun _ _ h ↦
      mul_left_cancel₀ (by exact_mod_cast (by decide : (5 : ℤ) ≠ 0)) h
    KatzModularRing.proj 1 (1 : KatzModularRing T) ≠ 0 := by
  intro T hzero
  have h1 : (1 : OrdinaryBaseRing ℤ_[5] 5 1 1) = 0 := by
    have h0 : (1 : KatzModRingLevel T 1) = 0 := by simpa using hzero
    have hof : KatzModRingLevel.ofLevel (T := T) (m := 1) 0 (1 : T.ring 0 1) =
        KatzModRingLevel.ofLevel (T := T) (m := 1) 0 (0 : T.ring 0 1) := by
      simpa [map_one, map_zero] using h0
    exact congrFun (KatzModRingLevel.ofLevel_injective (T := T) (m := 1) 0 hof) 1
  have hchar : (1 : ModPowQuot ℤ_[5] 5 1) = 0 := by
    have h1' : algebraMap (ModPowQuot ℤ_[5] 5 1) (OrdinaryBaseRing ℤ_[5] 5 1 1) 1 =
        algebraMap (ModPowQuot ℤ_[5] 5 1) (OrdinaryBaseRing ℤ_[5] 5 1 1) 0 := by
      simpa [map_one, map_zero] using h1
    obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (modPowMk ℤ_[5] 5 1 1))
        (OrdinaryBaseRing ℤ_[5] 5 1 1)).mp h1'
    simpa [map_one] using hj
  rw [← map_one (modPowMk ℤ_[5] 5 1), modPowMk_eq_zero_iff, Ideal.mem_span_singleton] at hchar
  obtain ⟨q, hq⟩ := hchar
  have h5 : (5 : ℤ_[5]) * q = 1 := by simpa [pow_one] using hq.symm
  have hnorm := congrArg norm h5
  rw [norm_mul, norm_one] at hnorm
  change ‖((5 : ℕ) : ℤ_[5])‖ * ‖q‖ = 1 at hnorm
  rw [PadicInt.norm_p] at hnorm
  have hle : (5 : ℝ)⁻¹ * ‖q‖ ≤ (5 : ℝ)⁻¹ :=
    mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one q)
  linarith

end Witnesses

end PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.KatzWeightCongruence
