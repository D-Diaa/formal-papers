/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.HasseOrdinaryLocus
public import TauCeti.RingTheory.FormalGroup.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.FormalGroup.NSMul.Basic

/-!
# Igusa Tower, Diamond Group Action, and Galois Descent

This module develops the diamond group action and Galois descent across the ordinary Igusa tower
over `p`-adic rings `R` (with `p` nilpotent modulo `p^m`):

1. **Diamond reduction homomorphisms (`padicUnitsToZModPow`, `zmodPowUnitsMap`)**:
   compatible surjections `ℤ_[p]ˣ →* (ZMod (p^n))ˣ` with kernels `1 + p^n ℤ_[p]`.
2. **Diamond action on Igusa trivializations (`IgusaTriv.diamondAct`,
   `IgusaTrivClass.diamondAct`)**: well-defined group action of `(ZMod (p^n))ˣ` and `ℤ_[p]ˣ` on
   equivalence classes of level-`p^n` Igusa trivializations `φ_n : μ_{p^n} ≅ F[p^n]`, compatible
   with level restriction `n₁ ≤ n₂`, free over any nontrivial base ring, and forming a
   `(ZMod (p^n))ˣ`-torsor on `𝔾ₘ` over connected rings where `p` is nilpotent.
3. **Projective-inductive Igusa tower (`PadicIgusaTower`)**: compatible double system of
   ordinary base rings `S_m` (`p^m = 0`) and finite covers `A_{n,m}` with injective horizontal
   inclusions `n₁ ≤ n₂`, surjective vertical reductions `m₁ ≤ m₂` with kernel `(p^{m₁})`,
   `p`-flatness, and `(ZMod (p^n))ˣ`-Galois descent `(A_{n,m})^{(ZMod (p^n))ˣ} = S_m`.

## Main definitions

* `PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.IgusaDiamondAction`:
  * `padicUnitsToZModPow`: canonical surjection `ℤ_[p]ˣ →* (ZMod (p^n))ˣ`.
  * `zmodPowUnitsMap`: reduction `(ZMod (p^{n₂}))ˣ →* (ZMod (p^{n₁}))ˣ` for `n₁ ≤ n₂`.
  * `IgusaTrivClass.diamondAct`, `IgusaTrivClass.padicDiamondAct`: diamond actions on
    `IgusaTrivClass F p n`.
  * `PadicIgusaTower`: compatible double system of level-`p^n` mod-`p^m` Igusa covers with
    `(ZMod (p^n))ˣ`-Galois descent.

## Main results

* `padicUnitsToZModPow_surjective`, `padicUnitsToZModPow_eq_one_iff`: surjectivity and kernel
  `1 + p^n ℤ_[p]` of the `p`-adic unit reduction.
* `IgusaTrivClass.diamondAct_injective`: freeness of the `(ZMod (p^n))ˣ`-action on
  `IgusaTrivClass F p n` over any nontrivial base ring.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular Functions of
  One Variable III*, Lecture Notes in Math. 350, Springer, 1973, 69–190.
* N. M. Katz, *Higher congruences between modular forms*, Ann. of Math. (2) 101 (1975), 332–367.
* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer Monographs in Mathematics,
  2004, Ch. 8.1–8.2.
-/

public section

namespace PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.IgusaDiamondAction

open HasseOrdinaryLocus

/-! ### 1. Diamond Reductions on `ℤ_[p]ˣ` and `(ZMod (p^n))ˣ` -/

section PadicUnits

/-- Canonical reduction homomorphism `ℤ_[p]ˣ →* (ZMod (p^n))ˣ`. -/
noncomputable def padicUnitsToZModPow (p n : ℕ) [Fact p.Prime] :
    ℤ_[p]ˣ →* (ZMod (p ^ n))ˣ :=
  Units.map (PadicInt.toZModPow n).toMonoidHom

@[scoped simp]
theorem coe_padicUnitsToZModPow (p n : ℕ) [Fact p.Prime] (a : ℤ_[p]ˣ) :
    ((padicUnitsToZModPow p n a : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) =
      PadicInt.toZModPow n (a : ℤ_[p]) := by
  simp [padicUnitsToZModPow]

/-- Reduction transition `(ZMod (p^{n₂}))ˣ →* (ZMod (p^{n₁}))ˣ` for `n₁ ≤ n₂`. -/
def zmodPowUnitsMap (p : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    (ZMod (p ^ n₂))ˣ →* (ZMod (p ^ n₁))ˣ :=
  Units.map (ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ n₁))).toMonoidHom

@[scoped simp]
theorem coe_zmodPowUnitsMap (p : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (a : (ZMod (p ^ n₂))ˣ) :
    ((zmodPowUnitsMap p h a : (ZMod (p ^ n₁))ˣ) : ZMod (p ^ n₁)) =
      ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ n₁)) (a : ZMod (p ^ n₂)) := by
  simp [zmodPowUnitsMap]

theorem zmodPowUnitsMap_self (p n : ℕ) :
    zmodPowUnitsMap p (le_refl n) = MonoidHom.id _ := by
  ext a
  simp

theorem zmodPowUnitsMap_comp (p : ℕ) {n₁ n₂ n₃ : ℕ} (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) :
    (zmodPowUnitsMap p h₁₂).comp (zmodPowUnitsMap p h₂₃) =
      zmodPowUnitsMap p (h₁₂.trans h₂₃) := by
  ext a
  simp only [MonoidHom.coe_comp, Function.comp_apply, coe_zmodPowUnitsMap,
    ← RingHom.comp_apply, ZMod.castHom_comp (Nat.pow_dvd_pow p h₁₂) (Nat.pow_dvd_pow p h₂₃)]

theorem zmodPowUnitsMap_comp_padicUnitsToZModPow (p : ℕ) [Fact p.Prime]
    {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (a : ℤ_[p]ˣ) :
    zmodPowUnitsMap p h (padicUnitsToZModPow p n₂ a) = padicUnitsToZModPow p n₁ a := by
  ext
  simp only [coe_zmodPowUnitsMap, coe_padicUnitsToZModPow, ← RingHom.comp_apply,
    PadicInt.zmod_cast_comp_toZModPow n₁ n₂ h]

theorem zmodPowUnitsMap_surjective (p : ℕ) [hp : Fact p.Prime] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    Function.Surjective (zmodPowUnitsMap p h) := by
  intro u
  by_cases hn₁ : n₁ = 0
  · subst hn₁
    refine ⟨1, ?_⟩
    have : Subsingleton (ZMod (p ^ 0))ˣ := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  · have : NeZero (p ^ n₁) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have hcop₁ : Nat.Coprime (u : ZMod (p ^ n₁)).val (p ^ n₁) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    have hcop_p : Nat.Coprime (u : ZMod (p ^ n₁)).val p :=
      hcop₁.of_dvd_right (dvd_pow_self p hn₁)
    have hcop₂ : Nat.Coprime (u : ZMod (p ^ n₁)).val (p ^ n₂) := hcop_p.pow_right n₂
    have hu₂ : IsUnit (((u : ZMod (p ^ n₁)).val : ZMod (p ^ n₂))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop₂
    refine ⟨hu₂.unit, ?_⟩
    ext
    simp only [coe_zmodPowUnitsMap, IsUnit.unit_spec, map_natCast, ZMod.natCast_zmod_val]

theorem padicUnitsToZModPow_surjective (p n : ℕ) [hp : Fact p.Prime] :
    Function.Surjective (padicUnitsToZModPow p n) := by
  intro u
  by_cases hn : n = 0
  · subst hn
    have : Subsingleton (ZMod (p ^ 0))ˣ := by rw [pow_zero]; infer_instance
    exact ⟨1, Subsingleton.elim _ _⟩
  · have hcop_n : Nat.Coprime (u : ZMod (p ^ n)).val (p ^ n) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    have hcop_p : Nat.Coprime (u : ZMod (p ^ n)).val p :=
      hcop_n.of_dvd_right (dvd_pow_self p hn)
    have hbez : ((u : ZMod (p ^ n)).val : ℤ) * Nat.gcdA (u : ZMod (p ^ n)).val p +
        (p : ℤ) * Nat.gcdB (u : ZMod (p ^ n)).val p = 1 := by
      have h := Nat.gcd_eq_gcd_ab (u : ZMod (p ^ n)).val p
      rw [hcop_p] at h
      exact h.symm
    have h1 : (((u : ZMod (p ^ n)).val : ℤ_[p]) * (Nat.gcdA (u : ZMod (p ^ n)).val p : ℤ_[p])) +
        ((p : ℤ_[p]) * (Nat.gcdB (u : ZMod (p ^ n)).val p : ℤ_[p])) = 1 := by
      have hcast := congrArg (Int.cast : ℤ → ℤ_[p]) hbez
      simpa using hcast
    have hunit : IsUnit ((u : ZMod (p ^ n)).val : ℤ_[p]) := by
      refine PadicInt.isUnit_iff.mpr ?_
      by_contra hnorm
      have hlt_u : ‖((u : ZMod (p ^ n)).val : ℤ_[p])‖ < 1 :=
        lt_of_le_of_ne (PadicInt.norm_le_one _) hnorm
      have hlt_p : ‖(p : ℤ_[p])‖ < 1 := by
        rw [PadicInt.norm_p]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
      have hlt_t1 : ‖((u : ZMod (p ^ n)).val : ℤ_[p]) *
          (Nat.gcdA (u : ZMod (p ^ n)).val p : ℤ_[p])‖ < 1 := by
        calc
          _ ≤ ‖((u : ZMod (p ^ n)).val : ℤ_[p])‖ *
                ‖(Nat.gcdA (u : ZMod (p ^ n)).val p : ℤ_[p])‖ := norm_mul_le _ _
          _ ≤ ‖((u : ZMod (p ^ n)).val : ℤ_[p])‖ * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
          _ < 1 := by simpa using hlt_u
      have hlt_t2 : ‖(p : ℤ_[p]) * (Nat.gcdB (u : ZMod (p ^ n)).val p : ℤ_[p])‖ < 1 := by
        calc
          _ ≤ ‖(p : ℤ_[p])‖ * ‖(Nat.gcdB (u : ZMod (p ^ n)).val p : ℤ_[p])‖ := norm_mul_le _ _
          _ ≤ ‖(p : ℤ_[p])‖ * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
          _ < 1 := by simpa using hlt_p
      have hlt_sum := lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt hlt_t1 hlt_t2)
      rw [h1, norm_one] at hlt_sum
      exact lt_irrefl 1 hlt_sum
    refine ⟨hunit.unit, ?_⟩
    ext
    simp [IsUnit.unit_spec]

theorem padicUnitsToZModPow_eq_iff (p n : ℕ) [Fact p.Prime] (a b : ℤ_[p]ˣ) :
    padicUnitsToZModPow p n a = padicUnitsToZModPow p n b ↔
      (a : ℤ_[p]) - (b : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  rw [Units.ext_iff, coe_padicUnitsToZModPow, coe_padicUnitsToZModPow,
    ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]

theorem padicUnitsToZModPow_eq_one_iff (p n : ℕ) [Fact p.Prime] (a : ℤ_[p]ˣ) :
    padicUnitsToZModPow p n a = 1 ↔
      (a : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  simpa using padicUnitsToZModPow_eq_iff p n a 1

end PadicUnits

/-! ### 2. Diamond Action on Igusa Trivializations and Torsor Structure -/

section IgusaTrivDiamond

/-- If `Nat.Coprime k p` and `p` is nilpotent in `R`, then `(k : R)` is a unit in `R`. -/
theorem isUnit_natCast_of_coprime_of_isNilpotent {R : Type*} [CommRing R] {k p : ℕ}
    (hcop : Nat.Coprime k p) (hnil : IsNilpotent (p : R)) :
    IsUnit (k : R) := by
  have hbez : (k : ℤ) * Nat.gcdA k p + (p : ℤ) * Nat.gcdB k p = 1 := by
    have h := Nat.gcd_eq_gcd_ab k p
    rw [hcop] at h
    exact h.symm
  have hcast : (k : R) * (Nat.gcdA k p : R) = 1 - (p : R) * (Nat.gcdB k p : R) := by
    have h1 := congrArg (Int.cast : ℤ → R) hbez
    push_cast at h1
    exact eq_sub_of_add_eq h1
  have hnil' : IsNilpotent (-((p : R) * (Nat.gcdB k p : R))) := by
    obtain ⟨m, hm⟩ := hnil
    refine ⟨m, ?_⟩
    rw [neg_pow, mul_pow, hm, zero_mul, mul_zero]
  have hu : IsUnit (1 - (p : R) * (Nat.gcdB k p : R)) := by
    simpa [sub_eq_add_neg] using hnil'.isUnit_one_add
  rw [← hcast] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem coeff_subst_eq_sum {R : Type*} [CommRing R] (f : PowerSeries R)
    {a : PowerSeries R} (ha : PowerSeries.constantCoeff a = 0) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst a f) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d f * PowerSeries.coeff n (a ^ d) := by
  have ha_mv : MvPowerSeries.constantCoeff a = 0 := by
    simpa [PowerSeries.constantCoeff] using ha
  have hsub : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha_mv
  have hdef : PowerSeries.coeff (R := R) n = MvPowerSeries.coeff (Finsupp.single () n) :=
    PowerSeries.coeff_def (s := Finsupp.single () n) (by simp)
  rw [hdef, PowerSeries.coeff_subst hsub]
  have ha_dvd : PowerSeries.X ∣ a := PowerSeries.X_dvd_iff.mpr ha
  have hzero : ∀ d : ℕ, d ∉ Finset.range (n + 1) →
      PowerSeries.coeff d f • MvPowerSeries.coeff (Finsupp.single () n) (a ^ d) = 0 := by
    intro d hd
    have hlt : n < d := by simpa [Finset.mem_range] using hd
    have hdvd : PowerSeries.X ^ d ∣ a ^ d := pow_dvd_pow_of_dvd ha_dvd d
    have hc : PowerSeries.coeff n (a ^ d) = 0 :=
      (PowerSeries.X_pow_dvd_iff.mp hdvd) n hlt
    rw [← hdef, hc, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ (fun d hd ↦ by
    by_contra hn
    exact hd (hzero d hn))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← hdef, smul_eq_mul]

private theorem coeff_one_subst {R : Type*} [CommRing R] (f : PowerSeries R)
    {a : PowerSeries R} (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.coeff 1 (PowerSeries.subst a f) =
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 a := by
  rw [coeff_subst_eq_sum f ha 1, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    PowerSeries.coeff_one]
  simp

private theorem subst_sub_mem_span_of_sub_mem_span {R : Type*} [CommRing R]
    (f : PowerSeries R) {a b : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0)
    {I : Ideal (PowerSeries R)} (hab : a - b ∈ I) :
    PowerSeries.subst a f - PowerSeries.subst b f ∈ I := by
  have ha_dvd : PowerSeries.X ∣ a := PowerSeries.X_dvd_iff.mpr ha
  have hb_dvd : PowerSeries.X ∣ b := PowerSeries.X_dvd_iff.mpr hb
  let qterm : ℕ → PowerSeries R := fun d ↦
    ∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i)
  have hterm_dvd : ∀ d : ℕ, PowerSeries.X ^ (d - 1) ∣ qterm d := by
    intro d
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hi_dvd : PowerSeries.X ^ i ∣ a ^ i := pow_dvd_pow_of_dvd ha_dvd i
    have hj_dvd : PowerSeries.X ^ (d - 1 - i) ∣ b ^ (d - 1 - i) :=
      pow_dvd_pow_of_dvd hb_dvd (d - 1 - i)
    have hmul : PowerSeries.X ^ (i + (d - 1 - i)) ∣ a ^ i * b ^ (d - 1 - i) := by
      rw [pow_add]
      exact mul_dvd_mul hi_dvd hj_dvd
    rwa [show i + (d - 1 - i) = d - 1 by omega] at hmul
  have hterm_zero : ∀ d k : ℕ, k + 2 ≤ d → PowerSeries.coeff k (qterm d) = 0 := by
    intro d k hdk
    exact (PowerSeries.X_pow_dvd_iff.mp (hterm_dvd d)) k (by omega)
  let Q : PowerSeries R := PowerSeries.mk fun k ↦
    ∑ d ∈ Finset.range (k + 2), PowerSeries.coeff d f * PowerSeries.coeff k (qterm d)
  have hfac : ∀ d : ℕ, (a - b) * qterm d = a ^ d - b ^ d := by
    intro d
    induction d with
    | zero => simp [qterm]
    | succ d ih =>
      have hrec : qterm (d + 1) = a ^ d + b * qterm d := by
        simp only [qterm, Nat.succ_sub_one]
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < d := Finset.mem_range.mp hi
        rw [show d - i = (d - 1 - i) + 1 by omega, pow_succ]
        ring
      rw [hrec]
      calc
        (a - b) * (a ^ d + b * qterm d) = (a - b) * a ^ d + b * ((a - b) * qterm d) := by ring
        _ = (a - b) * a ^ d + b * (a ^ d - b ^ d) := by rw [ih]
        _ = a ^ (d + 1) - b ^ (d + 1) := by rw [pow_succ, pow_succ]; ring
  have hprod : PowerSeries.subst a f - PowerSeries.subst b f = (a - b) * Q := by
    ext n
    rw [map_sub, coeff_subst_eq_sum f ha n, coeff_subst_eq_sum f hb n,
      ← Finset.sum_sub_distrib, PowerSeries.coeff_mul]
    have hswap :
        ∑ x ∈ Finset.antidiagonal n,
            PowerSeries.coeff x.1 (a - b) * PowerSeries.coeff x.2 Q =
          ∑ x ∈ Finset.antidiagonal n,
            ∑ d ∈ Finset.range (n + 2),
              PowerSeries.coeff d f *
                (PowerSeries.coeff x.1 (a - b) * PowerSeries.coeff x.2 (qterm d)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx2 : x.2 ≤ n := by
        have hsum := Finset.mem_antidiagonal.mp hx
        omega
      simp only [Q, PowerSeries.coeff_mk]
      rw [Finset.mul_sum]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : x.2 + 2 ≤ n + 2))]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring
      · intro d _ hd_not
        have hge : x.2 + 2 ≤ d := by
          simp only [Finset.mem_range, not_lt] at hd_not
          exact hd_not
        rw [hterm_zero d x.2 hge, mul_zero, mul_zero]
    rw [hswap, Finset.sum_comm]
    have hcoeff_eq :
        ∑ d ∈ Finset.range (n + 2),
            ∑ x ∈ Finset.antidiagonal n,
              PowerSeries.coeff d f *
                (PowerSeries.coeff x.1 (a - b) * PowerSeries.coeff x.2 (qterm d)) =
          ∑ d ∈ Finset.range (n + 2),
            PowerSeries.coeff d f *
              (PowerSeries.coeff n (a ^ d) - PowerSeries.coeff n (b ^ d)) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.mul_sum, ← PowerSeries.coeff_mul, hfac d, map_sub]
    rw [hcoeff_eq]
    have ha_top : PowerSeries.coeff n (a ^ (n + 1)) = 0 :=
      (PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd ha_dvd (n + 1))) n (Nat.lt_succ_self n)
    have hb_top : PowerSeries.coeff n (b ^ (n + 1)) = 0 :=
      (PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hb_dvd (n + 1))) n (Nat.lt_succ_self n)
    conv_rhs => rw [Finset.sum_range_succ, ha_top, hb_top, sub_self, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hprod]
  exact Ideal.mul_mem_right Q I hab

private theorem gM_nsmulSeries_subst_gM_nsmulSeries {R : Type*} [CommRing R] (a b : ℕ) :
    PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries b)
        ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries a) =
      (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (a * b) :=
  ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries_mul a b).symm

private theorem gM_nsmulSeries_dvd_subst_gM_nsmulSeries {R : Type*} [CommRing R]
    (m k : ℕ) :
    (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m ∣
      PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries k)
        ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) := by
  rw [gM_nsmulSeries_subst_gM_nsmulSeries, mul_comm m k,
    (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries_mul k m]
  have h0 : PowerSeries.constantCoeff ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries k) = 0 :=
    (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries k
  have hm0 : MvPowerSeries.constantCoeff ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) = 0 := by
    simpa [PowerSeries.constantCoeff] using
      (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries m
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hsub : PowerSeries.HasSubst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hm0
  rw [hq, PowerSeries.subst_mul hsub, PowerSeries.subst_X hsub]
  exact dvd_mul_right _ _

private theorem gM_nsmulSeries_mod_eq_of_mod_eq {R : Type*} [CommRing R]
    {N a b : ℕ} (hab : a % N = b % N) :
    (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries a -
        (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries b ∈
      Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries N} := by
  by_cases hN : N = 0
  · subst hN
    have : a = b := by simpa using hab
    simp [this]
  · wlog hle : b ≤ a generalizing a b
    · have h := this hab.symm (le_of_not_ge hle)
      simpa [neg_sub] using Submodule.neg_mem _ h
    obtain ⟨k, hk⟩ : N ∣ (a - b) := by
      have hmod_int : ((a : ℤ) ≡ b [ZMOD N]) := Int.natCast_modEq_iff.mpr hab
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod_int.symm
      have hN_pos : (0 : ℤ) < N := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hk_nonneg : 0 ≤ k := by nlinarith
      refine ⟨k.toNat, ?_⟩
      have hk_eq : (a : ℤ) - b = N * (k.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hk_nonneg]
        exact hk
      omega
    have ha : a = b + N * k := by omega
    rw [ha]
    simp only [FormalGroup.nsmulSeries_𝔾ₘ, Ideal.mem_span_singleton]
    have hfac : ((1 + PowerSeries.X : PowerSeries R) ^ (b + N * k) - 1) -
        ((1 + PowerSeries.X : PowerSeries R) ^ b - 1) =
        (1 + PowerSeries.X) ^ b * ((1 + PowerSeries.X) ^ (N * k) - 1) := by
      rw [pow_add]
      ring
    rw [hfac]
    have hpow : ((1 + PowerSeries.X : PowerSeries R) ^ N - 1) ∣
        ((1 + PowerSeries.X : PowerSeries R) ^ (N * k) - 1) := by
      rw [pow_mul]
      simpa using sub_dvd_pow_sub_pow
        ((1 + PowerSeries.X : PowerSeries R) ^ N) (1 : PowerSeries R) k
    obtain ⟨q, hq⟩ := hpow
    exact ⟨(1 + PowerSeries.X) ^ b * q, by rw [hq]; ring⟩

private theorem gM_nsmulSeries_mod_eq_X_of_mod_eq_one {R : Type*} [CommRing R]
    {N a : ℕ} (ha : a % N = 1) :
    (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries a - PowerSeries.X ∈
      Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries N} := by
  have h1 : (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries 1 = PowerSeries.X := by
    simp
  rw [← h1]
  have hN1 : N ≠ 1 := by
    intro h
    rw [h, Nat.mod_one] at ha
    exact zero_ne_one ha
  refine gM_nsmulSeries_mod_eq_of_mod_eq ?_
  rcases eq_or_ne N 0 with rfl | hN0
  · simpa using ha
  · have hgt : 1 < N := by omega
    rw [ha, Nat.mod_eq_of_lt hgt]

private theorem invSeries_torsion_fwd {R : Type*} [CommRing R] {F : FormalGroup R} {p n : ℕ}
    (φ : IgusaTriv F p n) :
    PowerSeries.subst φ.invSeries ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)) ∈
      Ideal.span {F.nsmulSeries (p ^ n)} := by
  have hcompat := φ.nsmul_compat_invSeries (p ^ n)
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr φ.constantCoeff_invSeries
  have hF0 : MvPowerSeries.constantCoeff (F.nsmulSeries (p ^ n)) = 0 := by
    simpa [PowerSeries.constantCoeff] using F.constantCoeff_nsmulSeries (p ^ n)
  have hsub : PowerSeries.HasSubst (F.nsmulSeries (p ^ n)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hF0
  have hdvd : F.nsmulSeries (p ^ n) ∣ PowerSeries.subst (F.nsmulSeries (p ^ n)) φ.invSeries := by
    rw [hq, PowerSeries.subst_mul hsub, PowerSeries.subst_X hsub]
    exact dvd_mul_right _ _
  have hmem₂ : PowerSeries.subst (F.nsmulSeries (p ^ n)) φ.invSeries ∈
      Ideal.span {F.nsmulSeries (p ^ n)} :=
    Ideal.mem_span_singleton.mpr hdvd
  simpa using Ideal.add_mem _ hcompat hmem₂

private theorem mem_span_subst_of_mem_span {R : Type*} [CommRing R]
    {a u v : PowerSeries R} (ha : PowerSeries.constantCoeff a = 0)
    (huv : u ∈ Ideal.span {v}) :
    PowerSeries.subst a u ∈ Ideal.span {PowerSeries.subst a v} := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp huv
  have ha_mv : MvPowerSeries.constantCoeff a = 0 := by
    simpa [PowerSeries.constantCoeff] using ha
  have hsub : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha_mv
  rw [Ideal.mem_span_singleton, hq, PowerSeries.subst_mul hsub]
  exact ⟨PowerSeries.subst a q, rfl⟩

private theorem constantCoeff_subst_zero {R : Type*} [CommRing R] {a f : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst a f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  rw [coeff_subst_eq_sum f ha 0, Finset.sum_range_one, pow_zero]
  simp [hf]

private theorem powerSeries_subst_assoc {R : Type*} [CommRing R] {a b : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0)
    (f : PowerSeries R) :
    PowerSeries.subst a (PowerSeries.subst b f) =
      PowerSeries.subst (PowerSeries.subst a b) f := by
  have ha_mv : MvPowerSeries.constantCoeff a = 0 := by
    simpa [PowerSeries.constantCoeff] using ha
  have hb_mv : MvPowerSeries.constantCoeff b = 0 := by
    simpa [PowerSeries.constantCoeff] using hb
  exact PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero hb_mv)
    (PowerSeries.HasSubst.of_constantCoeff_zero ha_mv) f

private theorem mvSubst_powerSeries_subst {R τ υ : Type*} [CommRing R] [Finite τ]
    {a : MvPowerSeries τ R} {b : τ → MvPowerSeries υ R}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : ∀ t, MvPowerSeries.constantCoeff (b t) = 0)
    (f : PowerSeries R) :
    MvPowerSeries.subst b (PowerSeries.subst a f) =
      PowerSeries.subst (MvPowerSeries.subst b a) f := by
  change MvPowerSeries.subst b (MvPowerSeries.subst (fun _ : Unit ↦ a) f) =
    MvPowerSeries.subst (fun _ : Unit ↦ MvPowerSeries.subst b a) f
  exact MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ ha)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hb) f

private theorem subst_toMvPowerSeries_comm {R σ : Type*} [CommRing R] (i : σ)
    {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) (f : PowerSeries R) :
    PowerSeries.subst (PowerSeries.toMvPowerSeries i g) f =
      PowerSeries.toMvPowerSeries i (PowerSeries.subst g f) := by
  have hg_mv : MvPowerSeries.constantCoeff g = 0 := by
    simpa [PowerSeries.constantCoeff] using hg
  have hren : ∀ u : PowerSeries R, PowerSeries.toMvPowerSeries i u =
      PowerSeries.subst (PowerSeries.toMvPowerSeries i PowerSeries.X) u := by
    intro u
    rw [PowerSeries.toMvPowerSeries_apply, MvPowerSeries.rename_eq_subst,
      PowerSeries.toMvPowerSeries_X]
    rfl
  rw [hren g]
  have hsubX : MvPowerSeries.constantCoeff (PowerSeries.toMvPowerSeries i PowerSeries.X :
      MvPowerSeries σ R) = 0 := by
    rw [PowerSeries.toMvPowerSeries_X]
    simp
  rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hg_mv)
    (PowerSeries.HasSubst.of_constantCoeff_zero hsubX), ← hren]

/-- Diamond action of `a : (ZMod (p^n))ˣ` on a level-`p^n` Igusa trivialization `φ`
over a `p`-nilpotent base ring `R` (`n ≥ 1`): `a • φ` precomposes `φ` with `[a]_{𝔾ₘ}`. -/
noncomputable def IgusaTriv.diamondAct {R : Type*} [CommRing R] {F : FormalGroup R}
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hnil : IsNilpotent (p : R))
    (a : (ZMod (p ^ n))ˣ) (φ : IgusaTriv F p n) : IgusaTriv F p n :=
  let g := (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (a : ZMod (p ^ n)).val
  let h := (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries
    ((a⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)).val
  have hg0 : PowerSeries.constantCoeff g = 0 :=
    (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries _
  have hh0 : PowerSeries.constantCoeff h = 0 :=
    (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries _
  have hg0_mv : MvPowerSeries.constantCoeff g = 0 := by
    simpa [PowerSeries.constantCoeff] using hg0
  have hφ0_mv : MvPowerSeries.constantCoeff φ.toSeries = 0 := by
    simpa [PowerSeries.constantCoeff] using φ.constantCoeff_toSeries
  have hψ0_mv : MvPowerSeries.constantCoeff φ.invSeries = 0 := by
    simpa [PowerSeries.constantCoeff] using φ.constantCoeff_invSeries
  { toSeries := PowerSeries.subst g φ.toSeries
    invSeries := PowerSeries.subst φ.invSeries h
    constantCoeff_toSeries := constantCoeff_subst_zero hg0 φ.constantCoeff_toSeries
    constantCoeff_invSeries := constantCoeff_subst_zero φ.constantCoeff_invSeries hh0
    isUnit_coeff_one := by
      rw [coeff_one_subst φ.toSeries hg0]
      have hg_coeff : PowerSeries.coeff 1 g = ((a : ZMod (p ^ n)).val : R) := by
        have hpow : ∀ m : ℕ, PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries R) ^ m) = m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, PowerSeries.coeff_mul]
            have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
            rw [hanti, Finset.sum_pair (by decide), ihm,
              PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_add, map_one,
              PowerSeries.constantCoeff_X, add_zero, one_pow, one_mul]
            simp [PowerSeries.coeff_one (R := R), Nat.cast_succ, add_comm]
        simp [g, FormalGroup.nsmulSeries_𝔾ₘ, hpow, PowerSeries.coeff_one (R := R)]
      rw [hg_coeff]
      have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have hcop_n : Nat.Coprime (a : ZMod (p ^ n)).val (p ^ n) :=
        (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact a.isUnit)
      have hcop_p : Nat.Coprime (a : ZMod (p ^ n)).val p :=
        hcop_n.of_dvd_right (dvd_pow_self p (by omega))
      exact φ.isUnit_coeff_one.mul (isUnit_natCast_of_coprime_of_isNilpotent hcop_p hnil)
    hom_law := by
      let gMv : Fin 2 → MvPowerSeries (Fin 2) R := fun i ↦ PowerSeries.toMvPowerSeries i g
      have hgMv0 : ∀ i, MvPowerSeries.constantCoeff (gMv i) = 0 := fun i ↦ by
        change MvPowerSeries.constantCoeff ((PowerSeries.toMvPowerSeries i) g) = 0
        rw [PowerSeries.toMvPowerSeries_apply]
        simpa [MvPowerSeries.constantCoeff_rename] using hg0_mv
      have hgMv_sub : MvPowerSeries.HasSubst gMv :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero hgMv0
      have hmem : MvPowerSeries.subst gMv
          (PowerSeries.subst (FormalGroup.𝔾ₘ : FormalGroup R).toPowerSeries φ.toSeries -
            MvPowerSeries.subst (fun i ↦ PowerSeries.toMvPowerSeries i φ.toSeries)
              F.toPowerSeries) ∈
          Ideal.span
            {PowerSeries.toMvPowerSeries 0
                ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)),
             PowerSeries.toMvPowerSeries 1
                ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n))} := by
        have hstep : ∀ z ∈ Ideal.span
            {PowerSeries.toMvPowerSeries 0
                ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)),
             PowerSeries.toMvPowerSeries 1
                ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n))},
            MvPowerSeries.subst gMv z ∈ Ideal.span
              {PowerSeries.toMvPowerSeries 0
                  ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)),
               PowerSeries.toMvPowerSeries 1
                  ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n))} := by
          intro z hz
          rw [Ideal.mem_span_pair] at hz ⊢
          obtain ⟨q₀, q₁, hq⟩ := hz
          obtain ⟨r, hr⟩ := gM_nsmulSeries_dvd_subst_gM_nsmulSeries (R := R)
            (p ^ n) (a : ZMod (p ^ n)).val
          refine ⟨MvPowerSeries.subst gMv q₀ * PowerSeries.toMvPowerSeries 0 r,
            MvPowerSeries.subst gMv q₁ * PowerSeries.toMvPowerSeries 1 r, ?_⟩
          have hg₀ : MvPowerSeries.subst gMv
              (PowerSeries.toMvPowerSeries 0
                ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n))) =
              PowerSeries.toMvPowerSeries 0
                (PowerSeries.subst g
                  ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n))) := by
            rw [PowerSeries.subst_toMvPowerSeries hgMv_sub]
            exact subst_toMvPowerSeries_comm 0 hg0 _
          have hg₁ : MvPowerSeries.subst gMv
              (PowerSeries.toMvPowerSeries 1
                ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n))) =
              PowerSeries.toMvPowerSeries 1
                (PowerSeries.subst g
                  ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n))) := by
            rw [PowerSeries.subst_toMvPowerSeries hgMv_sub]
            exact subst_toMvPowerSeries_comm 1 hg0 _
          rw [← hq, MvPowerSeries.subst_add hgMv_sub, MvPowerSeries.subst_mul hgMv_sub,
            MvPowerSeries.subst_mul hgMv_sub, hg₀, hg₁, hr, map_mul, map_mul]
          ring
        exact hstep _ φ.hom_law
      have hgm_hom : MvPowerSeries.subst gMv (FormalGroup.𝔾ₘ : FormalGroup R).toPowerSeries =
          PowerSeries.subst (FormalGroup.𝔾ₘ : FormalGroup R).toPowerSeries g := by
        simpa [gMv, g, FormalGroup.nsmulSeries_𝔾ₘ, PowerSeries.toMvPowerSeries_X] using
          ((FormalGroup.nsmulHom (FormalGroup.𝔾ₘ : FormalGroup R)
            (a : ZMod (p ^ n)).val).hom).symm
      have hlhs : MvPowerSeries.subst gMv
          (PowerSeries.subst (FormalGroup.𝔾ₘ : FormalGroup R).toPowerSeries φ.toSeries) =
          PowerSeries.subst (FormalGroup.𝔾ₘ : FormalGroup R).toPowerSeries
            (PowerSeries.subst g φ.toSeries) := by
        have hF0 : MvPowerSeries.constantCoeff
            (FormalGroup.𝔾ₘ : FormalGroup R).toPowerSeries = 0 :=
          FormalGroup.zero_constantCoeff _
        have hsub1 : PowerSeries.HasSubst (FormalGroup.𝔾ₘ : FormalGroup R).toPowerSeries :=
          PowerSeries.HasSubst.of_constantCoeff_zero hF0
        rw [mvSubst_powerSeries_subst hF0 hgMv0 φ.toSeries, hgm_hom,
          ← PowerSeries.subst_comp_subst_apply
            (PowerSeries.HasSubst.of_constantCoeff_zero hg0_mv) hsub1]
      have hrhs : MvPowerSeries.subst gMv
          (MvPowerSeries.subst
            (fun i ↦ PowerSeries.toMvPowerSeries i φ.toSeries) F.toPowerSeries) =
          MvPowerSeries.subst
            (fun i ↦ PowerSeries.toMvPowerSeries i (PowerSeries.subst g φ.toSeries))
            F.toPowerSeries := by
        have hφ_sub : MvPowerSeries.HasSubst
            (fun i : Fin 2 ↦ PowerSeries.toMvPowerSeries i φ.toSeries) :=
          MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
            rw [PowerSeries.toMvPowerSeries_apply]
            simpa [MvPowerSeries.constantCoeff_rename] using hφ0_mv
        rw [MvPowerSeries.subst_comp_subst_apply hφ_sub hgMv_sub]
        congr 1
        funext i
        rw [PowerSeries.subst_toMvPowerSeries hgMv_sub]
        exact subst_toMvPowerSeries_comm i hg0 φ.toSeries
      rw [MvPowerSeries.subst_sub hgMv_sub, hlhs, hrhs] at hmem
      exact hmem
    nsmul_compat_toSeries m := by
      have hg_sub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg0_mv
      have hm0 : PowerSeries.constantCoeff
          ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) = 0 :=
        (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries m
      have hcomm : PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) g =
          PowerSeries.subst g ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) := by
        rw [gM_nsmulSeries_subst_gM_nsmulSeries, gM_nsmulSeries_subst_gM_nsmulSeries, mul_comm]
      have heq : PowerSeries.subst (PowerSeries.subst g φ.toSeries) (F.nsmulSeries m) -
          PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m)
            (PowerSeries.subst g φ.toSeries) =
          PowerSeries.subst g
            (PowerSeries.subst φ.toSeries (F.nsmulSeries m) -
              PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) φ.toSeries) := by
        rw [PowerSeries.subst_sub hg_sub,
          ← powerSeries_subst_assoc hg0 φ.constantCoeff_toSeries (F.nsmulSeries m),
          powerSeries_subst_assoc hm0 hg0 φ.toSeries, hcomm,
          ← powerSeries_subst_assoc hg0 hm0 φ.toSeries]
      rw [heq]
      obtain ⟨q, hq⟩ := gM_nsmulSeries_dvd_subst_gM_nsmulSeries (R := R)
        (p ^ n) (a : ZMod (p ^ n)).val
      have hmem := mem_span_subst_of_mem_span hg0 (φ.nsmul_compat_toSeries m)
      rw [hq] at hmem
      exact Ideal.span_le.mpr
        (by rintro z rfl; exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)) hmem
    nsmul_compat_invSeries m := by
      have hm0 : PowerSeries.constantCoeff
          ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) = 0 :=
        (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries m
      have hFm0 : PowerSeries.constantCoeff (F.nsmulSeries m) = 0 :=
        F.constantCoeff_nsmulSeries m
      have hcomm : PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) h =
          PowerSeries.subst h ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) := by
        rw [gM_nsmulSeries_subst_gM_nsmulSeries, gM_nsmulSeries_subst_gM_nsmulSeries, mul_comm]
      have heq : PowerSeries.subst (PowerSeries.subst φ.invSeries h)
            ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) -
          PowerSeries.subst (F.nsmulSeries m) (PowerSeries.subst φ.invSeries h) =
          PowerSeries.subst
            (PowerSeries.subst φ.invSeries ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m)) h -
          PowerSeries.subst (PowerSeries.subst (F.nsmulSeries m) φ.invSeries) h := by
        have hcomp1 : PowerSeries.subst (PowerSeries.subst φ.invSeries h)
              ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) =
            PowerSeries.subst (PowerSeries.subst φ.invSeries
              ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m)) h := by
          rw [← powerSeries_subst_assoc φ.constantCoeff_invSeries hh0 _, ← hcomm,
            powerSeries_subst_assoc φ.constantCoeff_invSeries hm0 h]
        have hcomp2 : PowerSeries.subst (F.nsmulSeries m) (PowerSeries.subst φ.invSeries h) =
            PowerSeries.subst (PowerSeries.subst (F.nsmulSeries m) φ.invSeries) h :=
          powerSeries_subst_assoc hFm0 φ.constantCoeff_invSeries h
        rw [hcomp1, hcomp2]
      rw [heq]
      refine subst_sub_mem_span_of_sub_mem_span h
        (constantCoeff_subst_zero φ.constantCoeff_invSeries hm0)
        (constantCoeff_subst_zero hFm0 φ.constantCoeff_invSeries)
        (φ.nsmul_compat_invSeries m)
    left_inv_mod := by
      have hg_sub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg0_mv
      have heq : PowerSeries.subst (PowerSeries.subst g φ.toSeries)
            (PowerSeries.subst φ.invSeries h) =
          PowerSeries.subst g (PowerSeries.subst (PowerSeries.subst φ.toSeries φ.invSeries) h) := by
        calc
          PowerSeries.subst (PowerSeries.subst g φ.toSeries) (PowerSeries.subst φ.invSeries h)
            = PowerSeries.subst
                (PowerSeries.subst (PowerSeries.subst g φ.toSeries) φ.invSeries) h :=
              powerSeries_subst_assoc (constantCoeff_subst_zero hg0 φ.constantCoeff_toSeries)
                φ.constantCoeff_invSeries h
          _ = PowerSeries.subst
                (PowerSeries.subst g (PowerSeries.subst φ.toSeries φ.invSeries)) h := by
              rw [← powerSeries_subst_assoc hg0 φ.constantCoeff_toSeries φ.invSeries]
          _ = PowerSeries.subst g
                (PowerSeries.subst (PowerSeries.subst φ.toSeries φ.invSeries) h) :=
              (powerSeries_subst_assoc hg0
                (constantCoeff_subst_zero φ.constantCoeff_toSeries φ.constantCoeff_invSeries)
                h).symm
      rw [heq]
      have h1 : PowerSeries.subst (PowerSeries.subst φ.toSeries φ.invSeries) h - h ∈
          Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)} := by
        have hsub := subst_sub_mem_span_of_sub_mem_span h
          (constantCoeff_subst_zero φ.constantCoeff_toSeries φ.constantCoeff_invSeries)
          PowerSeries.constantCoeff_X φ.left_inv_mod
        simpa using hsub
      have h1' : PowerSeries.subst g
          (PowerSeries.subst (PowerSeries.subst φ.toSeries φ.invSeries) h - h) ∈
          Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)} := by
        obtain ⟨q, hq⟩ := gM_nsmulSeries_dvd_subst_gM_nsmulSeries (R := R)
          (p ^ n) (a : ZMod (p ^ n)).val
        have hmem := mem_span_subst_of_mem_span hg0 h1
        rw [hq] at hmem
        exact Ideal.span_le.mpr
          (by rintro z rfl; exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)) hmem
      have h2 : PowerSeries.subst g h - PowerSeries.X ∈
          Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)} := by
        rw [gM_nsmulSeries_subst_gM_nsmulSeries]
        have hmod1 : ((a⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)).val * (a : ZMod (p ^ n)).val %
            (p ^ n) = 1 := by
          have hpn_ne : p ^ n ≠ 1 := (Nat.one_lt_pow (by omega) hp.one_lt).ne'
          have hz : ((a⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (a : ZMod (p ^ n)) = 1 :=
            Units.inv_mul a
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_mul, ZMod.val_one'' hpn_ne] at hv
          exact hv
        exact gM_nsmulSeries_mod_eq_X_of_mod_eq_one hmod1
      rw [PowerSeries.subst_sub hg_sub] at h1'
      have hsum := Ideal.add_mem _ h1' h2
      simp only [sub_add_sub_cancel] at hsum
      exact hsum
    right_inv_mod := by
      have hψ_sub : PowerSeries.HasSubst φ.invSeries :=
        PowerSeries.HasSubst.of_constantCoeff_zero hψ0_mv
      have heq : PowerSeries.subst (PowerSeries.subst φ.invSeries h)
            (PowerSeries.subst g φ.toSeries) =
          PowerSeries.subst φ.invSeries
            (PowerSeries.subst (PowerSeries.subst h g) φ.toSeries) := by
        calc
          PowerSeries.subst (PowerSeries.subst φ.invSeries h) (PowerSeries.subst g φ.toSeries)
            = PowerSeries.subst
                (PowerSeries.subst (PowerSeries.subst φ.invSeries h) g) φ.toSeries :=
              powerSeries_subst_assoc (constantCoeff_subst_zero φ.constantCoeff_invSeries hh0)
                hg0 φ.toSeries
          _ = PowerSeries.subst (PowerSeries.subst φ.invSeries (PowerSeries.subst h g))
                φ.toSeries := by
              rw [← powerSeries_subst_assoc φ.constantCoeff_invSeries hh0 g]
          _ = PowerSeries.subst φ.invSeries
                (PowerSeries.subst (PowerSeries.subst h g) φ.toSeries) :=
              (powerSeries_subst_assoc φ.constantCoeff_invSeries
                (constantCoeff_subst_zero hh0 hg0) φ.toSeries).symm
      rw [heq]
      have hgh : PowerSeries.subst h g - PowerSeries.X ∈
          Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)} := by
        rw [gM_nsmulSeries_subst_gM_nsmulSeries]
        have hmod1 : (a : ZMod (p ^ n)).val * ((a⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)).val %
            (p ^ n) = 1 := by
          have hpn_ne : p ^ n ≠ 1 := (Nat.one_lt_pow (by omega) hp.one_lt).ne'
          have hz : (a : ZMod (p ^ n)) * ((a⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = 1 :=
            Units.mul_inv a
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_mul, ZMod.val_one'' hpn_ne] at hv
          exact hv
        exact gM_nsmulSeries_mod_eq_X_of_mod_eq_one hmod1
      have h1 : PowerSeries.subst (PowerSeries.subst h g) φ.toSeries - φ.toSeries ∈
          Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)} := by
        have hsub := subst_sub_mem_span_of_sub_mem_span φ.toSeries
          (constantCoeff_subst_zero hh0 hg0) PowerSeries.constantCoeff_X hgh
        simpa using hsub
      have h1' : PowerSeries.subst φ.invSeries
          (PowerSeries.subst (PowerSeries.subst h g) φ.toSeries - φ.toSeries) ∈
          Ideal.span {F.nsmulSeries (p ^ n)} := by
        have hmem := mem_span_subst_of_mem_span φ.constantCoeff_invSeries h1
        exact Ideal.span_le.mpr (by rintro z rfl; exact invSeries_torsion_fwd φ) hmem
      rw [PowerSeries.subst_sub hψ_sub] at h1'
      have hsum := Ideal.add_mem _ h1' φ.right_inv_mod
      simp only [sub_add_sub_cancel] at hsum
      exact hsum }

theorem IgusaTriv.diamondAct_equiv {R : Type*} [CommRing R] {F : FormalGroup R}
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hnil : IsNilpotent (p : R))
    (a : (ZMod (p ^ n))ˣ) {φ₁ φ₂ : IgusaTriv F p n} (h : φ₁.Equiv φ₂) :
    (IgusaTriv.diamondAct hp hn hnil a φ₁).Equiv (IgusaTriv.diamondAct hp hn hnil a φ₂) := by
  let g := (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (a : ZMod (p ^ n)).val
  have hg0 : PowerSeries.constantCoeff g = 0 :=
    (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries _
  have hg0_mv : MvPowerSeries.constantCoeff g = 0 := by
    simpa [PowerSeries.constantCoeff] using hg0
  have hg_sub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg0_mv
  change PowerSeries.subst g φ₁.toSeries - PowerSeries.subst g φ₂.toSeries ∈
    Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)}
  rw [← PowerSeries.subst_sub hg_sub]
  obtain ⟨q, hq⟩ := gM_nsmulSeries_dvd_subst_gM_nsmulSeries (R := R) (p ^ n) (a : ZMod (p ^ n)).val
  have hmem := mem_span_subst_of_mem_span hg0 h
  rw [hq] at hmem
  exact Ideal.span_le.mpr
    (by rintro z rfl; exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)) hmem

/-- Diamond action of `(ZMod (p^n))ˣ` on equivalence classes of level-`p^n` Igusa
trivializations `IgusaTrivClass F p n`. -/
noncomputable def IgusaTrivClass.diamondAct {R : Type*} [CommRing R] {F : FormalGroup R}
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hnil : IsNilpotent (p : R))
    (a : (ZMod (p ^ n))ˣ) : IgusaTrivClass F p n → IgusaTrivClass F p n :=
  Quotient.map (IgusaTriv.diamondAct hp hn hnil a)
    (fun _ _ h ↦ IgusaTriv.diamondAct_equiv hp hn hnil a h)

@[scoped simp]
theorem IgusaTrivClass.diamondAct_mk {R : Type*} [CommRing R] {F : FormalGroup R}
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hnil : IsNilpotent (p : R))
    (a : (ZMod (p ^ n))ˣ) (φ : IgusaTriv F p n) :
    IgusaTrivClass.diamondAct hp hn hnil a ⟦φ⟧ = ⟦IgusaTriv.diamondAct hp hn hnil a φ⟧ := by
  unfold IgusaTrivClass.diamondAct
  rfl

theorem IgusaTrivClass.diamondAct_one {R : Type*} [CommRing R] {F : FormalGroup R}
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hnil : IsNilpotent (p : R))
    (x : IgusaTrivClass F p n) :
    IgusaTrivClass.diamondAct hp hn hnil 1 x = x := by
  induction x using Quotient.inductionOn with
  | h φ =>
    apply Quotient.sound
    change PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries
        ((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)).val) φ.toSeries - φ.toSeries ∈
      Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)}
    have hpn_ne : p ^ n ≠ 1 := (Nat.one_lt_pow (by omega) hp.one_lt).ne'
    have hv : ((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)).val = 1 := by
      simpa using ZMod.val_one'' hpn_ne
    rw [hv, show (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries 1 = PowerSeries.X by simp]
    simp

theorem IgusaTrivClass.diamondAct_mul {R : Type*} [CommRing R] {F : FormalGroup R}
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hnil : IsNilpotent (p : R))
    (a b : (ZMod (p ^ n))ˣ) (x : IgusaTrivClass F p n) :
    IgusaTrivClass.diamondAct hp hn hnil (a * b) x =
      IgusaTrivClass.diamondAct hp hn hnil a
        (IgusaTrivClass.diamondAct hp hn hnil b x) := by
  induction x using Quotient.inductionOn with
  | h φ =>
    apply Quotient.sound
    have ha0 : PowerSeries.constantCoeff
        ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (a : ZMod (p ^ n)).val) = 0 :=
      (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries _
    have hb0 : PowerSeries.constantCoeff
        ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (b : ZMod (p ^ n)).val) = 0 :=
      (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries _
    have hab0 : PowerSeries.constantCoeff
        ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries ((a * b : (ZMod (p ^ n))ˣ) :
          ZMod (p ^ n)).val) = 0 :=
      (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries _
    change PowerSeries.subst
        ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries ((a * b : (ZMod (p ^ n))ˣ) :
          ZMod (p ^ n)).val) φ.toSeries -
        PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (a : ZMod (p ^ n)).val)
          (PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (b : ZMod (p ^ n)).val)
            φ.toSeries) ∈
      Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)}
    rw [powerSeries_subst_assoc ha0 hb0 φ.toSeries, gM_nsmulSeries_subst_gM_nsmulSeries]
    refine subst_sub_mem_span_of_sub_mem_span φ.toSeries hab0
      ((FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries _) ?_
    refine gM_nsmulSeries_mod_eq_of_mod_eq ?_
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hz : ((a * b : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) =
        (a : ZMod (p ^ n)) * (b : ZMod (p ^ n)) := Units.val_mul a b
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_mul, mul_comm (a : ZMod (p ^ n)).val] at hv
    have hlt : ((a * b : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)).val < p ^ n :=
      ZMod.val_lt _
    rw [hv, Nat.mod_eq_of_lt (by rw [← hv]; exact hlt)]

theorem IgusaTrivClass.diamondAct_restrictLevel {R : Type*} [CommRing R] {F : FormalGroup R}
    {p n₁ n₂ : ℕ} (hp : p.Prime) (hn₁ : 1 ≤ n₁) (h : n₁ ≤ n₂) (hnil : IsNilpotent (p : R))
    (a : (ZMod (p ^ n₂))ˣ) (φ : IgusaTriv F p n₂) :
    ((IgusaTriv.diamondAct hp (by omega) hnil a φ).restrictLevel h).Equiv
      (IgusaTriv.diamondAct hp hn₁ hnil (zmodPowUnitsMap p h a) (φ.restrictLevel h)) := by
  rw [IgusaTriv.Equiv]
  unfold IgusaTriv.diamondAct
  dsimp only
  rw [IgusaTriv.restrictLevel_toSeries, IgusaTriv.restrictLevel_toSeries]
  refine subst_sub_mem_span_of_sub_mem_span φ.toSeries
    ((FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries _)
    ((FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries _) ?_
  refine gM_nsmulSeries_mod_eq_of_mod_eq ?_
  have : NeZero (p ^ n₁) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcast : ((zmodPowUnitsMap p h a : (ZMod (p ^ n₁))ˣ) : ZMod (p ^ n₁)) =
      ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ n₁)) (a : ZMod (p ^ n₂)) :=
    coe_zmodPowUnitsMap p h a
  have hval : ((zmodPowUnitsMap p h a : (ZMod (p ^ n₁))ˣ) : ZMod (p ^ n₁)).val =
      (a : ZMod (p ^ n₂)).val % (p ^ n₁) := by
    rw [hcast]
    have : NeZero (p ^ n₂) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hz : ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ n₁)) (a : ZMod (p ^ n₂)) =
        (((a : ZMod (p ^ n₂)).val : ℕ) : ZMod (p ^ n₁)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod (p ^ n₂))]
      simp
    rw [hz, ZMod.val_natCast]
  rw [hval, Nat.mod_mod]

/-- Profinite `ℤ_[p]ˣ`-diamond action on level-`p^n` Igusa trivialization classes, factoring
through `padicUnitsToZModPow p n : ℤ_[p]ˣ →* (ZMod (p^n))ˣ`. -/
noncomputable def IgusaTrivClass.padicDiamondAct {R : Type*} [CommRing R] {F : FormalGroup R}
    {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hnil : IsNilpotent (p : R))
    (a : ℤ_[p]ˣ) (x : IgusaTrivClass F p n) : IgusaTrivClass F p n :=
  IgusaTrivClass.diamondAct Fact.out hn hnil (padicUnitsToZModPow p n a) x

theorem IgusaTrivClass.padicDiamondAct_one {R : Type*} [CommRing R] {F : FormalGroup R}
    {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hnil : IsNilpotent (p : R))
    (x : IgusaTrivClass F p n) :
    IgusaTrivClass.padicDiamondAct hn hnil 1 x = x := by
  simp [IgusaTrivClass.padicDiamondAct, IgusaTrivClass.diamondAct_one]

theorem IgusaTrivClass.padicDiamondAct_mul {R : Type*} [CommRing R] {F : FormalGroup R}
    {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hnil : IsNilpotent (p : R))
    (a b : ℤ_[p]ˣ) (x : IgusaTrivClass F p n) :
    IgusaTrivClass.padicDiamondAct hn hnil (a * b) x =
      IgusaTrivClass.padicDiamondAct hn hnil a
        (IgusaTrivClass.padicDiamondAct hn hnil b x) := by
  simp [IgusaTrivClass.padicDiamondAct, map_mul, IgusaTrivClass.diamondAct_mul]

theorem IgusaTrivClass.padicDiamondAct_eq_of_sub_mem_span {R : Type*} [CommRing R]
    {F : FormalGroup R} {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hnil : IsNilpotent (p : R))
    {a b : ℤ_[p]ˣ} (hab : (a : ℤ_[p]) - (b : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n})
    (x : IgusaTrivClass F p n) :
    IgusaTrivClass.padicDiamondAct hn hnil a x =
      IgusaTrivClass.padicDiamondAct hn hnil b x := by
  simp only [IgusaTrivClass.padicDiamondAct,
    (padicUnitsToZModPow_eq_iff p n a b).mpr hab]

private theorem pow_prime_pow_one_add_mem_span {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime)
    (t : B) : ∀ n : ℕ, (1 + t) ^ (p ^ n) - (1 + t ^ (p ^ n)) ∈ Ideal.span {(p : B)} := by
  intro n
  let q : B →+* B ⧸ Ideal.span {(p : B)} := Ideal.Quotient.mk (Ideal.span {(p : B)})
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_add, map_one, map_add, map_one,
    map_pow, sub_eq_zero]
  have hp0 : (p : B ⧸ Ideal.span {(p : B)}) = 0 := by
    change q p = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hadd_p : ∀ u v : B ⧸ Ideal.span {(p : B)}, (u + v) ^ p = u ^ p + v ^ p := by
    intro u v
    rw [add_pow, Finset.sum_range_succ, Finset.sum_eq_single 0]
    · simp [Nat.choose_zero_right, Nat.choose_self, add_comm]
    · intro i hi hi0
      have hlt : i < p := Finset.mem_range.mp hi
      obtain ⟨c, hc⟩ := hp.dvd_choose_self hi0 hlt
      have hcast : (p.choose i : B ⧸ Ideal.span {(p : B)}) = 0 := by
        rw [hc, Nat.cast_mul, hp0, zero_mul]
      rw [hcast, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hp.pos) hnot
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [pow_succ, pow_mul, ihn, pow_mul]
    simpa using hadd_p 1 (q t ^ p ^ n)

theorem muPowGen_nilpotent_of_isNilpotent {R : Type*} [CommRing R] {p n : ℕ}
    (hp : p.Prime) (hnil : IsNilpotent (p : R)) :
    IsNilpotent (muPowGen R p n) := by
  obtain ⟨m, hm⟩ := hnil
  have hmem : (muPowGen R p n) ^ (p ^ n) ∈
      Ideal.span {(p : MuPowCoordRing R p n)} := by
    have hdiff := pow_prime_pow_one_add_mem_span p hp (muPowGen R p n) n
    rw [one_add_muPowGen_pow_eq_one, show (1 : MuPowCoordRing R p n) -
      (1 + muPowGen R p n ^ (p ^ n)) = -(muPowGen R p n ^ (p ^ n)) by ring] at hdiff
    simpa using Submodule.neg_mem _ hdiff
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨m * p ^ n, ?_⟩
  rw [mul_comm, pow_mul, hq, mul_pow]
  have hpm : (p : MuPowCoordRing R p n) ^ m = 0 := by
    rw [← map_natCast (algebraMap R (MuPowCoordRing R p n)) p, ← map_pow, hm, map_zero]
  rw [hpm, zero_mul]

/-- Truncated evaluation `R⟦X⟧ →ₐ[R] MuPowCoordRing R p n` when `p` is nilpotent in `R`,
sending `((1 + X)^{p^n} - 1)` to `0`. -/
noncomputable def evalMuPow {R : Type*} [CommRing R] {p n : ℕ}
    (hp : p.Prime) (hnil : IsNilpotent (p : R)) :
    PowerSeries R →ₐ[R] MuPowCoordRing R p n :=
  let N := Classical.choose (muPowGen_nilpotent_of_isNilpotent (R := R) (n := n) hp hnil)
  have hN : (muPowGen R p n) ^ N = 0 :=
    Classical.choose_spec (muPowGen_nilpotent_of_isNilpotent (R := R) (n := n) hp hnil)
  { toFun := fun f ↦ ∑ d ∈ Finset.range N, PowerSeries.coeff d f • (muPowGen R p n) ^ d
    map_one' := by
      by_cases hN0 : N = 0
      · rw [hN0] at hN ⊢
        simp only [pow_zero] at hN
        rw [Finset.range_zero, Finset.sum_empty]
        exact hN.symm
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN0
        rw [hk, Finset.sum_eq_single 0]
        · simp [PowerSeries.coeff_one]
        · intro d _ hd0
          simp [PowerSeries.coeff_one, hd0]
        · simp
    map_mul' := fun f g ↦ by
      have hpow_zero : ∀ k, N ≤ k → (muPowGen R p n) ^ k = 0 := fun k hk ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [pow_add, hN, zero_mul]
      let F : ℕ → ℕ → MuPowCoordRing R p n := fun i j ↦
        (PowerSeries.coeff i f * PowerSeries.coeff j g) • (muPowGen R p n) ^ (i + j)
      have hprod :
          (∑ i ∈ Finset.range N, PowerSeries.coeff i f • (muPowGen R p n) ^ i) *
            (∑ j ∈ Finset.range N, PowerSeries.coeff j g • (muPowGen R p n) ^ j) =
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [F, smul_mul_smul_comm, pow_add]
      have hlhs :
          ∑ d ∈ Finset.range N, PowerSeries.coeff d (f * g) • (muPowGen R p n) ^ d =
            ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              if i + j = d then F i j else 0 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_lt : d < N := Finset.mem_range.mp hd
        rw [PowerSeries.coeff_mul, Finset.sum_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ (PowerSeries.coeff i f * PowerSeries.coeff j g) • (muPowGen R p n) ^ d)]
        symm
        have hinner : ∀ i ∈ Finset.range N,
            (∑ j ∈ Finset.range N, if i + j = d then F i j else 0) =
              if i ≤ d then F i (d - i) else 0 := by
          intro i _
          by_cases hid : i ≤ d
          · simp only [hid, ↓reduceIte]
            rw [Finset.sum_eq_single (d - i)]
            · simp [show i + (d - i) = d by omega]
            · intro j _ hjne
              simp [show i + j ≠ d by omega]
            · intro hnot
              exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · simp only [hid, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [show i + j ≠ d by omega]
        rw [Finset.sum_congr rfl hinner]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N))]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          simp [F, hid, Nat.add_sub_of_le hid]
        · intro i _ hnot
          have hid : ¬ i ≤ d := by
            simp only [Finset.mem_range, not_lt] at hnot
            omega
          simp [hid]
      rw [hlhs, hprod, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i + j < N
      · rw [Finset.sum_eq_single (i + j)]
        · simp
        · intro d _ hdne
          simp [hdne.symm]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hij) hnot
      · have hge : N ≤ i + j := by omega
        have hF0 : F i j = 0 := by simp [F, hpow_zero _ hge]
        rw [hF0]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hd_lt : d < N := Finset.mem_range.mp hd
        simp [show i + j ≠ d by omega]
    map_zero' := by simp
    map_add' := fun f g ↦ by
      simp only [map_add, add_smul, Finset.sum_add_distrib]
    commutes' := fun r ↦ by
      by_cases hN0 : N = 0
      · rw [hN0] at hN ⊢
        simp only [pow_zero] at hN
        have h0 : algebraMap R (MuPowCoordRing R p n) r = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, hN, smul_zero]
        rw [Finset.range_zero, Finset.sum_empty, h0]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN0
        rw [hk, Finset.sum_eq_single 0]
        · rw [← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_C]
          simp only [ite_true, Algebra.smul_def, pow_zero, mul_one]
        · intro d _ hd0
          simp [PowerSeries.coeff_C, hd0]
        · simp }

theorem evalMuPow_X {R : Type*} [CommRing R] {p n : ℕ}
    (hp : p.Prime) (hnil : IsNilpotent (p : R)) :
    evalMuPow (n := n) hp hnil PowerSeries.X = muPowGen R p n := by
  let N := Classical.choose (muPowGen_nilpotent_of_isNilpotent (R := R) (n := n) hp hnil)
  have hN : (muPowGen R p n) ^ N = 0 :=
    Classical.choose_spec (muPowGen_nilpotent_of_isNilpotent (R := R) (n := n) hp hnil)
  change ∑ d ∈ Finset.range N, PowerSeries.coeff d (PowerSeries.X : PowerSeries R) •
    (muPowGen R p n) ^ d = muPowGen R p n
  by_cases hN0 : N = 0
  · rw [hN0] at hN ⊢
    simp only [pow_zero] at hN
    rw [Finset.range_zero, Finset.sum_empty, ← one_mul (muPowGen R p n), hN, zero_mul]
  · by_cases hN1 : N = 1
    · rw [hN1] at hN ⊢
      simp only [pow_one] at hN
      rw [Finset.range_one, Finset.sum_singleton, hN, PowerSeries.coeff_X]
      simp
    · have hge2 : 2 ≤ N := by omega
      rw [Finset.sum_eq_single 1]
      · simp
      · intro d _ hd1
        simp [PowerSeries.coeff_X, hd1]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

@[scoped simp]
theorem evalMuPow_nsmulSeries {R : Type*} [CommRing R] {p n : ℕ}
    (hp : p.Prime) (hnil : IsNilpotent (p : R)) (k : ℕ) :
    evalMuPow (n := n) hp hnil ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries k) =
      (1 + muPowGen R p n) ^ k - 1 := by
  rw [FormalGroup.nsmulSeries_𝔾ₘ, map_sub, map_pow, map_add, map_one, evalMuPow_X]

theorem evalMuPow_nsmulSeries_eq_zero {R : Type*} [CommRing R] {p n : ℕ}
    (hp : p.Prime) (hnil : IsNilpotent (p : R)) :
    evalMuPow (n := n) hp hnil ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)) = 0 := by
  rw [evalMuPow_nsmulSeries, one_add_muPowGen_pow_eq_one, sub_self]

theorem linearIndependent_one_add_muPowGen {R : Type*} [CommRing R] [Nontrivial R] {p n : ℕ}
    (hpn : 1 ≤ p ^ n) (c : Fin (p ^ n) → R)
    (hc : ∑ i : Fin (p ^ n), c i • (1 + muPowGen R p n) ^ i.val = 0) :
    ∀ i : Fin (p ^ n), c i = 0 := by
  classical
  by_contra hne
  push Not at hne
  let S : Finset (Fin (p ^ n)) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k : Fin (p ^ n) := S.max' hS
  have hk_mem : k ∈ S := Finset.max'_mem S hS
  have hck : c k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ∀ i : Fin (p ^ n), k < i → c i = 0 := fun i hi ↦ by
    by_contra hci
    have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
    exact absurd (Finset.le_max' S i him) (not_le_of_gt hi)
  let pb := muPowPowerBasis R hpn
  have hdim : pb.dim = p ^ n := muPowPowerBasis_dim R hpn
  let k' : Fin pb.dim := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hdim.symm⟩
  have hgen : pb.gen = muPowGen R p n := muPowPowerBasis_gen R hpn
  have hpow_repr : ∀ (m : ℕ) (hm : m < p ^ n),
      pb.basis.repr (muPowGen R p n ^ m) k' = if m = k.val then 1 else 0 := by
    intro m hm
    let m' : Fin pb.dim := ⟨m, Nat.lt_of_lt_of_eq hm hdim.symm⟩
    have hm_eq : muPowGen R p n ^ m = pb.basis m' := by
      rw [pb.basis_eq_pow, hgen]
    rw [hm_eq, Module.Basis.repr_self, Finsupp.single_apply]
    simp [m', k', Fin.ext_iff]
  have hone_add_repr : ∀ i : Fin (p ^ n), i ≤ k →
      pb.basis.repr ((1 + muPowGen R p n) ^ i.val) k' = if i = k then 1 else 0 := by
    intro i hik
    have hbin : (1 + muPowGen R p n) ^ i.val =
        ∑ j ∈ Finset.range (i.val + 1),
          muPowGen R p n ^ j * (i.val.choose j : MuPowCoordRing R p n) := by
      rw [add_comm 1 (muPowGen R p n), add_pow]
      simp only [one_pow, mul_one]
    rw [hbin, map_sum, Finset.sum_apply']
    have hterm : ∀ j ∈ Finset.range (i.val + 1),
        pb.basis.repr (muPowGen R p n ^ j * (i.val.choose j : MuPowCoordRing R p n)) k' =
          if j = k.val then (i.val.choose j : R) else 0 := by
      intro j hj
      have hj_lt : j < p ^ n := by
        have := Finset.mem_range.mp hj
        omega
      rw [mul_comm, ← smul_eq_mul, Nat.cast_smul_eq_nsmul, map_nsmul, Finsupp.coe_smul,
        Pi.smul_apply, hpow_repr j hj_lt]
      split_ifs with hj_eq
      · simp
      · simp
    rw [Finset.sum_congr rfl hterm]
    split_ifs with heq
    · subst heq
      rw [Finset.sum_eq_single k.val]
      · simp [Nat.choose_self]
      · intro j _ hji
        simp [hji]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    · have hlt : i.val < k.val := lt_of_le_of_ne hik (fun h ↦ heq (Fin.ext h))
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < i.val + 1 := Finset.mem_range.mp hj
      have hne : j ≠ k.val := by omega
      simp [hne]
  have htot := congrArg (fun z ↦ pb.basis.repr z k') hc
  rw [map_zero] at htot
  simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.coe_zero, Pi.zero_apply] at htot
  have hsum_eq : ∑ i : Fin (p ^ n), c i • (pb.basis.repr ((1 + muPowGen R p n) ^ i.val)) k' =
      c k := by
    rw [Finset.sum_eq_single k]
    · rw [hone_add_repr k (le_refl k)]
      simp
    · intro i _ hik
      by_cases hle : i ≤ k
      · rw [hone_add_repr i hle]
        simp [hik]
      · have hgt : k < i := lt_of_not_ge hle
        rw [hk_max i hgt, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  rw [hsum_eq] at htot
  exact hck htot

theorem IgusaTrivClass.diamondAct_injective {R : Type*} [CommRing R] [Nontrivial R]
    {F : FormalGroup R} {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hnil : IsNilpotent (p : R))
    (x : IgusaTrivClass F p n) :
    Function.Injective (fun a ↦ IgusaTrivClass.diamondAct hp hn hnil a x) := by
  induction x using Quotient.inductionOn with
  | h φ =>
    intro a b hab
    have heq : (IgusaTriv.diamondAct hp hn hnil a φ).Equiv
        (IgusaTriv.diamondAct hp hn hnil b φ) :=
      Quotient.exact hab
    change PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (a : ZMod (p ^ n)).val)
        φ.toSeries -
        PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (b : ZMod (p ^ n)).val)
        φ.toSeries ∈
      Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)} at heq
    let gₐ := (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (a : ZMod (p ^ n)).val
    let g_b := (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (b : ZMod (p ^ n)).val
    have hgₐ0 : PowerSeries.constantCoeff gₐ = 0 :=
      (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries _
    have hgb0 : PowerSeries.constantCoeff g_b = 0 :=
      (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries _
    have hsub_inv : PowerSeries.subst (PowerSeries.subst gₐ φ.toSeries) φ.invSeries -
        PowerSeries.subst (PowerSeries.subst g_b φ.toSeries) φ.invSeries ∈
        Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)} :=
      subst_sub_mem_span_of_sub_mem_span φ.invSeries
        (constantCoeff_subst_zero hgₐ0 φ.constantCoeff_toSeries)
        (constantCoeff_subst_zero hgb0 φ.constantCoeff_toSeries) heq
    rw [← powerSeries_subst_assoc hgₐ0 φ.constantCoeff_toSeries φ.invSeries,
      ← powerSeries_subst_assoc hgb0 φ.constantCoeff_toSeries φ.invSeries] at hsub_inv
    have hleft : ∀ k : ℕ,
        let g := (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries k
        PowerSeries.subst g (PowerSeries.subst φ.toSeries φ.invSeries) - g ∈
          Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)} := by
      intro k g
      have hg0 : PowerSeries.constantCoeff g = 0 :=
        (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries _
      have h1 := mem_span_subst_of_mem_span hg0 φ.left_inv_mod
      have hg0_mv : MvPowerSeries.constantCoeff g = 0 := by
        simpa [PowerSeries.constantCoeff] using hg0
      have hg_sub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg0_mv
      rw [PowerSeries.subst_sub hg_sub, PowerSeries.subst_X hg_sub] at h1
      obtain ⟨q, hq⟩ := gM_nsmulSeries_dvd_subst_gM_nsmulSeries (R := R) (p ^ n) k
      rw [hq] at h1
      exact Ideal.span_le.mpr
        (by rintro z rfl; exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)) h1
    have hdiff : gₐ - g_b ∈
        Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)} := by
      have ha_err := hleft (a : ZMod (p ^ n)).val
      have hb_err := hleft (b : ZMod (p ^ n)).val
      have hcomb := Ideal.sub_mem _ (Ideal.add_mem _ hsub_inv hb_err) ha_err
      have hid : gₐ - g_b =
          (PowerSeries.subst gₐ (PowerSeries.subst φ.toSeries φ.invSeries) -
            PowerSeries.subst g_b (PowerSeries.subst φ.toSeries φ.invSeries)) +
          (PowerSeries.subst g_b (PowerSeries.subst φ.toSeries φ.invSeries) - g_b) -
          (PowerSeries.subst gₐ (PowerSeries.subst φ.toSeries φ.invSeries) - gₐ) := by
        ring
      rwa [hid]
    have hker : (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n) ∈
        RingHom.ker (evalMuPow (n := n) hp hnil).toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        evalMuPow_nsmulSeries_eq_zero hp hnil]
    have heval := Ideal.span_le.mpr (by rintro z rfl; exact hker) hdiff
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      evalMuPow_nsmulSeries, evalMuPow_nsmulSeries, sub_eq_zero] at heval
    have heq_pow : (1 + muPowGen R p n) ^ (a : ZMod (p ^ n)).val =
        (1 + muPowGen R p n) ^ (b : ZMod (p ^ n)).val :=
      sub_left_inj.mp heval
    have hval_eq : (a : ZMod (p ^ n)).val = (b : ZMod (p ^ n)).val := by
      by_contra hne
      have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
      let iₐ : Fin (p ^ n) := ⟨(a : ZMod (p ^ n)).val, ZMod.val_lt _⟩
      let i_b : Fin (p ^ n) := ⟨(b : ZMod (p ^ n)).val, ZMod.val_lt _⟩
      have hi_ne : iₐ ≠ i_b := fun h ↦ hne (congrArg Fin.val h)
      let c : Fin (p ^ n) → R := fun i ↦ if i = iₐ then 1 else if i = i_b then -1 else 0
      have hsum0 : ∑ i : Fin (p ^ n), c i • (1 + muPowGen R p n) ^ i.val = 0 := by
        have hsplit : ∑ i : Fin (p ^ n), c i • (1 + muPowGen R p n) ^ i.val =
            c iₐ • (1 + muPowGen R p n) ^ iₐ.val +
              c i_b • (1 + muPowGen R p n) ^ i_b.val := by
          rw [← Finset.sum_add_sum_compl {iₐ, i_b}]
          have hpair : ∑ i ∈ ({iₐ, i_b} : Finset (Fin (p ^ n))),
              c i • (1 + muPowGen R p n) ^ i.val =
              c iₐ • (1 + muPowGen R p n) ^ iₐ.val +
                c i_b • (1 + muPowGen R p n) ^ i_b.val :=
            Finset.sum_pair hi_ne
          have hrest : ∑ i ∈ ({iₐ, i_b} : Finset (Fin (p ^ n)))ᶜ,
              c i • (1 + muPowGen R p n) ^ i.val = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [c, hi.1, hi.2]
          rw [hpair, hrest, add_zero]
        rw [hsplit]
        simp [c, hi_ne.symm, iₐ, i_b, heq_pow]
      have hzero := linearIndependent_one_add_muPowGen (Nat.one_le_pow n p hp.pos) c hsum0 iₐ
      simp [c] at hzero
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ext
    rw [← ZMod.natCast_zmod_val (a : ZMod (p ^ n)),
      ← ZMod.natCast_zmod_val (b : ZMod (p ^ n)), hval_eq]

end IgusaTrivDiamond

/-! ### 3. Projective-Inductive Ordinary Igusa Tower -/

section PadicIgusaTower

/-- A projective-inductive ordinary Igusa tower at prime `p`:
compatible `p`-adic base rings `base m` (annihilated by `p^m`) and finite level-`p^n` covers
`ring n m` equipped with injective horizontal transitions (`n₁ ≤ n₂`), surjective vertical
reductions (`m₁ ≤ m₂`) with kernel `(p^{m₁})`, `p`-flatness, and `(ZMod (p^n))ˣ`-Galois
descent `(ring n m)^{(ZMod (p^n))ˣ} = base m`. -/
structure PadicIgusaTower (p : ℕ) where
  /-- The ordinary base ring `S_m` at truncation level `m` (annihilated by `p^m`). -/
  base : ℕ → Type*
  /-- The level-`p^n` Igusa cover ring `A_{n,m}` over `base m`. -/
  ring : ℕ → ℕ → Type*
  [baseCommRing : ∀ m, CommRing (base m)]
  [ringCommRing : ∀ n m, CommRing (ring n m)]
  [ringAlgebra : ∀ n m, Algebra (base m) (ring n m)]
  /-- Surjective vertical reduction `base m₂ →+* base m₁` for `m₁ ≤ m₂`. -/
  baseTrans : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → base m₂ →+* base m₁
  baseTrans_self : ∀ m : ℕ, baseTrans (le_refl m) = RingHom.id _
  baseTrans_comp : ∀ {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃),
    (baseTrans h₁₂).comp (baseTrans h₂₃) = baseTrans (h₁₂.trans h₂₃)
  baseTrans_surjective : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂), Function.Surjective (baseTrans h)
  base_natCast_pow_eq_zero : ∀ m : ℕ, (p : base m) ^ m = 0
  baseTrans_ker : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : base m₂),
    baseTrans h x = 0 ↔ x ∈ Ideal.span {(p : base m₂) ^ m₁}
  base_p_flat : ∀ {m k : ℕ}, k ≤ m → ∀ x : base m,
    (p : base m) ^ k * x = 0 → x ∈ Ideal.span {(p : base m) ^ (m - k)}
  /-- Injective horizontal transition `ring n₁ m →ₐ[base m] ring n₂ m` for `n₁ ≤ n₂`. -/
  horiz : ∀ {n₁ n₂ m : ℕ}, n₁ ≤ n₂ → ring n₁ m →ₐ[base m] ring n₂ m
  horiz_self : ∀ n m : ℕ, horiz (le_refl n) (m := m) = AlgHom.id _ _
  horiz_comp : ∀ {n₁ n₂ n₃ m : ℕ} (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃),
    (horiz h₂₃ (m := m)).comp (horiz h₁₂) = horiz (h₁₂.trans h₂₃)
  horiz_injective : ∀ {n₁ n₂ m : ℕ} (h : n₁ ≤ n₂), Function.Injective (horiz h (m := m))
  /-- Surjective vertical reduction `ring n m₂ →+* ring n m₁` for `m₁ ≤ m₂`. -/
  vert : ∀ {n m₁ m₂ : ℕ}, m₁ ≤ m₂ → ring n m₂ →+* ring n m₁
  vert_self : ∀ n m : ℕ, vert (le_refl m) (n := n) = RingHom.id _
  vert_comp : ∀ {n m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃),
    (vert h₁₂ (n := n)).comp (vert h₂₃) = vert (h₁₂.trans h₂₃)
  vert_surjective : ∀ {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂), Function.Surjective (vert h (n := n))
  vert_algebraMap : ∀ {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (b : base m₂),
    vert h (algebraMap (base m₂) (ring n m₂) b) =
      algebraMap (base m₁) (ring n m₁) (baseTrans h b)
  vert_horiz : ∀ {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (x : ring n₁ m₂),
    vert hm (horiz hn x) = horiz hn (vert hm x)
  vert_ker : ∀ {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : ring n m₂),
    vert h x = 0 ↔ x ∈ Ideal.span {(p : ring n m₂) ^ m₁}
  ring_p_flat : ∀ {n m k : ℕ}, k ≤ m → ∀ x : ring n m,
    (p : ring n m) ^ k * x = 0 → x ∈ Ideal.span {(p : ring n m) ^ (m - k)}
  algebraMap_injective : ∀ n m : ℕ, Function.Injective (algebraMap (base m) (ring n m))
  /-- Diamond group action `(ZMod (p^n))ˣ →* Aut_{base m}(ring n m)`. -/
  diamond : ∀ n m : ℕ, (ZMod (p ^ n))ˣ →* (ring n m ≃ₐ[base m] ring n m)
  diamond_horiz : ∀ {n₁ n₂ m : ℕ} (h : n₁ ≤ n₂) (a : (ZMod (p ^ n₂))ˣ) (x : ring n₁ m),
    diamond n₂ m a (horiz h x) = horiz h (diamond n₁ m (zmodPowUnitsMap p h a) x)
  diamond_vert : ∀ {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (a : (ZMod (p ^ n))ˣ) (x : ring n m₂),
    vert h (diamond n m₂ a x) = diamond n m₁ a (vert h x)
  diamond_invariant_iff : ∀ {n m : ℕ} (x : ring n m),
    (∀ a : (ZMod (p ^ n))ˣ, diamond n m a x = x) ↔
      ∃ b : base m, algebraMap (base m) (ring n m) b = x

attribute [instance] PadicIgusaTower.baseCommRing PadicIgusaTower.ringCommRing
  PadicIgusaTower.ringAlgebra

end PadicIgusaTower

section Witnesses

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/- Non-vacuity witness: over `ZMod 25`, the diamond action of `(ZMod 25)ˣ` on
`IgusaTrivClass 𝔾ₘ 5 2` is injective, and `1 + 25 ∈ ker(ℤ_[5]ˣ → (ZMod 25)ˣ)`. -/
example :
    (have : Nontrivial (ZMod 25) := ⟨⟨0, 1, by decide⟩⟩;
    Function.Injective (fun a : (ZMod (5 ^ 2))ˣ ↦
      IgusaTrivClass.diamondAct (R := ZMod 25) (F := FormalGroup.𝔾ₘ) (by decide) (by decide)
        ⟨2, by decide⟩ a ⟦IgusaTriv.reflGm (ZMod 25) 5 2⟧)) ∧
      (∃ u : ℤ_[5]ˣ, (u : ℤ_[5]) = 1 + 25 ∧ padicUnitsToZModPow 5 2 u = 1) := by
  refine ⟨?_, ?_⟩
  · have : Nontrivial (ZMod 25) := ⟨⟨0, 1, by decide⟩⟩
    exact IgusaTrivClass.diamondAct_injective (by decide) (by decide) ⟨2, by decide⟩ _
  · have hu : IsUnit (1 + 25 : ℤ_[5]) := by
      refine PadicInt.isUnit_iff.mpr ?_
      rw [show (1 + 25 : ℤ_[5]) = 1 + ((5 : ℕ) : ℤ_[5]) ^ 2 by norm_num]
      have h52 : ‖((5 : ℕ) : ℤ_[5]) ^ 2‖ < 1 := by
        rw [norm_pow, PadicInt.norm_p]
        norm_num
      by_contra hne
      have hlt : ‖(1 + ((5 : ℕ) : ℤ_[5]) ^ 2 : ℤ_[5])‖ < 1 :=
        lt_of_le_of_ne (PadicInt.norm_le_one _) hne
      have h1 : (1 : ℤ_[5]) = (1 + ((5 : ℕ) : ℤ_[5]) ^ 2) + (-(((5 : ℕ) : ℤ_[5]) ^ 2)) := by
        ring
      have hneg : ‖-(((5 : ℕ) : ℤ_[5]) ^ 2)‖ < 1 := by
        rw [norm_neg]
        exact h52
      have hsum := lt_of_le_of_lt
        (PadicInt.nonarchimedean (1 + ((5 : ℕ) : ℤ_[5]) ^ 2) (-(((5 : ℕ) : ℤ_[5]) ^ 2)))
        (max_lt hlt hneg)
      rw [← h1, norm_one] at hsum
      exact lt_irrefl 1 hsum
    refine ⟨hu.unit, hu.unit_spec, ?_⟩
    rw [padicUnitsToZModPow_eq_one_iff]
    refine Ideal.mem_span_singleton.mpr ⟨1, ?_⟩
    rw [hu.unit_spec]
    norm_num

end Witnesses

end PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.IgusaDiamondAction
