/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.GlobalEulerPoincare
public import
  PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.CyclotomicBernoulliValuation
public import TauCeti.RingTheory.Iwasawa.EulerQuotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Étale $H^1$/$H^2$ Iwasawa Duality, Rational $H^0$, and Hochschild–Serre Exactness

Rational Galois invariants $H^0(G_{\mathbb{Q}}, (\mathbb{Z}/p^n\mathbb{Z})(i))$ and
$H^0(G_{\mathbb{Q}}, (\mathbb{Q}_p/\mathbb{Z}_p)(i))$ for odd primes $p \ge 3$ and $i \neq 0$,
cyclotomic Iwasawa descent along the distinguished linear polynomial $T - (u^m - 1)$,
Hochschild–Serre exactness and cardinality formulas in continuous $H^1$, and finite-abelian
Greenberg duality bridges under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.iwasawaTwistPoly`:
  the cyclotomic descent polynomial $T - (u^m - 1) \in \mathbb{Z}_p[T]$.

## Main results

* `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.natCard_h0_modPowTateTwist_rat`,
  `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.natCard_h0_divisibleTateTwist_rat`:
  exact orders of $H^0(G_{\mathbb{Q}}, (\mathbb{Z}/p^n)(i))$ and
  $H^0(G_{\mathbb{Q}}, (\mathbb{Q}_p/\mathbb{Z}_p)(i))$ for $p \ge 3$ and $i \neq 0$.
* `natCard_iwasawaDescent_div_torsion`, `isDistinguishedAt_iwasawaTwistPoly`,
  `resultant_iwasawaTwistPoly_eq_eval`: distinguishedness, resultant evaluation, and Iwasawa
  descent quotient-to-torsion index formula.
* `hochschildSerre_h1_exact_card`, `natCard_quot_sub_one_eq_natCard_fixedPoints`,
  `greenberg_iwasawa_h2_h0_ratio`: Hochschild–Serre exactness and cardinality factorization,
  finite coinvariant-invariant bridges, and Greenberg $H^0$–$H^2$ Iwasawa descent ratios.

## References

* R. Greenberg, *Iwasawa theory for $p$-adic representations*, Algebraic Number Theory, Adv. Stud.
  Pure Math. 17, Academic Press, 1989, pp. 97–137.
* P. Bayer and J. Neukirch, *On values of zeta functions and $\ell$-adic Euler characteristics*,
  Invent. Math. 50 (1978), 35–64.
* A. Wiles, *The Iwasawa conjecture for totally real fields*, Ann. of Math. (2) 131 (1990),
  493–540.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Grundlehren Math.
  Wiss. 323, Springer, 2008.
-/

public section
noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality

open NumberTheory.Galois NumberTheory.GaloisRep TauCeti
open PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.CyclotomicBernoulliValuation
open scoped Pointwise

/-! ### 1. Rational $H^0$ of mod-$p^n$ and $p$-divisible Tate twists -/

section RationalTateTwistH0

private lemma padicValNat_mul_of_ne {p a b : ℕ} [hp : Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    ← Nat.factorization_def _ hp.out, ← Nat.factorization_def _ hp.out,
    ← Nat.factorization_def _ hp.out, Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply]

private lemma padicValNat_of_not_dvd_nat {p a : ℕ} (h : ¬ p ∣ a) : padicValNat p a = 0 := by
  rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd h]

private lemma padicInt_zpow_sub_one_eq_unit_mul {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) (i : ℤ) :
    ∃ v : ℤ_[p]ˣ,
      ((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (v : ℤ_[p]) * ((u : ℤ_[p]) ^ i.natAbs - 1) := by
  rcases le_or_gt 0 i with hi | hi
  · refine ⟨1, ?_⟩
    have hnat : (i.natAbs : ℤ) = i := Int.natAbs_of_nonneg hi
    rw [Units.val_one, one_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast u i.natAbs, hnat]
  · refine ⟨-(u ^ i), ?_⟩
    have hnat : (i.natAbs : ℤ) = -i := Int.ofNat_natAbs_of_nonpos (le_of_lt hi)
    have hmul : u ^ i * u ^ i.natAbs = 1 := by
      rw [← zpow_natCast u i.natAbs, hnat, ← zpow_add, add_neg_cancel, zpow_zero]
    have hval : ((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) ^ i.natAbs = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, hmul, Units.val_one]
    rw [Units.val_neg]
    calc
      ((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1
          = ((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - ((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) ^ i.natAbs := by
        rw [hval]
      _ = -((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) * ((u : ℤ_[p]) ^ i.natAbs - 1) := by ring

private lemma padicInt_pow_dvd_pow_sub_one_of_one_add_p_mul {p : ℕ} [hp : Fact p.Prime]
    (w : ℤ_[p]) (r : ℕ) :
    (p : ℤ_[p]) ^ (1 + r) ∣ (1 + (p : ℤ_[p]) * w) ^ (p ^ r) - 1 := by
  induction r generalizing w with
  | zero =>
    simp only [add_zero, pow_one, pow_zero, add_sub_cancel_left]
    exact dvd_mul_right _ _
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih w
    have hpow : (1 + (p : ℤ_[p]) * w) ^ (p ^ (r + 1)) =
        ((p : ℤ_[p]) ^ (1 + r) * c + 1) ^ p := by
      rw [pow_succ, pow_mul, eq_add_of_sub_eq hc]
    rw [hpow, add_pow]
    have hsum : (∑ m ∈ Finset.range (p + 1),
        ((p : ℤ_[p]) ^ (1 + r) * c) ^ m * 1 ^ (p - m) * (p.choose m : ℤ_[p])) - 1 =
        ∑ m ∈ Finset.range p,
          ((p : ℤ_[p]) ^ (1 + r) * c) ^ (m + 1) * (p.choose (m + 1) : ℤ_[p]) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        add_sub_cancel_right]
    rw [hsum]
    refine Finset.dvd_sum fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [zero_add, pow_one, Nat.choose_one_right]
      have hfac : (p : ℤ_[p]) ^ (1 + r) * c * (p : ℤ_[p]) =
          (p : ℤ_[p]) ^ (1 + (r + 1)) * c := by rw [← add_assoc, pow_succ]; ring
      rw [hfac]
      exact dvd_mul_right _ _
    · by_cases hmp : m + 1 < p
      · have hch : (p : ℤ_[p]) ∣ (p.choose (m + 1) : ℤ_[p]) := by
          obtain ⟨k, hk⟩ := Nat.Prime.dvd_choose_self hp.out (by omega) hmp
          exact ⟨k, by exact_mod_cast hk⟩
        have hmul_pow : (p : ℤ_[p]) ^ (1 + r) ∣ ((p : ℤ_[p]) ^ (1 + r) * c) ^ (m + 1) := by
          rw [pow_succ']
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        rw [← add_assoc, pow_succ]
        exact mul_dvd_mul hmul_pow hch
      · have hmeq : m + 1 = p := by omega
        rw [hmeq]
        have hp2 : 2 ≤ p := hp.out.two_le
        have hge : 1 + (r + 1) ≤ (1 + r) * p := by nlinarith
        have hp_dvd : (p : ℤ_[p]) ^ (1 + (r + 1)) ∣ (p : ℤ_[p]) ^ ((1 + r) * p) :=
          pow_dvd_pow _ hge
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd _) _

private lemma padicInt_pow_dvd_unit_pow_sub_one {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {i : ℤ} (hi : i ≠ 0) (hdvd : (p - 1 : ℤ) ∣ i) (u : ℤ_[p]ˣ) :
    (p : ℤ_[p]) ^ (1 + padicValNat p i.natAbs) ∣ (u : ℤ_[p]) ^ i.natAbs - 1 := by
  have hdvd_nat : p - 1 ∣ i.natAbs := by
    have hp1 : 1 ≤ p := hp.out.one_le
    rw [← Int.ofNat_dvd_left]
    simpa [Int.ofNat_sub hp1] using hdvd
  obtain ⟨m, hm⟩ := hdvd_nat
  have hi_pos : 0 < i.natAbs := Int.natAbs_pos.mpr hi
  have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hm; omega
  have hnot_dvd_sub : ¬ p ∣ (p - 1) := fun hd ↦ by
    have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) hd
    omega
  have hval_eq : padicValNat p i.natAbs = padicValNat p m := by
    rw [hm, padicValNat_mul_of_ne (by omega) hm_ne,
      padicValNat_of_not_dvd_nat hnot_dvd_sub, zero_add]
  rw [hval_eq, hm, pow_mul]
  let v : ℤ_[p] := (u : ℤ_[p]) ^ (p - 1)
  have htoZMod_u : PadicInt.toZMod (u : ℤ_[p]) ≠ 0 := fun h0 ↦ by
    have hmem : (u : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rwa [← PadicInt.ker_toZMod, RingHom.mem_ker]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
    exact hmem u.isUnit
  have hv_mod : PadicInt.toZMod v = 1 := by
    change PadicInt.toZMod ((u : ℤ_[p]) ^ (p - 1)) = 1
    rw [map_pow]
    exact ZMod.pow_card_sub_one_eq_one htoZMod_u
  have hv_mem : v - 1 ∈ Ideal.span {(p : ℤ_[p])} := by
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
      map_one, hv_mod, sub_self]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hv_mem
  have hv_eq : v = 1 + (p : ℤ_[p]) * w := by rw [add_comm]; exact eq_add_of_sub_eq hw
  set r := padicValNat p m
  let c := m / p ^ r
  have hm_decomp : p ^ r * c = m := by
    have hfact : m.factorization p = r := (Nat.factorization_def m hp.out).symm ▸
      Nat.padicValNat_def.symm
    simpa [r, c, hfact] using Nat.ordProj_mul_ordCompl_eq_self m p
  have hr_dvd : (p : ℤ_[p]) ^ (1 + r) ∣ v ^ (p ^ r) - 1 := by
    rw [hv_eq]
    exact padicInt_pow_dvd_pow_sub_one_of_one_add_p_mul w r
  have hgeom : v ^ (p ^ r) - 1 ∣ (v ^ (p ^ r)) ^ c - 1 :=
    ⟨∑ j ∈ Finset.range c, (v ^ (p ^ r)) ^ j, by
      rw [mul_comm]; exact (geom_sum_mul (v ^ (p ^ r)) c).symm⟩
  have hpow_m : (v ^ (p ^ r)) ^ c = v ^ m := by rw [← pow_mul, hm_decomp]
  exact hpow_m ▸ dvd_trans hr_dvd hgeom

private lemma padicInt_isUnit_tamePrimLift_pow_sub_one {p : ℕ} [hp : Fact p.Prime]
    {i : ℤ} (hndvd : ¬ (p - 1 : ℤ) ∣ i) :
    IsUnit (((tamePrimLift p : ℤ_[p]ˣ) : ℤ_[p]) ^ i.natAbs - 1) := by
  have hndvd_nat : ¬ (p - 1) ∣ i.natAbs := fun hd ↦ hndvd <| by
    have hp1 : 1 ≤ p := hp.out.one_le
    rw [← Int.ofNat_dvd_left] at hd
    simpa [Int.ofNat_sub hp1] using hd
  have hto_tame : PadicInt.toZMod (tamePrimLift p : ℤ_[p]) =
      ((zmodPrimUnit p : (ZMod p)ˣ) : ZMod p) := by
    let m : ℕ := ((zmodPrimUnit p : (ZMod p)ˣ) : ZMod p).val
    have hcoe : (tamePrimLift p : ℤ_[p]) = (m : ℤ_[p]) := by
      apply PadicInt.ext
      change (m : ℚ_[p]) = ((m : ℤ_[p]) : ℚ_[p])
      norm_cast
    rw [hcoe, map_natCast]
    exact ZMod.natCast_zmod_val _
  have hmod_ne : PadicInt.toZMod (((tamePrimLift p : ℤ_[p]) ^ i.natAbs) - 1) ≠ 0 := by
    rw [map_sub, map_pow, map_one, hto_tame, sub_ne_zero, ← Units.val_pow_eq_pow_val]
    intro h1
    have hord := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using h1))
    rw [orderOf_zmodPrimUnit] at hord
    exact hndvd_nat hord
  have hnot_mem : ((tamePrimLift p : ℤ_[p]) ^ i.natAbs - 1) ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    rwa [← PadicInt.ker_toZMod, RingHom.mem_ker]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hnot_mem
  exact not_not.mp hnot_mem

private lemma padicInt_diamondUnit_pow_sub_one_eq_unit_mul_pow {p : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) {i : ℤ} (hi : i ≠ 0) :
    ∃ v : ℤ_[p]ˣ, ((diamondUnit p : ℤ_[p]ˣ) : ℤ_[p]) ^ i.natAbs - 1 =
      (v : ℤ_[p]) * (p : ℤ_[p]) ^ (1 + padicValNat p i.natAbs) := by
  have hi_pos : 1 ≤ i.natAbs := Int.natAbs_pos.mpr hi
  have hne : ((diamondUnit p : ℤ_[p]) ^ i.natAbs - 1) ≠ 0 := fun h0 ↦
    (isPrincipalUnit_diamondUnit p).2 i.natAbs hi_pos (Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact sub_eq_zero.mp h0))
  have hval := valuation_diamondUnit_pow_sub_one hp3 hi_pos
  refine ⟨PadicInt.unitCoeff hne, ?_⟩
  rw [← hval]
  exact PadicInt.unitCoeff_spec hne

private lemma mem_h0_rat_charTwist_iff_forall_unit {p : ℕ} [Fact p.Prime] {i : ℤ}
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] [DistribMulAction (AbsoluteGaloisGroup ℚ) M]
    (hact : ∀ (g : AbsoluteGaloisGroup ℚ) (x : M),
      g • x = ((padicCyclotomicChar p ℚ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • x) (x : M) :
    x ∈ ContCohomology.H0 (AbsoluteGaloisGroup ℚ) M ↔
      ∀ u : ℤ_[p]ˣ, ((u : ℤ_[p]) ^ i.natAbs - 1) • x = 0 := by
  constructor
  · intro hx u
    obtain ⟨g, rfl⟩ := surjective_padicCyclotomicChar_rat p u
    obtain ⟨v, hv⟩ := padicInt_zpow_sub_one_eq_unit_mul (padicCyclotomicChar p ℚ g) i
    have hgx : ((padicCyclotomicChar p ℚ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • x = x :=
      (hact g x).symm.trans (hx g)
    have hsub0 : (((padicCyclotomicChar p ℚ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1) • x = 0 := by
      rw [sub_smul, one_smul, hgx, sub_self]
    rw [hv, mul_smul] at hsub0
    have hmul : ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) •
        ((v : ℤ_[p]) • (((padicCyclotomicChar p ℚ g : ℤ_[p]) ^ i.natAbs - 1) • x)) = 0 := by
      rw [hsub0, smul_zero]
    rw [← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hmul
    exact hmul
  · intro hu g
    obtain ⟨v, hv⟩ := padicInt_zpow_sub_one_eq_unit_mul (padicCyclotomicChar p ℚ g) i
    have hsub0 : (((padicCyclotomicChar p ℚ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1) • x = 0 := by
      rw [hv, mul_smul, hu _, smul_zero]
    rw [sub_smul, one_smul, sub_eq_zero] at hsub0
    exact (hact g x).trans hsub0

private lemma h0_rat_charTwist_eq_bot_of_not_dvd {p : ℕ} [Fact p.Prime] {i : ℤ}
    (hndvd : ¬ (p - 1 : ℤ) ∣ i)
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] [DistribMulAction (AbsoluteGaloisGroup ℚ) M]
    (hact : ∀ (g : AbsoluteGaloisGroup ℚ) (x : M),
      g • x = ((padicCyclotomicChar p ℚ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • x) :
    ContCohomology.H0 (AbsoluteGaloisGroup ℚ) M = ⊥ := by
  ext x
  simp only [AddSubgroup.mem_bot]
  rw [mem_h0_rat_charTwist_iff_forall_unit hact]
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := padicInt_isUnit_tamePrimLift_pow_sub_one hndvd
    have h0 := hx (tamePrimLift p)
    have hmul : ((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((w : ℤ_[p]) • x) = 0 := by
      rw [hw, h0, smul_zero]
    rw [← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hmul
    exact hmul
  · rintro rfl u
    exact smul_zero _

private lemma mem_h0_rat_charTwist_iff_of_dvd {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {i : ℤ} (hi : i ≠ 0) (hdvd : (p - 1 : ℤ) ∣ i)
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] [DistribMulAction (AbsoluteGaloisGroup ℚ) M]
    (hact : ∀ (g : AbsoluteGaloisGroup ℚ) (x : M),
      g • x = ((padicCyclotomicChar p ℚ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • x) (x : M) :
    x ∈ ContCohomology.H0 (AbsoluteGaloisGroup ℚ) M ↔
      (p : ℤ_[p]) ^ (1 + padicValNat p i.natAbs) • x = 0 := by
  rw [mem_h0_rat_charTwist_iff_forall_unit hact]
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := padicInt_diamondUnit_pow_sub_one_eq_unit_mul_pow hp3 hi
    have h0 := hx (diamondUnit p)
    rw [hv, mul_smul] at h0
    have hmul : ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) •
        ((v : ℤ_[p]) • ((p : ℤ_[p]) ^ (1 + padicValNat p i.natAbs) • x)) = 0 := by
      rw [h0, smul_zero]
    rw [← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hmul
    exact hmul
  · intro hpe u
    obtain ⟨w, hw⟩ := padicInt_pow_dvd_unit_pow_sub_one hp3 hi hdvd u
    rw [hw, mul_comm, mul_smul, hpe, smul_zero]

private lemma modPowTateTwist_smul_eq (p n : ℕ) [Fact p.Prime] (i : ℤ)
    (g : AbsoluteGaloisGroup ℚ) (x : ModPowTateTwist ℚ p n i) :
    g • x = ((padicCyclotomicChar p ℚ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • x := rfl

/-- When `(p - 1 : ℤ) ∤ i`, `H⁰(G_ℚ, (ℤ/p^n)(i)) = ⊥`. -/
theorem h0_modPowTateTwist_rat_eq_bot_of_not_dvd {p : ℕ} [Fact p.Prime] (n : ℕ) {i : ℤ}
    (hndvd : ¬ (p - 1 : ℤ) ∣ i) :
    ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (ModPowTateTwist ℚ p n i) = ⊥ :=
  h0_rat_charTwist_eq_bot_of_not_dvd hndvd (modPowTateTwist_smul_eq p n i)

/-- When `(p - 1 : ℤ) ∤ i`, `H⁰(G_ℚ, (ℚ_p/ℤ_p)(i)) = ⊥`. -/
theorem h0_divisibleTateTwist_rat_eq_bot_of_not_dvd {p : ℕ} [Fact p.Prime] {i : ℤ}
    (hndvd : ¬ (p - 1 : ℤ) ∣ i) :
    ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (DivisibleTateTwist ℚ p i) = ⊥ :=
  h0_rat_charTwist_eq_bot_of_not_dvd hndvd CharDivisibleTwist.smul_group_eq

/-- For `p ≥ 3`, `i ≠ 0`, and `(p - 1 : ℤ) ∣ i`, `x ∈ H⁰(G_ℚ, (ℤ/p^n)(i))` iff
`p^(1 + v_p(i)) • x = 0`. -/
theorem mem_h0_modPowTateTwist_rat_iff_of_dvd {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ)
    {i : ℤ} (hi : i ≠ 0) (hdvd : (p - 1 : ℤ) ∣ i) (x : ModPowTateTwist ℚ p n i) :
    x ∈ ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (ModPowTateTwist ℚ p n i) ↔
      (p : ℤ_[p]) ^ (1 + padicValNat p i.natAbs) • x = 0 :=
  mem_h0_rat_charTwist_iff_of_dvd hp3 hi hdvd (modPowTateTwist_smul_eq p n i) x

/-- For `p ≥ 3`, `i ≠ 0`, and `(p - 1 : ℤ) ∣ i`, `x ∈ H⁰(G_ℚ, (ℚ_p/ℤ_p)(i))` iff
`p^(1 + v_p(i)) • x = 0`. -/
theorem mem_h0_divisibleTateTwist_rat_iff_of_dvd {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {i : ℤ} (hi : i ≠ 0) (hdvd : (p - 1 : ℤ) ∣ i) (x : DivisibleTateTwist ℚ p i) :
    x ∈ ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (DivisibleTateTwist ℚ p i) ↔
      (p : ℤ_[p]) ^ (1 + padicValNat p i.natAbs) • x = 0 :=
  mem_h0_rat_charTwist_iff_of_dvd hp3 hi hdvd CharDivisibleTwist.smul_group_eq x

private lemma natCard_zmod_pow_torsion {p n e : ℕ} [hp : Fact p.Prime] :
    Nat.card {x : ZMod (p ^ n) // (p ^ e : ℕ) • x = 0} = p ^ min n e := by
  have hne_n : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hne_min : NeZero (p ^ min n e) := ⟨pow_ne_zero (min n e) hp.out.ne_zero⟩
  by_cases hne : n ≤ e
  · rw [min_eq_left hne]
    let eqv : {x : ZMod (p ^ n) // (p ^ e : ℕ) • x = 0} ≃ ZMod (p ^ n) :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, by
          rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul]
          have hdvd : p ^ n ∣ p ^ e * x.val :=
            dvd_mul_of_dvd_left (pow_dvd_pow p hne) _
          exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eqv, Nat.card_zmod]
  · have hen : e < n := Nat.lt_of_not_ge hne
    rw [min_eq_right hen.le]
    let d := n - e
    have hed : e + d = n := Nat.add_sub_of_le hen.le
    let f : ZMod (p ^ e) → {x : ZMod (p ^ n) // (p ^ e : ℕ) • x = 0} := fun y ↦
      ⟨((p ^ d * y.val : ℕ) : ZMod (p ^ n)), by
        rw [nsmul_eq_mul, ← Nat.cast_mul]
        have hdvd : p ^ n ∣ p ^ e * (p ^ d * y.val) := by
          rw [← mul_assoc, ← pow_add, hed]
          exact dvd_mul_right _ _
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro a b hab
        have hval := congrArg Subtype.val hab
        dsimp only [f] at hval
        rw [ZMod.natCast_eq_natCast_iff] at hval
        have hdvd : ((p ^ d : ℤ) * p ^ e) ∣ (p ^ d : ℤ) * ((b.val : ℤ) - a.val) := by
          have hm : (p ^ d * a.val : ℤ) ≡ (p ^ d * b.val : ℤ) [ZMOD p ^ n] := by
            exact_mod_cast hval
          have h1 := Int.modEq_iff_dvd.mp hm
          simpa [mul_sub, ← pow_add, add_comm d e, hed] using h1
        have hpos : (p ^ d : ℤ) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        have hnat : a.val ≡ b.val [MOD p ^ e] := by
          exact_mod_cast Int.modEq_iff_dvd.mpr (Int.dvd_of_mul_dvd_mul_left hpos hdvd)
        rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ZMod.natCast_eq_natCast_iff]
        exact hnat
      · rintro ⟨x, hx⟩
        rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff] at hx
        have hx' : p ^ e * p ^ d ∣ p ^ e * x.val := by rwa [← pow_add, hed]
        have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
        obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left hpe_pos).mp hx'
        have hk_lt : k < p ^ e := by
          have hx_lt : x.val < p ^ d * p ^ e := by
            simpa [← pow_add, add_comm d e, hed] using ZMod.val_lt x
          rw [hk] at hx_lt
          exact Nat.lt_of_mul_lt_mul_left hx_lt
        refine ⟨(k : ZMod (p ^ e)), Subtype.ext ?_⟩
        dsimp only [f]
        rw [ZMod.val_natCast_of_lt hk_lt, ← hk, ZMod.natCast_zmod_val]
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_zmod]

private def equiv_modPow_divisibleTwist_torsion {p : ℕ} [hp : Fact p.Prime] (e : ℕ) (i : ℤ) :
    ModPowTateTwist ℚ p e i ≃
      {x : DivisibleTateTwist ℚ p i // (p ^ e : ℕ) • x = 0} := by
  have hne : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩
  have hpq : (p : ℚ_[p]) ^ e ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let f : ModPowTateTwist ℚ p e i →
      {x : DivisibleTateTwist ℚ p i // (p ^ e : ℕ) • x = 0} := fun y ↦
    ⟨CharDivisibleTwist.ofPadic ((y.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ e), by
      have h1 : (p ^ e : ℕ) • ((y.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ e) = (y.val.val : ℚ_[p]) := by
        rw [nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ hpq]
      ext
      change ((p ^ e : ℕ) • QuotientAddGroup.mk ((y.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ e) :
        ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) = 0
      rw [← QuotientAddGroup.mk_nsmul, h1, QuotientAddGroup.eq_zero_iff,
        Subring.mem_toAddSubgroup, PadicInt.mem_subring_iff]
      exact PadicInt.norm_le_one (y.val.val : ℤ_[p])⟩
  refine Equiv.ofBijective f ⟨fun a b hab ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hdiff : CharDivisibleTwist.ofPadic (p := p) (χ := padicCyclotomicChar p ℚ) (i := i)
        (((a.val.val : ℚ_[p]) - b.val.val) / (p : ℚ_[p]) ^ e) = 0 := by
      have h0 : CharDivisibleTwist.ofPadic (p := p) (χ := padicCyclotomicChar p ℚ) (i := i)
            ((a.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ e) -
          CharDivisibleTwist.ofPadic ((b.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ e) = 0 :=
        sub_eq_zero.mpr (congrArg Subtype.val hab)
      rw [← CharDivisibleTwist.ofPadic_sub, ← sub_div] at h0
      exact h0
    rw [CharDivisibleTwist.ofPadic_eq_zero_iff, PadicInt.mem_subring_iff] at hdiff
    let z : ℤ_[p] := ⟨((a.val.val : ℚ_[p]) - b.val.val) / (p : ℚ_[p]) ^ e, hdiff⟩
    have hz' : (a.val.val : ℚ_[p]) - b.val.val = (z : ℚ_[p]) * (p : ℚ_[p]) ^ e := by
      change (a.val.val : ℚ_[p]) - b.val.val =
        (((a.val.val : ℚ_[p]) - b.val.val) / (p : ℚ_[p]) ^ e) * (p : ℚ_[p]) ^ e
      rw [div_mul_cancel₀ _ hpq]
    have hdvd_z : (p : ℤ_[p]) ^ e ∣ ((a.val.val : ℤ_[p]) - b.val.val) :=
      ⟨z, PadicInt.coe_inj.mp (by push_cast; simpa [mul_comm] using hz')⟩
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow e, RingHom.mem_ker] at hdvd_z
    ext
    simpa [sub_eq_zero] using hdvd_z
  · obtain ⟨q, rfl⟩ := CharDivisibleTwist.ofPadic_surjective (p := p)
      (χ := padicCyclotomicChar p ℚ) (i := i) x
    have hmul : CharDivisibleTwist.ofPadic (p := p) (χ := padicCyclotomicChar p ℚ) (i := i)
        ((p : ℚ_[p]) ^ e * q) = 0 := by
      rw [CharDivisibleTwist.ext_iff]
      change QuotientAddGroup.mk ((p : ℚ_[p]) ^ e * q) = 0
      rw [← Nat.cast_pow, ← nsmul_eq_mul, QuotientAddGroup.mk_nsmul]
      exact congrArg CharDivisibleTwist.val hx
    rw [CharDivisibleTwist.ofPadic_eq_zero_iff, PadicInt.mem_subring_iff] at hmul
    let z : ℤ_[p] := ⟨(p : ℚ_[p]) ^ e * q, hmul⟩
    have hq : q = (z : ℚ_[p]) / (p : ℚ_[p]) ^ e := by
      change q = ((p : ℚ_[p]) ^ e * q) / (p : ℚ_[p]) ^ e
      rw [mul_div_cancel_left₀ _ hpq]
    let r : ZMod (p ^ e) := PadicInt.toZModPow e z
    refine ⟨⟨r⟩, Subtype.ext ?_⟩
    rw [← sub_eq_zero]
    change CharDivisibleTwist.ofPadic ((r.val : ℚ_[p]) / (p : ℚ_[p]) ^ e) -
      CharDivisibleTwist.ofPadic q = 0
    rw [← CharDivisibleTwist.ofPadic_sub, hq, ← sub_div, CharDivisibleTwist.ofPadic_eq_zero_iff,
      PadicInt.mem_subring_iff]
    have hker : ((r.val : ℤ_[p]) - z) ∈ Ideal.span {(p : ℤ_[p]) ^ e} := by
      rw [← PadicInt.ker_toZModPow e, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hker
    have hwq := congrArg (fun t : ℤ_[p] ↦ (t : ℚ_[p])) hw
    push_cast at hwq
    rw [hwq, mul_div_cancel_left₀ _ hpq]
    exact PadicInt.norm_le_one w

/-- Exact cardinality of `H⁰(G_ℚ, (ℤ/p^n)(i))` for any odd prime `p ≥ 3`, `n : ℕ`, and `i ≠ 0`:
equals `p ^ min n (1 + v_p(i))` when `(p - 1 : ℤ) ∣ i`, and `1` otherwise. -/
theorem natCard_h0_modPowTateTwist_rat {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ) {i : ℤ}
    (hi : i ≠ 0) :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (ModPowTateTwist ℚ p n i)) =
      if ((p - 1 : ℤ) ∣ i) then p ^ min n (1 + padicValNat p i.natAbs) else 1 := by
  by_cases hdvd : (p - 1 : ℤ) ∣ i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
    set e := 1 + padicValNat p i.natAbs
    let eqv : ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (ModPowTateTwist ℚ p n i) ≃
        {x : ZMod (p ^ n) // (p ^ e : ℕ) • x = 0} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x.val, by
          have h1 := (mem_h0_modPowTateTwist_rat_iff_of_dvd hp3 n hi hdvd x).mp hx
          have h2 := congrArg CharModPowTwist.val h1
          rw [CharModPowTwist.zero_val, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ_[p]] at h2
          exact h2⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x⟩, by
          rw [mem_h0_modPowTateTwist_rat_iff_of_dvd hp3 n hi hdvd]
          ext
          rw [CharModPowTwist.zero_val, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ_[p]]
          exact hx⟩
        left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr eqv, natCard_zmod_pow_torsion]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd),
      h0_modPowTateTwist_rat_eq_bot_of_not_dvd n hdvd, Nat.card_unique]

/-- Exact cardinality of `H⁰(G_ℚ, (ℚ_p/ℤ_p)(i))` for any odd prime `p ≥ 3` and `i ≠ 0`:
equals `p ^ (1 + v_p(i))` when `(p - 1 : ℤ) ∣ i`, and `1` otherwise. -/
theorem natCard_h0_divisibleTateTwist_rat {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {i : ℤ}
    (hi : i ≠ 0) :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (DivisibleTateTwist ℚ p i)) =
      if ((p - 1 : ℤ) ∣ i) then p ^ (1 + padicValNat p i.natAbs) else 1 := by
  by_cases hdvd : (p - 1 : ℤ) ∣ i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
    set e := 1 + padicValNat p i.natAbs
    let eqvH0 : ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (DivisibleTateTwist ℚ p i) ≃
        {x : DivisibleTateTwist ℚ p i // (p ^ e : ℕ) • x = 0} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by
          have h1 := (mem_h0_divisibleTateTwist_rat_iff_of_dvd hp3 hi hdvd x).mp hx
          rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ_[p]] at h1⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, by
          rw [mem_h0_divisibleTateTwist_rat_iff_of_dvd hp3 hi hdvd,
            ← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ_[p]]
          exact hx⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr (eqvH0.trans (equiv_modPow_divisibleTwist_torsion e i).symm),
      CharModPowTwist.natCard_eq]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd),
      h0_divisibleTateTwist_rat_eq_bot_of_not_dvd hdvd, Nat.card_unique]

/-- Unramified mod-`p^n` rational `H⁰`: for `S_p ⊆ S`, `p ≥ 3`, and `i ≠ 0`,
`#H⁰(G_{ℚ, S}, (ℤ/p^n)(i)) = if (p - 1 : ℤ) ∣ i then p ^ min n (1 + v_p(i)) else 1`. -/
theorem natCard_h0_unramifiedModPowTateTwist_rat
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)))
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hSp : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      (p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal → v ∈ S)
    (n : ℕ) {i : ℤ} (hi : i ≠ 0) :
    Nat.card (ContCohomology.H0 (GaloisGroupUnramifiedOutside ℚ S)
        (UnramifiedModPowTateTwist ℚ S p hSp n i)) =
      if ((p - 1 : ℤ) ∣ i) then p ^ min n (1 + padicValNat p i.natAbs) else 1 := by
  let eqv : ContCohomology.H0 (GaloisGroupUnramifiedOutside ℚ S)
      (UnramifiedModPowTateTwist ℚ S p hSp n i) ≃
      ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (ModPowTateTwist ℚ p n i) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x.val⟩, fun g ↦ by
        have hg := congrArg CharModPowTwist.val (hx (mkUnramifiedOutside ℚ S g))
        rw [CharModPowTwist.smul_group_val, padicCyclotomicCharUnramified_mk] at hg
        exact CharModPowTwist.ext hg⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x.val⟩, fun q ↦ by
        obtain ⟨g, rfl⟩ := mkUnramifiedOutside_surjective ℚ S q
        have hg := congrArg CharModPowTwist.val (hx g)
        rw [CharModPowTwist.smul_group_val] at hg
        ext
        rw [CharModPowTwist.smul_group_val, padicCyclotomicCharUnramified_mk]
        exact hg⟩
      left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr eqv, natCard_h0_modPowTateTwist_rat hp3 n hi]

/-- Unramified `p`-divisible rational `H⁰`: for `S_p ⊆ S`, `p ≥ 3`, and `i ≠ 0`,
`#H⁰(G_{ℚ, S}, (ℚ_p/ℤ_p)(i)) = if (p - 1 : ℤ) ∣ i then p ^ (1 + v_p(i)) else 1`. -/
theorem natCard_h0_unramifiedDivisibleTateTwist_rat
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)))
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hSp : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      (p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal → v ∈ S)
    {i : ℤ} (hi : i ≠ 0) :
    Nat.card (ContCohomology.H0 (GaloisGroupUnramifiedOutside ℚ S)
        (UnramifiedDivisibleTateTwist ℚ S p hSp i)) =
      if ((p - 1 : ℤ) ∣ i) then p ^ (1 + padicValNat p i.natAbs) else 1 := by
  let eqv : ContCohomology.H0 (GaloisGroupUnramifiedOutside ℚ S)
      (UnramifiedDivisibleTateTwist ℚ S p hSp i) ≃
      ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (DivisibleTateTwist ℚ p i) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x.val⟩, fun g ↦ by
        have hg := congrArg CharDivisibleTwist.val (hx (mkUnramifiedOutside ℚ S g))
        rw [CharDivisibleTwist.smul_group_eq, CharDivisibleTwist.smul_padicInt_val,
          padicCyclotomicCharUnramified_mk] at hg
        exact CharDivisibleTwist.ext hg⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x.val⟩, fun q ↦ by
        obtain ⟨g, rfl⟩ := mkUnramifiedOutside_surjective ℚ S q
        have hg := congrArg CharDivisibleTwist.val (hx g)
        rw [CharDivisibleTwist.smul_group_eq, CharDivisibleTwist.smul_padicInt_val] at hg
        ext
        rw [CharDivisibleTwist.smul_group_eq, CharDivisibleTwist.smul_padicInt_val,
          padicCyclotomicCharUnramified_mk]
        exact hg⟩
      left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr eqv, natCard_h0_divisibleTateTwist_rat hp3 hi]

/-- Specialization of `natCard_h0_divisibleTateTwist_rat` to nonzero even weight `i = 2 * k`. -/
theorem natCard_h0_divisibleTateTwist_rat_even {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {k : ℤ}
    (hk : k ≠ 0) :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (DivisibleTateTwist ℚ p (2 * k))) =
      if ((p - 1 : ℤ) ∣ 2 * k) then p ^ (1 + padicValNat p (2 * k).natAbs) else 1 :=
  natCard_h0_divisibleTateTwist_rat hp3 (mul_ne_zero two_ne_zero hk)

/-- Bridge to `CyclotomicBernoulliValuation.TwistedH0Quot`: for `p ≥ 3` and `i ≥ 1`,
`#H⁰(G_ℚ, (ℚ_p/ℤ_p)(i)) = #TwistedH0Quot p (ratCycGen p i) i`. -/
theorem natCard_h0_divisibleTateTwist_rat_eq_card_twistedH0Quot {p : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) {i : ℕ} (hi : 1 ≤ i) :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (DivisibleTateTwist ℚ p i)) =
      Nat.card (TwistedH0Quot p (ratCycGen p i) i) := by
  have hi_ne : (i : ℤ) ≠ 0 := by omega
  have hdvd_iff : ((p - 1 : ℤ) ∣ (i : ℤ)) ↔ (p - 1) ∣ i := by
    rw [show (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) by omega, Int.ofNat_dvd_left, Int.natAbs_natCast]
  rw [natCard_h0_divisibleTateTwist_rat hp3 hi_ne, (card_ratTwistedH0 hp3 hi).2.2.2,
    Int.natAbs_natCast]
  simp only [hdvd_iff]

/-- Bridge to `CyclotomicBernoulliValuation.ratRootOrder`: for `p ≥ 3` and `i ≥ 1`,
`#H⁰(G_ℚ, (ℚ_p/ℤ_p)(i)) = p ^ v_p(w_i(ℚ))`. -/
theorem natCard_h0_divisibleTateTwist_rat_eq_pow_padicValNat_ratRootOrder {p : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) {i : ℕ} (hi : 1 ≤ i) :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (DivisibleTateTwist ℚ p i)) =
      p ^ padicValNat p (ratRootOrder i) := by
  rw [natCard_h0_divisibleTateTwist_rat_eq_card_twistedH0Quot hp3 hi,
    (card_ratTwistedH0 hp3 hi).2.2.2, (padicValNat_ratRootOrder hp3 hi).1]
  split_ifs with h
  · rfl
  · rw [pow_zero]

end RationalTateTwistH0

/-! ### 2. Iwasawa cyclotomic descent and resultant formulas -/

section IwasawaCyclotomicDescent

/-- Linear cyclotomic descent polynomial `X - (u^m - 1) ∈ Polynomial ℤ_[p]`. -/
@[expose] def iwasawaTwistPoly (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (m : ℤ) :
    Polynomial ℤ_[p] :=
  Polynomial.X - Polynomial.C (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1)

/-- `iwasawaTwistPoly p u m` is monic. -/
theorem monic_iwasawaTwistPoly (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (m : ℤ) :
    (iwasawaTwistPoly p u m).Monic :=
  Polynomial.monic_X_sub_C _

/-- `iwasawaTwistPoly p u m` has `natDegree = 1`. -/
theorem natDegree_iwasawaTwistPoly (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (m : ℤ) :
    (iwasawaTwistPoly p u m).natDegree = 1 :=
  Polynomial.natDegree_X_sub_C _

/-- Evaluation of `iwasawaTwistPoly p u m` at `x : ℤ_[p]`. -/
theorem eval_iwasawaTwistPoly (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (m : ℤ) (x : ℤ_[p]) :
    (iwasawaTwistPoly p u m).eval x = x - (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
  simp [iwasawaTwistPoly]

/-- Characterization of `IsLocalRing.maximalIdeal ℤ_[p]` by norm `< 1`. -/
theorem mem_maximalIdeal_padicInt_iff_norm_lt_one {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    x ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ ‖x‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

private lemma zpow_sub_one_mem_maximalIdeal {p : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu : (u : ℤ_[p]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p]) (m : ℤ) :
    ((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hu ⊢
  let φ : ℤ_[p]ˣ →* (ZMod p)ˣ := Units.map PadicInt.toZMod.toMonoidHom
  have hφu : φ u = 1 := Units.ext hu
  have hφm : φ (u ^ m) = 1 := by rw [map_zpow, hφu, one_zpow]
  exact congrArg Units.val hφm

/-- When `(u : ℤ_[p]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p]`, `iwasawaTwistPoly p u m` is
distinguished at `IsLocalRing.maximalIdeal ℤ_[p]`. -/
theorem isDistinguishedAt_iwasawaTwistPoly_of_mem {p : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu : (u : ℤ_[p]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p]) (m : ℤ) :
    (iwasawaTwistPoly p u m).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  refine ⟨⟨fun {n} hn ↦ ?_⟩, monic_iwasawaTwistPoly p u m⟩
  rw [natDegree_iwasawaTwistPoly] at hn
  have hn0 : n = 0 := Nat.lt_one_iff.mp hn
  subst hn0
  simp only [iwasawaTwistPoly, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
    Polynomial.coeff_C_zero, zero_sub]
  exact (IsLocalRing.maximalIdeal ℤ_[p]).neg_mem (zpow_sub_one_mem_maximalIdeal hu m)

/-- When `u` is a principal unit (`‖(u : ℤ_[p]) - 1‖ < 1`), `iwasawaTwistPoly p u m` is monic of
degree `1` and distinguished at `IsLocalRing.maximalIdeal ℤ_[p]`. -/
theorem isDistinguishedAt_iwasawaTwistPoly {p : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu : ‖(u : ℤ_[p]) - 1‖ < 1) (m : ℤ) :
    (iwasawaTwistPoly p u m).Monic ∧
      (iwasawaTwistPoly p u m).natDegree = 1 ∧
      (iwasawaTwistPoly p u m).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) :=
  ⟨monic_iwasawaTwistPoly p u m, natDegree_iwasawaTwistPoly p u m,
    isDistinguishedAt_iwasawaTwistPoly_of_mem
      ((mem_maximalIdeal_padicInt_iff_norm_lt_one _).mpr hu) m⟩

/-- Over any commutative ring `R`, `f.resultant (X - C a) = (-1) ^ f.natDegree * f.eval a`. -/
theorem resultant_X_sub_C {R : Type*} [CommRing R] (f : Polynomial R) (a : R) :
    f.resultant (Polynomial.X - Polynomial.C a) = (-1) ^ f.natDegree * f.eval a := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  have hdeg : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  change (f.sylvester (Polynomial.X - Polynomial.C a) f.natDegree
    (Polynomial.X - Polynomial.C a).natDegree).det = _
  rw [hdeg]
  set m := f.natDegree
  set M := f.sylvester (Polynomial.X - Polynomial.C a) m 1
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j ↦ if i = 0 then a ^ (j : ℕ) else if i = j then 1 else 0
  have hL_tri : L.IsUpperTriangular := by
    intro i j hij
    have hi0 : i ≠ 0 := fun h0 ↦ by simp [h0] at hij
    have hij' : i ≠ j := ne_of_gt hij
    simp [L, hi0, hij']
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
    · simp [L]
    · simp [L]
  have hdet_eq : M.det = (L * M).det := by rw [Matrix.det_mul, hL_det, one_mul]
  rw [hdet_eq]
  have hrow0 : ∀ j : Fin (m + 1), (L * M) 0 j =
      if j = Fin.natAdd m 0 then f.eval a else 0 := by
    intro j
    rw [Matrix.mul_apply]
    have hL0 : ∀ k : Fin (m + 1), L 0 k = a ^ (k : ℕ) := fun k ↦ by simp [L]
    simp_rw [hL0]
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₁ ↦ ?_) j
    · have hj_ne : Fin.castAdd 1 j₁ ≠ Fin.natAdd m 0 := by
        intro h
        have hv := congrArg Fin.val h
        rw [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne)]
      have hM_col : ∀ k : Fin (m + 1), M k (Fin.castAdd 1 j₁) =
          if (k : ℕ) = (j₁ : ℕ) then -a else if (k : ℕ) = (j₁ : ℕ) + 1 then 1 else 0 := by
        intro k
        simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
        by_cases hk1 : (k : ℕ) = (j₁ : ℕ)
        · have hle : (j₁ : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) ≤ (j₁ : ℕ) + 1 := by omega
          simp [hk1]
        · by_cases hk2 : (k : ℕ) = (j₁ : ℕ) + 1
          · have hle : (j₁ : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) ≤ (j₁ : ℕ) + 1 := by omega
            simp [hk2]
          · have hnot : ¬ ((j₁ : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) ≤ (j₁ : ℕ) + 1) := by omega
            simp [hk1, hk2, hnot]
      simp_rw [hM_col]
      let k0 : Fin (m + 1) := ⟨j₁, by omega⟩
      let k1 : Fin (m + 1) := ⟨j₁ + 1, by omega⟩
      have hk01 : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k1] at this
      have hsum_pair : ∑ k : Fin (m + 1), a ^ (k : ℕ) *
            (if (k : ℕ) = (j₁ : ℕ) then -a else if (k : ℕ) = (j₁ : ℕ) + 1 then 1 else 0) =
          (a ^ (k0 : ℕ) * (-a)) + (a ^ (k1 : ℕ) * 1) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0),
          ← Finset.add_sum_erase (Finset.univ.erase k0) _ (Finset.mem_erase.mpr ⟨hk01.symm,
            Finset.mem_univ k1⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase k0).erase k1, a ^ (k : ℕ) *
            (if (k : ℕ) = (j₁ : ℕ) then -a else if (k : ℕ) = (j₁ : ℕ) + 1 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          have hne0 : (k : ℕ) ≠ (j₁ : ℕ) := fun h ↦ hk.2.1 (Fin.ext h)
          have hne1 : (k : ℕ) ≠ (j₁ : ℕ) + 1 := fun h ↦ hk.1 (Fin.ext h)
          simp [hne0, hne1]
        rw [hrest, add_zero]
        simp [k0, k1]
      rw [hsum_pair]
      simp [k0, k1, pow_succ]
    · have hj0 : j₁ = 0 := Subsingleton.elim _ _
      subst hj0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hM_col : ∀ k : Fin (m + 1), M k (Fin.natAdd m 0) = f.coeff (k : ℕ) := by
        intro k
        simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc,
          Fin.val_zero, zero_le, zero_add, true_and, Nat.sub_zero]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_of_lt_succ k.isLt) h)
      simp_rw [hM_col]
      rw [Polynomial.eval_eq_sum_range, Fin.sum_univ_eq_sum_range (fun i ↦ a ^ i * f.coeff i)]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [Matrix.det_succ_row_zero]
  simp_rw [hrow0]
  have hsum :
      (∑ x : Fin (m + 1),
        ((-1) ^ (x : ℕ) * (if x = Fin.natAdd m (0 : Fin 1) then f.eval a else 0)) *
          ((L * M).submatrix Fin.succ x.succAbove).det) =
      ((-1) ^ (Fin.natAdd m (0 : Fin 1) : ℕ) * f.eval a) *
        ((L * M).submatrix Fin.succ (Fin.natAdd m (0 : Fin 1)).succAbove).det :=
    (Fintype.sum_eq_single (Fin.natAdd m (0 : Fin 1))
      (f := fun x : Fin (m + 1) ↦
        ((-1) ^ (x : ℕ) * (if x = Fin.natAdd m (0 : Fin 1) then f.eval a else 0)) *
          ((L * M).submatrix Fin.succ x.succAbove).det)
      (fun j hj ↦ by simp [hj])).trans (by simp)
  rw [hsum]
  simp only [Fin.val_natAdd, Fin.val_zero, add_zero]
  have hsub_eq : (L * M).submatrix Fin.succ (Fin.natAdd m (0 : Fin 1)).succAbove =
      M.submatrix Fin.succ Fin.castSucc := by
    ext r j
    have hsucc : (Fin.natAdd m (0 : Fin 1)).succAbove j = Fin.castSucc j := by
      rw [Fin.succAbove_of_castSucc_lt]
      simp [Fin.lt_def]
    simp only [Matrix.submatrix_apply, hsucc, Matrix.mul_apply]
    have hr0 : r.succ ≠ 0 := Fin.succ_ne_zero r
    rw [Fintype.sum_eq_single r.succ (fun k hk ↦ by simp [L, hr0, hk.symm])]
    simp [L, hr0]
  rw [hsub_eq]
  have hsub_tri : (M.submatrix Fin.succ Fin.castSucc).IsUpperTriangular := by
    intro r j hij
    simp only [Matrix.submatrix_apply, M, Polynomial.sylvester, Matrix.of_apply]
    have hcast : Fin.castSucc j = Fin.castAdd 1 j := rfl
    rw [hcast, Fin.addCases_left]
    simp only [Set.mem_Icc, Fin.val_succ]
    have hgt : (j : ℕ) + 1 < (r : ℕ) + 1 := Nat.succ_lt_succ hij
    have hnot : ¬ ((j : ℕ) ≤ (r : ℕ) + 1 ∧ (r : ℕ) + 1 ≤ (j : ℕ) + 1) := by omega
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
  have hsub_det : (M.submatrix Fin.succ Fin.castSucc).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hsub_tri]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    simp only [Matrix.submatrix_apply, M, Polynomial.sylvester, Matrix.of_apply]
    have hcast : Fin.castSucc r = Fin.castAdd 1 r := rfl
    rw [hcast, Fin.addCases_left]
    simp [Polynomial.coeff_X]
  rw [hsub_det, mul_one]

/-- Ideal equality `Ideal.span {f.resultant (X - C a)} = Ideal.span {f.eval a}`. -/
theorem ideal_span_resultant_X_sub_C {R : Type*} [CommRing R] (f : Polynomial R) (a : R) :
    Ideal.span {f.resultant (Polynomial.X - Polynomial.C a)} = Ideal.span {f.eval a} := by
  rw [resultant_X_sub_C]
  have hunit : IsUnit ((-1 : R) ^ f.natDegree) := (isUnit_one.neg).pow _
  obtain ⟨u, hu⟩ := hunit
  refine le_antisymm (Ideal.span_singleton_le_span_singleton.mpr ⟨(-1 : R) ^ f.natDegree, ?_⟩)
    (Ideal.span_singleton_le_span_singleton.mpr ⟨(u⁻¹ : Rˣ), ?_⟩)
  · rw [mul_comm]
  · calc
      f.eval a = ((u⁻¹ * u : Rˣ) : R) * f.eval a := by simp
      _ = (u⁻¹ : Rˣ) * ((-1 : R) ^ f.natDegree * f.eval a) := by
        rw [Units.val_mul, mul_assoc, hu]
      _ = ((-1 : R) ^ f.natDegree * f.eval a) * (u⁻¹ : Rˣ) := by rw [mul_comm]

/-- Resultant evaluation at `iwasawaTwistPoly p u m`. -/
theorem resultant_iwasawaTwistPoly_eq_eval {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) (m : ℤ)
    (f : Polynomial ℤ_[p]) :
    f.resultant (iwasawaTwistPoly p u m) =
      (-1) ^ f.natDegree * f.eval (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1) :=
  resultant_X_sub_C f _

/-- Ideal invariance for `resultant` against `iwasawaTwistPoly p u m`. -/
theorem ideal_span_resultant_iwasawaTwistPoly {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) (m : ℤ)
    (f : Polynomial ℤ_[p]) :
    Ideal.span {f.resultant (iwasawaTwistPoly p u m)} =
      Ideal.span {f.eval (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1)} :=
  ideal_span_resultant_X_sub_C f _

/-- The cardinality of the residue field of `ℤ_[p]` equals `p`. -/
theorem natCard_residueField_padicInt (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  rw [Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_zmod]

/-- Finiteness and cardinality `p ^ a.valuation` of `ℤ_[p] ⧸ Ideal.span {a}` for `a ≠ 0`,
reusing `CyclotomicBernoulliValuation.card_padicQuot`. -/
theorem natCard_padicInt_quot_span_singleton {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : a ≠ 0) :
    Finite (ℤ_[p] ⧸ Ideal.span {a}) ∧ Nat.card (ℤ_[p] ⧸ Ideal.span {a}) = p ^ a.valuation :=
  ⟨(card_padicQuot ha).1, (card_padicQuot ha).2.2.1⟩

/-- **Iwasawa cyclotomic descent quotient-to-torsion index formula**: for a principal unit
`u : ℤ_[p]ˣ` (`‖(u : ℤ_[p]) - 1‖ < 1`), `m : ℤ`, and finite-type `PowerSeries ℤ_[p]`-module `M`
with finite `QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M`,
`#(M / (T - (u^m - 1))M) / #M[T - (u^m - 1)] = p^μ * #(ℤ_p / (charPoly M)(u^m - 1))`. -/
theorem natCard_iwasawaDescent_div_torsion {p : ℕ} [hp : Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu : ‖(u : ℤ_[p]) - 1‖ < 1) (m : ℤ) {M : Type*} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M]
    (hfin : Finite (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M)) :
    (Nat.card (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M) : ℚ) /
        (Nat.card (Submodule.torsionBy (PowerSeries ℤ_[p]) M
          (iwasawaTwistPoly p u m : PowerSeries ℤ_[p])) : ℚ) =
      (p : ℚ) ^ (TauCeti.Iwasawa.muInvariant ℤ_[p] M) *
        (Nat.card (ℤ_[p] ⧸ Ideal.span ({((TauCeti.Iwasawa.charPoly ℤ_[p] M).eval
          (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1))} : Set ℤ_[p])) : ℚ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    Finite.of_equiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv
  have hdist := (isDistinguishedAt_iwasawaTwistPoly hu m).2.2
  have hmain := TauCeti.Iwasawa.natCard_quotSMulTop_div_natCard_torsionBy (M := M) hdist hfin
  rw [ideal_span_resultant_iwasawaTwistPoly, natDegree_iwasawaTwistPoly, mul_one,
    natCard_residueField_padicInt] at hmain
  exact hmain

/-- Finiteness of `M / G_{u,m} M` implies `(charPoly ℤ_[p] M).eval (u^m - 1) ≠ 0`. -/
theorem eval_charPoly_iwasawaTwistPoly_ne_zero {p : ℕ} [hp : Fact p.Prime] {u : ℤ_[p]ˣ}
    (m : ℤ) {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M]
    (hfin : Finite (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M)) :
    (TauCeti.Iwasawa.charPoly ℤ_[p] M).eval (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1) ≠ 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    Finite.of_equiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv
  have hres := TauCeti.Iwasawa.resultant_charPoly_ne_zero_of_finite_quotSMulTop (O := ℤ_[p])
    (G := iwasawaTwistPoly p u m) hfin
  rw [resultant_iwasawaTwistPoly_eq_eval] at hres
  exact right_ne_zero_of_mul hres

/-- Finiteness of `M / G_{u,m} M` implies finiteness of the `G_{u,m}`-torsion submodule. -/
theorem finite_torsionBy_iwasawaTwistPoly {p : ℕ} [hp : Fact p.Prime] {u : ℤ_[p]ˣ}
    (m : ℤ) {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M]
    (hfin : Finite (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M)) :
    Finite (Submodule.torsionBy (PowerSeries ℤ_[p]) M
      (iwasawaTwistPoly p u m : PowerSeries ℤ_[p])) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    Finite.of_equiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv
  exact TauCeti.Iwasawa.finite_torsionBy_of_finite_quotSMulTop
    (monic_iwasawaTwistPoly p u m) hfin

/-- Explicit prime-power form of `natCard_iwasawaDescent_div_torsion` when `M / G_{u,m} M`
is finite. -/
theorem natCard_iwasawaDescent_div_torsion_eq_pow {p : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu : ‖(u : ℤ_[p]) - 1‖ < 1) (m : ℤ) {M : Type*} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M]
    (hfin : Finite (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M)) :
    (Nat.card (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M) : ℚ) /
        (Nat.card (Submodule.torsionBy (PowerSeries ℤ_[p]) M
          (iwasawaTwistPoly p u m : PowerSeries ℤ_[p])) : ℚ) =
      (p : ℚ) ^ (TauCeti.Iwasawa.muInvariant ℤ_[p] M +
        ((TauCeti.Iwasawa.charPoly ℤ_[p] M).eval (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1)).valuation) := by
  have hne := eval_charPoly_iwasawaTwistPoly_ne_zero m hfin
  rw [natCard_iwasawaDescent_div_torsion hu m hfin,
    (natCard_padicInt_quot_span_singleton hne).2, Nat.cast_pow, pow_add]

/-- Integral `ℕ` form of Iwasawa cyclotomic descent when `M / G_{u,m} M` is finite. -/
theorem natCard_quotSMulTop_eq_mul_torsionBy_iwasawaTwistPoly {p : ℕ} [Fact p.Prime]
    {u : ℤ_[p]ˣ} (hu : ‖(u : ℤ_[p]) - 1‖ < 1) (m : ℤ) {M : Type*} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M]
    (hfin : Finite (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M)) :
    Nat.card (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M) =
      Nat.card (Submodule.torsionBy (PowerSeries ℤ_[p]) M
        (iwasawaTwistPoly p u m : PowerSeries ℤ_[p])) *
        p ^ (TauCeti.Iwasawa.muInvariant ℤ_[p] M +
          ((TauCeti.Iwasawa.charPoly ℤ_[p] M).eval (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) -
            1)).valuation) := by
  have hfinT := finite_torsionBy_iwasawaTwistPoly m hfin
  have hdiv := natCard_iwasawaDescent_div_torsion_eq_pow hu m hfin
  have hposT : 0 < Nat.card (Submodule.torsionBy (PowerSeries ℤ_[p]) M
      (iwasawaTwistPoly p u m : PowerSeries ℤ_[p])) := Nat.card_pos
  have hneT : (Nat.card (Submodule.torsionBy (PowerSeries ℤ_[p]) M
      (iwasawaTwistPoly p u m : PowerSeries ℤ_[p])) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hposT.ne'
  have hq : (Nat.card (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M) : ℚ) =
      (Nat.card (Submodule.torsionBy (PowerSeries ℤ_[p]) M
        (iwasawaTwistPoly p u m : PowerSeries ℤ_[p])) : ℚ) *
        (p : ℚ) ^ (TauCeti.Iwasawa.muInvariant ℤ_[p] M +
          ((TauCeti.Iwasawa.charPoly ℤ_[p] M).eval (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1)).valuation) :=
    ((div_eq_iff hneT).mp hdiv).trans (mul_comm _ _)
  exact_mod_cast hq

end IwasawaCyclotomicDescent

/-! ### 3. Hochschild–Serre exactness and finite-abelian Greenberg duality bridges -/

section HochschildSerreAndGreenberg

/-- For a discrete `G`-module `M` and normal subgroup `N`, the quotient action of `G ⧸ N` on
`FixedPoints.addSubgroup N M` is continuous. -/
theorem continuousSMul_quotient_fixedPoints_of_discrete (G : Type*) [Group G] [TopologicalSpace G]
    (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal] :
    ContinuousSMul (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M) := by
  refine ⟨continuous_discrete_rng.mpr fun y ↦ ?_⟩
  have hpre : (fun q : (G ⧸ N) × ↥(FixedPoints.addSubgroup (↥N) M) ↦ q.1 • q.2) ⁻¹' {y} =
      ⋃ x : ↥(FixedPoints.addSubgroup (↥N) M),
        {q : G ⧸ N | q • x = y} ×ˢ {x} := by
    ext ⟨q, x⟩
    simp
  rw [hpre]
  refine isOpen_iUnion fun x ↦ IsOpen.prod ?_ (isOpen_discrete _)
  change IsOpen (QuotientGroup.mk ⁻¹' {q : G ⧸ N | q • x = y})
  have hset : QuotientGroup.mk ⁻¹' {q : G ⧸ N | q • x = y} =
      (fun g : G ↦ g • x.1) ⁻¹' {y.1} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff]
    rfl
  rw [hset]
  exact (isOpen_discrete _).preimage (continuous_smul.comp (continuous_id.prodMk continuous_const))

/-- Continuous `H¹(G, M)` of a `Subsingleton` module `M` is a `Subsingleton`. -/
theorem subsingleton_h1_of_subsingleton (G : Type*) [Monoid G] [TopologicalSpace G]
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] [Subsingleton M] :
    Subsingleton (ContCohomology.H1 G M) := by
  have hz : Subsingleton (ContCohomology.Z1 G M) :=
    ⟨fun a b ↦ Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩
  exact ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ congrArg _ (Subsingleton.elim x y)⟩

/-- If `FixedPoints.addSubgroup N M = ⊥`, then `H¹(G ⧸ N, M^N)` is a `Subsingleton`. -/
theorem subsingleton_h1_fixedPoints_of_eq_bot (G : Type*) [Group G] [TopologicalSpace G]
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] (N : Subgroup G) [N.Normal]
    [ContinuousSMul (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M)]
    (hbot : FixedPoints.addSubgroup (↥N) M = ⊥) :
    Subsingleton (ContCohomology.H1 (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M)) := by
  have hsub : Subsingleton ↥(FixedPoints.addSubgroup (↥N) M) :=
    ⟨fun a b ↦ Subtype.ext (by
      have ha : a.1 = 0 := by rw [← AddSubgroup.mem_bot, ← hbot]; exact a.2
      have hb : b.1 = 0 := by rw [← AddSubgroup.mem_bot, ← hbot]; exact b.2
      exact ha.trans hb.symm)⟩
  exact subsingleton_h1_of_subsingleton (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M)

/-- Exactness of the Hochschild–Serre sequence `0 → H¹(G/N, M^N) → H¹(G, M) → H¹(N, M)^{G/N}`. -/
theorem hochschildSerre_h1_exact (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]
    [ContinuousSMul (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M)] :
    Function.Injective (ContCohomology.explicitInfl1 G M N) ∧
      (ContCohomology.explicitInfl1 G M N).range = (ContCohomology.explicitResConj1 G M N).ker ∧
      (ContCohomology.explicitInfl1 G M N).range = (ContCohomology.explicitRes1 G M N).ker :=
  ⟨ContCohomology.explicitInfl1_injective G M N,
    ContCohomology.explicitInfResConj_exact G M N,
    ContCohomology.explicitInfRes_exact G M N⟩

/-- When `H¹(G/N, M^N)` is a `Subsingleton`, both `explicitResConj1` and `explicitRes1` are
injective. -/
theorem hochschildSerre_h1_injective_of_h1_subsingleton (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G)
    [N.Normal] [ContinuousSMul (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M)]
    (hsub : Subsingleton (ContCohomology.H1 (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M))) :
    Function.Injective (ContCohomology.explicitResConj1 G M N) ∧
      Function.Injective (ContCohomology.explicitRes1 G M N) := by
  have hrange : (ContCohomology.explicitInfl1 G M N).range = ⊥ := by
    ext x
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_bot]
    constructor
    · rintro ⟨y, rfl⟩
      rw [Subsingleton.elim y 0, map_zero]
    · rintro rfl
      exact ⟨0, map_zero _⟩
  refine ⟨(AddMonoidHom.ker_eq_bot_iff _).mp ?_, (AddMonoidHom.ker_eq_bot_iff _).mp ?_⟩
  · rw [← ContCohomology.explicitInfResConj_exact G M N, hrange]
  · rw [← ContCohomology.explicitInfRes_exact G M N, hrange]

/-- When `M^N = ⊥`, both `explicitResConj1` and `explicitRes1` are injective. -/
theorem hochschildSerre_h1_injective_of_fixedPoints_eq_bot (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G)
    [N.Normal] [ContinuousSMul (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M)]
    (hbot : FixedPoints.addSubgroup (↥N) M = ⊥) :
    Function.Injective (ContCohomology.explicitResConj1 G M N) ∧
      Function.Injective (ContCohomology.explicitRes1 G M N) :=
  hochschildSerre_h1_injective_of_h1_subsingleton G M N
    (subsingleton_h1_fixedPoints_of_eq_bot G M N hbot)

/-- **Hochschild–Serre cardinality formula**: for any topological group `G`, normal subgroup `N`,
and continuous `G`-module `M`,
`#H¹(G, M) = #H¹(G/N, M^N) * #range(explicitResConj1 G M N)`. -/
theorem hochschildSerre_h1_exact_card (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G)
    [N.Normal] [ContinuousSMul (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M)] :
    Nat.card (ContCohomology.H1 G M) =
      Nat.card (ContCohomology.H1 (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M)) *
        Nat.card (ContCohomology.explicitResConj1 G M N).range := by
  have hinj := ContCohomology.explicitInfl1_injective G M N
  have hex := ContCohomology.explicitInfResConj_exact G M N
  let e := Equiv.ofBijective
    (fun x : ContCohomology.H1 (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M) ↦
      (⟨ContCohomology.explicitInfl1 G M N x, by
        rw [← hex]; exact ⟨x, rfl⟩⟩ : (ContCohomology.explicitResConj1 G M N).ker))
    ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨b, hb⟩ ↦ by
      rw [← hex] at hb
      obtain ⟨a, rfl⟩ := hb
      exact ⟨a, rfl⟩⟩
  rw [Nat.card_congr e, AddSubgroup.card_ker_mul_card_range]

/-- Finiteness of `H¹(G, M)` deduced from finiteness of `H¹(G/N, M^N)` and
`range(explicitResConj1 G M N)`. -/
theorem finite_h1_of_hochschildSerre (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G)
    [N.Normal] [ContinuousSMul (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M)]
    [Finite (ContCohomology.H1 (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M))]
    [Finite (ContCohomology.explicitResConj1 G M N).range] :
    Finite (ContCohomology.H1 G M) := by
  have hpos1 : 0 < Nat.card (ContCohomology.H1 (G ⧸ N) ↥(FixedPoints.addSubgroup (↥N) M)) :=
    Nat.card_pos
  have hpos2 : 0 < Nat.card (ContCohomology.explicitResConj1 G M N).range := Nat.card_pos
  have hcard := hochschildSerre_h1_exact_card G M N
  exact Nat.finite_of_card_ne_zero (hcard ▸ (Nat.mul_pos hpos1 hpos2).ne')

/-- For any finite additive commutative group `T` and endomorphism `φ : T →+ T`,
`#(T ⧸ φ.range) = #φ.ker`. -/
theorem natCard_quot_range_eq_natCard_ker {T : Type*} [AddCommGroup T] [Finite T]
    (φ : T →+ T) :
    Nat.card (T ⧸ φ.range) = Nat.card φ.ker := by
  have h1 := AddSubgroup.card_mul_index φ.range
  have h2 := AddSubgroup.card_ker_mul_card_range φ
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  have heq : Nat.card φ.range * Nat.card (T ⧸ φ.range) =
      Nat.card φ.range * Nat.card φ.ker := by
    rw [← AddSubgroup.index_eq_card, h1, ← h2, mul_comm]
  exact mul_left_cancel₀ hpos.ne' heq

/-- For a finite `G`-module `T` and `g : G`, the coinvariant quotient `T / (g - 1)T` has the same
cardinality as the `⟨g⟩`-fixed points `T^{⟨g⟩}`. -/
theorem natCard_quot_sub_one_eq_natCard_fixedPoints {G T : Type*} [Group G] [AddCommGroup T]
    [Finite T] [DistribMulAction G T] (g : G) :
    Nat.card (T ⧸ AddMonoidHom.range
        ((DistribMulAction.toAddMonoidEnd G T g - 1 : AddMonoid.End T) : T →+ T)) =
      Nat.card (FixedPoints.addSubgroup (Subgroup.zpowers g) T) := by
  let φ : T →+ T := (DistribMulAction.toAddMonoidEnd G T g - 1 : AddMonoid.End T)
  have hker : φ.ker = FixedPoints.addSubgroup (Subgroup.zpowers g) T := by
    ext x
    rw [AddMonoidHom.mem_ker, FixedPoints.mem_addSubgroup]
    change (g • x - x = 0) ↔ ∀ k : Subgroup.zpowers g, (k : G) • x = x
    rw [sub_eq_zero]
    constructor
    · intro hgx ⟨k, hk⟩
      rcases hk with ⟨n, rfl⟩
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        change (g ^ (n + 1 : ℤ)) • x = x
        rw [zpow_add, zpow_one, mul_smul, hgx, ih]
      | pred n ih =>
        have hinv : g⁻¹ • x = x := by
          calc g⁻¹ • x = g⁻¹ • (g • x) := by rw [hgx]
            _ = x := inv_smul_smul g x
        change (g ^ (-(n : ℤ) - 1)) • x = x
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, hinv, ih]
    · intro hx
      exact hx ⟨g, Subgroup.mem_zpowers g⟩
  rw [natCard_quot_range_eq_natCard_ker φ, hker]

/-- For a finite `R`-module `T`, `ψ : Module.End R T`, and `a : R`,
`#(T / (ψ - a·id)(T)) = #ker(ψ - a·id)`. -/
theorem natCard_quot_linearMap_sub_smul_eq_natCard_ker {R T : Type*} [CommRing R]
    [AddCommGroup T] [Module R T] [Finite T] (ψ : Module.End R T) (a : R) :
    Nat.card (T ⧸ (LinearMap.range (ψ - a • LinearMap.id)).toAddSubgroup) =
      Nat.card (LinearMap.ker (ψ - a • LinearMap.id)) := by
  let φ : T →+ T := (ψ - a • LinearMap.id).toAddMonoidHom
  have hrange : (LinearMap.range (ψ - a • LinearMap.id)).toAddSubgroup = φ.range := rfl
  have hker : (LinearMap.ker (ψ - a • LinearMap.id)).toAddSubgroup = φ.ker := rfl
  rw [hrange, natCard_quot_range_eq_natCard_ker φ]
  exact congrArg (fun S : AddSubgroup T ↦ Nat.card S) hker.symm

/-- For any finite `PowerSeries R`-module `T` and `a : R`,
`#QuotSMulTop (PowerSeries.X - PowerSeries.C a) T = #torsionBy (PowerSeries R) T (X - C a)`. -/
theorem natCard_quotSMulTop_X_sub_C_eq_natCard_torsionBy_of_finite {R T : Type*} [CommRing R]
    [AddCommGroup T] [Module (PowerSeries R) T] [Finite T] (a : R) :
    Nat.card (QuotSMulTop (PowerSeries.X - PowerSeries.C a : PowerSeries R) T) =
      Nat.card (Submodule.torsionBy (PowerSeries R) T
        (PowerSeries.X - PowerSeries.C a : PowerSeries R)) := by
  let f : PowerSeries R := PowerSeries.X - PowerSeries.C a
  let φ : T →+ T :=
    { toFun := fun x ↦ f • x
      map_zero' := smul_zero f
      map_add' := fun x y ↦ smul_add f x y }
  have hsmul : (f • (⊤ : Submodule (PowerSeries R) T)).toAddSubgroup = φ.range := by
    ext x
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists,
      AddMonoidHom.mem_range]
    exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, trivial, hy⟩⟩
  have hker : (Submodule.torsionBy (PowerSeries R) T f).toAddSubgroup = φ.ker := by
    ext x
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff, AddMonoidHom.mem_ker]
    rfl
  change Nat.card (T ⧸ (f • (⊤ : Submodule (PowerSeries R) T)).toAddSubgroup) =
    Nat.card (Submodule.torsionBy (PowerSeries R) T f).toAddSubgroup
  rw [hsmul, natCard_quot_range_eq_natCard_ker φ, hker]

/-- Specialization of `natCard_quotSMulTop_X_sub_C_eq_natCard_torsionBy_of_finite` to
`iwasawaTwistPoly p u m` for finite `PowerSeries ℤ_[p]`-modules `T`. -/
theorem natCard_quotSMulTop_iwasawaTwistPoly_eq_natCard_torsionBy_of_finite {p : ℕ}
    [Fact p.Prime] (u : ℤ_[p]ˣ) (m : ℤ) {T : Type*} [AddCommGroup T]
    [Module (PowerSeries ℤ_[p]) T] [Finite T] :
    Nat.card (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) T) =
      Nat.card (Submodule.torsionBy (PowerSeries ℤ_[p]) T
        (iwasawaTwistPoly p u m : PowerSeries ℤ_[p])) := by
  have hcoe : (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) =
      PowerSeries.X - PowerSeries.C (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
    rw [iwasawaTwistPoly, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  rw [hcoe]
  exact natCard_quotSMulTop_X_sub_C_eq_natCard_torsionBy_of_finite _

/-- Exactness cardinality product for a short exact sequence `0 → A → B → C → 0`. -/
theorem natCard_exact_three_term {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f : A →+ B) (g : B →+ C) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : f.range = g.ker) :
    Nat.card B = Nat.card A * Nat.card C := by
  let eA : A ≃ g.ker := Equiv.ofBijective
    (fun a ↦ ⟨f a, hex ▸ ⟨a, rfl⟩⟩)
    ⟨fun a₁ a₂ h ↦ hf (congrArg Subtype.val h), fun ⟨b, hb⟩ ↦ by
      rw [← hex] at hb
      obtain ⟨a, rfl⟩ := hb
      exact ⟨a, rfl⟩⟩
  let eC : C ≃ g.range :=
    { toFun := fun c ↦ ⟨c, hg c⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr eA, Nat.card_congr eC, AddSubgroup.card_ker_mul_card_range]

/-- Exactness cardinality balance for a 4-term exact sequence `0 → A → B → C → D → 0`:
`#A * #C = #B * #D`. -/
theorem natCard_exact_four_term {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] (f : A →+ B) (g : B →+ C)
    (h : C →+ D) (hf : Function.Injective f) (hh : Function.Surjective h)
    (hex1 : f.range = g.ker) (hex2 : g.range = h.ker) :
    Nat.card A * Nat.card C = Nat.card B * Nat.card D := by
  let eA : A ≃ g.ker := Equiv.ofBijective
    (fun a ↦ ⟨f a, hex1 ▸ ⟨a, rfl⟩⟩)
    ⟨fun a₁ a₂ h ↦ hf (congrArg Subtype.val h), fun ⟨b, hb⟩ ↦ by
      rw [← hex1] at hb
      obtain ⟨a, rfl⟩ := hb
      exact ⟨a, rfl⟩⟩
  let eD : D ≃ h.range :=
    { toFun := fun d ↦ ⟨d, hh d⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hB : Nat.card g.ker * Nat.card g.range = Nat.card B := AddSubgroup.card_ker_mul_card_range g
  have hC : Nat.card h.ker * Nat.card h.range = Nat.card C := AddSubgroup.card_ker_mul_card_range h
  rw [Nat.card_congr eA, Nat.card_congr eD, ← hC, ← hex2, ← hB]
  ring

/-- **Greenberg $H^0$–$H^2$ Iwasawa descent ratio**: for `p ≥ 3`, `k ≠ 0`, principal unit `u`
(`‖(u : ℤ_[p]) - 1‖ < 1`), `m : ℤ`, finite-type `PowerSeries ℤ_[p]`-module `M` with finite
`QuotSMulTop`, and `H₂ ≃+ QuotSMulTop`: computes `#H₂ / #H⁰(G_ℚ, (ℚ_p/ℤ_p)(2k))`. -/
theorem greenberg_iwasawa_h2_h0_ratio {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {k : ℤ} (hk : k ≠ 0)
    {u : ℤ_[p]ˣ} (hu : ‖(u : ℤ_[p]) - 1‖ < 1) (m : ℤ) {M H₂ : Type*} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M] [AddCommGroup H₂]
    (hfin : Finite (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M))
    (e : H₂ ≃+ QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M) :
    (Nat.card H₂ : ℚ) /
        (Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ)
          (DivisibleTateTwist ℚ p (2 * k))) : ℚ) =
      (Nat.card (Submodule.torsionBy (PowerSeries ℤ_[p]) M
          (iwasawaTwistPoly p u m : PowerSeries ℤ_[p])) : ℚ) *
        (p : ℚ) ^ (TauCeti.Iwasawa.muInvariant ℤ_[p] M +
          ((TauCeti.Iwasawa.charPoly ℤ_[p] M).eval (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1)).valuation) /
        (p : ℚ) ^ (if ((p - 1 : ℤ) ∣ 2 * k) then 1 + padicValNat p (2 * k).natAbs else 0) := by
  rw [Nat.card_congr e.toEquiv,
    natCard_quotSMulTop_eq_mul_torsionBy_iwasawaTwistPoly hu m hfin,
    natCard_h0_divisibleTateTwist_rat_even hp3 hk]
  split_ifs with hdvd
  · push_cast; rfl
  · push_cast; simp

/-- When `M` has no `(T - (u^m - 1))`-torsion and `(p - 1 : ℤ) ∣ 2 * k`, the Greenberg ratio
`#H₂ / #H⁰(G_ℚ, (ℚ_p/ℤ_p)(2k))` equals `p ^ (μ + v_p((charPoly M)(u^m - 1)) - (1 + v_p(2k)))`. -/
theorem greenberg_iwasawa_h2_div_h0_pow_of_torsionFree {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {k : ℤ} (hk : k ≠ 0) (hdvd : (p - 1 : ℤ) ∣ 2 * k) {u : ℤ_[p]ˣ}
    (hu : ‖(u : ℤ_[p]) - 1‖ < 1) (m : ℤ) {M H₂ : Type*} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M] [AddCommGroup H₂]
    (hfin : Finite (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M))
    (htors : Submodule.torsionBy (PowerSeries ℤ_[p]) M
      (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) = ⊥)
    (e : H₂ ≃+ QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M) :
    (Nat.card H₂ : ℚ) /
        (Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ)
          (DivisibleTateTwist ℚ p (2 * k))) : ℚ) =
      (p : ℚ) ^ ((TauCeti.Iwasawa.muInvariant ℤ_[p] M +
        ((TauCeti.Iwasawa.charPoly ℤ_[p] M).eval
          (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1)).valuation : ℤ) -
          (1 + padicValNat p (2 * k).natAbs : ℤ)) := by
  have hcardT : Nat.card (Submodule.torsionBy (PowerSeries ℤ_[p]) M
      (iwasawaTwistPoly p u m : PowerSeries ℤ_[p])) = 1 := by
    rw [htors, Nat.card_unique]
  rw [greenberg_iwasawa_h2_h0_ratio hp3 hk hu m hfin e,
    ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), hcardT,
    Nat.cast_one, one_mul, ← zpow_natCast, ← zpow_natCast,
    ← zpow_sub₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  push_cast
  rfl

/-- Finite-abelian global Euler–Poincaré balance at even weight `2 * k`
(`tateArchimedeanDefect ℚ (2 * k) = 0`): if `#H₁ = #H⁰ * #H₂` and
`H₂ ≃+ QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M`, then `#H₁` equals
`#H⁰ * #torsionBy * p^(μ + v_p((charPoly M)(u^m - 1)))`. -/
theorem greenberg_finite_h1_h2_h0_euler_balance {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {k : ℤ} (hk : k ≠ 0) {u : ℤ_[p]ˣ} (hu : ‖(u : ℤ_[p]) - 1‖ < 1) (m : ℤ)
    {M H₁ H₂ : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] [AddCommGroup H₂]
    (hfin : Finite (QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M))
    (e : H₂ ≃+ QuotSMulTop (iwasawaTwistPoly p u m : PowerSeries ℤ_[p]) M)
    (heuler : Nat.card H₁ =
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (DivisibleTateTwist ℚ p (2 * k))) *
        Nat.card H₂) :
    tateArchimedeanDefect ℚ (2 * k) = 0 ∧
      Nat.card H₁ =
        (if ((p - 1 : ℤ) ∣ 2 * k) then p ^ (1 + padicValNat p (2 * k).natAbs) else 1) *
          (Nat.card (Submodule.torsionBy (PowerSeries ℤ_[p]) M
              (iwasawaTwistPoly p u m : PowerSeries ℤ_[p])) *
            p ^ (TauCeti.Iwasawa.muInvariant ℤ_[p] M +
              ((TauCeti.Iwasawa.charPoly ℤ_[p] M).eval
                (((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1)).valuation)) := by
  refine ⟨tateArchimedeanDefect_rat_even (even_two_mul k), ?_⟩
  rw [heuler, natCard_h0_divisibleTateTwist_rat_even hp3 hk, Nat.card_congr e.toEquiv,
    natCard_quotSMulTop_eq_mul_torsionBy_iwasawaTwistPoly hu m hfin]

end HochschildSerreAndGreenberg

/-! ### 4. Non-vacuity and sharpness checks -/

section Examples

example :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (DivisibleTateTwist ℚ 3 2)) = 3 ∧
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (DivisibleTateTwist ℚ 3 (-6))) = 9 ∧
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (DivisibleTateTwist ℚ 5 2)) = 1 := by
  have h3_2 := natCard_h0_divisibleTateTwist_rat (p := 3) (i := 2) (by decide) (by decide)
  have h3_neg6 := natCard_h0_divisibleTateTwist_rat (p := 3) (i := -6) (by decide) (by decide)
  have h5_2 := natCard_h0_divisibleTateTwist_rat (p := 5) (i := 2) (by decide) (by decide)
  have hv3_2 : padicValNat 3 (2 : ℤ).natAbs = 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by decide)]
  have hv3_6 : padicValNat 3 (-6 : ℤ).natAbs = 1 := by
    change padicValNat 3 (3 * 2) = 1
    rw [padicValNat_mul_of_ne (by decide) (by decide), Nat.padicValNat_def,
      Nat.multiplicity_self (by decide), Nat.padicValNat_def,
      multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
  simp only [Nat.cast_ofNat] at h3_2 h3_neg6 h5_2
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : ((3 : ℤ) - 1) ∣ 2) h), hv3_2] at h3_2
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : ((3 : ℤ) - 1) ∣ -6) h), hv3_6] at h3_neg6
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : ¬ ((5 : ℤ) - 1) ∣ 2))] at h5_2
  exact ⟨by rw [h3_2]; norm_num, by rw [h3_neg6]; norm_num, h5_2⟩

example :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (ModPowTateTwist ℚ 3 1 (-6))) = 3 ∧
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ) (ModPowTateTwist ℚ 3 2 (-6))) = 9 := by
  have h1 := natCard_h0_modPowTateTwist_rat (p := 3) (n := 1) (i := -6) (by decide) (by decide)
  have h2 := natCard_h0_modPowTateTwist_rat (p := 3) (n := 2) (i := -6) (by decide) (by decide)
  have hv3_6 : padicValNat 3 (-6 : ℤ).natAbs = 1 := by
    change padicValNat 3 (3 * 2) = 1
    rw [padicValNat_mul_of_ne (by decide) (by decide), Nat.padicValNat_def,
      Nat.multiplicity_self (by decide), Nat.padicValNat_def,
      multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
  simp only [Nat.cast_ofNat] at h1 h2
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : ((3 : ℤ) - 1) ∣ -6) h), hv3_6] at h1 h2
  exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

example :
    (iwasawaTwistPoly 3 (diamondUnit 3) (-2)).IsDistinguishedAt
        (IsLocalRing.maximalIdeal ℤ_[3]) ∧
      (Polynomial.X - Polynomial.C (1 : ℤ_[3])).resultant
          (iwasawaTwistPoly 3 (diamondUnit 3) (-2)) =
        -((((diamondUnit 3 ^ (-2 : ℤ) : ℤ_[3]ˣ) : ℤ_[3]) - 1) - 1) := by
  refine ⟨(isDistinguishedAt_iwasawaTwistPoly (isPrincipalUnit_diamondUnit 3).1 (-2)).2.2, ?_⟩
  rw [resultant_iwasawaTwistPoly_eq_eval, Polynomial.natDegree_X_sub_C, pow_one,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

example :
    Nat.card (ZMod 3 ⧸ AddMonoidHom.range
        ((DistribMulAction.toAddMonoidEnd (ZMod 3)ˣ (ZMod 3) (-1) - 1 :
          AddMonoid.End (ZMod 3)) : ZMod 3 →+ ZMod 3)) =
      Nat.card (FixedPoints.addSubgroup (Subgroup.zpowers (-1 : (ZMod 3)ˣ)) (ZMod 3)) :=
  natCard_quot_sub_one_eq_natCard_fixedPoints (G := (ZMod 3)ˣ) (T := ZMod 3) (-1)

end Examples

end PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality
