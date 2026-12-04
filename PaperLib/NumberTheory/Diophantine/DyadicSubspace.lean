/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.PadicNorm

import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
import PaperLib.NumberTheory.UnitEquation.SubsumPartition
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace

/-!
# `{∞, p}`-Adic Subspace Confinement and `{p}`-Unit Affine Descent

Proves `{∞, p}`-adic Schmidt Subspace confinement for rational prime-power tuples, `p`-adic
Roth–Ridout finiteness for `z ^ q - m₀`, and `{b}`-unit / `{p}`-unit affine subspace descent
for exponential power equations over `ℚ ^ d`, all unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Rat.primePowerOptionTuple`: rational tuple on `Option κ` pairing `z : ℚ` at `none`
  with `(p : ℚ) ^ (e i)` at `some i`.
* `PaperLib.Rat.dyadicOptionTuple`: `p = 2` specialization of `primePowerOptionTuple`.

## Main results

* `PaperLib.Rat.primePowerOptionTuple_def`, `PaperLib.Rat.dyadicOptionTuple_def`: defining
  formulas.
* `PaperLib.Rat.mulHeight_primePowerOptionTuple_le`, `PaperLib.Rat.mulHeight_dyadicOptionTuple_le`:
  multiplicative Weil height bounds `H(x) ≤ p ^ (2 * B)` without coprime-prime contributions.
* `PaperLib.Rat.exists_finset_primePowerOptionTuple_archimedean`,
  `PaperLib.Rat.exists_finset_dyadicOptionTuple_archimedean`: archimedean `{∞, p}`-adic Schmidt
  Subspace confinement over finite real extensions `F / ℚ`.
* `PaperLib.Rat.exists_finset_primePowerOptionTuple_padic`,
  `PaperLib.Rat.exists_finset_dyadicOptionTuple_padic_two`: `p`-adic `{∞, p}`-adic Schmidt
  Subspace confinement for rational linear approximations.
* `PaperLib.Nat.finite_setOf_coprime_padicNorm_pow_sub_le`,
  `PaperLib.Nat.finite_setOf_odd_padicNorm_two_pow_sub_le`: `p`-adic Roth–Ridout finiteness for
  integers `z` with `¬ p ∣ z` satisfying `|z ^ q - m₀|_p ≤ z ^ (-(1 + ε))`.
* `PaperLib.Rat.exists_finset_diff_of_sum_mul_zpow_eq_zero`,
  `PaperLib.Rat.exists_finset_diff_of_sum_mul_prime_zpow_eq_zero`,
  `PaperLib.Rat.exists_finset_diff_of_sum_mul_two_zpow_eq_zero`: Evertse–Schlickewei–Schmidt
  finiteness of pairwise exponent differences in vanishing rational combinations of `b ^ (e i)`.
* `PaperLib.Rat.exists_finset_affine_descent_or_pow_poly_of_pow_sum_zpow_eq`,
  `PaperLib.Rat.exists_finset_affine_descent_or_pow_poly_of_pow_sum_prime_zpow_eq`: `{b}`-unit and
  `{p}`-unit affine subspace descent for equations `(∑ c'_i b^{e_i}) ^ q = ∑ a_j b^{g_j}`,
  yielding either strict dimension descent or a Dickson-monotone fiberwise polynomial `q`-th power.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2001),
  doi:10.1017/cbo9780511542879.
* T. N. Shorey and R. Tijdeman, *Exponential Diophantine Equations*, Cambridge University Press
  (1986), doi:10.1017/cbo9780511566042.
* J.-H. Evertse and K. Győry, *Unit Equations in Diophantine Number Theory*, Cambridge University
  Press (2015), doi:10.1017/cbo9781316160749.
* W. M. Schmidt, *Norm form equations*, Ann. of Math. 96 (1972), 526–551,
  doi:10.2307/1970824.
* H. P. Schlickewei, *On products of special linear forms with algebraic coefficients*, Acta
  Arith. 31 (1976), 389–398, doi:10.4064/aa-31-4-389-398; and *The $\mathfrak{p}$-adic
  Thue–Siegel–Roth–Schmidt theorem*, Arch. Math. 29 (1977), 267–270.
* D. Ridout, *Rational approximations to algebraic numbers*, Mathematika 4 (1957), 125–131,
  doi:10.1112/s0025579300001182.
* J.-H. Evertse, H. P. Schlickewei, and W. M. Schmidt, *Linear equations in variables which lie in
  a multiplicative group*, Ann. of Math. 155 (2002), 807–836, doi:10.2307/3062133.
-/

public section

open Finset Height IsDedekindDomain Module NumberField Polynomial Real
open scoped IntermediateField NumberField

namespace PaperLib

section PrivatePlacesAndHeight

private noncomputable def primeFinitePlace (p : ℕ) [hp : Fact p.Prime] : FinitePlace ℚ :=
  FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩)

private lemma primeFinitePlace_apply (p : ℕ) [hp : Fact p.Prime] (r : ℚ) :
    primeFinitePlace p r = (padicNorm p r : ℝ) :=
  Nat.Primes.finitePlace_mk_apply ⟨p, hp.out⟩ r

private noncomputable def ratInfPlace : InfinitePlace ℚ := Rat.infinitePlace

private lemma ratInfPlace_apply (q : ℚ) : ratInfPlace q = |(q : ℝ)| := by
  rw [ratInfPlace, Rat.infinitePlace_apply, Rat.cast_abs]

private lemma finitePlace_val_ne_ratInfinitePlace (v : FinitePlace ℚ) :
    v.1 ≠ ratInfPlace.1 := fun heq ↦ by
  have h2 : v.1 (2 : ℚ) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (f := v.1) (by simp) v.1.map_one v.add_le (n := 2)
  rw [heq, ← InfinitePlace.coe_apply] at h2
  linarith [show ratInfPlace (2 : ℚ) = 2 by simp]

private lemma ratInfinitePlace_apply_real (q : ℚ) : ratInfPlace q = |(q : ℝ)| :=
  ratInfPlace_apply q

private lemma ratInfinitePlace_mult_eq_one : ratInfPlace.mult = 1 :=
  Rat.isReal_infinitePlace.mult_eq_one

private lemma ratCast_injective : Function.Injective ((↑) : ℚ → ℝ) := Rat.cast_injective

private lemma ratCast_ne_zero {q : ℚ} (hq : q ≠ 0) : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq

private lemma ratCast_nonneg {q : ℚ} (hq : 0 ≤ q) : (0 : ℝ) ≤ q := Rat.cast_nonneg.mpr hq

private lemma ratCast_zpow (q : ℚ) (n : ℤ) : ((q ^ n : ℚ) : ℝ) = (q : ℝ) ^ n :=
  Rat.cast_zpow q n

private lemma ratCast_natCast (n : ℕ) : ((n : ℚ) : ℝ) = n := Rat.cast_natCast n

private lemma ratMulHeight_le_max_abs {ι : Type*} [Finite ι] {x : ι → ℤ} (hx : x ≠ 0) :
    Height.mulHeight (((↑) : ℤ → ℚ) ∘ x) ≤ ((⨆ i, |x i| : ℤ) : ℝ) :=
  Rat.mulHeight_le_max_abs hx

private lemma padicNorm_prime_int_of_not_dvd {p : ℕ} {z : ℤ}
    (hz : ¬ (p : ℤ) ∣ z) : (padicNorm p (z : ℚ) : ℝ) = 1 := by
  have hndvd : ¬ p ∣ z.natAbs := fun hdvd ↦ hz (Int.natCast_dvd.mpr hdvd)
  have hz_ne : z ≠ 0 := fun h0 ↦ hz (h0 ▸ dvd_zero _)
  have h1 : padicNorm p (z : ℚ) = 1 := by
    rw [padicNorm.eq_zpow_of_ne_zero (Int.cast_ne_zero.mpr hz_ne), padicValRat.of_int,
      padicValInt, multiplicity_eq_zero_of_not_dvd hndvd]
    simp
  exact_mod_cast h1

private lemma padicNorm_prime_zpow {p : ℕ} [hp : Fact p.Prime] (k : ℤ) :
    (padicNorm p ((p : ℚ) ^ k) : ℝ) = (p : ℝ) ^ (-k) := by
  have hp_ne_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hne : (p : ℚ) ^ k ≠ 0 := zpow_ne_zero k hp_ne_q
  have hv : padicValRat p ((p : ℚ) ^ k) = k := by
    rw [padicValRat.zpow (p : ℚ), padicValRat.self hp.out.one_lt, mul_one]
  have h1 : padicNorm p ((p : ℚ) ^ k) = (p : ℚ) ^ (-k) := by
    rw [padicNorm.eq_zpow_of_ne_zero hne, hv]
  simpa using congrArg ((↑) : ℚ → ℝ) h1

private lemma prod_zpow_eq_zpow_sum {ι : Type*} {b : ℚ} (hb : b ≠ 0)
    (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, b ^ (f i)) = b ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hb]

private lemma exists_ne_zero_sum_mul_eq_zero_of_ne_top {K κ : Type*} [Field K] [Fintype κ]
    {W : Submodule K (κ → K)} (hW : W ≠ ⊤) :
    ∃ c : κ → K, c ≠ 0 ∧ ∀ y ∈ W, ∑ j : κ, c j * y j = 0 := by
  classical
  have ⟨v, hv⟩ : ∃ v : κ → K, v ∉ W := by
    by_contra hall; push Not at hall; exact hW (eq_top_iff.mpr fun v _ ↦ hall v)
  obtain ⟨ψ, hψ⟩ := Projective.exists_dual_ne_zero K ((Submodule.Quotient.mk_eq_zero W).not.mpr hv)
  let φ : Dual K (κ → K) := ψ.comp W.mkQ
  have hdecomp (u : κ → K) : u = ∑ j : κ, u j • Pi.single j (1 : K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun j ↦ φ (Pi.single j 1), fun h0 ↦ hψ ?_, fun y hy ↦ ?_⟩
  · change φ v = 0; rw [hdecomp v, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, congrFun h0 j, Pi.zero_apply, smul_zero]
  · have hφy : φ y = 0 := by
      change ψ (W.mkQ y) = 0; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hy]
      exact map_zero _
    rw [← hφy]; conv_rhs => rw [hdecomp y]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma linearIndependent_proj_fintype {F ι : Type*} [Field F] [Finite ι] :
    LinearIndependent F (fun i : ι ↦ LinearMap.proj (R := F) (φ := fun _ : ι ↦ F) i) := by
  classical
  cases nonempty_fintype ι
  exact Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    simpa [LinearMap.sum_apply, Pi.single_apply] using
      LinearMap.congr_fun hc (Pi.single i (1 : F))

private lemma linearIndependent_option_none_sub {F κ : Type*} [Field F] [Fintype κ] (γ : κ → F) :
    LinearIndependent F (fun o : Option κ ↦
      Option.elim o
        (LinearMap.proj (R := F) (φ := fun _ : Option κ ↦ F) none -
          ∑ i : κ, γ i • LinearMap.proj (R := F) (φ := fun _ : Option κ ↦ F) (some i))
        (fun i ↦ LinearMap.proj (R := F) (φ := fun _ : Option κ ↦ F) (some i))) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc o ↦ ?_
  have hnone : c none = 0 := by
    have h0 := LinearMap.congr_fun hc (Pi.single none (1 : F))
    simpa [Fintype.sum_option, LinearMap.sum_apply, Pi.single_apply] using h0
  cases o with
  | none => exact hnone
  | some k =>
    have hk := LinearMap.congr_fun hc (Pi.single (some k) (1 : F))
    simpa [Fintype.sum_option, hnone, LinearMap.sum_apply, Pi.single_apply] using hk

private lemma not_two_dvd_int_of_odd {z : ℤ} (hz : Odd z) : ¬ (2 : ℤ) ∣ z :=
  Int.two_dvd_ne_zero.mpr (Int.odd_iff.mp hz)

private lemma not_two_dvd_nat_of_odd {z : ℕ} (hz : Odd z) : ¬ 2 ∣ z :=
  fun hdvd ↦ Nat.not_even_iff_odd.mpr hz (even_iff_two_dvd.mpr hdvd)

end PrivatePlacesAndHeight

namespace Rat

/-- Rational tuple on `Option κ` pairing `(z : ℚ)` at `none` with `(p : ℚ) ^ (e i)` at
`some i`. -/
@[expose] def primePowerOptionTuple {κ : Type*} (p : ℕ) (z : ℤ) (e : κ → ℤ) : Option κ → ℚ :=
  fun o ↦ Option.elim o (z : ℚ) (fun i ↦ (p : ℚ) ^ (e i))

/-- Explicit defining formula for `PaperLib.Rat.primePowerOptionTuple`. -/
theorem primePowerOptionTuple_def {κ : Type*} (p : ℕ) (z : ℤ) (e : κ → ℤ) :
    primePowerOptionTuple p z e = fun o ↦ Option.elim o (z : ℚ) (fun i ↦ (p : ℚ) ^ (e i)) :=
  rfl

private lemma iSup_primeFinitePlace_primePowerOptionTuple {κ : Type*} [Fintype κ] [Nonempty κ]
    {p : ℕ} [hp : Fact p.Prime] {z : ℤ} (hz : ¬ (p : ℤ) ∣ z) (e : κ → ℤ) :
    (⨆ j : Option κ, primeFinitePlace p (primePowerOptionTuple p z e j)) =
      (p : ℝ) ^ (Finset.univ.sup fun i : κ ↦ (-e i).toNat) := by
  set M : ℕ := Finset.univ.sup fun i : κ ↦ (-e i).toNat
  have hp_one : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
  · cases j with
    | none =>
      rw [primePowerOptionTuple, Option.elim_none, primeFinitePlace_apply,
        padicNorm_prime_int_of_not_dvd hz]
      exact one_le_pow₀ hp_one
    | some i =>
      rw [primePowerOptionTuple, Option.elim_some, primeFinitePlace_apply, padicNorm_prime_zpow]
      have hle : -e i ≤ (M : ℤ) := by
        have hsup : (-e i).toNat ≤ M :=
          Finset.le_sup (f := fun k : κ ↦ (-e k).toNat) (mem_univ i)
        omega
      simpa [zpow_natCast] using zpow_le_zpow_right₀ hp_one hle
  · by_cases hM0 : M = 0
    · rw [hM0, pow_zero]
      have hnone : primeFinitePlace p (primePowerOptionTuple p z e none) = 1 := by
        rw [primePowerOptionTuple, Option.elim_none, primeFinitePlace_apply,
          padicNorm_prime_int_of_not_dvd hz]
      exact hnone ▸ le_ciSup (f := fun j ↦ primeFinitePlace p (primePowerOptionTuple p z e j))
        (Finite.bddAbove_range _) none
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup univ univ_nonempty
        (fun i : κ ↦ (-e i).toNat)
      have hM_eq : M = (-e i₀).toNat := hi₀
      have hneg_pos : 0 < -e i₀ := by omega
      have hval : primeFinitePlace p (primePowerOptionTuple p z e (some i₀)) = (p : ℝ) ^ M := by
        rw [primePowerOptionTuple, Option.elim_some, primeFinitePlace_apply, padicNorm_prime_zpow,
          show -e i₀ = (M : ℤ) by omega, zpow_natCast]
      exact hval ▸ le_ciSup (f := fun j ↦ primeFinitePlace p (primePowerOptionTuple p z e j))
        (Finite.bddAbove_range _) (some i₀)

private lemma mulHeight_primePowerOptionTuple_le_prod_iSup {κ : Type*} [Finite κ] [Nonempty κ]
    {p : ℕ} [hp : Fact p.Prime] {z : ℤ} (hz : ¬ (p : ℤ) ∣ z) (e : κ → ℤ) :
    Height.mulHeight (primePowerOptionTuple p z e) ≤
      (⨆ j : Option κ, ratInfPlace (primePowerOptionTuple p z e j)) *
        (⨆ j : Option κ, primeFinitePlace p (primePowerOptionTuple p z e j)) := by
  cases nonempty_fintype κ
  set x := primePowerOptionTuple p z e
  set M : ℕ := Finset.univ.sup fun i : κ ↦ (-e i).toNat
  rw [iSup_primeFinitePlace_primePowerOptionTuple hz e]
  let xZ : Option κ → ℤ := fun o ↦
    Option.elim o ((p : ℤ) ^ M * z) (fun i ↦ (p : ℤ) ^ ((M : ℤ) + e i).toNat)
  have hz_ne : z ≠ 0 := fun h0 ↦ hz (h0 ▸ dvd_zero _)
  have hpZ_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
  have hpQ_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hxZ_ne : xZ ≠ 0 := fun h ↦ by
    have h0 : (p : ℤ) ^ M * z = 0 := congrFun h none
    exact mul_ne_zero (pow_ne_zero M hpZ_ne) hz_ne h0
  have hsmul : ((p : ℚ) ^ M) • x = ((↑) : ℤ → ℚ) ∘ xZ := by
    ext o; cases o with
    | none => simp [x, primePowerOptionTuple, xZ, Pi.smul_apply, smul_eq_mul]
    | some i =>
      simp only [x, primePowerOptionTuple, xZ, Pi.smul_apply, smul_eq_mul, Option.elim_some,
        Function.comp_apply, Int.cast_pow, Int.cast_natCast]
      have hnonneg : 0 ≤ (M : ℤ) + e i := by
        have hsup : (-e i).toNat ≤ M :=
          Finset.le_sup (f := fun k : κ ↦ (-e k).toNat) (mem_univ i)
        omega
      rw [← zpow_natCast (p : ℚ) M, ← zpow_add₀ hpQ_ne,
        ← zpow_natCast (p : ℚ) ((M : ℤ) + e i).toNat, Int.toNat_of_nonneg hnonneg]
  rw [← Height.mulHeight_smul_eq_mulHeight x (pow_ne_zero M hpQ_ne), hsmul]
  refine (ratMulHeight_le_max_abs hxZ_ne).trans ?_
  have hpR_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  set B : ℝ := (⨆ j : Option κ, ratInfPlace (x j)) * (p : ℝ) ^ M
  have hcoord (j : Option κ) : |(xZ j : ℝ)| ≤ B := by
    have hj_cast : (xZ j : ℝ) = (p : ℝ) ^ M * (x j : ℝ) := by
      have hq := congrFun hsmul j
      simpa [Pi.smul_apply, smul_eq_mul] using (congrArg ((↑) : ℚ → ℝ) hq).symm
    rw [hj_cast, abs_mul, abs_of_pos (pow_pos hpR_pos M), mul_comm,
      ← ratInfinitePlace_apply_real]
    exact mul_le_mul_of_nonneg_right
      (le_ciSup (f := fun k ↦ ratInfPlace (x k)) (Finite.bddAbove_range _) j)
      (by positivity)
  have hfloor : ((⨆ j : Option κ, |xZ j| : ℤ) : ℝ) ≤ ((⌊B⌋ : ℤ) : ℝ) := by
    exact_mod_cast ciSup_le fun j ↦ Int.le_floor.mpr (by rw [Int.cast_abs]; exact hcoord j)
  exact hfloor.trans (Int.floor_le B)

/-- Multiplicative Weil height bound for `PaperLib.Rat.primePowerOptionTuple p z e` when
`¬ (p : ℤ) ∣ z`, `|(z : ℝ)| ≤ (p : ℝ) ^ B`, and `(e i).natAbs ≤ B` for every `i`. -/
theorem mulHeight_primePowerOptionTuple_le {κ : Type*} [Finite κ] [Nonempty κ]
    {p : ℕ} [hp : Fact p.Prime] {z : ℤ} (hz : ¬ (p : ℤ) ∣ z) {e : κ → ℤ} {B : ℕ}
    (hzB : |(z : ℝ)| ≤ (p : ℝ) ^ B) (heB : ∀ i : κ, (e i).natAbs ≤ B) :
    Height.mulHeight (primePowerOptionTuple p z e) ≤ (p : ℝ) ^ (2 * B) := by
  cases nonempty_fintype κ
  have hp_one : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  refine (mulHeight_primePowerOptionTuple_le_prod_iSup hz e).trans ?_
  rw [iSup_primeFinitePlace_primePowerOptionTuple hz e, show 2 * B = B + B by omega, pow_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · refine ciSup_le fun j ↦ ?_
    rw [ratInfinitePlace_apply_real]
    cases j with
    | none => simpa [primePowerOptionTuple] using hzB
    | some i =>
      simp only [primePowerOptionTuple, Option.elim_some, ratCast_zpow, ratCast_natCast]
      rw [abs_of_pos (zpow_pos hp_pos (e i))]
      have hle : e i ≤ (B : ℤ) := by have := heB i; omega
      simpa [zpow_natCast] using zpow_le_zpow_right₀ hp_one hle
  · refine pow_le_pow_right₀ hp_one (Finset.sup_le fun i _ ↦ ?_)
    have := heB i; omega

/-- **Archimedean `{∞, p}`-adic Schmidt Subspace confinement for `primePowerOptionTuple`**:
given a prime `p`, a finite-dimensional real extension `F / ℚ`, coefficients `γ : κ → F`, and
`ε > 0`, finitely many nonzero rational linear forms `c : Option κ → ℚ` cover all tuples
`(z, e)` with `¬ (p : ℤ) ∣ z` satisfying `|z - ∑ γ_i p ^ (e i)| ≤ H(x) ^ (-ε)`. -/
theorem exists_finset_primePowerOptionTuple_archimedean {κ : Type*} [Fintype κ] [Nonempty κ]
    (p : ℕ) [hp : Fact p.Prime] {F : IntermediateField ℚ ℝ} [FiniteDimensional ℚ F]
    (γ : κ → F) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Finset (Option κ → ℚ), (∀ c ∈ H, c ≠ 0) ∧
      ∀ (z : ℤ) (e : κ → ℤ), ¬ (p : ℤ) ∣ z →
        |(z : ℝ) - ∑ i : κ, (γ i : ℝ) * (p : ℝ) ^ (e i)| ≤
          Height.mulHeight (primePowerOptionTuple p z e) ^ (-ε) →
        ∃ c ∈ H, c none * (z : ℚ) + ∑ i : κ, c (some i) * (p : ℚ) ^ (e i) = 0 := by
  classical
  have : NumberField F := {}
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  have hcard : 2 ≤ Fintype.card (Option κ) := by
    have : 1 ≤ Fintype.card κ := Fintype.card_pos
    simp; omega
  obtain ⟨wp, hwp_mk⟩ :=
    NumberField.nonempty_setOf_liesOver_finitePlace_mk F (primeFinitePlace p).maximalIdeal
  have hwp : wp.LiesOver (primeFinitePlace p).1 :=
    (congrArg Subtype.val (primeFinitePlace p).mk_maximalIdeal) ▸ hwp_mk
  let wInf : AbsoluteValue F ℝ := (AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F
  have hwInf : wInf.LiesOver ratInfPlace.1 :=
    ⟨AbsoluteValue.ext fun q ↦ by
      change |algebraMap F ℝ (algebraMap ℚ F q)| = ratInfPlace q
      rw [← IsScalarTower.algebraMap_apply ℚ F ℝ, ratInfinitePlace_apply_real]; rfl⟩
  let w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ := fun v ↦
    if v = ratInfPlace.1 then wInf else wp
  let LInf : Option κ → Dual F (Option κ → F) := fun o ↦
    Option.elim o
      (LinearMap.proj (R := F) none - ∑ i : κ, γ i • LinearMap.proj (R := F) (some i))
      (fun i ↦ LinearMap.proj (R := F) (some i))
  let LFin : Option κ → Dual F (Option κ → F) := fun o ↦ LinearMap.proj (R := F) o
  let L : AbsoluteValue ℚ ℝ → Option κ → Dual F (Option κ → F) := fun v ↦
    if v = ratInfPlace.1 then LInf else LFin
  have hne_pl : (primeFinitePlace p).1 ≠ ratInfPlace.1 :=
    finitePlace_val_ne_ratInfinitePlace (primeFinitePlace p)
  obtain ⟨T, hT_prop, hT_cov⟩ := NumberField.schmidt_subspace_theorem
    (K := ℚ) (F := F) (ι := Option κ) hcard {ratInfPlace} {primeFinitePlace p} w
    (fun v hv ↦ by rw [mem_singleton.mp hv]; simpa [w] using hwInf)
    (fun v hv ↦ by rw [mem_singleton.mp hv]; simpa [w, hne_pl] using hwp) L
    (fun v hv ↦ by
      rw [mem_singleton.mp hv]; simpa [L, LInf] using linearIndependent_option_none_sub γ)
    (fun v hv ↦ by
      rw [mem_singleton.mp hv]; simpa [L, LFin, hne_pl] using linearIndependent_proj_fintype) hε
  choose cFn hc_ne hc_zero using fun W : {W // W ∈ T} ↦
    exists_ne_zero_sum_mul_eq_zero_of_ne_top (hT_prop W.1 W.2)
  refine ⟨univ.image cFn, fun c hc ↦ by
    rcases mem_image.mp hc with ⟨W, -, rfl⟩; exact hc_ne W,
    fun z e hz happrox ↦ ?_⟩
  set x := primePowerOptionTuple p z e
  have hz_ne : z ≠ 0 := fun h0 ↦ hz (h0 ▸ dvd_zero _)
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h0 : (z : ℚ) = 0 := congrFun h none
    exact Int.cast_ne_zero.mpr hz_ne h0
  set SInf : ℝ := ⨆ j : Option κ, ratInfPlace (x j)
  set SFin : ℝ := ⨆ j : Option κ, primeFinitePlace p (x j)
  have hSInf_pos : 0 < SInf :=
    lt_of_lt_of_le (by
      rw [ratInfinitePlace_apply_real]
      simpa [x, primePowerOptionTuple] using abs_pos.mpr (Int.cast_ne_zero (α := ℝ).mpr hz_ne))
      (le_ciSup (f := fun j ↦ ratInfPlace (x j)) (Finite.bddAbove_range _) none)
  have hpR_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hSFin_pos : 0 < SFin := by
    rw [show SFin = (p : ℝ) ^ (univ.sup fun i : κ ↦ (-e i).toNat) from
      iSup_primeFinitePlace_primePowerOptionTuple hz e]
    positivity
  have hHx_le : Height.mulHeight x ≤ SInf * SFin :=
    mulHeight_primePowerOptionTuple_le_prod_iSup hz e
  have hHx_pos : 0 < Height.mulHeight x := Height.mulHeight_pos x
  obtain ⟨W, hWT, hxW⟩ := hT_cov x hx_ne <| by
    rw [approxProd_def, prod_singleton, prod_singleton,
      ratInfinitePlace_mult_eq_one, pow_one]
    simp only [w, L, ↓reduceIte, hne_pl]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.prod_option, Fintype.prod_option]
    have hnone_inf : wInf (LInf none fun j ↦ algebraMap ℚ F (x j)) =
        |(z : ℝ) - ∑ i : κ, (γ i : ℝ) * (p : ℝ) ^ (e i)| := by
      change |algebraMap F ℝ (LInf none fun j ↦ algebraMap ℚ F (x j))| = _
      simp only [LInf, Option.elim_none, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, map_sub, map_sum, map_mul,
        ← IsScalarTower.algebraMap_apply ℚ F ℝ, x, primePowerOptionTuple]
      congr 1; simp
    have hsome_inf : (∏ i : κ, wInf (LInf (some i) fun j ↦ algebraMap ℚ F (x j))) =
        ∏ i : κ, (p : ℝ) ^ (e i) := by
      refine prod_congr rfl fun i _ ↦ ?_
      have : wInf.LiesOver ratInfPlace.1 := hwInf
      simp only [LInf, Option.elim_some, LinearMap.proj_apply,
        AbsoluteValue.LiesOver.apply_algebraMap ratInfPlace.1,
        ← InfinitePlace.coe_apply, ratInfinitePlace_apply_real, x, primePowerOptionTuple,
        ratCast_zpow, ratCast_natCast]
      exact abs_of_pos (zpow_pos hpR_pos (e i))
    have hnone_fin : wp (LFin none fun j ↦ algebraMap ℚ F (x j)) = 1 := by
      have : wp.LiesOver (primeFinitePlace p).1 := hwp
      simp only [LFin, LinearMap.proj_apply,
        AbsoluteValue.LiesOver.apply_algebraMap (primeFinitePlace p).1,
        ← FinitePlace.coe_apply, primeFinitePlace_apply, x, primePowerOptionTuple,
        Option.elim_none]
      exact padicNorm_prime_int_of_not_dvd hz
    have hsome_fin : (∏ i : κ, wp (LFin (some i) fun j ↦ algebraMap ℚ F (x j))) =
        ∏ i : κ, (p : ℝ) ^ (-e i) := by
      have : wp.LiesOver (primeFinitePlace p).1 := hwp
      refine prod_congr rfl fun i _ ↦ ?_
      simp only [LFin, LinearMap.proj_apply,
        AbsoluteValue.LiesOver.apply_algebraMap (primeFinitePlace p).1,
        ← FinitePlace.coe_apply, primeFinitePlace_apply, x, primePowerOptionTuple,
        Option.elim_some]
      exact padicNorm_prime_zpow (e i)
    have hcancel : (∏ i : κ, (p : ℝ) ^ (e i)) * (∏ i : κ, (p : ℝ) ^ (-e i)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [← zpow_add₀ hpR_pos.ne', add_neg_cancel, zpow_zero]
    rw [hnone_inf, hsome_inf, hnone_fin, hsome_fin, one_mul]
    set err : ℝ := |(z : ℝ) - ∑ i : κ, (γ i : ℝ) * (p : ℝ) ^ (e i)|
    set Ncard : ℕ := Fintype.card (Option κ)
    have hnum_eq : err * (∏ i : κ, (p : ℝ) ^ (e i)) / SInf ^ Ncard *
        ((∏ i : κ, (p : ℝ) ^ (-e i)) / SFin ^ Ncard) = err / (SInf * SFin) ^ Ncard := by
      rw [div_mul_div_comm, mul_assoc err, hcancel, mul_one, mul_pow]
    rw [hnum_eq]
    have hpow_le : Height.mulHeight x ^ Ncard ≤ (SInf * SFin) ^ Ncard :=
      pow_le_pow_left₀ hHx_pos.le hHx_le Ncard
    calc err / (SInf * SFin) ^ Ncard
      _ ≤ err / Height.mulHeight x ^ Ncard :=
          div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hHx_pos Ncard) hpow_le
      _ ≤ Height.mulHeight x ^ (-ε) / Height.mulHeight x ^ Ncard :=
          div_le_div_of_nonneg_right happrox (by positivity)
      _ = Height.mulHeight x ^ (-(Ncard : ℝ) - ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_sub hHx_pos]; ring_nf
  refine ⟨cFn ⟨W, hWT⟩, mem_image_of_mem _ (mem_univ _), ?_⟩
  simpa [Fintype.sum_option, x, primePowerOptionTuple] using hc_zero ⟨W, hWT⟩ x hxW

/-- **`p`-adic `{∞, p}` Schmidt Subspace confinement for `primePowerOptionTuple`**:
given a prime `p`, rational coefficients `β : κ → ℚ`, and `ε > 0`, finitely many nonzero rational
linear forms `c : Option κ → ℚ` cover all tuples `(z, e)` with `¬ (p : ℤ) ∣ z` satisfying
`|(z : ℝ)| * |z - ∑ β_i p ^ (e i)|_p ≤ H(x) ^ (-ε)`. -/
theorem exists_finset_primePowerOptionTuple_padic {κ : Type*} [Fintype κ] [Nonempty κ]
    (p : ℕ) [hp : Fact p.Prime] (β : κ → ℚ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Finset (Option κ → ℚ), (∀ c ∈ H, c ≠ 0) ∧
      ∀ (z : ℤ) (e : κ → ℤ), ¬ (p : ℤ) ∣ z →
        |(z : ℝ)| * (padicNorm p ((z : ℚ) - ∑ i : κ, β i * (p : ℚ) ^ (e i)) : ℝ) ≤
          Height.mulHeight (primePowerOptionTuple p z e) ^ (-ε) →
        ∃ c ∈ H, c none * (z : ℚ) + ∑ i : κ, c (some i) * (p : ℚ) ^ (e i) = 0 := by
  classical
  have hcard : 2 ≤ Fintype.card (Option κ) := by
    have : 1 ≤ Fintype.card κ := Fintype.card_pos
    simp; omega
  let LInf : Option κ → Dual ℚ (Option κ → ℚ) := fun o ↦ LinearMap.proj (R := ℚ) o
  let LFin : Option κ → Dual ℚ (Option κ → ℚ) := fun o ↦
    Option.elim o
      (LinearMap.proj (R := ℚ) none - ∑ i : κ, β i • LinearMap.proj (R := ℚ) (some i))
      (fun i ↦ LinearMap.proj (R := ℚ) (some i))
  let L : AbsoluteValue ℚ ℝ → Option κ → Dual ℚ (Option κ → ℚ) := fun v ↦
    if v = ratInfPlace.1 then LInf else LFin
  have hne_pl : (primeFinitePlace p).1 ≠ ratInfPlace.1 :=
    finitePlace_val_ne_ratInfinitePlace (primeFinitePlace p)
  obtain ⟨T, hT_prop, hT_cov⟩ := NumberField.schmidt_subspace_theorem
    (K := ℚ) (F := ℚ) (ι := Option κ) hcard {ratInfPlace} {primeFinitePlace p} id
    (fun _ _ ↦ ⟨rfl⟩) (fun _ _ ↦ ⟨rfl⟩) L
    (fun v hv ↦ by
      rw [mem_singleton.mp hv]; simpa [L, LInf] using linearIndependent_proj_fintype)
    (fun v hv ↦ by
      rw [mem_singleton.mp hv]; simpa [L, LFin, hne_pl] using linearIndependent_option_none_sub β)
    hε
  choose cFn hc_ne hc_zero using fun W : {W // W ∈ T} ↦
    exists_ne_zero_sum_mul_eq_zero_of_ne_top (hT_prop W.1 W.2)
  refine ⟨univ.image cFn, fun c hc ↦ by
    rcases mem_image.mp hc with ⟨W, -, rfl⟩; exact hc_ne W,
    fun z e hz happrox ↦ ?_⟩
  set x := primePowerOptionTuple p z e
  have hz_ne : z ≠ 0 := fun h0 ↦ hz (h0 ▸ dvd_zero _)
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h0 : (z : ℚ) = 0 := congrFun h none
    exact Int.cast_ne_zero.mpr hz_ne h0
  set SInf : ℝ := ⨆ j : Option κ, ratInfPlace (x j)
  set SFin : ℝ := ⨆ j : Option κ, primeFinitePlace p (x j)
  have hHx_le : Height.mulHeight x ≤ SInf * SFin :=
    mulHeight_primePowerOptionTuple_le_prod_iSup hz e
  have hHx_pos : 0 < Height.mulHeight x := Height.mulHeight_pos x
  have hpR_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  obtain ⟨W, hWT, hxW⟩ := hT_cov x hx_ne <| by
    rw [approxProd_def, prod_singleton, prod_singleton,
      ratInfinitePlace_mult_eq_one, pow_one]
    simp only [id_eq, L, ↓reduceIte, hne_pl, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.prod_option, Fintype.prod_option]
    have hnone_inf : ratInfPlace.1 (LInf none x) = |(z : ℝ)| := by
      rw [← InfinitePlace.coe_apply, ratInfinitePlace_apply_real]
      simp [LInf, x, primePowerOptionTuple]
    have hsome_inf : (∏ i : κ, ratInfPlace.1 (LInf (some i) x)) =
        ∏ i : κ, (p : ℝ) ^ (e i) := by
      refine prod_congr rfl fun i _ ↦ ?_
      rw [← InfinitePlace.coe_apply, ratInfinitePlace_apply_real]
      simp only [LInf, LinearMap.proj_apply, x, primePowerOptionTuple, Option.elim_some,
        ratCast_zpow, ratCast_natCast]
      exact abs_of_pos (zpow_pos hpR_pos (e i))
    have hnone_fin : (primeFinitePlace p).1 (LFin none x) =
        (padicNorm p ((z : ℚ) - ∑ i : κ, β i * (p : ℚ) ^ (e i)) : ℝ) := by
      rw [← FinitePlace.coe_apply, primeFinitePlace_apply]
      simp [LFin, x, primePowerOptionTuple, LinearMap.sum_apply, smul_eq_mul]
    have hsome_fin : (∏ i : κ, (primeFinitePlace p).1 (LFin (some i) x)) =
        ∏ i : κ, (p : ℝ) ^ (-e i) := by
      refine prod_congr rfl fun i _ ↦ ?_
      rw [← FinitePlace.coe_apply, primeFinitePlace_apply]
      simp only [LFin, Option.elim_some, LinearMap.proj_apply, x, primePowerOptionTuple]
      exact padicNorm_prime_zpow (e i)
    have hcancel : (∏ i : κ, (p : ℝ) ^ (e i)) * (∏ i : κ, (p : ℝ) ^ (-e i)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [← zpow_add₀ hpR_pos.ne', add_neg_cancel, zpow_zero]
    rw [hnone_inf, hsome_inf, hnone_fin, hsome_fin]
    set err : ℝ := (padicNorm p ((z : ℚ) - ∑ i : κ, β i * (p : ℚ) ^ (e i)) : ℝ)
    set Ncard : ℕ := Fintype.card (Option κ)
    have hnum_eq : |(z : ℝ)| * (∏ i : κ, (p : ℝ) ^ (e i)) / SInf ^ Ncard *
        (err * (∏ i : κ, (p : ℝ) ^ (-e i)) / SFin ^ Ncard) =
        (|(z : ℝ)| * err) / (SInf * SFin) ^ Ncard := by
      rw [div_mul_div_comm, show |(z : ℝ)| * (∏ i : κ, (p : ℝ) ^ (e i)) *
        (err * ∏ i : κ, (p : ℝ) ^ (-e i)) = (|(z : ℝ)| * err) *
          ((∏ i : κ, (p : ℝ) ^ (e i)) * ∏ i : κ, (p : ℝ) ^ (-e i)) by ring,
        hcancel, mul_one, mul_pow]
    rw [hnum_eq]
    have hpow_le : Height.mulHeight x ^ Ncard ≤ (SInf * SFin) ^ Ncard :=
      pow_le_pow_left₀ hHx_pos.le hHx_le Ncard
    have herr_nn : 0 ≤ |(z : ℝ)| * err :=
      mul_nonneg (abs_nonneg _) (ratCast_nonneg (padicNorm.nonneg _))
    calc (|(z : ℝ)| * err) / (SInf * SFin) ^ Ncard
      _ ≤ (|(z : ℝ)| * err) / Height.mulHeight x ^ Ncard :=
          div_le_div_of_nonneg_left herr_nn (pow_pos hHx_pos Ncard) hpow_le
      _ ≤ Height.mulHeight x ^ (-ε) / Height.mulHeight x ^ Ncard :=
          div_le_div_of_nonneg_right happrox (by positivity)
      _ = Height.mulHeight x ^ (-(Ncard : ℝ) - ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_sub hHx_pos]; ring_nf
  refine ⟨cFn ⟨W, hWT⟩, mem_image_of_mem _ (mem_univ _), ?_⟩
  simpa [Fintype.sum_option, x, primePowerOptionTuple] using hc_zero ⟨W, hWT⟩ x hxW

/-- Rational tuple on `Option κ` pairing `(z : ℚ)` at `none` with `(2 : ℚ) ^ (e i)` at `some i`. -/
@[expose] def dyadicOptionTuple {κ : Type*} (z : ℤ) (e : κ → ℤ) : Option κ → ℚ :=
  primePowerOptionTuple 2 z e

/-- Explicit defining formula for `PaperLib.Rat.dyadicOptionTuple`. -/
theorem dyadicOptionTuple_def {κ : Type*} (z : ℤ) (e : κ → ℤ) :
    dyadicOptionTuple z e = fun o ↦ Option.elim o (z : ℚ) (fun i ↦ (2 : ℚ) ^ (e i)) :=
  rfl

/-- Multiplicative Weil height bound for `PaperLib.Rat.dyadicOptionTuple z e` when `Odd z`,
`|(z : ℝ)| ≤ 2 ^ B`, and `(e i).natAbs ≤ B` for every `i`. -/
theorem mulHeight_dyadicOptionTuple_le {κ : Type*} [Finite κ] [Nonempty κ]
    {z : ℤ} (hz : Odd z) {e : κ → ℤ} {B : ℕ}
    (hzB : |(z : ℝ)| ≤ (2 : ℝ) ^ B) (heB : ∀ i : κ, (e i).natAbs ≤ B) :
    Height.mulHeight (dyadicOptionTuple z e) ≤ (2 : ℝ) ^ (2 * B) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact mulHeight_primePowerOptionTuple_le (not_two_dvd_int_of_odd hz) hzB heB

/-- **Archimedean `{∞, 2}`-adic Schmidt Subspace confinement for `dyadicOptionTuple`**:
given a finite-dimensional real extension `F / ℚ`, coefficients `γ : κ → F`, and `ε > 0`, finitely
many nonzero rational linear forms `c : Option κ → ℚ` cover all tuples `(z, e)` (`Odd z`)
satisfying `|z - ∑ γ_i 2 ^ (e i)| ≤ H(x) ^ (-ε)`. -/
theorem exists_finset_dyadicOptionTuple_archimedean {κ : Type*} [Fintype κ] [Nonempty κ]
    {F : IntermediateField ℚ ℝ} [FiniteDimensional ℚ F] (γ : κ → F) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Finset (Option κ → ℚ), (∀ c ∈ H, c ≠ 0) ∧
      ∀ (z : ℤ) (e : κ → ℤ), Odd z →
        |(z : ℝ) - ∑ i : κ, (γ i : ℝ) * (2 : ℝ) ^ (e i)| ≤
          Height.mulHeight (dyadicOptionTuple z e) ^ (-ε) →
        ∃ c ∈ H, c none * (z : ℚ) + ∑ i : κ, c (some i) * (2 : ℚ) ^ (e i) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hH_ne, hH_cov⟩ := exists_finset_primePowerOptionTuple_archimedean 2 γ hε
  exact ⟨H, hH_ne, fun z e hz happrox ↦ hH_cov z e (not_two_dvd_int_of_odd hz) (by
    simpa [dyadicOptionTuple] using happrox)⟩

/-- **`2`-adic `{∞, 2}` Schmidt Subspace confinement for `dyadicOptionTuple`**:
given rational coefficients `β : κ → ℚ` and `ε > 0`, finitely many nonzero rational linear forms
`c : Option κ → ℚ` cover all tuples `(z, e)` (`Odd z`) satisfying
`|(z : ℝ)| * |z - ∑ β_i 2 ^ (e i)|_2 ≤ H(x) ^ (-ε)`. -/
theorem exists_finset_dyadicOptionTuple_padic_two {κ : Type*} [Fintype κ] [Nonempty κ]
    (β : κ → ℚ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Finset (Option κ → ℚ), (∀ c ∈ H, c ≠ 0) ∧
      ∀ (z : ℤ) (e : κ → ℤ), Odd z →
        |(z : ℝ)| * (padicNorm 2 ((z : ℚ) - ∑ i : κ, β i * (2 : ℚ) ^ (e i)) : ℝ) ≤
          Height.mulHeight (dyadicOptionTuple z e) ^ (-ε) →
        ∃ c ∈ H, c none * (z : ℚ) + ∑ i : κ, c (some i) * (2 : ℚ) ^ (e i) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hH_ne, hH_cov⟩ := exists_finset_primePowerOptionTuple_padic 2 β hε
  exact ⟨H, hH_ne, fun z e hz happrox ↦ hH_cov z e (not_two_dvd_int_of_odd hz) (by
    simpa [dyadicOptionTuple] using happrox)⟩

end Rat

/-! ### `p`-adic Roth–Ridout Finiteness for `z ^ q - m₀` -/

namespace Nat

private lemma exists_rat_div_eq_of_ne_top_fin_two {W : Submodule ℚ (Fin 2 → ℚ)} (hW : W ≠ ⊤) :
    ∃ r : ℚ, ∀ x ∈ W, x 1 ≠ 0 → x 0 / x 1 = r := by
  by_cases hex : ∃ y ∈ W, y 1 ≠ 0
  · obtain ⟨y, hyW, hy1⟩ := hex
    refine ⟨y 0 / y 1, fun x hxW hx1 ↦ ?_⟩; by_contra hne
    have hdet : x 0 * y 1 - y 0 * x 1 ≠ 0 := fun h0 ↦
      hne ((div_eq_div_iff hx1 hy1).mpr (by linarith))
    refine hW (eq_top_iff.mpr fun z _ ↦ ?_)
    let a : ℚ := (z 0 * y 1 - y 0 * z 1) / (x 0 * y 1 - y 0 * x 1)
    let b : ℚ := (x 0 * z 1 - z 0 * x 1) / (x 0 * y 1 - y 0 * x 1)
    have hz : z = a • x + b • y := by
      ext i; fin_cases i <;> refine mul_right_cancel₀ hdet ?_ <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
         field_simp [hdet]; ring)
    exact hz ▸ W.add_mem (W.smul_mem a hxW) (W.smul_mem b hyW)
  · push Not at hex; exact ⟨0, fun x hxW hx1 ↦ absurd (hex x hxW) hx1⟩

/-- **`p`-adic Roth–Ridout theorem for `z ^ q - m₀`**: for a prime `p`, integers `q ≥ 2` and
`m₀ ≥ 1`, and real `ε > 0`, only finitely many natural numbers `z` with `¬ p ∣ z` satisfy
`|z ^ q - m₀|_p ≤ z ^ (-(1 + ε))`. -/
theorem finite_setOf_coprime_padicNorm_pow_sub_le {p q m₀ : ℕ} [Fact p.Prime]
    (hq : 2 ≤ q) (hm₀ : 1 ≤ m₀) {ε : ℝ} (hε : 0 < ε) :
    {z : ℕ | ¬ p ∣ z ∧
      (padicNorm p ((z : ℚ) ^ q - (m₀ : ℚ)) : ℝ) ≤ (z : ℝ) ^ (-(1 + ε))}.Finite := by
  classical
  have hq_pos : 0 < q := by omega
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
  let r₀ : ℝ := (m₀ : ℝ) ^ (1 / (q : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hm₀_pos _
  have hr₀_pow : r₀ ^ q = (m₀ : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm₀_pos.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hq_pos.ne'), Real.rpow_one]
  let ζ : Fin q → ℂ := fun k ↦
    (r₀ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (q : ℂ))
  have hζ_pow (k : Fin q) : (ζ k) ^ q = (m₀ : ℂ) := by
    dsimp only [ζ]
    rw [mul_pow, ← Complex.ofReal_pow, hr₀_pow, ← Complex.exp_nat_mul]
    have hexp : (q : ℂ) * (2 * ↑Real.pi * Complex.I * ↑k.1 / ↑q) =
        (k.1 : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      field_simp [hqC]; push_cast; ring
    rw [hexp, Complex.exp_eq_one_iff.mpr ⟨k.1, rfl⟩, mul_one]; simp
  have hζ_inj : Function.Injective ζ := fun k₁ k₂ hk ↦ by
    have hr₀C : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
    have hexp_eq := mul_left_cancel₀ hr₀C hk
    have hdiv :
        Complex.exp (2 * Real.pi * Complex.I * ((k₁.1 : ℂ) - (k₂.1 : ℂ)) / (q : ℂ)) = 1 := by
      rw [show 2 * ↑Real.pi * Complex.I * ((k₁.1 : ℂ) - (k₂.1 : ℂ)) / (q : ℂ) =
        (2 * ↑Real.pi * Complex.I * ↑k₁.1 / ↑q) - (2 * ↑Real.pi * Complex.I * ↑k₂.1 / ↑q) by ring,
        Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hdiv
    have hpiC : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hkn : ((k₁.1 : ℤ) - (k₂.1 : ℤ) : ℂ) = ((n * (q : ℤ)) : ℂ) := by
      apply mul_left_cancel₀ hpiC
      have h1 : (2 * ↑Real.pi * Complex.I) * (((k₁.1 : ℤ) - (k₂.1 : ℤ) : ℂ)) =
          (2 * ↑Real.pi * Complex.I * ((k₁.1 : ℂ) - (k₂.1 : ℂ)) / (q : ℂ)) * (q : ℂ) := by
        field_simp [hqC]; push_cast; ring
      rw [h1, hn]; push_cast; ring
    have hknZ : (k₁.1 : ℤ) - (k₂.1 : ℤ) = n * (q : ℤ) := by exact_mod_cast hkn
    have hk1_lt : (k₁.1 : ℤ) < q := by exact_mod_cast k₁.2
    have hk2_lt : (k₂.1 : ℤ) < q := by exact_mod_cast k₂.2
    have hk1_nn : (0 : ℤ) ≤ k₁.1 := Nat.cast_nonneg _
    have hk2_nn : (0 : ℤ) ≤ k₂.1 := Nat.cast_nonneg _
    have hn0 : n = 0 := by nlinarith
    rw [hn0, zero_mul, sub_eq_zero] at hknZ
    exact Fin.ext (Int.ofNat.inj hknZ)
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range ζ)
  have hS_int : ∀ x ∈ Set.range ζ, IsIntegral ℚ x := by
    rintro _ ⟨k, rfl⟩
    refine ⟨X ^ q - C (m₀ : ℚ), monic_X_pow_sub_C (m₀ : ℚ) hq_pos.ne', ?_⟩
    simp [eval₂_sub, eval₂_X_pow, hζ_pow k]
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin hS_int
  have : NumberField F := {}
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  let ζF : Fin q → F := fun k ↦ ⟨ζ k, IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩⟩
  have hζF_inj : Function.Injective ζF := fun k₁ k₂ h ↦ hζ_inj (congrArg Subtype.val h)
  have hpolyF : (X : F[X]) ^ q - C (m₀ : F) = ∏ k : Fin q, (X - C (ζF k)) := by
    set Q : F[X] := (X ^ q - C (m₀ : F)) - ∏ k : Fin q, (X - C (ζF k))
    suffices hQ0 : Q = 0 from sub_eq_zero.mp hQ0
    by_cases hQ_ne : Q = 0
    · exact hQ_ne
    exfalso
    have hmon1 : (X ^ q - C (m₀ : F) : F[X]).Monic := monic_X_pow_sub_C _ hq_pos.ne'
    have hdeg1 : (X ^ q - C (m₀ : F) : F[X]).natDegree = q :=
      natDegree_X_pow_sub_C (n := q) (a := (m₀ : F))
    have hmon2 : (∏ k : Fin q, (X - C (ζF k) : F[X])).Monic :=
      monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (ζF k)
    have hdeg2 : (∏ k : Fin q, (X - C (ζF k) : F[X])).natDegree = q := by
      rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (ζF k)]
      simp
    have hdegQ : Q.natDegree < Fintype.card (Fin q) := by
      rw [Fintype.card_fin]
      by_contra hge; push Not at hge
      have hle : Q.natDegree ≤ q :=
        (natDegree_sub_le _ _).trans (max_le hdeg1.le hdeg2.le)
      have heq : Q.natDegree = q := le_antisymm hle hge
      have hc1 : (X ^ q - C (m₀ : F) : F[X]).coeff q = 1 := by
        have h := hmon1.leadingCoeff; rwa [leadingCoeff, hdeg1] at h
      have hc2 : (∏ k : Fin q, (X - C (ζF k) : F[X])).coeff q = 1 := by
        have h := hmon2.leadingCoeff; rwa [leadingCoeff, hdeg2] at h
      have hcq : Q.coeff q = 0 := by rw [coeff_sub, hc1, hc2, sub_self]
      exact leadingCoeff_ne_zero.mpr hQ_ne (by rwa [leadingCoeff, heq])
    have hevalQ : ∀ k : Fin q, Q.eval (ζF k) = 0 := fun k ↦ by
      have h1 : (ζF k) ^ q = (m₀ : F) := Subtype.ext (by simpa using hζ_pow k)
      have h2 : (∏ j : Fin q, (ζF k - ζF j)) = 0 :=
        Finset.prod_eq_zero (mem_univ k) (sub_self _)
      simp [Q, eval_sub, eval_pow, eval_X, eval_prod, h1, h2]
    exact hQ_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hζF_inj hevalQ hdegQ)
  obtain ⟨wp, hwp_mk⟩ :=
    NumberField.nonempty_setOf_liesOver_finitePlace_mk F (primeFinitePlace p).maximalIdeal
  have hwp : wp.LiesOver (primeFinitePlace p).1 :=
    (congrArg Subtype.val (primeFinitePlace p).mk_maximalIdeal) ▸ hwp_mk
  let cpxAbs : AbsoluteValue ℂ ℝ :=
    { toFun := fun z ↦ ‖z‖
      map_mul' := norm_mul
      nonneg' := norm_nonneg
      eq_zero' := fun _ ↦ norm_eq_zero
      add_le' := norm_add_le }
  let wInf : AbsoluteValue F ℝ := cpxAbs.under F
  have hwInf : wInf.LiesOver ratInfPlace.1 :=
    ⟨AbsoluteValue.ext fun r ↦ by
      change ‖algebraMap F ℂ (algebraMap ℚ F r)‖ = ratInfPlace r
      rw [← IsScalarTower.algebraMap_apply ℚ F ℂ, ratInfinitePlace_apply_real]
      simp⟩
  let pairs : Finset (Fin q × Fin q) := univ.filter fun t ↦ t.1 ≠ t.2
  have hpairs_ne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_filter.mpr ⟨mem_univ _, by simp [Fin.ext_iff]⟩⟩
  set δ : ℝ := pairs.inf' hpairs_ne fun t ↦ wp (ζF t.1 - ζF t.2)
  have hδ_pos : 0 < δ := by
    rw [lt_inf'_iff]
    intro t ht
    exact wp.pos (sub_ne_zero.mpr (hζF_inj.ne (mem_filter.mp ht).2))
  have hδ_le {i j : Fin q} (hij : i ≠ j) : δ ≤ wp (ζF i - ζF j) :=
    inf'_le (f := fun t : Fin q × Fin q ↦ wp (ζF t.1 - ζF t.2))
      (mem_filter.mpr ⟨mem_univ (i, j), hij⟩)
  let hne_pl : (primeFinitePlace p).1 ≠ ratInfPlace.1 :=
    finitePlace_val_ne_ratInfinitePlace (primeFinitePlace p)
  let w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ := fun v ↦
    if v = ratInfPlace.1 then wInf else wp
  let LInf : Fin 2 → Dual F (Fin 2 → F) := fun i ↦ LinearMap.proj (R := F) i
  let LFin (k : Fin q) : Fin 2 → Dual F (Fin 2 → F) :=
    ![LinearMap.proj (R := F) (0 : Fin 2) - ζF k • LinearMap.proj (R := F) (1 : Fin 2),
      LinearMap.proj (R := F) (1 : Fin 2)]
  have hFin_li (k : Fin q) : LinearIndependent F (LFin k) :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      fin_cases i
      · simpa [LFin, Fin.sum_univ_two] using LinearMap.congr_fun hc ![1, 0]
      · simpa [LFin, Fin.sum_univ_two] using LinearMap.congr_fun hc ![ζF k, 1]
  have hSub_k (k : Fin q) :
      {z : ℕ | ¬ p ∣ z ∧ wp ((z : F) - ζF k) ≤ (z : ℝ) ^ (-(1 + ε / 2))}.Finite := by
    let Lk : AbsoluteValue ℚ ℝ → Fin 2 → Dual F (Fin 2 → F) := fun v ↦
      if v = ratInfPlace.1 then LInf else LFin k
    obtain ⟨T, hT_prop, hT_cov⟩ := NumberField.schmidt_subspace_theorem
      (K := ℚ) (F := F) (ι := Fin 2) (by decide) {ratInfPlace}
      {primeFinitePlace p} w
      (fun v hv ↦ by rw [mem_singleton.mp hv]; simpa [w] using hwInf)
      (fun v hv ↦ by rw [mem_singleton.mp hv]; simpa [w, hne_pl] using hwp) Lk
      (fun v hv ↦ by
        rw [mem_singleton.mp hv]; simpa [Lk, LInf] using linearIndependent_proj_fintype)
      (fun v hv ↦ by rw [mem_singleton.mp hv]; simpa [Lk, hne_pl] using hFin_li k) (half_pos hε)
    choose rFn hrFn using fun W : {W // W ∈ T} ↦
      exists_rat_div_eq_of_ne_top_fin_two (hT_prop W.1 W.2)
    refine ((univ.image rFn).finite_toSet.preimage
      (Nat.cast_injective (R := ℚ)).injOn).subset fun z ⟨hz_ndvd, hz_approx⟩ ↦ ?_
    have hz_pos : 0 < z := Nat.pos_of_ne_zero fun h0 ↦ hz_ndvd (h0 ▸ dvd_zero p)
    have hzR_ge1 : (1 : ℝ) ≤ z := Nat.one_le_cast.mpr hz_pos
    have hzR_pos : (0 : ℝ) < z := zero_lt_one.trans_le hzR_ge1
    set x : Fin 2 → ℚ := ![(z : ℚ), 1]
    have hx_ne : x ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    have hHx_le : Height.mulHeight x ≤ (z : ℝ) := by
      have hxZ : x = ((↑) : ℤ → ℚ) ∘ ![(z : ℤ), 1] := by ext i; fin_cases i <;> simp [x]
      rw [hxZ]
      refine (ratMulHeight_le_max_abs (fun h ↦ one_ne_zero (congrFun h 1))).trans ?_
      have hsupZ : (⨆ i : Fin 2, |![(z : ℤ), 1] i|) ≤ (z : ℤ) :=
        ciSup_le fun i ↦ by fin_cases i <;> simp [abs_of_pos (Int.natCast_pos.mpr hz_pos)]; omega
      exact_mod_cast hsupZ
    have hSInf : (⨆ j : Fin 2, ratInfPlace (x j)) = (z : ℝ) := by
      refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
      · fin_cases j <;> simp [x, hzR_ge1]
      · have h0 : ratInfPlace (x 0) = (z : ℝ) := by simp [x]
        exact h0 ▸ le_ciSup (f := fun j ↦ ratInfPlace (x j)) (Finite.bddAbove_range _) 0
    have hSFin : (⨆ j : Fin 2, primeFinitePlace p (x j)) = 1 := by
      refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
      · fin_cases j
        · have hzZ_ndvd : ¬ (p : ℤ) ∣ (z : ℤ) := Int.natCast_dvd_natCast.not.mpr hz_ndvd
          simpa [x, primeFinitePlace_apply] using (padicNorm_prime_int_of_not_dvd hzZ_ndvd).le
        · simp [x, primeFinitePlace_apply]
      · have h1 : primeFinitePlace p (x 1) = 1 := by simp [x, primeFinitePlace_apply]
        exact h1 ▸ le_ciSup (f := fun j ↦ primeFinitePlace p (x j)) (Finite.bddAbove_range _) 1
    obtain ⟨W, hWT, hxW⟩ := hT_cov x hx_ne <| by
      rw [approxProd_def, prod_singleton, prod_singleton,
        ratInfinitePlace_mult_eq_one, pow_one, hSInf, hSFin]
      simp only [w, Lk, ↓reduceIte, hne_pl, Fin.prod_univ_two, div_one, Fintype.card_fin,
        Nat.cast_ofNat]
      have h0_inf : wInf (LInf 0 fun j ↦ algebraMap ℚ F (x j)) = (z : ℝ) := by
        have : wInf.LiesOver ratInfPlace.1 := hwInf
        simp only [LInf, LinearMap.proj_apply]
        rw [AbsoluteValue.LiesOver.apply_algebraMap ratInfPlace.1, ← InfinitePlace.coe_apply]
        simp [x]
      have h1_inf : wInf (LInf 1 fun j ↦ algebraMap ℚ F (x j)) = 1 := by
        have : wInf.LiesOver ratInfPlace.1 := hwInf
        simp only [LInf, LinearMap.proj_apply]
        rw [AbsoluteValue.LiesOver.apply_algebraMap ratInfPlace.1, ← InfinitePlace.coe_apply]
        simp [x]
      have h0_fin : wp (LFin k 0 fun j ↦ algebraMap ℚ F (x j)) = wp ((z : F) - ζF k) := by
        simp [LFin, x]
      have h1_fin : wp (LFin k 1 fun j ↦ algebraMap ℚ F (x j)) = 1 := by
        simp [LFin, x]
      rw [h0_inf, h1_inf, h0_fin, h1_fin, div_self hzR_pos.ne', one_mul, mul_one]
      have h1 : 1 / (z : ℝ) * wp ((z : F) - ζF k) ≤ (z : ℝ) ^ (-(2 : ℝ) - ε / 2) := by
        calc 1 / (z : ℝ) * wp ((z : F) - ζF k)
          _ ≤ (z : ℝ) ^ (-1 : ℝ) * (z : ℝ) ^ (-(1 + ε / 2)) := by
              rw [Real.rpow_neg_one, one_div]
              exact mul_le_mul_of_nonneg_left hz_approx (by positivity)
          _ = (z : ℝ) ^ (-(2 : ℝ) - ε / 2) := by rw [← Real.rpow_add hzR_pos]; ring_nf
      exact h1.trans (Real.rpow_le_rpow_of_nonpos (Height.mulHeight_pos x) hHx_le (by linarith))
    have hzeq : (z : ℚ) = rFn ⟨W, hWT⟩ := by
      simpa [x] using hrFn ⟨W, hWT⟩ x hxW one_ne_zero
    exact Finset.mem_coe.mpr (hzeq ▸ mem_image_of_mem rFn (mem_univ _))
  set C₁ : ℝ := ((δ / 2) ^ q)⁻¹
  set C₂ : ℝ := ((δ / 2) ^ (q - 1))⁻¹
  set Z₀ : ℕ := max ⌈C₁ ^ (1 / (1 + ε))⌉₊ ⌈C₂ ^ (2 / ε)⌉₊ + 1
  refine ((Finset.range Z₀).finite_toSet.union
    (Set.finite_iUnion fun k : Fin q ↦ hSub_k k)).subset fun z ⟨hz_ndvd, hz_padic⟩ ↦ ?_
  by_cases hz_lt : z < Z₀
  · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr hz_lt))
  push Not at hz_lt
  have hz_pos : 0 < z := Nat.pos_of_ne_zero fun h0 ↦ hz_ndvd (h0 ▸ dvd_zero p)
  have hzR_pos : (0 : ℝ) < z := Nat.cast_pos.mpr hz_pos
  have hprod_wp : (∏ k : Fin q, wp ((z : F) - ζF k)) =
      (padicNorm p ((z : ℚ) ^ q - (m₀ : ℚ)) : ℝ) := by
    have : wp.LiesOver (primeFinitePlace p).1 := hwp
    have heval := congrArg (Polynomial.eval (z : F)) hpolyF
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at heval
    rw [← wp.map_prod, ← heval, show (z : F) ^ q - (m₀ : F) =
      algebraMap ℚ F ((z : ℚ) ^ q - (m₀ : ℚ)) by simp,
      AbsoluteValue.LiesOver.apply_algebraMap (primeFinitePlace p).1,
      ← FinitePlace.coe_apply, primeFinitePlace_apply]
  by_cases hall_ge : ∀ k : Fin q, δ / 2 ≤ wp ((z : F) - ζF k)
  · exfalso
    have hle1 : (δ / 2) ^ q ≤ ∏ k : Fin q, wp ((z : F) - ζF k) := by
      have hconst : (∏ _k : Fin q, (δ / 2)) = (δ / 2) ^ q := by simp [div_pow]
      rw [← hconst]
      gcongr with k; exact hall_ge k
    have hle2 : (δ / 2) ^ q ≤ (z : ℝ) ^ (-(1 + ε)) := (hle1.trans_eq hprod_wp).trans hz_padic
    have hz_rpow : (z : ℝ) ^ (1 + ε) ≤ C₁ := by
      rw [Real.rpow_neg hzR_pos.le] at hle2
      exact (le_inv_comm₀ (by positivity) (by positivity)).mp hle2
    have hZ_gt : C₁ ^ (1 / (1 + ε)) < (z : ℝ) := by
      have h1 : ⌈C₁ ^ (1 / (1 + ε))⌉₊ < z := by omega
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
    have hcontra : C₁ < (z : ℝ) ^ (1 + ε) := by
      have := Real.rpow_lt_rpow (by positivity) hZ_gt (by positivity : 0 < 1 + ε)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
        Real.rpow_one] at this
    linarith
  · push Not at hall_ge
    obtain ⟨k₀, hk₀⟩ := hall_ge
    refine Or.inr (Set.mem_iUnion.mpr ⟨k₀, hz_ndvd, ?_⟩)
    have hother (j : Fin q) (hj : j ≠ k₀) : δ / 2 ≤ wp ((z : F) - ζF j) := by
      have htri : δ ≤ wp ((z : F) - ζF k₀) + wp ((z : F) - ζF j) := by
        calc δ ≤ wp (ζF k₀ - ζF j) := hδ_le hj.symm
          _ ≤ wp (ζF k₀ - (z : F)) + wp ((z : F) - ζF j) := wp.sub_le (ζF k₀) (z : F) (ζF j)
          _ = wp ((z : F) - ζF k₀) + wp ((z : F) - ζF j) := by rw [wp.map_sub (ζF k₀) (z : F)]
      linarith
    have hprod_split : wp ((z : F) - ζF k₀) * (δ / 2) ^ (q - 1) ≤
        ∏ j : Fin q, wp ((z : F) - ζF j) := by
      rw [← Finset.mul_prod_erase univ (fun j ↦ wp ((z : F) - ζF j)) (mem_univ k₀)]
      refine mul_le_mul_of_nonneg_left ?_ (wp.nonneg _)
      have hcard_er : (univ.erase k₀).card = q - 1 := by simp [card_erase_of_mem]
      rw [← hcard_er, ← Finset.prod_const]
      gcongr with j hj; exact hother j (ne_of_mem_erase hj)
    have hbound1 : wp ((z : F) - ζF k₀) ≤ C₂ * (z : ℝ) ^ (-(1 + ε)) := by
      have hle := (hprod_split.trans_eq hprod_wp).trans hz_padic
      dsimp only [C₂]
      exact (le_inv_mul_iff₀ (by positivity)).mpr (by linarith)
    have hC₂_le : C₂ ≤ (z : ℝ) ^ (ε / 2) := by
      have h1 : ⌈C₂ ^ (2 / ε)⌉₊ ≤ z := by omega
      have h2 : C₂ ^ (2 / ε) ≤ (z : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have h3 := Real.rpow_le_rpow (by positivity) h2 (half_pos hε).le
      rwa [← Real.rpow_mul (by positivity),
        show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one] at h3
    calc wp ((z : F) - ζF k₀)
      _ ≤ C₂ * (z : ℝ) ^ (-(1 + ε)) := hbound1
      _ ≤ (z : ℝ) ^ (ε / 2) * (z : ℝ) ^ (-(1 + ε)) :=
          mul_le_mul_of_nonneg_right hC₂_le (by positivity)
      _ = (z : ℝ) ^ (-(1 + ε / 2)) := by rw [← Real.rpow_add hzR_pos]; ring_nf

/-- **`2`-adic Roth–Ridout theorem for `z ^ q - m₀`**: for integers `q ≥ 2`, `m₀ ≥ 1`, and real
`ε > 0`, only finitely many odd natural numbers `z` satisfy
`|z ^ q - m₀|_2 ≤ z ^ (-(1 + ε))`. -/
theorem finite_setOf_odd_padicNorm_two_pow_sub_le {q m₀ : ℕ} (hq : 2 ≤ q) (hm₀ : 1 ≤ m₀)
    {ε : ℝ} (hε : 0 < ε) :
    {z : ℕ | Odd z ∧
      (padicNorm 2 ((z : ℚ) ^ q - (m₀ : ℚ)) : ℝ) ≤ (z : ℝ) ^ (-(1 + ε))}.Finite := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (finite_setOf_coprime_padicNorm_pow_sub_le (p := 2) hq hm₀ hε).subset
    fun _ ⟨hz_odd, hz_padic⟩ ↦ ⟨not_two_dvd_nat_of_odd hz_odd, hz_padic⟩

end Nat

/-! ### `{b}`-Unit and `{p}`-Unit Vanishing Sums and Affine Subspace Descent -/

namespace Rat

/-- **Finiteness of `{b}`-unit exponent differences in vanishing sums**: for `b ∈ ℚ \ {0, 1, -1}`
and nonzero `c : κ → ℚ`, there exists a finite set `D` of triples `(i₁, i₂, d)` with `i₁ ≠ i₂` such
that every `e : κ → ℤ` satisfying `∑ i, c i * b ^ (e i) = 0` satisfies `e i₁ - e i₂ = d` for some
`(i₁, i₂, d) ∈ D`. -/
theorem exists_finset_diff_of_sum_mul_zpow_eq_zero {κ : Type*} [Fintype κ]
    {b : ℚ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbn1 : b ≠ -1) {c : κ → ℚ} (hc : c ≠ 0) :
    ∃ D : Finset (κ × κ × ℤ), (∀ t ∈ D, t.1 ≠ t.2.1) ∧
      ∀ e : κ → ℤ, ∑ i : κ, c i * b ^ (e i) = 0 →
        ∃ t ∈ D, e t.1 - e t.2.1 = t.2.2 := by
  classical
  let ub : ℚˣ := Units.mk0 b hb0
  let Γ : Subgroup ℚˣ := Subgroup.zpowers ub
  have hΓ_fg : Γ.FG :=
    (Subgroup.fg_iff Γ).mpr ⟨{ub}, by rw [← Subgroup.zpowers_eq_closure], Set.finite_singleton ub⟩
  have hΓ_sol : ∀ m : ℕ, TauCeti.HasFiniteNondegenerateSolutions Γ m := fun m α _ ↦ by
    let emb : (Fin m → Γ) → (Fin m → ℚˣ) := fun x i ↦ (x i : ℚˣ)
    have hinj : Function.Injective emb := fun x y h ↦
      funext fun i ↦ Subtype.ext (congrFun h i)
    exact ((NumberField.finite_nondegenerateSolution_fg hΓ_fg α).preimage hinj.injOn).subset
      fun x hx ↦ ⟨fun i ↦ (x i).2, hx⟩
  have hΓ_rat : ∀ n : ℕ, 1 ≤ n → TauCeti.HasFiniteNondegenerateHomogeneousRatios Γ n :=
    fun n hn ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hiff :=
        TauCeti.hasFiniteNondegenerateSolutions_iff_hasFiniteNondegenerateHomogeneousRatios_succ Γ m
      exact hiff.mp (hΓ_sol m)
  let J : Finset κ := univ.filter fun i ↦ c i ≠ 0
  obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hc
  have hi₀J : i₀ ∈ J := mem_filter.mpr ⟨mem_univ i₀, hi₀_ne⟩
  let Idx := {t : Finset κ × κ × κ // t.1 ⊆ J ∧ t.2.1 ∈ t.1 ∧ t.2.2 ∈ t.1 ∧ t.2.1 ≠ t.2.2}
  have hinj_zpow : Function.Injective (fun d : ℤ ↦ b ^ d) := fun d₁ d₂ h ↦ by
    have hR : |(b : ℝ)| ^ d₁ = |(b : ℝ)| ^ d₂ := by
      have h' : (b : ℝ) ^ d₁ = (b : ℝ) ^ d₂ := by exact_mod_cast h
      simpa only [← abs_zpow] using congrArg abs h'
    have hbR_pos : 0 < |(b : ℝ)| := abs_pos.mpr (ratCast_ne_zero hb0)
    have hbR_ne1 : |(b : ℝ)| ≠ 1 := fun h1 ↦ by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h1 with hpos | hneg
      · exact hb1 (ratCast_injective (by simpa using hpos))
      · exact hbn1 (ratCast_injective (by simpa using hneg))
    exact zpow_right_injective₀ hbR_pos hbR_ne1 hR
  have hfin_idx : ∀ idx : Idx,
      {d : ℤ | ∃ x : idx.1.1 → Γ,
        TauCeti.IsNondegenerateHomogeneousSolution
          (fun m : idx.1.1 ↦ c m.1) (fun m : idx.1.1 ↦ ((x m : ℚˣ) : ℚ)) ∧
          b ^ d =
            ((x ⟨idx.1.2.1, idx.2.2.1⟩ : ℚˣ) : ℚ) /
              ((x ⟨idx.1.2.2, idx.2.2.2.1⟩ : ℚˣ) : ℚ)}.Finite := fun idx ↦ by
    set B := idx.1.1
    have hB_card : 1 ≤ Fintype.card B := by
      rw [Fintype.card_coe]
      exact Finset.card_pos.mpr ⟨idx.1.2.1, idx.2.2.1⟩
    have hcB : ∀ m : B, c m.1 ≠ 0 := fun m ↦ (mem_filter.mp (idx.2.1 m.2)).2
    have hrat_fin := (hΓ_rat (Fintype.card B) hB_card).finite_of_card_eq (ι := B) rfl hcB
      ⟨idx.1.2.1, idx.2.2.1⟩ ⟨idx.1.2.2, idx.2.2.2.1⟩
    exact (hrat_fin.preimage hinj_zpow.injOn).subset fun d ⟨x, hx, hd⟩ ↦ ⟨x, hx, hd⟩
  let D : Finset (κ × κ × ℤ) :=
    univ.biUnion fun idx : Idx ↦
      (hfin_idx idx).toFinset.image fun d ↦ (idx.1.2.1, idx.1.2.2, d)
  refine ⟨D, fun t ht ↦ ?_, fun e hsum ↦ ?_⟩
  · rcases mem_biUnion.mp ht with ⟨idx, -, ht'⟩
    rcases mem_image.mp ht' with ⟨d, -, rfl⟩
    exact idx.2.2.2.2
  · have hsumJ : ∑ i ∈ J, c i * b ^ (e i) = 0 := by
      rw [← hsum]
      exact (Finset.sum_subset (subset_univ J) fun i _ hi ↦ by
        have hc0 : c i = 0 := by simpa [J] using hi
        simp [hc0])
    obtain ⟨P, hP⟩ := TauCeti.exists_isNondegenerateZeroSumPartition hsumJ
    obtain ⟨B, hBP, hi₀B⟩ := (hP.mem_iff i₀).mp hi₀J
    have hBJ : B ⊆ J := hP.subset_of_mem hBP
    have hB_nd := hP.nondegenerate_of_mem hBP
    have hex_i₂ : ∃ i₂ ∈ B, i₀ ≠ i₂ := by
      by_contra hall; push Not at hall
      have hBeq : B = {i₀} := eq_singleton_iff_unique_mem.mpr ⟨hi₀B, fun j hj ↦ (hall j hj).symm⟩
      have hsumB := hP.sum_block_eq_zero hBP
      rw [hBeq, sum_singleton] at hsumB
      exact mul_ne_zero hi₀_ne (zpow_ne_zero (e i₀) hb0) hsumB
    obtain ⟨i₂, hi₂B, hne12⟩ := hex_i₂
    let idx : Idx := ⟨(B, i₀, i₂), hBJ, hi₀B, hi₂B, hne12⟩
    let x : B → Γ := fun m ↦ ⟨ub ^ (e m.1), Subgroup.zpow_mem_zpowers ub (e m.1)⟩
    have hx_coe (m : B) : ((x m : ℚˣ) : ℚ) = b ^ (e m.1) := by
      simp [x, ub]
    have hd_mem : e i₀ - e i₂ ∈ (hfin_idx idx).toFinset :=
      (hfin_idx idx).mem_toFinset.mpr ⟨x, by simpa [hx_coe] using hB_nd, by
        rw [hx_coe, hx_coe, zpow_sub₀ hb0]⟩
    exact ⟨(i₀, i₂, e i₀ - e i₂),
      mem_biUnion.mpr ⟨idx, mem_univ _, mem_image_of_mem _ hd_mem⟩, rfl⟩

/-- **Finiteness of prime-power exponent differences in vanishing sums**: for any prime `p` and
nonzero `c : κ → ℚ`, there exists a finite set `D` of triples `(i₁, i₂, d)` with `i₁ ≠ i₂` such
that every `e : κ → ℤ` satisfying `∑ i, c i * (p : ℚ) ^ (e i) = 0` satisfies `e i₁ - e i₂ = d`
for some `(i₁, i₂, d) ∈ D`. -/
theorem exists_finset_diff_of_sum_mul_prime_zpow_eq_zero {κ : Type*} [Fintype κ]
    (p : ℕ) [hp : Fact p.Prime] {c : κ → ℚ} (hc : c ≠ 0) :
    ∃ D : Finset (κ × κ × ℤ), (∀ t ∈ D, t.1 ≠ t.2.1) ∧
      ∀ e : κ → ℤ, ∑ i : κ, c i * (p : ℚ) ^ (e i) = 0 →
        ∃ t ∈ D, e t.1 - e t.2.1 = t.2.2 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
  exact exists_finset_diff_of_sum_mul_zpow_eq_zero hp0 (by linarith) (by linarith) hc

/-- **Finiteness of dyadic exponent differences in vanishing sums**: for any nonzero `c : κ → ℚ`,
there exists a finite set `D` of triples `(i₁, i₂, d)` with `i₁ ≠ i₂` such that every `e : κ → ℤ`
satisfying `∑ i, c i * 2 ^ (e i) = 0` satisfies `e i₁ - e i₂ = d` for some `(i₁, i₂, d) ∈ D`. -/
theorem exists_finset_diff_of_sum_mul_two_zpow_eq_zero {κ : Type*} [Fintype κ]
    {c : κ → ℚ} (hc : c ≠ 0) :
    ∃ D : Finset (κ × κ × ℤ), (∀ t ∈ D, t.1 ≠ t.2.1) ∧
      ∀ e : κ → ℤ, ∑ i : κ, c i * (2 : ℚ) ^ (e i) = 0 →
        ∃ t ∈ D, e t.1 - e t.2.1 = t.2.2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact exists_finset_diff_of_sum_mul_prime_zpow_eq_zero 2 hc

private lemma exists_strictMono_monotone_comp (f : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Monotone (f ∘ φ) := by
  classical
  by_cases hfin : (Set.range f).Finite
  · have hex_v : ∃ v ∈ hfin.toFinset, {n : ℕ | f n = v}.Infinite := by
      by_contra hall; push Not at hall
      have huniv : (⋃ v ∈ hfin.toFinset, {n : ℕ | f n = v}) = Set.univ := by
        ext n; simp [hfin.mem_toFinset]
      have hfin_u : (⋃ v ∈ hfin.toFinset, {n : ℕ | f n = v}).Finite :=
        Set.Finite.biUnion (Finset.finite_toSet _) fun v hv ↦ hall v hv
      exact Set.infinite_univ (huniv ▸ hfin_u)
    obtain ⟨v, -, hinf'⟩ := hex_v
    refine ⟨Nat.nth (fun n ↦ f n = v), Nat.nth_strictMono hinf', fun i j _ ↦ ?_⟩
    have hi : f (Nat.nth (fun n ↦ f n = v) i) = v := Nat.nth_mem_of_infinite hinf' i
    have hj : f (Nat.nth (fun n ↦ f n = v) j) = v := Nat.nth_mem_of_infinite hinf' j
    simp [Function.comp_apply, hi, hj]
  · have hinf : (Set.range f).Infinite := hfin
    have hex : ∀ N M : ℕ, ∃ k : ℕ, N < k ∧ M < f k := fun N M ↦ by
      obtain ⟨y, ⟨k, rfl⟩, hy_not⟩ := hinf.exists_notMem_finset
        ((Finset.range (N + 1)).image f ∪ Finset.range (M + 1))
      refine ⟨k, ?_, ?_⟩
      · by_contra hle; push Not at hle
        exact hy_not (mem_union_left _ (mem_image_of_mem f (mem_range.mpr (by omega))))
      · by_contra hle; push Not at hle
        exact hy_not (mem_union_right _ (mem_range.mpr (by omega)))
    let step : ℕ × ℕ → ℕ := fun p ↦ Classical.choose (hex p.1 p.2)
    have hstep (p : ℕ × ℕ) : p.1 < step p ∧ p.2 < f (step p) :=
      Classical.choose_spec (hex p.1 p.2)
    let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ step (prev, f prev))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ (hstep (φ n, f (φ n))).1
    have hfφ_mono : StrictMono (f ∘ φ) :=
      strictMono_nat_of_lt_succ fun n ↦ (hstep (φ n, f (φ n))).2
    exact ⟨φ, hφ_mono, hfφ_mono.monotone⟩

private lemma exists_strictMono_monotone_fin_nat :
    ∀ {m : ℕ} {α : Type*} (u : α → Fin m → ℕ) (f : ℕ → α),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i j : ℕ, i ≤ j → ∀ r : Fin m, u (f (φ i)) r ≤ u (f (φ j)) r
  | 0, _, _, _ => ⟨id, strictMono_id, fun _ _ _ r ↦ Fin.elim0 r⟩
  | m + 1, _, u, f => by
    obtain ⟨φ₁, hφ₁, hm₁⟩ :=
      exists_strictMono_monotone_fin_nat (fun x (r : Fin m) ↦ u x r.castSucc) f
    obtain ⟨φ₂, hφ₂, hm₂⟩ :=
      exists_strictMono_monotone_comp (fun n ↦ u (f (φ₁ n)) (Fin.last m))
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun i j hij r ↦ ?_⟩
    refine Fin.lastCases ?_ (fun r' ↦ ?_) r
    · exact hm₂ hij
    · exact hm₁ (φ₂ i) (φ₂ j) (hφ₂.monotone hij) r'

private lemma dickson_fin_nat {α : Type*} {m : ℕ} {S : Set α} (hS : S.Infinite)
    (u : α → Fin m → ℕ) :
    ∃ t₁ ∈ S, ∃ t₂ ∈ S, t₁ ≠ t₂ ∧ ∀ r : Fin m, u t₁ r ≤ u t₂ r := by
  let emb := Set.Infinite.natEmbedding S hS
  let f : ℕ → α := fun n ↦ (emb n).1
  have hf_mem (n : ℕ) : f n ∈ S := (emb n).2
  have hf_inj : Function.Injective f := fun k l h ↦ emb.injective (Subtype.ext h)
  obtain ⟨φ, hφ, hmono⟩ := exists_strictMono_monotone_fin_nat u f
  exact ⟨f (φ 0), hf_mem (φ 0), f (φ 1), hf_mem (φ 1), hf_inj.ne (hφ Nat.zero_lt_one).ne,
    hmono 0 1 (Nat.zero_le 1)⟩

private lemma finrank_inf_ker_lt {d : ℕ} {V : Submodule ℚ (Fin d → ℚ)} {φ : Dual ℚ (Fin d → ℚ)}
    (hφ : φ.domRestrict V ≠ 0) :
    Module.finrank ℚ (V ⊓ LinearMap.ker φ : Submodule ℚ (Fin d → ℚ)) < Module.finrank ℚ V := by
  have hex : ∃ v ∈ V, φ v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hφ (LinearMap.ext fun x ↦ hall x.1 x.2)
  obtain ⟨v, hvV, hv_ne⟩ := hex
  have hlt : (V ⊓ LinearMap.ker φ : Submodule ℚ (Fin d → ℚ)) < V :=
    lt_of_le_of_ne inf_le_left fun heq ↦ hv_ne <| by
      have hv_in : v ∈ (V ⊓ LinearMap.ker φ : Submodule ℚ (Fin d → ℚ)) := heq.symm ▸ hvV
      exact hv_in.2
  exact Submodule.finrank_lt_finrank_of_lt hlt

/-- **Affine subspace descent or fiberwise polynomial power for `{b}`-unit exponential equations**:
suppose `S ⊆ α` maps via `vec` into an affine subspace `p₀ + V ⊆ ℚ ^ d`, the exponent
differences of `e i` and `g j` on `S` are governed by `ℚ`-linear forms `L i` and `M_lin j` on
differences of `vec`, and `(∑ i, c' i * b ^ (e i t)) ^ q = ∑ j, a j * b ^ (g j t)` (`1 ≤ q`)
holds for all `t ∈ S` with `b ∈ ℚ \ {0, 1, -1}`. Then either `S` is covered by a finite set
`F₀` together with finitely many affine subspaces `(p', V')` of strictly smaller dimension
`finrank V' < finrank V`, or there exist distinct `t₁, t₂ ∈ S` monotone in `u : α → Fin m → ℕ`,
an integer shift `M : ℕ`, and `P : ℚ[X]` with `0 ≤ q * M + (g j t₂ - g j t₁)` for all `j` and
`P ^ q = ∑ j, C (a j * b ^ (g j t₁)) * X ^ (q * M + (g j t₂ - g j t₁)).toNat`. -/
theorem exists_finset_affine_descent_or_pow_poly_of_pow_sum_zpow_eq
    {α κ τ : Type*} [Fintype κ] [Fintype τ] {d m q : ℕ} (hq : 1 ≤ q)
    {b : ℚ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbn1 : b ≠ -1)
    (vec : α → Fin d → ℚ) (u : α → Fin m → ℕ)
    (p₀ : Fin d → ℚ) (V : Submodule ℚ (Fin d → ℚ))
    (c' : κ → ℚ) (L : κ → Module.Dual ℚ (Fin d → ℚ)) (e : κ → α → ℤ)
    (a : τ → ℚ) (M_lin : τ → Module.Dual ℚ (Fin d → ℚ)) (g : τ → α → ℤ)
    {S : Set α}
    (hS_aff : ∀ t ∈ S, vec t - p₀ ∈ V)
    (hS_lin_e : ∀ t₁ ∈ S, ∀ t₂ ∈ S, ∀ i : κ, ((e i t₂ - e i t₁ : ℤ) : ℚ) = L i (vec t₂ - vec t₁))
    (hS_lin_g : ∀ t₁ ∈ S, ∀ t₂ ∈ S, ∀ j : τ,
      ((g j t₂ - g j t₁ : ℤ) : ℚ) = M_lin j (vec t₂ - vec t₁))
    (hS_pow : ∀ t ∈ S, (∑ i : κ, c' i * b ^ (e i t)) ^ q = ∑ j : τ, a j * b ^ (g j t)) :
    (∃ (F₀ : Set α) (A : Finset ((Fin d → ℚ) × Submodule ℚ (Fin d → ℚ))),
      F₀.Finite ∧ (∀ pv ∈ A, Module.finrank ℚ pv.2 < Module.finrank ℚ V) ∧
      ∀ t ∈ S, t ∈ F₀ ∨ ∃ pv ∈ A, vec t - pv.1 ∈ pv.2) ∨
    (∃ t₁ ∈ S, ∃ t₂ ∈ S, t₁ ≠ t₂ ∧ (∀ r : Fin m, u t₁ r ≤ u t₂ r) ∧
      ∃ (M : ℕ) (P : ℚ[X]),
        (∀ j : τ, 0 ≤ (q : ℤ) * (M : ℤ) + (g j t₂ - g j t₁)) ∧
        P ^ q = ∑ j : τ, Polynomial.C (a j * b ^ (g j t₁)) *
          Polynomial.X ^ ((q : ℤ) * (M : ℤ) + (g j t₂ - g j t₁)).toNat) := by
  classical
  by_cases hS_fin : S.Finite
  · exact Or.inl ⟨S, ∅, hS_fin, fun _ h ↦ (notMem_empty _ h).elim, fun _ ht ↦ Or.inl ht⟩
  have hS_inf : S.Infinite := hS_fin
  obtain ⟨t₀, ht₀⟩ := hS_inf.nonempty
  let KIdx := (Fin q → κ) ⊕ τ
  let coeffK : KIdx → ℚ
    | Sum.inl f => ∏ r : Fin q, c' (f r)
    | Sum.inr j => -a j
  let expK : KIdx → α → ℤ
    | Sum.inl f, t => ∑ r : Fin q, e (f r) t
    | Sum.inr j, t => g j t
  let linK : KIdx → Module.Dual ℚ (Fin d → ℚ)
    | Sum.inl f => ∑ r : Fin q, L (f r)
    | Sum.inr j => M_lin j
  have hexpK_lin {t₁ t₂ : α} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (k : KIdx) :
      ((expK k t₂ - expK k t₁ : ℤ) : ℚ) = linK k (vec t₂ - vec t₁) := by
    cases k with
    | inl f =>
      simp only [expK, linK, LinearMap.sum_apply, ← sum_sub_distrib, Int.cast_sum]
      exact sum_congr rfl fun r _ ↦ hS_lin_e t₁ ht₁ t₂ ht₂ (f r)
    | inr j => exact hS_lin_g t₁ ht₁ t₂ ht₂ j
  have hdiff_in_V {t₁ t₂ : α} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) : vec t₂ - vec t₁ ∈ V := by
    simpa [sub_sub_sub_cancel_right] using V.sub_mem (hS_aff t₂ ht₂) (hS_aff t₁ ht₁)
  have hsumK_zero {t : α} (ht : t ∈ S) :
      ∑ k : KIdx, coeffK k * b ^ (expK k t) = 0 := by
    rw [Fintype.sum_sum_type]
    have hpow_exp : (∑ f : Fin q → κ, coeffK (Sum.inl f) * b ^ (expK (Sum.inl f) t)) =
        (∑ i : κ, c' i * b ^ (e i t)) ^ q := by
      rw [Fintype.sum_pow]
      refine sum_congr rfl fun f _ ↦ ?_
      simp only [coeffK, expK, Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum hb0]
    have hneg_sum : (∑ j : τ, coeffK (Sum.inr j) * b ^ (expK (Sum.inr j) t)) =
        -(∑ j : τ, a j * b ^ (g j t)) := by
      simp only [coeffK, expK, neg_mul, sum_neg_distrib]
    rw [hpow_exp, hneg_sum, hS_pow t ht, add_neg_cancel]
  let Ψ : Finset (Dual ℚ V) := univ.image fun k : KIdx ↦ (linK k).domRestrict V
  choose rep hrep using fun ψ : Ψ ↦ mem_image.mp ψ.2
  have hfiber_shift {t₁ t₂ : α} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
      (ψ : Ψ) {k : KIdx} (hk : (linK k).domRestrict V = ψ.1) :
      expK k t₂ - expK (rep ψ) t₂ = expK k t₁ - expK (rep ψ) t₁ := by
    have hQ : (((expK k t₂ - expK k t₁) - (expK (rep ψ) t₂ - expK (rep ψ) t₁) : ℤ) : ℚ) = 0 := by
      rw [Int.cast_sub, hexpK_lin ht₁ ht₂ k, hexpK_lin ht₁ ht₂ (rep ψ)]
      have hvV := hdiff_in_V ht₁ ht₂
      change (linK k).domRestrict V ⟨_, hvV⟩ - (linK (rep ψ)).domRestrict V ⟨_, hvV⟩ = 0
      rw [hk, (hrep ψ).2, sub_self]
    have hZ : (expK k t₂ - expK k t₁) - (expK (rep ψ) t₂ - expK (rep ψ) t₁) = 0 := by
      exact_mod_cast hQ
    omega
  let Fcoeff : Ψ → ℚ := fun ψ ↦
    ∑ k ∈ univ.filter (fun k : KIdx ↦ (linK k).domRestrict V = ψ.1),
      coeffK k * b ^ (expK k t₀ - expK (rep ψ) t₀)
  have hgrouped_zero {t : α} (ht : t ∈ S) :
      ∑ ψ : Ψ, Fcoeff ψ * b ^ (expK (rep ψ) t) = 0 := by
    rw [← hsumK_zero ht]
    have hpart := (Finset.sum_fiberwise_of_maps_to (s := (univ : Finset KIdx)) (t := Ψ)
      (g := fun k : KIdx ↦ (linK k).domRestrict V)
      (fun k _ ↦ mem_image_of_mem _ (mem_univ k))
      (fun k ↦ coeffK k * b ^ (expK k t))).symm
    rw [hpart, ← Finset.sum_coe_sort Ψ]
    refine sum_congr rfl fun ψ _ ↦ ?_
    simp only [Fcoeff, Finset.sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_eq := (mem_filter.mp hk).2
    rw [hfiber_shift ht ht₀ ψ hk_eq, mul_assoc, ← zpow_add₀ hb0, sub_add_cancel]
  by_cases hF_nz : Fcoeff ≠ 0
  · obtain ⟨D, hD_ne, hD_cov⟩ := exists_finset_diff_of_sum_mul_zpow_eq_zero hb0 hb1 hbn1 hF_nz
    let D_act : Finset (Ψ × Ψ × ℤ) :=
      D.filter fun d ↦ ∃ td ∈ S, expK (rep d.1) td - expK (rep d.2.1) td = d.2.2
    choose tdFn htd_mem htd_eq using fun d : D_act ↦ (mem_filter.mp d.2).2
    let A : Finset ((Fin d → ℚ) × Submodule ℚ (Fin d → ℚ)) :=
      univ.image fun d : D_act ↦
        (vec (tdFn d), V ⊓ LinearMap.ker (linK (rep d.1.1) - linK (rep d.1.2.1)))
    refine Or.inl ⟨∅, A, Set.finite_empty, fun pv hpv ↦ ?_, fun t ht ↦ Or.inr ?_⟩
    · rcases mem_image.mp hpv with ⟨d, -, rfl⟩
      apply finrank_inf_ker_lt
      intro h0
      have h1 : (linK (rep d.1.1)).domRestrict V = d.1.1.1 := (hrep d.1.1).2
      have h2 : (linK (rep d.1.2.1)).domRestrict V = d.1.2.1.1 := (hrep d.1.2.1).2
      have hsub : d.1.1.1 = d.1.2.1.1 := LinearMap.ext fun x ↦ by
        have hx := LinearMap.congr_fun h0 x
        have hx1 := LinearMap.congr_fun h1 x
        have hx2 := LinearMap.congr_fun h2 x
        simp only [LinearMap.domRestrict_apply, LinearMap.sub_apply, LinearMap.zero_apply]
          at hx hx1 hx2
        linarith
      exact hD_ne d.1 (mem_filter.mp d.2).1 (Subtype.ext hsub)
    · obtain ⟨d, hdD, hd_eq⟩ := hD_cov (fun ψ ↦ expK (rep ψ) t) (hgrouped_zero ht)
      let dAct : D_act := ⟨d, mem_filter.mpr ⟨hdD, t, ht, hd_eq⟩⟩
      refine ⟨(vec (tdFn dAct),
        V ⊓ LinearMap.ker (linK (rep d.1) - linK (rep d.2.1))),
        mem_image_of_mem _ (mem_univ dAct), ⟨hdiff_in_V (htd_mem dAct) ht, ?_⟩⟩
      change (linK (rep d.1) - linK (rep d.2.1)) (vec t - vec (tdFn dAct)) = 0
      rw [LinearMap.sub_apply, ← hexpK_lin (htd_mem dAct) ht (rep d.1),
        ← hexpK_lin (htd_mem dAct) ht (rep d.2.1)]
      have htd : expK (rep d.1) (tdFn dAct) - expK (rep d.2.1) (tdFn dAct) = d.2.2 := htd_eq dAct
      exact_mod_cast (by omega :
        (expK (rep d.1) t - expK (rep d.1) (tdFn dAct)) -
          (expK (rep d.2.1) t - expK (rep d.2.1) (tdFn dAct)) = 0)
  · push Not at hF_nz
    obtain ⟨t₁, ht₁, t₂, ht₂, hne12, hu_le⟩ := dickson_fin_nat hS_inf u
    have hfiber_t₁ (ψ : Ψ) :
        ∑ k ∈ univ.filter (fun k : KIdx ↦ (linK k).domRestrict V = ψ.1),
          coeffK k * b ^ (expK k t₁) = 0 := by
      have h0 : Fcoeff ψ * b ^ (expK (rep ψ) t₁) = 0 := by
        rw [congrFun hF_nz ψ, Pi.zero_apply, zero_mul]
      rw [← h0]; simp only [Fcoeff, Finset.sum_mul]
      refine sum_congr rfl fun k hk ↦ ?_
      have hexp_eq : expK k t₁ = (expK k t₀ - expK (rep ψ) t₀) + expK (rep ψ) t₁ := by
        have := hfiber_shift ht₁ ht₀ ψ (mem_filter.mp hk).2; omega
      rw [hexp_eq, zpow_add₀ hb0, mul_assoc]
    set M : ℕ := max
      (univ.sup fun i : κ ↦ (-(e i t₂ - e i t₁)).toNat)
      (univ.sup fun j : τ ↦ (-(g j t₂ - g j t₁)).toNat)
    have hM_e (i : κ) : 0 ≤ (M : ℤ) + (e i t₂ - e i t₁) := by
      have hsup : (-(e i t₂ - e i t₁)).toNat ≤ M :=
        (Finset.le_sup (f := fun k : κ ↦ (-(e k t₂ - e k t₁)).toNat) (mem_univ i)).trans
          (le_max_left _ _)
      omega
    have hM_g (j : τ) : 0 ≤ (M : ℤ) + (g j t₂ - g j t₁) := by
      have hsup : (-(g j t₂ - g j t₁)).toNat ≤ M :=
        (Finset.le_sup (f := fun k : τ ↦ (-(g k t₂ - g k t₁)).toNat) (mem_univ j)).trans
          (le_max_right _ _)
      omega
    have hM_qg (j : τ) : 0 ≤ (q : ℤ) * (M : ℤ) + (g j t₂ - g j t₁) := by
      have hqZ : (1 : ℤ) ≤ q := by exact_mod_cast hq
      have hMZ : (0 : ℤ) ≤ M := Int.natCast_nonneg M
      have hqM : (M : ℤ) ≤ (q : ℤ) * (M : ℤ) := by nlinarith
      linarith [hM_g j]
    let P : ℚ[X] := ∑ i : κ,
      Polynomial.C (c' i * b ^ (e i t₁)) * Polynomial.X ^ ((M : ℤ) + (e i t₂ - e i t₁)).toNat
    let degK : KIdx → ℕ := fun k ↦ ((q : ℤ) * (M : ℤ) + (expK k t₂ - expK k t₁)).toNat
    have hdegK_fiber (ψ : Ψ) {k : KIdx} (hk : (linK k).domRestrict V = ψ.1) :
        degK k = degK (rep ψ) := by
      have hsh := hfiber_shift ht₁ ht₂ ψ hk
      have heqZ : expK k t₂ - expK k t₁ = expK (rep ψ) t₂ - expK (rep ψ) t₁ := by omega
      simp only [degK, heqZ]
    have hsum_poly_zero :
        ∑ k : KIdx, Polynomial.C (coeffK k * b ^ (expK k t₁)) * Polynomial.X ^ (degK k) = 0 := by
      have hpart := (Finset.sum_fiberwise_of_maps_to (s := (univ : Finset KIdx)) (t := Ψ)
        (g := fun k : KIdx ↦ (linK k).domRestrict V)
        (fun k _ ↦ mem_image_of_mem _ (mem_univ k))
        (fun k ↦ Polynomial.C (coeffK k * b ^ (expK k t₁)) * Polynomial.X ^ (degK k))).symm
      rw [hpart, ← Finset.sum_coe_sort Ψ]
      refine Finset.sum_eq_zero fun ψ _ ↦ ?_
      have hconst : (∑ k ∈ univ.filter (fun k : KIdx ↦ (linK k).domRestrict V = ψ.1),
          Polynomial.C (coeffK k * b ^ (expK k t₁)) * Polynomial.X ^ (degK k)) =
          Polynomial.C (∑ k ∈ univ.filter (fun k : KIdx ↦ (linK k).domRestrict V = ψ.1),
            coeffK k * b ^ (expK k t₁)) * Polynomial.X ^ (degK (rep ψ)) := by
        rw [map_sum, Finset.sum_mul]
        exact sum_congr rfl fun k hk ↦ by rw [hdegK_fiber ψ (mem_filter.mp hk).2]
      rw [hconst, hfiber_t₁ ψ, C_0, zero_mul]
    have hP_pow : P ^ q =
        ∑ f : Fin q → κ, Polynomial.C (coeffK (Sum.inl f) * b ^ (expK (Sum.inl f) t₁)) *
          Polynomial.X ^ (degK (Sum.inl f)) := by
      rw [Fintype.sum_pow]
      refine sum_congr rfl fun f _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      have hC_prod : (∏ r : Fin q, Polynomial.C (c' (f r) * b ^ (e (f r) t₁))) =
          Polynomial.C (coeffK (Sum.inl f) * b ^ (expK (Sum.inl f) t₁)) := by
        dsimp only [coeffK, expK]
        rw [← map_prod (Polynomial.C : ℚ →+* ℚ[X]), Finset.prod_mul_distrib,
          prod_zpow_eq_zpow_sum hb0]
      have hX_prod :
          (∏ r : Fin q, (Polynomial.X : ℚ[X]) ^ ((M : ℤ) + (e (f r) t₂ - e (f r) t₁)).toNat) =
            Polynomial.X ^ (degK (Sum.inl f)) := by
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        have hsum_nn : (∑ r : Fin q, (((M : ℤ) + (e (f r) t₂ - e (f r) t₁)).toNat : ℤ)) =
            (q : ℤ) * (M : ℤ) + (expK (Sum.inl f) t₂ - expK (Sum.inl f) t₁) := by
          have h1 : ∀ r : Fin q,
              (((M : ℤ) + (e (f r) t₂ - e (f r) t₁)).toNat : ℤ) =
                (M : ℤ) + (e (f r) t₂ - e (f r) t₁) :=
            fun r ↦ Int.toNat_of_nonneg (hM_e (f r))
          simp only [h1, expK, sum_add_distrib, sum_sub_distrib, sum_const, card_fin,
            nsmul_eq_mul]
        have hnn_rhs : 0 ≤ (q : ℤ) * (M : ℤ) + (expK (Sum.inl f) t₂ - expK (Sum.inl f) t₁) := by
          rw [← hsum_nn]; positivity
        have hcast :
            ((∑ r : Fin q, ((M : ℤ) + (e (f r) t₂ - e (f r) t₁)).toNat : ℕ) : ℤ) =
              (degK (Sum.inl f) : ℤ) := by
          dsimp only [degK]
          rw [Nat.cast_sum, hsum_nn, Int.toNat_of_nonneg hnn_rhs]
        exact_mod_cast hcast
      rw [hC_prod, hX_prod]
    have hRHS_eq :
        (∑ j : τ, Polynomial.C (coeffK (Sum.inr j) * b ^ (expK (Sum.inr j) t₁)) *
          Polynomial.X ^ (degK (Sum.inr j))) =
        -(∑ j : τ, Polynomial.C (a j * b ^ (g j t₁)) *
          Polynomial.X ^ ((q : ℤ) * (M : ℤ) + (g j t₂ - g j t₁)).toNat) := by
      simp only [coeffK, expK, degK, neg_mul, map_neg, neg_mul, sum_neg_distrib]
    rw [Fintype.sum_sum_type, ← hP_pow, hRHS_eq] at hsum_poly_zero
    have hP_eq : P ^ q = ∑ j : τ, Polynomial.C (a j * b ^ (g j t₁)) *
        Polynomial.X ^ ((q : ℤ) * (M : ℤ) + (g j t₂ - g j t₁)).toNat :=
      eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsum_poly_zero)
    exact Or.inr ⟨t₁, ht₁, t₂, ht₂, hne12, hu_le, M, P, hM_qg, hP_eq⟩

/-- **Affine subspace descent or fiberwise polynomial power for `{p}`-unit exponential equations**:
specialization of `PaperLib.Rat.exists_finset_affine_descent_or_pow_poly_of_pow_sum_zpow_eq` to a
prime base `(p : ℕ)` (`[Fact p.Prime]`). -/
theorem exists_finset_affine_descent_or_pow_poly_of_pow_sum_prime_zpow_eq
    {α κ τ : Type*} [Fintype κ] [Fintype τ] {d m q : ℕ} (hq : 1 ≤ q)
    (p : ℕ) [hp : Fact p.Prime]
    (vec : α → Fin d → ℚ) (u : α → Fin m → ℕ)
    (p₀ : Fin d → ℚ) (V : Submodule ℚ (Fin d → ℚ))
    (c' : κ → ℚ) (L : κ → Module.Dual ℚ (Fin d → ℚ)) (e : κ → α → ℤ)
    (a : τ → ℚ) (M_lin : τ → Module.Dual ℚ (Fin d → ℚ)) (g : τ → α → ℤ)
    {S : Set α}
    (hS_aff : ∀ t ∈ S, vec t - p₀ ∈ V)
    (hS_lin_e : ∀ t₁ ∈ S, ∀ t₂ ∈ S, ∀ i : κ, ((e i t₂ - e i t₁ : ℤ) : ℚ) = L i (vec t₂ - vec t₁))
    (hS_lin_g : ∀ t₁ ∈ S, ∀ t₂ ∈ S, ∀ j : τ,
      ((g j t₂ - g j t₁ : ℤ) : ℚ) = M_lin j (vec t₂ - vec t₁))
    (hS_pow : ∀ t ∈ S, (∑ i : κ, c' i * (p : ℚ) ^ (e i t)) ^ q = ∑ j : τ, a j * (p : ℚ) ^ (g j t)) :
    (∃ (F₀ : Set α) (A : Finset ((Fin d → ℚ) × Submodule ℚ (Fin d → ℚ))),
      F₀.Finite ∧ (∀ pv ∈ A, Module.finrank ℚ pv.2 < Module.finrank ℚ V) ∧
      ∀ t ∈ S, t ∈ F₀ ∨ ∃ pv ∈ A, vec t - pv.1 ∈ pv.2) ∨
    (∃ t₁ ∈ S, ∃ t₂ ∈ S, t₁ ≠ t₂ ∧ (∀ r : Fin m, u t₁ r ≤ u t₂ r) ∧
      ∃ (M : ℕ) (P : ℚ[X]),
        (∀ j : τ, 0 ≤ (q : ℤ) * (M : ℤ) + (g j t₂ - g j t₁)) ∧
        P ^ q = ∑ j : τ, Polynomial.C (a j * (p : ℚ) ^ (g j t₁)) *
          Polynomial.X ^ ((q : ℤ) * (M : ℤ) + (g j t₂ - g j t₁)).toNat) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
  exact exists_finset_affine_descent_or_pow_poly_of_pow_sum_zpow_eq hq
    hp0 (by linarith) (by linarith) vec u p₀ V c' L e a M_lin g hS_aff hS_lin_e hS_lin_g hS_pow

end Rat

end PaperLib
