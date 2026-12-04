/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity.GreenFourierSeries
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.KudlaRapoportDegree

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Holomorphic and Arithmetic Kudla–Rapoport Degree Generating Series

This module assembles the finite Kudla–Rapoport special-cycle degrees (`KudlaRapoportDegree`) with
the real-analytic archimedean Kudla Green Fourier series (`GreenFourierSeries`) and the twisted
Möbius deconvolution bridge (`BhkryDivisorBridge`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unconditional polynomial growth bounds on finite Kudla–Rapoport degrees**: Proves the sharp
   local bound `krInertMult p k ≤ 4 * p ^ k` (`p ≥ 2`), deduces the global bounds
   `0 ≤ krSplitFiniteDegree m ≤ 2 * m`, `0 ≤ krInertFiniteDegree m ≤ 4 * m * log m ≤ 4 * m ^ 2`,
   and proves a general polynomial transfer lemma from `|localMult p k| ≤ C * (p ^ k) ^ r` to
   `|krFiniteDegree localMult m| ≤ C * m ^ (r + 1)` (`m ≥ 1`).
2. **Holomorphic and full arithmetic Kudla–Rapoport generating series**: Defines
   `krHolGeneratingSeries localMult τ = qSeriesHol (fun m ↦ (krFiniteDegree localMult m : ℂ)) τ`
   and `krArithGeneratingSeries localMult archGreenCoeff τ = krHolGeneratingSeries localMult τ +
   kudlaGreenFourierSeries (fun m ↦ (archGreenCoeff m : ℂ)) τ`. Proves `1`-periodicity,
   holomorphicity (`MDiff`), boundedness and vanishing at `i∞`, and exact `q`-expansion
   coefficients for `krHolGeneratingSeries`, together with continuity, `1`-periodicity,
   `IsZeroAtImInfty`, exact positive horizontal Fourier mode formulas, `O(exp (-(2π m y)) / y)`
   convergence to `(krFiniteDegree localMult m : ℂ)`, and strict non-holomorphicity (`¬ MDiff`)
   for `krArithGeneratingSeries`.
3. **Prime-valuation and Möbius-deconvolution bridge to `BhkryDivisorBridge`**: Proves for every
   prime `p` that `krSplitFiniteDegree p = 2 * Λ(p)` and `krInertFiniteDegree p = (p + 2) * Λ(p)`,
   matches both raw and Möbius-deconvolved values on primes against
   `mobiusCycleDeconv (1 : ℕ →* ℂ) (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) p`, and
   recovers these deconvolved Eisenstein-derivative values as the `y → ∞` limits of the horizontal
   Fourier modes of `krArithGeneratingSeries`.
4. **Closed `0`-binder non-vacuity and non-holomorphicity realizations**: Supplies concrete
   `0`-binder theorems for both inert (`krInertMult`) and split (`krSplitMult`) arithmetic
   generating series with unit archimedean coefficients `archGreenCoeff := fun _ ↦ 1`, proving
   continuity, `1`-periodicity, vanishing at `i∞`, strict `¬ MDiff`, exact limiting horizontal
   Fourier values at `m = 1, 2, 3, 5, 6`, and strict positivity of the archimedean horizontal
   Fourier remainder at every `m ≥ 1` and `y > 0`.

## Main definitions

* `krHolGeneratingSeries`: holomorphic `1`-periodic `q`-series of finite Kudla–Rapoport degrees.
* `krArithGeneratingSeries`: full non-holomorphic arithmetic Kudla–Rapoport generating series
  combining `krHolGeneratingSeries` with the real-analytic Kudla Green Fourier series.

## Main results

* `krInertMult_le_four_mul_pow`, `abs_krFiniteDegree_le_of_localMult_bound`,
  `krSplitFiniteDegree_nonneg`, `abs_krSplitFiniteDegree_le`, `krInertFiniteDegree_nonneg`,
  `krInertFiniteDegree_le_four_mul_mul_log`, `abs_krInertFiniteDegree_le`: unconditional polynomial
  growth bounds for general, split, and inert finite Kudla–Rapoport degrees.
* `krHolGeneratingSeries_periodic`, `krHolGeneratingSeries_vadd_int`,
  `mdiff_krHolGeneratingSeries`, `isBoundedAtImInfty_krHolGeneratingSeries`,
  `isZeroAtImInfty_krHolGeneratingSeries`, `qExpansion_coeff_krHolGeneratingSeries`: analytic
  properties and exact `q`-expansion of `krHolGeneratingSeries`.
* `krArithGeneratingSeries_periodic`, `krArithGeneratingSeries_vadd_int`,
  `continuous_krArithGeneratingSeries`, `isZeroAtImInfty_krArithGeneratingSeries`,
  `horizFourierCoeff_krArithGeneratingSeries`,
  `norm_horizFourierCoeff_krArithGeneratingSeries_sub_le`,
  `isBigO_horizFourierCoeff_krArithGeneratingSeries_sub`,
  `tendsto_horizFourierCoeff_krArithGeneratingSeries`, `not_mdiff_krArithGeneratingSeries`:
  continuity, exact horizontal Fourier modes, exponential convergence, and strict
  non-holomorphicity of `krArithGeneratingSeries`.
* `krSplitFiniteDegree_prime_eq_two_mul_vonMangoldt`,
  `krInertFiniteDegree_prime_eq_mul_vonMangoldt`,
  `krSplitFiniteDegree_prime_eq_two_mul_mobiusDeconv`,
  `krInertFiniteDegree_prime_eq_mul_mobiusDeconv`, `mobiusCycleDeconv_krFiniteDegree_prime`,
  `mobiusCycleDeconv_krSplit_and_krInert_prime`,
  `tendsto_horizFourierCoeff_krSplit_prime_deconv`,
  `tendsto_horizFourierCoeff_krInert_prime_deconv`: prime-valuation and Möbius-deconvolution bridge
  to `BhkryDivisorBridge`.
* `krInertArithGeneratingSeries_realization`, `krSplitArithGeneratingSeries_realization`: closed
  `0`-binder non-vacuity and non-holomorphicity realizations for both inert and split models.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

Kudla-Rapoport, arithmetic degree, generating series, modular form, non-holomorphic,
Möbius deconvolution, Shimura variety
-/

public noncomputable section

open Asymptotics Filter Finset UpperHalfPlane
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open scoped ArithmeticFunction.Moebius Manifold Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity

/-! ### 1. Polynomial Growth Bounds for Finite Kudla–Rapoport Degrees -/

section PolynomialGrowthBounds

private lemma krFiniteDegree_eq (localMult : ℕ → ℕ → ℝ) (m : ℕ) :
    krFiniteDegree localMult m =
      ∑ p ∈ m.primeFactors, Real.log (p : ℝ) * localMult p (m.factorization p) :=
  rfl

private lemma krSplitFiniteDegree_eq (m : ℕ) :
    krSplitFiniteDegree m = krFiniteDegree (fun _ k ↦ (krSplitMult k : ℝ)) m :=
  rfl

private lemma krInertFiniteDegree_eq (m : ℕ) :
    krInertFiniteDegree m = krFiniteDegree (fun p k ↦ (krInertMult p k : ℝ)) m :=
  rfl

private lemma krSplitMult_eq (k : ℕ) : krSplitMult k = k + 1 :=
  rfl

/-- Sharp elementary local upper bound `krInertMult p k ≤ 4 * p ^ k` for all `p ≥ 2` and `k : ℕ`. -/
theorem krInertMult_le_four_mul_pow {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    krInertMult p k ≤ 4 * p ^ k := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hid := sub_one_sq_mul_krInertMult p k
  have hden_pos : (0 : ℤ) < ((p : ℤ) - 1) ^ 2 := by nlinarith [hpz]
  have hquad : (p : ℤ) ^ 2 ≤ 4 * ((p : ℤ) - 1) ^ 2 := by
    have hdiff : 4 * ((p : ℤ) - 1) ^ 2 - (p : ℤ) ^ 2 = (3 * (p : ℤ) - 2) * ((p : ℤ) - 2) := by
      ring
    have hnn : 0 ≤ (3 * (p : ℤ) - 2) * ((p : ℤ) - 2) := by nlinarith [hpz]
    linarith [hdiff, hnn]
  have hlin : (0 : ℤ) ≤ ((k : ℤ) + 2) * (p : ℤ) - ((k : ℤ) + 1) := by nlinarith [hpz]
  have hpow_le : (p : ℤ) ^ (k + 2) ≤ ((p : ℤ) - 1) ^ 2 * (4 * (p : ℤ) ^ k) := by
    have hsplit : (p : ℤ) ^ (k + 2) = (p : ℤ) ^ 2 * (p : ℤ) ^ k := by
      rw [pow_add]
      ring
    have hpk_nn : (0 : ℤ) ≤ (p : ℤ) ^ k := by positivity
    calc
      (p : ℤ) ^ (k + 2) = (p : ℤ) ^ 2 * (p : ℤ) ^ k := hsplit
      _ ≤ (4 * ((p : ℤ) - 1) ^ 2) * (p : ℤ) ^ k := mul_le_mul_of_nonneg_right hquad hpk_nn
      _ = ((p : ℤ) - 1) ^ 2 * (4 * (p : ℤ) ^ k) := by ring
  have hprod : ((p : ℤ) - 1) ^ 2 * (krInertMult p k : ℤ) ≤
      ((p : ℤ) - 1) ^ 2 * (4 * (p : ℤ) ^ k) := by
    linarith [hid, hlin, hpow_le]
  have hle_int : (krInertMult p k : ℤ) ≤ 4 * (p : ℤ) ^ k :=
    le_of_mul_le_mul_left hprod hden_pos
  exact_mod_cast hle_int

private lemma abs_krFiniteDegree_le_mul_log_of_localMult_bound {localMult : ℕ → ℕ → ℝ}
    {C : ℝ} {r : ℕ}
    (hlocal : ∀ p k : ℕ, p.Prime → 1 ≤ k → |localMult p k| ≤ C * ((p ^ k : ℕ) : ℝ) ^ r)
    {m : ℕ} (hm : 1 ≤ m) :
    |krFiniteDegree localMult m| ≤ C * (m : ℝ) ^ r * Real.log (m : ℝ) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hC_nn : 0 ≤ C := by
    have h2 := hlocal 2 1 Nat.prime_two le_rfl
    have hpow_pos : (0 : ℝ) < (((2 ^ 1 : ℕ) : ℝ) ^ r) := by positivity
    exact nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) h2) hpow_pos
  rw [krFiniteDegree_eq]
  calc
    |∑ p ∈ m.primeFactors, Real.log (p : ℝ) * localMult p (m.factorization p)|
        ≤ ∑ p ∈ m.primeFactors, |Real.log (p : ℝ) * localMult p (m.factorization p)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ m.primeFactors,
          (Real.log (p : ℝ) * (m.factorization p : ℝ)) * (C * (m : ℝ) ^ r) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
          have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
          have hfac_pos : 1 ≤ m.factorization p := by
            have hsupp : p ∈ m.factorization.support := by rwa [Nat.support_factorization]
            exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
          have hfac_ge1 : (1 : ℝ) ≤ (m.factorization p : ℝ) := by exact_mod_cast hfac_pos
          have hpk_le_m : ((p ^ m.factorization p : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
          have hloc_le : |localMult p (m.factorization p)| ≤ C * (m : ℝ) ^ r := by
            refine (hlocal p (m.factorization p) hp_prime hfac_pos).trans ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hpk_le_m r) hC_nn
          have hlog_le : Real.log (p : ℝ) ≤ Real.log (p : ℝ) * (m.factorization p : ℝ) :=
            le_mul_of_one_le_right hlog_nn hfac_ge1
          rw [abs_mul, abs_of_nonneg hlog_nn]
          exact mul_le_mul hlog_le hloc_le (abs_nonneg _) (mul_nonneg hlog_nn (by positivity))
    _ = (∑ p ∈ m.primeFactors, Real.log (p : ℝ) * (m.factorization p : ℝ)) * (C * (m : ℝ) ^ r) := by
          rw [← Finset.sum_mul]
    _ = krFiniteDegree (fun _ k ↦ (k : ℝ)) m * (C * (m : ℝ) ^ r) := rfl
    _ = Real.log (m : ℝ) * (C * (m : ℝ) ^ r) := by rw [krFiniteDegree_valuation_eq_log hm0]
    _ = C * (m : ℝ) ^ r * Real.log (m : ℝ) := by ring

/-- General polynomial growth transfer for `krFiniteDegree`: if `|localMult p k| ≤ C * (p ^ k) ^ r`
for all primes `p` and valuations `k ≥ 1`, then `|krFiniteDegree localMult m| ≤ C * m ^ (r + 1)`
for every `m ≥ 1`. -/
theorem abs_krFiniteDegree_le_of_localMult_bound {localMult : ℕ → ℕ → ℝ} {C : ℝ} {r : ℕ}
    (hlocal : ∀ p k : ℕ, p.Prime → 1 ≤ k → |localMult p k| ≤ C * ((p ^ k : ℕ) : ℝ) ^ r)
    {m : ℕ} (hm : 1 ≤ m) :
    |krFiniteDegree localMult m| ≤ C * (m : ℝ) ^ (r + 1) := by
  have hC_nn : 0 ≤ C := by
    have h2 := hlocal 2 1 Nat.prime_two le_rfl
    have hpow_pos : (0 : ℝ) < (((2 ^ 1 : ℕ) : ℝ) ^ r) := by positivity
    exact nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) h2) hpow_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hm_pos]
  calc
    |krFiniteDegree localMult m|
        ≤ C * (m : ℝ) ^ r * Real.log (m : ℝ) :=
          abs_krFiniteDegree_le_mul_log_of_localMult_bound hlocal hm
    _ ≤ C * (m : ℝ) ^ r * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hC_nn (by positivity))
    _ = C * (m : ℝ) ^ (r + 1) := by rw [pow_succ]; ring

/-- Universal non-negativity `0 ≤ krSplitFiniteDegree m` for all `m : ℕ`. -/
theorem krSplitFiniteDegree_nonneg (m : ℕ) : 0 ≤ krSplitFiniteDegree m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [krSplitFiniteDegree_eq, krFiniteDegree_zero]
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    exact (Real.log_nonneg hm1).trans (log_le_krSplitFiniteDegree hm0)

/-- Unconditional linear upper bound `|krSplitFiniteDegree m| ≤ 2 * m` for every `m ≥ 1`. -/
theorem abs_krSplitFiniteDegree_le {m : ℕ} (hm : 1 ≤ m) :
    |krSplitFiniteDegree m| ≤ 2 * (m : ℝ) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [abs_of_nonneg (krSplitFiniteDegree_nonneg m)]
  have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hm_pos]
  linarith [krSplitFiniteDegree_le_two_mul_log hm0]

/-- Universal non-negativity `0 ≤ krInertFiniteDegree m` for all `m : ℕ`. -/
theorem krInertFiniteDegree_nonneg (m : ℕ) : 0 ≤ krInertFiniteDegree m :=
  (krSplitFiniteDegree_nonneg m).trans (krSplitFiniteDegree_le_krInertFiniteDegree m)

/-- Sharp `O(m log m)` upper bound `krInertFiniteDegree m ≤ 4 * m * log m` for every `m ≥ 1`. -/
theorem krInertFiniteDegree_le_four_mul_mul_log {m : ℕ} (hm : 1 ≤ m) :
    krInertFiniteDegree m ≤ 4 * (m : ℝ) * Real.log (m : ℝ) := by
  have hlocal :
      ∀ p k : ℕ, p.Prime → 1 ≤ k →
        |(krInertMult p k : ℝ)| ≤ 4 * ((p ^ k : ℕ) : ℝ) ^ 1 := fun p k hp _ ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg _), pow_one]
    exact_mod_cast krInertMult_le_four_mul_pow hp.two_le k
  have h := abs_krFiniteDegree_le_mul_log_of_localMult_bound hlocal hm
  rw [← krInertFiniteDegree_eq, abs_of_nonneg (krInertFiniteDegree_nonneg m), pow_one] at h
  exact h

/-- Unconditional quadratic polynomial bound `|krInertFiniteDegree m| ≤ 4 * m ^ 2` for `m ≥ 1`. -/
theorem abs_krInertFiniteDegree_le {m : ℕ} (hm : 1 ≤ m) :
    |krInertFiniteDegree m| ≤ 4 * (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hm_pos]
  rw [abs_of_nonneg (krInertFiniteDegree_nonneg m)]
  calc
    krInertFiniteDegree m ≤ 4 * (m : ℝ) * Real.log (m : ℝ) :=
      krInertFiniteDegree_le_four_mul_mul_log hm
    _ ≤ 4 * (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 4 * (m : ℝ) ^ 2 := by ring

end PolynomialGrowthBounds

/-! ### 2. Holomorphic and Arithmetic Kudla–Rapoport Generating Series -/

section GeneratingSeries

/-- Holomorphic `1`-periodic `q`-series of finite Kudla–Rapoport degrees:
`∑_{m ≥ 0} krFiniteDegree localMult m * q^m`. -/
@[expose]
def krHolGeneratingSeries (localMult : ℕ → ℕ → ℝ) (τ : ℍ) : ℂ :=
  qSeriesHol (fun m ↦ (krFiniteDegree localMult m : ℂ)) τ

/-- Full non-holomorphic arithmetic Kudla–Rapoport generating series combining the finite-degree
holomorphic `q`-series with the real-analytic archimedean Kudla Green Fourier series. -/
@[expose]
def krArithGeneratingSeries (localMult : ℕ → ℕ → ℝ) (archGreenCoeff : ℕ → ℝ) (τ : ℍ) : ℂ :=
  krHolGeneratingSeries localMult τ +
    kudlaGreenFourierSeries (fun m ↦ (archGreenCoeff m : ℂ)) τ

private lemma qSeriesHol_eq (a : ℕ → ℂ) (τ : ℍ) :
    qSeriesHol a τ = ∑' m : ℕ, a m * Function.Periodic.qParam 1 τ ^ m :=
  rfl

private lemma isBigO_of_poly_bound {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    a =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ r)) :=
  Asymptotics.isBigO_iff.mpr ⟨max C 0, eventually_atTop.mpr ⟨1, fun m hm ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (ha m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩⟩

private lemma hasSum_qSeriesHol {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ a m • Function.Periodic.qParam 1 τ ^ m) (qSeriesHol a τ) := by
  rw [qSeriesHol_eq]
  exact (((summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 r one_pos
    (isBigO_of_poly_bound ha)).summable τ.2).congr fun m ↦ by
      simp [iteratedDerivWithin_zero, Function.Periodic.qParam, smul_eq_mul]).hasSum

private lemma periodic_qSeriesHol (a : ℕ → ℂ) :
    Function.Periodic (qSeriesHol a ∘ UpperHalfPlane.ofComplex) 1 := fun z ↦ by
  change qSeriesHol a (ofComplex (z + 1)) = qSeriesHol a (ofComplex z)
  by_cases hz : 0 < z.im
  · simp only [qSeriesHol_eq, ofComplex_apply_of_im_pos hz,
      ofComplex_apply_of_im_pos (show 0 < (z + 1).im by simpa using hz)]
    exact tsum_congr fun m ↦ by
      rw [show Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z by
        simp [Function.Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]]
  · rw [ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (show (z + 1).im ≤ 0 by simpa using not_lt.mp hz)]

private lemma mdiff_qSeriesHol {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) : MDiff (qSeriesHol a) := by
  rw [mdifferentiable_iff]
  refine ((summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 r one_pos
    (isBigO_of_poly_bound ha)).differentiableOn isOpen_upperHalfPlaneSet fun m _ _ ↦ by
      rw [show (a m • iteratedDerivWithin 0 (fun s ↦
        Complex.exp (2 * Real.pi * Complex.I * s / (1 : ℝ)) ^ m) upperHalfPlaneSet) =
        fun w : ℂ ↦ a m * Complex.exp (2 * Real.pi * Complex.I * w) ^ m from
        funext fun w ↦ by simp [iteratedDerivWithin_zero, smul_eq_mul]]
      fun_prop).congr fun z hz ↦ ?_
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, qSeriesHol_eq]
  exact tsum_congr fun m ↦ by simp [iteratedDerivWithin_zero, Function.Periodic.qParam, smul_eq_mul]

private lemma qExpansion_coeff_qSeriesHol {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (qSeriesHol a)).coeff m = a m := by
  have hbdd := isBoundedAtImInfty_of_hasSum_qExpansion one_pos (hasSum_qSeriesHol ha)
  have han := analyticAt_cuspFunction_zero one_pos (periodic_qSeriesHol a) (mdiff_qSeriesHol ha)
    hbdd
  have h1 := (hasFPowerSeriesOnBall_cuspFunction one_pos han
    (hasSum_qSeriesHol ha)).hasFPowerSeriesAt
  have h2 := (hasFPowerSeriesOnBall_cuspFunction one_pos han
    (hasSum_qExpansion one_pos (periodic_qSeriesHol a)
      (mdiff_qSeriesHol ha) hbdd)).hasFPowerSeriesAt
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p ↦ FormalMultilinearSeries.coeff p m) (h2.eq_formalMultilinearSeries h1)

private lemma real_poly_to_complex {b : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (hb : ∀ m ≥ 1, |b m| ≤ C * (m : ℝ) ^ r) :
    ∀ m ≥ 1, ‖(b m : ℂ)‖ ≤ C * (m : ℝ) ^ r := fun m hm ↦ by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hb m hm

/-- `1`-periodicity of `krHolGeneratingSeries localMult` via `UpperHalfPlane.ofComplex`. -/
theorem krHolGeneratingSeries_periodic (localMult : ℕ → ℕ → ℝ) :
    Function.Periodic (krHolGeneratingSeries localMult ∘ UpperHalfPlane.ofComplex) 1 :=
  periodic_qSeriesHol _

/-- Exact integer shift invariance `krHolGeneratingSeries localMult ((n : ℝ) +ᵥ τ) = ...`. -/
theorem krHolGeneratingSeries_vadd_int (localMult : ℕ → ℕ → ℝ) (n : ℤ) (τ : ℍ) :
    krHolGeneratingSeries localMult ((n : ℝ) +ᵥ τ) = krHolGeneratingSeries localMult τ := by
  have hper := (krHolGeneratingSeries_periodic localMult).int_mul n (τ : ℂ)
  have h1 : UpperHalfPlane.ofComplex ((τ : ℂ) + (n : ℂ)) = (n : ℝ) +ᵥ τ :=
    UpperHalfPlane.ext <| by
      rw [ofComplex_apply_of_im_pos (by simpa using τ.im_pos), UpperHalfPlane.coe_vadd]
      push_cast
      ring
  simp only [Function.comp_apply, mul_one, ofComplex_apply_of_im_pos τ.im_pos, h1] at hper
  exact hper

/-- Holomorphicity (`MDiff`) of `krHolGeneratingSeries localMult` on `ℍ` for any polynomially
bounded finite Kudla–Rapoport degree sequence. -/
theorem mdiff_krHolGeneratingSeries {localMult : ℕ → ℕ → ℝ} {C : ℝ} {r : ℕ}
    (hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C * (m : ℝ) ^ r) :
    MDiff (krHolGeneratingSeries localMult) :=
  mdiff_qSeriesHol (real_poly_to_complex hdeg)

/-- Boundedness at `i∞` of `krHolGeneratingSeries localMult`. -/
theorem isBoundedAtImInfty_krHolGeneratingSeries {localMult : ℕ → ℕ → ℝ} {C : ℝ} {r : ℕ}
    (hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C * (m : ℝ) ^ r) :
    IsBoundedAtImInfty (krHolGeneratingSeries localMult) :=
  isBoundedAtImInfty_of_hasSum_qExpansion one_pos (hasSum_qSeriesHol (real_poly_to_complex hdeg))

/-- Exact `m`-th `q`-expansion coefficient of `krHolGeneratingSeries localMult`. -/
theorem qExpansion_coeff_krHolGeneratingSeries {localMult : ℕ → ℕ → ℝ} {C : ℝ} {r : ℕ}
    (hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C * (m : ℝ) ^ r) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (krHolGeneratingSeries localMult)).coeff m =
      (krFiniteDegree localMult m : ℂ) :=
  qExpansion_coeff_qSeriesHol (real_poly_to_complex hdeg) m

/-- Vanishing at `i∞` (`IsZeroAtImInfty`) of `krHolGeneratingSeries localMult` (since
`krFiniteDegree localMult 0 = 0`). -/
theorem isZeroAtImInfty_krHolGeneratingSeries {localMult : ℕ → ℕ → ℝ} {C : ℝ} {r : ℕ}
    (hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C * (m : ℝ) ^ r) :
    IsZeroAtImInfty (krHolGeneratingSeries localMult) := by
  have htend := tendsto_atImInfty_of_hasSum_qExpansion one_pos
    (hasSum_qSeriesHol (real_poly_to_complex hdeg))
  change Tendsto (qSeriesHol fun m ↦ (krFiniteDegree localMult m : ℂ)) atImInfty (𝓝 0)
  simpa only [krFiniteDegree_zero, Complex.ofReal_zero] using htend

/-- Exact `1`-periodicity of `krArithGeneratingSeries` via `UpperHalfPlane.ofComplex`. -/
theorem krArithGeneratingSeries_periodic (localMult : ℕ → ℕ → ℝ) (archGreenCoeff : ℕ → ℝ) :
    Function.Periodic
      (krArithGeneratingSeries localMult archGreenCoeff ∘ UpperHalfPlane.ofComplex) 1 := fun z ↦
  congrArg₂ (· + ·) (krHolGeneratingSeries_periodic localMult z)
    (kudlaGreenFourierSeries_periodic (fun m ↦ (archGreenCoeff m : ℂ)) z)

/-- Exact integer horizontal shift invariance of `krArithGeneratingSeries`. -/
theorem krArithGeneratingSeries_vadd_int (localMult : ℕ → ℕ → ℝ) (archGreenCoeff : ℕ → ℝ)
    (n : ℤ) (τ : ℍ) :
    krArithGeneratingSeries localMult archGreenCoeff ((n : ℝ) +ᵥ τ) =
      krArithGeneratingSeries localMult archGreenCoeff τ := by
  unfold krArithGeneratingSeries
  rw [krHolGeneratingSeries_vadd_int, kudlaGreenFourierSeries_vadd_int]

/-- Continuity of `krArithGeneratingSeries` on `ℍ`. -/
theorem continuous_krArithGeneratingSeries {localMult : ℕ → ℕ → ℝ} {archGreenCoeff : ℕ → ℝ}
    {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C₁ * (m : ℝ) ^ r₁)
    (harch : ∀ m ≥ 1, |archGreenCoeff m| ≤ C₂ * (m : ℝ) ^ r₂) :
    Continuous (krArithGeneratingSeries localMult archGreenCoeff) :=
  (mdiff_krHolGeneratingSeries hdeg).continuous.add
    (continuous_kudlaGreenFourierSeries (real_poly_to_complex harch))

/-- Vanishing at `i∞` (`IsZeroAtImInfty`) of `krArithGeneratingSeries`. -/
theorem isZeroAtImInfty_krArithGeneratingSeries {localMult : ℕ → ℕ → ℝ} {archGreenCoeff : ℕ → ℝ}
    {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C₁ * (m : ℝ) ^ r₁)
    (harch : ∀ m ≥ 1, |archGreenCoeff m| ≤ C₂ * (m : ℝ) ^ r₂) :
    IsZeroAtImInfty (krArithGeneratingSeries localMult archGreenCoeff) := by
  have ht := tendsto_atImInfty_add_kudlaGreenFourierSeries
    (krHolGeneratingSeries_periodic localMult) (mdiff_krHolGeneratingSeries hdeg)
    (isBoundedAtImInfty_krHolGeneratingSeries hdeg) (real_poly_to_complex harch)
  rw [qExpansion_coeff_krHolGeneratingSeries hdeg 0, krFiniteDegree_zero, Complex.ofReal_zero] at ht
  exact ht

/-- **Exact Horizontal Fourier Coefficient Formula for `krArithGeneratingSeries`**: for every
`m ≥ 1` and `y > 0`, the `m`-th horizontal Fourier mode equals the finite Kudla–Rapoport degree
plus the exact archimedean exponential-integral contribution. -/
theorem horizFourierCoeff_krArithGeneratingSeries {localMult : ℕ → ℕ → ℝ} {archGreenCoeff : ℕ → ℝ}
    {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C₁ * (m : ℝ) ^ r₁)
    (harch : ∀ m ≥ 1, |archGreenCoeff m| ≤ C₂ * (m : ℝ) ^ r₂)
    {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    horizFourierCoeff 1 (krArithGeneratingSeries localMult archGreenCoeff) m y =
      (krFiniteDegree localMult m : ℂ) +
        (archGreenCoeff m : ℂ) * ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
          expIntegralOne (4 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ) := by
  have h := horizFourierCoeff_add_kudlaGreenFourierSeries
    (krHolGeneratingSeries_periodic localMult) (mdiff_krHolGeneratingSeries hdeg)
    (isBoundedAtImInfty_krHolGeneratingSeries hdeg) (real_poly_to_complex harch) hm hy
  rw [qExpansion_coeff_krHolGeneratingSeries hdeg m] at h
  exact h

/-- Explicit `O(exp (-(2π m y)) / y)` remainder bound on the `m`-th horizontal Fourier mode of
`krArithGeneratingSeries` at height `y > 0`. -/
theorem norm_horizFourierCoeff_krArithGeneratingSeries_sub_le {localMult : ℕ → ℕ → ℝ}
    {archGreenCoeff : ℕ → ℝ} {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C₁ * (m : ℝ) ^ r₁)
    (harch : ∀ m ≥ 1, |archGreenCoeff m| ≤ C₂ * (m : ℝ) ^ r₂)
    {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    ‖horizFourierCoeff 1 (krArithGeneratingSeries localMult archGreenCoeff) m y -
        (krFiniteDegree localMult m : ℂ)‖ ≤
      |archGreenCoeff m| * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y) := by
  have h := norm_horizFourierCoeff_add_kudlaGreenFourierSeries_sub_le
    (krHolGeneratingSeries_periodic localMult) (mdiff_krHolGeneratingSeries hdeg)
    (isBoundedAtImInfty_krHolGeneratingSeries hdeg) (real_poly_to_complex harch) hm hy
  rw [qExpansion_coeff_krHolGeneratingSeries hdeg m, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- Asymptotic `O(exp (-(2π m y)) / y)` convergence rate of `horizFourierCoeff 1` of
`krArithGeneratingSeries` to `(krFiniteDegree localMult m : ℂ)`. -/
theorem isBigO_horizFourierCoeff_krArithGeneratingSeries_sub {localMult : ℕ → ℕ → ℝ}
    {archGreenCoeff : ℕ → ℝ} {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C₁ * (m : ℝ) ^ r₁)
    (harch : ∀ m ≥ 1, |archGreenCoeff m| ≤ C₂ * (m : ℝ) ^ r₂)
    {m : ℕ} (hm : 1 ≤ m) :
    (fun y : ℝ ↦
        horizFourierCoeff 1 (krArithGeneratingSeries localMult archGreenCoeff) m y -
          (krFiniteDegree localMult m : ℂ)) =O[atTop]
      (fun y : ℝ ↦ Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / y) := by
  have h := isBigO_horizFourierCoeff_add_kudlaGreenFourierSeries_sub
    (krHolGeneratingSeries_periodic localMult) (mdiff_krHolGeneratingSeries hdeg)
    (isBoundedAtImInfty_krHolGeneratingSeries hdeg) (real_poly_to_complex harch) hm
  rw [qExpansion_coeff_krHolGeneratingSeries hdeg m] at h
  exact h

/-- Convergence of the `m`-th horizontal Fourier mode of `krArithGeneratingSeries` to
`(krFiniteDegree localMult m : ℂ)` as `y → ∞`. -/
theorem tendsto_horizFourierCoeff_krArithGeneratingSeries {localMult : ℕ → ℕ → ℝ}
    {archGreenCoeff : ℕ → ℝ} {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C₁ * (m : ℝ) ^ r₁)
    (harch : ∀ m ≥ 1, |archGreenCoeff m| ≤ C₂ * (m : ℝ) ^ r₂)
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun y : ℝ ↦
        horizFourierCoeff 1 (krArithGeneratingSeries localMult archGreenCoeff) m y)
      atTop (𝓝 (krFiniteDegree localMult m : ℂ)) := by
  have h := tendsto_horizFourierCoeff_add_kudlaGreenFourierSeries
    (krHolGeneratingSeries_periodic localMult) (mdiff_krHolGeneratingSeries hdeg)
    (isBoundedAtImInfty_krHolGeneratingSeries hdeg) (real_poly_to_complex harch) hm
  rw [qExpansion_coeff_krHolGeneratingSeries hdeg m] at h
  exact h

/-- **Strict Non-Holomorphicity of `krArithGeneratingSeries`**: whenever any positive-index
archimedean Green coefficient `archGreenCoeff m` (`m ≥ 1`) is nonzero,
`krArithGeneratingSeries localMult archGreenCoeff` is strictly non-holomorphic (`¬ MDiff`). -/
theorem not_mdiff_krArithGeneratingSeries {localMult : ℕ → ℕ → ℝ} {archGreenCoeff : ℕ → ℝ}
    {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C₁ * (m : ℝ) ^ r₁)
    (harch : ∀ m ≥ 1, |archGreenCoeff m| ≤ C₂ * (m : ℝ) ^ r₂)
    (hne : ∃ m ≥ 1, archGreenCoeff m ≠ 0) :
    ¬ MDiff (krArithGeneratingSeries localMult archGreenCoeff) := by
  obtain ⟨m, hm, hcm⟩ := hne
  exact not_mdiff_add_kudlaGreenFourierSeries (mdiff_krHolGeneratingSeries hdeg)
    (real_poly_to_complex harch) ⟨m, hm, Complex.ofReal_ne_zero.mpr hcm⟩

end GeneratingSeries

/-! ### 3. Prime-Valuation and Möbius-Deconvolution Bridge to `BhkryDivisorBridge` -/

section PrimeDeconvolutionBridge

/-- Exact prime evaluation `krSplitFiniteDegree p = 2 * Λ(p)` for every prime `p`. -/
theorem krSplitFiniteDegree_prime_eq_two_mul_vonMangoldt {p : ℕ} (hp : p.Prime) :
    krSplitFiniteDegree p = 2 * ArithmeticFunction.vonMangoldt p := by
  rw [krSplitFiniteDegree_eq, krFiniteDegree_prime _ hp, krSplitMult_eq,
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  norm_num
  ring

/-- Exact prime evaluation `krInertFiniteDegree p = (p + 2) * Λ(p)` for every prime `p`. -/
theorem krInertFiniteDegree_prime_eq_mul_vonMangoldt {p : ℕ} (hp : p.Prime) :
    krInertFiniteDegree p = ((p : ℝ) + 2) * ArithmeticFunction.vonMangoldt p := by
  rw [krInertFiniteDegree_eq, krFiniteDegree_prime _ hp, krInertMult_one,
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  push_cast
  ring

/-- Exact prime comparison of `krSplitFiniteDegree` against Möbius-deconvolved Eisenstein
logarithmic-derivative coefficients `eisensteinLogDerivSeriesCoeff 1 0 1 0`. -/
theorem krSplitFiniteDegree_prime_eq_two_mul_mobiusDeconv {p : ℕ} (hp : p.Prime) :
    (krSplitFiniteDegree p : ℂ) =
      2 * mobiusCycleDeconv (1 : ℕ →* ℂ) (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) p := by
  rw [mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 hp.pos,
    krSplitFiniteDegree_prime_eq_two_mul_vonMangoldt hp]
  simp

/-- Exact prime comparison of `krInertFiniteDegree` against Möbius-deconvolved Eisenstein
logarithmic-derivative coefficients `eisensteinLogDerivSeriesCoeff 1 0 1 0`. -/
theorem krInertFiniteDegree_prime_eq_mul_mobiusDeconv {p : ℕ} (hp : p.Prime) :
    (krInertFiniteDegree p : ℂ) =
      ((p : ℂ) + 2) *
        mobiusCycleDeconv (1 : ℕ →* ℂ) (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) p := by
  rw [mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 hp.pos,
    krInertFiniteDegree_prime_eq_mul_vonMangoldt hp]
  simp

/-- Any twisted Möbius deconvolution of `krFiniteDegree localMult` fixes prime indices `p`
(because `krFiniteDegree localMult 1 = 0`). -/
theorem mobiusCycleDeconv_krFiniteDegree_prime (χ : ℕ →* ℂ) (localMult : ℕ → ℕ → ℝ)
    {p : ℕ} (hp : p.Prime) :
    mobiusCycleDeconv χ (fun m ↦ (krFiniteDegree localMult m : ℂ)) p =
      (krFiniteDegree localMult p : ℂ) := by
  change ∑ d ∈ p.divisors, ((μ d : ℂ) * χ d) • (krFiniteDegree localMult (p / d) : ℂ) = _
  rw [Nat.Prime.divisors hp, Finset.sum_pair hp.ne_one.symm]
  simp [Nat.div_self hp.pos, krFiniteDegree_one]

/-- Simultaneous Möbius-deconvolved prime bridge for both `krSplitFiniteDegree` and
`krInertFiniteDegree` against `eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0`. -/
theorem mobiusCycleDeconv_krSplit_and_krInert_prime {p : ℕ} (hp : p.Prime) :
    mobiusCycleDeconv (1 : ℕ →* ℂ) (fun m ↦ (krSplitFiniteDegree m : ℂ)) p =
        2 * mobiusCycleDeconv (1 : ℕ →* ℂ)
          (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) p ∧
      mobiusCycleDeconv (1 : ℕ →* ℂ) (fun m ↦ (krInertFiniteDegree m : ℂ)) p =
        ((p : ℂ) + 2) * mobiusCycleDeconv (1 : ℕ →* ℂ)
          (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) p := by
  refine ⟨?_, ?_⟩
  · rw [show (fun m ↦ (krSplitFiniteDegree m : ℂ)) =
        fun m ↦ (krFiniteDegree (fun _ k ↦ (krSplitMult k : ℝ)) m : ℂ) from rfl,
      mobiusCycleDeconv_krFiniteDegree_prime _ _ hp]
    exact krSplitFiniteDegree_prime_eq_two_mul_mobiusDeconv hp
  · rw [show (fun m ↦ (krInertFiniteDegree m : ℂ)) =
        fun m ↦ (krFiniteDegree (fun p k ↦ (krInertMult p k : ℝ)) m : ℂ) from rfl,
      mobiusCycleDeconv_krFiniteDegree_prime _ _ hp]
    exact krInertFiniteDegree_prime_eq_mul_mobiusDeconv hp

/-- Horizontal Fourier limit at a prime `p` for the split arithmetic Kudla–Rapoport generating
series matches `2 * mobiusCycleDeconv 1 (eisensteinLogDerivSeriesCoeff 1 0 1 0) p`. -/
theorem tendsto_horizFourierCoeff_krSplit_prime_deconv {archGreenCoeff : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (harch : ∀ m ≥ 1, |archGreenCoeff m| ≤ C * (m : ℝ) ^ r) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun y : ℝ ↦
        horizFourierCoeff 1
          (krArithGeneratingSeries (fun _ k ↦ (krSplitMult k : ℝ)) archGreenCoeff) p y)
      atTop
      (𝓝 (2 * mobiusCycleDeconv (1 : ℕ →* ℂ)
        (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) p)) := by
  have hdeg : ∀ m ≥ 1, |krFiniteDegree (fun _ k ↦ (krSplitMult k : ℝ)) m| ≤ 2 * (m : ℝ) ^ 1 :=
    fun m hm ↦ by
      rw [← krSplitFiniteDegree_eq, pow_one]
      exact abs_krSplitFiniteDegree_le hm
  rw [← krSplitFiniteDegree_prime_eq_two_mul_mobiusDeconv hp]
  exact tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg harch hp.one_lt.le

/-- Horizontal Fourier limit at a prime `p` for the inert arithmetic Kudla–Rapoport generating
series matches `(p + 2) * mobiusCycleDeconv 1 (eisensteinLogDerivSeriesCoeff 1 0 1 0) p`. -/
theorem tendsto_horizFourierCoeff_krInert_prime_deconv {archGreenCoeff : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (harch : ∀ m ≥ 1, |archGreenCoeff m| ≤ C * (m : ℝ) ^ r) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun y : ℝ ↦
        horizFourierCoeff 1
          (krArithGeneratingSeries (fun q k ↦ (krInertMult q k : ℝ)) archGreenCoeff) p y)
      atTop
      (𝓝 (((p : ℂ) + 2) * mobiusCycleDeconv (1 : ℕ →* ℂ)
        (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) p)) := by
  have hdeg : ∀ m ≥ 1, |krFiniteDegree (fun q k ↦ (krInertMult q k : ℝ)) m| ≤ 4 * (m : ℝ) ^ 2 :=
    fun m hm ↦ abs_krInertFiniteDegree_le hm
  rw [← krInertFiniteDegree_prime_eq_mul_mobiusDeconv hp]
  exact tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg harch hp.one_lt.le

end PrimeDeconvolutionBridge

/-! ### 4. Closed `0`-Binder Non-Vacuity and Non-Holomorphicity Realizations -/

section ConcreteRealizations

private lemma unit_archGreenCoeff_bound :
    ∀ m ≥ 1, |(fun _ : ℕ ↦ (1 : ℝ)) m| ≤ 1 * (m : ℝ) ^ 0 := fun _ _ ↦ by
  norm_num

private lemma unit_archGreenCoeff_remainder_pos {localMult : ℕ → ℕ → ℝ} {C : ℝ} {r : ℕ}
    (hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C * (m : ℝ) ^ r) {m : ℕ} (hm : 1 ≤ m)
    {y : ℝ} (hy : 0 < y) :
    0 < (horizFourierCoeff 1 (krArithGeneratingSeries localMult (fun _ ↦ 1)) m y -
        (krFiniteDegree localMult m : ℂ)).re ∧
      (horizFourierCoeff 1 (krArithGeneratingSeries localMult (fun _ ↦ 1)) m y -
        (krFiniteDegree localMult m : ℂ)).im = 0 := by
  rw [horizFourierCoeff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound hm hy,
    add_sub_cancel_left, Complex.ofReal_one, one_mul, Complex.ofReal_re, Complex.ofReal_im]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht_pos : 0 < 4 * Real.pi * (m : ℝ) * y :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) hy
  exact ⟨mul_pos (Real.exp_pos _) (expIntegralOne_pos ht_pos), rfl⟩

/-- **Closed `0`-Binder Inert Arithmetic Kudla–Rapoport Generating Series Realization**:
`Φ_in = krArithGeneratingSeries krInertMult (fun _ ↦ 1)` is continuous, `1`-periodic, vanishes at
`i∞`, is strictly non-holomorphic (`¬ MDiff`), converges in horizontal Fourier modes
`m = 1, 2, 3, 5, 6` to `0`, `4 log 2`, `5 log 3`, `7 log 5`, `4 log 2 + 5 log 3`, and has strictly
positive real archimedean horizontal Fourier remainder at every `m ≥ 1` and `y > 0`. -/
theorem krInertArithGeneratingSeries_realization :
    let Φ := krArithGeneratingSeries (fun p k ↦ (krInertMult p k : ℝ)) (fun _ ↦ 1)
    Continuous Φ ∧
      (∀ (n : ℤ) (τ : ℍ), Φ ((n : ℝ) +ᵥ τ) = Φ τ) ∧
      IsZeroAtImInfty Φ ∧
      ¬ MDiff Φ ∧
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 Φ 1 y) atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 Φ 2 y) atTop (𝓝 ((4 * Real.log 2 : ℝ) : ℂ)) ∧
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 Φ 3 y) atTop (𝓝 ((5 * Real.log 3 : ℝ) : ℂ)) ∧
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 Φ 5 y) atTop (𝓝 ((7 * Real.log 5 : ℝ) : ℂ)) ∧
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 Φ 6 y) atTop
        (𝓝 ((4 * Real.log 2 + 5 * Real.log 3 : ℝ) : ℂ)) ∧
      (∀ m ≥ 1, ∀ y > 0,
        0 < (horizFourierCoeff 1 Φ m y - (krInertFiniteDegree m : ℂ)).re ∧
          (horizFourierCoeff 1 Φ m y - (krInertFiniteDegree m : ℂ)).im = 0) := by
  intro Φ
  have hdeg : ∀ m ≥ 1, |krFiniteDegree (fun p k ↦ (krInertMult p k : ℝ)) m| ≤ 4 * (m : ℝ) ^ 2 :=
    fun m hm ↦ abs_krInertFiniteDegree_le hm
  refine ⟨continuous_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound,
    krArithGeneratingSeries_vadd_int _ _,
    isZeroAtImInfty_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound,
    not_mdiff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound ⟨1, le_rfl, one_ne_zero⟩,
    ?_, ?_, ?_, ?_, ?_,
    fun m hm y hy ↦ unit_archGreenCoeff_remainder_pos hdeg hm hy⟩
  · simpa only [← krInertFiniteDegree_eq, krInertFiniteDegree_one, Complex.ofReal_zero] using
      tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound
        (by norm_num : 1 ≤ 1)
  · simpa only [← krInertFiniteDegree_eq, krInertFiniteDegree_two] using
      tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound
        (by norm_num : 1 ≤ 2)
  · simpa only [← krInertFiniteDegree_eq, krInertFiniteDegree_three] using
      tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound
        (by norm_num : 1 ≤ 3)
  · simpa only [← krInertFiniteDegree_eq, krInertFiniteDegree_five] using
      tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound
        (by norm_num : 1 ≤ 5)
  · simpa only [← krInertFiniteDegree_eq, krInertFiniteDegree_six] using
      tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound
        (by norm_num : 1 ≤ 6)

/-- **Closed `0`-Binder Split Arithmetic Kudla–Rapoport Generating Series Realization**:
`Φ_sp = krArithGeneratingSeries krSplitMult (fun _ ↦ 1)` is continuous, `1`-periodic, vanishes at
`i∞`, is strictly non-holomorphic (`¬ MDiff`), converges in horizontal Fourier modes
`m = 1, 2, 3, 5, 6` to `0`, `2 log 2`, `2 log 3`, `2 log 5`, `2 log 2 + 2 log 3`, and has strictly
positive real archimedean horizontal Fourier remainder at every `m ≥ 1` and `y > 0`. -/
theorem krSplitArithGeneratingSeries_realization :
    let Φ := krArithGeneratingSeries (fun _ k ↦ (krSplitMult k : ℝ)) (fun _ ↦ 1)
    Continuous Φ ∧
      (∀ (n : ℤ) (τ : ℍ), Φ ((n : ℝ) +ᵥ τ) = Φ τ) ∧
      IsZeroAtImInfty Φ ∧
      ¬ MDiff Φ ∧
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 Φ 1 y) atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 Φ 2 y) atTop (𝓝 ((2 * Real.log 2 : ℝ) : ℂ)) ∧
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 Φ 3 y) atTop (𝓝 ((2 * Real.log 3 : ℝ) : ℂ)) ∧
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 Φ 5 y) atTop (𝓝 ((2 * Real.log 5 : ℝ) : ℂ)) ∧
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 Φ 6 y) atTop
        (𝓝 ((2 * Real.log 2 + 2 * Real.log 3 : ℝ) : ℂ)) ∧
      (∀ m ≥ 1, ∀ y > 0,
        0 < (horizFourierCoeff 1 Φ m y - (krSplitFiniteDegree m : ℂ)).re ∧
          (horizFourierCoeff 1 Φ m y - (krSplitFiniteDegree m : ℂ)).im = 0) := by
  intro Φ
  have hdeg : ∀ m ≥ 1, |krFiniteDegree (fun _ k ↦ (krSplitMult k : ℝ)) m| ≤ 2 * (m : ℝ) ^ 1 :=
    fun m hm ↦ by
      rw [← krSplitFiniteDegree_eq, pow_one]
      exact abs_krSplitFiniteDegree_le hm
  have hsp3 : krSplitFiniteDegree 3 = 2 * Real.log 3 := by
    rw [krSplitFiniteDegree_prime_eq_two_mul_vonMangoldt Nat.prime_three,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
    norm_num
  have hsp5 : krSplitFiniteDegree 5 = 2 * Real.log 5 := by
    rw [krSplitFiniteDegree_prime_eq_two_mul_vonMangoldt Nat.prime_five,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_five]
    norm_num
  refine ⟨continuous_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound,
    krArithGeneratingSeries_vadd_int _ _,
    isZeroAtImInfty_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound,
    not_mdiff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound ⟨1, le_rfl, one_ne_zero⟩,
    ?_, ?_, ?_, ?_, ?_,
    fun m hm y hy ↦ unit_archGreenCoeff_remainder_pos hdeg hm hy⟩
  · simpa only [← krSplitFiniteDegree_eq, krSplitFiniteDegree_one, Complex.ofReal_zero] using
      tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound
        (by norm_num : 1 ≤ 1)
  · simpa only [← krSplitFiniteDegree_eq, krSplitFiniteDegree_two] using
      tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound
        (by norm_num : 1 ≤ 2)
  · simpa only [← krSplitFiniteDegree_eq, hsp3] using
      tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound
        (by norm_num : 1 ≤ 3)
  · simpa only [← krSplitFiniteDegree_eq, hsp5] using
      tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound
        (by norm_num : 1 ≤ 5)
  · simpa only [← krSplitFiniteDegree_eq, krSplitFiniteDegree_six] using
      tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg unit_archGreenCoeff_bound
        (by norm_num : 1 ≤ 6)

end ConcreteRealizations

end PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity
