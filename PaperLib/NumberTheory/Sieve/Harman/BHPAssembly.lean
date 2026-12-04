/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Sieve.Harman.HarmanSieveCore
public import PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues
public import PaperLib.NumberTheory.SmoothNumbers.BuchstabFunction
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Baker–Harman–Pintz Sieve Assembly and Short-Interval Primes

This module develops the multi-step selective Harman–Buchstab sieve assembly, explicit quantitative
Buchstab sieve loss integrals at the Baker–Harman–Pintz exponent $\theta = 21 / 40$, the
sieve-to-prime-counting and prime-gap transfer machinery for short intervals $(x - x^\theta, x]$,
and unconditional realizations for $\theta > 7 / 12$, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.NumberTheory.Sieve.Harman.BHPAssembly.buchstabIntegral1D`: the one-dimensional Buchstab
  sieve integral $\int_\alpha^\beta \omega((1 - t) / t) \, dt / t^2$.
- `PaperLib.NumberTheory.Sieve.Harman.BHPAssembly.buchstabIntegral2DInner`: the inner
  two-dimensional Buchstab integral
  $\int_{1 - \alpha_0 - \alpha}^{\min(\alpha, (1 - \alpha)/2)} \omega((1 - \alpha - \beta)/\beta)
  \, d\beta / \beta^2$.
- `PaperLib.NumberTheory.Sieve.Harman.BHPAssembly.buchstabIntegral2D`: the two-dimensional Buchstab
  sieve loss integral $J(\alpha_0)$ over the complementary positive-sign Type~II triangle.
- `PaperLib.NumberTheory.Sieve.Harman.BHPAssembly.bhpTheta`: the Baker–Harman–Pintz short-interval
  exponent $\theta = 21 / 40$.

## Main results

- **Three-step selective Buchstab decomposition and role-reversal minorants**:
  `buchstab_identity_three_step`, `buchstab_triple_subsum_nonneg`,
  `buchstab_selective_three_step`, `harman_role_reversal_minorant`,
  `harman_three_step_sieve_minorant`.
- **Buchstab function bounds and verified BHP sieve loss budget**:
  `buchstabOmega_of_mem_Icc_two_three`, `buchstabOmega_le_three_fifths_of_mem_Icc_two_three`,
  `buchstabIntegral1D_eq_log`, `buchstabIntegral1D_bhp_mvt`, `buchstabIntegral1D_bhp_extended`,
  `buchstabIntegral1D_bhp_extended_lt_one_third`, `buchstabIntegral2D_le_closed_form`,
  `buchstabIntegral2D_bhp_lt_three_fifths`, `one_sub_buchstabIntegral2D_bhp_pos`.
- **Short-interval sieve-to-prime-counting assembly and prime-gap transfer**:
  `shortInterval_sift_eq_primeCounting_sub`, `exists_sift_level_for_shortInterval`,
  `shortInterval_primeCounting_lower_bound_of_harman_sieve`,
  `shortInterval_primeCounting_of_sieve_density_margin`,
  `exists_prime_Ioc_sub_rpow_of_density`, `exists_prime_Ioc_add_two_mul_rpow_of_density`,
  `nth_prime_gap_isBigO_of_density`, `exists_nth_prime_gap_le_rpow_of_density`.
- **BHP parameter budget and unconditional realizations**:
  `bhpTheta_lt_eleven_twentieths`, `bhp_typeI_typeII_ranges`, `bhp_sieve_parameter_budget`,
  `shortInterval_primeCounting_lower_bound_of_seven_twelfths_lt`,
  `nth_prime_gap_isBigO_of_seven_twelfths_lt`.

## References

* R. C. Baker, G. Harman, and J. Pintz, *The difference between consecutive primes, II*,
  Proc. London Math. Soc. (3) **83** (2001), no. 3, 532–562.
* R. C. Baker and G. Harman, *The difference between consecutive primes*,
  Proc. London Math. Soc. (3) **72** (1996), no. 2, 261–280.
* G. Harman, *Prime-Detecting Sieves*, London Mathematical Society Monographs Series **33**,
  Princeton University Press, Princeton, NJ, 2007, ISBN 978-0-691-12437-7.
* D. R. Heath-Brown, *The number of primes in a short interval*, J. Reine Angew. Math. **389**
  (1988), 22–63.
* M. N. Huxley, *On the difference between consecutive primes*, Invent. Math. **15** (1972),
  164–170.

## Tags

sieve theory, Harman sieve, Buchstab identity, Buchstab function, Baker-Harman-Pintz,
short-interval primes, prime gaps
-/

public section

namespace PaperLib.NumberTheory.Sieve.Harman.BHPAssembly

open Finset MeasureTheory Real SmoothNumbers
open PaperLib.NumberTheory.Sieve.Harman.HarmanSieveCore
open PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues

/-! ## Section 1: Three-Step Selective Harman–Buchstab Decomposition & Role-Reversal -/

/-- **Three-Step Buchstab Identity**: iterating Buchstab's identity down through
`w₃ ≤ w₂ ≤ w₁ ≤ z` expresses `S(A, z)` as an alternating sum of single, double, and triple
dilated sifting functions. -/
theorem buchstab_identity_three_step (A : WeightedSet) {w₁ w₂ w₃ z : ℕ}
    (hw₃₂ : w₃ ≤ w₂) (hw₂₁ : w₂ ≤ w₁) (hw₁z : w₁ ≤ z) :
    sift A z = sift A w₁
      - ∑ p ∈ primesIn w₁ z, sift (A.dilate p) w₂
      + ∑ p ∈ primesIn w₁ z, ∑ q ∈ primesIn w₂ p, sift (A.dilate (p * q)) w₃
      - ∑ p ∈ primesIn w₁ z, ∑ q ∈ primesIn w₂ p, ∑ r ∈ primesIn w₃ q,
          sift (A.dilate (p * q * r)) r := by
  rw [buchstab_identity_two_step A hw₂₁ hw₁z]
  have hsum :
      ∑ p ∈ primesIn w₁ z, ∑ q ∈ primesIn w₂ p, sift (A.dilate (p * q)) q =
        (∑ p ∈ primesIn w₁ z, ∑ q ∈ primesIn w₂ p, sift (A.dilate (p * q)) w₃) -
        ∑ p ∈ primesIn w₁ z, ∑ q ∈ primesIn w₂ p, ∑ r ∈ primesIn w₃ q,
          sift (A.dilate (p * q * r)) r := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hp_pos : 0 < p := (mem_primesIn.mp hp).1.pos
    rcases mem_primesIn.mp hq with ⟨hq_prime, hw₂q, _⟩
    rw [buchstab_identity (A.dilate (p * q)) (le_trans hw₃₂ hw₂q)]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_pos : 0 < r := (mem_primesIn.mp hr).1.pos
    rw [dilate_dilate A (Nat.mul_pos hp_pos hq_prime.pos) hr_pos]
  rw [hsum]
  ring

/-- Nonnegativity of a triple-stage Buchstab sub-sum for nonnegative weighted sets. -/
theorem buchstab_triple_subsum_nonneg (A : WeightedSet) (hA : A.IsNonneg) (S₁ : Finset ℕ)
    (S₂ : ℕ → Finset ℕ) (S₃ : ℕ → ℕ → Finset ℕ)
    (hS₁ : ∀ p ∈ S₁, 0 < p) (hS₂ : ∀ p ∈ S₁, ∀ q ∈ S₂ p, 0 < q)
    (hS₃ : ∀ p ∈ S₁, ∀ q ∈ S₂ p, ∀ r ∈ S₃ p q, 0 < r) :
    0 ≤ ∑ p ∈ S₁, ∑ q ∈ S₂ p, ∑ r ∈ S₃ p q, sift (A.dilate (p * q * r)) r := by
  refine Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq =>
    Finset.sum_nonneg fun r hr => ?_
  have hpos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos (hS₁ p hp) (hS₂ p hp q hq))
    (hS₃ p hp q hq r hr)
  exact sift_nonneg (isNonneg_dilate hA hpos) r

/-- **Selective Three-Step Harman–Buchstab Decomposition**: keeps stage-1 primes in `G₁` at
level `p`, decomposes `primesIn w₁ z \ G₁` down to `w₂`, keeps stage-2 primes in `G₂ p` at
level `q`, and decomposes `primesIn w₂ p \ G₂ p` down to `w₃`. -/
theorem buchstab_selective_three_step (A : WeightedSet) {w₁ w₂ w₃ z : ℕ}
    (hw₃₂ : w₃ ≤ w₂) (hw₂₁ : w₂ ≤ w₁) (hw₁z : w₁ ≤ z)
    (G₁ : Finset ℕ) (hG₁ : G₁ ⊆ primesIn w₁ z)
    (G₂ : ℕ → Finset ℕ) (hG₂ : ∀ p, G₂ p ⊆ primesIn w₂ p) :
    sift A z = sift A w₁
      - ∑ p ∈ G₁, sift (A.dilate p) p
      - ∑ p ∈ primesIn w₁ z \ G₁, sift (A.dilate p) w₂
      + ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (A.dilate (p * q)) q
      + ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ G₂ p, sift (A.dilate (p * q)) w₃
      - ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ G₂ p, ∑ r ∈ primesIn w₃ q,
          sift (A.dilate (p * q * r)) r := by
  rw [buchstab_selective_decomposition A hw₂₁ hw₁z G₁ hG₁]
  have hsplit :
      ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p, sift (A.dilate (p * q)) q =
        (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (A.dilate (p * q)) q) +
        (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ G₂ p, sift (A.dilate (p * q)) w₃) -
        ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ G₂ p, ∑ r ∈ primesIn w₃ q,
          sift (A.dilate (p * q * r)) r := by
    have h1 :
        ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p, sift (A.dilate (p * q)) q =
          (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ G₂ p, sift (A.dilate (p * q)) q) +
          (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (A.dilate (p * q)) q) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => (Finset.sum_sdiff (hG₂ p)).symm
    have h2 :
        ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ G₂ p, sift (A.dilate (p * q)) q =
          (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ G₂ p, sift (A.dilate (p * q)) w₃) -
          ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ G₂ p, ∑ r ∈ primesIn w₃ q,
            sift (A.dilate (p * q * r)) r := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hp_pos : 0 < p := (mem_primesIn.mp (Finset.mem_sdiff.mp hp).1).1.pos
      rcases mem_primesIn.mp (Finset.mem_sdiff.mp hq).1 with ⟨hq_prime, hw₂q, _⟩
      rw [buchstab_identity (A.dilate (p * q)) (le_trans hw₃₂ hw₂q)]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_pos : 0 < r := (mem_primesIn.mp hr).1.pos
      rw [dilate_dilate A (Nat.mul_pos hp_pos hq_prime.pos) hr_pos]
    linarith
  linarith

/-- **Harman Role-Reversal Minorant**: if `S(A, z)` and `S(B, z)` share a signed decomposition
`∑ c_i T_i + R_+ - R_-` with `R_+(A) ≥ 0`, asymptotic bounds `|T_i(A) - λ T_i(B)| ≤ E_i`, and
a role-reversal upper bound `R_-(A) ≤ λ M_-(B) + E_-` on the negative-sign remainder, then
`S(A, z) ≥ λ (S(B, z) - R_+(B) - (M_-(B) - R_-(B))) - ∑ |c_i| E_i - E_-`. -/
theorem harman_role_reversal_minorant {ι : Type*} (I : Finset ι)
    (A B : WeightedSet) (z : ℕ) (lam E_neg : ℝ)
    (c : ι → ℝ) (T : ι → WeightedSet → ℝ) (R_pos R_neg M_neg : WeightedSet → ℝ) (E : ι → ℝ)
    (hA_eq : sift A z = (∑ i ∈ I, c i * T i A) + R_pos A - R_neg A)
    (hB_eq : sift B z = (∑ i ∈ I, c i * T i B) + R_pos B - R_neg B)
    (hRpos : 0 ≤ R_pos A)
    (hT : ∀ i ∈ I, |T i A - lam * T i B| ≤ E i)
    (hRneg : R_neg A ≤ lam * M_neg B + E_neg) :
    lam * (sift B z - R_pos B - (M_neg B - R_neg B)) - (∑ i ∈ I, |c i| * E i) - E_neg ≤
      sift A z := by
  have hB_lin :
      lam * (sift B z - R_pos B - (M_neg B - R_neg B)) =
        (∑ i ∈ I, lam * (c i * T i B)) - lam * M_neg B := by
    rw [hB_eq, ← Finset.mul_sum]
    ring
  have hsum : ∑ i ∈ I, (lam * (c i * T i B) - |c i| * E i) ≤ ∑ i ∈ I, c i * T i A := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 : |c i * (T i A - lam * T i B)| ≤ |c i| * E i := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hT i hi) (abs_nonneg _)
    have h2 : -(|c i| * E i) ≤ c i * T i A - lam * (c i * T i B) := by
      calc -(|c i| * E i) ≤ c i * (T i A - lam * T i B) := (abs_le.mp h1).1
        _ = c i * T i A - lam * (c i * T i B) := by ring
    linarith
  rw [Finset.sum_sub_distrib] at hsum
  rw [hB_lin, hA_eq]
  linarith

/-- **Three-Step Selective Harman Sieve Minorant with Role-Reversal**: combines a Type I bound
up to `M ≥ P(w₁)`, a Type II bound on `primesIn w₁ z \ G₁`, asymptotic evaluations on `G₁`,
`G₂`, the stage-3 sifted sum over `F₂ = primesIn w₂ p \ (G₂ p ∪ D₂ p)`, and `G₃`, positivity
discarding of `D₂`, and a role-reversal upper bound on the remaining triple sum over
`primesIn w₃ q \ G₃ p q`. -/
theorem harman_three_step_sieve_minorant (A B : WeightedSet)
    (hA : A.IsNonneg) (hA_pos : A.IsPosSupported) (hB_pos : B.IsPosSupported)
    {lam E₀ E₁ E₂ E₃ E₄ E₅ E₆ M₃B : ℝ} {M w₁ w₂ w₃ z : ℕ}
    (hw₃₂ : w₃ ≤ w₂) (hw₂₁ : w₂ ≤ w₁) (hw₁z : w₁ ≤ z) (hM : HarmanSieveCore.primorial w₁ ≤ M)
    (G₁ : Finset ℕ) (hG₁ : G₁ ⊆ primesIn w₁ z)
    (G₂ D₂ : ℕ → Finset ℕ)
    (hG₂ : ∀ p, G₂ p ⊆ primesIn w₂ p)
    (hD₂ : ∀ p, D₂ p ⊆ primesIn w₂ p)
    (hGD : ∀ p, Disjoint (G₂ p) (D₂ p))
    (G₃ : ℕ → ℕ → Finset ℕ) (hG₃ : ∀ p q, G₃ p q ⊆ primesIn w₃ q)
    (hI : HasTypeIBound A B lam M E₀)
    (hE₁ : |(∑ p ∈ G₁, sift (A.dilate p) p) - lam * (∑ p ∈ G₁, sift (B.dilate p) p)| ≤ E₁)
    (hII : HasTypeIIBound A B lam (primesIn w₁ z \ G₁) E₂)
    (hE₃ : |(∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (A.dilate (p * q)) q) -
      lam * (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (B.dilate (p * q)) q)| ≤ E₃)
    (hE₄ : |(∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
        sift (A.dilate (p * q)) w₃) -
      lam * (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
        sift (B.dilate (p * q)) w₃)| ≤ E₄)
    (hE₅ : |(∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
        ∑ r ∈ G₃ p q, sift (A.dilate (p * q * r)) r) -
      lam * (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
        ∑ r ∈ G₃ p q, sift (B.dilate (p * q * r)) r)| ≤ E₅)
    (hR₃ : ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
        ∑ r ∈ primesIn w₃ q \ G₃ p q, sift (A.dilate (p * q * r)) r ≤
      lam * M₃B + E₆) :
    lam * (sift B z
        - (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ D₂ p, sift (B.dilate (p * q)) q)
        - (M₃B - ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
            ∑ r ∈ primesIn w₃ q \ G₃ p q, sift (B.dilate (p * q * r)) r))
      - (E₀ + E₁ + E₂ + E₃ + E₄ + E₅ + E₆) ≤ sift A z := by
  have hGD_sub : ∀ p, G₂ p ∪ D₂ p ⊆ primesIn w₂ p :=
    fun p => Finset.union_subset (hG₂ p) (hD₂ p)
  have hdecomp : ∀ X : WeightedSet,
      sift X z = sift X w₁
        - ∑ p ∈ G₁, sift (X.dilate p) p
        - ∑ p ∈ primesIn w₁ z \ G₁, sift (X.dilate p) w₂
        + ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (X.dilate (p * q)) q
        + ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
            sift (X.dilate (p * q)) w₃
        - ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
            ∑ r ∈ G₃ p q, sift (X.dilate (p * q * r)) r
        + ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ D₂ p, sift (X.dilate (p * q)) q
        - ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
            ∑ r ∈ primesIn w₃ q \ G₃ p q, sift (X.dilate (p * q * r)) r := by
    intro X
    have h3 := buchstab_selective_three_step X hw₃₂ hw₂₁ hw₁z G₁ hG₁ (fun p => G₂ p ∪ D₂ p) hGD_sub
    have hunion :
        ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p ∪ D₂ p, sift (X.dilate (p * q)) q =
          (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (X.dilate (p * q)) q) +
          (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ D₂ p, sift (X.dilate (p * q)) q) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_union (hGD p)
    have htriple :
        ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
          ∑ r ∈ primesIn w₃ q, sift (X.dilate (p * q * r)) r =
        (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
          ∑ r ∈ primesIn w₃ q \ G₃ p q, sift (X.dilate (p * q * r)) r) +
        (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
          ∑ r ∈ G₃ p q, sift (X.dilate (p * q * r)) r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => (Finset.sum_sdiff (hG₃ p q)).symm
    linarith
  have hE₀ := hasTypeIBound_sift_comparison A B hA_pos hB_pos hI hM
  have hE₂ := hasTypeIIBound_sift_comparison (w := w₂) A B hII
  have hR₂_nn : 0 ≤ ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ D₂ p, sift (A.dilate (p * q)) q :=
    buchstab_double_subsum_nonneg A hA (primesIn w₁ z \ G₁) D₂
      (fun p hp => (mem_primesIn.mp (Finset.mem_sdiff.mp hp).1).1.pos)
      (fun p _ q hq => (mem_primesIn.mp (hD₂ p hq)).1.pos)
  have hA_eq := hdecomp A
  have hB_lam :
      lam * (sift B z
          - (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ D₂ p, sift (B.dilate (p * q)) q)
          - (M₃B - ∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
              ∑ r ∈ primesIn w₃ q \ G₃ p q, sift (B.dilate (p * q * r)) r)) =
        lam * sift B w₁
          - lam * (∑ p ∈ G₁, sift (B.dilate p) p)
          - lam * (∑ p ∈ primesIn w₁ z \ G₁, sift (B.dilate p) w₂)
          + lam * (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ G₂ p, sift (B.dilate (p * q)) q)
          + lam * (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
              sift (B.dilate (p * q)) w₃)
          - lam * (∑ p ∈ primesIn w₁ z \ G₁, ∑ q ∈ primesIn w₂ p \ (G₂ p ∪ D₂ p),
              ∑ r ∈ G₃ p q, sift (B.dilate (p * q * r)) r)
          - lam * M₃B := by
    rw [hdecomp B]
    ring
  rw [hB_lam]
  rw [abs_le] at hE₀ hE₁ hE₂ hE₃ hE₄ hE₅
  linarith

/-! ## Section 2: Buchstab Function Explicit Bounds & 1D / 2D Sieve Loss Integrals -/

/-- Exact closed form of the Buchstab function on `[2, 3]`:
`ω(u) = (1 + log (u - 1)) / u`. -/
theorem buchstabOmega_of_mem_Icc_two_three {u : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) :
    buchstabOmega u = (1 + Real.log (u - 1)) / u := by
  rw [buchstabOmega_def, buchstabSigma_eq_one_add_log (by linarith) (by linarith)]

private lemma log_five_thirds_le_three_fifths : Real.log (5 / 3 : ℝ) ≤ 3 / 5 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 5 by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h ⊢
  linarith

/-- Sharp uniform upper bound on `[2, 3]`: `ω(u) ≤ 3 / 5`. -/
theorem buchstabOmega_le_three_fifths_of_mem_Icc_two_three {u : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) :
    buchstabOmega u ≤ 3 / 5 := by
  rw [buchstabOmega_of_mem_Icc_two_three hu2 hu3, div_le_iff₀ (by linarith : (0 : ℝ) < u)]
  have ht_pos : (0 : ℝ) < u - 1 := by linarith
  have hsplit : u - 1 = (5 / 3 : ℝ) * (3 * (u - 1) / 5) := by ring
  have hlog : Real.log (u - 1) ≤ 3 * (u - 1) / 5 - 1 + Real.log (5 / 3 : ℝ) := by
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 * (u - 1) / 5 by positivity)
    linarith
  linarith [log_five_thirds_le_three_fifths]

/-- One-dimensional Buchstab sieve integral
`I₁(α, β) = ∫_α^β ω((1 - t) / t) / t² dt`. -/
noncomputable def buchstabIntegral1D (α β : ℝ) : ℝ :=
  ∫ t in α..β, buchstabOmega ((1 - t) / t) / t ^ 2

/-- Vanishing of `buchstabIntegral1D` on a degenerate interval `[α, α]`. -/
@[simp]
theorem buchstabIntegral1D_self (α : ℝ) : buchstabIntegral1D α α = 0 := by
  rw [buchstabIntegral1D, intervalIntegral.integral_same]

/-- Continuity of the one-dimensional Buchstab integrand on `(0, 1)`. -/
private lemma continuousOn_buchstabIntegrand1D :
    ContinuousOn (fun t : ℝ => buchstabOmega ((1 - t) / t) / t ^ 2) (Set.Ioo 0 1) := by
  refine ContinuousOn.div ?_ (continuousOn_pow 2) (fun t ht => pow_ne_zero 2 ht.1.ne')
  refine continuousOn_buchstabOmega.comp
    ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun t ht => ht.1.ne') ?_
  intro t ht
  exact div_pos (sub_pos.mpr ht.2) ht.1

/-- Nonnegativity of `buchstabIntegral1D α β` for `0 < α ≤ β < 1`. -/
theorem buchstabIntegral1D_nonneg {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    0 ≤ buchstabIntegral1D α β := by
  rw [buchstabIntegral1D]
  refine intervalIntegral.integral_nonneg hαβ fun t ht => ?_
  have ht0 : 0 < t := lt_of_lt_of_le hα ht.1
  have ht1 : t < 1 := lt_of_le_of_lt ht.2 hβ
  exact div_nonneg (buchstabOmega_pos (div_pos (sub_pos.mpr ht1) ht0)).le (sq_nonneg t)

/-- Additivity of `buchstabIntegral1D` on adjacent subintervals of `(0, 1)`. -/
theorem buchstabIntegral1D_add_adjacent {α β γ : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hβγ : β ≤ γ) (hγ : γ < 1) :
    buchstabIntegral1D α β + buchstabIntegral1D β γ = buchstabIntegral1D α γ := by
  have hint1 : IntervalIntegrable (fun t : ℝ => buchstabOmega ((1 - t) / t) / t ^ 2) volume α β :=
    (continuousOn_buchstabIntegrand1D.mono (by
      intro t ht
      rw [Set.uIcc_of_le hαβ] at ht
      exact ⟨lt_of_lt_of_le hα ht.1, lt_of_le_of_lt (ht.2.trans hβγ) hγ⟩)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => buchstabOmega ((1 - t) / t) / t ^ 2) volume β γ :=
    (continuousOn_buchstabIntegrand1D.mono (by
      intro t ht
      rw [Set.uIcc_of_le hβγ] at ht
      exact ⟨lt_of_lt_of_le (hα.trans_le hαβ) ht.1, lt_of_le_of_lt ht.2 hγ⟩)).intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2

/-- Monotonicity of `buchstabIntegral1D α β` in its upper endpoint on `(0, 1)`. -/
theorem buchstabIntegral1D_mono_right {α β₁ β₂ : ℝ} (hα : 0 < α) (hαβ₁ : α ≤ β₁)
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    buchstabIntegral1D α β₁ ≤ buchstabIntegral1D α β₂ := by
  rw [← buchstabIntegral1D_add_adjacent hα hαβ₁ hβ₁₂ hβ₂]
  linarith [buchstabIntegral1D_nonneg (hα.trans_le hαβ₁) hβ₁₂ hβ₂]

/-- Antitonicity of `buchstabIntegral1D α β` in its lower endpoint on `(0, 1)`. -/
theorem buchstabIntegral1D_anti_left {α₁ α₂ β : ℝ} (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂)
    (hα₂β : α₂ ≤ β) (hβ : β < 1) :
    buchstabIntegral1D α₂ β ≤ buchstabIntegral1D α₁ β := by
  rw [← buchstabIntegral1D_add_adjacent hα₁ hα₁₂ hα₂β hβ]
  linarith [buchstabIntegral1D_nonneg hα₁ hα₁₂ (hα₂β.trans_lt hβ)]

private lemma hasDerivAt_log_div_sub (c x : ℝ) (hx0 : x ≠ 0) (hxc : c - x ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log (t / (c - t))) (c / (x * (c - x))) x := by
  have hquot : HasDerivAt (fun t : ℝ => t / (c - t)) (c / (c - x) ^ 2) x := by
    have h1 := (hasDerivAt_id x).div ((hasDerivAt_const x c).sub (hasDerivAt_id x)) hxc
    refine h1.congr_deriv ?_
    simp only [Pi.sub_apply, id]
    ring
  have hdiv_ne : x / (c - x) ≠ 0 := div_ne_zero hx0 hxc
  refine (hquot.log hdiv_ne).congr_deriv ?_
  field_simp [hx0, hxc]

/-- **Exact Closed-Form Evaluation of the 1D Buchstab Integral**: for `1/3 ≤ α ≤ β ≤ 1/2`,
`I₁(α, β) = log (β (1 - α) / (α (1 - β)))`. -/
theorem buchstabIntegral1D_eq_log {α β : ℝ} (hα : 1 / 3 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 2) :
    buchstabIntegral1D α β = Real.log (β * (1 - α) / (α * (1 - β))) := by
  rw [buchstabIntegral1D]
  have hcongr : Set.EqOn (fun t : ℝ => buchstabOmega ((1 - t) / t) / t ^ 2)
      (fun t : ℝ => 1 / (t * (1 - t))) (Set.uIcc α β) := by
    intro t ht
    rw [Set.uIcc_of_le hαβ] at ht
    have ht_lo : 1 / 3 ≤ t := hα.trans ht.1
    have ht_hi : t ≤ 1 / 2 := ht.2.trans hβ
    have ht_pos : 0 < t := by linarith
    have h1mt_pos : 0 < 1 - t := by linarith
    have hu1 : 1 ≤ (1 - t) / t := (one_le_div ht_pos).mpr (by linarith)
    have hu2 : (1 - t) / t ≤ 2 := (div_le_iff₀ ht_pos).mpr (by linarith)
    dsimp only
    rw [buchstabOmega_of_mem_Icc hu1 hu2]
    field_simp [ht_pos.ne', h1mt_pos.ne']
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ t ∈ Set.uIcc α β,
      HasDerivAt (fun x : ℝ => Real.log (x / (1 - x))) (1 / (t * (1 - t))) t := by
    intro t ht
    rw [Set.uIcc_of_le hαβ] at ht
    exact hasDerivAt_log_div_sub 1 t (by linarith [ht.1]) (by linarith [ht.2])
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (t * (1 - t))) volume α β := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
    intro t ht
    rw [Set.uIcc_of_le hαβ] at ht
    exact mul_ne_zero (show t ≠ 0 by linarith [ht.1]) (show 1 - t ≠ 0 by linarith [ht.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    ← Real.log_div (div_ne_zero (by linarith) (by linarith))
      (div_ne_zero (by linarith) (by linarith))]
  congr 1
  field_simp [show α ≠ 0 by linarith, show β ≠ 0 by linarith,
    show 1 - α ≠ 0 by linarith, show 1 - β ≠ 0 by linarith]

/-- Exact 1D Buchstab integral on the BHP MVT Type II range `[19/40, 1/2]`. -/
theorem buchstabIntegral1D_bhp_mvt :
    buchstabIntegral1D (19 / 40) (1 / 2) = Real.log (21 / 19) := by
  rw [buchstabIntegral1D_eq_log (by norm_num) (by norm_num) (by norm_num)]
  congr 1
  norm_num

/-- Exact 1D Buchstab integral on the BHP extended Huxley Type II range `[17/40, 1/2]`. -/
theorem buchstabIntegral1D_bhp_extended :
    buchstabIntegral1D (17 / 40) (1 / 2) = Real.log (23 / 17) := by
  rw [buchstabIntegral1D_eq_log (by norm_num) (by norm_num) (by norm_num)]
  congr 1
  norm_num

/-- Quantitative upper bound `I₁(17/40, 1/2) < 1/3` on the BHP extended Type II range. -/
theorem buchstabIntegral1D_bhp_extended_lt_one_third :
    buchstabIntegral1D (17 / 40) (1 / 2) < 1 / 3 := by
  rw [buchstabIntegral1D_bhp_extended, Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 3 by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h ⊢
  linarith

/-- Inner two-dimensional Buchstab density at Type II threshold `α₀` and first exponent `α`:
`K₂(α₀, α) = ∫_{1 - α₀ - α}^{min(α, (1 - α)/2)} ω((1 - α - β)/β) / β² dβ`. -/
noncomputable def buchstabIntegral2DInner (α₀ α : ℝ) : ℝ :=
  ∫ β in (1 - α₀ - α)..(min α ((1 - α) / 2)), buchstabOmega ((1 - α - β) / β) / β ^ 2

/-- Two-dimensional Buchstab sieve loss integral over the complementary positive-sign Type II
triangle for threshold `α₀`:
`J(α₀) = ∫_{(1 - α₀)/2}^{α₀} K₂(α₀, α) / α dα`. -/
noncomputable def buchstabIntegral2D (α₀ : ℝ) : ℝ :=
  ∫ α in ((1 - α₀) / 2)..α₀, buchstabIntegral2DInner α₀ α / α

/-- Nonnegativity of `buchstabIntegral2DInner α₀ α` on the triangle `[(1 - α₀)/2, α₀]`. -/
theorem buchstabIntegral2DInner_nonneg {α₀ α : ℝ} (hα₀_lo : 1 / 3 < α₀) (hα₀_hi : α₀ < 1 / 2)
    (hα_lo : (1 - α₀) / 2 ≤ α) (hα_hi : α ≤ α₀) :
    0 ≤ buchstabIntegral2DInner α₀ α := by
  rw [buchstabIntegral2DInner]
  have hle : 1 - α₀ - α ≤ min α ((1 - α) / 2) := le_min (by linarith) (by linarith)
  refine intervalIntegral.integral_nonneg hle fun β hβ => ?_
  have hβ_pos : 0 < β := by linarith [hβ.1]
  have hnum_pos : 0 < 1 - α - β := by
    have h2 : β ≤ (1 - α) / 2 := hβ.2.trans (min_le_right _ _)
    linarith
  exact div_nonneg (buchstabOmega_pos (div_pos hnum_pos hβ_pos)).le (sq_nonneg β)

/-- Elementary upper bound on `buchstabIntegral2DInner α₀ α` using `ω(u) ≤ 1` for `u ≥ 1`. -/
theorem buchstabIntegral2DInner_le {α₀ α : ℝ} (hα₀_lo : 1 / 3 < α₀) (hα₀_hi : α₀ < 1 / 2)
    (hα_lo : (1 - α₀) / 2 ≤ α) (hα_hi : α ≤ α₀) :
    buchstabIntegral2DInner α₀ α ≤
      1 / (1 - α₀ - α) - 1 / min α ((1 - α) / 2) := by
  set b₁ : ℝ := 1 - α₀ - α
  set b₂ : ℝ := min α ((1 - α) / 2)
  have hb₁_pos : 0 < b₁ := by dsimp only [b₁]; linarith
  have hb₁₂ : b₁ ≤ b₂ := le_min (by linarith) (by linarith)
  have hb₂_hi : b₂ ≤ (1 - α) / 2 := min_le_right _ _
  have hint_lhs : IntervalIntegrable (fun β : ℝ => buchstabOmega ((1 - α - β) / β) / β ^ 2)
      volume b₁ b₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div ?_ (continuousOn_pow 2) (fun β hβ => ?_)
    · refine continuousOn_buchstabOmega.comp
        ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun β hβ => ?_) ?_
      · rw [Set.uIcc_of_le hb₁₂] at hβ; exact show β ≠ 0 by linarith [hβ.1]
      · intro β hβ
        rw [Set.uIcc_of_le hb₁₂] at hβ
        exact div_pos (by linarith [hβ.2, hb₂_hi]) (by linarith [hβ.1])
    · rw [Set.uIcc_of_le hb₁₂] at hβ
      exact pow_ne_zero 2 (by linarith [hβ.1])
  have hint_rhs : IntervalIntegrable (fun β : ℝ => 1 / β ^ 2) volume b₁ b₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (continuousOn_pow 2) fun β hβ => ?_
    rw [Set.uIcc_of_le hb₁₂] at hβ
    exact pow_ne_zero 2 (by linarith [hβ.1])
  have hmono : buchstabIntegral2DInner α₀ α ≤ ∫ β in b₁..b₂, 1 / β ^ 2 := by
    rw [buchstabIntegral2DInner]
    refine intervalIntegral.integral_mono_on hb₁₂ hint_lhs hint_rhs fun β hβ => ?_
    have hβ_pos : 0 < β := lt_of_lt_of_le hb₁_pos hβ.1
    have hu1 : 1 ≤ (1 - α - β) / β :=
      (one_le_div hβ_pos).mpr (by linarith [hβ.2.trans hb₂_hi])
    exact div_le_div_of_nonneg_right (buchstabOmega_le_one hu1) (sq_nonneg β)
  have hderiv : ∀ β ∈ Set.uIcc b₁ b₂, HasDerivAt (fun x : ℝ => -(1 / x)) (1 / β ^ 2) β := by
    intro β hβ
    rw [Set.uIcc_of_le hb₁₂] at hβ
    have hβ0 : β ≠ 0 := by linarith [hβ.1]
    have h1 := ((hasDerivAt_const β (1 : ℝ)).div (hasDerivAt_id β) hβ0).neg
    refine h1.congr_deriv ?_
    simp only [id]
    field_simp [hβ0]
    ring
  have heval : ∫ β in b₁..b₂, 1 / β ^ 2 = 1 / b₁ - 1 / b₂ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
    ring
  linarith

/-- Continuity of `α ↦ buchstabIntegral2DInner α₀ α / α` on `[(1 - α₀)/2, α₀]`. -/
private lemma continuousOn_buchstabIntegral2DInner_div {α₀ : ℝ}
    (hα₀_lo : 1 / 3 < α₀) (hα₀_hi : α₀ < 1 / 2) :
    ContinuousOn (fun α : ℝ => buchstabIntegral2DInner α₀ α / α)
      (Set.Icc ((1 - α₀) / 2) α₀) := by
  have hmin_cont : Continuous (fun α : ℝ => min α ((1 - α) / 2)) :=
    continuous_id.min ((continuous_const.sub continuous_id).div_const 2)
  have hinner : ContinuousOn (fun α : ℝ => buchstabIntegral2DInner α₀ α)
      (Set.Icc ((1 - α₀) / 2) α₀) := by
    set a₀ : ℝ := (1 - α₀) / 2
    let lo : ℝ → ℝ := fun α => 1 - α₀ - α
    let hi : ℝ → ℝ := fun α => min α ((1 - α) / 2)
    let len : ℝ → ℝ := fun α => hi α - lo α
    let F : ℝ → ℝ → ℝ := fun α s =>
      len α * (buchstabOmega ((1 - α - (lo α + s * len α)) / (lo α + s * len α)) /
        (lo α + s * len α) ^ 2)
    have hlo_cont : Continuous lo := continuous_const.sub continuous_id
    have hlen_cont : Continuous len := hmin_cont.sub hlo_cont
    have heq : Set.EqOn (fun α => buchstabIntegral2DInner α₀ α)
        (fun α => ∫ s in (0 : ℝ)..1, F α s) (Set.Icc a₀ α₀) := by
      intro α hα
      have hα1 : (1 - α₀) / 2 ≤ α := hα.1
      have hα2 : α ≤ α₀ := hα.2
      have hlen_nn : 0 ≤ len α := by
        dsimp only [len, hi, lo]
        have : 1 - α₀ - α ≤ min α ((1 - α) / 2) :=
          le_min (by linarith [hα1]) (by linarith [hα2])
        linarith
      rcases eq_or_lt_of_le hlen_nn with hlen0 | hlen_pos
      · have hhi_eq : hi α = lo α := by dsimp only [len] at hlen0; linarith
        change ∫ β in lo α..hi α, buchstabOmega ((1 - α - β) / β) / β ^ 2 = _
        rw [hhi_eq, intervalIntegral.integral_same]
        symm
        dsimp only
        rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : ℝ)) (fun s _ => by
          dsimp only [F]
          rw [← hlen0, zero_mul]), intervalIntegral.integral_zero]
      · change ∫ β in lo α..hi α, buchstabOmega ((1 - α - β) / β) / β ^ 2 = _
        have hcomp := intervalIntegral.integral_comp_mul_add
          (f := fun β : ℝ => buchstabOmega ((1 - α - β) / β) / β ^ 2)
          (a := (0 : ℝ)) (b := (1 : ℝ)) (c := len α) (d := lo α) hlen_pos.ne'
        have h1 : len α * 0 + lo α = lo α := by ring
        have h2 : len α * 1 + lo α = hi α := by dsimp only [len]; ring
        rw [h1, h2] at hcomp
        have h3 : (∫ β in lo α..hi α, buchstabOmega ((1 - α - β) / β) / β ^ 2) =
            len α * ∫ s in (0 : ℝ)..1,
              buchstabOmega ((1 - α - (len α * s + lo α)) / (len α * s + lo α)) /
                (len α * s + lo α) ^ 2 := by
          have := congrArg (fun x => len α * x) hcomp
          rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hlen_pos.ne', one_mul] at this
          exact this.symm
        rw [h3, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        dsimp only [F]
        rw [add_comm (lo α) (s * len α), mul_comm s (len α)]
    refine ContinuousOn.congr ?_ heq
    have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc a₀ α₀ ×ˢ Set.Icc (0 : ℝ) 1) := by
      have harg_pos : ∀ p ∈ Set.Icc a₀ α₀ ×ˢ Set.Icc (0 : ℝ) 1,
          0 < lo p.1 + p.2 * len p.1 ∧ 0 < 1 - p.1 - (lo p.1 + p.2 * len p.1) := by
        intro ⟨α, s⟩ ⟨hα, hs⟩
        have hα1 : (1 - α₀) / 2 ≤ α := hα.1
        have hα2 : α ≤ α₀ := hα.2
        have hlo_pos : 0 < lo α := by dsimp only [lo]; linarith
        have hhi_ge : lo α ≤ hi α := by
          dsimp only [lo, hi]
          exact le_min (by linarith) (by linarith)
        have hhi_le : hi α ≤ (1 - α) / 2 := min_le_right _ _
        have hpt_lo : lo α ≤ lo α + s * len α := by
          have : 0 ≤ s * len α := mul_nonneg hs.1 (by dsimp only [len]; linarith)
          linarith
        have hpt_hi : lo α + s * len α ≤ hi α := by
          have : s * len α ≤ 1 * len α :=
            mul_le_mul_of_nonneg_right hs.2 (by dsimp only [len]; linarith)
          dsimp only [len] at this ⊢
          linarith
        exact ⟨hlo_pos.trans_le hpt_lo, by linarith [hpt_hi.trans hhi_le]⟩
      have hβ_cont : Continuous (fun p : ℝ × ℝ => lo p.1 + p.2 * len p.1) :=
        (hlo_cont.comp continuous_fst).add (continuous_snd.mul (hlen_cont.comp continuous_fst))
      have hnum_cont : Continuous (fun p : ℝ × ℝ => 1 - p.1 - (lo p.1 + p.2 * len p.1)) :=
        (continuous_const.sub continuous_fst).sub hβ_cont
      refine ContinuousOn.mul (hlen_cont.comp continuous_fst).continuousOn ?_
      refine ContinuousOn.div ?_ (hβ_cont.pow 2).continuousOn fun p hp =>
        pow_ne_zero 2 (harg_pos p hp).1.ne'
      refine continuousOn_buchstabOmega.comp
        (hnum_cont.continuousOn.div hβ_cont.continuousOn fun p hp => (harg_pos p hp).1.ne') ?_
      intro p hp
      exact div_pos (harg_pos p hp).2 (harg_pos p hp).1
    have hK_compact : IsCompact (Set.Icc a₀ α₀ ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK_compact.exists_bound_of_continuousOn hF_cont
    intro α hα
    have hcont_at : ContinuousWithinAt
        (fun a : ℝ => ∫ s in Set.Ioc (0 : ℝ) 1, F a s) (Set.Icc a₀ α₀) α := by
      refine MeasureTheory.continuousWithinAt_of_dominated
        (bound := fun _ : ℝ => max B 0) (s := Set.Icc a₀ α₀) ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with a ha
        have hFa : ContinuousOn (F a) (Set.Icc 0 1) :=
          hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨ha, hs⟩
        exact (hFa.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [self_mem_nhdsWithin] with a ha
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hB (a, s) ⟨ha, Set.Ioc_subset_Icc_self hs⟩).trans (le_max_left B 0)
      · exact integrableOn_const (by simp)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun a ha => ⟨ha, Set.Ioc_subset_Icc_self hs⟩) α hα
    exact hcont_at.congr (fun a _ => intervalIntegral.integral_of_le zero_le_one)
      (intervalIntegral.integral_of_le zero_le_one)
  refine hinner.div continuousOn_id fun α hα => ?_
  exact show α ≠ 0 by linarith [hα.1]

/-- Nonnegativity of `buchstabIntegral2D α₀` for `1/3 < α₀ < 1/2`. -/
theorem buchstabIntegral2D_nonneg {α₀ : ℝ} (hα₀_lo : 1 / 3 < α₀) (hα₀_hi : α₀ < 1 / 2) :
    0 ≤ buchstabIntegral2D α₀ := by
  rw [buchstabIntegral2D]
  refine intervalIntegral.integral_nonneg (by linarith) fun α hα => ?_
  exact div_nonneg (buchstabIntegral2DInner_nonneg hα₀_lo hα₀_hi hα.1 hα.2) (by linarith [hα.1])

/-- **Closed-Form Upper Bound on the 2D Buchstab Sieve Loss Integral**: for `1/3 < α₀ < 1/2`,
`J(α₀) ≤ (1 / (1 - α₀)) * log (α₀ / (1 - 2 α₀)) - 2 * log (2 α₀ / (1 - α₀)) + 3 - 2 / (1 - α₀)`. -/
theorem buchstabIntegral2D_le_closed_form {α₀ : ℝ} (hα₀_lo : 1 / 3 < α₀) (hα₀_hi : α₀ < 1 / 2) :
    buchstabIntegral2D α₀ ≤
      (1 / (1 - α₀)) * Real.log (α₀ / (1 - 2 * α₀))
        - 2 * Real.log (2 * α₀ / (1 - α₀))
        + 3 - 2 / (1 - α₀) := by
  set c : ℝ := 1 - α₀
  have hc_lo : 1 / 2 < c := by dsimp only [c]; linarith
  have hc_hi : c < 2 / 3 := by dsimp only [c]; linarith
  have hc_pos : 0 < c := by linarith [hc_lo]
  have ha_le1 : c / 2 ≤ 1 / 3 := by linarith [hc_hi]
  have ha_le2 : (1 / 3 : ℝ) ≤ α₀ := hα₀_lo.le
  have hcont_lhs := continuousOn_buchstabIntegral2DInner_div hα₀_lo hα₀_hi
  have hint_lhs1 : IntervalIntegrable (fun α : ℝ => buchstabIntegral2DInner α₀ α / α)
      volume (c / 2) (1 / 3) :=
    (hcont_lhs.mono (by
      rw [Set.uIcc_of_le ha_le1]; exact Set.Icc_subset_Icc_right ha_le2)).intervalIntegrable
  have hint_lhs2 : IntervalIntegrable (fun α : ℝ => buchstabIntegral2DInner α₀ α / α)
      volume (1 / 3) α₀ :=
    (hcont_lhs.mono (by
      rw [Set.uIcc_of_le ha_le2]; exact Set.Icc_subset_Icc_left ha_le1)).intervalIntegrable
  have hsplit : buchstabIntegral2D α₀ =
      (∫ α in (c / 2)..(1 / 3 : ℝ), buchstabIntegral2DInner α₀ α / α) +
      (∫ α in (1 / 3 : ℝ)..α₀, buchstabIntegral2DInner α₀ α / α) := by
    rw [buchstabIntegral2D]
    exact (intervalIntegral.integral_add_adjacent_intervals hint_lhs1 hint_lhs2).symm
  -- Part 1: integral on `[c/2, 1/3]` where `min α ((1 - α)/2) = α`.
  have hint_rhs1 : IntervalIntegrable (fun α : ℝ => 1 / (α * (c - α)) - 1 / α ^ 2)
      volume (c / 2) (1 / 3) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      fun α hα => ?_).sub (continuousOn_const.div (continuousOn_pow 2) fun α hα => ?_)
    · rw [Set.uIcc_of_le ha_le1] at hα
      exact mul_ne_zero (show α ≠ 0 by linarith [hα.1]) (show c - α ≠ 0 by linarith [hα.2])
    · rw [Set.uIcc_of_le ha_le1] at hα
      exact pow_ne_zero 2 (by linarith [hα.1])
  have hpart1_le : ∫ α in (c / 2)..(1 / 3 : ℝ), buchstabIntegral2DInner α₀ α / α ≤
      ∫ α in (c / 2)..(1 / 3 : ℝ), (1 / (α * (c - α)) - 1 / α ^ 2) := by
    refine intervalIntegral.integral_mono_on ha_le1 hint_lhs1 hint_rhs1 fun α hα => ?_
    have hα_pos : 0 < α := by linarith [hα.1]
    have hmin : min α ((1 - α) / 2) = α := min_eq_left (by linarith [hα.2])
    have h1 := buchstabIntegral2DInner_le hα₀_lo hα₀_hi hα.1 (hα.2.trans ha_le2)
    rw [hmin] at h1
    have hdiv := div_le_div_of_nonneg_right h1 hα_pos.le
    refine hdiv.trans_eq ?_
    dsimp only [c]
    field_simp [hα_pos.ne', show 1 - α₀ - α ≠ 0 by linarith [hα.2]]
  have hderiv1 : ∀ α ∈ Set.uIcc (c / 2) (1 / 3 : ℝ),
      HasDerivAt (fun x : ℝ => (1 / c) * Real.log (x / (c - x)) + 1 / x)
        (1 / (α * (c - α)) - 1 / α ^ 2) α := by
    intro α hα
    rw [Set.uIcc_of_le ha_le1] at hα
    have hα0 : α ≠ 0 := by linarith [hα.1]
    have hcα0 : c - α ≠ 0 := by linarith [hα.2]
    have hd1 := (hasDerivAt_log_div_sub c α hα0 hcα0).const_mul (1 / c)
    have hd2 := (hasDerivAt_const α (1 : ℝ)).div (hasDerivAt_id α) hα0
    refine (hd1.add hd2).congr_deriv ?_
    simp only [id]
    field_simp [hc_pos.ne', hα0, hcα0]
    ring
  have hpart1_eval : ∫ α in (c / 2)..(1 / 3 : ℝ), (1 / (α * (c - α)) - 1 / α ^ 2) =
      (1 / c) * Real.log ((1 / 3 : ℝ) / (c - 1 / 3)) + 3 - 2 / c := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv1 hint_rhs1]
    have hzero : (c / 2) / (c - c / 2) = 1 := by
      have : c - c / 2 = c / 2 := by ring
      rw [this, div_self (by linarith)]
    rw [hzero, Real.log_one, mul_zero, zero_add]
    field_simp [hc_pos.ne']
  -- Part 2: integral on `[1/3, α₀]` where `min α ((1 - α)/2) = (1 - α)/2`.
  have hint_rhs2 : IntervalIntegrable (fun α : ℝ => 1 / (α * (c - α)) - 2 / (α * (1 - α)))
      volume (1 / 3) α₀ := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      fun α hα => ?_).sub
      (continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
        fun α hα => ?_)
    · rw [Set.uIcc_of_le ha_le2] at hα
      exact mul_ne_zero (show α ≠ 0 by linarith [hα.1]) (show c - α ≠ 0 by linarith [hα.2])
    · rw [Set.uIcc_of_le ha_le2] at hα
      exact mul_ne_zero (show α ≠ 0 by linarith [hα.1]) (show 1 - α ≠ 0 by linarith [hα.2])
  have hpart2_le : ∫ α in (1 / 3 : ℝ)..α₀, buchstabIntegral2DInner α₀ α / α ≤
      ∫ α in (1 / 3 : ℝ)..α₀, (1 / (α * (c - α)) - 2 / (α * (1 - α))) := by
    refine intervalIntegral.integral_mono_on ha_le2 hint_lhs2 hint_rhs2 fun α hα => ?_
    have hα_pos : 0 < α := by linarith [hα.1]
    have hmin : min α ((1 - α) / 2) = (1 - α) / 2 := min_eq_right (by linarith [hα.1])
    have h1 := buchstabIntegral2DInner_le hα₀_lo hα₀_hi (ha_le1.trans hα.1) hα.2
    rw [hmin] at h1
    have hdiv := div_le_div_of_nonneg_right h1 hα_pos.le
    refine hdiv.trans_eq ?_
    dsimp only [c]
    field_simp [hα_pos.ne', show 1 - α₀ - α ≠ 0 by linarith [hα.2],
      show 1 - α ≠ 0 by linarith [hα.2]]
  have hderiv2 : ∀ α ∈ Set.uIcc (1 / 3 : ℝ) α₀,
      HasDerivAt (fun x : ℝ => (1 / c) * Real.log (x / (c - x)) - 2 * Real.log (x / (1 - x)))
        (1 / (α * (c - α)) - 2 / (α * (1 - α))) α := by
    intro α hα
    rw [Set.uIcc_of_le ha_le2] at hα
    have hα0 : α ≠ 0 := by linarith [hα.1]
    have hcα0 : c - α ≠ 0 := by linarith [hα.2]
    have h1α0 : 1 - α ≠ 0 := by linarith [hα.2]
    have hd1 := (hasDerivAt_log_div_sub c α hα0 hcα0).const_mul (1 / c)
    have hd2 := (hasDerivAt_log_div_sub 1 α hα0 h1α0).const_mul 2
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [hc_pos.ne', hα0, hcα0, h1α0]
  have hpart2_eval : ∫ α in (1 / 3 : ℝ)..α₀, (1 / (α * (c - α)) - 2 / (α * (1 - α))) =
      (1 / c) * Real.log (α₀ / (1 - 2 * α₀))
        - (1 / c) * Real.log ((1 / 3 : ℝ) / (c - 1 / 3))
        - 2 * Real.log (2 * α₀ / c) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 hint_rhs2]
    have hcα : c - α₀ = 1 - 2 * α₀ := by dsimp only [c]; ring
    have h1α : 1 - α₀ = c := rfl
    have hlog_comb : Real.log (α₀ / c) - Real.log ((1 / 3 : ℝ) / (1 - 1 / 3)) =
        Real.log (2 * α₀ / c) := by
      rw [← Real.log_div (div_ne_zero (by linarith) hc_pos.ne') (by norm_num)]
      congr 1
      field_simp [hc_pos.ne']
      norm_num
    rw [hcα, h1α]
    linarith [hlog_comb]
  linarith

private lemma log_seventeen_sixths_le : Real.log (17 / 6 : ℝ) ≤ 21 / 20 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 21 / 20 by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h ⊢
  linarith

private lemma two_mul_sub_div_add_le_log {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) / (t + 1) ≤ Real.log t := by
  let g : ℝ → ℝ := fun x => Real.log x - 2 * (x - 1) / (x + 1)
  have hmono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · refine (Real.continuousOn_log.mono fun x hx =>
        Set.mem_compl_singleton_iff.mpr (by linarith [Set.mem_Ici.mp hx])).sub ?_
      exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
        (continuousOn_id.add continuousOn_const) fun x hx =>
          show x + 1 ≠ 0 by linarith [Set.mem_Ici.mp hx]
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
      have hx1 : x + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
      have hd1 : HasDerivAt Real.log (1 / x) x := by simpa [one_div] using Real.hasDerivAt_log hx0
      have hd2 : HasDerivAt (fun y : ℝ => 2 * (y - 1) / (y + 1)) (4 / (x + 1) ^ 2) x := by
        have h := (((hasDerivAt_id x).sub_const 1).const_mul 2).div
          ((hasDerivAt_id x).add_const 1) hx1
        refine h.congr_deriv ?_
        simp only [id]
        ring
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hx1 : x + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
      have hd1 : HasDerivAt Real.log (1 / x) x := by
        simpa [one_div] using Real.hasDerivAt_log hx_pos.ne'
      have hd2 : HasDerivAt (fun y : ℝ => 2 * (y - 1) / (y + 1)) (4 / (x + 1) ^ 2) x := by
        have h := (((hasDerivAt_id x).sub_const 1).const_mul 2).div
          ((hasDerivAt_id x).add_const 1) hx1
        refine h.congr_deriv ?_
        simp only [id]
        ring
      have hd : HasDerivAt g (1 / x - 4 / (x + 1) ^ 2) x := hd1.sub hd2
      rw [hd.deriv]
      have heq : 1 / x - 4 / (x + 1) ^ 2 = (x - 1) ^ 2 / (x * (x + 1) ^ 2) := by
        field_simp [hx_pos.ne', hx1]
        ring
      rw [heq]
      positivity
  have h0 : g 1 = 0 := by simp [g]
  have hle : g 1 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  dsimp only [g] at hle h0
  linarith

/-- **Verified BHP 2D Buchstab Sieve Loss Budget**: at the extended Huxley Type II threshold
`α₀ = 17/40` (corresponding to `θ = 21/40`), `J(17/40) < 3/5`. -/
theorem buchstabIntegral2D_bhp_lt_three_fifths :
    buchstabIntegral2D (17 / 40) < 3 / 5 := by
  have h1 := buchstabIntegral2D_le_closed_form (α₀ := 17 / 40) (by norm_num) (by norm_num)
  have hlog_hi : Real.log ((17 / 40 : ℝ) / (1 - 2 * (17 / 40))) ≤ 21 / 20 := by
    have : (17 / 40 : ℝ) / (1 - 2 * (17 / 40)) = 17 / 6 := by norm_num
    rw [this]
    exact log_seventeen_sixths_le
  have hlog_lo : (22 / 57 : ℝ) ≤ Real.log (2 * (17 / 40 : ℝ) / (1 - 17 / 40)) := by
    have : 2 * (17 / 40 : ℝ) / (1 - 17 / 40) = 34 / 23 := by norm_num
    rw [this]
    have h := two_mul_sub_div_add_le_log (show (1 : ℝ) ≤ 34 / 23 by norm_num)
    norm_num at h ⊢
    linarith
  have hnorm : (1 : ℝ) / (1 - 17 / 40) = 40 / 23 := by norm_num
  have hconst : (3 : ℝ) - 2 / (1 - 17 / 40) = -11 / 23 := by norm_num
  rw [hnorm] at h1
  linarith

/-- Strict positivity of the BHP 2D Buchstab sieve margin: `2/5 < 1 - J(17/40)`. -/
theorem one_sub_buchstabIntegral2D_bhp_pos :
    (2 / 5 : ℝ) < 1 - buchstabIntegral2D (17 / 40) := by
  linarith [buchstabIntegral2D_bhp_lt_three_fifths]

/-! ## Section 3: Short-Interval Sieve-to-Prime-Counting Assembly & Prime-Gap Transfer -/

/-- Exact bridge between `HarmanSieveCore.sift` on `shortIntervalWeightedSet x θ` and the
prime-counting difference `π(⌊x⌋₊) - π(⌊x - x^θ⌋₊)`. -/
theorem shortInterval_sift_eq_primeCounting_sub {x θ : ℝ} (hx : 1 ≤ x) {z : ℕ}
    (ha : 1 ≤ ⌊x - x ^ θ⌋₊) (hz : z ≤ ⌊x - x ^ θ⌋₊ + 1) (hb : ⌊x⌋₊ < z * z) :
    sift (shortIntervalWeightedSet x θ) z =
      (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x - x ^ θ⌋₊ : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hfl_le : ⌊x - x ^ θ⌋₊ ≤ ⌊x⌋₊ :=
    Nat.floor_mono (sub_le_self x (Real.rpow_pos_of_pos hx0 θ).le)
  have hws : shortIntervalWeightedSet x θ =
      WeightedSet.ofFinset (Finset.Ioc ⌊x - x ^ θ⌋₊ ⌊x⌋₊) := rfl
  rw [hws, sift_ofFinset_prime_detection (Finset.Ioc ⌊x - x ^ θ⌋₊ ⌊x⌋₊) z]
  · have hcard : ((Finset.Ioc ⌊x - x ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime).card =
        Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x - x ^ θ⌋₊ :=
      Nat.card_primes_Ioc_eq_primeCounting_sub hfl_le
    rw [hcard, Nat.cast_sub (Nat.monotone_primeCounting hfl_le)]
  · intro n hn
    rw [Finset.mem_Ioc] at hn
    omega

/-- Explicit sifting level `z = ⌊√x⌋₊ + 1` for short intervals `(x - x^θ, x]` with
`θ ≤ 3/4` and `x ≥ 16`: verifies all three prime-detection inequalities. -/
theorem exists_sift_level_for_shortInterval {x θ : ℝ} (hx : 16 ≤ x)
    (hθ34 : θ ≤ 3 / 4) :
    let z : ℕ := ⌊Real.sqrt x⌋₊ + 1
    1 ≤ ⌊x - x ^ θ⌋₊ ∧ z ≤ ⌊x - x ^ θ⌋₊ + 1 ∧ ⌊x⌋₊ < z * z := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hquarter : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    have h1 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h16, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by norm_num) hx (by norm_num)
  have hx34 : x ^ (3 / 4 : ℝ) ≤ x / 2 := by
    have hprod : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
      rw [← Real.rpow_add hx0]
      norm_num
    have hpos34 : 0 ≤ x ^ (3 / 4 : ℝ) := by positivity
    nlinarith
  have hxθ_le : x ^ θ ≤ x / 2 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 hθ34).trans hx34
  have hsqrt_le : Real.sqrt x ≤ x / 4 := by
    have hsq : (Real.sqrt x) ^ 2 ≤ (x / 4) ^ 2 := by
      rw [Real.sq_sqrt hx0.le]
      nlinarith
    exact le_of_sq_le_sq hsq (by linarith)
  have hsub_ge : Real.sqrt x + 4 ≤ x - x ^ θ := by linarith [hxθ_le, hsqrt_le]
  have hsub_nn : 0 ≤ x - x ^ θ := by linarith [hsub_ge, Real.sqrt_nonneg x]
  have hfl_ge_one : 1 ≤ ⌊x - x ^ θ⌋₊ :=
    (Nat.le_floor_iff hsub_nn).mpr (by rw [Nat.cast_one]; linarith [hsub_ge, Real.sqrt_nonneg x])
  have hfl_sqrt_le : ⌊Real.sqrt x⌋₊ ≤ ⌊x - x ^ θ⌋₊ :=
    Nat.floor_mono (by linarith [hsub_ge])
  have hfl_lt_sq : ⌊x⌋₊ < (⌊Real.sqrt x⌋₊ + 1) * (⌊Real.sqrt x⌋₊ + 1) := by
    have hlt : Real.sqrt x < (⌊Real.sqrt x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
    have hsq : x < ((⌊Real.sqrt x⌋₊ : ℝ) + 1) * ((⌊Real.sqrt x⌋₊ : ℝ) + 1) := by
      have := mul_lt_mul_of_pos hlt hlt (Real.sqrt_pos.mpr hx0) (by positivity)
      rwa [Real.mul_self_sqrt hx0.le] at this
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    exact_mod_cast (hfl_le.trans_lt hsq)
  exact ⟨hfl_ge_one, Nat.add_le_add_right hfl_sqrt_le 1, hfl_lt_sq⟩

/-- **Short-Interval Prime-Counting Lower Bound from Harman's Sieve**: combines
`shortInterval_harman_sift_lower_bound` with exact prime detection to bound
`π(⌊x⌋₊) - π(⌊x - x^θ⌋₊)` from below. -/
theorem shortInterval_primeCounting_lower_bound_of_harman_sieve {x θ : ℝ}
    (hx : 16 ≤ x) (hθ0 : 0 < θ) (hθ34 : θ ≤ 3 / 4)
    {E₁ E₂ E₃ : ℝ} {M w₁ w₂ : ℕ}
    (hw₂₁ : w₂ ≤ w₁) (hw₁z : w₁ ≤ ⌊Real.sqrt x⌋₊ + 1) (hM : HarmanSieveCore.primorial w₁ ≤ M)
    (G₁ : Finset ℕ) (hG₁ : G₁ ⊆ primesIn w₁ (⌊Real.sqrt x⌋₊ + 1))
    (G₂ : ℕ → Finset ℕ) (hG₂ : ∀ p, G₂ p ⊆ primesIn w₂ p)
    (hII₁ : |(∑ p ∈ G₁, sift ((shortIntervalWeightedSet x θ).dilate p) p) -
              (x ^ θ / x) * (∑ p ∈ G₁, sift ((longIntervalWeightedSet x).dilate p) p)| ≤ E₁)
    (hII₂ : HasTypeIIBound (shortIntervalWeightedSet x θ) (longIntervalWeightedSet x)
              (x ^ θ / x) (primesIn w₁ (⌊Real.sqrt x⌋₊ + 1) \ G₁) E₂)
    (hII₃ : |(∑ p ∈ primesIn w₁ (⌊Real.sqrt x⌋₊ + 1) \ G₁,
                ∑ q ∈ G₂ p, sift ((shortIntervalWeightedSet x θ).dilate (p * q)) q) -
              (x ^ θ / x) * (∑ p ∈ primesIn w₁ (⌊Real.sqrt x⌋₊ + 1) \ G₁,
                ∑ q ∈ G₂ p, sift ((longIntervalWeightedSet x).dilate (p * q)) q)| ≤ E₃) :
    let z : ℕ := ⌊Real.sqrt x⌋₊ + 1
    (x ^ θ / x) * (sift (longIntervalWeightedSet x) z -
        ∑ p ∈ primesIn w₁ z \ G₁,
          ∑ q ∈ primesIn w₂ p \ G₂ p,
            sift ((longIntervalWeightedSet x).dilate (p * q)) q) -
        (2 * (M : ℝ) + E₁ + E₂ + E₃)
      ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x - x ^ θ⌋₊ : ℝ) := by
  have ⟨ha, hz, hb⟩ := exists_sift_level_for_shortInterval hx hθ34
  have hsift := shortInterval_sift_eq_primeCounting_sub (by linarith) ha hz hb
  have hlb := shortInterval_harman_sift_lower_bound (by linarith) hθ0 (by linarith)
    hw₂₁ hw₁z hM G₁ hG₁ G₂ hG₂ hII₁ hII₂ hII₃
  linarith

/-- **Asymptotic Sieve-Density Margin Assembly**: if short-interval sifting at level
`z = ⌊√x⌋₊ + 1` admits a Harman minorant comparison against `longIntervalWeightedSet x` with
density margin `δ` and error `E(x) ≤ (δ/2) x^θ / log x` for all `x ≥ X₀`,
then `(δ/2) x^θ / log x ≤ π(⌊x⌋₊) - π(⌊x - x^θ⌋₊)` for all `x ≥ max X₀ 16`. -/
theorem shortInterval_primeCounting_of_sieve_density_margin {θ δ X₀ : ℝ}
    (hθ34 : θ ≤ 3 / 4)
    (R_B E : ℝ → ℝ)
    (hminor : ∀ x : ℝ, X₀ ≤ x →
      (x ^ θ / x) * (sift (longIntervalWeightedSet x) (⌊Real.sqrt x⌋₊ + 1) - R_B x) - E x ≤
        sift (shortIntervalWeightedSet x θ) (⌊Real.sqrt x⌋₊ + 1))
    (hmain : ∀ x : ℝ, X₀ ≤ x →
      δ * (x / Real.log x) ≤ sift (longIntervalWeightedSet x) (⌊Real.sqrt x⌋₊ + 1) - R_B x)
    (herr : ∀ x : ℝ, X₀ ≤ x → E x ≤ (δ / 2) * x ^ θ / Real.log x) :
    ∀ x : ℝ, max X₀ 16 ≤ x →
      (δ / 2) * x ^ θ / Real.log x ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x - x ^ θ⌋₊ : ℝ) := by
  intro x hx
  have hxX₀ : X₀ ≤ x := (le_max_left X₀ 16).trans hx
  have hx16 : 16 ≤ x := (le_max_right X₀ 16).trans hx
  have hx_pos : 0 < x := by linarith
  have hratio_nn : 0 ≤ x ^ θ / x := div_nonneg (Real.rpow_pos_of_pos hx_pos θ).le hx_pos.le
  have ⟨ha, hz, hb⟩ := exists_sift_level_for_shortInterval hx16 hθ34
  have hsift := shortInterval_sift_eq_primeCounting_sub (by linarith) ha hz hb
  have h1 := hminor x hxX₀
  have h2 := mul_le_mul_of_nonneg_left (hmain x hxX₀) hratio_nn
  have h3 := herr x hxX₀
  have hmul : (x ^ θ / x) * (δ * (x / Real.log x)) = δ * x ^ θ / Real.log x := by
    field_simp [hx_pos.ne']
  have hhalf : δ * x ^ θ / Real.log x - δ / 2 * x ^ θ / Real.log x =
      δ / 2 * x ^ θ / Real.log x := by ring
  rw [hsift] at h1
  rw [hmul] at h2
  linarith

/-- Backward short-interval prime existence from any short-interval prime density lower bound. -/
theorem exists_prime_Ioc_sub_rpow_of_density {θ c X₀ : ℝ}
    (hc : 0 < c) (hX₀ : 2 ≤ X₀)
    (hdens : ∀ x : ℝ, X₀ ≤ x →
      c * x ^ θ / Real.log x ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x - x ^ θ⌋₊ : ℝ)) :
    ∀ x : ℝ, X₀ ≤ x → ∃ p : ℕ, p.Prime ∧ x - x ^ θ < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  intro x hx
  have hx2 : 2 ≤ x := hX₀.trans hx
  have hx_pos : 0 < x := by linarith
  have hfl_le : ⌊x - x ^ θ⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (sub_le_self x (by positivity))
  have hpos_lhs : 0 < c * x ^ θ / Real.log x :=
    div_pos (mul_pos hc (Real.rpow_pos_of_pos hx_pos θ)) (Real.log_pos (by linarith))
  have hdiff_pos : 0 < (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x - x ^ θ⌋₊ : ℝ) :=
    hpos_lhs.trans_le (hdens x hx)
  have hlt : Nat.primeCounting ⌊x - x ^ θ⌋₊ < Nat.primeCounting ⌊x⌋₊ := by
    exact_mod_cast sub_pos.mp hdiff_pos
  have hcard_pos : 0 < ((Finset.Ioc ⌊x - x ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime).card := by
    rw [Nat.card_primes_Ioc_eq_primeCounting_sub hfl_le]
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  exact ⟨p, hp.2, Nat.lt_of_floor_lt hp.1.1, (Nat.le_floor_iff hx_pos.le).mp hp.1.2⟩

/-- Forward short-interval prime existence in `(u, u + 2 u^θ]` from any short-interval prime
density lower bound at exponent `θ ∈ (0, 1]`. -/
theorem exists_prime_Ioc_add_two_mul_rpow_of_density {θ c X₀ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hc : 0 < c) (hX₀ : 2 ≤ X₀)
    (hdens : ∀ x : ℝ, X₀ ≤ x →
      c * x ^ θ / Real.log x ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x - x ^ θ⌋₊ : ℝ)) :
    ∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∀ u : ℝ, X₁ ≤ u →
      ∃ p : ℕ, p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ u + 2 * u ^ θ := by
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt
  · refine ⟨2, le_rfl, fun u hu => ?_⟩
    have hu_nn : 0 ≤ u := by linarith
    have hfl_ne : ⌊u⌋₊ ≠ 0 := by
      have h1 : 1 ≤ ⌊u⌋₊ := (Nat.le_floor_iff hu_nn).mpr (by rw [Nat.cast_one]; linarith)
      omega
    obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊u⌋₊ hfl_ne
    refine ⟨p, hp, ?_, ?_⟩
    · exact (Nat.lt_floor_add_one u).trans_le (by exact_mod_cast Nat.succ_le_of_lt hgt)
    · have hp_le : (p : ℝ) ≤ 2 * (⌊u⌋₊ : ℝ) := by exact_mod_cast hle
      rw [Real.rpow_one]
      linarith [Nat.floor_le hu_nn]
  · have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ_lt
    set X₁ : ℝ := max X₀ ((2 : ℝ) ^ (1 / (1 - θ)))
    refine ⟨X₁, hX₀.trans (le_max_left _ _), fun u hu => ?_⟩
    have huX₀ : X₀ ≤ u := (le_max_left _ _).trans hu
    have hu_pow : (2 : ℝ) ^ (1 / (1 - θ)) ≤ u := (le_max_right _ _).trans hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_two (hX₀.trans huX₀)
    have h2u_le : 2 * u ^ θ ≤ u := by
      have h1 : (2 : ℝ) ≤ u ^ (1 - θ) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / (1 - θ))) ^ (1 - θ) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel h1mθ.ne',
                Real.rpow_one]
          _ ≤ u ^ (1 - θ) := Real.rpow_le_rpow (by positivity) hu_pow h1mθ.le
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hu_pos θ).le
      rwa [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one] at h2
    set x : ℝ := u + 2 * u ^ θ
    have hx_ge : X₀ ≤ x := huX₀.trans (le_add_of_nonneg_right (by positivity))
    have hx_le : x ≤ 2 * u := by dsimp only [x]; linarith
    have h2rpow_lt : (2 : ℝ) ^ θ < 2 := by
      calc (2 : ℝ) ^ θ < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hθ_lt
        _ = 2 := Real.rpow_one 2
    have hxrpow_lt : x ^ θ < 2 * u ^ θ := by
      calc x ^ θ ≤ (2 * u) ^ θ := Real.rpow_le_rpow (by positivity) hx_le hθ0.le
        _ = (2 : ℝ) ^ θ * u ^ θ := Real.mul_rpow (by norm_num) hu_pos.le
        _ < 2 * u ^ θ := mul_lt_mul_of_pos_right h2rpow_lt (Real.rpow_pos_of_pos hu_pos θ)
    obtain ⟨p, hp, hgt, hle⟩ :=
      exists_prime_Ioc_sub_rpow_of_density hc hX₀ hdens x hx_ge
    exact ⟨p, hp, by dsimp only [x] at hgt; linarith, hle⟩

/-- Consecutive prime-gap asymptotic `p_{n+1} - p_n = O(p_n^θ)` from any short-interval prime
density lower bound at exponent `θ ∈ (0, 1]`. -/
theorem nth_prime_gap_isBigO_of_density {θ c X₀ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hc : 0 < c) (hX₀ : 2 ≤ X₀)
    (hdens : ∀ x : ℝ, X₀ ≤ x →
      c * x ^ θ / Real.log x ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x - x ^ θ⌋₊ : ℝ)) :
    (fun n : ℕ => ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) ^ θ) := by
  obtain ⟨X₁, _, hprime⟩ := exists_prime_Ioc_add_two_mul_rpow_of_density hθ0 hθ1 hc hX₀ hdens
  refine Asymptotics.IsBigO.of_bound 2 ?_
  rw [Filter.eventually_atTop]
  refine ⟨⌈X₁⌉₊, fun n hn => ?_⟩
  have hn_le_nth : n ≤ Nat.nth Nat.Prime n := by
    have h2 := Nat.add_two_le_nth_prime n
    omega
  have hu_ge : X₁ ≤ (Nat.nth Nat.Prime n : ℝ) :=
    (Nat.le_ceil X₁).trans (by exact_mod_cast hn.trans hn_le_nth)
  obtain ⟨p, hp, hgt, hle⟩ := hprime (Nat.nth Nat.Prime n : ℝ) hu_ge
  have hgt_nat : Nat.nth Nat.Prime n < p := by exact_mod_cast hgt
  have hsucc_le : Nat.nth Nat.Prime (n + 1) ≤ p :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hgt_nat
  have hnth_le : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_self n)).le
  have hgap_le : ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤
      2 * (Nat.nth Nat.Prime n : ℝ) ^ θ := by
    rw [Nat.cast_sub hnth_le]
    have hp_ge : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsucc_le
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hgap_le

/-- Uniform global consecutive prime-gap bound `p_{n+1} - p_n ≤ C p_n^θ` for all `n : ℕ` from
any short-interval prime density lower bound at exponent `θ ∈ (0, 1]`. -/
theorem exists_nth_prime_gap_le_rpow_of_density {θ c X₀ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hc : 0 < c) (hX₀ : 2 ≤ X₀)
    (hdens : ∀ x : ℝ, X₀ ≤ x →
      c * x ^ θ / Real.log x ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x - x ^ θ⌋₊ : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤
        C * (Nat.nth Nat.Prime n : ℝ) ^ θ := by
  have hO := nth_prime_gap_isBigO_of_density hθ0 hθ1 hc hX₀ hdens
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C₀, hC₀⟩ := hO
  rw [Filter.eventually_atTop] at hC₀
  obtain ⟨n₀, hn₀⟩ := hC₀
  let g : ℕ → ℝ := fun k => ((Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k : ℕ) : ℝ)
  let B : ℝ := ∑ k ∈ Finset.range n₀, g k
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  refine ⟨max C₀ B + 1, by positivity, fun n => ?_⟩
  have h1_base : (1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    have h2 := (Nat.prime_nth_prime n).two_le
    exact_mod_cast (by omega : 1 ≤ Nat.nth Nat.Prime n)
  have h1_rpow : (1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) ^ θ := by
    calc (1 : ℝ) = (Nat.nth Nat.Prime n : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (Nat.nth Nat.Prime n : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le h1_base hθ0.le
  have hrpow_nn : 0 ≤ (Nat.nth Nat.Prime n : ℝ) ^ θ := by linarith
  by_cases hn : n₀ ≤ n
  · have htail := hn₀ n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrpow_nn] at htail
    have hC₀_le : C₀ ≤ max C₀ B + 1 := (le_max_left C₀ B).trans (le_add_of_nonneg_right zero_le_one)
    exact htail.trans (mul_le_mul_of_nonneg_right hC₀_le hrpow_nn)
  · have hmem : n ∈ Finset.range n₀ := Finset.mem_range.mpr (lt_of_not_ge hn)
    have hle_B : g n ≤ B := Finset.single_le_sum (f := g) (fun k _ => Nat.cast_nonneg _) hmem
    have hB_le : B ≤ max C₀ B + 1 := (le_max_right C₀ B).trans (le_add_of_nonneg_right zero_le_one)
    calc g n ≤ B * 1 := by linarith
      _ ≤ B * (Nat.nth Nat.Prime n : ℝ) ^ θ := mul_le_mul_of_nonneg_left h1_rpow hB_nn
      _ ≤ (max C₀ B + 1) * (Nat.nth Nat.Prime n : ℝ) ^ θ :=
        mul_le_mul_of_nonneg_right hB_le hrpow_nn

/-! ## Section 4: BHP Sieve Parameter Budget & Unconditional Realizations -/

/-- The Baker–Harman–Pintz short-interval exponent `θ = 21 / 40 = 0.525`. -/
@[expose] noncomputable def bhpTheta : ℝ := 21 / 40

/-- Comparison of the Baker–Harman–Pintz exponent `θ = 21/40 = 0.525` with the classical
milestones `1/2 < 21/40 < 11/20 < 7/12 < 1`. -/
theorem bhpTheta_lt_eleven_twentieths :
    (1 / 2 : ℝ) < bhpTheta ∧ bhpTheta < 11 / 20 ∧ (11 / 20 : ℝ) < 7 / 12 ∧ (7 / 12 : ℝ) < 1 := by
  have hθ : bhpTheta = 21 / 40 := rfl
  rw [hθ]
  norm_num

/-- **Type I and Type II Range Verification at `θ = 21/40 = 0.525`**:
Specializes `shortInterval_typeI_typeII_ranges` to `bhpTheta`, verifying the exact admissible
intervals for Type I (`[0, 21/40)`), MVT Type II (`(19/40, 21/40)`), extended Huxley Type II
(`(17/40, 23/40)`), and Watt fourth-moment (`[0, 19/160]`), together with nesting of the Type II
ranges and symmetry `α ↔ 1 - α`. -/
theorem bhp_typeI_typeII_ranges :
    (∀ α : ℝ, 0 ≤ α → α < 21 / 40 → IsTypeIAdmissible bhpTheta α) ∧
    (∀ α : ℝ, 19 / 40 < α → α < 21 / 40 → IsTypeIIMVTAdmissible bhpTheta α) ∧
    (∀ α : ℝ, 17 / 40 < α → α < 23 / 40 → IsTypeIIExtendedAdmissible bhpTheta α) ∧
    (∀ α : ℝ, 0 ≤ α → α ≤ 19 / 160 → IsWattAdmissible bhpTheta α) ∧
    (∀ α : ℝ, IsTypeIIMVTAdmissible bhpTheta α → IsTypeIIExtendedAdmissible bhpTheta α) ∧
    (∀ α : ℝ, IsTypeIIMVTAdmissible bhpTheta α ↔ IsTypeIIMVTAdmissible bhpTheta (1 - α)) := by
  have hθ : bhpTheta = 21 / 40 := rfl
  obtain ⟨hI, hMVT, hExt, hWatt, hNest, hSymm⟩ :=
    shortInterval_typeI_typeII_ranges (θ := bhpTheta) (by rw [hθ]; norm_num)
  refine ⟨?_, ?_, ?_, ?_, hNest, hSymm⟩
  · intro α h1 h2; exact hI α h1 (by rw [hθ]; exact h2)
  · intro α h1 h2; exact hMVT α (by rw [hθ]; linarith) (by rw [hθ]; exact h2)
  · intro α h1 h2; exact hExt α (by rw [hθ]; linarith) (by rw [hθ]; linarith)
  · intro α h1 h2; exact hWatt α h1 (by rw [hθ]; linarith)

/-- **Verified BHP Sieve Parameter Budget**: bundles the exact arithmetic admissibility ranges
at `θ = 21/40`, the forward-interval scaling inequality `3^(21/40) < 2`, the 1D Buchstab
extended Type II mass `I₁(17/40, 1/2) < 1/3`, and the strict 2D Buchstab sieve margin
`2/5 < 1 - J(17/40)`. -/
theorem bhp_sieve_parameter_budget :
    (∀ α : ℝ, 0 ≤ α → α < 21 / 40 → IsTypeIAdmissible bhpTheta α) ∧
    (∀ α : ℝ, 19 / 40 < α → α < 21 / 40 → IsTypeIIMVTAdmissible bhpTheta α) ∧
    (∀ α : ℝ, 17 / 40 < α → α < 23 / 40 → IsTypeIIExtendedAdmissible bhpTheta α) ∧
    (∀ α : ℝ, 0 ≤ α → α ≤ 19 / 160 → IsWattAdmissible bhpTheta α) ∧
    (3 : ℝ) ^ bhpTheta < 2 ∧
    buchstabIntegral1D (17 / 40) (1 / 2) < 1 / 3 ∧
    (2 / 5 : ℝ) < 1 - buchstabIntegral2D (17 / 40) := by
  obtain ⟨hI, hMVT, hExt, hWatt, _, _⟩ := bhp_typeI_typeII_ranges
  refine ⟨hI, hMVT, hExt, hWatt, ?_, buchstabIntegral1D_bhp_extended_lt_one_third,
    one_sub_buchstabIntegral2D_bhp_pos⟩
  have hθ : bhpTheta = 21 / 40 := rfl
  rw [hθ]
  have hpow : ((3 : ℝ) ^ ((21 : ℝ) / 40)) ^ (40 : ℕ) < (2 : ℝ) ^ (40 : ℕ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ ((21 : ℝ) / 40)) 40,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hexp : ((21 : ℝ) / 40) * (40 : ℕ) = (21 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 40 (by norm_num) hpow

/-- **Unconditional Short-Interval Prime-Counting Lower Bound for `θ ∈ (7/12, 1]`**:
proved under standard Lean axioms from Heath-Brown's unconditional short-interval prime asymptotic
(`Nat.heathBrownShortIntervalPrimeAsymptotic`). -/
theorem shortInterval_primeCounting_lower_bound_of_seven_twelfths_lt {θ : ℝ}
    (hθ_lo : 7 / 12 < θ) (hθ_hi : θ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      c * x ^ θ / Real.log x ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x - x ^ θ⌋₊ : ℝ) := by
  have hAsymp := Nat.isShortIntervalPrimeAsymptotic_of_seven_twelfths_lt hθ_lo hθ_hi
  obtain ⟨X₁, _, hbound⟩ := hAsymp (1 / 2) (by norm_num)
  rcases eq_or_lt_of_le hθ_hi with rfl | hθ_lt
  · refine ⟨1 / 4, by norm_num, max (2 * X₁) 4, by linarith [le_max_right (2 * X₁) 4],
      fun x hx => ?_⟩
    have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
    have hx_half : X₁ ≤ x / 2 := by linarith [(le_max_left (2 * X₁) 4).trans hx]
    have hlog_half : 0 < Real.log (x / 2) := Real.log_pos (by linarith)
    have hlog_le : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
    have hb := hbound (x / 2) hx_half (x / 2) (Real.rpow_one (x / 2)).le le_rfl
    have hlow : (1 / 2 : ℝ) * ((x / 2) / Real.log (x / 2)) ≤
        (((Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + x / 2⌋₊).filter Nat.Prime).card : ℝ) := by
      linarith [(abs_le.mp hb).1]
    have hsum_half : x / 2 + x / 2 = x := by ring
    have hfl_half : ⌊x / 2⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith : x / 2 ≤ x)
    rw [hsum_half, Nat.card_primes_Ioc_eq_primeCounting_sub hfl_half,
      Nat.cast_sub (Nat.monotone_primeCounting hfl_half)] at hlow
    have hzero : ⌊x - x ^ (1 : ℝ)⌋₊ = 0 := by rw [Real.rpow_one, sub_self, Nat.floor_zero]
    rw [hzero, Nat.primeCounting_zero, Nat.cast_zero, sub_zero, Real.rpow_one]
    have hmono_log : (x / 2) / Real.log x ≤ (x / 2) / Real.log (x / 2) :=
      div_le_div_of_nonneg_left (by linarith) hlog_half hlog_le
    have hpi_nn : (0 : ℝ) ≤ (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) := Nat.cast_nonneg _
    have hq : 1 / 4 * x / Real.log x = (1 / 2 : ℝ) * ((x / 2) / Real.log x) := by ring
    rw [hq]
    linarith [hpi_nn, hmono_log, hlow]
  · have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ_lt
    set X₂ : ℝ := (2 : ℝ) ^ (1 / (1 - θ))
    set X₀ : ℝ := max (max (2 * X₁) X₂) 4
    refine ⟨(2 : ℝ) ^ (-θ) / 2, by positivity, X₀, by linarith [le_max_right (max (2 * X₁) X₂) 4],
      fun x hx => ?_⟩
    have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
    have hxX₁ : 2 * X₁ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
    have hxX₂ : X₂ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
    have hx_pos : 0 < x := by linarith
    have hxθ_le_half : x ^ θ ≤ x / 2 := by
      have h1 : (2 : ℝ) ≤ x ^ (1 - θ) := by
        calc (2 : ℝ) = X₂ ^ (1 - θ) := by
              dsimp only [X₂]
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel h1mθ.ne',
                Real.rpow_one]
          _ ≤ x ^ (1 - θ) := Real.rpow_le_rpow (by positivity) hxX₂ h1mθ.le
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hx_pos θ).le
      rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one] at h2
      linarith
    set y : ℝ := x - x ^ θ
    have hy_ge_half : x / 2 ≤ y := by dsimp only [y]; linarith
    have hy_ge_X₁ : X₁ ≤ y := by linarith
    have hy_ge_2 : 2 ≤ y := by linarith
    have hy_le_x : y ≤ x := sub_le_self x (by positivity)
    have hy_pos : 0 < y := by linarith
    have hyθ_le_xθ : y ^ θ ≤ x ^ θ := Real.rpow_le_rpow hy_pos.le hy_le_x (by linarith)
    have hyθ_le_y : y ^ θ ≤ y := by
      calc y ^ θ ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ_hi
        _ = y := Real.rpow_one y
    have hy_add_le_x : y + y ^ θ ≤ x := by dsimp only [y]; linarith
    have hb := hbound y hy_ge_X₁ (y ^ θ) le_rfl hyθ_le_y
    have hlow : (1 / 2 : ℝ) * (y ^ θ / Real.log y) ≤
        (((Finset.Ioc ⌊y⌋₊ ⌊y + y ^ θ⌋₊).filter Nat.Prime).card : ℝ) := by
      linarith [(abs_le.mp hb).1]
    have hfl_sub : ⌊y⌋₊ ≤ ⌊y + y ^ θ⌋₊ :=
      Nat.floor_mono (by linarith [Real.rpow_pos_of_pos hy_pos θ])
    have hfl_top : ⌊y + y ^ θ⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hy_add_le_x
    rw [Nat.card_primes_Ioc_eq_primeCounting_sub hfl_sub,
      Nat.cast_sub (Nat.monotone_primeCounting hfl_sub)] at hlow
    have hpi_mono : (Nat.primeCounting ⌊y + y ^ θ⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.monotone_primeCounting hfl_top
    have hyθ_ge : (2 : ℝ) ^ (-θ) * x ^ θ ≤ y ^ θ := by
      calc (2 : ℝ) ^ (-θ) * x ^ θ = (x / 2) ^ θ := by
            rw [div_eq_inv_mul, Real.mul_rpow (by norm_num) hx_pos.le,
              Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
        _ ≤ y ^ θ := Real.rpow_le_rpow (by positivity) hy_ge_half (by linarith)
    have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hlog_le : Real.log y ≤ Real.log x := Real.log_le_log hy_pos hy_le_x
    have hquot : (2 : ℝ) ^ (-θ) * x ^ θ / Real.log x ≤ y ^ θ / Real.log y :=
      (div_le_div_of_nonneg_right hyθ_ge (Real.log_pos (by linarith)).le).trans
        (div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le)
    have hgoal : (2 : ℝ) ^ (-θ) / 2 * x ^ θ / Real.log x ≤
        (1 / 2 : ℝ) * (y ^ θ / Real.log y) := by
      have : (2 : ℝ) ^ (-θ) / 2 * x ^ θ / Real.log x =
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (-θ) * x ^ θ / Real.log x) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hquot (by norm_num)
    linarith

/-- **Unconditional Consecutive Prime-Gap Bound for `θ > 7/12`**: proved under standard Lean
axioms via `shortInterval_primeCounting_lower_bound_of_seven_twelfths_lt` and
`nth_prime_gap_isBigO_of_density`. -/
theorem nth_prime_gap_isBigO_of_seven_twelfths_lt {θ : ℝ} (hθ : 7 / 12 < θ) :
    (fun n : ℕ => ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) ^ θ) := by
  rcases le_or_gt θ 1 with hθ1 | hθ_gt1
  · obtain ⟨c, hc, X₀, hX₀, hdens⟩ :=
      shortInterval_primeCounting_lower_bound_of_seven_twelfths_lt hθ hθ1
    exact nth_prime_gap_isBigO_of_density (by linarith) hθ1 hc hX₀ hdens
  · obtain ⟨c, hc, X₀, hX₀, hdens⟩ :=
      shortInterval_primeCounting_lower_bound_of_seven_twelfths_lt (θ := 1) (by norm_num) le_rfl
    refine (nth_prime_gap_isBigO_of_density zero_lt_one le_rfl hc hX₀ hdens).trans ?_
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
    have h1 : (1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
      have h2 := (Nat.prime_nth_prime n).two_le
      exact_mod_cast (by omega : 1 ≤ Nat.nth Nat.Prime n)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le h1 hθ_gt1.le

/-! ## Non-Vacuity Witnesses (Private / Unnamed) -/

/-- Non-vacuity witness for `shortInterval_sift_eq_primeCounting_sub` and
`exists_sift_level_for_shortInterval` at `x = 16`, `θ = 21/40`, `z = 5`. -/
example :
    sift (shortIntervalWeightedSet 16 bhpTheta) (⌊Real.sqrt 16⌋₊ + 1) =
      (Nat.primeCounting ⌊(16 : ℝ)⌋₊ : ℝ) -
        (Nat.primeCounting ⌊(16 : ℝ) - (16 : ℝ) ^ bhpTheta⌋₊ : ℝ) := by
  have hθ : bhpTheta = 21 / 40 := rfl
  have ⟨ha, hz, hb⟩ := exists_sift_level_for_shortInterval (x := 16) (θ := bhpTheta)
    le_rfl (by rw [hθ]; norm_num)
  exact shortInterval_sift_eq_primeCounting_sub (by norm_num) ha hz hb

/-- Non-degenerate witness for `harman_role_reversal_minorant` on distinct weighted sets
`A ≠ B`, nontrivial scaling `λ = 1/2`, two-term signed decomposition `I = {0, 1}`, and
strictly positive remainders, role-reversal gap `M_-(B) > R_-(B)`, and error terms. -/
example :
    let A := WeightedSet.ofFinset (Finset.Ioc 10 22)
    let B := WeightedSet.ofFinset (Finset.Ioc 10 30)
    let I : Finset ℕ := {0, 1}
    let c : ℕ → ℝ := fun i => if i = 0 then 1 else -1
    let R_pos : WeightedSet → ℝ := fun X => sift (X.dilate 6) 2
    let R_neg : WeightedSet → ℝ := fun X => sift (X.dilate 3) 2
    let M_neg : WeightedSet → ℝ := fun X => sift (X.dilate 3) 2 + 2
    let E : ℕ → ℝ := fun i => if i = 0 then 2 else 1
    A ≠ B ∧ 0 < R_pos A ∧ 0 < R_neg A ∧ R_neg B < M_neg B ∧
      ((1 : ℝ) / 2) * (sift B 5 - R_pos B - (M_neg B - R_neg B)) -
          (∑ i ∈ I, |c i| * E i) - (1 / 2) ≤
        sift A 5 := by
  intro A B I c R_pos R_neg M_neg E
  let T : ℕ → WeightedSet → ℝ := fun i X => if i = 0 then sift X 2 else sift (X.dilate 2) 2
  have hsift2 : ∀ S : Finset ℕ,
      sift (WeightedSet.ofFinset S) 2 = ((S.filter (0 < ·)).card : ℝ) := by
    intro S
    rw [sift_ofFinset_eq_card]
    congr 2
    ext n
    simp [isSifted_of_le_two le_rfl]
  have hdil : ∀ (S : Finset ℕ) (d : ℕ),
      (WeightedSet.ofFinset S).dilate d =
        WeightedSet.ofFinset ((S.filter (d ∣ ·)).image (· / d)) := fun _ _ => rfl
  have hA2 : sift A 2 = 12 := by rw [hsift2]; norm_cast
  have hB2 : sift B 2 = 20 := by rw [hsift2]; norm_cast
  have hA2d : sift (A.dilate 2) 2 = 6 := by rw [hdil, hsift2]; norm_cast
  have hB2d : sift (B.dilate 2) 2 = 10 := by rw [hdil, hsift2]; norm_cast
  have hA3d : sift (A.dilate 3) 2 = 4 := by rw [hdil, hsift2]; norm_cast
  have hB3d : sift (B.dilate 3) 2 = 7 := by rw [hdil, hsift2]; norm_cast
  have hA6d : sift (A.dilate 6) 2 = 2 := by rw [hdil, hsift2]; norm_cast
  have hdecomp : ∀ X : WeightedSet,
      sift X 5 = (∑ i ∈ I, c i * T i X) + R_pos X - R_neg X := by
    intro X
    have h1 := buchstab_identity X (by norm_num : 2 ≤ 5)
    have h2 := buchstab_identity (X.dilate 3) (by norm_num : 2 ≤ 3)
    have hp25 : primesIn 2 5 = {2, 3} := by
      ext p
      simp only [mem_primesIn, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, h2p, hp5⟩
        interval_cases p
        · exact Or.inl rfl
        · exact Or.inr rfl
        · norm_num at hp
      · rintro (rfl | rfl) <;> norm_num
    have hp23 : primesIn 2 3 = {2} := by
      ext p
      simp only [mem_primesIn, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, h2p, hp3⟩; interval_cases p; rfl
      · rintro rfl; norm_num
    rw [hp25, Finset.sum_pair (by norm_num)] at h1
    rw [hp23, Finset.sum_singleton, dilate_dilate X (by norm_num) (by norm_num)] at h2
    have hsum : ∑ i ∈ I, c i * T i X = sift X 2 - sift (X.dilate 2) 2 := by
      simp [I, c, T]
      ring
    dsimp only [R_pos, R_neg]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hAB
    have h12 : (12 : ℝ) = 20 := by rw [← hA2, hAB, hB2]
    norm_num at h12
  · dsimp only [R_pos]; linarith
  · dsimp only [R_neg]; linarith
  · dsimp only [R_neg, M_neg]; linarith
  · refine harman_role_reversal_minorant I A B 5 (1 / 2) (1 / 2) c T R_pos R_neg M_neg E
      (hdecomp A) (hdecomp B) ?_ ?_ ?_
    · dsimp only [R_pos]; linarith
    · intro i hi
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp only [T, E, ↓reduceIte, hA2, hB2]; norm_num
      · simp only [T, E, one_ne_zero, ↓reduceIte, hA2d, hB2d]; norm_num
    · dsimp only [R_neg, M_neg]; rw [hA3d, hB3d]; norm_num

end PaperLib.NumberTheory.Sieve.Harman.BHPAssembly
