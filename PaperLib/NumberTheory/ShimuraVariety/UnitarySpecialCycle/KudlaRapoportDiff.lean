/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.KudlaRapoportDegree
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KudlaRapoportMultiplicity
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalInertWhittaker
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalRamifiedWhittaker
public import PaperLib.NumberTheory.UnitaryShimura.WhittakerValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Kudla–Rapoport Derivative Identities and Whittaker Multiplicity Matching

Develops the local Kudla–Rapoport derivative identity comparing central derivatives of local
Hermitian/Siegel–Eisenstein representation densities and confluent hypergeometric Whittaker
functions with non-Archimedean local arithmetic intersection multiplicities on integral unitary
Rapoport–Zink models, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Local Hermitian and Split Representation-Density Central Derivatives**: Defines the central
   negative `s`-derivative `localHermitianDensityDeriv p k = -deriv (localSiegelDensityFn p k) 0`
   and the analytic split-prime representation density `localSplitDensityFn p k s`. Proves exact
   `s = 0` central derivative matching (`hasDerivAt_localSplitDensityFn_zero`,
   `neg_deriv_localSplitDensityFn_zero_eq_sum_divisors_log`,
   `localHermitianDensityDeriv_eq_log_mul_krInertMult`), one-step valuation recurrence, closed-form
   second-order geometric identity, sharp two-sided bounds, and the global prime-power derivative
   sum formula `krInertFiniteDegree_eq_sum_localHermitianDensityDeriv`.
2. **Archimedean Confluent Whittaker Central Values and Derivatives**: Synthesizes the positive-
   and negative-index archimedean confluent Whittaker central values and derivatives at
   `s₀ = (n - 1) / 2`, evaluates the low-rank cases `n = 1, 2`, proves the exact integral identity
   `upperIncompleteGamma_zero_eq_expIntegralOne` identifying `Γ(0, t) = E₁(t)` for all `t > 0`,
   and deduces `archWhittaker_one_neg_eq_expIntegralOne` matching `W_m(0, v)` (`m < 0`) with the
   Kudla exponential integral `E₁(4π |m| v)`.
3. **Unified Split, Inert, and Ramified Local Whittaker Derivative Trichotomy**: Unifies the
   split, inert, and ramified local Whittaker theorems across every rational prime `p`
   (`krLocalWhittakerWeight_eq_krQuadDensity_all_primes`), establishing the complete three-regime
   piecewise classification and exact prime-power partial Chebyshev sums.
4. **Rapoport–Zink Jet Multiplicity Matching and Cutoff Stabilization**: Proves that for any
   constant CM-subgroup jet cutoff `ν ≡ ν₀`, the averaged Serre–Tate Frobenius valuation sum
   `jetAvg` and `frobeniusValuationSum` coincide identically with the uniform Kudla–Rapoport
   finite jet pairing `krUniformFiniteJet` (`jetAvg_eq_krUniformFiniteJet_const_cutoff`), and
   combines this with prime-power cutoff stabilization at `K_ord`.

## Main definitions

* `localHermitianDensityDeriv`: central negative `s`-derivative
  `-deriv (localSiegelDensityFn p k) 0`.
* `localSplitDensityFn`: `p`-adic analytic split-prime representation density `∑_{j=0}^k p^(-j s)`.

## Main results

* `hasDerivAt_localSplitDensityFn_zero`, `neg_deriv_localSplitDensityFn_zero_eq_sum_divisors_log`:
  exact analytic split-prime representation-density central derivative matching `∑_{d ∣ p^k} log d`.
* `localHermitianDensityDeriv_eq_log_mul_krInertMult`,
  `localHermitianDensityDeriv_eq_krInertFiniteDegree_prime_pow`,
  `localHermitianDensityDeriv_recurrence`, `localHermitianDensityDeriv_closed_form`,
  `localHermitianDensityDeriv_bounds`, `krInertFiniteDegree_eq_sum_localHermitianDensityDeriv`:
  local and global Siegel–Eisenstein central derivative matching.
* `upperIncompleteGamma_zero_eq_expIntegralOne`, `archWhittaker_one_neg_eq_expIntegralOne`,
  `archWhittaker_central_value_and_deriv_pos`, `archWhittaker_asymptotic_dichotomy`:
  archimedean confluent Whittaker central values, derivatives, and `E₁` identification.
* `krLocalWhittakerWeight_eq_krQuadDensity_all_primes`,
  `krLocalWhittakerWeight_prime_trichotomy`, `sum_Icc_krLocalWhittakerWeight_all_primes`:
  unified all-prime split/inert/ramified local Whittaker derivative trichotomy.
* `frobeniusValuationSum_eq_krUniformFiniteJet_const_cutoff`,
  `jetAvg_eq_krUniformFiniteJet_const_cutoff`,
  `jetAvg_const_cutoff_stabilization_bridge`:
  exact integral-model jet multiplicity matching and cutoff stabilization.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.
* B. Howard, *Complex multiplication cycles and Kudla–Rapoport divisors*, Ann. of Math. (2)
  **176** (2012), no. 2, 1097–1171.
* G. Shimura, *Confluent hypergeometric functions on tube domains*, Math. Ann. **260** (1982),
  no. 3, 269–302.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
-/

public noncomputable section

open Asymptotics Finset Filter MeasureTheory NumberField
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KudlaRapoportMultiplicity
open QuasiCanonicalModuli (krUniformFiniteJet)
open scoped BigOperators Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaRapoportDiff

/-! ### 1. Local Hermitian and Split Representation-Density Central Derivatives -/

section LocalDensityDerivative

/-- Central negative `s`-derivative `-∂_s|_{s=0} α_p(p^k; s)` of the local inert Hermitian
Siegel–Eisenstein representation density `localSiegelDensityFn p k`. -/
@[expose]
def localHermitianDensityDeriv (p k : ℕ) : ℝ :=
  -deriv (localSiegelDensityFn p k) 0

/-- Analytic `p`-adic split-prime local representation density `∑_{j=0}^k p^(-j s)`, evaluating
`localSplitDensityPoly k` at `X = p^(-s)`. -/
@[expose]
def localSplitDensityFn (p k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (p : ℝ) ^ (-((j : ℝ) * s))

/-- Value at `s = 0` of `localSplitDensityFn p k` recovers `k + 1`. -/
@[simp]
theorem localSplitDensityFn_zero_arg (p k : ℕ) :
    localSplitDensityFn p k 0 = (k : ℝ) + 1 := by
  simp only [localSplitDensityFn, mul_zero, neg_zero, Real.rpow_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

/-- Value at `s = 0` of `localSplitDensityFn p k` agrees with `krSplitMult k` and the polynomial
evaluation `Polynomial.eval 1 (localSplitDensityPoly k)`. -/
theorem localSplitDensityFn_zero_eq_krSplitMult (p k : ℕ) :
    localSplitDensityFn p k 0 = (krSplitMult k : ℝ) ∧
      localSplitDensityFn p k 0 = Polynomial.eval 1 (localSplitDensityPoly k) := by
  have h1 : ((k : ℝ) + 1) = (krSplitMult k : ℝ) := by
    change ((k : ℝ) + 1) = (((k + 1 : ℕ) : ℝ))
    push_cast
    ring
  rw [localSplitDensityFn_zero_arg, h1, eval_one_localSplitDensityPoly]
  exact ⟨rfl, rfl⟩

/-- **Analytic Split-Prime Representation-Density Central Derivative**: for `0 < p` and `k : ℕ`,
`localSplitDensityFn p k` has derivative `-(log p * krSplitLogDerivMult k)` at `s = 0`. -/
theorem hasDerivAt_localSplitDensityFn_zero {p : ℕ} (hp : 0 < p) (k : ℕ) :
    HasDerivAt (localSplitDensityFn p k) (-(Real.log (p : ℝ) * (krSplitLogDerivMult k : ℝ))) 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hterm :
      ∀ j ∈ Finset.range (k + 1),
        HasDerivAt (fun s : ℝ ↦ (p : ℝ) ^ (-((j : ℝ) * s)))
          (-((j : ℝ) * Real.log (p : ℝ))) 0 := fun j _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -((j : ℝ) * s)) (-(j : ℝ)) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).const_mul (-(j : ℝ))
      have heq : (fun s : ℝ ↦ -((j : ℝ) * s)) = fun s : ℝ ↦ (-(j : ℝ)) * s := by
        ext s
        ring
      rw [heq]
      simpa using h
    convert HasDerivAt.const_rpow hp_pos hlin using 1
    simp only [mul_zero, neg_zero, Real.rpow_zero]
    ring
  have hsum := HasDerivAt.fun_sum hterm
  have hval :
      ∑ j ∈ Finset.range (k + 1), -((j : ℝ) * Real.log (p : ℝ)) =
        -(Real.log (p : ℝ) * (krSplitLogDerivMult k : ℝ)) := by
    have hsplit : (krSplitLogDerivMult k : ℝ) = ∑ j ∈ Finset.range (k + 1), (j : ℝ) := by
      change (((∑ j ∈ Finset.range (k + 1), j : ℕ) : ℝ)) = _
      push_cast
      rfl
    rw [hsplit, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hval] at hsum
  exact hsum

/-- **Split-Prime Central Derivative vs. Divisor-Logarithm Sum**: for every prime `p` and `k : ℕ`,
`-deriv (localSplitDensityFn p k) 0 = ∑_{d ∣ p^k} log d = log p * (k(k+1)/2)`. -/
theorem neg_deriv_localSplitDensityFn_zero_eq_sum_divisors_log {p k : ℕ} (hp : p.Prime) :
    -deriv (localSplitDensityFn p k) 0 = ∑ d ∈ (p ^ k).divisors, Real.log (d : ℝ) ∧
      -deriv (localSplitDensityFn p k) 0 =
        Real.log (p : ℝ) * Polynomial.eval 1 (Polynomial.derivative (localSplitDensityPoly k)) := by
  have hd : deriv (localSplitDensityFn p k) 0 = -(Real.log (p : ℝ) * (krSplitLogDerivMult k : ℝ)) :=
    (hasDerivAt_localSplitDensityFn_zero hp.pos k).deriv
  rw [hd, neg_neg, sum_divisors_log_prime_pow hp, eval_one_deriv_localSplitDensityPoly]
  exact ⟨rfl, rfl⟩

/-- **Local Inert Kudla–Rapoport Derivative Identity**: for every `0 < p` and `k : ℕ`,
`localHermitianDensityDeriv p k = log p * krInertMult p k`. -/
theorem localHermitianDensityDeriv_eq_log_mul_krInertMult {p : ℕ} (hp : 0 < p) (k : ℕ) :
    localHermitianDensityDeriv p k = Real.log (p : ℝ) * (krInertMult p k : ℝ) := by
  rw [localHermitianDensityDeriv, deriv_localSiegelDensityFn_zero hp k, neg_neg]

/-- Base valuation evaluation `localHermitianDensityDeriv p 0 = log p` for `0 < p`. -/
@[simp]
theorem localHermitianDensityDeriv_zero_val {p : ℕ} (hp : 0 < p) :
    localHermitianDensityDeriv p 0 = Real.log (p : ℝ) := by
  rw [localHermitianDensityDeriv_eq_log_mul_krInertMult hp 0, krInertMult_zero, Nat.cast_one,
    mul_one]

/-- Prime-power identification with `krInertFiniteDegree (p ^ k)` and the algebraic polynomial
derivative `Polynomial.eval 1 (Polynomial.derivative (localSiegelDensityPoly p k))`. -/
theorem localHermitianDensityDeriv_eq_krInertFiniteDegree_prime_pow {p k : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) :
    localHermitianDensityDeriv p k = krInertFiniteDegree (p ^ k) ∧
      localHermitianDensityDeriv p k =
        Real.log (p : ℝ) *
          Polynomial.eval 1 (Polynomial.derivative (localSiegelDensityPoly p k)) := by
  have hbase := localHermitianDensityDeriv_eq_log_mul_krInertMult hp.pos k
  have hfin : krInertFiniteDegree (p ^ k) = Real.log (p : ℝ) * (krInertMult p k : ℝ) := by
    change krFiniteDegree (fun q j ↦ (krInertMult q j : ℝ)) (p ^ k) = _
    exact krFiniteDegree_prime_pow (fun q j ↦ (krInertMult q j : ℝ)) hp hk
  rw [hbase, hfin, eval_one_deriv_localSiegelDensityPoly]
  exact ⟨rfl, rfl⟩

/-- **One-Step Valuation Recurrence** for the local Hermitian representation-density derivative:
`localHermitianDensityDeriv p (k + 1) = p * localHermitianDensityDeriv p k + (k + 2) * log p`. -/
theorem localHermitianDensityDeriv_recurrence {p : ℕ} (hp : 0 < p) (k : ℕ) :
    localHermitianDensityDeriv p (k + 1) =
      (p : ℝ) * localHermitianDensityDeriv p k + ((k : ℝ) + 2) * Real.log (p : ℝ) := by
  rw [localHermitianDensityDeriv_eq_log_mul_krInertMult hp (k + 1),
    localHermitianDensityDeriv_eq_log_mul_krInertMult hp k, krInertMult_succ]
  push_cast
  ring

/-- **Second-Order Closed-Form Geometric Identity** for `localHermitianDensityDeriv p k`:
`(p - 1)² * (-α'_p(p^k; 0)) = (p^(k + 2) - (k + 2) p + (k + 1)) * log p`. -/
theorem localHermitianDensityDeriv_closed_form {p : ℕ} (hp : 0 < p) (k : ℕ) :
    ((p : ℝ) - 1) ^ 2 * localHermitianDensityDeriv p k =
      ((p : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * (p : ℝ) + ((k : ℝ) + 1)) * Real.log (p : ℝ) := by
  have hz :
      ((p : ℝ) - 1) ^ 2 * (krInertMult p k : ℝ) =
        (p : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * (p : ℝ) + ((k : ℝ) + 1) := by
    exact_mod_cast sub_one_sq_mul_krInertMult p k
  rw [localHermitianDensityDeriv_eq_log_mul_krInertMult hp k]
  calc
    ((p : ℝ) - 1) ^ 2 * (Real.log (p : ℝ) * (krInertMult p k : ℝ))
        = (((p : ℝ) - 1) ^ 2 * (krInertMult p k : ℝ)) * Real.log (p : ℝ) := by ring
    _ = ((p : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * (p : ℝ) + ((k : ℝ) + 1)) * Real.log (p : ℝ) := by
          rw [hz]

/-- **Sharp Two-Sided Bounds** for the local Hermitian representation-density derivative at any
prime `p` and valuation `k`: `(k + 1) log p ≤ -α'_p(p^k; 0) ≤ (p^(k+2)/(p-1)²) log p ≤ 4 p^k log p`.
-/
theorem localHermitianDensityDeriv_bounds {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((k : ℝ) + 1) * Real.log (p : ℝ) ≤ localHermitianDensityDeriv p k ∧
      localHermitianDensityDeriv p k ≤
        ((p : ℝ) ^ (k + 2) / ((p : ℝ) - 1) ^ 2) * Real.log (p : ℝ) ∧
      ((p : ℝ) ^ (k + 2) / ((p : ℝ) - 1) ^ 2) * Real.log (p : ℝ) ≤
        4 * (p : ℝ) ^ k * Real.log (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hden_pos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
  have hlow : ((k : ℝ) + 1) * Real.log (p : ℝ) ≤ localHermitianDensityDeriv p k := by
    rw [localHermitianDensityDeriv_eq_log_mul_krInertMult hp.pos k, mul_comm (Real.log (p : ℝ))]
    have hle : ((k : ℝ) + 1) ≤ (krInertMult p k : ℝ) := by
      have hn : k + 1 ≤ krInertMult p k := krSplitMult_le_krInertMult p k
      exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right hle hlog_nn
  have hmid :
      localHermitianDensityDeriv p k ≤
        ((p : ℝ) ^ (k + 2) / ((p : ℝ) - 1) ^ 2) * Real.log (p : ℝ) := by
    have hcf := localHermitianDensityDeriv_closed_form hp.pos k
    have hlin : (0 : ℝ) ≤ ((k : ℝ) + 2) * (p : ℝ) - ((k : ℝ) + 1) := by nlinarith
    have hmul_le :
        ((p : ℝ) - 1) ^ 2 * localHermitianDensityDeriv p k ≤ (p : ℝ) ^ (k + 2) * Real.log (p : ℝ) :=
      by
        rw [hcf]
        have hsub :
            (p : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * (p : ℝ) + ((k : ℝ) + 1) ≤ (p : ℝ) ^ (k + 2) := by
          linarith
        exact mul_le_mul_of_nonneg_right hsub hlog_nn
    have hdiv := (le_div_iff₀' hden_pos).mpr hmul_le
    simpa [mul_div_right_comm] using hdiv
  have htop :
      ((p : ℝ) ^ (k + 2) / ((p : ℝ) - 1) ^ 2) * Real.log (p : ℝ) ≤
        4 * (p : ℝ) ^ k * Real.log (p : ℝ) := by
    have hquad : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hpow : (p : ℝ) ^ (k + 2) / ((p : ℝ) - 1) ^ 2 ≤ 4 * (p : ℝ) ^ k := by
      rw [div_le_iff₀ hden_pos, pow_add]
      have hpk_nn : (0 : ℝ) ≤ (p : ℝ) ^ k := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right hpow hlog_nn
  exact ⟨hlow, hmid, htop⟩

/-- **Global Prime-Power Kudla–Rapoport Derivative Sum Identity**: for every `m : ℕ`, the global
inert finite Kudla–Rapoport degree equals the exact sum over `p ∣ m` of the local central
Siegel–Eisenstein representation-density derivatives `localHermitianDensityDeriv p (v_p(m))`. -/
theorem krInertFiniteDegree_eq_sum_localHermitianDensityDeriv (m : ℕ) :
    krInertFiniteDegree m =
      ∑ p ∈ m.primeFactors, localHermitianDensityDeriv p (m.factorization p) := by
  change ∑ p ∈ m.primeFactors, Real.log (p : ℝ) * (krInertMult p (m.factorization p) : ℝ) = _
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_pos : 0 < p := (Nat.mem_primeFactors.mp hp).1.pos
  exact (localHermitianDensityDeriv_eq_log_mul_krInertMult hp_pos _).symm

/-- Exact coprime additivity of the global local-derivative sum over `m.primeFactors`. -/
theorem sum_localHermitianDensityDeriv_mul_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) :
    ∑ p ∈ (m * n).primeFactors, localHermitianDensityDeriv p ((m * n).factorization p) =
      (∑ p ∈ m.primeFactors, localHermitianDensityDeriv p (m.factorization p)) +
        ∑ p ∈ n.primeFactors, localHermitianDensityDeriv p (n.factorization p) := by
  rw [← krInertFiniteDegree_eq_sum_localHermitianDensityDeriv (m * n),
    ← krInertFiniteDegree_eq_sum_localHermitianDensityDeriv m,
    ← krInertFiniteDegree_eq_sum_localHermitianDensityDeriv n]
  exact krFiniteDegree_mul_coprime (fun p k ↦ (krInertMult p k : ℝ)) hm hn hcop

end LocalDensityDerivative

/-! ### 2. Archimedean Confluent Whittaker Central Values, Derivatives, and `E₁` Identity -/

section ArchimedeanWhittakerDerivative

/-- **Exact Identification `Γ(0, t) = E₁(t)`**: for every `t > 0`, the upper incomplete Gamma
function `_root_.UnitaryShimura.upperIncompleteGamma 0 t` equals the Kudla exponential integral
`expIntegralOne t`. -/
theorem upperIncompleteGamma_zero_eq_expIntegralOne {t : ℝ} (ht : 0 < t) :
    _root_.UnitaryShimura.upperIncompleteGamma 0 t = expIntegralOne t := by
  rw [_root_.UnitaryShimura.upperIncompleteGamma_def, expIntegralOne_eq_integral_Ioi ht]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
  rw [zero_sub, Real.rpow_neg_one, div_eq_inv_mul]

/-- **Positive-Index Archimedean Confluent Whittaker Central Value and Derivative**: for `n ≥ 1`,
`m > 0`, and `v > 0`, `archWhittaker n m s₀ v = 1`, complex-differentiability holds at
`s₀ = (n - 1) / 2`, and the central derivative equals the finite binomial-Gamma sum. -/
theorem archWhittaker_central_value_and_deriv_pos {n : ℕ} (hn : 1 ≤ n) {m v : ℝ} (hm : 0 < m)
    (hv : 0 < v) :
    _root_.UnitaryShimura.archWhittaker n m (((n : ℂ) - 1) / 2) v = 1 ∧
      DifferentiableAt ℂ (fun s ↦ _root_.UnitaryShimura.archWhittaker n m s v) (((n : ℂ) - 1) / 2) ∧
      deriv (fun s ↦ _root_.UnitaryShimura.archWhittaker n m s v) (((n : ℂ) - 1) / 2) =
        ∑ j ∈ Finset.Icc 1 (n - 1),
          (Nat.choose (n - 1) j : ℂ) * Complex.Gamma j / (4 * Real.pi * m * v : ℂ) ^ j := by
  have hfun :
      (fun s : ℂ ↦ _root_.UnitaryShimura.archWhittaker n m s v) =
        fun s : ℂ ↦ _root_.UnitaryShimura.whittakerW n m s v :=
    funext fun s ↦ _root_.UnitaryShimura.archWhittaker_of_nonneg n hm.le s v
  rw [_root_.UnitaryShimura.archWhittaker_of_nonneg n hm.le, hfun]
  exact ⟨_root_.UnitaryShimura.whittakerW_at_s0 n m v,
    _root_.UnitaryShimura.differentiableAt_whittakerW_at_s0 hm hv,
    _root_.UnitaryShimura.deriv_whittakerW_at_s0 hn hm hv⟩

/-- Low-rank central Whittaker derivative evaluations at `n = 1` (`s₀ = 0`, vanishing) and `n = 2`
(`s₀ = 1 / 2`, inverse-linear `1 / (4π m v)`). -/
theorem archWhittaker_central_deriv_low_rank {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    deriv (fun s ↦ _root_.UnitaryShimura.archWhittaker 1 m s v) 0 = 0 ∧
      deriv (fun s ↦ _root_.UnitaryShimura.archWhittaker 2 m s v) (1 / 2) =
        1 / (4 * Real.pi * m * v : ℂ) := by
  have h1 := (archWhittaker_central_value_and_deriv_pos (n := 1) le_rfl hm hv).2.2
  have h2 := (archWhittaker_central_value_and_deriv_pos (n := 2) (by decide) hm hv).2.2
  constructor
  · simpa using h1
  · have hs2 : (((2 : ℕ) : ℂ) - 1) / 2 = (1 / 2 : ℂ) := by norm_num
    rw [hs2] at h2
    simpa [Complex.Gamma_one] using h2

/-- **Negative-Index Archimedean Confluent Whittaker Central Value and Decay**: for `n ≥ 1`,
`m < 0`, and `v > 0`, `archWhittaker n m s₀ v = Γ(1 - n, 4π |m| v)`, is complex-differentiable at
`s₀ = (n - 1) / 2`, and obeys the exponential upper bound `(4π |m| v)^(-n) e^(-4π |m| v)`. -/
theorem archWhittaker_central_neg_incomplete_gamma {n : ℕ} (hn : 1 ≤ n) {m v : ℝ} (hm : m < 0)
    (hv : 0 < v) :
    _root_.UnitaryShimura.archWhittaker n m (((n : ℂ) - 1) / 2) v =
        (_root_.UnitaryShimura.upperIncompleteGamma (1 - (n : ℝ)) (4 * Real.pi * |m| * v) : ℂ) ∧
      DifferentiableAt ℂ (fun s ↦ _root_.UnitaryShimura.archWhittaker n m s v) (((n : ℂ) - 1) / 2) ∧
      ‖_root_.UnitaryShimura.archWhittaker n m (((n : ℂ) - 1) / 2) v‖ ≤
        (4 * Real.pi * |m| * v) ^ (-(n : ℝ)) * Real.exp (-(4 * Real.pi * |m| * v)) := by
  have hfun :
      (fun s : ℂ ↦ _root_.UnitaryShimura.archWhittaker n m s v) =
        fun s : ℂ ↦ _root_.UnitaryShimura.whittakerWNeg n m s v :=
    funext fun s ↦ _root_.UnitaryShimura.archWhittaker_of_neg n hm s v
  have hval := _root_.UnitaryShimura.whittakerWNeg_at_s0 hn hm hv
  have hdiff := _root_.UnitaryShimura.differentiableAt_whittakerWNeg_at_s0 hn hm hv
  have hm_abs : 0 < |m| := abs_pos.mpr hm.ne
  have hz : 0 < 4 * Real.pi * |m| * v := by positivity
  have hle := _root_.UnitaryShimura.abs_upperIncompleteGamma_le (a := 1 - (n : ℝ))
    (x := 4 * Real.pi * |m| * v) (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]) hz
  rw [show (1 - (n : ℝ) - 1) = -(n : ℝ) by ring] at hle
  rw [_root_.UnitaryShimura.archWhittaker_of_neg n hm, hfun]
  refine ⟨hval, hdiff, ?_⟩
  rw [hval, Complex.norm_real, Real.norm_eq_abs]
  exact hle

/-- **Rank-1 Negative-Index Whittaker–Kudla Green Bridge**: for every `m < 0` and `v > 0`, the
central archimedean Whittaker value `archWhittaker 1 m 0 v` equals the Kudla Green exponential
integral `expIntegralOne (4π |m| v)`. -/
theorem archWhittaker_one_neg_eq_expIntegralOne {m v : ℝ} (hm : m < 0) (hv : 0 < v) :
    _root_.UnitaryShimura.archWhittaker 1 m 0 v =
      (expIntegralOne (4 * Real.pi * |m| * v) : ℂ) := by
  have hm_abs : 0 < |m| := abs_pos.mpr hm.ne
  have hz : 0 < 4 * Real.pi * |m| * v := by positivity
  have h := (archWhittaker_central_neg_incomplete_gamma (n := 1) le_rfl hm hv).1
  simp only [Nat.cast_one, sub_self, zero_div] at h
  rw [h, upperIncompleteGamma_zero_eq_expIntegralOne hz]

/-- **Archimedean Whittaker Large-`v` Asymptotic Dichotomy**: as `v → ∞`, the central derivative
decays as `O(v⁻¹)` for `m > 0`, while the central value decays exponentially as `O(e^(-4π |m| v))`
for `m < 0`. -/
theorem archWhittaker_asymptotic_dichotomy {n : ℕ} (hn : 1 ≤ n) {m : ℝ} :
    (0 < m →
      (fun v : ℝ ↦ deriv (fun s ↦ _root_.UnitaryShimura.archWhittaker n m s v)
          (((n : ℂ) - 1) / 2)) =O[Filter.atTop] (fun v : ℝ ↦ v⁻¹) ∧
        Tendsto (fun v : ℝ ↦ deriv (fun s ↦ _root_.UnitaryShimura.archWhittaker n m s v)
          (((n : ℂ) - 1) / 2)) Filter.atTop (𝓝 0)) ∧
      (m < 0 →
        (fun v : ℝ ↦ _root_.UnitaryShimura.archWhittaker n m (((n : ℂ) - 1) / 2) v)
            =O[Filter.atTop] (fun v : ℝ ↦ Real.exp (-(4 * Real.pi * |m| * v))) ∧
          Tendsto (fun v : ℝ ↦ _root_.UnitaryShimura.archWhittaker n m (((n : ℂ) - 1) / 2) v)
            Filter.atTop (𝓝 0)) := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hfun :
        (fun v : ℝ ↦ deriv (fun s ↦ _root_.UnitaryShimura.archWhittaker n m s v)
            (((n : ℂ) - 1) / 2)) =
          fun v : ℝ ↦ deriv (fun s ↦ _root_.UnitaryShimura.whittakerW n m s v)
            (((n : ℂ) - 1) / 2) :=
      funext fun v ↦ congrArg (fun f ↦ deriv f (((n : ℂ) - 1) / 2)) <|
        funext fun s ↦ _root_.UnitaryShimura.archWhittaker_of_nonneg n hm.le s v
    rw [hfun]
    exact ⟨_root_.UnitaryShimura.isBigO_deriv_whittakerW_at_s0 hn hm,
      _root_.UnitaryShimura.tendsto_deriv_whittakerW_at_s0 hn hm⟩
  · have hfun :
        (fun v : ℝ ↦ _root_.UnitaryShimura.archWhittaker n m (((n : ℂ) - 1) / 2) v) =
          fun v : ℝ ↦ _root_.UnitaryShimura.whittakerWNeg n m (((n : ℂ) - 1) / 2) v :=
      funext fun v ↦ _root_.UnitaryShimura.archWhittaker_of_neg n hm _ v
    rw [hfun]
    exact ⟨_root_.UnitaryShimura.isBigO_whittakerWNeg_at_s0 hn hm,
      _root_.UnitaryShimura.tendsto_whittakerWNeg_at_s0 hn hm⟩

end ArchimedeanWhittakerDerivative

/-! ### 3. Unified Split, Inert, and Ramified Local Whittaker Derivative Trichotomy -/

section LocalWhittakerTrichotomy

/-- **Unified All-Prime Local Kudla–Rapoport Whittaker Identity**: for every quadratic number field
`K / ℚ` of odd fundamental discriminant `-D`, every abelian Galois CM field `E / ℚ` with embedding
`ιK : K →ₐ[ℚ] E`, EVERY rational prime `p` (split, inert, or ramified), and EVERY exponent `1 ≤ i`,
the local Whittaker weight `krLocalWhittakerWeight ιK p i` equals `krQuadDensity D hD p i`. -/
theorem krLocalWhittakerWeight_eq_krQuadDensity_all_primes.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    krLocalWhittakerWeight ιK p i = krQuadDensity D hD p i := by
  by_cases hdvd : p ∣ D
  · exact (LocalRamifiedWhittaker.krLocalWhittakerWeight_eq_log_of_ramified hD hodd hdiscr ιK hp
      hi hdvd).2.2
  · rcases quadChar_prime_eq_one_or_neg_one D hD hp hdvd with hsplit | hinert
    · exact (krLocalWhittakerWeight_eq_zero_of_split hD hodd hdiscr ιK hp hi hdvd hsplit).2
    · exact (LocalInertWhittaker.krLocalWhittakerWeight_eq_of_inert hD hodd hdiscr ιK hp hi hdvd
        hinert).2

/-- **Complete Three-Regime Local Whittaker Derivative Trichotomy**: classifies
`krLocalWhittakerWeight ιK p i` across ramified (`log p`), split (`0`), and inert
(`(1 - (-1)^i) log p`) primes, together with the universal two-sided bound `[0, 2 log p]`. -/
theorem krLocalWhittakerWeight_prime_trichotomy.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (p ∣ D → krLocalWhittakerWeight ιK p i = Real.log (p : ℝ)) ∧
      (¬ (p ∣ D) → _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 →
        krLocalWhittakerWeight ιK p i = 0) ∧
      (¬ (p ∣ D) → _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1 →
        krLocalWhittakerWeight ιK p i = (1 - (-1 : ℝ) ^ i) * Real.log (p : ℝ)) ∧
      0 ≤ krLocalWhittakerWeight ιK p i ∧
      krLocalWhittakerWeight ιK p i ≤ 2 * Real.log (p : ℝ) := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hbd := LocalInertWhittaker.krLocalWhittakerWeight_bounds ιK hp i
  refine ⟨fun hdvd ↦ (LocalRamifiedWhittaker.krLocalWhittakerWeight_eq_log_of_ramified hD hodd
        hdiscr ιK hp hi hdvd).2.1,
    fun hndvd hsplit ↦ (krLocalWhittakerWeight_eq_zero_of_split hD hodd hdiscr ιK hp hi hndvd
        hsplit).1,
    fun hndvd hinert ↦ (LocalInertWhittaker.krLocalWhittakerWeight_eq_of_inert hD hodd hdiscr ιK
        hp hi hndvd hinert).1,
    hbd.1, hbd.2⟩

/-- **Exact All-Prime Truncated Chebyshev Summation**: evaluates
`∑ i ∈ Finset.Icc 1 M, krLocalWhittakerWeight ιK p i` identically across all three prime splitting
types and identifies it with `∑ i ∈ Finset.Icc 1 M, krQuadDensity D hD p i`. -/
theorem sum_Icc_krLocalWhittakerWeight_all_primes.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (M : ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (∑ i ∈ Finset.Icc 1 M, krLocalWhittakerWeight ιK p i =
        ∑ i ∈ Finset.Icc 1 M, krQuadDensity D hD p i) ∧
      (p ∣ D → ∑ i ∈ Finset.Icc 1 M, krLocalWhittakerWeight ιK p i = (M : ℝ) * Real.log (p : ℝ)) ∧
      (¬ (p ∣ D) → _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 →
        ∑ i ∈ Finset.Icc 1 M, krLocalWhittakerWeight ιK p i = 0) ∧
      (¬ (p ∣ D) → _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1 →
        ∑ i ∈ Finset.Icc 1 M, krLocalWhittakerWeight ιK p i =
          (((M + 1) / 2 : ℕ) : ℝ) * (2 * Real.log (p : ℝ))) := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  refine ⟨Finset.sum_congr rfl fun i hi ↦
      krLocalWhittakerWeight_eq_krQuadDensity_all_primes hD hodd hdiscr ιK hp
        (Finset.mem_Icc.mp hi).1,
    fun hdvd ↦ ?_, fun hndvd hsplit ↦ ?_, fun hndvd hinert ↦
      LocalInertWhittaker.sum_Icc_krLocalWhittakerWeight_of_inert hD hodd hdiscr ιK hp hndvd
        hinert M⟩
  · have hterm : ∀ i ∈ Finset.Icc 1 M, krLocalWhittakerWeight ιK p i = Real.log (p : ℝ) :=
      fun i hi ↦ (LocalRamifiedWhittaker.krLocalWhittakerWeight_eq_log_of_ramified hD hodd hdiscr
        ιK hp (Finset.mem_Icc.mp hi).1 hdvd).2.1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      Nat.add_sub_cancel]
  · exact Finset.sum_eq_zero fun i hi ↦
      (krLocalWhittakerWeight_eq_zero_of_split hD hodd hdiscr ιK hp (Finset.mem_Icc.mp hi).1
        hndvd hsplit).1

end LocalWhittakerTrichotomy

/-! ### 4. Rapoport–Zink Integral Model Jet Multiplicity Matching and Stabilization -/

section JetMultiplicityBridge

private theorem krUniformFiniteJet_eq_sum.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krUniformFiniteJet D hD ιK N_cut K_ord ν =
      ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 N_cut,
          krQuadDensity D hD p i *
            (((cmSet ιK).card : ℝ)⁻¹ *
              ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ)) :=
  rfl

/-- **Exact Constant-Cutoff Frobenius-to-Uniform Jet Identity**: whenever `ν` takes a constant
value `ν₀` on `cmInflatedSubgroup ιK`, the Serre–Tate Frobenius valuation sum
`frobeniusValuationSum ιK N_cut K_ord ν` coincides identically with `krUniformFiniteJet D hD ιK
N_cut K_ord ν` across all split, inert, and ramified primes simultaneously. -/
theorem frobeniusValuationSum_eq_krUniformFiniteJet_const_cutoff.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord ν₀ : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ = ν₀) :
    frobeniusValuationSum ιK N_cut K_ord ν = krUniformFiniteJet D hD ιK N_cut K_ord ν := by
  have _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hD_pos : 0 < D := Nat.pos_of_ne_zero _instNZ.out
  have hneg : NumberField.discr K < 0 := by
    rw [hdiscr]
    omega
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  rw [frobeniusValuationSum_def, krUniformFiniteJet_eq_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hfilter_eq :
      @Finset.filter (E ≃ₐ[ℚ] E)
        (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) (Fintype.ofFinite _)) =
      frobOffCmSet ιK p i := by
    ext σ
    rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_frobOffCmSet]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ _ (Fintype.ofFinite _) σ, h⟩⟩
  rw [hfilter_eq]
  have hinner_l :
      ∑ σ ∈ frobOffCmSet ιK p i, (((K_ord / p ^ i - ν (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) =
        ((frobOffCmSet ιK p i).card : ℝ) * (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := by
    have hconst :
        ∀ σ ∈ frobOffCmSet ιK p i,
          (((K_ord / p ^ i - ν (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) =
            (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := fun σ hσ ↦ by
      have hnot : σ ∉ cmInflatedSubgroup ιK := ((mem_frobOffCmSet ιK p i σ).mp hσ).2
      have hmem : cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK :=
        (cmReflexPartner_mem_cmInflatedSubgroup_iff hneg ιK (cmInflatedSubgroup ιK).one_mem σ).mpr
          hnot
      rw [hν _ hmem]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hinner_r :
      ((cmSet ιK).card : ℝ)⁻¹ * ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) =
        (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := by
    have hconst :
        ∀ τ ∈ cmSet ιK,
          (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) = (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := fun τ hτ ↦ by
      rw [hν _ ((mem_cmSet ιK τ).mp hτ)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      inv_mul_cancel_left₀ hcard_pos.ne']
  have hwt : krLocalWhittakerWeight ιK p i = krQuadDensity D hD p i :=
    krLocalWhittakerWeight_eq_krQuadDensity_all_primes hD hodd hdiscr ιK hp_prime hi1
  rw [hinner_l, hinner_r, ← hwt, krLocalWhittakerWeight_def]
  ring

/-- **Exact Constant-Cutoff Subgroup-Averaged Jet Identity**: for any subgroup
`H_sub ≤ cmInflatedSubgroup ιK` and constant cutoff `ν ≡ ν₀` on `cmInflatedSubgroup ιK`,
`jetAvg ιK H_sub N_cut K_ord ν = krUniformFiniteJet D hD ιK N_cut K_ord ν`. -/
theorem jetAvg_eq_krUniformFiniteJet_const_cutoff.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    (N_cut K_ord ν₀ : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ = ν₀) :
    jetAvg ιK H_sub N_cut K_ord ν = krUniformFiniteJet D hD ιK N_cut K_ord ν := by
  have _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hD_pos : 0 < D := Nat.pos_of_ne_zero _instNZ.out
  have hneg : NumberField.discr K < 0 := by
    rw [hdiscr]
    omega
  rw [jetAvg_const hneg ιK hH_sub N_cut K_ord ν₀ hν,
    frobeniusValuationSum_eq_krUniformFiniteJet_const_cutoff hD hodd hdiscr ιK N_cut K_ord ν₀
      (fun _ _ ↦ rfl)]
  rw [krUniformFiniteJet_eq_sum, krUniformFiniteJet_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  rw [hν τ ((mem_cmSet ιK τ).mp hτ)]

/-- **Combined Jet Multiplicity Matching and Prime-Power Cutoff Stabilization**: under constant
positive cutoff `1 ≤ ν₀` with `K_ord ≤ N_cut * ν₀`, `jetAvg` at `N_cut` equals `jetAvg` at `K_ord`
and both equal `krUniformFiniteJet` at `N_cut` and at `K_ord`. -/
theorem jetAvg_const_cutoff_stabilization_bridge.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {K_ord N_cut ν₀ : ℕ} (hν₀_pos : 1 ≤ ν₀) (hcut : K_ord ≤ N_cut * ν₀)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ = ν₀) :
    jetAvg ιK H_sub N_cut K_ord ν = jetAvg ιK H_sub K_ord K_ord ν ∧
      jetAvg ιK H_sub N_cut K_ord ν = krUniformFiniteJet D hD ιK N_cut K_ord ν ∧
      krUniformFiniteJet D hD ιK N_cut K_ord ν = krUniformFiniteJet D hD ιK K_ord K_ord ν := by
  have hpos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ := fun σ hσ ↦ by
    rw [hν σ hσ]
    exact hν₀_pos
  have hle : ∀ σ, σ ∈ cmInflatedSubgroup ιK → K_ord ≤ N_cut * ν σ := fun σ hσ ↦ by
    rw [hν σ hσ]
    exact hcut
  obtain ⟨hjet_eq, hkr_eq⟩ :=
    jetAvg_and_krUniformFiniteJet_cutoff_eq hD hdiscr ιK hH_sub hpos hle
  exact ⟨hjet_eq, jetAvg_eq_krUniformFiniteJet_const_cutoff hD hodd hdiscr ιK hH_sub N_cut K_ord
    ν₀ hν, hkr_eq⟩

end JetMultiplicityBridge

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuity

private example :
    localHermitianDensityDeriv 3 2 = 18 * Real.log (3 : ℝ) ∧
      localHermitianDensityDeriv 3 2 = krInertFiniteDegree 9 ∧
      -deriv (localSplitDensityFn 3 2) 0 = 3 * Real.log (3 : ℝ) := by
  have h1 := (localHermitianDensityDeriv_eq_krInertFiniteDegree_prime_pow Nat.prime_three
    (by decide : (2 : ℕ) ≠ 0)).1
  have h9 : krInertFiniteDegree (3 ^ 2) = 18 * Real.log (3 : ℝ) := by
    simpa [show (3 : ℕ) ^ 2 = 9 by decide] using krInertFiniteDegree_nine
  have hsp := (neg_deriv_localSplitDensityFn_zero_eq_sum_divisors_log (p := 3) (k := 2)
    Nat.prime_three).1
  rw [sum_divisors_log_prime_pow Nat.prime_three] at hsp
  have hmul : (krSplitLogDerivMult 2 : ℝ) = 3 := by
    have h2 : 2 * krSplitLogDerivMult 2 = 2 * 3 := two_mul_krSplitLogDerivMult 2
    have hnat : krSplitLogDerivMult 2 = 3 := by omega
    exact_mod_cast hnat
  rw [hmul] at hsp
  push_cast at hsp
  exact ⟨h1.trans h9, by simpa [show (3 : ℕ) ^ 2 = 9 by decide] using h1, by linarith⟩

private example :
    (∑ p ∈ (6 : ℕ).primeFactors, localHermitianDensityDeriv p ((6 : ℕ).factorization p)) =
        4 * Real.log (2 : ℝ) + 5 * Real.log (3 : ℝ) ∧
      _root_.UnitaryShimura.archWhittaker 1 (-1) 0 1 = (expIntegralOne (4 * Real.pi) : ℂ) := by
  have h6 : krInertFiniteDegree 6 = 4 * Real.log (2 : ℝ) + 5 * Real.log (3 : ℝ) :=
    krInertFiniteDegree_six
  have hsum := krInertFiniteDegree_eq_sum_localHermitianDensityDeriv 6
  have hw := archWhittaker_one_neg_eq_expIntegralOne (m := -1) (v := 1) (by norm_num) zero_lt_one
  refine ⟨hsum.symm.trans h6, ?_⟩
  simpa [abs_neg, abs_one] using hw

end NonVacuity

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaRapoportDiff
