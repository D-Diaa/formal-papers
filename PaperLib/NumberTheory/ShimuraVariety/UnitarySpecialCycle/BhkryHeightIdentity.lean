/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.DeconvolvedHeightBound
public import PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity.KudlaDegreeSeries
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMCycleIntersection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deconvolved Primitive Prime-Power BHKRY Arakelov Height Identity

This module establishes the deconvolved primitive prime-power Bruinier–Howard–Kudla–Rapoport–Yang
(BHKRY) Arakelov height identity relating single- and double-deconvolved special-cycle heights
(`weightedMobiusDeconv 1 0 ∘ weightedMobiusDeconv χ k` and `mobiusCycleDeconv χ`) to local
logarithmic-derivative von Mangoldt terms (`Λ(m)`, `krSplitMult`, `krInertMult`,
`localSiegelDensityFn`, `eisensteinLogDerivSeriesCoeff`), global CM Faltings heights (Colmez),
Petersson/cuspidal remainder envelopes, and large-`y` archimedean jet-height convergence, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Double-deconvolved primitive BHKRY height identity (`bhkryPrimitiveHeight`,
   `bhkryPrimitiveFiniteHeight`)**: Exact non-prime-power vanishing, prime and higher prime-power
   `Λ(m)` isolation, exact split prime-power identity
   `bhkryPrimitiveFiniteHeight ... (p^(r+2)) = Λ(p^(r+2))`, and exact inert prime-power
   representation-density identity
   `bhkryPrimitiveFiniteHeight ... (p^(r+2)) = localSiegelDensityFn p (r + 2) 0 * Λ(p^(r+2)) =
   σ_{1, 1}(p^(r+2)) * Λ(p^(r+2)) = deriv (localSiegelDensityFn p (r + 1)) 0 -
   deriv (localSiegelDensityFn p (r + 2)) 0`.
2. **Global BHKRY height identity with Colmez constant term and Petersson cuspidal envelopes**:
   Pointwise deconvolution splitting `mobiusCycleDeconv χ (ℓ ∘ Z) m = m^r (c₀ + c₁ Λ(m)) + cusp`
   paired with `m = 0` Colmez CM Faltings height matching, prime-power and composite
   specializations, reciprocal-weight `O((log M + 1)²)` Petersson `L²` remainder envelope,
   fixed-fiber `1`-cusp arithmetic BHKRY height identity producing `(Φ_ℓ, S_ℓ, B_pet)` with
   automatic `m = 0` cusp-form vanishing and two-sided prime logarithmic hinge bounds, and
   matching of horizontal Fourier limits of `krArithGeneratingSeries` against `mobiusCycleDeconv`.
3. **Large-`y` archimedean jet-height convergence and explicit exponential error envelopes**:
   Explicit exponential finite-`y` bounds for `bhkryPrimitiveHeight` at non-prime-powers, primes,
   and higher prime powers `p^(r+2)`, large-`y` convergence to pure `Λ`-weighted local jumps, and
   exact `(n + 1)`-th `y`-jet derivative commutation with uniform factorial exponential decay.

## Main definitions

* `bhkryPrimitiveFiniteHeight`: double-deconvolved non-Archimedean BHKRY height
  `weightedMobiusDeconv 1 0 (weightedMobiusDeconv χ k (convolvedFiniteHeight χ k localMult)) m`.
* `bhkryPrimitiveHeight`: double-deconvolved full arithmetic BHKRY height
  `weightedMobiusDeconv 1 0 (weightedMobiusDeconv χ k (fun n ↦ convolvedArithHeight ... n y)) m`.

## Main results

* `krInertMult_jump_eq_weightedDivisorSum`, `krInertMult_jump_eq_localSiegelDensityFn_zero`:
  exact inert multiplicity jump identity `krInertMult p (r+1) - krInertMult p r = σ_1(p^(r+1))`.
* `bhkryPrimitiveFiniteHeight_nonPrimePow`, `bhkryPrimitiveFiniteHeight_prime`,
  `bhkryPrimitiveFiniteHeight_prime_pow_succ`: general prime-power `Λ`-isolation.
* `bhkryPrimitiveFiniteHeight_split_prime`, `bhkryPrimitiveFiniteHeight_split_prime_pow_succ`,
  `bhkryPrimitiveFiniteHeight_inert_prime`,
  `bhkryPrimitiveFiniteHeight_inert_prime_pow_succ_eq_siegel`,
  `bhkryPrimitiveFiniteHeight_inert_prime_pow_succ_eq_deriv_jump`: split and inert prime-power
  BHKRY height identities.
* `bhkry_global_height_identity_with_colmez`,
  `bhkry_deconv_prime_pow_and_composite`,
  `norm_sq_weighted_deconv_cycle_reciprocal_le_petersson`,
  `bhkry_fixed_fiber_colmez_height_identity`,
  `tendsto_horizFourierCoeff_krSplit_inert_eq_vonMangoldt`: global BHKRY identity with Colmez
  constant term, Petersson cuspidal envelopes, and generating-series Fourier limits.
* `abs_bhkryPrimitiveHeight_nonPrimePow_le`, `abs_bhkryPrimitiveHeight_prime_sub_le`,
  `abs_bhkryPrimitiveHeight_prime_pow_succ_sub_le`, `tendsto_bhkryPrimitiveHeight_prime`,
  `tendsto_bhkryPrimitiveHeight_prime_pow_succ`,
  `iteratedDeriv_succ_bhkryPrimitiveHeight_prime_pow_succ`,
  `abs_iteratedDeriv_succ_bhkryPrimitiveHeight_prime_pow_succ_le`: archimedean jet-height
  convergence and factorial exponential derivative bounds.

## References

* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), 631–681.
* P. Colmez, *Périodes des variétés abéliennes à multiplication complexe*, Ann. of Math. (2)
  **138** (1993), 625–683.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.

## Tags

BHKRY height identity, Möbius deconvolution, von Mangoldt, Kudla-Rapoport, Colmez height,
Petersson bound, archimedean jet height, unitary Shimura variety
-/

public noncomputable section

open Filter Finset ModularForm UpperHalfPlane
open PaperLib.LocalWhittakerInversion
open PaperLib.CycleHeightDeconvolution
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity
open PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMCycleIntersection
open scoped ArithmeticFunction.Moebius BigOperators Manifold MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BhkryHeightIdentity

private lemma krSplitMult_def (k : ℕ) : krSplitMult k = k + 1 :=
  rfl

private lemma abs_kudlaGreenKernel_le {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    |kudlaGreenKernel m y| ≤
      Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y) := by
  have h := abs_krArithDegree_sub_krFiniteDegree_le (fun _ _ ↦ 0) (fun _ ↦ 1) hm hy
  rw [krArithDegree_eq_add, add_sub_cancel_left, one_mul, abs_one, one_mul] at h
  exact h

private lemma tendsto_kudlaGreenKernel_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (kudlaGreenKernel m) atTop (𝓝 0) := by
  have h := tendsto_krArithDegree (fun _ _ ↦ 0) (fun _ ↦ 1) hm
  have hfin : krFiniteDegree (fun _ _ ↦ 0) m = 0 := by
    rw [krFiniteDegree_eq_sum_primeFactors _ (by omega)]
    simp
  have hfun : (fun y : ℝ ↦ krArithDegree (fun _ _ ↦ 0) (fun _ ↦ 1) m y) = kudlaGreenKernel m := by
    ext y
    rw [krArithDegree_eq_add, hfin, zero_add, one_mul]
  rw [hfun, hfin] at h
  exact h

/-! ### Section 1: Double-Deconvolved Primitive Prime-Power BHKRY Height Identities -/

section PrimitiveHeightIdentity

/-- Double-deconvolved non-Archimedean primitive BHKRY height:
`weightedMobiusDeconv 1 0 (weightedMobiusDeconv χ k (convolvedFiniteHeight χ k localMult)) m`. -/
@[expose]
def bhkryPrimitiveFiniteHeight (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  weightedMobiusDeconv (1 : ℕ →* ℝ) 0
    (weightedMobiusDeconv χ k (convolvedFiniteHeight χ k localMult)) m

/-- Double-deconvolved full arithmetic primitive BHKRY height at imaginary height `y`:
`weightedMobiusDeconv 1 0 (weightedMobiusDeconv χ k (convolvedArithHeight ... · y)) m`. -/
@[expose]
def bhkryPrimitiveHeight (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ)
    (m : ℕ) (y : ℝ) : ℝ :=
  weightedMobiusDeconv (1 : ℕ →* ℝ) 0
    (weightedMobiusDeconv χ k (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y)) m

@[simp]
theorem bhkryPrimitiveFiniteHeight_zero (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ) :
    bhkryPrimitiveFiniteHeight χ k localMult 0 = 0 := by
  simp [bhkryPrimitiveFiniteHeight]

@[simp]
theorem bhkryPrimitiveFiniteHeight_one (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ) :
    bhkryPrimitiveFiniteHeight χ k localMult 1 = 0 := by
  rw [bhkryPrimitiveFiniteHeight, weightedMobiusDeconv_one,
    weightedMobiusDeconv_convolvedFiniteHeight χ k localMult Nat.zero_lt_one, krFiniteDegree_one]

@[simp]
theorem bhkryPrimitiveHeight_zero (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) (y : ℝ) :
    bhkryPrimitiveHeight χ k localMult archCoeff 0 y = 0 := by
  simp [bhkryPrimitiveHeight]

/-- **Exact Inert Multiplicity Jump Identity**:
`(krInertMult p (r + 1) : ℝ) - (krInertMult p r : ℝ) = weightedDivisorSum 1 1 (p ^ (r + 1))`. -/
theorem krInertMult_jump_eq_weightedDivisorSum {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (krInertMult p (r + 1) : ℝ) - (krInertMult p r : ℝ) =
      weightedDivisorSum (1 : ℕ →* ℝ) 1 (p ^ (r + 1)) := by
  induction r with
  | zero =>
    rw [zero_add, pow_one, krInertMult_succ, krInertMult_zero,
      show p = p ^ (0 + 1) by simp, weightedDivisorSum_prime_pow_succ (1 : ℕ →* ℝ) 1 hp 0]
    simp only [MonoidHom.one_apply, one_mul, pow_one, pow_zero, weightedDivisorSum_one,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring
  | succ r ih =>
    have h2r : (krInertMult p (r + 2) : ℝ) =
        (p : ℝ) * (krInertMult p (r + 1) : ℝ) + ((r : ℝ) + 3) := by
      rw [krInertMult_succ p (r + 1)]
      push_cast
      ring
    have h1r : (krInertMult p (r + 1) : ℝ) =
        (p : ℝ) * (krInertMult p r : ℝ) + ((r : ℝ) + 2) := by
      rw [krInertMult_succ p r]
      push_cast
      ring
    rw [weightedDivisorSum_prime_pow_succ (1 : ℕ →* ℝ) 1 hp (r + 1)]
    simp only [MonoidHom.one_apply, one_mul, pow_one]
    linear_combination h2r - h1r + (p : ℝ) * ih

/-- **Exact Inert Multiplicity Jump as `s = 0` Siegel Representation Density**:
`(krInertMult p (r + 1) : ℝ) - (krInertMult p r : ℝ) = localSiegelDensityFn p (r + 1) 0`. -/
theorem krInertMult_jump_eq_localSiegelDensityFn_zero {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (krInertMult p (r + 1) : ℝ) - (krInertMult p r : ℝ) = localSiegelDensityFn p (r + 1) 0 := by
  rw [krInertMult_jump_eq_weightedDivisorSum hp r, ← eval_one_localWhittakerPoly _ hp 1 (r + 1),
    eval_one_localWhittakerPoly_siegel rfl (r + 1)]

/-- Non-prime-power vanishing of `bhkryPrimitiveFiniteHeight`. -/
theorem bhkryPrimitiveFiniteHeight_nonPrimePow (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    {m : ℕ} (hm : ¬ IsPrimePow m) :
    bhkryPrimitiveFiniteHeight χ k localMult m = 0 :=
  double_deconv_convolvedFiniteHeight_eq_zero_of_not_isPrimePow χ k localMult hm

/-- **Prime `Λ`-Isolation for `bhkryPrimitiveFiniteHeight`**:
at any prime `p`, `bhkryPrimitiveFiniteHeight χ k localMult p = localMult p 1 * Λ(p)`. -/
theorem bhkryPrimitiveFiniteHeight_prime (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    {p : ℕ} (hp : p.Prime) :
    bhkryPrimitiveFiniteHeight χ k localMult p =
      localMult p 1 * ArithmeticFunction.vonMangoldt p := by
  rw [bhkryPrimitiveFiniteHeight, double_deconv_convolvedFiniteHeight_prime χ k localMult hp,
    ArithmeticFunction.vonMangoldt_apply_prime hp, mul_comm]

/-- **Higher Prime-Power `Λ`-Isolation for `bhkryPrimitiveFiniteHeight`**:
at `p ^ (r + 2)`, double deconvolution extracts the local intersection jump times `Λ(p ^ (r + 2))`.
-/
theorem bhkryPrimitiveFiniteHeight_prime_pow_succ (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    bhkryPrimitiveFiniteHeight χ k localMult (p ^ (r + 2)) =
      (localMult p (r + 2) - localMult p (r + 1)) *
        ArithmeticFunction.vonMangoldt (p ^ (r + 2)) := by
  rw [bhkryPrimitiveFiniteHeight,
    double_deconv_convolvedFiniteHeight_prime_pow_succ χ k localMult hp r,
    ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
    ArithmeticFunction.vonMangoldt_apply_prime hp, mul_comm]

/-- **Split Prime BHKRY Identity**: for `krSplitMult`, `bhkryPrimitiveFiniteHeight` at a prime `p`
equals `2 * Λ(p)`. -/
theorem bhkryPrimitiveFiniteHeight_split_prime (χ : ℕ →* ℝ) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    bhkryPrimitiveFiniteHeight χ k (fun _ j ↦ (krSplitMult j : ℝ)) p =
      2 * ArithmeticFunction.vonMangoldt p := by
  rw [bhkryPrimitiveFiniteHeight_prime χ k _ hp, krSplitMult_def]
  norm_num

/-- **Split Prime-Power BHKRY Identity**: for `krSplitMult`, the double-deconvolved finite height
at every higher prime power `p ^ (r + 2)` equals `Λ(p ^ (r + 2))` identically. -/
theorem bhkryPrimitiveFiniteHeight_split_prime_pow_succ (χ : ℕ →* ℝ) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (r : ℕ) :
    bhkryPrimitiveFiniteHeight χ k (fun _ j ↦ (krSplitMult j : ℝ)) (p ^ (r + 2)) =
      ArithmeticFunction.vonMangoldt (p ^ (r + 2)) := by
  rw [bhkryPrimitiveFiniteHeight_prime_pow_succ χ k _ hp r, krSplitMult_def, krSplitMult_def]
  push_cast
  ring

/-- **Inert Prime BHKRY Identity**: for `krInertMult`, `bhkryPrimitiveFiniteHeight` at a prime `p`
equals `(p + 2) * Λ(p)`. -/
theorem bhkryPrimitiveFiniteHeight_inert_prime (χ : ℕ →* ℝ) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    bhkryPrimitiveFiniteHeight χ k (fun q j ↦ (krInertMult q j : ℝ)) p =
      ((p : ℝ) + 2) * ArithmeticFunction.vonMangoldt p := by
  rw [bhkryPrimitiveFiniteHeight_prime χ k _ hp, krInertMult_one]
  push_cast
  rfl

/-- **Inert Prime-Power BHKRY Siegel-Density Identity**: at every higher prime power `p ^ (r + 2)`,
the double-deconvolved inert finite height equals `localSiegelDensityFn p (r + 2) 0 * Λ(p^(r+2))`
and equivalently `weightedDivisorSum 1 1 (p^(r+2)) * Λ(p^(r+2))`. -/
theorem bhkryPrimitiveFiniteHeight_inert_prime_pow_succ_eq_siegel (χ : ℕ →* ℝ) (k : ℕ)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    bhkryPrimitiveFiniteHeight χ k (fun q j ↦ (krInertMult q j : ℝ)) (p ^ (r + 2)) =
        localSiegelDensityFn p (r + 2) 0 * ArithmeticFunction.vonMangoldt (p ^ (r + 2)) ∧
      bhkryPrimitiveFiniteHeight χ k (fun q j ↦ (krInertMult q j : ℝ)) (p ^ (r + 2)) =
        weightedDivisorSum (1 : ℕ →* ℝ) 1 (p ^ (r + 2)) *
          ArithmeticFunction.vonMangoldt (p ^ (r + 2)) := by
  rw [bhkryPrimitiveFiniteHeight_prime_pow_succ χ k _ hp r]
  refine ⟨?_, ?_⟩
  · rw [krInertMult_jump_eq_localSiegelDensityFn_zero hp (r + 1)]
  · rw [krInertMult_jump_eq_weightedDivisorSum hp (r + 1)]

/-- **Inert Prime-Power BHKRY Central-Derivative Jump Identity**: at `p ^ (r + 2)`,
`bhkryPrimitiveFiniteHeight` equals
`deriv (localSiegelDensityFn p (r + 1)) 0 - deriv (localSiegelDensityFn p (r + 2)) 0`. -/
theorem bhkryPrimitiveFiniteHeight_inert_prime_pow_succ_eq_deriv_jump (χ : ℕ →* ℝ) (k : ℕ)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    bhkryPrimitiveFiniteHeight χ k (fun q j ↦ (krInertMult q j : ℝ)) (p ^ (r + 2)) =
      deriv (localSiegelDensityFn p (r + 1)) 0 - deriv (localSiegelDensityFn p (r + 2)) 0 := by
  rw [bhkryPrimitiveFiniteHeight,
    double_deconv_convolvedFiniteHeight_prime_pow_succ χ k _ hp r,
    deriv_localSiegelDensityFn_zero hp.pos (r + 1),
    deriv_localSiegelDensityFn_zero hp.pos (r + 2)]
  ring

/-- Exact prime splitting of `bhkryPrimitiveHeight` into `localMult p 1 * Λ(p)` plus the two-term
archimedean Kudla Green difference at `p` and `1`. -/
theorem bhkryPrimitiveHeight_prime (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (y : ℝ) :
    bhkryPrimitiveHeight χ k localMult archCoeff p y =
      localMult p 1 * ArithmeticFunction.vonMangoldt p +
        (archCoeff p * kudlaGreenKernel p y - archCoeff 1 * kudlaGreenKernel 1 y) := by
  rw [bhkryPrimitiveHeight, weightedMobiusDeconv_prime (1 : ℕ →* ℝ) 0 _ hp,
    weightedMobiusDeconv_convolvedArithHeight χ k localMult archCoeff hp.pos y,
    weightedMobiusDeconv_convolvedArithHeight χ k localMult archCoeff Nat.zero_lt_one y,
    krArithDegree_eq_add, krArithDegree_eq_add,
    krFiniteDegree_prime localMult hp, krFiniteDegree_one,
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp only [MonoidHom.one_apply, pow_zero, mul_one, smul_eq_mul, one_mul, zero_add]
  ring

/-- Exact higher prime-power splitting of `bhkryPrimitiveHeight` at `p ^ (r + 2)` into the
`Λ`-weighted local jump plus the two-term archimedean Kudla Green difference. -/
theorem bhkryPrimitiveHeight_prime_pow_succ (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (r : ℕ) (y : ℝ) :
    bhkryPrimitiveHeight χ k localMult archCoeff (p ^ (r + 2)) y =
      (localMult p (r + 2) - localMult p (r + 1)) *
          ArithmeticFunction.vonMangoldt (p ^ (r + 2)) +
        (archCoeff (p ^ (r + 2)) * kudlaGreenKernel (p ^ (r + 2)) y -
          archCoeff (p ^ (r + 1)) * kudlaGreenKernel (p ^ (r + 1)) y) := by
  rw [bhkryPrimitiveHeight,
    double_deconv_convolvedArithHeight_prime_pow_succ χ k localMult archCoeff hp r y,
    ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
    ArithmeticFunction.vonMangoldt_apply_prime hp, mul_comm (Real.log (p : ℝ))]

end PrimitiveHeightIdentity

/-! ### Section 2: Global BHKRY Height Identity, Colmez Constant Term, and Petersson Envelopes -/

section GlobalBhkryAndPetersson

/-- **Global BHKRY Height Identity with Constant-Term Colmez Matching**:
for non-holomorphic BHKRY forms `Φ_ℓ, E_ℓ` whose holomorphic `q`-expansion matches `ℓ ∘ Z` and
`eisensteinLogDerivSeriesCoeff χ c₀ c₁ r` (`n ≥ 1`), with constant term matching the Colmez CM
Faltings height `α * colmezFaltingsHeight A Φ L`, the constant term splits into the Colmez height
plus `bhkryCuspidalRemainder Φ_ℓ E_ℓ 0`, and every positive index `m ≥ 1` deconvolves to
`m^r (c₀ + c₁ Λ(m)) + mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_ℓ E_ℓ) m`. -/
theorem bhkry_global_height_identity_with_colmez
    {H Ω ι : Type*} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {S : CmInvolution Ω}
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ} (hh : 0 < h)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH} (ℓ : CH →ₗ[ℂ] ℂ)
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ k h)
    (hΦ : ∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m))
    (χ : ℕ →* ℂ) (c₀ c₁ : ℂ) (r : ℕ)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n =
        eisensteinLogDerivSeriesCoeff χ c₀ c₁ r n)
    (α : ℝ) (A : GaloisCmAction H S) (Φ : CmType S) (L : ArtinCharacterSpectrum H ι)
    (hE0 : (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff 0 =
      ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ)) :
    ℓ (Z 0) = ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ) +
        bhkryCuspidalRemainder Φ_ℓ E_ℓ 0 ∧
      ∀ m ≥ 1, mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m =
        (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)) +
          mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_ℓ E_ℓ) m := by
  refine ⟨?_, fun m hm ↦
    mobiusCycleDeconv_modular_cycle_eq_primitive_add_cusp hh ℓ Φ_ℓ E_ℓ hΦ χ c₀ c₁ r hE hm⟩
  rw [bhkryCuspidalRemainder_eq_sub hh, hΦ 0, hE0, add_sub_cancel]

/-- **Prime-Power and Composite Specialization (`c₀ = 0, r = 0`) of the Global BHKRY Identity**:
at every prime power `p ^ (e + 1)`, `mobiusCycleDeconv χ (ℓ ∘ Z)` isolates
`c₁ * log p + mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_ℓ E_ℓ) (p ^ (e + 1))`, while on every
non-prime-power `m ≥ 1` it collapses identically to the cuspidal remainder. -/
theorem bhkry_deconv_prime_pow_and_composite
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ} (hh : 0 < h)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH} (ℓ : CH →ₗ[ℂ] ℂ)
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ k h)
    (hΦ : ∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m))
    (χ : ℕ →* ℂ) (c₁ : ℂ)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n =
        eisensteinLogDerivSeriesCoeff χ 0 c₁ 0 n) :
    (∀ {p : ℕ}, p.Prime → ∀ e : ℕ,
      mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) (p ^ (e + 1)) =
        c₁ * (Real.log (p : ℝ) : ℂ) +
          mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_ℓ E_ℓ) (p ^ (e + 1))) ∧
    (∀ {m : ℕ}, 1 ≤ m → ¬ IsPrimePow m →
      mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m =
        mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_ℓ E_ℓ) m) := by
  refine ⟨?_, ?_⟩
  · intro p hp e
    have h := mobiusCycleDeconv_modular_cycle_eq_primitive_add_cusp hh ℓ Φ_ℓ E_ℓ hΦ χ 0 c₁ 0 hE
      (pow_pos hp.pos (e + 1))
    rw [pow_zero, one_mul, zero_add,
      ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero e),
      ArithmeticFunction.vonMangoldt_apply_prime hp] at h
    exact h
  · intro m hm hnp
    have h := mobiusCycleDeconv_modular_cycle_eq_primitive_add_cusp hh ℓ Φ_ℓ E_ℓ hΦ χ 0 c₁ 0 hE hm
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp] at h
    simpa using h

/-- **Reciprocal-Weight Petersson `L²` Remainder Envelope**:
for reciprocal test weights `‖w(m)‖ ≤ W / m`, the weighted deconvolved cuspidal remainder of a
non-holomorphic BHKRY cycle form is bounded by
`2 * exp(2) * B_pet * (2π M / h)^k * W² * (log M + 1)²`. -/
theorem norm_sq_weighted_deconv_cycle_reciprocal_le_petersson
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)}
    {h B_pet W : ℝ} (hh : 0 < h) (hW : 0 ≤ W)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH} (ℓ : CH →ₗ[ℂ] ℂ)
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h)
    (hΦ : ∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m))
    {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1) (c₀ c₁ : ℂ) (r : ℕ)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n =
        eisensteinLogDerivSeriesCoeff χ c₀ c₁ r n)
    (hpet : ∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ)
      (Φ_ℓ.holPart - E_ℓ.holPart) (Φ_ℓ.holPart - E_ℓ.holPart) τ‖ ≤ B_pet)
    {w : ℕ → ℂ} {M : ℕ} (hM : 1 ≤ M)
    (hw : ∀ m ∈ Finset.Icc 1 M, ‖w m‖ ≤ W / (m : ℝ)) :
    ‖∑ m ∈ Finset.Icc 1 M,
        w m * (mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m -
          (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)))‖ ^ 2 ≤
      2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k *
        W ^ 2 * (Real.log (M : ℝ) + 1) ^ 2 := by
  have hB : 0 ≤ B_pet := (norm_nonneg _).trans (hpet UpperHalfPlane.I)
  have hbase := norm_sq_weighted_deconv_cycle_sub_primitive_le_petersson
    hh ℓ Φ_ℓ E_ℓ hΦ χ c₀ c₁ r hE hpet w hM
  have hdual := sum_norm_sq_dualMobiusWeight_reciprocal_le hχ hW hw
  have hpref_nn : 0 ≤ Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k := by positivity
  calc ‖∑ m ∈ Finset.Icc 1 M,
          w m * (mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m -
            (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)))‖ ^ 2
      ≤ Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k *
          (2 * W ^ 2 * (Real.log (M : ℝ) + 1) ^ 2) :=
        hbase.trans (mul_le_mul_of_nonneg_left hdual hpref_nn)
    _ = 2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k *
          W ^ 2 * (Real.log (M : ℝ) + 1) ^ 2 := by ring

/-- **Complete Fixed-Fiber `1`-Cusp BHKRY Height Identity with Colmez Constant Term**:
consumes a non-holomorphic BHKRY generating series `hZ` and an incoherent Eisenstein reference
`E_ℓ` whose constant term equals `α * colmezFaltingsHeight A Φ L`, automatically producing
`(Φ_ℓ, S_ℓ : CuspForm Γ k, B_pet ≥ 0)` with exact `m = 0` Colmez matching, exact `m ≥ 1`
deconvolved `Λ(m)` + cuspidal splitting, and two-sided prime logarithmic hinge bounds. -/
theorem bhkry_fixed_fiber_colmez_height_identity
    {H Ω ι : Type*} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {S : CmInvolution Ω}
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.IsArithmetic]
    [Γ.HasDetOne] [Subsingleton (CuspOrbits Γ)]
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
    {A_arch : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z : ℕ → CH}
    (hZ : IsNonHolomorphicBhkryGeneratingSeries Γ (k : ℤ) h A_arch Z) (ℓ : CH →ₗ[ℂ] ℂ)
    (E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h) (harch : E_ℓ.archPart = A_arch ℓ)
    (α : ℝ) (A : GaloisCmAction H S) (Φ : CmType S) (L : ArtinCharacterSpectrum H ι)
    (hZ0 : ℓ (Z 0) = ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ))
    (hE0 : (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff 0 =
      ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ))
    {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n = eisensteinLogDerivSeriesCoeff χ 0 1 0 n) :
    ∃ (Φ_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h) (S_ℓ : CuspForm Γ (k : ℤ)) (B_pet : ℝ),
      Φ_ℓ.archPart = A_arch ℓ ∧
      (∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m)) ∧
      Φ_ℓ.holPart = E_ℓ.holPart + S_ℓ ∧
      bhkryCuspidalRemainder Φ_ℓ E_ℓ 0 = 0 ∧
      0 ≤ B_pet ∧
      (∀ m ≥ 1, mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m =
        (ArithmeticFunction.vonMangoldt m : ℂ) +
          mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_ℓ E_ℓ) m) ∧
      (∀ (X : ℝ) (M : ℕ), 1 ≤ X → 1 ≤ M →
        (∑ m ∈ Finset.Icc 1 M,
            (posHinge (Real.log (X / m)) : ℂ) * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m).re -
          peterssonHingeError B_pet h k X M -
          Real.log X * (Nat.sqrt M : ℝ) * Real.log M ≤
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ∧
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ≤
        (∑ m ∈ Finset.Icc 1 M,
            (posHinge (Real.log (X / m)) : ℂ) * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m).re +
          peterssonHingeError B_pet h k X M) := by
  have hc0 : ℓ (Z 0) = (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff 0 := hZ0.trans hE0.symm
  obtain ⟨Φ_ℓ, S_ℓ, B_pet, hΦ_arch, hΦ_coeff, hhol, hB0, _, hsand, _⟩ :=
    prime_hinge_bhkry_generatingSeries_sandwich_and_beurling hh hΓ hZ ℓ E_ℓ harch hc0 hχ hE
  have hrem0 : bhkryCuspidalRemainder Φ_ℓ E_ℓ 0 = 0 := by
    rw [bhkryCuspidalRemainder_eq_sub hh, hΦ_coeff 0, hc0, sub_self]
  refine ⟨Φ_ℓ, S_ℓ, B_pet, hΦ_arch, hΦ_coeff, hhol, hrem0, hB0, ?_, hsand⟩
  intro m hm
  have hdec := mobiusCycleDeconv_modular_cycle_eq_primitive_add_cusp hh ℓ Φ_ℓ E_ℓ hΦ_coeff
    χ 0 1 0 hE hm
  simpa using hdec

/-- **Horizontal Fourier Limit of Arithmetic Kudla–Rapoport Generating Series vs. `Λ(p)`**:
for any prime `p`, the large-`y` limit of the `p`-th horizontal Fourier coefficient of the split
and inert arithmetic Kudla–Rapoport generating series (`krArithGeneratingSeries`) matches the
`mobiusCycleDeconv` primitive terms `2 Λ(p)` and `(p + 2) Λ(p)`. -/
theorem tendsto_horizFourierCoeff_krSplit_inert_eq_vonMangoldt {archGreenCoeff : ℕ → ℝ}
    {C : ℝ} {r : ℕ} (hA : ∀ m ≥ 1, |archGreenCoeff m| ≤ C * (m : ℝ) ^ r)
    {p : ℕ} (hp : p.Prime) :
    Tendsto
        (fun y : ℝ ↦
          horizFourierCoeff 1
            (krArithGeneratingSeries (fun _ k ↦ (krSplitMult k : ℝ)) archGreenCoeff) p y)
        atTop (𝓝 ((2 * ArithmeticFunction.vonMangoldt p : ℝ) : ℂ)) ∧
      Tendsto
        (fun y : ℝ ↦
          horizFourierCoeff 1
            (krArithGeneratingSeries (fun q k ↦ (krInertMult q k : ℝ)) archGreenCoeff) p y)
        atTop (𝓝 ((((p : ℝ) + 2) * ArithmeticFunction.vonMangoldt p : ℝ) : ℂ)) := by
  have hs := tendsto_horizFourierCoeff_krSplit_prime_deconv hA hp
  have hi := tendsto_horizFourierCoeff_krInert_prime_deconv hA hp
  have hdec : mobiusCycleDeconv (1 : ℕ →* ℂ)
      (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) p =
      (ArithmeticFunction.vonMangoldt p : ℂ) := by
    rw [mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 hp.pos]
    simp
  rw [hdec] at hs hi
  refine ⟨?_, ?_⟩
  · simpa [Complex.ofReal_mul] using hs
  · simpa [Complex.ofReal_mul, Complex.ofReal_add] using hi

end GlobalBhkryAndPetersson

/-! ### Section 3: Large-`y` Archimedean Jet-Height Convergence and Exponential Error Envelopes -/

section ArchimedeanJetConvergence

/-- **Exponential Archimedean Envelope on Non-Prime-Powers**:
for `m ≥ 1` with `¬ IsPrimePow m` and `y > 0`, `|bhkryPrimitiveHeight χ k localMult archCoeff m y|`
is bounded by the divisor-summed exponential Kudla Green remainder. -/
theorem abs_bhkryPrimitiveHeight_nonPrimePow_le (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (hnp : ¬ IsPrimePow m) {y : ℝ} (hy : 0 < y) :
    |bhkryPrimitiveHeight χ k localMult archCoeff m y| ≤
      ∑ d ∈ m.divisors,
        |(μ d : ℝ)| * |archCoeff (m / d)| *
          Real.exp (-(4 * Real.pi * ((m / d : ℕ) : ℝ) * y)) /
            (4 * Real.pi * ((m / d : ℕ) : ℝ) * y) := by
  rw [bhkryPrimitiveHeight,
    double_deconv_convolvedArithHeight_nonPrimePow χ k localMult archCoeff hnp y,
    weightedMobiusDeconv_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  have hq : 1 ≤ m / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  rw [weightedMobiusDeconv_convolvedArchHeight χ k archCoeff hq y]
  simp only [MonoidHom.one_apply, pow_zero, mul_one, smul_eq_mul, abs_mul]
  have hkd := abs_kudlaGreenKernel_le hq hy
  calc |(μ d : ℝ)| * (|archCoeff (m / d)| * |kudlaGreenKernel (m / d) y|)
      ≤ |(μ d : ℝ)| * (|archCoeff (m / d)| *
          (Real.exp (-(4 * Real.pi * ((m / d : ℕ) : ℝ) * y)) /
            (4 * Real.pi * ((m / d : ℕ) : ℝ) * y))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkd (abs_nonneg _)) (abs_nonneg _)
    _ = |(μ d : ℝ)| * |archCoeff (m / d)| *
          Real.exp (-(4 * Real.pi * ((m / d : ℕ) : ℝ) * y)) /
            (4 * Real.pi * ((m / d : ℕ) : ℝ) * y) := by ring

/-- **Exponential Archimedean Envelope at a Prime `p`**:
bounds `|bhkryPrimitiveHeight ... p y - localMult p 1 * Λ(p)|` explicitly for every `y > 0`. -/
theorem abs_bhkryPrimitiveHeight_prime_sub_le (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) {p : ℕ} (hp : p.Prime) {y : ℝ} (hy : 0 < y) :
    |bhkryPrimitiveHeight χ k localMult archCoeff p y -
        localMult p 1 * ArithmeticFunction.vonMangoldt p| ≤
      |archCoeff p| * Real.exp (-(4 * Real.pi * (p : ℝ) * y)) / (4 * Real.pi * (p : ℝ) * y) +
        |archCoeff 1| * Real.exp (-(4 * Real.pi * y)) / (4 * Real.pi * y) := by
  rw [bhkryPrimitiveHeight_prime χ k localMult archCoeff hp y, add_sub_cancel_left]
  have hp1 : 1 ≤ p := hp.one_lt.le
  have h1 := abs_kudlaGreenKernel_le hp1 hy
  have h0 := abs_kudlaGreenKernel_le le_rfl hy
  simp only [Nat.cast_one, mul_one] at h0
  calc |archCoeff p * kudlaGreenKernel p y - archCoeff 1 * kudlaGreenKernel 1 y|
      ≤ |archCoeff p * kudlaGreenKernel p y| + |archCoeff 1 * kudlaGreenKernel 1 y| :=
        abs_sub _ _
    _ = |archCoeff p| * |kudlaGreenKernel p y| + |archCoeff 1| * |kudlaGreenKernel 1 y| := by
        rw [abs_mul, abs_mul]
    _ ≤ |archCoeff p| * (Real.exp (-(4 * Real.pi * (p : ℝ) * y)) / (4 * Real.pi * (p : ℝ) * y)) +
          |archCoeff 1| * (Real.exp (-(4 * Real.pi * y)) / (4 * Real.pi * y)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h0 (abs_nonneg _))
    _ = |archCoeff p| * Real.exp (-(4 * Real.pi * (p : ℝ) * y)) / (4 * Real.pi * (p : ℝ) * y) +
          |archCoeff 1| * Real.exp (-(4 * Real.pi * y)) / (4 * Real.pi * y) := by ring

/-- **Exponential Archimedean Envelope at Higher Prime Powers `p ^ (r + 2)`**:
bounds `|bhkryPrimitiveHeight ... (p^(r+2)) y - (localMult p (r+2) - localMult p (r+1)) * Λ|`
for every `y > 0`. -/
theorem abs_bhkryPrimitiveHeight_prime_pow_succ_sub_le (χ : ℕ →* ℝ) (k : ℕ)
    (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (r : ℕ) {y : ℝ}
    (hy : 0 < y) :
    |bhkryPrimitiveHeight χ k localMult archCoeff (p ^ (r + 2)) y -
        (localMult p (r + 2) - localMult p (r + 1)) *
          ArithmeticFunction.vonMangoldt (p ^ (r + 2))| ≤
      |archCoeff (p ^ (r + 2))| * Real.exp (-(4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y)) /
          (4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y) +
        |archCoeff (p ^ (r + 1))| * Real.exp (-(4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y)) /
          (4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y) := by
  rw [bhkryPrimitiveHeight_prime_pow_succ χ k localMult archCoeff hp r y, add_sub_cancel_left]
  have h2 := abs_kudlaGreenKernel_le (pow_pos hp.pos (r + 2)) hy
  have h1 := abs_kudlaGreenKernel_le (pow_pos hp.pos (r + 1)) hy
  calc |archCoeff (p ^ (r + 2)) * kudlaGreenKernel (p ^ (r + 2)) y -
          archCoeff (p ^ (r + 1)) * kudlaGreenKernel (p ^ (r + 1)) y|
      ≤ |archCoeff (p ^ (r + 2)) * kudlaGreenKernel (p ^ (r + 2)) y| +
          |archCoeff (p ^ (r + 1)) * kudlaGreenKernel (p ^ (r + 1)) y| := abs_sub _ _
    _ = |archCoeff (p ^ (r + 2))| * |kudlaGreenKernel (p ^ (r + 2)) y| +
          |archCoeff (p ^ (r + 1))| * |kudlaGreenKernel (p ^ (r + 1)) y| := by
        rw [abs_mul, abs_mul]
    _ ≤ |archCoeff (p ^ (r + 2))| *
          (Real.exp (-(4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y)) /
            (4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y)) +
        |archCoeff (p ^ (r + 1))| *
          (Real.exp (-(4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y)) /
            (4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y)) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    _ = |archCoeff (p ^ (r + 2))| * Real.exp (-(4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y)) /
          (4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y) +
        |archCoeff (p ^ (r + 1))| * Real.exp (-(4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y)) /
          (4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y) := by ring

/-- **Large-`y` Convergence at Primes**: `bhkryPrimitiveHeight ... p y → localMult p 1 * Λ(p)`. -/
theorem tendsto_bhkryPrimitiveHeight_prime (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    Tendsto (bhkryPrimitiveHeight χ k localMult archCoeff p)
      atTop (𝓝 (localMult p 1 * ArithmeticFunction.vonMangoldt p)) := by
  have hfun : bhkryPrimitiveHeight χ k localMult archCoeff p =
      fun y : ℝ ↦ localMult p 1 * ArithmeticFunction.vonMangoldt p +
        (archCoeff p * kudlaGreenKernel p y - archCoeff 1 * kudlaGreenKernel 1 y) := by
    ext y
    exact bhkryPrimitiveHeight_prime χ k localMult archCoeff hp y
  rw [hfun]
  have hp_tend := (tendsto_kudlaGreenKernel_atTop hp.one_lt.le).const_mul (archCoeff p)
  have h1_tend := (tendsto_kudlaGreenKernel_atTop le_rfl).const_mul (archCoeff 1)
  simpa using tendsto_const_nhds.add (hp_tend.sub h1_tend)

/-- **Large-`y` Convergence at Higher Prime Powers `p ^ (r + 2)`**:
`bhkryPrimitiveHeight ... (p^(r+2)) y → (localMult p (r+2) - localMult p (r+1)) * Λ(p^(r+2))`. -/
theorem tendsto_bhkryPrimitiveHeight_prime_pow_succ (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    Tendsto (bhkryPrimitiveHeight χ k localMult archCoeff (p ^ (r + 2)))
      atTop (𝓝 ((localMult p (r + 2) - localMult p (r + 1)) *
        ArithmeticFunction.vonMangoldt (p ^ (r + 2)))) := by
  have ht := tendsto_double_deconv_convolvedArithHeight_prime_pow_succ χ k localMult archCoeff hp r
  rwa [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
    ArithmeticFunction.vonMangoldt_apply_prime hp, mul_comm _ (Real.log (p : ℝ))]

private lemma differentiableAt_kudlaGreenKernel_iterated (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : 0 < y) :
    DifferentiableAt ℝ (iteratedDeriv n (kudlaGreenKernel m)) y := by
  cases n with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (hasDerivAt_kudlaGreenKernel hm hy).differentiableAt
  | succ n =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    set c : ℝ := 4 * Real.pi * (m : ℝ)
    have hc_pos : 0 < c := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
    have hev : iteratedDeriv (n + 1) (kudlaGreenKernel m) =ᶠ[𝓝 y]
        fun x ↦ c ^ (n + 1) * expIntJetTerm n (c * x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
      exact iteratedDeriv_succ_kudlaGreenKernel n hm hx
    have hlin : HasDerivAt (fun x : ℝ ↦ c * x) c y := by
      simpa using (hasDerivAt_id y).const_mul c
    have hd := ((hasDerivAt_expIntJetTerm n (mul_pos hc_pos hy)).comp y hlin).const_mul
      (c ^ (n + 1))
    exact hd.differentiableAt.congr_of_eventuallyEq hev

/-- **Exact `(n + 1)`-th `y`-Jet Derivative of `bhkryPrimitiveHeight` at `p ^ (r + 2)`**:
differentiation in `y` annihilates the non-Archimedean `Λ`-jump and isolates the pure two-term
archimedean Kudla Green jet difference. -/
theorem iteratedDeriv_succ_bhkryPrimitiveHeight_prime_pow_succ (χ : ℕ →* ℝ) (k : ℕ)
    (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) (n : ℕ) {p : ℕ} (hp : p.Prime) (r : ℕ)
    {y : ℝ} (hy : 0 < y) :
    iteratedDeriv (n + 1) (bhkryPrimitiveHeight χ k localMult archCoeff (p ^ (r + 2))) y =
      archCoeff (p ^ (r + 2)) * iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 2))) y -
        archCoeff (p ^ (r + 1)) * iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 1))) y := by
  set a : ℝ := (localMult p (r + 2) - localMult p (r + 1)) *
    ArithmeticFunction.vonMangoldt (p ^ (r + 2))
  set c₂ : ℝ := archCoeff (p ^ (r + 2))
  set c₁ : ℝ := archCoeff (p ^ (r + 1))
  have hm₂ : 1 ≤ p ^ (r + 2) := pow_pos hp.pos (r + 2)
  have hm₁ : 1 ≤ p ^ (r + 1) := pow_pos hp.pos (r + 1)
  have hfun : bhkryPrimitiveHeight χ k localMult archCoeff (p ^ (r + 2)) =
      fun x : ℝ ↦ a + (c₂ * kudlaGreenKernel (p ^ (r + 2)) x -
        c₁ * kudlaGreenKernel (p ^ (r + 1)) x) := by
    ext x
    exact bhkryPrimitiveHeight_prime_pow_succ χ k localMult archCoeff hp r x
  rw [hfun]
  have hstep : ∀ j : ℕ, ∀ z : ℝ, 0 < z →
      iteratedDeriv (j + 1)
          (fun x : ℝ ↦ a + (c₂ * kudlaGreenKernel (p ^ (r + 2)) x -
            c₁ * kudlaGreenKernel (p ^ (r + 1)) x)) z =
        c₂ * iteratedDeriv (j + 1) (kudlaGreenKernel (p ^ (r + 2))) z -
          c₁ * iteratedDeriv (j + 1) (kudlaGreenKernel (p ^ (r + 1))) z := by
    intro j
    induction j with
    | zero =>
      intro z hz
      rw [zero_add, iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_one]
      have hd₂ : HasDerivAt (kudlaGreenKernel (p ^ (r + 2)))
          (deriv (kudlaGreenKernel (p ^ (r + 2))) z) z := by
        have hd := hasDerivAt_kudlaGreenKernel hm₂ hz
        rwa [hd.deriv]
      have hd₁ : HasDerivAt (kudlaGreenKernel (p ^ (r + 1)))
          (deriv (kudlaGreenKernel (p ^ (r + 1))) z) z := by
        have hd := hasDerivAt_kudlaGreenKernel hm₁ hz
        rwa [hd.deriv]
      have htot : HasDerivAt
          (fun x : ℝ ↦ a + (c₂ * kudlaGreenKernel (p ^ (r + 2)) x -
            c₁ * kudlaGreenKernel (p ^ (r + 1)) x))
          (0 + (c₂ * deriv (kudlaGreenKernel (p ^ (r + 2))) z -
            c₁ * deriv (kudlaGreenKernel (p ^ (r + 1))) z)) z :=
        (hasDerivAt_const z a).add ((hd₂.const_mul c₂).sub (hd₁.const_mul c₁))
      rw [htot.deriv, zero_add]
    | succ j ih =>
      intro z hz
      rw [iteratedDeriv_succ (n := j + 1), iteratedDeriv_succ (n := j + 1),
        iteratedDeriv_succ (n := j + 1)]
      have hev :
          iteratedDeriv (j + 1)
              (fun x : ℝ ↦ a + (c₂ * kudlaGreenKernel (p ^ (r + 2)) x -
                c₁ * kudlaGreenKernel (p ^ (r + 1)) x)) =ᶠ[𝓝 z]
            fun x : ℝ ↦ c₂ * iteratedDeriv (j + 1) (kudlaGreenKernel (p ^ (r + 2))) x -
              c₁ * iteratedDeriv (j + 1) (kudlaGreenKernel (p ^ (r + 1))) x := by
        filter_upwards [isOpen_Ioi.mem_nhds hz] with x hx
        exact ih x hx
      rw [hev.deriv_eq,
        deriv_fun_sub ((differentiableAt_kudlaGreenKernel_iterated (j + 1) hm₂ hz).const_mul c₂)
          ((differentiableAt_kudlaGreenKernel_iterated (j + 1) hm₁ hz).const_mul c₁),
        deriv_const_mul_field, deriv_const_mul_field]
  exact hstep n y hy

/-- **Uniform Factorial Exponential Jet Bound for `bhkryPrimitiveHeight` at `p ^ (r + 2)`**:
whenever `1 ≤ 4π p^(r+1) y`, the `(n + 1)`-th `y`-derivative is bounded by the two-term factorial
exponential jet envelope. -/
theorem abs_iteratedDeriv_succ_bhkryPrimitiveHeight_prime_pow_succ_le (χ : ℕ →* ℝ) (k : ℕ)
    (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) (n : ℕ) {p : ℕ} (hp : p.Prime) (r : ℕ)
    {y : ℝ} (hy : 0 < y) (hpy : 1 ≤ 4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y) :
    |iteratedDeriv (n + 1) (bhkryPrimitiveHeight χ k localMult archCoeff (p ^ (r + 2))) y| ≤
      |archCoeff (p ^ (r + 2))| * (4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ)) ^ n *
          ((n + 1).factorial : ℝ) *
          Real.exp (-(4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y)) / y +
        |archCoeff (p ^ (r + 1))| * (4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ)) ^ n *
          ((n + 1).factorial : ℝ) *
          Real.exp (-(4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y)) / y := by
  rw [iteratedDeriv_succ_bhkryPrimitiveHeight_prime_pow_succ χ k localMult archCoeff n hp r hy]
  have hm₂ : 1 ≤ p ^ (r + 2) := pow_pos hp.pos (r + 2)
  have hm₁ : 1 ≤ p ^ (r + 1) := pow_pos hp.pos (r + 1)
  have hle_pow : ((p ^ (r + 1) : ℕ) : ℝ) ≤ ((p ^ (r + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right hp.pos (by omega : r + 1 ≤ r + 2)
  have hpy₂ : 1 ≤ 4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y := by
    have h4piy : 0 ≤ 4 * Real.pi * y := by positivity
    calc (1 : ℝ) ≤ 4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y := hpy
      _ = (4 * Real.pi * y) * ((p ^ (r + 1) : ℕ) : ℝ) := by ring
      _ ≤ (4 * Real.pi * y) * ((p ^ (r + 2) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hle_pow h4piy
      _ = 4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y := by ring
  have hb₂ := abs_iteratedDeriv_succ_kudlaGreenKernel_le n hm₂ hy hpy₂
  have hb₁ := abs_iteratedDeriv_succ_kudlaGreenKernel_le n hm₁ hy hpy
  calc |archCoeff (p ^ (r + 2)) * iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 2))) y -
          archCoeff (p ^ (r + 1)) * iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 1))) y|
      ≤ |archCoeff (p ^ (r + 2))| * |iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 2))) y| +
          |archCoeff (p ^ (r + 1))| * |iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 1))) y| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ |archCoeff (p ^ (r + 2))| *
          ((4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ)) ^ n * ((n + 1).factorial : ℝ) *
            Real.exp (-(4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y)) / y) +
        |archCoeff (p ^ (r + 1))| *
          ((4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ)) ^ n * ((n + 1).factorial : ℝ) *
            Real.exp (-(4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y)) / y) :=
        add_le_add (mul_le_mul_of_nonneg_left hb₂ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hb₁ (abs_nonneg _))
    _ = |archCoeff (p ^ (r + 2))| * (4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ)) ^ n *
          ((n + 1).factorial : ℝ) *
          Real.exp (-(4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y)) / y +
        |archCoeff (p ^ (r + 1))| * (4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ)) ^ n *
          ((n + 1).factorial : ℝ) *
          Real.exp (-(4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y)) / y := by ring

end ArchimedeanJetConvergence

/-! ### Section 4: Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness 1: exact prime-power evaluation of `bhkryPrimitiveFiniteHeight` at `p ^ 2 = 9`
for both `krSplitMult` (`= Λ(9) = log 3`) and `krInertMult`
(`= 13 * log 3 = localSiegelDensityFn 3 2 0 * Λ(9)`), together with exact vanishing at composite
`m = 6`. -/
private example :
    bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun _ j ↦ (krSplitMult j : ℝ)) 9 = Real.log 3 ∧
    bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 9 =
      13 * Real.log 3 ∧
    bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 9 =
      localSiegelDensityFn 3 2 0 * ArithmeticFunction.vonMangoldt 9 ∧
    bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 6 = 0 := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
  have hvm9 : ArithmeticFunction.vonMangoldt 9 = Real.log 3 := by
    rw [h9, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime hp3]
    norm_num
  have hsplit : bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun _ j ↦ (krSplitMult j : ℝ)) 9 =
      Real.log 3 := by
    rw [h9, bhkryPrimitiveFiniteHeight_split_prime_pow_succ (1 : ℕ →* ℝ) 1 hp3 0, ← h9, hvm9]
  have hinert_siegel :
      bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 9 =
        localSiegelDensityFn 3 2 0 * ArithmeticFunction.vonMangoldt 9 := by
    rw [h9]
    exact (bhkryPrimitiveFiniteHeight_inert_prime_pow_succ_eq_siegel (1 : ℕ →* ℝ) 1 hp3 0).1
  have hden : localSiegelDensityFn 3 2 0 = 13 := by
    rw [localSiegelDensityFn_zero]
    norm_num [Finset.sum_range_succ]
  have hinert_val :
      bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 9 =
        13 * Real.log 3 := by
    rw [hinert_siegel, hden, hvm9]
  have h6 : bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 6 = 0 :=
    bhkryPrimitiveFiniteHeight_nonPrimePow (1 : ℕ →* ℝ) 1 _ (by decide : ¬ IsPrimePow 6)
  exact ⟨hsplit, hinert_val, hinert_siegel, h6⟩

/-- Concrete witness 2: closed `SL(2, ℤ)` weight-`4` non-holomorphic BHKRY realization witnessing
exact prime-power `Λ(m)` isolation at `p = 2, 3`, composite vanishing at `m = 6`, and vanishing
cuspidal remainder. -/
private example :
    ∃ (Z₄ : ℕ → ℂ) (E'₄ : NonHolomorphicBhkryForm 𝒮ℒ 4 1),
      (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 E'₄.holPart).coeff m = Z₄ m) ∧
      mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ 2 = (Real.log 2 : ℂ) ∧
      mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ 3 = (Real.log 3 : ℂ) ∧
      mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ 6 = 0 := by
  obtain ⟨⟨Z₄, E'₄, _, _, _, hΦ4, hE4, _, _⟩, _⟩ :=
    exists_sl2z_c1_one_prime_hinge_sandwich_and_beurling
  have hdec := bhkry_deconv_prime_pow_and_composite one_pos (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    E'₄ E'₄ hΦ4 (1 : ℕ →* ℂ) 1 (fun n hn ↦ (hΦ4 n).trans (hE4 n hn))
  have hrem0 : ∀ m : ℕ, bhkryCuspidalRemainder E'₄ E'₄ m = 0 := fun m ↦ by
    rw [bhkryCuspidalRemainder_eq_sub one_pos, sub_self]
  have hmob0 : ∀ m : ℕ, mobiusCycleDeconv (1 : ℕ →* ℂ) (bhkryCuspidalRemainder E'₄ E'₄) m = 0 := by
    intro m
    rw [mobiusCycleDeconv_eq_antidiagonal]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [hrem0 x.2, smul_zero]
  have h2 : mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ 2 = (Real.log 2 : ℂ) := by
    have := hdec.1 Nat.prime_two 0
    simpa [hmob0] using this
  have h3 : mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ 3 = (Real.log 3 : ℂ) := by
    have := hdec.1 Nat.prime_three 0
    simpa [hmob0] using this
  have h6 : mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ 6 = 0 := by
    have := hdec.2 (by norm_num : 1 ≤ 6) (by decide : ¬ IsPrimePow 6)
    simpa [hmob0] using this
  exact ⟨Z₄, E'₄, hΦ4, h2, h3, h6⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BhkryHeightIdentity
