/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight.GreenCurrentHeight
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.LocalWhittakerInversion
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary Special-Cycle Arakelov Jet-Height Deconvolution and Archimedean Green Derivatives

This module establishes the non-Archimedean positivity, exact arithmetic special-cycle height
deconvolution, and Archimedean Kudla Green-function logarithmic and higher-order jet-derivative
compatibility bounds on unitary Shimura varieties, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-Archimedean Special-Cycle Local Intersection Multiplicity Positivity**:
   Proves strict positivity and monotonicity for weight-`k` divisor sums `weightedDivisorSum`,
   valuation-weighted multiplicities `weightedLocalValMult`, Kudla–Rapoport inert multiplicities
   `krInertMult` (including positive prime-power jumps `krInertMult p (r + 1) - krInertMult p r`),
   alternating inert multiplicities `krInertAltMult` (strictly positive for `p ≥ 3` or even `r`),
   and global finite intersection degrees `krFiniteDegree`, `krSplitFiniteDegree`, and
   `krInertFiniteDegree`.
2. **Finite & Arithmetic Special-Cycle Height Deconvolution**:
   Introduces `kudlaGreenKernel`, `convolvedFiniteHeight`, `convolvedArchHeight`, and
   `convolvedArithHeight`, proves the exact finite-plus-Archimedean splitting, exact weight-`k`
   Möbius deconvolution back to `krFiniteDegree` and `krArithDegree`, exact two-term prime-power
   deconvolution (`p^(r + 1)` ↔ `p^r`), and double deconvolution
   (`weightedMobiusDeconv 1 0 ∘ weightedMobiusDeconv χ k`), which annihilates the finite height
   on every non-prime-power and isolates strictly positive prime-power intersection jumps.
3. **Archimedean Green-Function Logarithmic Derivative and Higher-Order Jet Derivatives**:
   Identifies `expIntegralOne` with `kudlaExpIntegral` on `(0, ∞)` (inheriting the exact
   logarithmic singularity decomposition `E₁(t) = -log t + C_Kudla + R_Kudla(t)`), proves sharp
   two-sided logarithmic-derivative brackets
   `1 ≤ -d/dt log E₁(t) ≤ 1 + 1 / t` and
   `4π m ≤ -d/dy log E₁(4π m y) ≤ 4π m + 1 / y` with asymptotic limit `1`, and proves the exact
   closed-form `(n + 1)`-th jet derivative
   `iteratedDeriv (n + 1) expIntegralOne t =`
   `(-1)^(n + 1) e^{-t} ∑_{j=0}^n n^{\underline{j}} / t^(j + 1)`
   with two-sided exponential jet bounds.
4. **Jet-Height Compatibility Bounds for Arithmetic Special-Cycle Heights**:
   Proves explicit divisor-summed and deconvolved exponential error bounds between arithmetic and
   finite special-cycle heights, proves exact commutation of `(n + 1)`-th `y`-differentiation with
   divisor convolution (annihilating the finite intersection degree), derives uniform factorial
   exponential jet-height bounds, and establishes large-`y` convergence of single and double
   deconvolutions.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646, doi:10.2307/2952456.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682, doi:10.1007/s00222-010-0298-z.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125,
  doi:10.24033/ast.1128.
* S. Yu. Arakelov, *Intersection theory of divisors on an arithmetic surface*, Izv. Akad. Nauk SSSR
  Ser. Mat. **38** (1974), 1179–1192.
-/

public noncomputable section

open Filter Finset Topology
open PaperLib.LocalWhittakerInversion
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open scoped BigOperators Real

namespace PaperLib.CycleHeightDeconvolution

/-! ### Section 1: Non-Archimedean Local Intersection Multiplicity Positivity & Monotonicity -/

section LocalPositivity

/-- Lower bound `1 ≤ weightedDivisorSum χ k (p ^ r)` whenever `0 ≤ χ p` and `p` is prime. -/
theorem one_le_weightedDivisorSum_prime_pow {χ : ℕ →* ℝ} {p : ℕ} (hp : p.Prime)
    (hχ : 0 ≤ χ p) (k r : ℕ) :
    1 ≤ weightedDivisorSum χ k (p ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [weightedDivisorSum_prime_pow_succ χ k hp r]
    have hnonneg : 0 ≤ χ p * (p : ℝ) ^ k * weightedDivisorSum χ k (p ^ r) := by
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) ^ k := by positivity
      have hw_nn : 0 ≤ weightedDivisorSum χ k (p ^ r) := le_trans zero_le_one ih
      exact mul_nonneg (mul_nonneg hχ hp_nn) hw_nn
    linarith

/-- Strict positivity `0 < weightedDivisorSum χ k (p ^ r)` whenever `0 ≤ χ p` and `p` is prime. -/
theorem weightedDivisorSum_pos_of_nonneg {χ : ℕ →* ℝ} {p : ℕ} (hp : p.Prime)
    (hχ : 0 ≤ χ p) (k r : ℕ) :
    0 < weightedDivisorSum χ k (p ^ r) :=
  lt_of_lt_of_le zero_lt_one (one_le_weightedDivisorSum_prime_pow hp hχ k r)

/-- Non-negativity of `weightedLocalValMult χ k p (p ^ r)` whenever `0 ≤ χ p` and `p` is prime. -/
theorem weightedLocalValMult_nonneg_of_nonneg {χ : ℕ →* ℝ} {p : ℕ} (hp : p.Prime)
    (hχ : 0 ≤ χ p) (k r : ℕ) :
    0 ≤ weightedLocalValMult χ k p (p ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [weightedLocalValMult_prime_pow_succ χ k hp r]
    have hterm : 0 ≤ χ p * (p : ℝ) ^ k * weightedLocalValMult χ k p (p ^ r) :=
      mul_nonneg (mul_nonneg hχ (by positivity)) ih
    exact add_nonneg (Nat.cast_nonneg _) hterm

/-- Lower bound `(r : ℝ) ≤ weightedLocalValMult χ k p (p ^ r)` for `0 ≤ χ p` and `p` prime. -/
theorem natCast_le_weightedLocalValMult_prime_pow {χ : ℕ →* ℝ} {p : ℕ} (hp : p.Prime)
    (hχ : 0 ≤ χ p) (k r : ℕ) :
    (r : ℝ) ≤ weightedLocalValMult χ k p (p ^ r) := by
  cases r with
  | zero => simp
  | succ r =>
    rw [weightedLocalValMult_prime_pow_succ χ k hp r]
    have hnn : 0 ≤ χ p * (p : ℝ) ^ k * weightedLocalValMult χ k p (p ^ r) :=
      mul_nonneg (mul_nonneg hχ (by positivity))
        (weightedLocalValMult_nonneg_of_nonneg hp hχ k r)
    linarith

/-- Strict positivity `0 < weightedLocalValMult χ k p (p ^ r)` for `0 ≤ χ p`, `p` prime, and
`1 ≤ r`. -/
theorem weightedLocalValMult_pos_of_nonneg {χ : ℕ →* ℝ} {p : ℕ} (hp : p.Prime)
    (hχ : 0 ≤ χ p) (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    0 < weightedLocalValMult χ k p (p ^ r) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hr
  exact lt_of_lt_of_le hr_pos (natCast_le_weightedLocalValMult_prime_pow hp hχ k r)

/-- Strict monotonicity in the prime-power exponent `r` for `weightedLocalValMult χ k p (p ^ r)`
whenever `1 ≤ χ p` and `p` is prime. -/
theorem weightedLocalValMult_strictMono_of_one_le {χ : ℕ →* ℝ} {p : ℕ} (hp : p.Prime)
    (hχ : 1 ≤ χ p) (k : ℕ) :
    StrictMono (fun r : ℕ ↦ weightedLocalValMult χ k p (p ^ r)) := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  rw [weightedLocalValMult_prime_pow_succ χ k hp r]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hpk : (1 : ℝ) ≤ χ p * (p : ℝ) ^ k := by
    have hpow : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ hp1
    nlinarith
  have hnn : 0 ≤ weightedLocalValMult χ k p (p ^ r) :=
    weightedLocalValMult_nonneg_of_nonneg hp (le_trans zero_le_one hχ) k r
  have hmul : weightedLocalValMult χ k p (p ^ r) ≤
      χ p * (p : ℝ) ^ k * weightedLocalValMult χ k p (p ^ r) := by
    nlinarith
  have hrpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  linarith

/-- Strict monotonicity of the Kudla–Rapoport inert intersection multiplicity `krInertMult p`
for every `p ≥ 1`. -/
theorem krInertMult_strictMono {p : ℕ} (hp : 1 ≤ p) : StrictMono (krInertMult p) := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  rw [krInertMult_succ]
  have hmul : krInertMult p r ≤ p * krInertMult p r := Nat.le_mul_of_pos_left _ hp
  omega

/-- Strictly positive prime-power intersection jump `krInertMult p (r + 1) - krInertMult p r > 0`
for every `p ≥ 1` and `r : ℕ`. -/
theorem krInertMult_jump_pos {p : ℕ} (hp : 1 ≤ p) (r : ℕ) :
    (0 : ℝ) < (krInertMult p (r + 1) : ℝ) - (krInertMult p r : ℝ) := by
  have hlt : (krInertMult p r : ℝ) < (krInertMult p (r + 1) : ℝ) := by
    exact_mod_cast krInertMult_strictMono hp (Nat.lt_succ_self r)
  linarith

private lemma linear_lt_pow_add_two {p : ℕ} (hp : 3 ≤ p) :
    ∀ r : ℕ, 1 ≤ r → ((r : ℤ) + 2) * (p : ℤ) + ((r : ℤ) + 1) < (p : ℤ) ^ (r + 2) := by
  intro r hr
  induction r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have hdiff :
          (p : ℤ) ^ 3 - (3 * (p : ℤ) + 2) = ((p : ℤ) - 2) * ((p : ℤ) + 1) ^ 2 := by
        ring
      have hpos : (0 : ℤ) < ((p : ℤ) - 2) * ((p : ℤ) + 1) ^ 2 := by
        have h1 : (0 : ℤ) < (p : ℤ) - 2 := by linarith [hpz]
        have h2 : (0 : ℤ) < ((p : ℤ) + 1) ^ 2 := by positivity
        exact mul_pos h1 h2
      norm_num
      linarith [hdiff, hpos]
    | succ k =>
      have hprev := ih (Nat.succ_pos k)
      have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have hpow_ge : (p : ℤ) + 1 ≤ (p : ℤ) ^ (k + 3) := by
        have h1 : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ (k + 3) :=
          pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ (p : ℤ)) (by omega)
        nlinarith [hpz, h1]
      have hstep : (p : ℤ) ^ (k + 4) = (p : ℤ) * (p : ℤ) ^ (k + 3) := by rw [pow_succ']
      push_cast at hprev ⊢
      nlinarith [hpz, hprev, hpow_ge, hstep]

/-- Strict positivity of the alternating inert multiplicity `krInertAltMult p r` for every odd
prime modulus `p ≥ 3` and every valuation `r : ℕ`. -/
theorem krInertAltMult_pos_of_three_le {p : ℕ} (hp : 3 ≤ p) (r : ℕ) :
    0 < krInertAltMult p r := by
  cases r with
  | zero => simp
  | succ m =>
    have hmul := add_one_sq_mul_krInertAltMult p (m + 1)
    have hpos : (0 : ℤ) < ((p : ℤ) + 1) ^ 2 := by positivity
    have hlin := linear_lt_pow_add_two hp (m + 1) (Nat.succ_pos m)
    have hprod : 0 < ((p : ℤ) + 1) ^ 2 * krInertAltMult p (m + 1) := by
      rw [hmul]
      rcases Nat.even_or_odd (m + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
      · have h1 : (-1 : ℤ) ^ (m + 1) = 1 := by rw [hq, ← two_mul, pow_mul]; norm_num
        rw [h1, one_mul]
        positivity
      · have h1 : (-1 : ℤ) ^ (m + 1) = -1 := by rw [hq, pow_succ, pow_mul]; norm_num
        rw [h1]
        linarith
    exact pos_of_mul_pos_right hprod hpos.le

/-- Strict positivity of `krInertAltMult p r` for every `p ≥ 2` and every even valuation `r`. -/
theorem krInertAltMult_pos_of_even {p : ℕ} (hp : 2 ≤ p) {r : ℕ} (hr : Even r) :
    0 < krInertAltMult p r := by
  have hmul := add_one_sq_mul_krInertAltMult p r
  have hpos : (0 : ℤ) < ((p : ℤ) + 1) ^ 2 := by positivity
  obtain ⟨q, rfl⟩ := hr
  have h1 : (-1 : ℤ) ^ (q + q) = 1 := by rw [← two_mul, pow_mul]; norm_num
  have hprod : 0 < ((p : ℤ) + 1) ^ 2 * krInertAltMult p (q + q) := by
    rw [hmul, h1, one_mul]
    have hpow : (0 : ℤ) < (p : ℤ) ^ (q + q + 2) := pow_pos (by omega) _
    have hlin : (0 : ℤ) ≤ (((q + q : ℕ) : ℤ) + 2) * (p : ℤ) + (((q + q : ℕ) : ℤ) + 1) := by
      positivity
    linarith
  exact pos_of_mul_pos_right hprod hpos.le

private lemma add_eq_sum_primeFactors {f : ℕ → ℝ} (hf1 : f 1 = 0)
    (hfa : ∀ ⦃u v : ℕ⦄, u ≠ 0 → v ≠ 0 → Nat.Coprime u v → f (u * v) = f u + f v)
    {m : ℕ} (hm : m ≠ 0) :
    f m = ∑ p ∈ m.primeFactors, f (p ^ m.factorization p) := by
  have hfac : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm
  conv_lhs => rw [← hfac]
  have hgen : ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, p.Prime) →
      f (∏ p ∈ S, p ^ e p) = ∑ p ∈ S, f (p ^ e p) := by
    intro S e hS
    induction S using Finset.induction_on with
    | empty => simpa using hf1
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps, Finset.sum_insert hps]
      have hp : p.Prime := hS p (Finset.mem_insert_self p s)
      have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
      have hp_ne : p ^ e p ≠ 0 := pow_ne_zero _ hp.ne_zero
      have hs_ne : (∏ q ∈ s, q ^ e q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hs_pr q hq).ne_zero
      have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
        refine Nat.Coprime.prod_right fun q hq ↦ ?_
        exact ((Nat.coprime_primes hp (hs_pr q hq)).mpr fun h ↦ hps (h ▸ hq)).pow _ _
      rw [hfa hp_ne hs_ne hcop, ih hs_pr]
  exact hgen m.primeFactors m.factorization fun p hp ↦ (Nat.mem_primeFactors.mp hp).1

/-- Prime-factor sum representation of `krFiniteDegree localMult m` for `m ≠ 0`. -/
theorem krFiniteDegree_eq_sum_primeFactors (localMult : ℕ → ℕ → ℝ) {m : ℕ} (hm : m ≠ 0) :
    krFiniteDegree localMult m =
      ∑ p ∈ m.primeFactors, Real.log (p : ℝ) * localMult p (m.factorization p) := by
  rw [add_eq_sum_primeFactors (krFiniteDegree_one localMult)
    (fun _ _ hu hv hcop ↦ krFiniteDegree_mul_coprime localMult hu hv hcop) hm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpr : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hne : m.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  exact krFiniteDegree_prime_pow localMult hpr hne

/-- Non-negativity of `krFiniteDegree localMult m` whenever local intersection multiplicities at
prime divisors of `m` are non-negative. -/
theorem krFiniteDegree_nonneg {localMult : ℕ → ℕ → ℝ} {m : ℕ}
    (hnn : ∀ p ∈ m.primeFactors, 0 ≤ localMult p (m.factorization p)) :
    0 ≤ krFiniteDegree localMult m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rw [krFiniteDegree_eq_sum_primeFactors localMult hm0]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le)
  exact mul_nonneg hlog (hnn p hp)

/-- Strict positivity of `krFiniteDegree localMult m` for every `m > 1` with strictly positive
local intersection multiplicities at all prime divisors of `m`. -/
theorem krFiniteDegree_pos {localMult : ℕ → ℕ → ℝ} {m : ℕ} (hm : 1 < m)
    (hpos : ∀ p ∈ m.primeFactors, 0 < localMult p (m.factorization p)) :
    0 < krFiniteDegree localMult m := by
  have hm0 : m ≠ 0 := by omega
  rw [krFiniteDegree_eq_sum_primeFactors localMult hm0]
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  refine Finset.sum_pos (fun p hp ↦ ?_) hne
  have hlog : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt)
  exact mul_pos hlog (hpos p hp)

/-- Strict positivity of `krSplitFiniteDegree m` for every `m > 1`. -/
theorem krSplitFiniteDegree_pos {m : ℕ} (hm : 1 < m) : 0 < krSplitFiniteDegree m := by
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  exact lt_of_lt_of_le hlog (log_le_krSplitFiniteDegree (by omega))

/-- Strict positivity of `krInertFiniteDegree m` for every `m > 1`. -/
theorem krInertFiniteDegree_pos {m : ℕ} (hm : 1 < m) : 0 < krInertFiniteDegree m := by
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  exact lt_of_lt_of_le hlog (log_le_krInertFiniteDegree (by omega))

end LocalPositivity

/-! ### Section 2: Finite & Arithmetic Special-Cycle Height Deconvolution -/

section CycleHeightDeconvolution

/-- Scaled archimedean Kudla Green kernel `E₁(4π m y)` for index `m : ℕ` and height `y : ℝ`. -/
@[expose]
def kudlaGreenKernel (m : ℕ) (y : ℝ) : ℝ :=
  expIntegralOne (4 * Real.pi * (m : ℝ) * y)

/-- Splitting identity for `krArithDegree` into finite degree and scaled Kudla Green kernel. -/
theorem krArithDegree_eq_add (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) (m : ℕ) (y : ℝ) :
    krArithDegree localMult archCoeff m y =
      krFiniteDegree localMult m + archCoeff m * kudlaGreenKernel m y :=
  rfl

/-- Divisor-convolved finite special-cycle intersection height
`∑_{d ∣ m} χ(d) d^k · krFiniteDegree localMult (m / d)`. -/
@[expose]
def convolvedFiniteHeight (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  weightedDivisorConv χ k (krFiniteDegree localMult) m

/-- Divisor-convolved archimedean special-cycle Green height
`∑_{d ∣ m} χ(d) d^k · archCoeff(m / d) · E₁(4π (m / d) y)`. -/
@[expose]
def convolvedArchHeight (χ : ℕ →* ℝ) (k : ℕ) (archCoeff : ℕ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  weightedDivisorConv χ k (fun n ↦ archCoeff n * kudlaGreenKernel n y) m

/-- Divisor-convolved full arithmetic special-cycle height
`∑_{d ∣ m} χ(d) d^k · krArithDegree localMult archCoeff (m / d) y`. -/
@[expose]
def convolvedArithHeight (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ)
    (m : ℕ) (y : ℝ) : ℝ :=
  weightedDivisorConv χ k (fun n ↦ krArithDegree localMult archCoeff n y) m

/-- Exact finite-plus-archimedean decomposition of `convolvedArithHeight`. -/
theorem convolvedArithHeight_eq_add (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) (m : ℕ) (y : ℝ) :
    convolvedArithHeight χ k localMult archCoeff m y =
      convolvedFiniteHeight χ k localMult m + convolvedArchHeight χ k archCoeff m y :=
  weightedDivisorConv_add χ k (krFiniteDegree localMult)
    (fun n ↦ archCoeff n * kudlaGreenKernel n y) m

/-- Exact weight-`k` Möbius deconvolution recovers `krFiniteDegree` from `convolvedFiniteHeight`.
-/
theorem weightedMobiusDeconv_convolvedFiniteHeight (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    {m : ℕ} (hm : 0 < m) :
    weightedMobiusDeconv χ k (convolvedFiniteHeight χ k localMult) m =
      krFiniteDegree localMult m :=
  weightedMobiusDeconv_weightedDivisorConv χ k (krFiniteDegree localMult) hm

/-- Exact weight-`k` Möbius deconvolution recovers `archCoeff m * kudlaGreenKernel m y` from
`convolvedArchHeight`. -/
theorem weightedMobiusDeconv_convolvedArchHeight (χ : ℕ →* ℝ) (k : ℕ) (archCoeff : ℕ → ℝ)
    {m : ℕ} (hm : 0 < m) (y : ℝ) :
    weightedMobiusDeconv χ k (fun n ↦ convolvedArchHeight χ k archCoeff n y) m =
      archCoeff m * kudlaGreenKernel m y :=
  weightedMobiusDeconv_weightedDivisorConv χ k (fun n ↦ archCoeff n * kudlaGreenKernel n y) hm

/-- Exact weight-`k` Möbius deconvolution recovers `krArithDegree` from `convolvedArithHeight`. -/
theorem weightedMobiusDeconv_convolvedArithHeight (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) {m : ℕ} (hm : 0 < m) (y : ℝ) :
    weightedMobiusDeconv χ k (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y) m =
      krArithDegree localMult archCoeff m y :=
  weightedMobiusDeconv_weightedDivisorConv χ k
    (fun n ↦ krArithDegree localMult archCoeff n y) hm

/-- **Exact Two-Term Prime-Power Finite-Height Deconvolution (`p^{r+1}` ↔ `p^r`)**:
extracts `log p * localMult p (r + 1)` from two consecutive prime-power convolved heights. -/
theorem convolvedFiniteHeight_prime_pow_deconv (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    convolvedFiniteHeight χ k localMult (p ^ (r + 1)) -
        (χ p * (p : ℝ) ^ k) * convolvedFiniteHeight χ k localMult (p ^ r) =
      Real.log (p : ℝ) * localMult p (r + 1) := by
  have h1 := weightedMobiusDeconv_prime_pow_succ χ k (convolvedFiniteHeight χ k localMult) hp r
  have h2 := weightedMobiusDeconv_convolvedFiniteHeight χ k localMult
    (pow_pos hp.pos (r + 1))
  rw [h2, krFiniteDegree_prime_pow localMult hp (Nat.succ_ne_zero r), smul_eq_mul] at h1
  exact h1.symm

/-- Strict positivity of the two-term prime-power finite-height deconvolution whenever
`localMult p (r + 1) > 0`. -/
theorem convolvedFiniteHeight_prime_pow_deconv_pos (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    {p : ℕ} (hp : p.Prime) (r : ℕ) (hpos : 0 < localMult p (r + 1)) :
    0 < convolvedFiniteHeight χ k localMult (p ^ (r + 1)) -
        (χ p * (p : ℝ) ^ k) * convolvedFiniteHeight χ k localMult (p ^ r) := by
  rw [convolvedFiniteHeight_prime_pow_deconv χ k localMult hp r]
  exact mul_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) hpos

/-- **Exact Two-Term Prime-Power Arithmetic-Height Deconvolution (`p^{r+1}` ↔ `p^r`)**:
extracts `log p * localMult p (r + 1) + archCoeff(p^(r+1)) * E₁(4π p^(r+1) y)`. -/
theorem convolvedArithHeight_prime_pow_deconv (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (r : ℕ) (y : ℝ) :
    convolvedArithHeight χ k localMult archCoeff (p ^ (r + 1)) y -
        (χ p * (p : ℝ) ^ k) * convolvedArithHeight χ k localMult archCoeff (p ^ r) y =
      Real.log (p : ℝ) * localMult p (r + 1) +
        archCoeff (p ^ (r + 1)) * kudlaGreenKernel (p ^ (r + 1)) y := by
  have h1 := weightedMobiusDeconv_prime_pow_succ χ k
    (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y) hp r
  have h2 := weightedMobiusDeconv_convolvedArithHeight χ k localMult archCoeff
    (pow_pos hp.pos (r + 1)) y
  rw [h2, krArithDegree_eq_add, krFiniteDegree_prime_pow localMult hp (Nat.succ_ne_zero r),
    smul_eq_mul] at h1
  exact h1.symm

/-- **Double Deconvolution Annihilation on Non-Prime-Powers (Finite Height)**:
`weightedMobiusDeconv 1 0 ∘ weightedMobiusDeconv χ k` kills `convolvedFiniteHeight` on every
`m` that is not a prime power. -/
theorem double_deconv_convolvedFiniteHeight_eq_zero_of_not_isPrimePow (χ : ℕ →* ℝ) (k : ℕ)
    (localMult : ℕ → ℕ → ℝ) {m : ℕ} (hm : ¬ IsPrimePow m) :
    weightedMobiusDeconv (1 : ℕ →* ℝ) 0
      (weightedMobiusDeconv χ k (convolvedFiniteHeight χ k localMult)) m = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hcongr :
      weightedMobiusDeconv (1 : ℕ →* ℝ) 0
          (weightedMobiusDeconv χ k (convolvedFiniteHeight χ k localMult)) m =
        weightedMobiusDeconv (1 : ℕ →* ℝ) 0 (krFiniteDegree localMult) m := by
    rw [weightedMobiusDeconv_eq_sum, weightedMobiusDeconv_eq_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hpos : 0 < m / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)
    rw [weightedMobiusDeconv_convolvedFiniteHeight χ k localMult hpos]
  rw [hcongr]
  refine mobiusDeconv_additive_eq_zero_of_not_isPrimePow (krFiniteDegree_one localMult) ?_ hm
  intro u v hcop
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [Nat.coprime_zero_left] at hcop; subst hcop; simp
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [Nat.coprime_zero_right] at hcop; subst hcop; simp
  exact krFiniteDegree_mul_coprime localMult hu0 hv0 hcop

/-- **Double Deconvolution Prime Isolation (Finite Height)**: at a prime `p`, double deconvolution
extracts `Real.log p * localMult p 1`. -/
theorem double_deconv_convolvedFiniteHeight_prime (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    {p : ℕ} (hp : p.Prime) :
    weightedMobiusDeconv (1 : ℕ →* ℝ) 0
      (weightedMobiusDeconv χ k (convolvedFiniteHeight χ k localMult)) p =
      Real.log (p : ℝ) * localMult p 1 := by
  rw [weightedMobiusDeconv_prime (1 : ℕ →* ℝ) 0 _ hp,
    weightedMobiusDeconv_convolvedFiniteHeight χ k localMult hp.pos,
    weightedMobiusDeconv_convolvedFiniteHeight χ k localMult Nat.zero_lt_one,
    krFiniteDegree_prime localMult hp, krFiniteDegree_one]
  simp

/-- **Double Deconvolution Prime-Power Jump Isolation (Finite Height)**: at `p^(r + 2)`, double
deconvolution extracts the pure local intersection jump
`Real.log p * (localMult p (r + 2) - localMult p (r + 1))`. -/
theorem double_deconv_convolvedFiniteHeight_prime_pow_succ (χ : ℕ →* ℝ) (k : ℕ)
    (localMult : ℕ → ℕ → ℝ) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    weightedMobiusDeconv (1 : ℕ →* ℝ) 0
      (weightedMobiusDeconv χ k (convolvedFiniteHeight χ k localMult)) (p ^ (r + 2)) =
      Real.log (p : ℝ) * (localMult p (r + 2) - localMult p (r + 1)) := by
  rw [show r + 2 = (r + 1) + 1 from rfl,
    mobiusDeconv_additive_prime_pow_succ _ hp (r + 1),
    weightedMobiusDeconv_convolvedFiniteHeight χ k localMult (pow_pos hp.pos _),
    weightedMobiusDeconv_convolvedFiniteHeight χ k localMult (pow_pos hp.pos _),
    krFiniteDegree_prime_pow localMult hp (Nat.succ_ne_zero _),
    krFiniteDegree_prime_pow localMult hp (Nat.succ_ne_zero _)]
  ring

/-- **Strict Positivity of Double-Deconvolved Inert Special-Cycle Heights on Every Prime Power**:
for `krInertMult`, the double deconvolution of `convolvedFiniteHeight` is strictly positive at
`p ^ (r + 1)` for every prime `p` and `r : ℕ`. -/
theorem double_deconv_convolvedFiniteHeight_inert_pos (χ : ℕ →* ℝ) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (r : ℕ) :
    0 < weightedMobiusDeconv (1 : ℕ →* ℝ) 0
      (weightedMobiusDeconv χ k (convolvedFiniteHeight χ k (fun q j ↦ (krInertMult q j : ℝ))))
      (p ^ (r + 1)) := by
  cases r with
  | zero =>
    rw [pow_one, double_deconv_convolvedFiniteHeight_prime χ k _ hp]
    exact mul_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
      (by exact_mod_cast krInertMult_pos p 1)
  | succ r =>
    rw [double_deconv_convolvedFiniteHeight_prime_pow_succ χ k _ hp r]
    exact mul_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
      (krInertMult_jump_pos hp.pos (r + 1))

/-- **Double Deconvolution of Full Arithmetic Height at Non-Prime-Powers**: isolates the pure
archimedean remainder `weightedMobiusDeconv 1 0 (fun n ↦ archCoeff n * kudlaGreenKernel n y) m`. -/
theorem double_deconv_convolvedArithHeight_nonPrimePow (χ : ℕ →* ℝ) (k : ℕ)
    (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) {m : ℕ} (hm : ¬ IsPrimePow m) (y : ℝ) :
    weightedMobiusDeconv (1 : ℕ →* ℝ) 0
        (weightedMobiusDeconv χ k (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y)) m =
      weightedMobiusDeconv (1 : ℕ →* ℝ) 0
        (weightedMobiusDeconv χ k (fun n ↦ convolvedArchHeight χ k archCoeff n y)) m := by
  have hfn :
      (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y) =
        convolvedFiniteHeight χ k localMult +
          (fun n ↦ convolvedArchHeight χ k archCoeff n y) := by
    ext n
    exact convolvedArithHeight_eq_add χ k localMult archCoeff n y
  have hdeconv :
      weightedMobiusDeconv χ k (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y) =
        weightedMobiusDeconv χ k (convolvedFiniteHeight χ k localMult) +
          weightedMobiusDeconv χ k (fun n ↦ convolvedArchHeight χ k archCoeff n y) := by
    ext n
    rw [hfn, weightedMobiusDeconv_add]
    rfl
  rw [hdeconv, weightedMobiusDeconv_add,
    double_deconv_convolvedFiniteHeight_eq_zero_of_not_isPrimePow χ k localMult hm, zero_add]

/-- **Double Deconvolution of Full Arithmetic Height at Prime Powers `p ^ (r + 2)`**: splits
cleanly into the local finite jump plus the two-term archimedean Green difference. -/
theorem double_deconv_convolvedArithHeight_prime_pow_succ (χ : ℕ →* ℝ) (k : ℕ)
    (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (r : ℕ) (y : ℝ) :
    weightedMobiusDeconv (1 : ℕ →* ℝ) 0
        (weightedMobiusDeconv χ k
          (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y)) (p ^ (r + 2)) =
      Real.log (p : ℝ) * (localMult p (r + 2) - localMult p (r + 1)) +
        (archCoeff (p ^ (r + 2)) * kudlaGreenKernel (p ^ (r + 2)) y -
          archCoeff (p ^ (r + 1)) * kudlaGreenKernel (p ^ (r + 1)) y) := by
  rw [show r + 2 = (r + 1) + 1 from rfl,
    mobiusDeconv_additive_prime_pow_succ _ hp (r + 1),
    weightedMobiusDeconv_convolvedArithHeight χ k localMult archCoeff (pow_pos hp.pos _) y,
    weightedMobiusDeconv_convolvedArithHeight χ k localMult archCoeff (pow_pos hp.pos _) y,
    krArithDegree_eq_add, krArithDegree_eq_add,
    krFiniteDegree_prime_pow localMult hp (Nat.succ_ne_zero _),
    krFiniteDegree_prime_pow localMult hp (Nat.succ_ne_zero _)]
  ring

end CycleHeightDeconvolution

/-! ### Section 3: Archimedean Green Logarithmic Derivative & Higher-Order Jet Derivatives -/

section ArchimedeanGreenJets

/-- Exact equality between the two Kudla exponential-integral kernels `expIntegralOne` and
`kudlaExpIntegral` on `(0, ∞)`. -/
theorem expIntegralOne_eq_kudlaExpIntegral {t : ℝ} (ht : 0 < t) :
    expIntegralOne t = kudlaExpIntegral t :=
  (expIntegralOne_eq_integral_Ioi ht).trans (kudlaExpIntegral_eq_integral_Ioi ht).symm

/-- Exact logarithmic singularity decomposition of `expIntegralOne t` (`t > 0`):
`E₁(t) = -log t + kudlaLogConst + kudlaLogRemainder t`. -/
theorem expIntegralOne_eq_sub_log_add_regular {t : ℝ} (ht : 0 < t) :
    expIntegralOne t = -Real.log t + kudlaLogConst + kudlaLogRemainder t := by
  rw [expIntegralOne_eq_kudlaExpIntegral ht, kudlaExpIntegral_eq_sub_log_add_regular ht]

/-- Logarithmic singularity remainder bound for the scaled Kudla Green kernel `E₁(4π m y)`:
`|E₁(4π m y) + log(4π m y) - kudlaLogConst| ≤ 4π m y` for `m ≥ 1` and `y > 0`. -/
theorem abs_kudlaGreenKernel_add_log_sub_const_le {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    |kudlaGreenKernel m y + Real.log (4 * Real.pi * (m : ℝ) * y) - kudlaLogConst| ≤
      4 * Real.pi * (m : ℝ) * y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have ht : 0 < 4 * Real.pi * (m : ℝ) * y :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) hy
  have hdec := expIntegralOne_eq_sub_log_add_regular ht
  have hrem := kudlaLogRemainder_bounds ht.le
  have hsub : kudlaGreenKernel m y + Real.log (4 * Real.pi * (m : ℝ) * y) - kudlaLogConst =
      kudlaLogRemainder (4 * Real.pi * (m : ℝ) * y) := by
    rw [kudlaGreenKernel, hdec]
    ring
  rw [hsub, abs_of_nonneg hrem.1]
  exact hrem.2

/-- Exact logarithmic derivative of `expIntegralOne` at every `t > 0`:
`d/dt log E₁(t) = -exp(-t) / (t * E₁(t))`. -/
theorem hasDerivAt_log_expIntegralOne {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ Real.log (expIntegralOne x))
      (-(Real.exp (-t) / (t * expIntegralOne t))) t := by
  have hpos : expIntegralOne t ≠ 0 := (expIntegralOne_pos ht).ne'
  have hcomp := (hasDerivAt_expIntegralOne ht).log hpos
  convert hcomp using 1
  field_simp [ht.ne', hpos]

/-- Explicit derivative formula `deriv (log ∘ expIntegralOne) t = -exp(-t) / (t * E₁(t))`. -/
theorem deriv_log_expIntegralOne {t : ℝ} (ht : 0 < t) :
    deriv (fun x : ℝ ↦ Real.log (expIntegralOne x)) t =
      -(Real.exp (-t) / (t * expIntegralOne t)) :=
  (hasDerivAt_log_expIntegralOne ht).deriv

/-- **Sharp Two-Sided Logarithmic Derivative Bracket for `expIntegralOne`**:
`1 ≤ -d/dt log E₁(t) ≤ 1 + 1 / t` for every `t > 0`. -/
theorem neg_deriv_log_expIntegralOne_bounds {t : ℝ} (ht : 0 < t) :
    1 ≤ -deriv (fun x : ℝ ↦ Real.log (expIntegralOne x)) t ∧
      -deriv (fun x : ℝ ↦ Real.log (expIntegralOne x)) t ≤ 1 + 1 / t := by
  rw [deriv_log_expIntegralOne ht, neg_neg]
  have he1_pos : 0 < expIntegralOne t := expIntegralOne_pos ht
  have hte1_pos : 0 < t * expIntegralOne t := mul_pos ht he1_pos
  have hsand := expIntegralOne_sandwich ht
  constructor
  · rw [one_le_div hte1_pos]
    have hmul := mul_le_mul_of_nonneg_left hsand.2 ht.le
    rw [mul_div_cancel₀ _ ht.ne'] at hmul
    exact hmul
  · rw [div_le_iff₀ hte1_pos]
    have hmul := mul_le_mul_of_nonneg_left hsand.1 ht.le
    have h1t : 1 + 1 / t = (t + 1) / t := by field_simp [ht.ne']
    rw [h1t]
    have hprod : (t + 1) / t * (t * (Real.exp (-t) / (t + 1))) = Real.exp (-t) := by
      have ht1 : t + 1 ≠ 0 := by linarith
      field_simp [ht.ne', ht1]
    calc Real.exp (-t)
        = (t + 1) / t * (t * (Real.exp (-t) / (t + 1))) := hprod.symm
      _ ≤ (t + 1) / t * (t * expIntegralOne t) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Large-argument logarithmic-derivative limit `-d/dt log E₁(t) → 1` as `t → ∞`. -/
theorem tendsto_neg_deriv_log_expIntegralOne :
    Tendsto (fun t : ℝ ↦ -deriv (fun x : ℝ ↦ Real.log (expIntegralOne x)) t) atTop (𝓝 1) := by
  have hlow : ∀ᶠ t : ℝ in atTop,
      (1 : ℝ) ≤ -deriv (fun x : ℝ ↦ Real.log (expIntegralOne x)) t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (neg_deriv_log_expIntegralOne_bounds ht).1
  have hup : ∀ᶠ t : ℝ in atTop,
      -deriv (fun x : ℝ ↦ Real.log (expIntegralOne x)) t ≤ 1 + 1 / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (neg_deriv_log_expIntegralOne_bounds ht).2
  have htend_up : Tendsto (fun t : ℝ ↦ (1 : ℝ) + 1 / t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_up hlow hup

/-- Exact `y`-derivative of the scaled Kudla Green kernel:
`d/dy E₁(4π m y) = -exp(-4π m y) / y` for `m ≥ 1` and `y > 0`. -/
theorem hasDerivAt_kudlaGreenKernel {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (kudlaGreenKernel m) (-(Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y)) y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  set c : ℝ := 4 * Real.pi * (m : ℝ)
  have hc_pos : 0 < c := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
  have hlin : HasDerivAt (fun x : ℝ ↦ c * x) c y := by
    simpa using (hasDerivAt_id y).const_mul c
  have hcomp := (hasDerivAt_expIntegralOne (mul_pos hc_pos hy)).comp y hlin
  have hfun : (expIntegralOne ∘ fun x : ℝ ↦ c * x) = kudlaGreenKernel m := rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  rw [show 4 * Real.pi * (m : ℝ) * y = c * y from rfl]
  field_simp [hc_pos.ne', hy.ne']

/-- Exact logarithmic `y`-derivative of the scaled Kudla Green kernel `kudlaGreenKernel m`:
`d/dy log E₁(4π m y) = -exp(-4π m y) / (y * E₁(4π m y))`. -/
theorem hasDerivAt_log_kudlaGreenKernel {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ Real.log (kudlaGreenKernel m x))
      (-(Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (y * kudlaGreenKernel m y))) y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have ht_pos : 0 < 4 * Real.pi * (m : ℝ) * y :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) hy
  have hpos : kudlaGreenKernel m y ≠ 0 := (expIntegralOne_pos ht_pos).ne'
  have hcomp := (hasDerivAt_kudlaGreenKernel hm hy).log hpos
  convert hcomp using 1
  field_simp [hy.ne', hpos]

/-- **Sharp Two-Sided Logarithmic Derivative Bounds for `kudlaGreenKernel m`**:
`4π m ≤ -d/dy log E₁(4π m y) ≤ 4π m + 1 / y` for every `m ≥ 1` and `y > 0`. -/
theorem neg_deriv_log_kudlaGreenKernel_bounds {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    4 * Real.pi * (m : ℝ) ≤ -deriv (fun x : ℝ ↦ Real.log (kudlaGreenKernel m x)) y ∧
      -deriv (fun x : ℝ ↦ Real.log (kudlaGreenKernel m x)) y ≤ 4 * Real.pi * (m : ℝ) + 1 / y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  set c : ℝ := 4 * Real.pi * (m : ℝ)
  have hc_pos : 0 < c := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
  have ht_pos : 0 < c * y := mul_pos hc_pos hy
  have hbd := neg_deriv_log_expIntegralOne_bounds ht_pos
  rw [deriv_log_expIntegralOne ht_pos, neg_neg] at hbd
  rw [(hasDerivAt_log_kudlaGreenKernel hm hy).deriv, neg_neg]
  have hscale :
      Real.exp (-(c * y)) / (y * kudlaGreenKernel m y) =
        c * (Real.exp (-(c * y)) / (c * y * expIntegralOne (c * y))) := by
    have he1_ne : expIntegralOne (c * y) ≠ 0 := (expIntegralOne_pos ht_pos).ne'
    change Real.exp (-(c * y)) / (y * expIntegralOne (c * y)) = _
    field_simp [hc_pos.ne', hy.ne', he1_ne]
  rw [hscale]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hbd.1 hc_pos.le
    linarith
  · have h2 := mul_le_mul_of_nonneg_left hbd.2 hc_pos.le
    have hrhs : c * (1 + 1 / (c * y)) = c + 1 / y := by field_simp [hc_pos.ne', hy.ne']
    linarith

/-- Closed-form `(n + 1)`-th jet derivative of the exponential integral `E₁(t)`:
`(-1)^(n + 1) * exp(-t) * ∑_{j=0}^n n^{\underline{j}} / t^(j + 1)`. -/
@[expose]
def expIntJetTerm (n : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * Real.exp (-t) *
    ∑ j ∈ Finset.range (n + 1), (Nat.descFactorial n j : ℝ) / t ^ (j + 1)

@[simp]
theorem expIntJetTerm_zero (t : ℝ) : expIntJetTerm 0 t = -(Real.exp (-t) / t) := by
  simp [expIntJetTerm]
  ring

private lemma descFactorial_step (n j : ℕ) (hj : j ≤ n) :
    Nat.descFactorial n (j + 1) + (j + 1) * Nat.descFactorial n j =
      Nat.descFactorial (n + 1) (j + 1) := by
  rw [Nat.descFactorial_succ, Nat.succ_descFactorial_succ]
  have h1 : (n - j) * Nat.descFactorial n j + (j + 1) * Nat.descFactorial n j =
      (n - j + (j + 1)) * Nat.descFactorial n j := by ring
  rw [h1, show n - j + (j + 1) = n + 1 by omega]

/-- Exact derivative recursion `d/dt expIntJetTerm n t = expIntJetTerm (n + 1) t` for `t > 0`. -/
theorem hasDerivAt_expIntJetTerm (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (expIntJetTerm n) (expIntJetTerm (n + 1) t) t := by
  have ht_ne : t ≠ 0 := ht.ne'
  have hpre : HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ (n + 1) * Real.exp (-x))
      (-((-1 : ℝ) ^ (n + 1) * Real.exp (-t))) t := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    convert hexp.const_mul ((-1 : ℝ) ^ (n + 1)) using 1
    ring
  have hterm : ∀ j ∈ Finset.range (n + 1),
      HasDerivAt (fun x : ℝ ↦ (Nat.descFactorial n j : ℝ) / x ^ (j + 1))
        (-((Nat.descFactorial n j : ℝ) * ((j + 1 : ℕ) : ℝ) / t ^ (j + 2))) t := by
    intro j _
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * t ^ j) t :=
      hasDerivAt_pow (j + 1) t
    have hdiv := (hasDerivAt_const t (Nat.descFactorial n j : ℝ)).div hpow (pow_ne_zero _ ht_ne)
    convert hdiv using 1
    field_simp [ht_ne]
    ring
  have hsum := HasDerivAt.fun_sum hterm
  have hprod := hpre.fun_mul hsum
  have hfun : expIntJetTerm n =
      fun x : ℝ ↦ (-1 : ℝ) ^ (n + 1) * Real.exp (-x) *
        ∑ j ∈ Finset.range (n + 1), (Nat.descFactorial n j : ℝ) / x ^ (j + 1) := rfl
  rw [hfun]
  convert hprod using 1
  unfold expIntJetTerm
  have hS :
      ∑ j ∈ Finset.range (n + 2), (Nat.descFactorial (n + 1) j : ℝ) / t ^ (j + 1) =
        ∑ j ∈ Finset.range (n + 1), (Nat.descFactorial n j : ℝ) / t ^ (j + 1) +
          ∑ j ∈ Finset.range (n + 1),
            ((Nat.descFactorial n j : ℝ) * ((j + 1 : ℕ) : ℝ) / t ^ (j + 2)) := by
    rw [Finset.sum_range_succ' (fun j ↦ (Nat.descFactorial (n + 1) j : ℝ) / t ^ (j + 1)) (n + 1)]
    have hsplit :
        ∑ j ∈ Finset.range (n + 1), (Nat.descFactorial n j : ℝ) / t ^ (j + 1) =
          1 / t + ∑ j ∈ Finset.range (n + 1), (Nat.descFactorial n (j + 1) : ℝ) / t ^ (j + 2) := by
      have h0 := Finset.sum_range_succ'
        (fun j ↦ (Nat.descFactorial n j : ℝ) / t ^ (j + 1)) n
      have h1 := Finset.sum_range_succ
        (fun j ↦ (Nat.descFactorial n (j + 1) : ℝ) / t ^ (j + 2)) n
      have hvan : Nat.descFactorial n (n + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self n)
      rw [hvan, Nat.cast_zero, zero_div, add_zero] at h1
      rw [h0, h1, Nat.descFactorial_zero, Nat.cast_one, pow_one, add_comm]
    rw [hsplit, add_assoc, ← Finset.sum_add_distrib, Nat.descFactorial_zero, Nat.cast_one,
      pow_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hstep : ((Nat.descFactorial n (j + 1) : ℝ) +
        ((j + 1 : ℕ) : ℝ) * (Nat.descFactorial n j : ℝ)) =
        (Nat.descFactorial (n + 1) (j + 1) : ℝ) := by
      exact_mod_cast descFactorial_step n j hle
    rw [← add_div, mul_comm (Nat.descFactorial n j : ℝ), hstep]
  rw [hS, Finset.sum_neg_distrib, pow_succ (-1 : ℝ) (n + 1)]
  ring

/-- **Exact Higher-Order Jet Derivatives of `expIntegralOne`**:
for every `n : ℕ` and `t > 0`, `iteratedDeriv (n + 1) expIntegralOne t = expIntJetTerm n t`. -/
theorem iteratedDeriv_succ_expIntegralOne (n : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv (n + 1) expIntegralOne t = expIntJetTerm n t := by
  induction n generalizing t with
  | zero =>
    rw [zero_add, iteratedDeriv_one, (hasDerivAt_expIntegralOne ht).deriv, expIntJetTerm_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (n + 1) expIntegralOne =ᶠ[𝓝 t] expIntJetTerm n := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      exact ih hx
    rw [hev.deriv_eq, (hasDerivAt_expIntJetTerm n ht).deriv]

/-- Lower bound `exp(-t) / t ≤ |iteratedDeriv (n + 1) expIntegralOne t|` for all `n : ℕ` and
`t > 0`. -/
theorem exp_div_le_abs_iteratedDeriv_succ_expIntegralOne (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) / t ≤ |iteratedDeriv (n + 1) expIntegralOne t| := by
  rw [iteratedDeriv_succ_expIntegralOne n ht, expIntJetTerm, abs_mul, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), (Nat.descFactorial n j : ℝ) / t ^ (j + 1) :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  rw [abs_of_nonneg hsum_nn]
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hge := Finset.single_le_sum
    (f := fun j ↦ (Nat.descFactorial n j : ℝ) / t ^ (j + 1)) (fun _ _ ↦ by positivity) h0
  simp only [Nat.descFactorial_zero, Nat.cast_one, zero_add, pow_one] at hge
  calc Real.exp (-t) / t
      = Real.exp (-t) * (1 / t) := by rw [mul_one_div]
    _ ≤ Real.exp (-t) * ∑ j ∈ Finset.range (n + 1), (Nat.descFactorial n j : ℝ) / t ^ (j + 1) :=
          mul_le_mul_of_nonneg_left hge (Real.exp_pos _).le

private lemma descFactorial_le_factorial (n j : ℕ) : Nat.descFactorial n j ≤ n.factorial := by
  by_cases hj : j ≤ n
  · have hmul : Nat.descFactorial n j * (n - j).factorial = n.factorial := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hlt : j ≤ n := by omega
        have hpos : 0 < n - j := by omega
        have hfac : (n - j) * (n - (j + 1)).factorial = (n - j).factorial := by
          rw [show n - (j + 1) = (n - j) - 1 by omega]
          exact Nat.mul_factorial_pred hpos.ne'
        calc Nat.descFactorial n (j + 1) * (n - (j + 1)).factorial
            = (n - j) * Nat.descFactorial n j * (n - (j + 1)).factorial := by
                rw [Nat.descFactorial_succ]
          _ = Nat.descFactorial n j * ((n - j) * (n - (j + 1)).factorial) := by ring
          _ = Nat.descFactorial n j * (n - j).factorial := by rw [hfac]
          _ = n.factorial := ih hlt
    exact Nat.le_of_mul_le_mul_right
      (by rw [hmul]; exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
      (Nat.factorial_pos _)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hj)]
    exact Nat.zero_le _

/-- Uniform factorial jet-derivative upper bound for `expIntegralOne` on `[1, ∞)`:
`|iteratedDeriv (n + 1) expIntegralOne t| ≤ (n + 1)! * exp(-t) / t`. -/
theorem abs_iteratedDeriv_succ_expIntegralOne_le (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    |iteratedDeriv (n + 1) expIntegralOne t| ≤
      ((n + 1).factorial : ℝ) * Real.exp (-t) / t := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [iteratedDeriv_succ_expIntegralOne n ht_pos, expIntJetTerm, abs_mul, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), (Nat.descFactorial n j : ℝ) / t ^ (j + 1) :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  rw [abs_of_nonneg hsum_nn]
  have hsum_le :
      ∑ j ∈ Finset.range (n + 1), (Nat.descFactorial n j : ℝ) / t ^ (j + 1) ≤
        ((n + 1).factorial : ℝ) / t := by
    calc ∑ j ∈ Finset.range (n + 1), (Nat.descFactorial n j : ℝ) / t ^ (j + 1)
        ≤ ∑ _j ∈ Finset.range (n + 1), (n.factorial : ℝ) / t := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hnum : (Nat.descFactorial n j : ℝ) ≤ (n.factorial : ℝ) := by
            exact_mod_cast descFactorial_le_factorial n j
          have hden : t ≤ t ^ (j + 1) := by
            calc t = t ^ 1 := (pow_one t).symm
              _ ≤ t ^ (j + 1) := pow_le_pow_right₀ ht (Nat.succ_le_succ (Nat.zero_le j))
          exact div_le_div₀ (by positivity) hnum ht_pos hden
      _ = ((n + 1 : ℕ) : ℝ) * ((n.factorial : ℝ) / t) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((n + 1).factorial : ℝ) / t := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_div_assoc]
  calc Real.exp (-t) * ∑ j ∈ Finset.range (n + 1), (Nat.descFactorial n j : ℝ) / t ^ (j + 1)
      ≤ Real.exp (-t) * (((n + 1).factorial : ℝ) / t) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    _ = ((n + 1).factorial : ℝ) * Real.exp (-t) / t := by ring

/-- Exact `(n + 1)`-th `y`-derivative of the scaled Kudla Green kernel `kudlaGreenKernel m`. -/
theorem iteratedDeriv_succ_kudlaGreenKernel (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv (n + 1) (kudlaGreenKernel m) y =
      (4 * Real.pi * (m : ℝ)) ^ (n + 1) *
        expIntJetTerm n (4 * Real.pi * (m : ℝ) * y) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  set c : ℝ := 4 * Real.pi * (m : ℝ)
  have hc_pos : 0 < c := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
  induction n generalizing y with
  | zero =>
    rw [zero_add, pow_one, iteratedDeriv_one, (hasDerivAt_kudlaGreenKernel hm hy).deriv,
      expIntJetTerm_zero, show 4 * Real.pi * (m : ℝ) * y = c * y from rfl]
    field_simp [hc_pos.ne', hy.ne']
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (n + 1) (kudlaGreenKernel m) =ᶠ[𝓝 y]
        (fun x ↦ c ^ (n + 1) * expIntJetTerm n (c * x)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
      exact ih hx
    rw [hev.deriv_eq]
    have hlin : HasDerivAt (fun x : ℝ ↦ c * x) c y := by
      simpa using (hasDerivAt_id y).const_mul c
    have hcomp : HasDerivAt (fun x : ℝ ↦ c ^ (n + 1) * expIntJetTerm n (c * x))
        (c ^ (n + 1) * (expIntJetTerm (n + 1) (c * y) * c)) y :=
      ((hasDerivAt_expIntJetTerm n (mul_pos hc_pos hy)).comp y hlin).const_mul (c ^ (n + 1))
    rw [hcomp.deriv, pow_succ]
    ring

/-- Uniform factorial exponential jet-derivative bound for `kudlaGreenKernel m` whenever
`1 ≤ 4π m y`. -/
theorem abs_iteratedDeriv_succ_kudlaGreenKernel_le (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : 0 < y) (hmy : 1 ≤ 4 * Real.pi * (m : ℝ) * y) :
    |iteratedDeriv (n + 1) (kudlaGreenKernel m) y| ≤
      (4 * Real.pi * (m : ℝ)) ^ n * ((n + 1).factorial : ℝ) *
        Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  set c : ℝ := 4 * Real.pi * (m : ℝ)
  have hc_pos : 0 < c := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
  have ht_pos : 0 < c * y := mul_pos hc_pos hy
  rw [iteratedDeriv_succ_kudlaGreenKernel n hm hy, abs_mul,
    abs_of_pos (pow_pos hc_pos (n + 1)), ← iteratedDeriv_succ_expIntegralOne n ht_pos]
  have hbd := abs_iteratedDeriv_succ_expIntegralOne_le n hmy
  calc c ^ (n + 1) * |iteratedDeriv (n + 1) expIntegralOne (c * y)|
      ≤ c ^ (n + 1) * (((n + 1).factorial : ℝ) * Real.exp (-(c * y)) / (c * y)) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = c ^ n * ((n + 1).factorial : ℝ) * Real.exp (-(c * y)) / y := by
        rw [pow_succ]; field_simp [hc_pos.ne', hy.ne']

end ArchimedeanGreenJets

/-! ### Section 4: Jet-Height Compatibility Bounds for Arithmetic Special-Cycle Heights -/

section JetHeightCompatibility

/-- Explicit divisor-summed exponential archimedean error bound between `convolvedArithHeight`
and `convolvedFiniteHeight` for `m ≥ 1` and `y > 0`. -/
theorem abs_convolvedArithHeight_sub_finite_le (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    |convolvedArithHeight χ k localMult archCoeff m y - convolvedFiniteHeight χ k localMult m| ≤
      ∑ d ∈ m.divisors,
        |χ d| * (d : ℝ) ^ k * |archCoeff (m / d)| *
          Real.exp (-(4 * Real.pi * ((m / d : ℕ) : ℝ) * y)) /
            (4 * Real.pi * ((m / d : ℕ) : ℝ) * y) := by
  rw [convolvedArithHeight_eq_add, add_sub_cancel_left, convolvedArchHeight,
    weightedDivisorConv_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hq_pos : 0 < m / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) hd_dvd)
      (Nat.pos_of_mem_divisors hd)
  have hq_rpos : (0 : ℝ) < ((m / d : ℕ) : ℝ) := by exact_mod_cast hq_pos
  have ht_pos : 0 < 4 * Real.pi * ((m / d : ℕ) : ℝ) * y :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hq_rpos) hy
  rw [kudlaGreenKernel, smul_eq_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ k),
    abs_of_pos (expIntegralOne_pos ht_pos)]
  have hle := expIntegralOne_le_exp_div ht_pos
  calc |χ d| * (d : ℝ) ^ k * (|archCoeff (m / d)| * expIntegralOne (4 * Real.pi * ↑(m / d) * y))
      ≤ |χ d| * (d : ℝ) ^ k *
          (|archCoeff (m / d)| * (Real.exp (-(4 * Real.pi * ↑(m / d) * y)) /
            (4 * Real.pi * ↑(m / d) * y))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hle (abs_nonneg _)) (by positivity)
    _ = |χ d| * (d : ℝ) ^ k * |archCoeff (m / d)| *
          Real.exp (-(4 * Real.pi * ↑(m / d) * y)) / (4 * Real.pi * ↑(m / d) * y) := by
        ring

/-- Exact exponential archimedean error bound for the deconvolved arithmetic height against
`krFiniteDegree localMult m` (`m ≥ 1`, `y > 0`). -/
theorem abs_deconvArithHeight_sub_finite_le (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    |weightedMobiusDeconv χ k (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y) m -
        krFiniteDegree localMult m| ≤
      |archCoeff m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y) := by
  rw [weightedMobiusDeconv_convolvedArithHeight χ k localMult archCoeff
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) y]
  exact abs_krArithDegree_sub_krFiniteDegree_le localMult archCoeff hm hy

/-- Large-`y` convergence of the deconvolved arithmetic special-cycle height to
`krFiniteDegree localMult m` for every `m ≥ 1`. -/
theorem tendsto_deconvArithHeight (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto
      (fun y : ℝ ↦
        weightedMobiusDeconv χ k (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y) m)
      atTop (𝓝 (krFiniteDegree localMult m)) := by
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hfun :
      (fun y : ℝ ↦
          weightedMobiusDeconv χ k (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y) m) =
        fun y : ℝ ↦ krArithDegree localMult archCoeff m y := by
    ext y
    exact weightedMobiusDeconv_convolvedArithHeight χ k localMult archCoeff hm_pos y
  rw [hfun]
  exact tendsto_krArithDegree localMult archCoeff hm

/-- **Exact `(n + 1)`-th Jet Derivative of the Deconvolved Arithmetic Special-Cycle Height**:
differentiation in `y` annihilates `krFiniteDegree localMult m` and isolates the pure
Kudla Green jet derivative. -/
theorem iteratedDeriv_succ_deconvArithHeight (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv (n + 1)
        (fun x : ℝ ↦
          weightedMobiusDeconv χ k (fun t ↦ convolvedArithHeight χ k localMult archCoeff t x) m)
        y =
      archCoeff m * (4 * Real.pi * (m : ℝ)) ^ (n + 1) *
        expIntJetTerm n (4 * Real.pi * (m : ℝ) * y) := by
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hfun :
      (fun x : ℝ ↦
          weightedMobiusDeconv χ k (fun t ↦ convolvedArithHeight χ k localMult archCoeff t x) m) =
        fun x : ℝ ↦ krFiniteDegree localMult m + archCoeff m * kudlaGreenKernel m x := by
    ext x
    rw [weightedMobiusDeconv_convolvedArithHeight χ k localMult archCoeff hm_pos x,
      krArithDegree_eq_add]
  rw [hfun]
  have hstep : ∀ j : ℕ, ∀ z : ℝ, 0 < z →
      iteratedDeriv (j + 1)
          (fun x : ℝ ↦ krFiniteDegree localMult m + archCoeff m * kudlaGreenKernel m x) z =
        archCoeff m * iteratedDeriv (j + 1) (kudlaGreenKernel m) z := by
    intro j
    induction j with
    | zero =>
      intro z hz
      rw [zero_add, iteratedDeriv_one, iteratedDeriv_one]
      have hd1 : HasDerivAt (kudlaGreenKernel m) (deriv (kudlaGreenKernel m) z) z := by
        have hd := hasDerivAt_kudlaGreenKernel hm hz
        rwa [hd.deriv]
      have hd2 : HasDerivAt
          (fun x : ℝ ↦ krFiniteDegree localMult m + archCoeff m * kudlaGreenKernel m x)
          (0 + archCoeff m * deriv (kudlaGreenKernel m) z) z :=
        (hasDerivAt_const z (krFiniteDegree localMult m)).add (hd1.const_mul (archCoeff m))
      rw [hd2.deriv, zero_add]
    | succ j ih =>
      intro z hz
      rw [iteratedDeriv_succ (n := j + 1), iteratedDeriv_succ (n := j + 1)]
      have hev :
          iteratedDeriv (j + 1)
              (fun x : ℝ ↦ krFiniteDegree localMult m + archCoeff m * kudlaGreenKernel m x)
            =ᶠ[𝓝 z] fun x : ℝ ↦ archCoeff m * iteratedDeriv (j + 1) (kudlaGreenKernel m) x := by
        filter_upwards [isOpen_Ioi.mem_nhds hz] with x hx
        exact ih x hx
      rw [hev.deriv_eq, deriv_const_mul_field]
  rw [hstep n y hy, iteratedDeriv_succ_kudlaGreenKernel n hm hy]
  ring

/-- **Uniform Factorial Exponential Jet-Height Bound on Deconvolved Arithmetic Heights**:
for `m ≥ 1`, `y > 0`, and `1 ≤ 4π m y`, the `(n + 1)`-th `y`-derivative decays as
`|archCoeff m| * (4π m)^n * (n + 1)! * exp(-4π m y) / y`. -/
theorem abs_iteratedDeriv_succ_deconvArithHeight_le (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y)
    (hmy : 1 ≤ 4 * Real.pi * (m : ℝ) * y) :
    |iteratedDeriv (n + 1)
        (fun x : ℝ ↦
          weightedMobiusDeconv χ k (fun t ↦ convolvedArithHeight χ k localMult archCoeff t x) m)
        y| ≤
      |archCoeff m| * (4 * Real.pi * (m : ℝ)) ^ n * ((n + 1).factorial : ℝ) *
        Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y := by
  rw [iteratedDeriv_succ_deconvArithHeight χ k localMult archCoeff n hm hy, mul_assoc,
    ← iteratedDeriv_succ_kudlaGreenKernel n hm hy, abs_mul]
  have hbd := abs_iteratedDeriv_succ_kudlaGreenKernel_le n hm hy hmy
  calc |archCoeff m| * |iteratedDeriv (n + 1) (kudlaGreenKernel m) y|
      ≤ |archCoeff m| * ((4 * Real.pi * (m : ℝ)) ^ n * ((n + 1).factorial : ℝ) *
          Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y) :=
        mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
    _ = |archCoeff m| * (4 * Real.pi * (m : ℝ)) ^ n * ((n + 1).factorial : ℝ) *
          Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y := by ring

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

/-- **Exact Commutation of Higher-Order `y`-Jet Differentiation with Weight-`k` Divisor
Convolution**: the `(n + 1)`-th `y`-derivative of `convolvedArithHeight` annihilates the finite
height and equals the weight-`k` divisor convolution of the local Kudla Green jet derivatives. -/
theorem iteratedDeriv_succ_convolvedArithHeight (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv (n + 1) (convolvedArithHeight χ k localMult archCoeff m) y =
      weightedDivisorConv χ k
        (fun t ↦ archCoeff t * (4 * Real.pi * (t : ℝ)) ^ (n + 1) *
          expIntJetTerm n (4 * Real.pi * (t : ℝ) * y)) m := by
  have hfun : convolvedArithHeight χ k localMult archCoeff m =
      fun x : ℝ ↦ convolvedFiniteHeight χ k localMult m +
        ∑ d ∈ m.divisors, (χ d * (d : ℝ) ^ k * archCoeff (m / d)) *
          kudlaGreenKernel (m / d) x := by
    ext x
    rw [convolvedArithHeight_eq_add, convolvedArchHeight, weightedDivisorConv_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_eq_mul]
    ring
  rw [hfun]
  have hsum_deriv : ∀ j : ℕ, ∀ z : ℝ, 0 < z →
      iteratedDeriv (j + 1)
          (fun x : ℝ ↦ convolvedFiniteHeight χ k localMult m +
            ∑ d ∈ m.divisors, (χ d * (d : ℝ) ^ k * archCoeff (m / d)) *
              kudlaGreenKernel (m / d) x) z =
        ∑ d ∈ m.divisors, (χ d * (d : ℝ) ^ k * archCoeff (m / d)) *
          iteratedDeriv (j + 1) (kudlaGreenKernel (m / d)) z := by
    intro j
    induction j with
    | zero =>
      intro z hz
      rw [zero_add, iteratedDeriv_one]
      have hterm : ∀ d ∈ m.divisors,
          HasDerivAt (fun x : ℝ ↦ (χ d * (d : ℝ) ^ k * archCoeff (m / d)) *
              kudlaGreenKernel (m / d) x)
            ((χ d * (d : ℝ) ^ k * archCoeff (m / d)) *
              iteratedDeriv 1 (kudlaGreenKernel (m / d)) z) z := by
        intro d hd
        have hq : 1 ≤ m / d :=
          Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
            (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
        have h1 := hasDerivAt_kudlaGreenKernel hq hz
        have h2 : HasDerivAt (kudlaGreenKernel (m / d))
            (iteratedDeriv 1 (kudlaGreenKernel (m / d)) z) z := by
          rwa [iteratedDeriv_one, h1.deriv]
        exact h2.const_mul _
      have htot : HasDerivAt
          (fun x : ℝ ↦ convolvedFiniteHeight χ k localMult m +
            ∑ d ∈ m.divisors, (χ d * (d : ℝ) ^ k * archCoeff (m / d)) *
              kudlaGreenKernel (m / d) x)
          (0 + ∑ d ∈ m.divisors, (χ d * (d : ℝ) ^ k * archCoeff (m / d)) *
            iteratedDeriv 1 (kudlaGreenKernel (m / d)) z) z :=
        (hasDerivAt_const z (convolvedFiniteHeight χ k localMult m)).add (HasDerivAt.fun_sum hterm)
      rw [htot.deriv, zero_add]
    | succ j ih =>
      intro z hz
      rw [iteratedDeriv_succ (n := j + 1)]
      have hev :
          iteratedDeriv (j + 1)
              (fun x : ℝ ↦ convolvedFiniteHeight χ k localMult m +
                ∑ d ∈ m.divisors, (χ d * (d : ℝ) ^ k * archCoeff (m / d)) *
                  kudlaGreenKernel (m / d) x) =ᶠ[𝓝 z]
            fun x : ℝ ↦ ∑ d ∈ m.divisors, (χ d * (d : ℝ) ^ k * archCoeff (m / d)) *
              iteratedDeriv (j + 1) (kudlaGreenKernel (m / d)) x := by
        filter_upwards [isOpen_Ioi.mem_nhds hz] with x hx
        exact ih x hx
      rw [hev.deriv_eq]
      have hdiff : ∀ d ∈ m.divisors,
          DifferentiableAt ℝ
            (fun x : ℝ ↦ (χ d * (d : ℝ) ^ k * archCoeff (m / d)) *
              iteratedDeriv (j + 1) (kudlaGreenKernel (m / d)) x) z := by
        intro d hd
        have hq : 1 ≤ m / d :=
          Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
            (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
        exact (differentiableAt_kudlaGreenKernel_iterated (j + 1) hq hz).const_mul _
      rw [deriv_fun_sum hdiff]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [deriv_const_mul_field, iteratedDeriv_succ (n := j + 1)]
  rw [hsum_deriv n y hy, weightedDivisorConv_eq_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hq : 1 ≤ m / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  rw [iteratedDeriv_succ_kudlaGreenKernel n hq hy, smul_eq_mul]
  ring

private lemma tendsto_kudlaGreenKernel_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (kudlaGreenKernel m) atTop (𝓝 0) := by
  have h := tendsto_krArithDegree (fun _ _ ↦ 0) (fun _ ↦ 1) hm
  have hfun : (fun y : ℝ ↦ krArithDegree (fun _ _ ↦ 0) (fun _ ↦ 1) m y) =
      kudlaGreenKernel m := by
    ext y
    rw [krArithDegree_eq_add, krFiniteDegree_eq_sum_primeFactors _ (by omega)]
    simp
  have hfin : krFiniteDegree (fun _ _ ↦ 0) m = 0 := by
    rw [krFiniteDegree_eq_sum_primeFactors _ (by omega)]
    simp
  rw [hfun, hfin] at h
  exact h

/-- **Large-`y` Vanishing of Double-Deconvolved Arithmetic Height on Non-Prime-Powers**:
for every `m ≥ 1` with `¬ IsPrimePow m`, the double deconvolution of `convolvedArithHeight`
converges to `0` as `y → ∞`. -/
theorem tendsto_double_deconv_convolvedArithHeight_nonPrimePow (χ : ℕ →* ℝ) (k : ℕ)
    (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (hnp : ¬ IsPrimePow m) :
    Tendsto
      (fun y : ℝ ↦
        weightedMobiusDeconv (1 : ℕ →* ℝ) 0
          (weightedMobiusDeconv χ k
            (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y)) m)
      atTop (𝓝 0) := by
  have hfun :
      (fun y : ℝ ↦
          weightedMobiusDeconv (1 : ℕ →* ℝ) 0
            (weightedMobiusDeconv χ k
              (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y)) m) =
        fun y : ℝ ↦
          ∑ d ∈ m.divisors,
            ((ArithmeticFunction.moebius d : ℝ) * archCoeff (m / d)) *
              kudlaGreenKernel (m / d) y := by
    ext y
    rw [double_deconv_convolvedArithHeight_nonPrimePow χ k localMult archCoeff hnp y,
      weightedMobiusDeconv_eq_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hq_pos : 0 < m / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
        (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
    rw [weightedMobiusDeconv_convolvedArchHeight χ k archCoeff hq_pos y]
    simp only [MonoidHom.one_apply, pow_zero, mul_one, smul_eq_mul]
    ring
  rw [hfun]
  have hsum_zero : ∀ (S : Finset ℕ) (g : ℕ → ℝ → ℝ),
      (∀ d ∈ S, Tendsto (g d) atTop (𝓝 0)) →
      Tendsto (fun y : ℝ ↦ ∑ d ∈ S, g d y) atTop (𝓝 0) := by
    intro S g hg
    induction S using Finset.induction_on with
    | empty => simp
    | @insert d s hds ih =>
      have heq : (fun y : ℝ ↦ ∑ x ∈ insert d s, g x y) =
          fun y : ℝ ↦ g d y + ∑ x ∈ s, g x y := by
        ext y
        exact Finset.sum_insert hds
      rw [heq]
      simpa using (hg d (Finset.mem_insert_self d s)).add
        (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))
  refine hsum_zero m.divisors _ fun d hd ↦ ?_
  have hq : 1 ≤ m / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  simpa using (tendsto_kudlaGreenKernel_zero hq).const_mul
    ((ArithmeticFunction.moebius d : ℝ) * archCoeff (m / d))

/-- **Large-`y` Convergence of Double-Deconvolved Arithmetic Height on Prime Powers `p ^ (r + 2)`**:
converges to the pure non-Archimedean local intersection jump
`Real.log p * (localMult p (r + 2) - localMult p (r + 1))`. -/
theorem tendsto_double_deconv_convolvedArithHeight_prime_pow_succ (χ : ℕ →* ℝ) (k : ℕ)
    (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    Tendsto
      (fun y : ℝ ↦
        weightedMobiusDeconv (1 : ℕ →* ℝ) 0
          (weightedMobiusDeconv χ k
            (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y)) (p ^ (r + 2)))
      atTop (𝓝 (Real.log (p : ℝ) * (localMult p (r + 2) - localMult p (r + 1)))) := by
  have hfun :
      (fun y : ℝ ↦
          weightedMobiusDeconv (1 : ℕ →* ℝ) 0
            (weightedMobiusDeconv χ k
              (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y)) (p ^ (r + 2))) =
        fun y : ℝ ↦
          Real.log (p : ℝ) * (localMult p (r + 2) - localMult p (r + 1)) +
            (archCoeff (p ^ (r + 2)) * kudlaGreenKernel (p ^ (r + 2)) y -
              archCoeff (p ^ (r + 1)) * kudlaGreenKernel (p ^ (r + 1)) y) := by
    ext y
    exact double_deconv_convolvedArithHeight_prime_pow_succ χ k localMult archCoeff hp r y
  rw [hfun]
  have h1 : Tendsto (fun y : ℝ ↦ archCoeff (p ^ (r + 2)) * kudlaGreenKernel (p ^ (r + 2)) y)
      atTop (𝓝 0) := by
    simpa using (tendsto_kudlaGreenKernel_zero (pow_pos hp.pos (r + 2))).const_mul _
  have h2 : Tendsto (fun y : ℝ ↦ archCoeff (p ^ (r + 1)) * kudlaGreenKernel (p ^ (r + 1)) y)
      atTop (𝓝 0) := by
    simpa using (tendsto_kudlaGreenKernel_zero (pow_pos hp.pos (r + 1))).const_mul _
  simpa using tendsto_const_nhds.add (h1.sub h2)

end JetHeightCompatibility

/-! ### Section 5: Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness verifying strict positivity of double-deconvolved inert finite heights at
`p^2 = 9`, non-Archimedean prime-power deconvolution at `p = 3`, logarithmic derivative brackets
at `t = 1`, and exact second jet derivative `iteratedDeriv 2 expIntegralOne 1 = 2 * exp(-1)`. -/
private example :
    0 < weightedMobiusDeconv (1 : ℕ →* ℝ) 0
      (weightedMobiusDeconv (1 : ℕ →* ℝ) 1
        (convolvedFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)))) 9 ∧
    convolvedFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 9 -
        3 * convolvedFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 3 =
      18 * Real.log 3 ∧
    1 ≤ -deriv (fun x : ℝ ↦ Real.log (expIntegralOne x)) 1 ∧
    -deriv (fun x : ℝ ↦ Real.log (expIntegralOne x)) 1 ≤ 2 ∧
    iteratedDeriv 2 expIntegralOne 1 = 2 * Real.exp (-1) := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hpos : 0 < weightedMobiusDeconv (1 : ℕ →* ℝ) 0
      (weightedMobiusDeconv (1 : ℕ →* ℝ) 1
        (convolvedFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)))) 9 := by
    simpa [show (3 : ℕ) ^ 2 = 9 by norm_num] using
      double_deconv_convolvedFiniteHeight_inert_pos (1 : ℕ →* ℝ) 1 hp3 1
  have hdec := convolvedFiniteHeight_prime_pow_deconv (1 : ℕ →* ℝ) 1
    (fun q j ↦ (krInertMult q j : ℝ)) hp3 1
  simp only [MonoidHom.one_apply, one_mul, pow_one] at hdec
  rw [show (3 : ℕ) ^ 2 = 9 by norm_num, krInertMult_two] at hdec
  have hdec' : convolvedFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 9 -
      3 * convolvedFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 3 =
      18 * Real.log 3 := by
    norm_num at hdec
    linarith
  have hlog := neg_deriv_log_expIntegralOne_bounds (by norm_num : (0 : ℝ) < 1)
  have hjet := iteratedDeriv_succ_expIntegralOne 1 (by norm_num : (0 : ℝ) < 1)
  simp only [expIntJetTerm, Finset.sum_range_succ, Nat.descFactorial_zero,
    Nat.descFactorial_one, Nat.cast_one, one_pow, div_one] at hjet
  refine ⟨hpos, hdec', hlog.1, by linarith [hlog.2], ?_⟩
  norm_num at hjet ⊢
  linarith

end ConcreteWitnesses

end PaperLib.CycleHeightDeconvolution
