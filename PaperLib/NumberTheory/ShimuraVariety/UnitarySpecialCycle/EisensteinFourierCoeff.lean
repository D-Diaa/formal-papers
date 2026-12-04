/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.ArchimedeanGreenDecay
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialCycleDegree

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonsingular Fourier Coefficients of Incoherent Siegel–Eisenstein Series on `U(1, 1)` and `U(n, n)`

This module develops the local-to-global theory of nonsingular Fourier coefficients and central
derivatives of coherent and incoherent Siegel–Eisenstein series on unitary groups `U(1, 1)` and
`U(n, n)` via local Whittaker functions and character-twisted divisor-sum decompositions, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Local unitary Whittaker functions and global Euler-product divisor decomposition
   (`localUnitaryWhittaker`, `eisensteinDivisorWhittaker`)**:
   Defines the normalized local `p`-adic Whittaker function
   `W_p^*(p^k; s) = ∑_{j=0}^k χ(p^j) p^{r j} p^{-j s}` and global divisor-sum Whittaker
   coefficient `W_m(s) = ∑_{d ∣ m} χ(d) d^r d^{-s}` for any completely multiplicative character
   `χ : ℕ →* ℤ` and weight parameter `r : ℕ`. Proves coprime multiplicativity for all `s ∈ ℝ`,
   the exact global Euler product `W_m(s) = ∏_{p ∣ m} W_p^*(p^{v_p(m)}; s)` for every `m ≥ 1` and
   every `s ∈ ℝ`, and exact matching at `s = 0` with `siegelEisensteinCoeff` when `χ(m) = ±1`.
2. **Central derivative decomposition, Kudla `Diff(m)` set, and incoherent `U(1, 1)` formula
   (`incoherentDiffSet`)**:
   Proves exact equality between the global divisor-logarithm central derivative
   `-∑_{d ∣ m} χ(d) d^r log d` and the sum of local Whittaker central derivatives over prime
   divisors of `m`. Specializes to weight `1` (`r = 0`), evaluating split (`k + 1`), ramified
   (`1`, derivative `0`), and inert (`1` for even `k`, `0` for odd `k = 2t + 1` with exact
   derivative `(t + 1) log p`) factors, and establishes Kudla's incoherent trichotomy governed by
   `incoherentDiffSet χ m = {p ∣ m | χ(p) = -1 ∧ Odd (v_p(m))}`:
   - `Diff(m) = ∅`: coherent ideal-norm representation count `∏_{p ∣ m, χ(p)=1} (v_p(m) + 1)`;
   - `Diff(m) = {p₀}`: exact Kudla–Rapoport–Yang central derivative
     `((v_{p₀}(m) + 1) / 2) * log p₀ * ∏_{q ≠ p₀, χ(q)=1} (v_q(m) + 1)`;
   - `|Diff(m)| ≥ 2`: exact central-derivative vanishing `W'_m(0) = 0`.
3. **Diagonal nonsingular `U(n, n)` Whittaker coefficients and archimedean exponential-integral
   tails (`diagUnitaryWhittaker`, `nonsingularIncoherentCoeff`)**:
   Extends the local-to-global central-derivative factorization to diagonal nonsingular Hermitian
   matrices `T = diag(t₁, …, tₙ)` on `U(n, n)` (proving single-entry collapse and two-entry
   vanishing), and combines the non-archimedean central derivative with the archimedean Kudla
   Whittaker tail `archWeight m * E₁(4π m y)` to prove `O(exp(-4π m y) / (4π m y))` convergence
   as `y → ∞`.

## Main definitions

* `localUnitaryWhittaker`: local `p`-adic unitary Whittaker function
  `∑_{j=0}^k χ(p^j) p^{r j} p^{-j s}`.
* `eisensteinDivisorWhittaker`: global `s`-dependent twisted divisor-sum Whittaker coefficient
  `∑_{d ∣ m} χ(d) d^r d^{-s}`.
* `incoherentDiffSet`: Kudla's incoherent prime set
  `{p ∈ m.primeFactors | χ(p) = -1 ∧ Odd (v_p(m))}`.
* `diagUnitaryWhittaker`: factorizable diagonal nonsingular `U(n, n)` Whittaker function.
* `nonsingularIncoherentCoeff`: full `(m, y)`-indexed nonsingular incoherent Fourier coefficient
  combining `W'_m(0)` with the archimedean `E₁(4π m y)` Whittaker tail.

## Main results

* `eisensteinDivisorWhittaker_mul_of_coprime`, `eisensteinDivisorWhittaker_eq_prod`,
  `eisensteinDivisorWhittaker_zero_mul_char_eq_siegel`.
* `hasDerivAt_localUnitaryWhittaker_zero`, `hasDerivAt_eisensteinDivisorWhittaker_zero`,
  `deriv_eisensteinDivisorWhittaker_eq_local_sum`.
* `localUnitaryWhittaker_r0_split`, `localUnitaryWhittaker_r0_ramified`,
  `deriv_localUnitaryWhittaker_r0_ramified`, `localUnitaryWhittaker_r0_inert_even`,
  `localUnitaryWhittaker_r0_inert_odd`, `deriv_localUnitaryWhittaker_r0_inert_odd`.
* `eisensteinDivisorWhittaker_r0_coherent_eq_prod`,
  `deriv_eisensteinDivisorWhittaker_r0_single_diff`,
  `deriv_eisensteinDivisorWhittaker_r0_two_diff`.
* `hasDerivAt_diagUnitaryWhittaker_zero`, `deriv_diagUnitaryWhittaker_single_zero`,
  `deriv_diagUnitaryWhittaker_two_zeros`, `tendsto_nonsingularIncoherentCoeff`.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla, M. Rapoport, and T. Yang, *Modular Forms and Special Cycles on Shimura Curves*,
  Annals of Mathematics Studies **161**, Princeton University Press (2006).
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), no. 3, 631–681.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

Eisenstein series, incoherent Eisenstein series, Whittaker function, nonsingular Fourier
coefficient, central derivative, divisor sum, Kudla diff set, unitary Shimura variety
-/

public noncomputable section

open Complex Filter Finset Topology
open PaperLib.SpecialCycleDegree
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.EisensteinFourierCoeff

private lemma hasDerivAt_finset_prod_zero {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (W : ι → ℝ → ℝ) (W' : ι → ℝ) (hW : ∀ p ∈ S, HasDerivAt (W p) (W' p) 0) :
    HasDerivAt (fun s : ℝ ↦ ∏ p ∈ S, W p s)
      (∑ p ∈ S, W' p * ∏ q ∈ S.erase p, W q 0) 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert a s ha ih =>
    have hprod_eq : (fun x : ℝ ↦ ∏ p ∈ insert a s, W p x) =
        fun x : ℝ ↦ W a x * ∏ p ∈ s, W p x := by
      funext x; exact Finset.prod_insert ha
    rw [hprod_eq]
    have hda := hW a (Finset.mem_insert_self a s)
    have hds := ih fun p hp ↦ hW p (Finset.mem_insert_of_mem hp)
    refine (hda.mul hds).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpa : p ≠ a := fun h ↦ ha (h ▸ hp)
    rw [Finset.erase_insert_of_ne hpa.symm, Finset.prod_insert (by simp [ha])]
    ring

/-! ### 1. Local Unitary Whittaker Functions and Global Euler-Product Divisor Decomposition -/

section LocalAndGlobalWhittaker

/-- Local normalized `p`-adic Whittaker function for `U(1, 1)` of weight parameter `r` and
character `χ` at valuation `k`:
`W_p^*(p^k; s) = ∑_{j=0}^k χ(p^j) · p^{r j} · p^{-j s}`. -/
@[expose]
def localUnitaryWhittaker (χ : ℕ →* ℤ) (r p k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (χ (p ^ j) : ℝ) * ((p : ℝ) ^ r) ^ j * (p : ℝ) ^ (-((j : ℝ) * s))

/-- Defining formula for `localUnitaryWhittaker`. -/
theorem localUnitaryWhittaker_def (χ : ℕ →* ℤ) (r p k : ℕ) (s : ℝ) :
    localUnitaryWhittaker χ r p k s =
      ∑ j ∈ Finset.range (k + 1),
        (χ (p ^ j) : ℝ) * ((p : ℝ) ^ r) ^ j * (p : ℝ) ^ (-((j : ℝ) * s)) :=
  rfl

/-- Unit evaluation at valuation `k = 0`: `W_p^*(1; s) = 1`. -/
@[simp]
theorem localUnitaryWhittaker_zero_val (χ : ℕ →* ℤ) (r p : ℕ) (s : ℝ) :
    localUnitaryWhittaker χ r p 0 s = 1 := by
  simp [localUnitaryWhittaker]

/-- Value of `localUnitaryWhittaker` at `s = 0`: `∑_{j=0}^k χ(p^j) p^{r j}`. -/
theorem localUnitaryWhittaker_eval_zero (χ : ℕ →* ℤ) (r p k : ℕ) :
    localUnitaryWhittaker χ r p k 0 =
      ∑ j ∈ Finset.range (k + 1), (χ (p ^ j) : ℝ) * ((p : ℝ) ^ r) ^ j := by
  simp [localUnitaryWhittaker]

/-- Global `s`-dependent twisted divisor-sum Whittaker coefficient for `U(1, 1)`:
`W_m(s) = ∑_{d ∣ m} χ(d) · d^r · d^{-s}`. -/
@[expose]
def eisensteinDivisorWhittaker (χ : ℕ →* ℤ) (r m : ℕ) (s : ℝ) : ℝ :=
  ∑ d ∈ m.divisors, (χ d : ℝ) * (d : ℝ) ^ r * (d : ℝ) ^ (-s)

/-- Defining formula for `eisensteinDivisorWhittaker`. -/
theorem eisensteinDivisorWhittaker_def (χ : ℕ →* ℤ) (r m : ℕ) (s : ℝ) :
    eisensteinDivisorWhittaker χ r m s =
      ∑ d ∈ m.divisors, (χ d : ℝ) * (d : ℝ) ^ r * (d : ℝ) ^ (-s) :=
  rfl

/-- Vanishing at `m = 0`. -/
@[simp]
theorem eisensteinDivisorWhittaker_zero (χ : ℕ →* ℤ) (r : ℕ) (s : ℝ) :
    eisensteinDivisorWhittaker χ r 0 s = 0 := by
  simp [eisensteinDivisorWhittaker]

/-- Normalization at `m = 1`: `W_1(s) = 1`. -/
@[simp]
theorem eisensteinDivisorWhittaker_one (χ : ℕ →* ℤ) (r : ℕ) (s : ℝ) :
    eisensteinDivisorWhittaker χ r 1 s = 1 := by
  simp [eisensteinDivisorWhittaker]

/-- Evaluation of `eisensteinDivisorWhittaker` at a prime power `p^k` equals
`localUnitaryWhittaker χ r p k s` for every prime `p` and every `s : ℝ`. -/
theorem eisensteinDivisorWhittaker_prime_pow (χ : ℕ →* ℤ) (r : ℕ) {p : ℕ} (hp : p.Prime)
    (k : ℕ) (s : ℝ) :
    eisensteinDivisorWhittaker χ r (p ^ k) s = localUnitaryWhittaker χ r p k s := by
  rw [eisensteinDivisorWhittaker_def, localUnitaryWhittaker_def, Nat.divisors_prime_pow hp,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.cast_pow]
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  rw [← pow_mul, mul_comm j r, pow_mul, ← Real.rpow_natCast (p : ℝ) j,
    ← Real.rpow_mul hp_nn, mul_neg]

/-- **Coprime Multiplicativity of `eisensteinDivisorWhittaker` for Every `s : ℝ`**:
whenever `Nat.Coprime m n`, `W_{m n}(s) = W_m(s) · W_n(s)`. -/
theorem eisensteinDivisorWhittaker_mul_of_coprime (χ : ℕ →* ℤ) (r : ℕ) {m n : ℕ}
    (hcop : Nat.Coprime m n) (s : ℝ) :
    eisensteinDivisorWhittaker χ r (m * n) s =
      eisensteinDivisorWhittaker χ r m s * eisensteinDivisorWhittaker χ r n s := by
  let f : ℕ → ℝ := fun d ↦ (χ d : ℝ) * (d : ℝ) ^ r * (d : ℝ) ^ (-s)
  have hf : IsCoprimeMultiplicative f := by
    refine ⟨by simp [f], fun a b _ ↦ ?_⟩
    dsimp only [f]
    rw [map_mul, Int.cast_mul, Nat.cast_mul, mul_pow,
      Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    ring
  have h1 : IsCoprimeMultiplicative (fun _ : ℕ ↦ (1 : ℝ)) := ⟨rfl, fun _ _ _ ↦ (mul_one 1).symm⟩
  have hconv : ∀ k : ℕ, eisensteinDivisorWhittaker χ r k s = divConv f (fun _ ↦ (1 : ℝ)) k := by
    intro k
    rw [eisensteinDivisorWhittaker_def]
    change ∑ d ∈ k.divisors, f d = ∑ d ∈ k.divisors, f d * 1
    exact Finset.sum_congr rfl fun d _ ↦ (mul_one _).symm
  rw [hconv, hconv, hconv]
  exact divConv_mul_coprime hf h1 hcop

/-- **Global Euler-Product Factorization for All `s : ℝ`**:
for every positive integer `m ≥ 1` and every `s ∈ ℝ`,
`∑_{d ∣ m} χ(d) d^r d^{-s} = ∏_{p ∈ m.primeFactors} localUnitaryWhittaker χ r p (v_p(m)) s`. -/
theorem eisensteinDivisorWhittaker_eq_prod (χ : ℕ →* ℤ) (r : ℕ) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    eisensteinDivisorWhittaker χ r m s =
      ∏ p ∈ m.primeFactors, localUnitaryWhittaker χ r p (m.factorization p) s := by
  have hm0 : m ≠ 0 := by omega
  have hprod_eq : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∀ e : ℕ → ℕ,
        eisensteinDivisorWhittaker χ r (∏ p ∈ S, p ^ e p) s =
          ∏ p ∈ S, localUnitaryWhittaker χ r p (e p) s := by
    intro S hS e
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have ha_prime : a.Prime := hS a (Finset.mem_insert_self a t)
      have ht_prime : ∀ p ∈ t, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ t, p ^ e p) :=
        Nat.Coprime.prod_right fun p hp ↦
          (ha_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ by
            have hpa : a = p := (Nat.prime_dvd_prime_iff_eq ha_prime (ht_prime p hp)).mp hdvd
            exact ha (hpa ▸ hp)).pow (e a) (e p)
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        eisensteinDivisorWhittaker_mul_of_coprime χ r hcop s,
        eisensteinDivisorWhittaker_prime_pow χ r ha_prime (e a) s, ih ht_prime]
  have hfac : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
    (Nat.prod_primeFactors_pow_factorization hm0).symm
  conv_lhs => rw [← hfac]
  exact hprod_eq m.primeFactors (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) m.factorization

/-- Compatibility at `s = 0` with `SpecialCycleDegree.siegelEisensteinCoeff`:
for any quadratic character (`χ(m) ∈ {-1, 1}` so `χ(m)^2 = 1`),
`χ(m) * eisensteinDivisorWhittaker χ r m 0 = siegelEisensteinCoeff χ r m`. -/
theorem eisensteinDivisorWhittaker_zero_mul_char_eq_siegel (χ : ℕ →* ℤ) (r : ℕ) {m : ℕ}
    (hsq : ∀ d ∈ m.divisors, χ d * χ d = 1) :
    (χ m : ℝ) * eisensteinDivisorWhittaker χ r m 0 = (siegelEisensteinCoeff χ r m : ℝ) := by
  rw [eisensteinDivisorWhittaker_def, Finset.mul_sum]
  change ∑ d ∈ m.divisors, (χ m : ℝ) * ((χ d : ℝ) * (d : ℝ) ^ r * (d : ℝ) ^ (-(0 : ℝ))) =
    ((∑ d ∈ m.divisors, χ (m / d) * (d : ℤ) ^ r : ℤ) : ℝ)
  simp only [neg_zero, Real.rpow_zero, mul_one, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hmul : χ m = χ (m / d) * χ d := by
    rw [← map_mul, Nat.div_mul_cancel hdm]
  have hchi : (χ m : ℝ) * (χ d : ℝ) = (χ (m / d) : ℝ) := by
    have hz : χ m * χ d = χ (m / d) := by
      rw [hmul, mul_assoc, hsq d hd, mul_one]
    exact_mod_cast hz
  calc (χ m : ℝ) * ((χ d : ℝ) * (d : ℝ) ^ r)
      = ((χ m : ℝ) * (χ d : ℝ)) * (d : ℝ) ^ r := by ring
    _ = (χ (m / d) : ℝ) * (d : ℝ) ^ r := by rw [hchi]

end LocalAndGlobalWhittaker

/-! ### 2. Central Derivatives, Kudla's `Diff(m)` Set, and Incoherent `U(1, 1)` Trichotomy -/

section CentralDerivativeAndDiffSet

/-- Exact central `s`-derivative at `s = 0` of `localUnitaryWhittaker χ r p k`. -/
theorem hasDerivAt_localUnitaryWhittaker_zero (χ : ℕ →* ℤ) (r : ℕ) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    HasDerivAt (localUnitaryWhittaker χ r p k)
      (-Real.log (p : ℝ) *
        ∑ j ∈ Finset.range (k + 1), (j : ℝ) * (χ (p ^ j) : ℝ) * ((p : ℝ) ^ r) ^ j) 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt
        (fun s : ℝ ↦ (χ (p ^ j) : ℝ) * ((p : ℝ) ^ r) ^ j * (p : ℝ) ^ (-((j : ℝ) * s)))
        ((χ (p ^ j) : ℝ) * ((p : ℝ) ^ r) ^ j * (-(j : ℝ) * Real.log (p : ℝ))) 0 := fun j _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -((j : ℝ) * s)) (-(j : ℝ)) 0 := by
      simpa [neg_mul, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-(j : ℝ))
    have hrpow := HasDerivAt.const_rpow (a := (p : ℝ)) hp_pos hlin
    refine (hrpow.const_mul ((χ (p ^ j) : ℝ) * ((p : ℝ) ^ r) ^ j)).congr_deriv ?_
    simp only [mul_zero, neg_zero, Real.rpow_zero, mul_one]
    ring
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact global divisor-logarithm central derivative of `eisensteinDivisorWhittaker χ r m` at
`s = 0`:
`W'_m(0) = -∑_{d ∣ m} χ(d) · d^r · log d`. -/
theorem hasDerivAt_eisensteinDivisorWhittaker_zero (χ : ℕ →* ℤ) (r m : ℕ) :
    HasDerivAt (eisensteinDivisorWhittaker χ r m)
      (-∑ d ∈ m.divisors, (χ d : ℝ) * (d : ℝ) ^ r * Real.log (d : ℝ)) 0 := by
  have hterm : ∀ d ∈ m.divisors,
      HasDerivAt (fun s : ℝ ↦ (χ d : ℝ) * (d : ℝ) ^ r * (d : ℝ) ^ (-s))
        (-((χ d : ℝ) * (d : ℝ) ^ r * Real.log (d : ℝ))) 0 := fun d hd ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
    have hlin : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-1 : ℝ)
    have hrpow := HasDerivAt.const_rpow (a := (d : ℝ)) hd_pos hlin
    refine (hrpow.const_mul ((χ d : ℝ) * (d : ℝ) ^ r)).congr_deriv ?_
    simp only [neg_zero, Real.rpow_zero, mul_one]
    ring
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  rw [Finset.sum_neg_distrib]

/-- **Local-to-Global Central Derivative Decomposition**:
for every `m ≥ 1`, the global divisor-logarithm central derivative `-∑_{d ∣ m} χ(d) d^r log d`
equals the prime-factor sum of local Whittaker central derivatives:
`∑_{p ∣ m} W'_p^*(p^{v_p(m)}; 0) · ∏_{q ∈ m.primeFactors \ {p}} W_q^*(q^{v_q(m)}; 0)`. -/
theorem deriv_eisensteinDivisorWhittaker_eq_local_sum (χ : ℕ →* ℤ) (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    deriv (eisensteinDivisorWhittaker χ r m) 0 =
      ∑ p ∈ m.primeFactors,
        deriv (localUnitaryWhittaker χ r p (m.factorization p)) 0 *
          ∏ q ∈ m.primeFactors.erase p, localUnitaryWhittaker χ r q (m.factorization q) 0 := by
  have hfun : eisensteinDivisorWhittaker χ r m =
      fun s : ℝ ↦ ∏ p ∈ m.primeFactors, localUnitaryWhittaker χ r p (m.factorization p) s := by
    funext s
    exact eisensteinDivisorWhittaker_eq_prod χ r hm s
  rw [hfun]
  exact (hasDerivAt_finset_prod_zero m.primeFactors
    (fun p ↦ localUnitaryWhittaker χ r p (m.factorization p))
    (fun p ↦ deriv (localUnitaryWhittaker χ r p (m.factorization p)) 0)
    fun p hp ↦ (hasDerivAt_localUnitaryWhittaker_zero χ r
      (Nat.prime_of_mem_primeFactors hp).pos (m.factorization p)).differentiableAt.hasDerivAt).deriv

/-- Weight-`1` (`r = 0`) local Whittaker evaluation at a split prime (`χ(p) = 1`): equals `k + 1`.
-/
theorem localUnitaryWhittaker_r0_split (χ : ℕ →* ℤ) {p : ℕ} (hsplit : χ p = 1) (k : ℕ) :
    localUnitaryWhittaker χ 0 p k 0 = ((k + 1 : ℕ) : ℝ) := by
  rw [localUnitaryWhittaker_eval_zero]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (χ (p ^ j) : ℝ) * ((p : ℝ) ^ 0) ^ j = (1 : ℝ) := fun j _ ↦ by
    rw [map_pow, hsplit, one_pow, Int.cast_one, pow_zero, one_pow, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Weight-`1` (`r = 0`) local Whittaker evaluation at a ramified prime (`χ(p) = 0`): equals `1`
for every `s : ℝ`. -/
theorem localUnitaryWhittaker_r0_ramified (χ : ℕ →* ℤ) {p : ℕ} (hram : χ p = 0) (k : ℕ) (s : ℝ) :
    localUnitaryWhittaker χ 0 p k s = 1 := by
  rw [localUnitaryWhittaker_def]
  have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  rw [Finset.sum_eq_single 0 (fun j _ hj0 ↦ ?_) (fun h ↦ absurd h0 h)]
  · simp
  · rw [map_pow, hram, zero_pow hj0, Int.cast_zero, zero_mul, zero_mul]

/-- Weight-`1` (`r = 0`) central derivative vanishing at a ramified prime (`χ(p) = 0`). -/
theorem deriv_localUnitaryWhittaker_r0_ramified (χ : ℕ →* ℤ) {p : ℕ} (hram : χ p = 0) (k : ℕ) :
    deriv (localUnitaryWhittaker χ 0 p k) 0 = 0 := by
  have hfun : localUnitaryWhittaker χ 0 p k = fun _ : ℝ ↦ (1 : ℝ) := by
    funext s; exact localUnitaryWhittaker_r0_ramified χ hram k s
  rw [hfun, deriv_const]

/-- Weight-`1` (`r = 0`) local Whittaker evaluation at an inert prime (`χ(p) = -1`) of even
valuation: equals `1`. -/
theorem localUnitaryWhittaker_r0_inert_even (χ : ℕ →* ℤ) {p : ℕ} (hinert : χ p = -1)
    {k : ℕ} (hk : Even k) :
    localUnitaryWhittaker χ 0 p k 0 = 1 := by
  obtain ⟨t, rfl⟩ := hk
  rw [localUnitaryWhittaker_eval_zero]
  have hterm : ∀ j ∈ Finset.range (t + t + 1),
      (χ (p ^ j) : ℝ) * ((p : ℝ) ^ 0) ^ j = (-1 : ℝ) ^ j := fun j _ ↦ by
    rw [map_pow, hinert, pow_zero, one_pow, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Finset.sum_congr rfl hterm]
  clear hterm
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show t + 1 + (t + 1) + 1 = (t + t + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : (-1 : ℝ) ^ (t + t + 1) = -1 := by rw [← two_mul, pow_succ, pow_mul]; norm_num
    have heven : (-1 : ℝ) ^ (t + t + 1 + 1) = 1 := by
      rw [show t + t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]; norm_num
    rw [hodd, heven]
    ring

/-- Weight-`1` (`r = 0`) local Whittaker vanishing at an inert prime (`χ(p) = -1`) of odd valuation.
-/
theorem localUnitaryWhittaker_r0_inert_odd (χ : ℕ →* ℤ) {p : ℕ} (hinert : χ p = -1)
    {k : ℕ} (hk : Odd k) :
    localUnitaryWhittaker χ 0 p k 0 = 0 := by
  obtain ⟨t, rfl⟩ := hk
  rw [localUnitaryWhittaker_eval_zero, Finset.sum_range_succ]
  have heven : ∑ j ∈ Finset.range (2 * t + 1), (χ (p ^ j) : ℝ) * ((p : ℝ) ^ 0) ^ j = 1 := by
    have h := localUnitaryWhittaker_r0_inert_even χ hinert (even_two_mul t)
    rwa [localUnitaryWhittaker_eval_zero] at h
  have hodd : (χ (p ^ (2 * t + 1)) : ℝ) * ((p : ℝ) ^ 0) ^ (2 * t + 1) = -1 := by
    rw [map_pow, hinert, pow_zero, one_pow, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one,
      pow_succ, pow_mul]
    norm_num
  rw [heven, hodd]
  ring

/-- **Weight-`1` (`r = 0`) Exact Inert Odd-Valuation Local Whittaker Central Derivative**:
for `p > 0`, `χ(p) = -1`, and `k = 2 t + 1`,
`deriv (localUnitaryWhittaker χ 0 p (2 t + 1)) 0 = (t + 1) * log p`. -/
theorem deriv_localUnitaryWhittaker_r0_inert_odd (χ : ℕ →* ℤ) {p : ℕ} (hp : 0 < p)
    (hinert : χ p = -1) (t : ℕ) :
    deriv (localUnitaryWhittaker χ 0 p (2 * t + 1)) 0 = ((t + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
  rw [(hasDerivAt_localUnitaryWhittaker_zero χ 0 hp (2 * t + 1)).deriv]
  have hterm : ∀ j ∈ Finset.range (2 * t + 1 + 1),
      (j : ℝ) * (χ (p ^ j) : ℝ) * ((p : ℝ) ^ 0) ^ j = (-1 : ℝ) ^ j * (j : ℝ) := fun j _ ↦ by
    rw [map_pow, hinert, pow_zero, one_pow, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one,
      mul_comm]
  rw [Finset.sum_congr rfl hterm]
  clear hterm
  have hsum : ∑ j ∈ Finset.range (2 * t + 1 + 1), (-1 : ℝ) ^ j * (j : ℝ) = -((t + 1 : ℕ) : ℝ)
      := by
    induction t with
    | zero => simp [Finset.sum_range_succ]
    | succ t ih =>
      rw [show 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have heven : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by
        rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * t + 1 + 1 + 1) = -1 := by
        rw [show 2 * t + 1 + 1 + 1 = 2 * (t + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [heven, hodd]
      push_cast
      ring
  rw [hsum]
  ring

/-- Kudla's incoherent prime set `Diff(m) = {p ∈ m.primeFactors | χ(p) = -1 ∧ Odd (v_p(m))}`
controlling the vanishing order of the weight-`1` incoherent Eisenstein Fourier coefficient at
`m`. -/
@[expose]
def incoherentDiffSet (χ : ℕ →* ℤ) (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p ↦ χ p = -1 ∧ Odd (m.factorization p)

/-- Membership characterization of `incoherentDiffSet`. -/
theorem mem_incoherentDiffSet_iff (χ : ℕ →* ℤ) (m p : ℕ) :
    p ∈ incoherentDiffSet χ m ↔ p ∈ m.primeFactors ∧ χ p = -1 ∧ Odd (m.factorization p) :=
  Finset.mem_filter

/-- Empty diff set at `m = 1`. -/
@[simp]
theorem incoherentDiffSet_one (χ : ℕ →* ℤ) : incoherentDiffSet χ 1 = ∅ := by
  simp [incoherentDiffSet]

/-- **Coherent Weight-`1` Special Value (`Diff(m) = ∅`)**:
for any quadratic character `χ` (`χ(p) ∈ {1, -1, 0}`) and `m ≥ 1` with `incoherentDiffSet χ m = ∅`,
the special value `eisensteinDivisorWhittaker χ 0 m 0` equals the split-prime ideal-norm count
`∏_{p ∈ m.primeFactors, χ(p) = 1} (v_p(m) + 1)`. -/
theorem eisensteinDivisorWhittaker_r0_coherent_eq_prod (χ : ℕ →* ℤ)
    (hquad : ∀ p : ℕ, χ p = 1 ∨ χ p = -1 ∨ χ p = 0) {m : ℕ} (hm : 1 ≤ m)
    (hdiff : incoherentDiffSet χ m = ∅) :
    eisensteinDivisorWhittaker χ 0 m 0 =
      ∏ p ∈ m.primeFactors.filter (fun p ↦ χ p = 1), ((m.factorization p + 1 : ℕ) : ℝ) := by
  rw [eisensteinDivisorWhittaker_eq_prod χ 0 hm 0]
  have h1 : ∀ p ∈ m.primeFactors, χ p ≠ 1 → localUnitaryWhittaker χ 0 p (m.factorization p) 0 = 1
      := fun p hp hne1 ↦ by
    rcases hquad p with h | h | h
    · exact absurd h hne1
    · have hev : Even (m.factorization p) := by
        rw [← Nat.not_odd_iff_even]
        intro hodd
        have hmem : p ∈ incoherentDiffSet χ m :=
          (mem_incoherentDiffSet_iff χ m p).mpr ⟨hp, h, hodd⟩
        rw [hdiff] at hmem
        exact Finset.notMem_empty p hmem
      exact localUnitaryWhittaker_r0_inert_even χ h hev
    · exact localUnitaryWhittaker_r0_ramified χ h (m.factorization p) 0
  rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p ↦ χ p = 1)]
  have hrest : ∏ p ∈ m.primeFactors.filter (fun p ↦ ¬χ p = 1),
      localUnitaryWhittaker χ 0 p (m.factorization p) 0 = 1 :=
    Finset.prod_eq_one fun p hp ↦ h1 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  rw [hrest, mul_one]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  exact localUnitaryWhittaker_r0_split χ (Finset.mem_filter.mp hp).2 (m.factorization p)

/-- **Kudla–Rapoport–Yang Single-Prime Incoherent Central Derivative Formula (`Diff(m) = {p₀}`)**:
for a quadratic character `χ` (`χ(p) ∈ {1, -1, 0}`) and `m ≥ 1` with `incoherentDiffSet χ m = {p₀}`
and `m.factorization p₀ = 2 t + 1`, the weight-`1` central derivative equals
`(t + 1) * log p₀ * ∏_{q ∈ m.primeFactors \ {p₀}, χ(q) = 1} (v_q(m) + 1)`. -/
theorem deriv_eisensteinDivisorWhittaker_r0_single_diff (χ : ℕ →* ℤ)
    (hquad : ∀ p : ℕ, χ p = 1 ∨ χ p = -1 ∨ χ p = 0) {m p₀ t : ℕ} (hm : 1 ≤ m)
    (hdiff : incoherentDiffSet χ m = {p₀}) (hval : m.factorization p₀ = 2 * t + 1) :
    deriv (eisensteinDivisorWhittaker χ 0 m) 0 =
      ((t + 1 : ℕ) : ℝ) * Real.log (p₀ : ℝ) *
        ∏ q ∈ (m.primeFactors.erase p₀).filter (fun q ↦ χ q = 1),
          ((m.factorization q + 1 : ℕ) : ℝ) := by
  have hp₀_mem : p₀ ∈ incoherentDiffSet χ m := by rw [hdiff]; exact Finset.mem_singleton_self p₀
  obtain ⟨hp₀_pf, hp₀_inert, hp₀_odd⟩ := (mem_incoherentDiffSet_iff χ m p₀).mp hp₀_mem
  have hp₀_pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors hp₀_pf).pos
  have hz₀ : localUnitaryWhittaker χ 0 p₀ (m.factorization p₀) 0 = 0 :=
    localUnitaryWhittaker_r0_inert_odd χ hp₀_inert hp₀_odd
  rw [deriv_eisensteinDivisorWhittaker_eq_local_sum χ 0 hm]
  rw [Finset.sum_eq_single p₀ (fun p _ hne ↦ ?_) (fun h ↦ absurd hp₀_pf h)]
  · rw [hval, deriv_localUnitaryWhittaker_r0_inert_odd χ hp₀_pos hp₀_inert t]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (m.primeFactors.erase p₀) (fun q ↦ χ q = 1)]
    have hrest : ∏ q ∈ (m.primeFactors.erase p₀).filter (fun q ↦ ¬χ q = 1),
        localUnitaryWhittaker χ 0 q (m.factorization q) 0 = 1 := by
      refine Finset.prod_eq_one fun q hq ↦ ?_
      obtain ⟨hq_er, hq_ne1⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq_ne, hq_pf⟩ := Finset.mem_erase.mp hq_er
      rcases hquad q with h | h | h
      · exact absurd h hq_ne1
      · have hev : Even (m.factorization q) := by
          rw [← Nat.not_odd_iff_even]
          intro hodd
          have hmem : q ∈ incoherentDiffSet χ m :=
            (mem_incoherentDiffSet_iff χ m q).mpr ⟨hq_pf, h, hodd⟩
          rw [hdiff, Finset.mem_singleton] at hmem
          exact hq_ne hmem
        exact localUnitaryWhittaker_r0_inert_even χ h hev
      · exact localUnitaryWhittaker_r0_ramified χ h (m.factorization q) 0
    rw [hrest, mul_one]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    exact localUnitaryWhittaker_r0_split χ (Finset.mem_filter.mp hq).2 (m.factorization q)
  · have hmem : p₀ ∈ m.primeFactors.erase p := Finset.mem_erase.mpr ⟨hne.symm, hp₀_pf⟩
    rw [Finset.prod_eq_zero hmem hz₀, mul_zero]

/-- **Kudla's Incoherent Vanishing Criterion (`|Diff(m)| ≥ 2`)**:
whenever two distinct primes `p₁ ≠ p₂` lie in `incoherentDiffSet χ m`, the weight-`1` central
derivative `deriv (eisensteinDivisorWhittaker χ 0 m) 0` vanishes identically. -/
theorem deriv_eisensteinDivisorWhittaker_r0_two_diff (χ : ℕ →* ℤ) {m p₁ p₂ : ℕ} (hm : 1 ≤ m)
    (hp₁ : p₁ ∈ incoherentDiffSet χ m) (hp₂ : p₂ ∈ incoherentDiffSet χ m) (hne : p₁ ≠ p₂) :
    deriv (eisensteinDivisorWhittaker χ 0 m) 0 = 0 := by
  obtain ⟨hp₁_pf, hp₁_in, hp₁_odd⟩ := (mem_incoherentDiffSet_iff χ m p₁).mp hp₁
  obtain ⟨hp₂_pf, hp₂_in, hp₂_odd⟩ := (mem_incoherentDiffSet_iff χ m p₂).mp hp₂
  have hz₁ : localUnitaryWhittaker χ 0 p₁ (m.factorization p₁) 0 = 0 :=
    localUnitaryWhittaker_r0_inert_odd χ hp₁_in hp₁_odd
  have hz₂ : localUnitaryWhittaker χ 0 p₂ (m.factorization p₂) 0 = 0 :=
    localUnitaryWhittaker_r0_inert_odd χ hp₂_in hp₂_odd
  rw [deriv_eisensteinDivisorWhittaker_eq_local_sum χ 0 hm]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases h : p = p₁
  · subst h
    have hmem : p₂ ∈ m.primeFactors.erase p := Finset.mem_erase.mpr ⟨hne.symm, hp₂_pf⟩
    rw [Finset.prod_eq_zero hmem hz₂, mul_zero]
  · have hmem : p₁ ∈ m.primeFactors.erase p := Finset.mem_erase.mpr ⟨Ne.symm h, hp₁_pf⟩
    rw [Finset.prod_eq_zero hmem hz₁, mul_zero]

end CentralDerivativeAndDiffSet

/-! ### 3. Diagonal Nonsingular `U(n, n)` Whittaker Products and Archimedean Tails -/

section HigherRankAndArchimedeanTail

/-- Factorizable diagonal nonsingular `U(n, n)` Whittaker coefficient for `T = diag(t₁, …, tₙ)`
with weight profile `r : Fin n → ℕ`:
`W_T(s) = ∏_{i : Fin n} eisensteinDivisorWhittaker χ (r i) (t i) s`. -/
@[expose]
def diagUnitaryWhittaker {n : ℕ} (χ : ℕ →* ℤ) (r t : Fin n → ℕ) (s : ℝ) : ℝ :=
  ∏ i : Fin n, eisensteinDivisorWhittaker χ (r i) (t i) s

/-- Defining formula for `diagUnitaryWhittaker`. -/
theorem diagUnitaryWhittaker_def {n : ℕ} (χ : ℕ →* ℤ) (r t : Fin n → ℕ) (s : ℝ) :
    diagUnitaryWhittaker χ r t s = ∏ i : Fin n, eisensteinDivisorWhittaker χ (r i) (t i) s :=
  rfl

/-- Unit diagonal evaluation `T = I_n`: `diagUnitaryWhittaker χ r (fun _ ↦ 1) s = 1`. -/
@[simp]
theorem diagUnitaryWhittaker_ones {n : ℕ} (χ : ℕ →* ℤ) (r : Fin n → ℕ) (s : ℝ) :
    diagUnitaryWhittaker χ r (fun _ ↦ 1) s = 1 := by
  simp [diagUnitaryWhittaker]

/-- Rank-`1` specialization recovers `eisensteinDivisorWhittaker`. -/
@[simp]
theorem diagUnitaryWhittaker_one_rank (χ : ℕ →* ℤ) (r t : Fin 1 → ℕ) (s : ℝ) :
    diagUnitaryWhittaker χ r t s = eisensteinDivisorWhittaker χ (r 0) (t 0) s := by
  simp [diagUnitaryWhittaker]

/-- Exact central derivative of `diagUnitaryWhittaker` at `s = 0` via Leibniz expansion over the
`n` diagonal entries. -/
theorem hasDerivAt_diagUnitaryWhittaker_zero {n : ℕ} (χ : ℕ →* ℤ) (r t : Fin n → ℕ) :
    HasDerivAt (diagUnitaryWhittaker χ r t)
      (∑ i : Fin n,
        deriv (eisensteinDivisorWhittaker χ (r i) (t i)) 0 *
          ∏ j ∈ Finset.univ.erase i, eisensteinDivisorWhittaker χ (r j) (t j) 0) 0 :=
  hasDerivAt_finset_prod_zero Finset.univ (fun i ↦ eisensteinDivisorWhittaker χ (r i) (t i))
    (fun i ↦ deriv (eisensteinDivisorWhittaker χ (r i) (t i)) 0)
    fun i _ ↦ (hasDerivAt_eisensteinDivisorWhittaker_zero χ (r i) (t i)).differentiableAt.hasDerivAt

/-- **Diagonal `U(n, n)` Single-Entry Incoherent Collapse**:
when diagonal entry `i₀` vanishes at `s = 0`, the central derivative collapses to
`W'_{t_{i₀}}(0) · ∏_{j ≠ i₀} W_{t_j}(0)`. -/
theorem deriv_diagUnitaryWhittaker_single_zero {n : ℕ} (χ : ℕ →* ℤ) (r t : Fin n → ℕ)
    (i₀ : Fin n) (hz : eisensteinDivisorWhittaker χ (r i₀) (t i₀) 0 = 0) :
    deriv (diagUnitaryWhittaker χ r t) 0 =
      deriv (eisensteinDivisorWhittaker χ (r i₀) (t i₀)) 0 *
        ∏ j ∈ Finset.univ.erase i₀, eisensteinDivisorWhittaker χ (r j) (t j) 0 := by
  rw [(hasDerivAt_diagUnitaryWhittaker_zero χ r t).deriv]
  refine Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
  have hmem : i₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₀⟩
  rw [Finset.prod_eq_zero hmem hz, mul_zero]

/-- **Diagonal `U(n, n)` Two-Entry Incoherent Vanishing**:
if two distinct diagonal entries `i₁ ≠ i₂` both vanish at `s = 0`, then the central derivative of
`diagUnitaryWhittaker` vanishes identically. -/
theorem deriv_diagUnitaryWhittaker_two_zeros {n : ℕ} (χ : ℕ →* ℤ) (r t : Fin n → ℕ)
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (hz₁ : eisensteinDivisorWhittaker χ (r i₁) (t i₁) 0 = 0)
    (hz₂ : eisensteinDivisorWhittaker χ (r i₂) (t i₂) 0 = 0) :
    deriv (diagUnitaryWhittaker χ r t) 0 = 0 := by
  rw [deriv_diagUnitaryWhittaker_single_zero χ r t i₁ hz₁]
  have hmem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
  rw [Finset.prod_eq_zero hmem hz₂, mul_zero]

/-- Full `(m, y)`-indexed nonsingular incoherent Fourier coefficient on `U(1, 1)` combining the
non-archimedean central derivative `deriv (eisensteinDivisorWhittaker χ r m) 0` with the
archimedean Kudla Whittaker tail `-archWeight m * E₁(4π m y)`. -/
@[expose]
def nonsingularIncoherentCoeff (χ : ℕ →* ℤ) (r : ℕ) (archWeight : ℕ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  deriv (eisensteinDivisorWhittaker χ r m) 0 -
    archWeight m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)

/-- Defining formula for `nonsingularIncoherentCoeff`. -/
theorem nonsingularIncoherentCoeff_def (χ : ℕ →* ℤ) (r : ℕ) (archWeight : ℕ → ℝ) (m : ℕ) (y : ℝ) :
    nonsingularIncoherentCoeff χ r archWeight m y =
      deriv (eisensteinDivisorWhittaker χ r m) 0 -
        archWeight m * expIntegralOne (4 * Real.pi * (m : ℝ) * y) :=
  rfl

/-- Zero archimedean weight reduces `nonsingularIncoherentCoeff` to the pure non-archimedean
central derivative. -/
@[simp]
theorem nonsingularIncoherentCoeff_zero_arch (χ : ℕ →* ℤ) (r m : ℕ) (y : ℝ) :
    nonsingularIncoherentCoeff χ r 0 m y = deriv (eisensteinDivisorWhittaker χ r m) 0 := by
  simp [nonsingularIncoherentCoeff]

/-- Explicit exponential remainder bound for `nonsingularIncoherentCoeff` at `m ≥ 1`, `y > 0`. -/
theorem abs_nonsingularIncoherentCoeff_sub_le (χ : ℕ →* ℤ) (r : ℕ) (archWeight : ℕ → ℝ)
    {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    |nonsingularIncoherentCoeff χ r archWeight m y - deriv (eisensteinDivisorWhittaker χ r m) 0| ≤
      |archWeight m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ht : 0 < 4 * Real.pi * (m : ℝ) * y :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) hy
  rw [nonsingularIncoherentCoeff_def, sub_sub_cancel_left, abs_neg, abs_mul,
    abs_of_nonneg (expIntegralOne_pos ht).le]
  have hle := (expIntegralOne_sandwich ht).2
  calc |archWeight m| * expIntegralOne (4 * Real.pi * (m : ℝ) * y)
      ≤ |archWeight m| * (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
          (4 * Real.pi * (m : ℝ) * y)) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = |archWeight m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
          (4 * Real.pi * (m : ℝ) * y) := by ring

/-- **Large-`y` Convergence of `nonsingularIncoherentCoeff`** to the pure non-archimedean central
derivative `deriv (eisensteinDivisorWhittaker χ r m) 0`. -/
theorem tendsto_nonsingularIncoherentCoeff (χ : ℕ →* ℤ) (r : ℕ) (archWeight : ℕ → ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun y : ℝ ↦ nonsingularIncoherentCoeff χ r archWeight m y) atTop
      (𝓝 (deriv (eisensteinDivisorWhittaker χ r m) 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hc : 0 < 4 * Real.pi * (m : ℝ) := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
  have hup : Tendsto (fun y : ℝ ↦
      |archWeight m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * (m : ℝ) * y))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun y : ℝ ↦ -(4 * Real.pi * (m : ℝ) * y)) atTop atBot :=
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)).congr fun y ↦ by dsimp; ring
      exact Real.tendsto_exp_atBot.comp hlin
    have hinv : Tendsto (fun y : ℝ ↦ (4 * Real.pi * (m : ℝ) * y)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc)
    have hmul := (hexp.mul hinv).const_mul |archWeight m|
    rw [mul_zero, mul_zero] at hmul
    exact hmul.congr fun y ↦ by ring
  have hev := (Metric.tendsto_nhds.mp hup) ε hε
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with y hy hypos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hy
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_nonsingularIncoherentCoeff_sub_le χ r archWeight hm hypos) hy

end HigherRankAndArchimedeanTail

/-! ### 4. Closed Concrete Non-Vacuity Witnesses (`χ₄` for `ℚ(i)`) -/

section ConcreteWitnesses

/-- Concrete witness for the primitive quadratic character `chiFour` of `ℚ(i)`:
certifies exact `r = 0` coherent value at `m = 5`, incoherent single-prime central derivatives at
`m = 3` (`log 3`), `m = 15 = 3 · 5` (`2 log 3`), `m = 27 = 3^3` (`2 log 3`), incoherent two-prime
vanishing at `m = 21 = 3 · 7` (`0`), and diagonal `U(2, 2)` single-entry collapse at
`T = diag(3, 5)` (`2 log 3`). -/
private example :
    eisensteinDivisorWhittaker chiFour 0 5 0 = 2 ∧
    deriv (eisensteinDivisorWhittaker chiFour 0 3) 0 = Real.log 3 ∧
    deriv (eisensteinDivisorWhittaker chiFour 0 15) 0 = 2 * Real.log 3 ∧
    deriv (eisensteinDivisorWhittaker chiFour 0 27) 0 = 2 * Real.log 3 ∧
    deriv (eisensteinDivisorWhittaker chiFour 0 21) 0 = 0 ∧
    deriv (diagUnitaryWhittaker chiFour (fun _ ↦ 0) ![3, 5]) 0 = 2 * Real.log 3 := by
  have h5 : eisensteinDivisorWhittaker chiFour 0 5 0 = 2 := by
    have hpf : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors Nat.prime_five
    have hfac : (5 : ℕ).factorization 5 = 1 := Nat.Prime.factorization_self Nat.prime_five
    have hdiff : incoherentDiffSet chiFour 5 = ∅ := by
      rw [incoherentDiffSet, hpf]
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl h
      have : chiFour 5 = 1 := by decide
      omega
    rw [eisensteinDivisorWhittaker_r0_coherent_eq_prod chiFour chiFour_trichotomy (by norm_num)
      hdiff, hpf]
    have hfilt : ({5} : Finset ℕ).filter (fun p ↦ chiFour p = 1) = {5} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; decide
    rw [hfilt, Finset.prod_singleton, hfac]
    norm_num
  have h3_pf : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors Nat.prime_three
  have h3_fac : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self Nat.prime_three
  have h3_diff : incoherentDiffSet chiFour 3 = {3} := by
    rw [incoherentDiffSet, h3_pf]
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact ⟨by decide, by rw [h3_fac]; exact ⟨0, rfl⟩⟩
  have h3 : deriv (eisensteinDivisorWhittaker chiFour 0 3) 0 = Real.log 3 := by
    have h := deriv_eisensteinDivisorWhittaker_r0_single_diff chiFour chiFour_trichotomy
      (by norm_num) h3_diff (t := 0) h3_fac
    rw [h3_pf] at h
    simpa using h
  have h3_zero : eisensteinDivisorWhittaker chiFour 0 3 0 = 0 := by
    rw [eisensteinDivisorWhittaker_eq_prod chiFour 0 (by norm_num) 0, h3_pf, Finset.prod_singleton,
      h3_fac]
    exact localUnitaryWhittaker_r0_inert_odd chiFour (by decide) ⟨0, rfl⟩
  have h15_pf : (15 : ℕ).primeFactors = {3, 5} := by
    have heq : (15 : ℕ) = 3 * 5 := by norm_num
    rw [heq, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_three, Nat.Prime.primeFactors Nat.prime_five]
    rfl
  have h15_fac3 : (15 : ℕ).factorization 3 = 1 := by
    have heq : (15 : ℕ) = 3 * 5 := by norm_num
    rw [heq, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 5))]
  have h15_fac5 : (15 : ℕ).factorization 5 = 1 := by
    have heq : (15 : ℕ) = 3 * 5 := by norm_num
    rw [heq, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(5 ∣ 3)),
      Nat.Prime.factorization_self Nat.prime_five]
  have h15_diff : incoherentDiffSet chiFour 15 = {3} := by
    rw [incoherentDiffSet, h15_pf]
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hchi, _⟩
      · rfl
      · have : chiFour 5 = 1 := by decide
        omega
    · rintro rfl
      exact ⟨Or.inl rfl, by decide, by rw [h15_fac3]; exact ⟨0, rfl⟩⟩
  have h15 : deriv (eisensteinDivisorWhittaker chiFour 0 15) 0 = 2 * Real.log 3 := by
    have h := deriv_eisensteinDivisorWhittaker_r0_single_diff chiFour chiFour_trichotomy
      (by norm_num) h15_diff (t := 0) h15_fac3
    have hfilt : (({3, 5} : Finset ℕ).erase 3).filter (fun q ↦ chiFour q = 1) = {5} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hne, rfl | rfl⟩, _⟩
        · exact absurd rfl hne
        · rfl
      · rintro rfl
        exact ⟨⟨by decide, Or.inr rfl⟩, by decide⟩
    rw [h15_pf, hfilt, Finset.prod_singleton, h15_fac5] at h
    norm_num at h
    linarith
  have h27_pf : (27 : ℕ).primeFactors = {3} := by
    rw [show (27 : ℕ) = 3 ^ 3 by norm_num, Nat.primeFactors_pow 3 (by norm_num),
      Nat.Prime.primeFactors Nat.prime_three]
  have h27_fac3 : (27 : ℕ).factorization 3 = 3 := by
    rw [show (27 : ℕ) = 3 ^ 3 by norm_num, Nat.Prime.factorization_pow Nat.prime_three,
      Finsupp.single_eq_same]
  have h27_diff : incoherentDiffSet chiFour 27 = {3} := by
    rw [incoherentDiffSet, h27_pf]
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact ⟨by decide, by rw [h27_fac3]; exact ⟨1, rfl⟩⟩
  have h27 : deriv (eisensteinDivisorWhittaker chiFour 0 27) 0 = 2 * Real.log 3 := by
    have h := deriv_eisensteinDivisorWhittaker_r0_single_diff chiFour chiFour_trichotomy
      (by norm_num) h27_diff (t := 1) h27_fac3
    rw [h27_pf] at h
    simpa only [Finset.erase_singleton, Finset.filter_empty, Finset.prod_empty, mul_one,
      Nat.cast_add, Nat.cast_one, one_add_one_eq_two, Nat.cast_ofNat] using h
  have h21_pf : (21 : ℕ).primeFactors = {3, 7} := by
    have heq : (21 : ℕ) = 3 * 7 := by norm_num
    rw [heq, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_three,
      Nat.Prime.primeFactors (by decide : Nat.Prime 7)]
    rfl
  have h21_fac3 : (21 : ℕ).factorization 3 = 1 := by
    have heq : (21 : ℕ) = 3 * 7 := by norm_num
    rw [heq, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 7))]
  have h21_fac7 : (21 : ℕ).factorization 7 = 1 := by
    have heq : (21 : ℕ) = 3 * 7 := by norm_num
    rw [heq, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(7 ∣ 3)),
      Nat.Prime.factorization_self (by decide : Nat.Prime 7)]
  have h21 : deriv (eisensteinDivisorWhittaker chiFour 0 21) 0 = 0 :=
    deriv_eisensteinDivisorWhittaker_r0_two_diff chiFour (by norm_num)
      ((mem_incoherentDiffSet_iff chiFour 21 3).mpr
        ⟨by rw [h21_pf]; simp, by decide, by rw [h21_fac3]; exact ⟨0, rfl⟩⟩)
      ((mem_incoherentDiffSet_iff chiFour 21 7).mpr
        ⟨by rw [h21_pf]; simp, by decide, by rw [h21_fac7]; exact ⟨0, rfl⟩⟩)
      (by decide)
  have hdiag : deriv (diagUnitaryWhittaker chiFour (fun _ ↦ 0) ![3, 5]) 0 = 2 * Real.log 3 := by
    have h := deriv_diagUnitaryWhittaker_single_zero chiFour (fun _ ↦ 0) ![3, 5] (0 : Fin 2)
      (by simpa using h3_zero)
    have her : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [her, Finset.prod_singleton] at h
    simpa [h3, h5, mul_comm] using h
  exact ⟨h5, h3, h15, h27, h21, hdiag⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.EisensteinFourierCoeff
