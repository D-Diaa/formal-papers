module

public import PaperLib.NumberTheory.RestrictedDigits.DigitFourierProduct
public import PaperLib.NumberTheory.RestrictedDigits.DigitHarmanSieve
public import PaperLib.NumberTheory.RestrictedDigits.DigitMarkovBound
public import PaperLib.NumberTheory.RestrictedDigits.TypeICongruence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Type I Equidistribution and Almost-Primes with Restricted Decimal Digits

This module synthesizes the discrete Fourier product analysis, the sub-`9√10` decimal transfer
operator bound (`digitTransferProfile 10 d t ≤ 28 < 9√10`), the one-dimensional `L^1`
Gallagher–Sobolev Type I congruence estimates up to `⌊(10 ^ k) ^ (502 / 1000)⌋₊`, and the
Rosser–Iwaniec / Harman coprime-block sieve to establish unconditionally (under standard Lean
axioms `[propext, Classical.choice, Quot.sound]` alone, with zero custom axioms or megatheorems):

* **Maynard (2019), Proposition 4.1 (`Invent. Math.` 217, p. 139)**: unconditional Type I
  Bombieri–Vinogradov equidistribution of missing-digit integers across all moduli `1 ≤ q ≤ Q`
  with `q.Coprime 10` up to `Q = ⌊(10 ^ k) ^ (502 / 1000)⌋₊ > (10 ^ k) ^ (1 / 2)`, both with
  stretched-exponential `O(9 ^ k * exp (-c * √k))` and arbitrary `O_A(9 ^ k / k ^ A)` saving over
  the full coprime range and with `(10 ^ k) ^ (-η)` power saving over large-conductor moduli,
  covering both nonzero digits `1 ≤ d < 10` and strict `k`-digit zero-free integers (`d = 0`);
* **Unconditional infinitude of bounded-factor almost-primes omitting any decimal digit**:
  for every `d < 10` (and with a single uniform prime-factor bound `R₀ ≥ 1` simultaneously valid
  for all ten digits `0 ≤ d < 10`, including `d = 7` and `d = 0`), infinitely many integers
  `n ≥ 2` with `n.primeFactorsList.length ≤ R₀` omit `d` in base `10`;
* **Exact Harman Type II comparison reduction**: packaging the unconditional sub-`9√10` transfer
  bound, unconditional level-`0.502` core equidistribution, unconditional almost-prime infinitude,
  and the exact implication `HasMaynardTypeIIHarmanBalance d → {p | p.Prime ∧ d ∉ digits 10 p}`
  isolating Maynard's Type II geometry-of-numbers bilinear sieve as the sole remaining input for
  rational primes omitting `d`.

## Main declarations

* `Nat.RestrictedDigits.AlmostPrimes.IsBoundedAlmostPrimeOmittingDigit`,
  `Nat.RestrictedDigits.AlmostPrimes.isBoundedAlmostPrimeOmittingDigit_iff`,
  `Nat.RestrictedDigits.AlmostPrimes.not_isBoundedAlmostPrimeOmittingDigit_zero`,
  `Nat.RestrictedDigits.AlmostPrimes.not_isBoundedAlmostPrimeOmittingDigit_one`.
* `Nat.RestrictedDigits.AlmostPrimes.singleDigitSum_eq_digitTrigFactor`,
  `Nat.RestrictedDigits.AlmostPrimes.gallagherSingleDigitSum_eq_digitTrigFactor`,
  `Nat.RestrictedDigits.AlmostPrimes.hasSubCriticalDecimalTransfer_twentyEight`.
* `Nat.RestrictedDigits.AlmostPrimes.omitsDigitModError_bombieri_vinogradov_unconditional`,
  `Nat.RestrictedDigits.AlmostPrimes.strictZeroFreeModError_bombieri_vinogradov_unconditional`,
  `Nat.RestrictedDigits.AlmostPrimes.omitsDigitModError_log_pow_unconditional`,
  `Nat.RestrictedDigits.AlmostPrimes.strictZeroFreeModError_log_pow_unconditional`,
  `Nat.RestrictedDigits.AlmostPrimes.omitsDigitModError_large_conductor_unconditional`,
  `Nat.RestrictedDigits.AlmostPrimes.strictZeroFreeModError_large_conductor_unconditional`.
* `Nat.RestrictedDigits.AlmostPrimes.hasCoprimeCoreEquidistribution_maynardTypeI`,
  `Nat.RestrictedDigits.AlmostPrimes.infinite_almostPrimes_omitsDigit_ten`,
  `Nat.RestrictedDigits.AlmostPrimes.exists_uniform_almostPrime_rank_omitsDigit_ten`,
  `Nat.RestrictedDigits.AlmostPrimes.infinite_almostPrimes_omitsDigit_seven`,
  `Nat.RestrictedDigits.AlmostPrimes.infinite_almostPrimes_omitsDigit_zero`,
  `Nat.RestrictedDigits.AlmostPrimes.maynard_typeI_and_harman_reduction`.

## Source correspondence

* J. Maynard, *Primes with restricted digits*, Invent. Math. **217** (2019), 127–218, Proposition
  4.1 (p. 139), §§6, 9–10; companion blueprint subsections on unconditional Type I
  Bombieri–Vinogradov equidistribution beyond `X ^ (1 / 2)` and unconditional bounded-factor
  almost-primes omitting any decimal digit.
-/

@[expose] public section

namespace Nat.RestrictedDigits.AlmostPrimes

/-! ### 1. Bounded-Factor Decimal Almost-Prime Predicate and Trigonometric Identifications -/

/-- Predicate asserting that `n ≥ 2` has at most `r` prime factors (counted with multiplicity) and
omits the digit `d` in its canonical base-`10` expansion. -/
def IsBoundedAlmostPrimeOmittingDigit (d r n : ℕ) : Prop :=
  2 ≤ n ∧ n.primeFactorsList.length ≤ r ∧ d ∉ Nat.digits 10 n

/-- Definitional characterization of `IsBoundedAlmostPrimeOmittingDigit`. -/
@[scoped simp]
theorem isBoundedAlmostPrimeOmittingDigit_iff {d r n : ℕ} :
    IsBoundedAlmostPrimeOmittingDigit d r n ↔
      2 ≤ n ∧ n.primeFactorsList.length ≤ r ∧ d ∉ Nat.digits 10 n :=
  Iff.rfl

/-- Zero never satisfies `IsBoundedAlmostPrimeOmittingDigit`. -/
@[scoped simp]
theorem not_isBoundedAlmostPrimeOmittingDigit_zero (d r : ℕ) :
    ¬ IsBoundedAlmostPrimeOmittingDigit d r 0 := by
  simp [IsBoundedAlmostPrimeOmittingDigit]

/-- One never satisfies `IsBoundedAlmostPrimeOmittingDigit`. -/
@[scoped simp]
theorem not_isBoundedAlmostPrimeOmittingDigit_one (d r : ℕ) :
    ¬ IsBoundedAlmostPrimeOmittingDigit d r 1 := by
  simp [IsBoundedAlmostPrimeOmittingDigit]

/-- Exact agreement between `MarkovBound.singleDigitSum` and `FourierProduct.digitTrigFactor`. -/
theorem singleDigitSum_eq_digitTrigFactor (b d : ℕ) (t : ℝ) :
    MarkovBound.singleDigitSum b d t = FourierProduct.digitTrigFactor b d t :=
  rfl

/-- Exact agreement between `GallagherCongruence.singleDigitSum` and
`FourierProduct.digitTrigFactor`. -/
theorem gallagherSingleDigitSum_eq_digitTrigFactor (b d : ℕ) (t : ℝ) :
    GallagherCongruence.singleDigitSum b d t = FourierProduct.digitTrigFactor b d t :=
  rfl

/-! ### 2. Unconditional Maynard Proposition 4.1 Beyond `X ^ (1 / 2)` (`θ = 502 / 1000`) -/

/-- **Unconditional Sub-Critical Decimal Transfer (`∀ d < 10`)**: combining the explicit `1`-step
Markov transfer bound `digitTransferProfile 10 d t ≤ 28 < 9√10` with `10`-branch Sobolev folding
establishes `HasSubCriticalDecimalTransfer d 28` unconditionally for every digit `d < 10`. -/
theorem hasSubCriticalDecimalTransfer_twentyEight {d : ℕ} (hd : d < 10) :
    TypeICongruence.HasSubCriticalDecimalTransfer d 28 :=
  TypeICongruence.hasSubCriticalDecimalTransfer_of_markov fun t ↦ by
    have h := MarkovBound.digitTransferProfile_ten_le_twentyEight hd t
    rw [MarkovBound.digitTransferProfile_apply] at h
    simp_rw [singleDigitSum_eq_digitTrigFactor, FourierProduct.digitTrigFactor_def] at h
    exact h

/-- **Unconditional Maynard (2019), Proposition 4.1 (`1 ≤ d < 10`)**: integers below `10 ^ k`
omitting any nonzero decimal digit `1 ≤ d < 10` are equidistributed in progressions across
all coprime moduli `1 ≤ q ≤ decimalTypeICutoff k = ⌊(10 ^ k) ^ (502 / 1000)⌋₊` with
stretched-exponential error `O(9 ^ k * exp (-c * √k))`. -/
theorem omitsDigitModError_bombieri_vinogradov_unconditional {d : ℕ} (hd0 : 1 ≤ d) (hd : d < 10) :
    ∃ (C : ℝ) (c : ℝ), 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ q ∈ (Finset.Icc 1 (TypeICongruence.decimalTypeICutoff k)).filter (Nat.Coprime · 10),
        Finset.sup (Finset.range q)
          (fun c₀ ↦ Real.toNNReal (GallagherCongruence.omitsDigitModError 10 d k q c₀)) :
          NNReal) : ℝ) ≤
        C * (9 : ℝ) ^ k * Real.exp (-c * Real.sqrt (k : ℝ)) :=
  TypeICongruence.omitsDigitModError_bombieri_vinogradov hd0 hd
    (hasSubCriticalDecimalTransfer_twentyEight hd)

/-- **Unconditional Maynard (2019), Proposition 4.1 (`d = 0`)**: strict `k`-digit zero-free integers
in `[10 ^ (k - 1), 10 ^ k)` are equidistributed in arithmetic progressions across all coprime moduli
`1 ≤ q ≤ decimalTypeICutoff k = ⌊(10 ^ k) ^ (502 / 1000)⌋₊` with stretched-exponential error
`O(9 ^ k * exp (-c * √k))`. -/
theorem strictZeroFreeModError_bombieri_vinogradov_unconditional :
    ∃ (C : ℝ) (c : ℝ), 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ q ∈ (Finset.Icc 1 (TypeICongruence.decimalTypeICutoff k)).filter (Nat.Coprime · 10),
        Finset.sup (Finset.range q)
          (fun c₀ ↦ Real.toNNReal (GallagherCongruence.strictZeroFreeModError 10 k q c₀)) :
          NNReal) : ℝ) ≤
        C * (9 : ℝ) ^ k * Real.exp (-c * Real.sqrt (k : ℝ)) :=
  TypeICongruence.strictZeroFreeModError_bombieri_vinogradov
    (hasSubCriticalDecimalTransfer_twentyEight (by decide))

/-- **Unconditional Arbitrary Log-Power Bombieri–Vinogradov Bound (`1 ≤ d < 10`)**: for every
`1 ≤ d < 10` and every `A : ℕ`, the total progression discrepancy up to
`decimalTypeICutoff k = ⌊(10 ^ k) ^ (502 / 1000)⌋₊` is `O_A(9 ^ k / k ^ A)`. -/
theorem omitsDigitModError_log_pow_unconditional {d : ℕ} (hd0 : 1 ≤ d) (hd : d < 10) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ q ∈ (Finset.Icc 1 (TypeICongruence.decimalTypeICutoff k)).filter (Nat.Coprime · 10),
        Finset.sup (Finset.range q)
          (fun c₀ ↦ Real.toNNReal (GallagherCongruence.omitsDigitModError 10 d k q c₀)) :
          NNReal) : ℝ) ≤
        C * (9 : ℝ) ^ k / (k : ℝ) ^ A :=
  TypeICongruence.omitsDigitModError_bombieri_vinogradov_log_pow hd0 hd
    (hasSubCriticalDecimalTransfer_twentyEight hd) A

/-- **Unconditional Zero-Free Arbitrary Log-Power Bombieri–Vinogradov Bound (`d = 0`)**: for every
`A : ℕ`, the total zero-free progression discrepancy up to
`decimalTypeICutoff k = ⌊(10 ^ k) ^ (502 / 1000)⌋₊` is `O_A(9 ^ k / k ^ A)`. -/
theorem strictZeroFreeModError_log_pow_unconditional (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ q ∈ (Finset.Icc 1 (TypeICongruence.decimalTypeICutoff k)).filter (Nat.Coprime · 10),
        Finset.sup (Finset.range q)
          (fun c₀ ↦ Real.toNNReal (GallagherCongruence.strictZeroFreeModError 10 k q c₀)) :
          NNReal) : ℝ) ≤
        C * (9 : ℝ) ^ k / (k : ℝ) ^ A :=
  TypeICongruence.strictZeroFreeModError_bombieri_vinogradov_log_pow
    (hasSubCriticalDecimalTransfer_twentyEight (by decide)) A

/-- **Unconditional Large-Conductor Power-Saving Equidistribution (`1 ≤ d < 10`)**: restricting to
coprime moduli `q ∈ (10 ^ (k / 4), decimalTypeICutoff k]` free of nontrivial divisors `≤ 10 ^ (k/4)`
eliminates repunit resonances and yields power saving `(10 ^ k) ^ (-η)` (`η > 0`). -/
theorem omitsDigitModError_large_conductor_unconditional {d : ℕ} (hd0 : 1 ≤ d) (hd : d < 10) :
    ∃ (C : ℝ) (η : ℝ), 0 < C ∧ 0 < η ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ q ∈ (Finset.Ioc (10 ^ (k / 4)) (TypeICongruence.decimalTypeICutoff k)).filter
          (fun q ↦ q.Coprime 10 ∧ ∀ q₁ ∈ Finset.Icc (2 : ℕ) q, q₁ ∣ q → 10 ^ (k / 4) < q₁),
        Finset.sup (Finset.range q)
          (fun c₀ ↦ Real.toNNReal (GallagherCongruence.omitsDigitModError 10 d k q c₀)) :
          NNReal) : ℝ) ≤
        C * (9 : ℝ) ^ k * (((10 ^ k : ℕ) : ℝ) ^ (-η)) :=
  TypeICongruence.omitsDigitModError_large_conductor_power_saving hd0 hd
    (hasSubCriticalDecimalTransfer_twentyEight hd)

/-- **Unconditional Zero-Free Large-Conductor Power-Saving Equidistribution (`d = 0`)**: power
saving `(10 ^ k) ^ (-η)` (`η > 0`) for `k`-digit zero-free integers across coprime moduli in
`(10 ^ (k / 4), decimalTypeICutoff k]` without small divisors `≤ 10 ^ (k / 4)`. -/
theorem strictZeroFreeModError_large_conductor_unconditional :
    ∃ (C : ℝ) (η : ℝ), 0 < C ∧ 0 < η ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ q ∈ (Finset.Ioc (10 ^ (k / 4)) (TypeICongruence.decimalTypeICutoff k)).filter
          (fun q ↦ q.Coprime 10 ∧ ∀ q₁ ∈ Finset.Icc (2 : ℕ) q, q₁ ∣ q → 10 ^ (k / 4) < q₁),
        Finset.sup (Finset.range q)
          (fun c₀ ↦ Real.toNNReal (GallagherCongruence.strictZeroFreeModError 10 k q c₀)) :
          NNReal) : ℝ) ≤
        C * (9 : ℝ) ^ k * (((10 ^ k : ℕ) : ℝ) ^ (-η)) :=
  TypeICongruence.strictZeroFreeModError_large_conductor_power_saving
    (hasSubCriticalDecimalTransfer_twentyEight (by decide))

/-! ### 3. Unconditional Infinitude of Bounded-Factor Almost-Primes Omitting Any Decimal Digit -/

/-- **Unconditional Level-`0.502` Coprime Core Equidistribution (`∀ d < 10`)**: every decimal digit
`0 ≤ d < 10` (unifying `d = 0` and `1 ≤ d < 10` via `restrictedCoreFinset d k`) satisfies
`HarmanSieve.HasCoprimeCoreEquidistribution d (502 / 1000)` unconditionally. -/
theorem hasCoprimeCoreEquidistribution_maynardTypeI {d : ℕ} (hd : d < 10) :
    HarmanSieve.HasCoprimeCoreEquidistribution d (502 / 1000) := by
  rcases d with _ | m
  · obtain ⟨C, c, hC, hc, h0⟩ := TypeICongruence.strictZeroFree_harman_typeI_equidistribution
      (hasSubCriticalDecimalTransfer_twentyEight (by decide))
    exact HarmanSieve.hasCoprimeCoreEquidistribution_of_exp_sqrt hC hc (k₀ := 1)
      fun k hk a ↦ h0 k hk a
  · obtain ⟨C, c, hC, hc, hd1⟩ := TypeICongruence.omitsDigit_harman_typeI_equidistribution
      (Nat.succ_pos m) hd (hasSubCriticalDecimalTransfer_twentyEight hd)
    exact HarmanSieve.hasCoprimeCoreEquidistribution_of_exp_sqrt hC hc (k₀ := 1)
      fun k hk a ↦ hd1 k hk a

/-- **Unconditional Infinitude of Bounded-Factor Almost-Primes Omitting Any Digit `d < 10`**:
for every decimal digit `d < 10`, there exists `r₀ ≥ 1` such that infinitely many integers `n ≥ 2`
have at most `r₀` prime factors (counted with multiplicity) and omit `d` in base `10`. -/
theorem infinite_almostPrimes_omitsDigit_ten {d : ℕ} (hd : d < 10) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ {n : ℕ | IsBoundedAlmostPrimeOmittingDigit d r₀ n}.Infinite := by
  obtain ⟨r₀, hr₀, hinf⟩ := HarmanSieve.infinite_almostPrimes_omitsDigit_of_maynardTypeI hd
    (hasCoprimeCoreEquidistribution_maynardTypeI hd)
  exact ⟨r₀, hr₀, hinf⟩

/-- **Uniform Almost-Prime Rank Across All Ten Decimal Digits (`0 ≤ d < 10`)**: there exists a
single prime-factor bound `R₀ ≥ 1` simultaneously valid for every decimal digit `d < 10` such that
infinitely many integers `n ≥ 2` with `n.primeFactorsList.length ≤ R₀` omit `d` in base `10`. -/
theorem exists_uniform_almostPrime_rank_omitsDigit_ten :
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ d : ℕ, d < 10 →
      {n : ℕ | 2 ≤ n ∧ n.primeFactorsList.length ≤ R₀ ∧ d ∉ Nat.digits 10 n}.Infinite := by
  obtain ⟨K, hK, hdim⟩ := HarmanSieve.exists_isOneSidedSieveDimension_coprimeTenLocalDensity
  let R₀ : ℕ := ⌊(10 + 10 * Real.log K) / (502 / 1000 : ℝ)⌋₊ + 1
  refine ⟨R₀, Nat.le_add_left 1 _, fun d hd ↦ ?_⟩
  refine HarmanSieve.infinite_almostPrimes_omitsDigit_of_sieveDimension hd
    (by norm_num : (0 : ℝ) < 502 / 1000) hK hdim ?_
    (hasCoprimeCoreEquidistribution_maynardTypeI hd)
  dsimp only [R₀]
  have hlt := Nat.lt_floor_add_one ((10 + 10 * Real.log K) / (502 / 1000 : ℝ))
  push_cast
  linarith

/-- Concrete unconditional specialization for Maynard's canonical digit `d = 7`: infinitely many
bounded-factor almost-primes omit `7` in base `10`. -/
theorem infinite_almostPrimes_omitsDigit_seven :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      {n : ℕ | 2 ≤ n ∧ n.primeFactorsList.length ≤ r₀ ∧ 7 ∉ Nat.digits 10 n}.Infinite :=
  infinite_almostPrimes_omitsDigit_ten (by decide : 7 < 10)

/-- Concrete unconditional specialization for the leading-zero-sensitive digit `d = 0`: infinitely
many bounded-factor almost-primes omit `0` in base `10`. -/
theorem infinite_almostPrimes_omitsDigit_zero :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      {n : ℕ | 2 ≤ n ∧ n.primeFactorsList.length ≤ r₀ ∧ 0 ∉ Nat.digits 10 n}.Infinite :=
  infinite_almostPrimes_omitsDigit_ten (by decide : 0 < 10)

/-- **End-to-End Unconditional Type I Package and Exact Harman Comparison Reduction (`∀ d < 10`)**:
packages (1) the unconditional sub-`9√10` decimal transfer bound `digitTransferProfile 10 d t ≤ 28`,
(2) unconditional Type I core equidistribution past `X ^ (1 / 2)` at level `θ = 502 / 1000`,
(3) unconditional infinitude of bounded-factor almost-primes omitting `d` in base `10`, and
(4) the exact Harman comparison reduction showing that `HasMaynardTypeIIHarmanBalance d` implies
infinitely many rational primes omitting `d` in base `10`. -/
theorem maynard_typeI_and_harman_reduction {d : ℕ} (hd : d < 10) :
    (∀ t : ℝ, MarkovBound.digitTransferProfile 10 d t ≤ 28) ∧
      HarmanSieve.HasCoprimeCoreEquidistribution d (502 / 1000) ∧
      (∃ r₀ : ℕ, 1 ≤ r₀ ∧
        {n : ℕ | 2 ≤ n ∧ n.primeFactorsList.length ≤ r₀ ∧ d ∉ Nat.digits 10 n}.Infinite) ∧
      (HarmanSieve.HasMaynardTypeIIHarmanBalance d →
        {p : ℕ | p.Prime ∧ d ∉ Nat.digits 10 p}.Infinite) :=
  ⟨fun t ↦ MarkovBound.digitTransferProfile_ten_le_twentyEight hd t,
    hasCoprimeCoreEquidistribution_maynardTypeI hd,
    infinite_almostPrimes_omitsDigit_ten hd,
    HarmanSieve.infinite_primes_omitsDigit_ten_of_harmanBalance hd⟩

end Nat.RestrictedDigits.AlmostPrimes
