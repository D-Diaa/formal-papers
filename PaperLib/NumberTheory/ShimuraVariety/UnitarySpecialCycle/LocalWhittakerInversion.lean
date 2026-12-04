/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.MobiusCycleInversion
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.KudlaRapoportDegree

import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Whittaker / Divisor-Convolution Möbius Inversion and Prime-Power Deconvolution

This module develops the exact weight-`k` character-twisted Dirichlet / divisor-convolution Möbius
inversion theory, prime-power (`p^r` ↔ `p^{r-1}`) local Whittaker deconvolution recursions,
coprime multiplicative and logarithmic-derivative Leibniz splitting, and exact matching against
Kudla–Rapoport local Siegel–Eisenstein representation densities on unitary Shimura varieties,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weight-`k` Character-Twisted Divisor Convolution and Exact Möbius Inversion**:
   For any completely multiplicative character `χ : ℕ →* R` and weight `k : ℕ`, defines the
   completely multiplicative weight `charPowWeight χ k : ℕ →* R` (`d ↦ χ d * d^k`), the
   module-valued weight-`k` divisor convolution
   `weightedDivisorConv χ k a m = ∑_{d ∣ m} (χ d * d^k) • a(m / d)`, and its exact inverse
   `weightedMobiusDeconv χ k b m = ∑_{d ∣ m} (μ d * χ d * d^k) • b(m / d)`, establishing mutual
   inversion, weight-shift conjugation, and the bundled `R`-linear automorphism
   `weightedDivisorLinearEquiv`.
2. **Prime-Power (`p^r` ↔ `p^{r-1}`) Local Whittaker Recursion and Two-Term Deconvolution**:
   Proves the exact one-step forward recursion
   `weightedDivisorConv χ k a (p^(r + 1)) =`
   `a(p^(r + 1)) + (χ p * p^k) • weightedDivisorConv χ k a (p^r)`,
   the exact two-term Möbius collapse
   `weightedMobiusDeconv χ k b (p^(r + 1)) = b(p^(r + 1)) - (χ p * p^k) • b(p^r)`,
   away-from-`p` coprime factorizations at `p^(r + 1) * q`, and the bidirectional equivalence
   characterizing divisor-convolved prime-power sequences by their two-term Whittaker recursion.
3. **Multiplicative Splitting, Euler Products, Leibniz Derivative Splitting & Additive Collapse**:
   Proves coprime multiplicativity and prime-factor Euler products for both `weightedDivisorConv`
   and `weightedMobiusDeconv`, proves preservation of the coprime logarithmic-derivative Leibniz
   rule `G(m * n) = F(m) • G(n) + F(n) • G(m)` (matching `W'(m, 0)` of factorizable Whittaker
   functions) with global-to-local prime-sum decomposition, and proves that unweighted Möbius
   deconvolution of any coprime-additive function vanishes on non-prime-powers (`¬ IsPrimePow m`)
   and isolates local prime-power jumps `f(p^(r + 1)) - f(p^r)`.
4. **Local Whittaker Polynomials and Kudla–Rapoport Representation-Density Matching**:
   Introduces `weightedDivisorSum`, `localWhittakerPoly`, `weightedLocalValMult`, and
   `weightedLogCycleHeight`, proves exact matching with `krSplitMult`, `krSplitLogDerivMult`,
   `krInertAlternatingDim`, `krInertMult`, `krInertMultDim`, `krInertAltMult`, and
   `localSiegelDensityPoly` / `localSiegelDensityFn`, and recovers the von Mangoldt function
   `Λ(m)` via double deconvolution of `weightedLogCycleHeight`.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646, doi:10.2307/2952456.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682, doi:10.1007/s00222-010-0298-z.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125,
  doi:10.24033/ast.1128.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications **53** (2004),
  Chapter 1.
-/

public noncomputable section

open Finset Polynomial
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta BigOperators Real

namespace PaperLib.LocalWhittakerInversion

/-! ### Section 1: Weight-`k` Character-Twisted Divisor Convolution and Möbius Inversion -/

section WeightedConvolution

/-- Completely multiplicative weight homomorphism `d ↦ χ(d) * d^k : ℕ →* R`. -/
@[expose]
def charPowWeight {R : Type*} [CommSemiring R] (χ : ℕ →* R) (k : ℕ) : ℕ →* R where
  toFun d := χ d * (d : R) ^ k
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul, Nat.cast_mul, mul_pow]
    ring

@[simp]
theorem charPowWeight_apply {R : Type*} [CommSemiring R] (χ : ℕ →* R) (k d : ℕ) :
    charPowWeight χ k d = χ d * (d : R) ^ k :=
  rfl

@[simp]
theorem charPowWeight_zero_exp {R : Type*} [CommSemiring R] (χ : ℕ →* R) :
    charPowWeight χ 0 = χ := by
  ext d
  simp

theorem charPowWeight_one_char {R : Type*} [CommSemiring R] (k d : ℕ) :
    charPowWeight (1 : ℕ →* R) k d = (d : R) ^ k := by
  simp

theorem charPowWeight_prime_pow {R : Type*} [CommSemiring R] (χ : ℕ →* R) (k p j : ℕ) :
    charPowWeight χ k (p ^ j) = (χ p * (p : R) ^ k) ^ j := by
  rw [map_pow, charPowWeight_apply]

theorem charPowWeight_add_exp {R : Type*} [CommSemiring R] (χ : ℕ →* R) (k₁ k₂ d : ℕ) :
    charPowWeight χ (k₁ + k₂) d = charPowWeight χ k₁ d * (d : R) ^ k₂ := by
  simp only [charPowWeight_apply, pow_add]
  ring

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Weight-`k` character-twisted divisor convolution
`weightedDivisorConv χ k a m = ∑_{d ∣ m} (χ(d) * d^k) • a(m / d)`. -/
@[expose]
def weightedDivisorConv (χ : ℕ →* R) (k : ℕ) (a : ℕ → M) (m : ℕ) : M :=
  divisorCycleConv (charPowWeight χ k) a m

/-- Weight-`k` character-twisted Möbius deconvolution
`weightedMobiusDeconv χ k b m = ∑_{d ∣ m} (μ(d) * χ(d) * d^k) • b(m / d)`. -/
@[expose]
def weightedMobiusDeconv (χ : ℕ →* R) (k : ℕ) (b : ℕ → M) (m : ℕ) : M :=
  mobiusCycleDeconv (charPowWeight χ k) b m

/-- Explicit divisor-sum expansion of `weightedDivisorConv`. -/
theorem weightedDivisorConv_eq_sum (χ : ℕ →* R) (k : ℕ) (a : ℕ → M) (m : ℕ) :
    weightedDivisorConv χ k a m = ∑ d ∈ m.divisors, (χ d * (d : R) ^ k) • a (m / d) := by
  rw [weightedDivisorConv, divisorCycleConv_eq_antidiagonal,
    Nat.sum_divisorsAntidiagonal (fun d q ↦ charPowWeight χ k d • a q)]
  rfl

/-- Explicit divisor-sum expansion of `weightedMobiusDeconv`. -/
theorem weightedMobiusDeconv_eq_sum (χ : ℕ →* R) (k : ℕ) (b : ℕ → M) (m : ℕ) :
    weightedMobiusDeconv χ k b m =
      ∑ d ∈ m.divisors, ((μ d : R) * (χ d * (d : R) ^ k)) • b (m / d) := by
  rw [weightedMobiusDeconv, mobiusCycleDeconv_eq_antidiagonal,
    Nat.sum_divisorsAntidiagonal (fun d q ↦ ((μ d : R) * charPowWeight χ k d) • b q)]
  rfl

@[simp]
theorem weightedDivisorConv_zero (χ : ℕ →* R) (k : ℕ) (a : ℕ → M) :
    weightedDivisorConv χ k a 0 = 0 :=
  divisorCycleConv_zero (charPowWeight χ k) a

@[simp]
theorem weightedDivisorConv_one (χ : ℕ →* R) (k : ℕ) (a : ℕ → M) :
    weightedDivisorConv χ k a 1 = a 1 :=
  divisorCycleConv_one (charPowWeight χ k) a

@[simp]
theorem weightedMobiusDeconv_zero (χ : ℕ →* R) (k : ℕ) (b : ℕ → M) :
    weightedMobiusDeconv χ k b 0 = 0 :=
  mobiusCycleDeconv_zero (charPowWeight χ k) b

@[simp]
theorem weightedMobiusDeconv_one (χ : ℕ →* R) (k : ℕ) (b : ℕ → M) :
    weightedMobiusDeconv χ k b 1 = b 1 :=
  mobiusCycleDeconv_one (charPowWeight χ k) b

@[simp]
theorem weightedDivisorConv_zero_exp (χ : ℕ →* R) (a : ℕ → M) (m : ℕ) :
    weightedDivisorConv χ 0 a m = divisorCycleConv χ a m := by
  rw [weightedDivisorConv, charPowWeight_zero_exp]

@[simp]
theorem weightedMobiusDeconv_zero_exp (χ : ℕ →* R) (b : ℕ → M) (m : ℕ) :
    weightedMobiusDeconv χ 0 b m = mobiusCycleDeconv χ b m := by
  rw [weightedMobiusDeconv, charPowWeight_zero_exp]

theorem weightedDivisorConv_add (χ : ℕ →* R) (k : ℕ) (a₁ a₂ : ℕ → M) (m : ℕ) :
    weightedDivisorConv χ k (a₁ + a₂) m =
      weightedDivisorConv χ k a₁ m + weightedDivisorConv χ k a₂ m :=
  divisorCycleConv_add (charPowWeight χ k) a₁ a₂ m

theorem weightedDivisorConv_sub (χ : ℕ →* R) (k : ℕ) (a₁ a₂ : ℕ → M) (m : ℕ) :
    weightedDivisorConv χ k (a₁ - a₂) m =
      weightedDivisorConv χ k a₁ m - weightedDivisorConv χ k a₂ m :=
  divisorCycleConv_sub (charPowWeight χ k) a₁ a₂ m

theorem weightedDivisorConv_smul (χ : ℕ →* R) (k : ℕ) (c : R) (a : ℕ → M) (m : ℕ) :
    weightedDivisorConv χ k (c • a) m = c • weightedDivisorConv χ k a m :=
  divisorCycleConv_smul (charPowWeight χ k) c a m

theorem weightedMobiusDeconv_add (χ : ℕ →* R) (k : ℕ) (b₁ b₂ : ℕ → M) (m : ℕ) :
    weightedMobiusDeconv χ k (b₁ + b₂) m =
      weightedMobiusDeconv χ k b₁ m + weightedMobiusDeconv χ k b₂ m :=
  mobiusCycleDeconv_add (charPowWeight χ k) b₁ b₂ m

theorem weightedMobiusDeconv_sub (χ : ℕ →* R) (k : ℕ) (b₁ b₂ : ℕ → M) (m : ℕ) :
    weightedMobiusDeconv χ k (b₁ - b₂) m =
      weightedMobiusDeconv χ k b₁ m - weightedMobiusDeconv χ k b₂ m :=
  mobiusCycleDeconv_sub (charPowWeight χ k) b₁ b₂ m

theorem weightedMobiusDeconv_smul (χ : ℕ →* R) (k : ℕ) (c : R) (b : ℕ → M) (m : ℕ) :
    weightedMobiusDeconv χ k (c • b) m = c • weightedMobiusDeconv χ k b m :=
  mobiusCycleDeconv_smul (charPowWeight χ k) c b m

/-- **Exact Weight-`k` Möbius Deconvolution**: applying `weightedMobiusDeconv χ k` to
`weightedDivisorConv χ k a` recovers `a(m)` for every `m > 0`. -/
theorem weightedMobiusDeconv_weightedDivisorConv (χ : ℕ →* R) (k : ℕ) (a : ℕ → M) {m : ℕ}
    (hm : 0 < m) :
    weightedMobiusDeconv χ k (weightedDivisorConv χ k a) m = a m :=
  mobiusCycleDeconv_divisorCycleConv (charPowWeight χ k) a hm

/-- **Exact Weight-`k` Converse Convolution**: applying `weightedDivisorConv χ k` to
`weightedMobiusDeconv χ k b` recovers `b(m)` for every `m > 0`. -/
theorem weightedDivisorConv_weightedMobiusDeconv (χ : ℕ →* R) (k : ℕ) (b : ℕ → M) {m : ℕ}
    (hm : 0 < m) :
    weightedDivisorConv χ k (weightedMobiusDeconv χ k b) m = b m :=
  divisorCycleConv_mobiusCycleDeconv (charPowWeight χ k) b hm

/-- **Weight-`k` Möbius Inversion Equivalence** for arbitrary `R`-module sequences. -/
theorem eq_weightedDivisorConv_iff_eq_weightedMobiusDeconv (χ : ℕ →* R) (k : ℕ) (b a : ℕ → M) :
    (∀ m > 0, b m = weightedDivisorConv χ k a m) ↔
      (∀ m > 0, a m = weightedMobiusDeconv χ k b m) :=
  eq_divisorCycleConv_iff_eq_mobiusCycleDeconv (charPowWeight χ k) b a

/-- Bundled `R`-linear automorphism of the zero-anchored sequence submodule given by
`weightedDivisorConv χ k` and `weightedMobiusDeconv χ k`. -/
@[expose]
def weightedDivisorLinearEquiv (χ : ℕ →* R) (k : ℕ) :
    LinearMap.ker (LinearMap.proj (0 : ℕ) : (ℕ → M) →ₗ[R] M) ≃ₗ[R]
      LinearMap.ker (LinearMap.proj (0 : ℕ) : (ℕ → M) →ₗ[R] M) :=
  divisorCycleLinearEquiv (charPowWeight χ k)

/-- **Power Weight-Shift Conjugation for `weightedDivisorConv`**: multiplying `a(n)` by `n^j`
(`j ≤ k`) shifts the convolution weight `k ↦ k - j` up to an overall factor `m^j`. -/
theorem weightedDivisorConv_mul_pow_shift (χ : ℕ →* R) {j k : ℕ} (hjk : j ≤ k) (a : ℕ → M)
    (m : ℕ) :
    weightedDivisorConv χ k (fun n ↦ ((n : R) ^ j) • a n) m =
      ((m : R) ^ j) • weightedDivisorConv χ (k - j) a m := by
  rw [weightedDivisorConv_eq_sum, weightedDivisorConv_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hmul : ((d : R) * ((m / d : ℕ) : R)) = (m : R) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd_dvd]
  rw [smul_smul, smul_smul]
  congr 1
  calc χ d * (d : R) ^ k * ((m / d : ℕ) : R) ^ j
      = χ d * ((d : R) ^ (k - j) * (d : R) ^ j) * ((m / d : ℕ) : R) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjk]
    _ = ((d : R) * ((m / d : ℕ) : R)) ^ j * (χ d * (d : R) ^ (k - j)) := by
          rw [mul_pow]; ring
    _ = (m : R) ^ j * (χ d * (d : R) ^ (k - j)) := by rw [hmul]

/-- **Power Weight-Shift Conjugation for `weightedMobiusDeconv`**: multiplying `b(n)` by `n^j`
(`j ≤ k`) shifts the deconvolution weight `k ↦ k - j` up to an overall factor `m^j`. -/
theorem weightedMobiusDeconv_mul_pow_shift (χ : ℕ →* R) {j k : ℕ} (hjk : j ≤ k) (b : ℕ → M)
    (m : ℕ) :
    weightedMobiusDeconv χ k (fun n ↦ ((n : R) ^ j) • b n) m =
      ((m : R) ^ j) • weightedMobiusDeconv χ (k - j) b m := by
  rw [weightedMobiusDeconv_eq_sum, weightedMobiusDeconv_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hmul : ((d : R) * ((m / d : ℕ) : R)) = (m : R) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd_dvd]
  rw [smul_smul, smul_smul]
  congr 1
  calc (μ d : R) * (χ d * (d : R) ^ k) * ((m / d : ℕ) : R) ^ j
      = (μ d : R) * (χ d * ((d : R) ^ (k - j) * (d : R) ^ j)) * ((m / d : ℕ) : R) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjk]
    _ = ((d : R) * ((m / d : ℕ) : R)) ^ j * ((μ d : R) * (χ d * (d : R) ^ (k - j))) := by
          rw [mul_pow]; ring
    _ = (m : R) ^ j * ((μ d : R) * (χ d * (d : R) ^ (k - j))) := by rw [hmul]

end WeightedConvolution

/-! ### Section 2: Prime-Power (`p^r` ↔ `p^{r-1}`) Local Whittaker Recursion & Deconvolution -/

section PrimePowerWhittaker

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Prime-power expansion of `weightedDivisorConv χ k a (p ^ r)`. -/
theorem weightedDivisorConv_prime_pow (χ : ℕ →* R) (k : ℕ) (a : ℕ → M) {p : ℕ} (hp : p.Prime)
    (r : ℕ) :
    weightedDivisorConv χ k a (p ^ r) =
      ∑ j ∈ Finset.range (r + 1), ((χ p * (p : R) ^ k) ^ j) • a (p ^ (r - j)) := by
  rw [weightedDivisorConv_eq_sum, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.pow_div hle hp.pos, map_pow, Nat.cast_pow, ← pow_mul, mul_comm j k, pow_mul, ← mul_pow]

/-- Prime evaluation `weightedDivisorConv χ k a p = a p + (χ p * p^k) • a 1`. -/
theorem weightedDivisorConv_prime (χ : ℕ →* R) (k : ℕ) (a : ℕ → M) {p : ℕ} (hp : p.Prime) :
    weightedDivisorConv χ k a p = a p + (χ p * (p : R) ^ k) • a 1 := by
  have h := weightedDivisorConv_prime_pow χ k a hp 1
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, one_smul] at h
  exact h

/-- **Exact Forward Prime-Power Whittaker Recursion (`p^{r+1}` ↔ `p^r`)**:
`weightedDivisorConv χ k a (p^(r+1)) = a(p^(r+1)) + (χ p * p^k) • weightedDivisorConv χ k a (p^r)`.
-/
theorem weightedDivisorConv_prime_pow_succ (χ : ℕ →* R) (k : ℕ) (a : ℕ → M) {p : ℕ} (hp : p.Prime)
    (r : ℕ) :
    weightedDivisorConv χ k a (p ^ (r + 1)) =
      a (p ^ (r + 1)) + (χ p * (p : R) ^ k) • weightedDivisorConv χ k a (p ^ r) := by
  rw [weightedDivisorConv_prime_pow χ k a hp (r + 1),
    weightedDivisorConv_prime_pow χ k a hp r, Finset.sum_range_succ', Finset.smul_sum, add_comm]
  simp only [pow_zero, one_smul, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.succ_sub_succ, pow_succ', smul_smul]

/-- **Exact Prime Möbius Collapse**:
`weightedMobiusDeconv χ k b p = b p - (χ p * p^k) • b 1`. -/
theorem weightedMobiusDeconv_prime (χ : ℕ →* R) (k : ℕ) (b : ℕ → M) {p : ℕ} (hp : p.Prime) :
    weightedMobiusDeconv χ k b p = b p - (χ p * (p : R) ^ k) • b 1 := by
  rw [weightedMobiusDeconv_eq_sum]
  have hdiv : p.divisors = {1, p} := hp.divisors
  rw [hdiv, Finset.sum_pair hp.ne_one.symm]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, map_one, Nat.cast_one, one_pow,
    mul_one, one_smul, Nat.div_one, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg,
    Nat.div_self hp.pos, neg_mul, one_mul, neg_smul, sub_eq_add_neg]

/-- **Exact Two-Term Prime-Power Local Whittaker Deconvolution (`p^{r+1}` ↔ `p^r`)**:
for every prime `p` and `r : ℕ`, all higher Möbius terms (`j ≥ 2`) vanish identically, giving
`weightedMobiusDeconv χ k b (p^(r+1)) = b(p^(r+1)) - (χ p * p^k) • b(p^r)`. -/
theorem weightedMobiusDeconv_prime_pow_succ (χ : ℕ →* R) (k : ℕ) (b : ℕ → M) {p : ℕ} (hp : p.Prime)
    (r : ℕ) :
    weightedMobiusDeconv χ k b (p ^ (r + 1)) =
      b (p ^ (r + 1)) - (χ p * (p : R) ^ k) • b (p ^ r) := by
  rw [weightedMobiusDeconv_eq_sum, Nat.sum_divisors_prime_pow hp]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have htail :
      ∑ x ∈ Finset.range r,
        ((μ (p ^ (x + 1 + 1)) : R) * (χ (p ^ (x + 1 + 1)) * ((p ^ (x + 1 + 1) : ℕ) : R) ^ k)) •
          b (p ^ (r + 1) / p ^ (x + 1 + 1)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hmu : μ (p ^ (x + 2)) = 0 :=
      ArithmeticFunction.moebius_apply_prime_pow hp (by omega)
    have hx2 : x + 1 + 1 = x + 2 := rfl
    rw [hx2, hmu, Int.cast_zero, zero_mul, zero_smul]
  rw [htail, zero_add]
  have hdiv1 : p ^ (r + 1) / p = p ^ r := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  simp only [zero_add, pow_zero, pow_one, hdiv1, ArithmeticFunction.moebius_apply_one, Int.cast_one,
    map_one, Nat.cast_one, one_pow, mul_one, one_smul, Nat.div_one,
    ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, neg_mul, one_mul, neg_smul]
  rw [add_comm, sub_eq_add_neg]

/-- **Prime-Power Recursion Equivalence**: a sequence `b` matches `weightedDivisorConv χ k a` on
all prime powers `p^r` if and only if `b 1 = a 1` and
`b(p^(r+1)) - (χ p * p^k) • b(p^r) = a(p^(r+1))` for every `r : ℕ`. -/
theorem eq_weightedDivisorConv_prime_pow_iff_recursion (χ : ℕ →* R) (k : ℕ) (b a : ℕ → M) {p : ℕ}
    (hp : p.Prime) :
    (∀ r : ℕ, b (p ^ r) = weightedDivisorConv χ k a (p ^ r)) ↔
      b 1 = a 1 ∧ ∀ r : ℕ, b (p ^ (r + 1)) - (χ p * (p : R) ^ k) • b (p ^ r) = a (p ^ (r + 1)) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun r ↦ ?_⟩
    rw [h (r + 1), h r, weightedDivisorConv_prime_pow_succ χ k a hp r, add_sub_cancel_right]
  · rintro ⟨h0, hstep⟩ r
    induction r with
    | zero => simpa using h0
    | succ r ih =>
      rw [weightedDivisorConv_prime_pow_succ χ k a hp r, ← ih, ← hstep r, sub_add_cancel]

private lemma sum_divisors_mul_coprime {α : Type*} [AddCommMonoid α] {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hcop : Nat.Coprime m n) (f : ℕ → α) :
    ∑ d ∈ (m * n).divisors, f d = ∑ x ∈ m.divisors ×ˢ n.divisors, f (x.1 * x.2) := by
  symm
  refine Finset.sum_nbij (fun x ↦ x.1 * x.2) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨d₁, d₂⟩ hx
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hx
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hd₁)
      (Nat.dvd_of_mem_divisors hd₂), mul_ne_zero hm hn⟩
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    dsimp only at heq
    obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp h₁
    obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp h₂
    have ha₁_dvd := Nat.dvd_of_mem_divisors ha₁
    have hb₁_dvd := Nat.dvd_of_mem_divisors hb₁
    have ha₂_dvd := Nat.dvd_of_mem_divisors ha₂
    have hb₂_dvd := Nat.dvd_of_mem_divisors hb₂
    have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
      ((hcop.coprime_dvd_left ha₁_dvd |>.coprime_dvd_right hb₂_dvd).dvd_of_dvd_mul_right
        ⟨b₁, heq.symm⟩)
      ((hcop.coprime_dvd_left ha₂_dvd |>.coprime_dvd_right hb₁_dvd).dvd_of_dvd_mul_right
        ⟨b₂, heq⟩)
    subst ha_eq
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors ha₁) heq)
  · intro d hd
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp (Finset.mem_coe.mp hd)
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd_dvd
    exact ⟨(d₁, d₂), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd₁, hm⟩, Nat.mem_divisors.mpr ⟨hd₂, hn⟩⟩), rfl⟩

/-- **Coprime Away-From-`p` Prime-Power Convolution Decomposition**: for `p.Prime`, `q ≠ 0`, and
`¬ p ∣ q`, `weightedDivisorConv χ k a (p^r * q)` splits as a double sum over `(p^r).divisors` and
`q.divisors`. -/
theorem weightedDivisorConv_prime_pow_mul_coprime (χ : ℕ →* R) (k : ℕ) (a : ℕ → M) {p q : ℕ}
    (hp : p.Prime) (hq : q ≠ 0) (hpq : ¬ p ∣ q) (r : ℕ) :
    weightedDivisorConv χ k a (p ^ r * q) =
      ∑ j ∈ Finset.range (r + 1),
        ((χ p * (p : R) ^ k) ^ j) •
          weightedDivisorConv χ k (fun t ↦ a (p ^ (r - j) * t)) q := by
  have hcop : Nat.Coprime (p ^ r) q := (hp.coprime_iff_not_dvd.mpr hpq).pow_left r
  rw [weightedDivisorConv_eq_sum, sum_divisors_mul_coprime (pow_ne_zero r hp.ne_zero) hq hcop,
    Finset.sum_product, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [weightedDivisorConv_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hdiv : p ^ r * q / (p ^ j * d) = p ^ (r - j) * (q / d) := by
    rw [Nat.mul_div_mul_comm (Nat.pow_dvd_pow p hle) hd_dvd, Nat.pow_div hle hp.pos]
  dsimp only
  rw [hdiv, smul_smul, map_mul, Nat.cast_mul, mul_pow, map_pow, Nat.cast_pow, ← pow_mul,
    mul_comm j k, pow_mul, mul_pow]
  congr 1
  ring

/-- **Away-From-`p` Forward Prime-Power Recursion**: for `p.Prime`, `q ≠ 0`, and `¬ p ∣ q`,
`weightedDivisorConv χ k a (p^(r+1) * q)` satisfies the exact one-step recursion in `r`. -/
theorem weightedDivisorConv_prime_pow_succ_mul_coprime (χ : ℕ →* R) (k : ℕ) (a : ℕ → M) {p q : ℕ}
    (hp : p.Prime) (hq : q ≠ 0) (hpq : ¬ p ∣ q) (r : ℕ) :
    weightedDivisorConv χ k a (p ^ (r + 1) * q) =
      weightedDivisorConv χ k (fun t ↦ a (p ^ (r + 1) * t)) q +
        (χ p * (p : R) ^ k) • weightedDivisorConv χ k a (p ^ r * q) := by
  rw [weightedDivisorConv_prime_pow_mul_coprime χ k a hp hq hpq (r + 1),
    weightedDivisorConv_prime_pow_mul_coprime χ k a hp hq hpq r, Finset.sum_range_succ',
    Finset.smul_sum, add_comm]
  simp only [pow_zero, one_smul, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.succ_sub_succ, pow_succ', smul_smul]

/-- **Away-From-`p` Two-Term Prime-Power Deconvolution**: for `p.Prime`, `q ≠ 0`, and `¬ p ∣ q`,
`weightedMobiusDeconv χ k b (p^(r+1) * q)` reduces to a two-term `p`-difference of away-from-`p`
deconvolutions. -/
theorem weightedMobiusDeconv_prime_pow_succ_mul_coprime (χ : ℕ →* R) (k : ℕ) (b : ℕ → M) {p q : ℕ}
    (hp : p.Prime) (hq : q ≠ 0) (hpq : ¬ p ∣ q) (r : ℕ) :
    weightedMobiusDeconv χ k b (p ^ (r + 1) * q) =
      weightedMobiusDeconv χ k (fun t ↦ b (p ^ (r + 1) * t)) q -
        (χ p * (p : R) ^ k) • weightedMobiusDeconv χ k (fun t ↦ b (p ^ r * t)) q := by
  have hcop : Nat.Coprime (p ^ (r + 1)) q := (hp.coprime_iff_not_dvd.mpr hpq).pow_left (r + 1)
  rw [weightedMobiusDeconv_eq_sum, sum_divisors_mul_coprime (pow_ne_zero _ hp.ne_zero) hq hcop,
    Finset.sum_product, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have htail :
      ∑ x ∈ Finset.range r, ∑ d ∈ q.divisors,
        ((μ (p ^ (x + 1 + 1) * d) : R) *
          (χ (p ^ (x + 1 + 1) * d) * ((p ^ (x + 1 + 1) * d : ℕ) : R) ^ k)) •
          b (p ^ (r + 1) * q / (p ^ (x + 1 + 1) * d)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun d hd ↦ ?_
    have hcop_d : Nat.Coprime (p ^ (x + 2)) d :=
      (hp.coprime_iff_not_dvd.mpr fun h ↦ hpq (dvd_trans h (Nat.dvd_of_mem_divisors hd))).pow_left _
    have hmu : μ (p ^ (x + 2) * d) = 0 := by
      have hmu_p : μ (p ^ (x + 2)) = 0 :=
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega)
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d, hmu_p, zero_mul]
    have hx2 : x + 1 + 1 = x + 2 := rfl
    rw [hx2, hmu, Int.cast_zero, zero_mul, zero_smul]
  rw [htail, zero_add]
  have hterm0 :
      ∑ d ∈ q.divisors, ((μ (p ^ 0 * d) : R) * (χ (p ^ 0 * d) * ((p ^ 0 * d : ℕ) : R) ^ k)) •
        b (p ^ (r + 1) * q / (p ^ 0 * d)) =
      weightedMobiusDeconv χ k (fun t ↦ b (p ^ (r + 1) * t)) q := by
    rw [weightedMobiusDeconv_eq_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdiv : p ^ (r + 1) * q / d = p ^ (r + 1) * (q / d) :=
      Nat.mul_div_assoc _ (Nat.dvd_of_mem_divisors hd)
    simp only [pow_zero, one_mul, hdiv]
  have hterm1 :
      ∑ d ∈ q.divisors, ((μ (p ^ 1 * d) : R) * (χ (p ^ 1 * d) * ((p ^ 1 * d : ℕ) : R) ^ k)) •
        b (p ^ (r + 1) * q / (p ^ 1 * d)) =
      -((χ p * (p : R) ^ k) • weightedMobiusDeconv χ k (fun t ↦ b (p ^ r * t)) q) := by
    rw [weightedMobiusDeconv_eq_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hcop_pd : Nat.Coprime p d :=
      hp.coprime_iff_not_dvd.mpr fun h ↦ hpq (dvd_trans h hd_dvd)
    have hmu : μ (p * d) = -μ d := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pd,
        ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]
    have hdiv : p ^ (r + 1) * q / (p * d) = p ^ r * (q / d) := by
      rw [Nat.mul_div_mul_comm (dvd_pow_self p (Nat.succ_ne_zero r)) hd_dvd,
        show p ^ (r + 1) / p = p ^ r by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]]
    simp only [pow_one, hmu, hdiv, Int.cast_neg, map_mul, Nat.cast_mul, mul_pow, smul_smul,
      ← neg_smul]
    congr 1
    ring
  rw [hterm0, hterm1, add_comm, sub_eq_add_neg]

end PrimePowerWhittaker

/-! ### Section 3: Coprime Multiplicativity, Euler Products, Leibniz & Additive Collapse -/

section MultiplicativeAndLeibniz

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Coprime Multiplicative Splitting for `weightedDivisorConv`**: if `a : ℕ → R` is
multiplicative on coprime pairs, then `weightedDivisorConv χ k a (m * n)` splits multiplicatively
for every coprime pair `m, n`. -/
theorem weightedDivisorConv_mul_coprime (χ : ℕ →* R) (k : ℕ) {a : ℕ → R}
    (ha : ∀ ⦃u v : ℕ⦄, Nat.Coprime u v → a (u * v) = a u * a v)
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    weightedDivisorConv χ k a (m * n) =
      weightedDivisorConv χ k a m * weightedDivisorConv χ k a n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [weightedDivisorConv_eq_sum, weightedDivisorConv_eq_sum, weightedDivisorConv_eq_sum,
    sum_divisors_mul_coprime hm hn hcop, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  have hd₁_dvd : d₁ ∣ m := Nat.dvd_of_mem_divisors hd₁
  have hd₂_dvd : d₂ ∣ n := Nat.dvd_of_mem_divisors hd₂
  have hdiv : m * n / (d₁ * d₂) = (m / d₁) * (n / d₂) := Nat.mul_div_mul_comm hd₁_dvd hd₂_dvd
  have hcop_q : Nat.Coprime (m / d₁) (n / d₂) :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁_dvd)).coprime_dvd_right
      (Nat.div_dvd_of_dvd hd₂_dvd)
  rw [hdiv, ha hcop_q, map_mul, Nat.cast_mul, mul_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- **Coprime Multiplicative Splitting for `weightedMobiusDeconv`**: if `b : ℕ → R` is
multiplicative on coprime pairs, then `weightedMobiusDeconv χ k b (m * n)` splits multiplicatively
for every coprime pair `m, n`. -/
theorem weightedMobiusDeconv_mul_coprime (χ : ℕ →* R) (k : ℕ) {b : ℕ → R}
    (hb : ∀ ⦃u v : ℕ⦄, Nat.Coprime u v → b (u * v) = b u * b v)
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    weightedMobiusDeconv χ k b (m * n) =
      weightedMobiusDeconv χ k b m * weightedMobiusDeconv χ k b n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [weightedMobiusDeconv_eq_sum, weightedMobiusDeconv_eq_sum, weightedMobiusDeconv_eq_sum,
    sum_divisors_mul_coprime hm hn hcop, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  have hd₁_dvd : d₁ ∣ m := Nat.dvd_of_mem_divisors hd₁
  have hd₂_dvd : d₂ ∣ n := Nat.dvd_of_mem_divisors hd₂
  have hcop_d : Nat.Coprime d₁ d₂ :=
    (hcop.coprime_dvd_left hd₁_dvd).coprime_dvd_right hd₂_dvd
  have hdiv : m * n / (d₁ * d₂) = (m / d₁) * (n / d₂) := Nat.mul_div_mul_comm hd₁_dvd hd₂_dvd
  have hcop_q : Nat.Coprime (m / d₁) (n / d₂) :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁_dvd)).coprime_dvd_right
      (Nat.div_dvd_of_dvd hd₂_dvd)
  rw [hdiv, hb hcop_q, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d,
    Int.cast_mul, map_mul, Nat.cast_mul, mul_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private lemma mult_eq_prod_primeFactors {f : ℕ → R} (hf1 : f 1 = 1)
    (hfm : ∀ ⦃u v : ℕ⦄, Nat.Coprime u v → f (u * v) = f u * f v) {m : ℕ} (hm : m ≠ 0) :
    f m = ∏ p ∈ m.primeFactors, f (p ^ m.factorization p) := by
  have hfac : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm
  conv_lhs => rw [← hfac]
  have hgen : ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, p.Prime) →
      f (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, f (p ^ e p) := by
    intro S e hS
    induction S using Finset.induction_on with
    | empty => simpa using hf1
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      have hp : p.Prime := hS p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
        refine Nat.Coprime.prod_right fun q hq ↦ ?_
        have hqp : q.Prime := hS q (Finset.mem_insert_of_mem hq)
        have hne : p ≠ q := fun h ↦ hps (h ▸ hq)
        exact ((Nat.coprime_primes hp hqp).mpr hne).pow (e p) (e q)
      rw [hfm hcop, ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)]
  exact hgen m.primeFactors m.factorization fun p hp ↦ (Nat.mem_primeFactors.mp hp).1

/-- **Euler Product Factorization of `weightedDivisorConv`**: for any coprime-multiplicative
`a : ℕ → R` with `a 1 = 1`, `weightedDivisorConv χ k a m` factors over `m.primeFactors`. -/
theorem weightedDivisorConv_eq_prod_primeFactors (χ : ℕ →* R) (k : ℕ) {a : ℕ → R} (ha1 : a 1 = 1)
    (ha : ∀ ⦃u v : ℕ⦄, Nat.Coprime u v → a (u * v) = a u * a v) {m : ℕ} (hm : m ≠ 0) :
    weightedDivisorConv χ k a m =
      ∏ p ∈ m.primeFactors, weightedDivisorConv χ k a (p ^ m.factorization p) :=
  mult_eq_prod_primeFactors (by simp [ha1]) (fun _ _ h ↦ weightedDivisorConv_mul_coprime χ k ha h)
    hm

/-- **Euler Product Factorization of `weightedMobiusDeconv`**: for any coprime-multiplicative
`b : ℕ → R` with `b 1 = 1`, `weightedMobiusDeconv χ k b m` factors into explicit two-term
prime-power local Whittaker factors `b(p^e) - χ(p) p^k b(p^{e-1})`. -/
theorem weightedMobiusDeconv_eq_prod_primeFactors (χ : ℕ →* R) (k : ℕ) {b : ℕ → R} (hb1 : b 1 = 1)
    (hb : ∀ ⦃u v : ℕ⦄, Nat.Coprime u v → b (u * v) = b u * b v) {m : ℕ} (hm : m ≠ 0) :
    weightedMobiusDeconv χ k b m =
      ∏ p ∈ m.primeFactors,
        (b (p ^ m.factorization p) - (χ p * (p : R) ^ k) * b (p ^ (m.factorization p - 1))) := by
  rw [mult_eq_prod_primeFactors (by simp [hb1])
    (fun _ _ h ↦ weightedMobiusDeconv_mul_coprime χ k hb h) hm]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have he : 1 ≤ m.factorization p := by
    have hsupp : p ∈ m.factorization.support := by rwa [Nat.support_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
  have hpred : m.factorization p - 1 + 1 = m.factorization p := Nat.sub_add_cancel he
  conv_lhs => rw [← hpred]
  rw [weightedMobiusDeconv_prime_pow_succ χ k b hprime (m.factorization p - 1), hpred, smul_eq_mul]

/-- **Coprime Logarithmic-Derivative Leibniz Preservation (`weightedDivisorConv`)**:
if `G : ℕ → M` obeys the Leibniz rule `G(u * v) = F(u) • G(v) + F(v) • G(u)` on coprime pairs
relative to `F : ℕ → R`, then `weightedDivisorConv χ k G` obeys the same Leibniz rule relative to
`weightedDivisorConv χ k F`. -/
theorem weightedDivisorConv_leibniz_mul_coprime (χ : ℕ →* R) (k : ℕ) {F : ℕ → R} {G : ℕ → M}
    (hG : ∀ ⦃u v : ℕ⦄, Nat.Coprime u v → G (u * v) = F u • G v + F v • G u)
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    weightedDivisorConv χ k G (m * n) =
      weightedDivisorConv χ k F m • weightedDivisorConv χ k G n +
        weightedDivisorConv χ k F n • weightedDivisorConv χ k G m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [weightedDivisorConv_eq_sum, weightedDivisorConv_eq_sum, weightedDivisorConv_eq_sum,
    weightedDivisorConv_eq_sum, weightedDivisorConv_eq_sum,
    sum_divisors_mul_coprime hm hn hcop, Finset.sum_product]
  have hstep :
      ∑ d₁ ∈ m.divisors, ∑ d₂ ∈ n.divisors,
        (χ (d₁ * d₂) * ((d₁ * d₂ : ℕ) : R) ^ k) • G (m * n / (d₁ * d₂)) =
      ∑ d₁ ∈ m.divisors, ∑ d₂ ∈ n.divisors,
        (((χ d₁ * (d₁ : R) ^ k) * F (m / d₁)) • ((χ d₂ * (d₂ : R) ^ k) • G (n / d₂)) +
          ((χ d₂ * (d₂ : R) ^ k) * F (n / d₂)) • ((χ d₁ * (d₁ : R) ^ k) • G (m / d₁))) := by
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
    have hd₁_dvd : d₁ ∣ m := Nat.dvd_of_mem_divisors hd₁
    have hd₂_dvd : d₂ ∣ n := Nat.dvd_of_mem_divisors hd₂
    have hdiv : m * n / (d₁ * d₂) = (m / d₁) * (n / d₂) := Nat.mul_div_mul_comm hd₁_dvd hd₂_dvd
    have hcop_q : Nat.Coprime (m / d₁) (n / d₂) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁_dvd)).coprime_dvd_right
        (Nat.div_dvd_of_dvd hd₂_dvd)
    rw [hdiv, hG hcop_q, smul_add, map_mul, Nat.cast_mul, mul_pow, smul_smul, smul_smul,
      smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  rw [hstep]
  simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, smul_eq_mul]

/-- **Coprime Logarithmic-Derivative Leibniz Preservation (`weightedMobiusDeconv`)**:
if `F : ℕ → R` is coprime-multiplicative and `G : ℕ → M` obeys the Leibniz rule relative to `F`,
then `weightedMobiusDeconv χ k G` obeys the Leibniz rule relative to `weightedMobiusDeconv χ k F`.
-/
theorem weightedMobiusDeconv_leibniz_mul_coprime (χ : ℕ →* R) (k : ℕ) {F : ℕ → R} {G : ℕ → M}
    (hG : ∀ ⦃u v : ℕ⦄, Nat.Coprime u v → G (u * v) = F u • G v + F v • G u)
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    weightedMobiusDeconv χ k G (m * n) =
      weightedMobiusDeconv χ k F m • weightedMobiusDeconv χ k G n +
        weightedMobiusDeconv χ k F n • weightedMobiusDeconv χ k G m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [weightedMobiusDeconv_eq_sum, weightedMobiusDeconv_eq_sum, weightedMobiusDeconv_eq_sum,
    weightedMobiusDeconv_eq_sum, weightedMobiusDeconv_eq_sum,
    sum_divisors_mul_coprime hm hn hcop, Finset.sum_product]
  have hstep :
      ∑ d₁ ∈ m.divisors, ∑ d₂ ∈ n.divisors,
        ((μ (d₁ * d₂) : R) * (χ (d₁ * d₂) * ((d₁ * d₂ : ℕ) : R) ^ k)) • G (m * n / (d₁ * d₂)) =
      ∑ d₁ ∈ m.divisors, ∑ d₂ ∈ n.divisors,
        ((((μ d₁ : R) * (χ d₁ * (d₁ : R) ^ k)) * F (m / d₁)) •
            (((μ d₂ : R) * (χ d₂ * (d₂ : R) ^ k)) • G (n / d₂)) +
          (((μ d₂ : R) * (χ d₂ * (d₂ : R) ^ k)) * F (n / d₂)) •
            (((μ d₁ : R) * (χ d₁ * (d₁ : R) ^ k)) • G (m / d₁))) := by
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
    have hd₁_dvd : d₁ ∣ m := Nat.dvd_of_mem_divisors hd₁
    have hd₂_dvd : d₂ ∣ n := Nat.dvd_of_mem_divisors hd₂
    have hcop_d : Nat.Coprime d₁ d₂ :=
      (hcop.coprime_dvd_left hd₁_dvd).coprime_dvd_right hd₂_dvd
    have hdiv : m * n / (d₁ * d₂) = (m / d₁) * (n / d₂) := Nat.mul_div_mul_comm hd₁_dvd hd₂_dvd
    have hcop_q : Nat.Coprime (m / d₁) (n / d₂) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁_dvd)).coprime_dvd_right
        (Nat.div_dvd_of_dvd hd₂_dvd)
    rw [hdiv, hG hcop_q, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d,
      Int.cast_mul, map_mul, Nat.cast_mul, mul_pow, smul_add, smul_smul, smul_smul, smul_smul,
      smul_smul]
    congr 1 <;> congr 1 <;> ring
  rw [hstep]
  simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, smul_eq_mul]

/-- **Global-to-Local Prime-Sum Decomposition for Leibniz Derivatives**:
for any coprime-multiplicative `F : ℕ → R` (`F 1 = 1`) and Leibniz derivative `G : ℕ → M`
(`G 1 = 0`), `G m` decomposes as a sum over `p ∈ m.primeFactors` weighted by the away-from-`p`
Euler product of `F`. -/
theorem leibniz_eq_sum_primeFactors {F : ℕ → R} {G : ℕ → M} (hF1 : F 1 = 1) (hG1 : G 1 = 0)
    (hF : ∀ ⦃u v : ℕ⦄, Nat.Coprime u v → F (u * v) = F u * F v)
    (hG : ∀ ⦃u v : ℕ⦄, Nat.Coprime u v → G (u * v) = F u • G v + F v • G u)
    {m : ℕ} (hm : m ≠ 0) :
    G m = ∑ p ∈ m.primeFactors,
      (∏ q ∈ m.primeFactors.erase p, F (q ^ m.factorization q)) • G (p ^ m.factorization p) := by
  have hfac : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm
  conv_lhs => rw [← hfac]
  have hgen : ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, p.Prime) →
      G (∏ p ∈ S, p ^ e p) =
        ∑ p ∈ S, (∏ q ∈ S.erase p, F (q ^ e q)) • G (p ^ e p) := by
    intro S e hS
    induction S using Finset.induction_on with
    | empty => simpa using hG1
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps, Finset.sum_insert hps]
      have hp : p.Prime := hS p (Finset.mem_insert_self p s)
      have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
        refine Nat.Coprime.prod_right fun q hq ↦ ?_
        have hne : p ≠ q := fun h ↦ hps (h ▸ hq)
        exact ((Nat.coprime_primes hp (hs_prime q hq)).mpr hne).pow (e p) (e q)
      have hFprod : F (∏ q ∈ s, q ^ e q) = ∏ q ∈ s, F (q ^ e q) := by
        clear hcop ih hps hS hp
        induction s using Finset.induction_on with
        | empty => simpa using hF1
        | @insert q t hqt ihq =>
          rw [Finset.prod_insert hqt, Finset.prod_insert hqt]
          have hq_pr : q.Prime := hs_prime q (Finset.mem_insert_self q t)
          have ht_pr : ∀ r ∈ t, r.Prime := fun r hr ↦ hs_prime r (Finset.mem_insert_of_mem hr)
          have hcq : Nat.Coprime (q ^ e q) (∏ r ∈ t, r ^ e r) := by
            refine Nat.Coprime.prod_right fun r hr ↦ ?_
            exact ((Nat.coprime_primes hq_pr (ht_pr r hr)).mpr fun h ↦ hqt (h ▸ hr)).pow _ _
          rw [hF hcq, ihq ht_pr]
      rw [hG hcop, ih hs_prime, hFprod, Finset.smul_sum, Finset.erase_insert hps, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne : q ≠ p := fun h ↦ hps (h ▸ hq)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [hps]), smul_smul]
  exact hgen m.primeFactors m.factorization fun p hp ↦ (Nat.mem_primeFactors.mp hp).1

/-- **Normalized Logarithmic-Derivative Additive Decomposition**: over a field `K`, if
`F(p^e) ≠ 0` at every prime factor of `m ≠ 0`, then `(F m)⁻¹ • G m` equals the pure additive sum
`∑_{p ∣ m} (F(p^{v_p(m)}))⁻¹ • G(p^{v_p(m)})`. -/
theorem leibniz_inv_smul_eq_sum_primeFactors {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {F : ℕ → K} {G : ℕ → W} (hF1 : F 1 = 1) (hG1 : G 1 = 0)
    (hF : ∀ ⦃u v : ℕ⦄, Nat.Coprime u v → F (u * v) = F u * F v)
    (hG : ∀ ⦃u v : ℕ⦄, Nat.Coprime u v → G (u * v) = F u • G v + F v • G u)
    {m : ℕ} (hm : m ≠ 0) (hFne : ∀ p ∈ m.primeFactors, F (p ^ m.factorization p) ≠ 0) :
    (F m)⁻¹ • G m =
      ∑ p ∈ m.primeFactors, (F (p ^ m.factorization p))⁻¹ • G (p ^ m.factorization p) := by
  rw [leibniz_eq_sum_primeFactors hF1 hG1 hF hG hm, mult_eq_prod_primeFactors hF1 hF hm,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [smul_smul]
  congr 1
  have hprod_ne : (∏ q ∈ m.primeFactors.erase p, F (q ^ m.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq ↦ hFne q (Finset.mem_of_mem_erase hq)
  rw [← Finset.mul_prod_erase m.primeFactors (fun q ↦ F (q ^ m.factorization q)) hp, mul_inv,
    mul_assoc, inv_mul_cancel₀ hprod_ne, mul_one]

/-- **Additive Collapse of Unweighted Möbius Deconvolution on Non-Prime-Powers**:
for any coprime-additive function `f : ℕ → M` (`f 1 = 0`, `f (u * v) = f u + f v` for coprime
`u, v`), `weightedMobiusDeconv (1 : ℕ →* R) 0 f m` vanishes whenever `m` is NOT a prime power
(`¬ IsPrimePow m`). -/
theorem mobiusDeconv_additive_eq_zero_of_not_isPrimePow {f : ℕ → M} (hf1 : f 1 = 0)
    (hadd : ∀ ⦃u v : ℕ⦄, Nat.Coprime u v → f (u * v) = f u + f v) {m : ℕ} (hm : ¬ IsPrimePow m) :
    weightedMobiusDeconv (1 : ℕ →* R) 0 f m = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne m 1 with rfl | hm1
  · simp [hf1]
  have hcard : 2 ≤ m.primeFactors.card := by
    by_contra hlt
    have hle : m.primeFactors.card ≤ 1 := by omega
    have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hcard1 : m.primeFactors.card = 1 := le_antisymm hle (Finset.card_pos.mpr hne)
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ m.primeFactors := hp_eq.symm ▸ Finset.mem_singleton_self p
    have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hk : 0 < m.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hfac : p ^ m.factorization p = m := by
      have h1 := Nat.prod_factorization_pow_eq_self hm0
      simpa [Finsupp.prod, Nat.support_factorization, hp_eq] using h1
    exact hm ⟨p, m.factorization p, hp.prime, hk, hfac⟩
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  set a : ℕ := p ^ m.factorization p
  set b : ℕ := m / a
  have ha_dvd : a ∣ m := Nat.ordProj_dvd m p
  have hab : a * b = m := Nat.mul_div_cancel' ha_dvd
  have ha_gt1 : 1 < a := by
    have hk : 0 < m.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    exact one_lt_pow₀ hp.one_lt hk.ne'
  have hb_ne0 : b ≠ 0 := by
    intro hb0; rw [hb0, mul_zero] at hab; exact hm0 hab.symm
  have hcop : Nat.Coprime a b := by
    have hp_ndvd_b : ¬ p ∣ b := by
      intro hpb
      have hfac := Nat.factorization_mul (by omega : a ≠ 0) hb_ne0
      rw [hab] at hfac
      have hp_a : a.factorization p = m.factorization p := by
        simp [a, hp.factorization_pow]
      have hp_b : 0 < b.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpb, hb_ne0⟩))
      have := congrFun (congrArg DFunLike.coe hfac) p
      simp only [Finsupp.add_apply, hp_a] at this
      omega
    exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_b).pow_left _
  have hb_gt1 : 1 < b := by
    by_contra hle
    have hb1 : b = 1 := Nat.le_antisymm (not_lt.mp hle) (Nat.pos_of_ne_zero hb_ne0)
    rw [hb1, mul_one] at hab
    have hpf : m.primeFactors = {p} := by
      rw [← hab]
      have hk : m.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [Nat.primeFactors_pow p hk, hp.primeFactors]
    rw [hpf, Finset.card_singleton] at hcard
    omega
  have hleib := weightedMobiusDeconv_leibniz_mul_coprime (R := R) (1 : ℕ →* R) 0
    (F := fun _ ↦ (1 : R)) (G := f) (fun _ _ h ↦ by simpa [add_comm] using hadd h) hcop
  rw [hab] at hleib
  have hmu_zero : ∀ n : ℕ, 1 < n → weightedMobiusDeconv (1 : ℕ →* R) 0 (fun _ ↦ (1 : R)) n = 0 := by
    intro n hn
    rw [weightedMobiusDeconv_eq_sum]
    have h1 : ∑ d ∈ n.divisors, ((μ d : R) * ((1 : ℕ →* R) d * (d : R) ^ 0)) • (1 : R) =
        ((∑ d ∈ n.divisors, μ d : ℤ) : R) := by
      simp
    rw [h1]
    have hsum : ∑ d ∈ n.divisors, μ d = 0 := by
      have hmul := congrArg (fun g : ArithmeticFunction ℤ ↦ g n)
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun d q ↦ μ d * (ζ : ArithmeticFunction ℤ) q)] at hmul
      have hne1 : n ≠ 1 := by omega
      rw [ArithmeticFunction.one_apply_ne hne1] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hq : n / d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_mem_divisors hd)).ne'
      simp [ArithmeticFunction.zeta_apply, hq]
    rw [hsum, Int.cast_zero]
  rw [hleib, hmu_zero a ha_gt1, hmu_zero b hb_gt1, zero_smul, zero_smul, add_zero]

/-- **Prime-Power Jump Isolation for Coprime-Additive Functions**:
for any prime `p` and `r : ℕ`, `weightedMobiusDeconv 1 0 f (p^(r+1)) = f(p^(r+1)) - f(p^r)`. -/
theorem mobiusDeconv_additive_prime_pow_succ (f : ℕ → M) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    weightedMobiusDeconv (1 : ℕ →* R) 0 f (p ^ (r + 1)) = f (p ^ (r + 1)) - f (p ^ r) := by
  simpa using weightedMobiusDeconv_prime_pow_succ (1 : ℕ →* R) 0 f hp r

end MultiplicativeAndLeibniz

/-! ### Section 4: Local Whittaker Polynomials & Kudla–Rapoport Representation-Density Matching -/

section LocalWhittakerDensities

/-- Weight-`k` character-twisted divisor sum `σ_{k, χ}(m) = ∑_{d ∣ m} χ(d) d^k`. -/
@[expose]
def weightedDivisorSum {R : Type*} [CommRing R] (χ : ℕ →* R) (k m : ℕ) : R :=
  weightedDivisorConv χ k (fun _ ↦ (1 : R)) m

theorem weightedDivisorSum_eq_sum {R : Type*} [CommRing R] (χ : ℕ →* R) (k m : ℕ) :
    weightedDivisorSum χ k m = ∑ d ∈ m.divisors, χ d * (d : R) ^ k := by
  rw [weightedDivisorSum, weightedDivisorConv_eq_sum]
  simp only [smul_eq_mul, mul_one]

@[simp]
theorem weightedDivisorSum_zero {R : Type*} [CommRing R] (χ : ℕ →* R) (k : ℕ) :
    weightedDivisorSum χ k 0 = 0 :=
  weightedDivisorConv_zero χ k (fun _ ↦ (1 : R))

@[simp]
theorem weightedDivisorSum_one {R : Type*} [CommRing R] (χ : ℕ →* R) (k : ℕ) :
    weightedDivisorSum χ k 1 = 1 :=
  weightedDivisorConv_one χ k (fun _ ↦ (1 : R))

theorem weightedDivisorSum_prime_pow {R : Type*} [CommRing R] (χ : ℕ →* R) (k : ℕ) {p : ℕ}
    (hp : p.Prime) (r : ℕ) :
    weightedDivisorSum χ k (p ^ r) = ∑ j ∈ Finset.range (r + 1), (χ p * (p : R) ^ k) ^ j := by
  rw [weightedDivisorSum, weightedDivisorConv_prime_pow χ k _ hp r]
  simp only [smul_eq_mul, mul_one]

theorem weightedDivisorSum_prime_pow_succ {R : Type*} [CommRing R] (χ : ℕ →* R) (k : ℕ) {p : ℕ}
    (hp : p.Prime) (r : ℕ) :
    weightedDivisorSum χ k (p ^ (r + 1)) =
      1 + (χ p * (p : R) ^ k) * weightedDivisorSum χ k (p ^ r) := by
  simpa [weightedDivisorSum, smul_eq_mul] using
    weightedDivisorConv_prime_pow_succ χ k (fun _ ↦ (1 : R)) hp r

theorem weightedDivisorSum_mul_coprime {R : Type*} [CommRing R] (χ : ℕ →* R) (k : ℕ) {m n : ℕ}
    (hcop : Nat.Coprime m n) :
    weightedDivisorSum χ k (m * n) = weightedDivisorSum χ k m * weightedDivisorSum χ k n :=
  weightedDivisorConv_mul_coprime χ k (fun _ _ _ ↦ (mul_one 1).symm) hcop

/-- Exact Möbius collapse of `weightedDivisorSum`: `weightedMobiusDeconv χ k σ_{k, χ} m = δ_{m, 1}`
for `m > 0`. -/
theorem weightedMobiusDeconv_weightedDivisorSum {R : Type*} [CommRing R] (χ : ℕ →* R) (k : ℕ)
    {m : ℕ} (hm : 0 < m) :
    weightedMobiusDeconv χ k (weightedDivisorSum χ k) m = 1 :=
  weightedMobiusDeconv_weightedDivisorConv χ k (fun _ ↦ (1 : R)) hm

/-- Local Whittaker / Siegel–Eisenstein Euler-factor polynomial
`W_{χ, p, k, r}(X) = ∑_{j=0}^r (χ(p) p^k)^j X^j`. -/
@[expose]
def localWhittakerPoly {R : Type*} [CommSemiring R] (χ : ℕ →* R) (p k r : ℕ) : Polynomial R :=
  ∑ j ∈ Finset.range (r + 1), Polynomial.C ((χ p * (p : R) ^ k) ^ j) * Polynomial.X ^ j

@[simp]
theorem localWhittakerPoly_zero {R : Type*} [CommSemiring R] (χ : ℕ →* R) (p k : ℕ) :
    localWhittakerPoly χ p k 0 = 1 := by
  simp [localWhittakerPoly]

/-- Exact polynomial Whittaker recursion
`W_{χ, p, k, r+1}(X) = 1 + C (χ p * p^k) * X * W_{χ, p, k, r}(X)`. -/
theorem localWhittakerPoly_succ {R : Type*} [CommSemiring R] (χ : ℕ →* R) (p k r : ℕ) :
    localWhittakerPoly χ p k (r + 1) =
      1 + Polynomial.C (χ p * (p : R) ^ k) * Polynomial.X * localWhittakerPoly χ p k r := by
  unfold localWhittakerPoly
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp only [pow_zero, map_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ', pow_succ', map_mul]
  ring

/-- Evaluation of `localWhittakerPoly χ p k r` at `X = 1` equals `weightedDivisorSum χ k (p^r)`. -/
theorem eval_one_localWhittakerPoly {R : Type*} [CommRing R] (χ : ℕ →* R) {p : ℕ} (hp : p.Prime)
    (k r : ℕ) :
    Polynomial.eval 1 (localWhittakerPoly χ p k r) = weightedDivisorSum χ k (p ^ r) := by
  rw [weightedDivisorSum_prime_pow χ k hp r]
  unfold localWhittakerPoly
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom]

/-- At `k = 0` and split `χ p = 1`, `eval 1 (localWhittakerPoly χ p 0 r) = r + 1`. -/
theorem eval_one_localWhittakerPoly_split {R : Type*} [CommSemiring R] {χ : ℕ →* R} {p : ℕ}
    (hχ : χ p = 1) (r : ℕ) :
    Polynomial.eval 1 (localWhittakerPoly χ p 0 r) = ((r + 1 : ℕ) : R) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [localWhittakerPoly_succ, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hχ, pow_zero, mul_one, one_mul,
      ih]
    push_cast
    ring

/-- For `1 ≤ r` and split `χ p = 1`, `eval 1 (localWhittakerPoly χ p 0 r)` coincides with
`eval 1 (localSplitDensityPoly r) = krSplitMult r`. -/
theorem eval_one_localWhittakerPoly_split_eq_krSplitMult {χ : ℕ →* ℝ} {p : ℕ} (hχ : χ p = 1)
    {r : ℕ} (hr : 1 ≤ r) :
    Polynomial.eval 1 (localWhittakerPoly χ p 0 r) = (krSplitMult r : ℝ) := by
  rw [eval_one_localWhittakerPoly_split hχ r]
  have hprod := prod_krSplitMult_factorization (m := 2 ^ r) (pow_ne_zero r (by norm_num))
  have hr0 : r ≠ 0 := by omega
  have hpf : (2 ^ r).primeFactors = {2} := by
    rw [Nat.primeFactors_pow 2 hr0, Nat.prime_two.primeFactors]
  have hcard : (2 ^ r).divisors.card = r + 1 := by
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
  rw [hpf, Finset.prod_singleton, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    hcard] at hprod
  exact_mod_cast hprod.symm

/-- At inert `χ p = -1` and dimension `k = n`, `(-1)^r * eval 1 (localWhittakerPoly χ p n r)`
matches `krInertAlternatingDim n p r`. -/
theorem eval_one_localWhittakerPoly_inert_alternating {χ : ℕ →* ℤ} {p : ℕ} (hχ : χ p = -1)
    (n r : ℕ) :
    (-1 : ℤ) ^ r * Polynomial.eval 1 (localWhittakerPoly χ p n r) =
      krInertAlternatingDim n p r := by
  have hmul : ((p : ℤ) ^ n + 1) *
      ((-1 : ℤ) ^ r * Polynomial.eval 1 (localWhittakerPoly χ p n r)) =
      ((p : ℤ) ^ n) ^ (r + 1) + (-1 : ℤ) ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [localWhittakerPoly_succ, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one, hχ]
      have hstep : (-1 : ℤ) ^ (r + 1) * (1 + (-1 * (p : ℤ) ^ n) *
          Polynomial.eval 1 (localWhittakerPoly χ p n r)) =
          (-1 : ℤ) ^ (r + 1) + (p : ℤ) ^ n * ((-1 : ℤ) ^ r *
            Polynomial.eval 1 (localWhittakerPoly χ p n r)) := by
        rw [pow_succ (-1 : ℤ) r]; ring
      rw [hstep, mul_add, ← mul_assoc, mul_comm ((p : ℤ) ^ n + 1) ((p : ℤ) ^ n), mul_assoc, ih,
        pow_succ (-1 : ℤ) r, pow_succ' ((p : ℤ) ^ n) (r + 1)]
      ring
  have hpos : ((p : ℤ) ^ n + 1) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpos (hmul.trans (mul_krInertAlternatingDim n p r).symm)

/-- At `k = 1` and `χ p = 1`, `eval 1 (localWhittakerPoly χ p 1 r)` matches the `s = 0` local
Siegel–Eisenstein representation density `localSiegelDensityFn p r 0`. -/
theorem eval_one_localWhittakerPoly_siegel {χ : ℕ →* ℝ} {p : ℕ} (hχ : χ p = 1) (r : ℕ) :
    Polynomial.eval 1 (localWhittakerPoly χ p 1 r) = localSiegelDensityFn p r 0 := by
  rw [localSiegelDensityFn_zero]
  unfold localWhittakerPoly
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom, hχ]

/-- Weight-`k` valuation-weighted local Kudla–Rapoport multiplicity
`K_{χ, k, p}(m) = ∑_{d ∣ m} χ(d) d^k v_p(m / d)`. -/
@[expose]
def weightedLocalValMult {R : Type*} [CommRing R] (χ : ℕ →* R) (k p m : ℕ) : R :=
  weightedDivisorConv χ k (fun n ↦ (n.factorization p : R)) m

@[simp]
theorem weightedLocalValMult_zero {R : Type*} [CommRing R] (χ : ℕ →* R) (k p : ℕ) :
    weightedLocalValMult χ k p 0 = 0 :=
  weightedDivisorConv_zero χ k _

@[simp]
theorem weightedLocalValMult_one {R : Type*} [CommRing R] (χ : ℕ →* R) (k p : ℕ) :
    weightedLocalValMult χ k p 1 = 0 := by
  simp [weightedLocalValMult]

/-- Prime-power expansion of `weightedLocalValMult χ k p (p ^ r)`. -/
theorem weightedLocalValMult_prime_pow {R : Type*} [CommRing R] (χ : ℕ →* R) (k : ℕ) {p : ℕ}
    (hp : p.Prime) (r : ℕ) :
    weightedLocalValMult χ k p (p ^ r) =
      ∑ j ∈ Finset.range (r + 1), (χ p * (p : R) ^ k) ^ j * ((r - j : ℕ) : R) := by
  rw [weightedLocalValMult, weightedDivisorConv_prime_pow χ k _ hp r]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hp.factorization_pow, Finsupp.single_eq_same, smul_eq_mul]

/-- **Exact One-Step Prime-Power Recursion for `weightedLocalValMult`**:
`K_{χ, k, p}(p^(r+1)) = (r + 1) + (χ p * p^k) * K_{χ, k, p}(p^r)`. -/
theorem weightedLocalValMult_prime_pow_succ {R : Type*} [CommRing R] (χ : ℕ →* R) (k : ℕ) {p : ℕ}
    (hp : p.Prime) (r : ℕ) :
    weightedLocalValMult χ k p (p ^ (r + 1)) =
      ((r + 1 : ℕ) : R) + (χ p * (p : R) ^ k) * weightedLocalValMult χ k p (p ^ r) := by
  rw [weightedLocalValMult, weightedDivisorConv_prime_pow_succ χ k _ hp r, hp.factorization_pow,
    Finsupp.single_eq_same, smul_eq_mul]
  rfl

/-- **Exact Weight-`k` Möbius Deconvolution of `weightedLocalValMult`** recovers `v_p(m)` for
every `m > 0`. -/
theorem weightedMobiusDeconv_weightedLocalValMult {R : Type*} [CommRing R] (χ : ℕ →* R) (k p : ℕ)
    {m : ℕ} (hm : 0 < m) :
    weightedMobiusDeconv χ k (weightedLocalValMult χ k p) m = (m.factorization p : R) :=
  weightedMobiusDeconv_weightedDivisorConv χ k (fun n ↦ (n.factorization p : R)) hm

/-- **Coprime Away-From-`p` Factorization of `weightedLocalValMult`**: for `p.Prime`, `q ≠ 0`, and
`¬ p ∣ q`, `K_{χ, k, p}(p^r * q) = σ_{k, χ}(q) * K_{χ, k, p}(p^r)`. -/
theorem weightedLocalValMult_mul_coprime {R : Type*} [CommRing R] (χ : ℕ →* R) (k : ℕ) {p q : ℕ}
    (hp : p.Prime) (hq : q ≠ 0) (hpq : ¬ p ∣ q) (r : ℕ) :
    weightedLocalValMult χ k p (p ^ r * q) =
      weightedDivisorSum χ k q * weightedLocalValMult χ k p (p ^ r) := by
  rw [weightedLocalValMult, weightedDivisorConv_prime_pow_mul_coprime χ k _ hp hq hpq r,
    weightedLocalValMult_prime_pow χ k hp r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weightedDivisorConv_eq_sum, weightedDivisorSum_eq_sum, smul_eq_mul]
  have hinner :
      ∑ d ∈ q.divisors, (χ d * (d : R) ^ k) • (((p ^ (r - j) * (q / d)).factorization p : ℕ) : R) =
        ((r - j : ℕ) : R) * ∑ d ∈ q.divisors, χ d * (d : R) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hq_pos : 0 < q / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd_dvd) (Nat.pos_of_mem_divisors hd)
    have hp_ndvd : ¬ p ∣ (q / d) := fun h ↦ hpq (dvd_trans h (Nat.div_dvd_of_dvd hd_dvd))
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq_pos.ne', Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hp_ndvd,
      add_zero, smul_eq_mul, mul_comm]
  rw [hinner]
  ring

/-- **Exact Matching with `krInertMult` (`k = 1`, `χ p = 1`)**:
`K_{χ, 1, p}(p^r) + σ_{1, χ}(p^r) = krInertMult p r`. -/
theorem weightedLocalValMult_add_weightedDivisorSum_eq_krInertMult {R : Type*} [CommRing R]
    {χ : ℕ →* R} {p : ℕ} (hp : p.Prime) (hχ : χ p = 1) (r : ℕ) :
    weightedLocalValMult χ 1 p (p ^ r) + weightedDivisorSum χ 1 (p ^ r) =
      (krInertMult p r : R) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [weightedLocalValMult_prime_pow_succ χ 1 hp r, weightedDivisorSum_prime_pow_succ χ 1 hp r,
      krInertMult_succ, hχ, one_mul, pow_one]
    push_cast
    linear_combination (p : R) * ih

/-- **Exact Matching with `krInertMultDim` (arbitrary dimension `n ≥ 1`, `χ p = 1`)**:
`K_{χ, n, p}(p^r) + σ_{n, χ}(p^r) = krInertMultDim n p r`. -/
theorem weightedLocalValMult_add_weightedDivisorSum_eq_krInertMultDim {R : Type*} [CommRing R]
    {χ : ℕ →* R} {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hχ : χ p = 1) (r : ℕ) :
    weightedLocalValMult χ n p (p ^ r) + weightedDivisorSum χ n (p ^ r) =
      (krInertMultDim n p r : R) := by
  have hz : weightedLocalValMult (1 : ℕ →* ℤ) n p (p ^ r) +
      weightedDivisorSum (1 : ℕ →* ℤ) n (p ^ r) = (krInertMultDim n p r : ℤ) := by
    have hmul : ((p : ℤ) ^ n - 1) ^ 2 *
        (weightedLocalValMult (1 : ℕ →* ℤ) n p (p ^ r) +
          weightedDivisorSum (1 : ℕ →* ℤ) n (p ^ r)) =
        ((p : ℤ) ^ n) ^ (r + 2) - ((r : ℤ) + 2) * (p : ℤ) ^ n + ((r : ℤ) + 1) := by
      induction r with
      | zero => simp; ring
      | succ r ih =>
        rw [weightedLocalValMult_prime_pow_succ (1 : ℕ →* ℤ) n hp r,
          weightedDivisorSum_prime_pow_succ (1 : ℕ →* ℤ) n hp r]
        simp only [MonoidHom.one_apply, one_mul]
        have hstep : ((p : ℤ) ^ n - 1) ^ 2 *
            ((((r + 1 : ℕ) : ℤ) + (p : ℤ) ^ n * weightedLocalValMult (1 : ℕ →* ℤ) n p (p ^ r)) +
              (1 + (p : ℤ) ^ n * weightedDivisorSum (1 : ℕ →* ℤ) n (p ^ r))) =
            (p : ℤ) ^ n * (((p : ℤ) ^ n - 1) ^ 2 *
              (weightedLocalValMult (1 : ℕ →* ℤ) n p (p ^ r) +
                weightedDivisorSum (1 : ℕ →* ℤ) n (p ^ r))) +
            ((p : ℤ) ^ n - 1) ^ 2 * ((r : ℤ) + 2) := by
          push_cast; ring
        rw [hstep, ih, pow_succ' ((p : ℤ) ^ n) (r + 2)]
        push_cast
        ring
    have hne : ((p : ℤ) ^ n - 1) ^ 2 ≠ 0 := by
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      have hpow : (2 : ℤ) ≤ (p : ℤ) ^ n := by
        calc (2 : ℤ) ≤ (p : ℤ) := hp2
          _ = (p : ℤ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℤ) ^ n := pow_le_pow_right₀ (by linarith) hn
      have hpos : (0 : ℤ) < (p : ℤ) ^ n - 1 := by linarith
      positivity
    exact mul_left_cancel₀ hne (hmul.trans (sub_one_sq_mul_krInertMultDim n p r).symm)
  have hcast : (((weightedLocalValMult (1 : ℕ →* ℤ) n p (p ^ r) +
      weightedDivisorSum (1 : ℕ →* ℤ) n (p ^ r) : ℤ) : R)) = (krInertMultDim n p r : R) := by
    rw [hz, Int.cast_natCast]
  rw [← hcast, weightedLocalValMult_prime_pow χ n hp r, weightedDivisorSum_prime_pow χ n hp r,
    weightedLocalValMult_prime_pow (1 : ℕ →* ℤ) n hp r,
    weightedDivisorSum_prime_pow (1 : ℕ →* ℤ) n hp r]
  simp only [hχ, MonoidHom.one_apply, one_mul, Int.cast_add, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast]

/-- **Exact Matching with the Derivative of `localSiegelDensityPoly`** (`k = 1`, `χ p = 1`):
`K_{χ, 1, p}(p^r) + σ_{1, χ}(p^r) = eval 1 (derivative (localSiegelDensityPoly p r))`. -/
theorem weightedLocalValMult_add_weightedDivisorSum_eq_deriv_siegel {χ : ℕ →* ℝ} {p : ℕ}
    (hp : p.Prime) (hχ : χ p = 1) (r : ℕ) :
    weightedLocalValMult χ 1 p (p ^ r) + weightedDivisorSum χ 1 (p ^ r) =
      Polynomial.eval 1 (Polynomial.derivative (localSiegelDensityPoly p r)) := by
  rw [eval_one_deriv_localSiegelDensityPoly,
    weightedLocalValMult_add_weightedDivisorSum_eq_krInertMult hp hχ r]

/-- **Exact Matching with `krSplitLogDerivMult` (`k = 0`, `χ p = 1`)**:
`K_{χ, 0, p}(p^r) = krSplitLogDerivMult r`. -/
theorem weightedLocalValMult_split_zero_eq_krSplitLogDerivMult {χ : ℕ →* ℤ} {p : ℕ} (hp : p.Prime)
    (hχ : χ p = 1) (r : ℕ) :
    weightedLocalValMult χ 0 p (p ^ r) = (krSplitLogDerivMult r : ℤ) := by
  have hlhs : 2 * weightedLocalValMult χ 0 p (p ^ r) = (r : ℤ) * ((r : ℤ) + 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [weightedLocalValMult_prime_pow_succ χ 0 hp r, hχ, pow_zero, mul_one, one_mul]
      push_cast
      linarith
  have h2z : 2 * (krSplitLogDerivMult r : ℤ) = (r : ℤ) * ((r : ℤ) + 1) := by
    exact_mod_cast two_mul_krSplitLogDerivMult r
  linarith

/-- **Exact Matching with Alternating Inert Multiplicity `krInertAltMult` (`k = 1`, `χ p = -1`)**:
`(-1)^r * (K_{χ, 1, p}(p^r) + σ_{1, χ}(p^r)) = krInertAltMult p r` for `χ p = -1`. -/
theorem weightedLocalValMult_add_weightedDivisorSum_eq_krInertAltMult {χ : ℕ →* ℤ} {p : ℕ}
    (hp : p.Prime) (hχ : χ p = -1) (r : ℕ) :
    (-1 : ℤ) ^ r * (weightedLocalValMult χ 1 p (p ^ r) + weightedDivisorSum χ 1 (p ^ r)) =
      krInertAltMult p r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [weightedLocalValMult_prime_pow_succ χ 1 hp r, weightedDivisorSum_prime_pow_succ χ 1 hp r,
      krInertAltMult_succ, hχ, pow_one]
    have hstep : (-1 : ℤ) ^ (r + 1) *
        ((((r + 1 : ℕ) : ℤ) + (-1 * (p : ℤ)) * weightedLocalValMult χ 1 p (p ^ r)) +
          (1 + (-1 * (p : ℤ)) * weightedDivisorSum χ 1 (p ^ r))) =
        (p : ℤ) * ((-1 : ℤ) ^ r * (weightedLocalValMult χ 1 p (p ^ r) +
          weightedDivisorSum χ 1 (p ^ r))) + (-1 : ℤ) ^ (r + 1) * ((r : ℤ) + 2) := by
      rw [pow_succ (-1 : ℤ) r]
      push_cast
      ring
    rw [hstep, ih]

/-- Weight-`k` character-twisted global logarithmic cycle height
`H_{χ, k}(m) = ∑_{d ∣ m} χ(d) d^k log(m / d)`. -/
@[expose]
def weightedLogCycleHeight (χ : ℕ →* ℝ) (k m : ℕ) : ℝ :=
  weightedDivisorConv χ k (fun n ↦ Real.log (n : ℝ)) m

@[simp]
theorem weightedLogCycleHeight_zero (χ : ℕ →* ℝ) (k : ℕ) :
    weightedLogCycleHeight χ k 0 = 0 :=
  weightedDivisorConv_zero χ k _

@[simp]
theorem weightedLogCycleHeight_one (χ : ℕ →* ℝ) (k : ℕ) :
    weightedLogCycleHeight χ k 1 = 0 := by
  simp [weightedLogCycleHeight]

/-- **Double Deconvolution to the von Mangoldt Function `Λ(m)`**:
applying `weightedMobiusDeconv 1 0 ∘ weightedMobiusDeconv χ k` to `weightedLogCycleHeight χ k`
isolates `ArithmeticFunction.vonMangoldt m` for every `m > 0`. -/
theorem double_weightedMobiusDeconv_weightedLogCycleHeight (χ : ℕ →* ℝ) (k : ℕ) {m : ℕ}
    (hm : 0 < m) :
    weightedMobiusDeconv (1 : ℕ →* ℝ) 0 (weightedMobiusDeconv χ k (weightedLogCycleHeight χ k)) m =
      ArithmeticFunction.vonMangoldt m := by
  have h1 : ∀ n > 0, weightedMobiusDeconv χ k (weightedLogCycleHeight χ k) n = Real.log (n : ℝ) :=
    fun n hn ↦ weightedMobiusDeconv_weightedDivisorConv χ k (fun t ↦ Real.log (t : ℝ)) hn
  have hcongr :
      weightedMobiusDeconv (1 : ℕ →* ℝ) 0
          (weightedMobiusDeconv χ k (weightedLogCycleHeight χ k)) m =
        weightedMobiusDeconv (1 : ℕ →* ℝ) 0 (fun n ↦ Real.log (n : ℝ)) m := by
    rw [weightedMobiusDeconv_eq_sum, weightedMobiusDeconv_eq_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hpos : 0 < m / d :=
      Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
    rw [h1 (m / d) hpos]
  rw [hcongr]
  have h0 : weightedMobiusDeconv (1 : ℕ →* ℝ) 0 (fun n ↦ Real.log (n : ℝ)) m =
      mobiusCycleDeconv (1 : ℕ →* ℝ) (mobiusCycleDeconv (1 : ℕ →* ℝ)
        (globalLogCycleHeight (1 : ℕ →* ℝ))) m := by
    rw [weightedMobiusDeconv_zero_exp, mobiusCycleDeconv_eq_antidiagonal,
      mobiusCycleDeconv_eq_antidiagonal]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hpos : 0 < x.2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hgl : mobiusCycleDeconv (1 : ℕ →* ℝ) (globalLogCycleHeight (1 : ℕ →* ℝ)) x.2 =
        Real.log (x.2 : ℝ) :=
      mobiusCycleDeconv_divisorCycleConv (1 : ℕ →* ℝ) (fun n ↦ Real.log (n : ℝ)) hpos
    rw [hgl]
  rw [h0, double_mobiusCycleDeconv_globalLogCycleHeight (1 : ℕ →* ℝ) hm]

end LocalWhittakerDensities

/-! ### Section 5: Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness at `p = 3`, `k = 1`, `χ = 1`, `r = 2`: verifies exact two-term Whittaker
deconvolution, `krInertMult 3 2 = 18`, coprime splitting at `m = 15 = 3 * 5`, and double
deconvolution of `weightedLogCycleHeight` at `m = 9` and `m = 6`. -/
private example :
    weightedLocalValMult (1 : ℕ →* ℤ) 1 3 9 + weightedDivisorSum (1 : ℕ →* ℤ) 1 9 = 18 ∧
    weightedLocalValMult (1 : ℕ →* ℤ) 1 3 9 - 3 * weightedLocalValMult (1 : ℕ →* ℤ) 1 3 3 = 2 ∧
    weightedDivisorSum (1 : ℕ →* ℤ) 1 15 =
      weightedDivisorSum (1 : ℕ →* ℤ) 1 3 * weightedDivisorSum (1 : ℕ →* ℤ) 1 5 ∧
    weightedMobiusDeconv (1 : ℕ →* ℝ) 0
      (weightedMobiusDeconv (1 : ℕ →* ℝ) 1 (weightedLogCycleHeight (1 : ℕ →* ℝ) 1)) 9 =
        Real.log 3 ∧
    weightedMobiusDeconv (1 : ℕ →* ℝ) 0
      (weightedMobiusDeconv (1 : ℕ →* ℝ) 1 (weightedLogCycleHeight (1 : ℕ →* ℝ) 1)) 6 = 0 := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have h1 := weightedLocalValMult_add_weightedDivisorSum_eq_krInertMult
    (χ := (1 : ℕ →* ℤ)) hp3 rfl 2
  rw [show (3 : ℕ) ^ 2 = 9 by norm_num, krInertMult_two] at h1
  have h2 := weightedLocalValMult_prime_pow_succ (1 : ℕ →* ℤ) 1 hp3 1
  simp only [MonoidHom.one_apply, one_mul, pow_one] at h2
  have h3 := weightedDivisorSum_mul_coprime (1 : ℕ →* ℤ) 1 (m := 3) (n := 5) (by decide)
  have h4 :=
    double_weightedMobiusDeconv_weightedLogCycleHeight (1 : ℕ →* ℝ) 1 (m := 9) (by norm_num)
  have h5 :=
    double_weightedMobiusDeconv_weightedLogCycleHeight (1 : ℕ →* ℝ) 1 (m := 6) (by norm_num)
  have hvm9 : ArithmeticFunction.vonMangoldt 9 = Real.log 3 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime hp3]
    norm_num
  have hvm6 : ArithmeticFunction.vonMangoldt 6 = 0 := by
    refine ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr ?_
    rintro ⟨p, k, hp, _, hpk⟩
    have h2dvd : 2 ∣ p ^ k := hpk.symm ▸ (by norm_num : 2 ∣ 6)
    have h3dvd : 3 ∣ p ^ k := hpk.symm ▸ (by norm_num : 3 ∣ 6)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.nat_prime).mp
      (Nat.prime_two.dvd_of_dvd_pow h2dvd) |>.symm
    have hp3' : p = 3 := (Nat.prime_dvd_prime_iff_eq hp3 hp.nat_prime).mp
      (hp3.dvd_of_dvd_pow h3dvd) |>.symm
    omega
  refine ⟨by norm_num at h1; exact h1, ?_, by simpa using h3, h4.trans hvm9, h5.trans hvm6⟩
  have h9 : (3 : ℕ) ^ 2 = 9 := by norm_num
  have h2' : weightedLocalValMult (1 : ℕ →* ℤ) 1 3 9 =
      2 + 3 * weightedLocalValMult (1 : ℕ →* ℤ) 1 3 3 := by simpa [h9] using h2
  linarith

end ConcreteWitnesses

end PaperLib.LocalWhittakerInversion
