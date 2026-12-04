module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification
public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
public import TauCeti.NumberTheory.ModularForms.Newforms.Satake
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual

import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint

/-!
# The Ramanujan–Petersson–Deligne Bound and Satake Recurrences

This module develops the formal prime-level and divisor-level Ramanujan–Petersson–Deligne bounds
for arithmetic sequences and modular forms, the algebraic propagation of prime bounds through
Satake polynomials and three-term Hecke recurrences to prime powers and all positive integers,
sharpness counterexamples for complex prime coefficients and bad-prime constants, unconditional
bad-prime coefficient bounds for newforms via Li's classification, and eigenvalue reality for
self-adjoint operators on complex inner product spaces.

## Main declarations

- `ModularForm.HasDelignePrimeBound`, `ModularForm.hasDelignePrimeBound_def`,
  `ModularForm.hasDelignePrimeBound_iff`, `ModularForm.HasDeligneGoodPrimeBound`,
  `ModularForm.hasDeligneGoodPrimeBound_def`, `ModularForm.hasDeligneGoodPrimeBound_iff`,
  `ModularForm.hasDeligneGoodPrimeBound_iff_not_dvd`,
  `ModularForm.hasDeligneGoodPrimeBound_one_iff`,
  `ModularForm.HasDeligneDivisorBound`, `ModularForm.hasDeligneDivisorBound_def`,
  `ModularForm.hasDeligneDivisorBound_iff`: Deligne prime, good-prime, and divisor bounds
- `ModularForm.hasDelignePrimeBound_zero`, `ModularForm.hasDeligneGoodPrimeBound_zero`,
  `ModularForm.hasDeligneDivisorBound_zero`, `ModularForm.hasDeligneDivisorBound_ite_one`,
  `ModularForm.not_hasDelignePrimeBound_const_three`,
  `ModularForm.not_hasDeligneGoodPrimeBound_const_three`,
  `ModularForm.not_hasDeligneDivisorBound_const_three`: positive and negative witnesses
- `ModularForm.HasDelignePrimeBound.hasDeligneGoodPrimeBound`,
  `ModularForm.HasDeligneDivisorBound.hasDelignePrimeBound`,
  `ModularForm.HasDeligneDivisorBound.hasDeligneGoodPrimeBound`,
  `ModularForm.HasDeligneDivisorBound.norm_le_rpow_add_one_div_two`,
  `ModularForm.HasDeligneDivisorBound.norm_le_rpow_of_le`,
  `ModularForm.HasDeligneDivisorBound.norm_le_pow_of_le`,
  `ModularForm.HasDeligneDivisorBound.norm_le_zpow_of_le`: implications and polynomial tail bounds
- `ModularForm.hecke_prime_pow_eq_sum_satake`,
  `ModularForm.norm_hecke_prime_pow_le_of_satake`,
  `ModularForm.exists_satake_roots_of_norm_le_two_mul_unit_symm`,
  `ModularForm.norm_hecke_prime_pow_le_of_unit_symm_deligne`,
  `ModularForm.norm_hecke_prime_pow_le_of_real_deligne`,
  `ModularForm.hecke_prime_pow_eq_pow_of_mul`,
  `ModularForm.norm_hecke_prime_pow_le_of_zero_char`,
  `ModularForm.norm_hecke_prime_pow_le_mul_of_zero_char`: Satake root factorization and
  prime-power propagation
- `ModularForm.exists_complex_hecke_prime_bound_not_divisor_bound`,
  `ModularForm.norm_badPrime_twice_bound_gt_divisor_bound`: sharpness counterexamples for
  non-symmetric complex eigenvalues and bad-prime constant `2`
- `ModularForm.hasDeligneDivisorBound_of_prime_pow`,
  `ModularForm.HasDeligneGoodPrimeBound.hasDeligneDivisorBound_of_unit_symm_hecke`,
  `ModularForm.HasDeligneGoodPrimeBound.hasDeligneDivisorBound_of_real_hecke`,
  `ModularForm.HasDelignePrimeBound.hasDeligneDivisorBound_of_real_hecke`: global prime-to-divisor
  propagation for multiplicative sequences
- `HeckeRing.GL2.Eigenform.hasDeligneDivisorBound`,
  `HeckeRing.GL2.Eigenform.hasDeligneDivisorBound_iff_hasDeligneGoodPrimeBound`,
  `HeckeRing.GL2.Newform.norm_qExpansion_coeff_prime_le_of_dvd`,
  `HeckeRing.GL2.Newform.hasDeligneDivisorBound_iff_hasDeligneGoodPrimeBound`,
  `HeckeRing.GL2.Newform.hasDeligneDivisorBound_iff_hasDelignePrimeBound_levelOne`,
  `HeckeRing.GL2.Newform.qExpansion_coeff_im_eq_zero_of_χ_one`,
  `HeckeRing.GL2.Newform.IsSelfDual.dirichletLift_sq_eq_one`,
  `HeckeRing.GL2.Newform.IsSelfDual.dirichletLift_eq_one_or_neg_one`,
  `HeckeRing.GL2.Newform.IsSelfDual.qExpansion_coeff_prime_eq_zero_of_dirichletLift_eq_neg_one`,
  `HeckeRing.GL2.Newform.IsSelfDual.satakeParameters_of_dirichletLift_eq_neg_one`,
  `HeckeRing.GL2.Newform.IsSelfDual.hasDeligneDivisorBound_iff`: propagation and bad-prime
  bounds for `HeckeRing.GL2.Eigenform` and `HeckeRing.GL2.Newform`
- `InnerProductSpace.conj_eigenvalue_eq_self_of_isSelfAdjoint`,
  `InnerProductSpace.im_eigenvalue_eq_zero_of_isSelfAdjoint`: reality of eigenvalues of
  self-adjoint operators on complex inner product spaces
-/

public section

open UpperHalfPlane ComplexConjugate
open scoped InnerProductSpace

namespace ModularForm

/-! ### 1. Definitions and Basic Properties -/

/-- A sequence `a : ℕ → ℂ` satisfies the **Deligne prime bound** in weight `k : ℤ` if
`‖a p‖ ≤ 2 * p ^ ((k - 1) / 2)` for every prime `p`. -/
def HasDelignePrimeBound (a : ℕ → ℂ) (k : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2)

/-- Explicit defining formula for `ModularForm.HasDelignePrimeBound`. -/
theorem hasDelignePrimeBound_def (a : ℕ → ℂ) (k : ℤ) :
    HasDelignePrimeBound a k =
      ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  rw [HasDelignePrimeBound]

/-- Characterization of `ModularForm.HasDelignePrimeBound`. -/
@[simp]
theorem hasDelignePrimeBound_iff (a : ℕ → ℂ) (k : ℤ) :
    HasDelignePrimeBound a k ↔
      ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) :=
  Iff.rfl

/-- A sequence `a : ℕ → ℂ` satisfies the **Deligne good-prime bound** at level `N : ℕ` and
weight `k : ℤ` if `‖a p‖ ≤ 2 * p ^ ((k - 1) / 2)` for every prime `p` coprime to `N`. -/
def HasDeligneGoodPrimeBound (N : ℕ) (a : ℕ → ℂ) (k : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p.Coprime N → ‖a p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2)

/-- Explicit defining formula for `ModularForm.HasDeligneGoodPrimeBound`. -/
theorem hasDeligneGoodPrimeBound_def (N : ℕ) (a : ℕ → ℂ) (k : ℤ) :
    HasDeligneGoodPrimeBound N a k =
      ∀ p : ℕ, p.Prime → p.Coprime N →
        ‖a p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  rw [HasDeligneGoodPrimeBound]

/-- Characterization of `ModularForm.HasDeligneGoodPrimeBound`. -/
@[simp]
theorem hasDeligneGoodPrimeBound_iff (N : ℕ) (a : ℕ → ℂ) (k : ℤ) :
    HasDeligneGoodPrimeBound N a k ↔
      ∀ p : ℕ, p.Prime → p.Coprime N →
        ‖a p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) :=
  Iff.rfl

/-- Reformulation of `ModularForm.HasDeligneGoodPrimeBound` in terms of non-divisibility
`¬ p ∣ N`. -/
theorem hasDeligneGoodPrimeBound_iff_not_dvd (N : ℕ) (a : ℕ → ℂ) (k : ℤ) :
    HasDeligneGoodPrimeBound N a k ↔
      ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ‖a p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  simp only [hasDeligneGoodPrimeBound_iff]
  exact ⟨fun h p hp hndvd ↦ h p hp (hp.coprime_iff_not_dvd.mpr hndvd),
    fun h p hp hcop ↦ h p hp (hp.coprime_iff_not_dvd.mp hcop)⟩

/-- At level `1`, the good-prime Deligne bound coincides with `ModularForm.HasDelignePrimeBound`.
-/
theorem hasDeligneGoodPrimeBound_one_iff (a : ℕ → ℂ) (k : ℤ) :
    HasDeligneGoodPrimeBound 1 a k ↔ HasDelignePrimeBound a k := by
  simp

/-- A sequence `a : ℕ → ℂ` satisfies the **Deligne divisor bound** in weight `k : ℤ` if
`‖a n‖ ≤ d(n) * n ^ ((k - 1) / 2)` for every integer `n ≥ 1`. -/
def HasDeligneDivisorBound (a : ℕ → ℂ) (k : ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (((k : ℝ) - 1) / 2)

/-- Explicit defining formula for `ModularForm.HasDeligneDivisorBound`. -/
theorem hasDeligneDivisorBound_def (a : ℕ → ℂ) (k : ℤ) :
    HasDeligneDivisorBound a k =
      ∀ n : ℕ, 1 ≤ n →
        ‖a n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  rw [HasDeligneDivisorBound]

/-- Characterization of `ModularForm.HasDeligneDivisorBound`. -/
@[simp]
theorem hasDeligneDivisorBound_iff (a : ℕ → ℂ) (k : ℤ) :
    HasDeligneDivisorBound a k ↔
      ∀ n : ℕ, 1 ≤ n →
        ‖a n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) :=
  Iff.rfl

/-- The identically zero sequence satisfies `HasDelignePrimeBound` in every integer weight. -/
theorem hasDelignePrimeBound_zero (k : ℤ) : HasDelignePrimeBound 0 k := by
  intro p _
  simp only [Pi.zero_apply, norm_zero]
  positivity

/-- The identically zero sequence satisfies `HasDeligneGoodPrimeBound` at every level and weight. -/
theorem hasDeligneGoodPrimeBound_zero (N : ℕ) (k : ℤ) : HasDeligneGoodPrimeBound N 0 k := by
  intro p _ _
  simp only [Pi.zero_apply, norm_zero]
  positivity

/-- The identically zero sequence satisfies `HasDeligneDivisorBound` in every integer weight. -/
theorem hasDeligneDivisorBound_zero (k : ℤ) : HasDeligneDivisorBound 0 k := by
  intro n _
  simp only [Pi.zero_apply, norm_zero]
  positivity

/-- The indicator sequence `n ↦ if n = 1 then 1 else 0` satisfies `HasDeligneDivisorBound` in
every integer weight. -/
theorem hasDeligneDivisorBound_ite_one (k : ℤ) :
    HasDeligneDivisorBound (fun n ↦ if n = 1 then 1 else 0) k := by
  intro n _
  by_cases hn : n = 1
  · simp [hn]
  · simp only [hn, ↓reduceIte, norm_zero]
    positivity

/-- Negative witness: the constant sequence `3` fails `HasDelignePrimeBound` in weight `1`. -/
theorem not_hasDelignePrimeBound_const_three :
    ¬ HasDelignePrimeBound (fun _ ↦ 3) 1 := by
  intro h
  have h2 := h 2 Nat.prime_two
  norm_num at h2

/-- Negative witness: for any level `N ≥ 1`, the constant sequence `3` fails
`HasDeligneGoodPrimeBound N` in weight `1`. -/
theorem not_hasDeligneGoodPrimeBound_const_three {N : ℕ} (hN : 1 ≤ N) :
    ¬ HasDeligneGoodPrimeBound N (fun _ ↦ 3) 1 := by
  intro h
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have hndvd : ¬ p ∣ N := Nat.not_dvd_of_pos_of_lt hN (by omega)
  have hp_bound := h p hp (hp.coprime_iff_not_dvd.mpr hndvd)
  norm_num at hp_bound

/-- Negative witness: the constant sequence `3` fails `HasDeligneDivisorBound` in every weight. -/
theorem not_hasDeligneDivisorBound_const_three (k : ℤ) :
    ¬ HasDeligneDivisorBound (fun _ ↦ 3) k := by
  intro h
  have h1 := h 1 le_rfl
  norm_num at h1

/-- Every sequence satisfying `HasDelignePrimeBound` also satisfies `HasDeligneGoodPrimeBound`
at any level `N`. -/
theorem HasDelignePrimeBound.hasDeligneGoodPrimeBound {a : ℕ → ℂ} {k : ℤ}
    (h : HasDelignePrimeBound a k) (N : ℕ) : HasDeligneGoodPrimeBound N a k :=
  fun p hp _ ↦ h p hp

/-- The Deligne divisor bound implies the Deligne prime bound. -/
theorem HasDeligneDivisorBound.hasDelignePrimeBound {a : ℕ → ℂ} {k : ℤ}
    (h : HasDeligneDivisorBound a k) : HasDelignePrimeBound a k := by
  intro p hp
  have hp_div : p.divisors.card = 2 := by
    rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  simpa [hp_div] using h p hp.one_lt.le

/-- The Deligne divisor bound implies the Deligne good-prime bound at any level `N`. -/
theorem HasDeligneDivisorBound.hasDeligneGoodPrimeBound {a : ℕ → ℂ} {k : ℤ}
    (h : HasDeligneDivisorBound a k) (N : ℕ) : HasDeligneGoodPrimeBound N a k :=
  h.hasDelignePrimeBound.hasDeligneGoodPrimeBound N

/-- Polynomial tail bound from the Deligne divisor bound: `‖a n‖ ≤ n ^ ((k + 1) / 2)` for
all `n ≥ 1`. -/
theorem HasDeligneDivisorBound.norm_le_rpow_add_one_div_two {a : ℕ → ℂ} {k : ℤ}
    (h : HasDeligneDivisorBound a k) {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcard : (n.divisors.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.card_divisors_le_self n
  calc
    ‖a n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) := h n hn
    _ ≤ (n : ℝ) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
      gcongr
    _ = (n : ℝ) ^ (1 + ((k : ℝ) - 1) / 2) := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    _ = (n : ℝ) ^ (((k : ℝ) + 1) / 2) := by
      congr 1
      ring

/-- Monotone polynomial tail bound from the Deligne divisor bound: for any real exponent
`d ≥ (k + 1) / 2` and `n ≥ 1`, `‖a n‖ ≤ n ^ d`. -/
theorem HasDeligneDivisorBound.norm_le_rpow_of_le {a : ℕ → ℂ} {k : ℤ}
    (h : HasDeligneDivisorBound a k) {n : ℕ} (hn : 1 ≤ n) {d : ℝ}
    (hd : ((k : ℝ) + 1) / 2 ≤ d) :
    ‖a n‖ ≤ (n : ℝ) ^ d :=
  (h.norm_le_rpow_add_one_div_two hn).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hd)

/-- Natural-exponent polynomial tail bound from the Deligne divisor bound: for `d : ℕ` with
`(k + 1) / 2 ≤ d` and `n ≥ 1`, `‖a n‖ ≤ (n : ℝ) ^ d`. -/
theorem HasDeligneDivisorBound.norm_le_pow_of_le {a : ℕ → ℂ} {k : ℤ}
    (h : HasDeligneDivisorBound a k) {n : ℕ} (hn : 1 ≤ n) {d : ℕ}
    (hd : ((k : ℝ) + 1) / 2 ≤ (d : ℝ)) :
    ‖a n‖ ≤ (n : ℝ) ^ d := by
  simpa only [Real.rpow_natCast] using h.norm_le_rpow_of_le hn hd

/-- Integer-exponent polynomial tail bound from the Deligne divisor bound: for `d : ℤ` with
`k + 1 ≤ 2 * d` and `n ≥ 1`, `‖a n‖ ≤ (n : ℝ) ^ d`. -/
theorem HasDeligneDivisorBound.norm_le_zpow_of_le {a : ℕ → ℂ} {k : ℤ}
    (h : HasDeligneDivisorBound a k) {n : ℕ} (hn : 1 ≤ n) {d : ℤ}
    (hd : k + 1 ≤ 2 * d) :
    ‖a n‖ ≤ (n : ℝ) ^ d := by
  have hdR : ((k : ℝ) + 1) / 2 ≤ (d : ℝ) := by
    have : (k : ℝ) + 1 ≤ 2 * (d : ℝ) := by exact_mod_cast hd
    linarith
  simpa only [Real.rpow_intCast] using h.norm_le_rpow_of_le hn hdR

/-! ### 2. Satake Polynomials and Prime-Power Propagation -/

/-- Exact geometric-sum solution to the three-term Satake recurrence
`f (r + 2) = (α + β) * f (r + 1) - (α * β) * f r` with `f 0 = 1` and `f 1 = α + β` over any
commutative ring. -/
theorem hecke_prime_pow_eq_sum_satake {R : Type*} [CommRing R] {f : ℕ → R} {α β : R}
    (hf0 : f 0 = 1) (hf1 : f 1 = α + β)
    (hrec : ∀ r : ℕ, f (r + 2) = (α + β) * f (r + 1) - (α * β) * f r) (r : ℕ) :
    f r = ∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j) := by
  induction r using Nat.twoStepInduction with
  | zero => simp [hf0]
  | one =>
    rw [hf1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_comm]
  | more r ih0 ih1 =>
    rw [hrec, ih0, ih1, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hsum1 :
        (∑ j ∈ Finset.range (r + 2), α * (α ^ j * β ^ (r + 1 - j))) =
          α ^ (r + 2) + ∑ j ∈ Finset.range (r + 1), α * β * (α ^ j * β ^ (r - j)) := by
      rw [Finset.sum_range_succ]
      have hsub :
          (∑ j ∈ Finset.range (r + 1), α * (α ^ j * β ^ (r + 1 - j))) =
            ∑ j ∈ Finset.range (r + 1), α * β * (α ^ j * β ^ (r - j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show r + 1 - j = r - j + 1 by omega, pow_succ']
        ring
      rw [hsub, Nat.sub_self, pow_zero, mul_one, ← pow_succ', add_comm]
    have hsum2 :
        (∑ j ∈ Finset.range (r + 2), β * (α ^ j * β ^ (r + 1 - j))) + α ^ (r + 2) =
          ∑ j ∈ Finset.range (r + 3), α ^ j * β ^ (r + 2 - j) := by
      symm
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      refine congrArg (· + α ^ (r + 2)) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hj_le : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show r + 2 - j = r + 1 - j + 1 by omega, pow_succ']
      ring
    rw [hsum1]
    linear_combination hsum2

/-- Norm bound `‖f r‖ ≤ (r + 1) * R ^ r` for a Satake recurrence with roots of norm at most
`R ≥ 0`. -/
theorem norm_hecke_prime_pow_le_of_satake {E : Type*} [NormedCommRing E] [NormOneClass E]
    {f : ℕ → E} {α β : E} {R : ℝ} (hR : 0 ≤ R) (hα : ‖α‖ ≤ R) (hβ : ‖β‖ ≤ R)
    (hf0 : f 0 = 1) (hf1 : f 1 = α + β)
    (hrec : ∀ r : ℕ, f (r + 2) = (α + β) * f (r + 1) - (α * β) * f r) (r : ℕ) :
    ‖f r‖ ≤ (r + 1 : ℝ) * R ^ r := by
  rw [hecke_prime_pow_eq_sum_satake hf0 hf1 hrec r]
  calc
    ‖∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j)‖
      ≤ ∑ j ∈ Finset.range (r + 1), ‖α ^ j * β ^ (r - j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (r + 1), R ^ r := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc
        ‖α ^ j * β ^ (r - j)‖ ≤ ‖α ^ j‖ * ‖β ^ (r - j)‖ := norm_mul_le _ _
        _ ≤ ‖α‖ ^ j * ‖β‖ ^ (r - j) :=
          mul_le_mul (norm_pow_le α j) (norm_pow_le β (r - j)) (norm_nonneg _)
            (pow_nonneg (norm_nonneg _) _)
        _ ≤ R ^ j * R ^ (r - j) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα j)
            (pow_le_pow_left₀ (norm_nonneg _) hβ (r - j))
            (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR _)
        _ = R ^ (j + (r - j)) := (pow_add R j (r - j)).symm
        _ = R ^ r := by rw [Nat.add_sub_of_le hj_le]
    _ = (r + 1 : ℝ) * R ^ r := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Helper: norm of `(x + y * I) / 2` equals `R` when `x ^ 2 + y ^ 2 = 4 * R ^ 2` and `0 ≤ R`. -/
private lemma sqrt_mul_norm_unit_helper {x y R : ℝ} (hR : 0 ≤ R)
    (hxy : x ^ 2 + y ^ 2 = 4 * R ^ 2) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I) / 2‖ = R := by
  have hnorm_num : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = 2 * R := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [← sq, ← sq, hxy, show 4 * R ^ 2 = (2 * R) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [norm_div, hnorm_num, Complex.norm_ofNat]
  ring

/-- Unit-symmetry polar square-root factorization: given `R ≥ 0` and `u, a : ℂ` with `‖u‖ = 1`,
`conj a = u⁻¹ * a`, and `‖a‖ ≤ 2 * R`, there exist Satake roots `α, β : ℂ` with `α + β = a`,
`α * β = u * R ^ 2`, and `‖α‖ = ‖β‖ = R`. -/
theorem exists_satake_roots_of_norm_le_two_mul_unit_symm {R : ℝ} (hR : 0 ≤ R) {u a : ℂ}
    (hu : ‖u‖ = 1) (hsym : starRingEnd ℂ a = u⁻¹ * a) (ha : ‖a‖ ≤ 2 * R) :
    ∃ α β : ℂ,
      α + β = a ∧ α * β = u * (R : ℂ) ^ 2 ∧ ‖α‖ = R ∧ ‖β‖ = R := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hconj_u : starRingEnd ℂ u = u⁻¹ := (Complex.inv_eq_conj hu).symm
  let w : ℂ := if u = -1 then Complex.I else (1 + u) / (‖1 + u‖ : ℂ)
  have hw_norm : ‖w‖ = 1 := by
    by_cases hu1 : u = -1
    · simp [w, hu1]
    · have h1u_ne : 1 + u ≠ 0 := fun h ↦ hu1 (eq_neg_of_add_eq_zero_right h)
      have h1u_pos : 0 < ‖1 + u‖ := norm_pos_iff.mpr h1u_ne
      simp only [w, hu1, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg h1u_pos.le]
      exact div_self h1u_pos.ne'
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hw_sq : w ^ 2 = u := by
    by_cases hu1 : u = -1
    · simp [w, hu1]
    · have h1u_ne : 1 + u ≠ 0 := fun h ↦ hu1 (eq_neg_of_add_eq_zero_right h)
      have hnorm_sq : ((‖1 + u‖ : ℝ) : ℂ) ^ 2 = (1 + u) ^ 2 * u⁻¹ := by
        calc
          ((‖1 + u‖ : ℝ) : ℂ) ^ 2 = (Complex.normSq (1 + u) : ℂ) := by
            rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          _ = (1 + u) * starRingEnd ℂ (1 + u) := (Complex.mul_conj (1 + u)).symm
          _ = (1 + u) * (1 + u⁻¹) := by simp [hconj_u]
          _ = (1 + u) ^ 2 * u⁻¹ := by
            field_simp [hu_ne]
            ring
      simp only [w, hu1, ↓reduceIte, div_pow, hnorm_sq]
      field_simp [h1u_ne, hu_ne]
  have hconj_w_inv : starRingEnd ℂ w⁻¹ = w := by
    rw [map_inv₀, ← Complex.inv_eq_conj hw_norm, inv_inv]
  let c : ℂ := w⁻¹ * a
  have hconj_c : starRingEnd ℂ c = c := by
    calc
      starRingEnd ℂ c = starRingEnd ℂ w⁻¹ * starRingEnd ℂ a := map_mul _ _ _
      _ = w * (u⁻¹ * a) := by rw [hconj_w_inv, hsym]
      _ = w * ((w ^ 2)⁻¹ * a) := by rw [hw_sq]
      _ = w⁻¹ * a := by
        field_simp [hw_ne]
  have hc_real : (c.re : ℂ) = c := Complex.conj_eq_iff_re.mp hconj_c
  let x : ℝ := c.re
  let y : ℝ := Real.sqrt (4 * R ^ 2 - x ^ 2)
  have hnorm_c : ‖c‖ = ‖a‖ := by
    rw [norm_mul, norm_inv, hw_norm, inv_one, one_mul]
  have hx_abs : |x| ≤ 2 * R := by
    have h1 : |x| = ‖(x : ℂ)‖ := (Complex.norm_real x).symm
    rw [h1, hc_real, hnorm_c]
    exact ha
  have hxy_nonneg : 0 ≤ 4 * R ^ 2 - x ^ 2 := by
    have hsq : x ^ 2 ≤ (2 * R) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    linarith
  have hxy_sq : x ^ 2 + y ^ 2 = 4 * R ^ 2 := by
    dsimp [y]
    rw [Real.sq_sqrt hxy_nonneg]
    ring
  refine ⟨w * (((x : ℂ) + (y : ℂ) * Complex.I) / 2),
    w * (((x : ℂ) - (y : ℂ) * Complex.I) / 2), ?_, ?_, ?_, ?_⟩
  · calc
      w * (((x : ℂ) + (y : ℂ) * Complex.I) / 2) + w * (((x : ℂ) - (y : ℂ) * Complex.I) / 2)
        = w * (x : ℂ) := by ring
      _ = w * (w⁻¹ * a) := by rw [hc_real]
      _ = a := mul_inv_cancel_left₀ hw_ne a
  · calc
      (w * (((x : ℂ) + (y : ℂ) * Complex.I) / 2)) *
          (w * (((x : ℂ) - (y : ℂ) * Complex.I) / 2))
        = w ^ 2 * (((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / 4) := by
          ring_nf
          rw [Complex.I_sq]
          ring
      _ = u * (4 * (R : ℂ) ^ 2 / 4) := by
          have hxyC : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 4 * (R : ℂ) ^ 2 := by exact_mod_cast hxy_sq
          rw [hw_sq, hxyC]
      _ = u * (R : ℂ) ^ 2 := by ring
  · rw [norm_mul, hw_norm, one_mul]
    exact sqrt_mul_norm_unit_helper hR hxy_sq
  · have hsub :
        ((x : ℂ) - (y : ℂ) * Complex.I) / 2 =
          ((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) / 2 := by
      push_cast
      ring
    rw [norm_mul, hw_norm, one_mul, hsub]
    exact sqrt_mul_norm_unit_helper hR (by simpa [neg_sq] using hxy_sq)

/-- Prime-power Deligne propagation at a good prime with unit-symmetry `conj a = u⁻¹ * a`. -/
theorem norm_hecke_prime_pow_le_of_unit_symm_deligne {R : ℝ} (hR : 0 ≤ R) {u a : ℂ}
    (hu : ‖u‖ = 1) (hsym : starRingEnd ℂ a = u⁻¹ * a) (ha : ‖a‖ ≤ 2 * R)
    {f : ℕ → ℂ} (hf0 : f 0 = 1) (hf1 : f 1 = a)
    (hrec : ∀ r : ℕ, f (r + 2) = a * f (r + 1) - u * (R : ℂ) ^ 2 * f r) (r : ℕ) :
    ‖f r‖ ≤ (r + 1 : ℝ) * R ^ r := by
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ :=
    exists_satake_roots_of_norm_le_two_mul_unit_symm hR hu hsym ha
  refine norm_hecke_prime_pow_le_of_satake hR hα.le hβ.le hf0 (hf1.trans hsum.symm)
    (fun m ↦ ?_) r
  rw [hsum, hprod]
  exact hrec m

/-- Prime-power Deligne propagation at a good prime with real coefficient `a.im = 0`. -/
theorem norm_hecke_prime_pow_le_of_real_deligne {R : ℝ} (hR : 0 ≤ R) {a : ℂ}
    (him : a.im = 0) (ha : ‖a‖ ≤ 2 * R) {f : ℕ → ℂ} (hf0 : f 0 = 1) (hf1 : f 1 = a)
    (hrec : ∀ r : ℕ, f (r + 2) = a * f (r + 1) - (R : ℂ) ^ 2 * f r) (r : ℕ) :
    ‖f r‖ ≤ (r + 1 : ℝ) * R ^ r := by
  have hsym : starRingEnd ℂ a = (1 : ℂ)⁻¹ * a := by
    rw [inv_one, one_mul, Complex.conj_eq_iff_im.mpr him]
  exact norm_hecke_prime_pow_le_of_unit_symm_deligne hR norm_one hsym ha hf0 hf1
    (fun m ↦ by simpa using hrec m) r

/-- Degenerate multiplicative recurrence `f (r + 2) = a * f (r + 1)` solves to `f r = a ^ r` over
any monoid. -/
theorem hecke_prime_pow_eq_pow_of_mul {M : Type*} [Monoid M] {f : ℕ → M} {a : M}
    (hf0 : f 0 = 1) (hf1 : f 1 = a) (hrec : ∀ r : ℕ, f (r + 2) = a * f (r + 1)) (r : ℕ) :
    f r = a ^ r := by
  induction r using Nat.twoStepInduction with
  | zero => simp [hf0]
  | one => simp [hf1]
  | more r _ ih1 => rw [hrec, ih1, ← pow_succ']

/-- Helper: `(p ^ ((k - 1) / 2)) ^ r = (p ^ r) ^ ((k - 1) / 2)` for `p : ℕ` with `1 ≤ p`. -/
private lemma rpow_half_pow_eq_nat_pow_rpow {p : ℕ} (hp : 1 ≤ p) (k : ℤ) (r : ℕ) :
    ((p : ℝ) ^ (((k : ℝ) - 1) / 2)) ^ r = ((p ^ r : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  have hp0 : (0 : ℝ) ≤ p := le_trans zero_le_one (by exact_mod_cast hp)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hp0, mul_comm]

/-- Helper: `(p ^ r).divisors.card = r + 1` for prime `p`. -/
private lemma card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (p ^ r).divisors.card = r + 1 := by
  rw [Nat.divisors_prime_pow hp r, Finset.card_map, Finset.card_range]

/-- Bad-prime power bound in the degenerate recurrence `f (r + 2) = a * f (r + 1)`: if
`‖a‖ ≤ p ^ ((k - 1) / 2)` for `1 ≤ p`, then `‖f r‖ ≤ (p ^ r) ^ ((k - 1) / 2)`. -/
theorem norm_hecke_prime_pow_le_of_zero_char {p : ℕ} (hp : 1 ≤ p) {k : ℤ} {a : ℂ}
    (ha : ‖a‖ ≤ (p : ℝ) ^ (((k : ℝ) - 1) / 2)) {f : ℕ → ℂ} (hf0 : f 0 = 1)
    (hf1 : f 1 = a) (hrec : ∀ r : ℕ, f (r + 2) = a * f (r + 1)) (r : ℕ) :
    ‖f r‖ ≤ ((p ^ r : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  rw [hecke_prime_pow_eq_pow_of_mul hf0 hf1 hrec r, norm_pow, ← rpow_half_pow_eq_nat_pow_rpow hp]
  exact pow_le_pow_left₀ (norm_nonneg a) ha r

/-- Divisor-weighted bad-prime power bound in the degenerate recurrence `f (r + 2) = a * f (r + 1)`
at a prime `p`: `‖f r‖ ≤ d(p ^ r) * (p ^ r) ^ ((k - 1) / 2)`. -/
theorem norm_hecke_prime_pow_le_mul_of_zero_char {p : ℕ} (hp : p.Prime) {k : ℤ} {a : ℂ}
    (ha : ‖a‖ ≤ (p : ℝ) ^ (((k : ℝ) - 1) / 2)) {f : ℕ → ℂ} (hf0 : f 0 = 1)
    (hf1 : f 1 = a) (hrec : ∀ r : ℕ, f (r + 2) = a * f (r + 1)) (r : ℕ) :
    ‖f r‖ ≤
      ((p ^ r).divisors.card : ℝ) * ((p ^ r : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  have h1 := norm_hecke_prime_pow_le_of_zero_char hp.one_lt.le ha hf0 hf1 hrec r
  have hcard : (1 : ℝ) ≤ ((p ^ r).divisors.card : ℝ) := by
    rw [card_divisors_prime_pow hp r]
    exact_mod_cast Nat.succ_pos r
  calc
    ‖f r‖ ≤ ((p ^ r : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) := h1
    _ = 1 * ((p ^ r : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) := (one_mul _).symm
    _ ≤ ((p ^ r).divisors.card : ℝ) * ((p ^ r : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) := by
      gcongr

/-- Auxiliary prime-power sequence for `exists_complex_hecke_prime_bound_not_divisor_bound`:
at `p = 2` it satisfies `f 0 = 1`, `f 1 = 2 * I`, `f (r + 2) = 2 * I * f (r + 1) - f r`;
at odd primes `p` it satisfies `f 0 = 1`, `f 1 = 0`, `f (r + 2) = -f r`. -/
private def nonRealSatakePrimePow (p : ℕ) : ℕ → ℂ
  | 0 => 1
  | 1 => if p = 2 then 2 * Complex.I else 0
  | r + 2 =>
    (if p = 2 then 2 * Complex.I else 0) * nonRealSatakePrimePow p (r + 1) -
      nonRealSatakePrimePow p r

/-- Sharpness counterexample: dropping the unit-symmetry condition `conj a_p = u⁻¹ a_p` breaks
prime-to-divisor propagation even for a normalized multiplicative weight-`1` sequence satisfying
the full level-one Hecke recurrence and `HasDelignePrimeBound`. Concretely, `a 2 = 2 * I` gives
`a 4 = a 2 * a 2 - 1 = -5` with `‖a 4‖ = 5 > 3 = d(4) * 4 ^ 0`. -/
theorem exists_complex_hecke_prime_bound_not_divisor_bound :
    ∃ a : ℕ → ℂ,
      a 1 = 1 ∧ a 2 = 2 * Complex.I ∧ a 4 = -5 ∧ a 4 = a 2 * a 2 - 1 ∧
      (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
      (∀ p : ℕ, p.Prime → ∀ r : ℕ,
        a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - (p : ℂ) ^ ((1 : ℤ) - 1) * a (p ^ r)) ∧
      HasDelignePrimeBound a 1 ∧ ¬ HasDeligneDivisorBound a 1 := by
  let a : ℕ → ℂ := fun n ↦
    ∏ p ∈ n.primeFactors, nonRealSatakePrimePow p (n.factorization p)
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = 1 := by simp [a]
  have ha_prime_pow :
      ∀ p : ℕ, p.Prime → ∀ r : ℕ, a (p ^ r) = nonRealSatakePrimePow p r := by
    intro p hp r
    rcases eq_or_ne r 0 with rfl | hr
    · simp [ha1, nonRealSatakePrimePow]
    · simp only [a, Nat.primeFactors_pow p hr, hp.primeFactors, Finset.prod_singleton,
        hp.factorization_pow, Finsupp.single_eq_same]
  have ha2 : a 2 = 2 * Complex.I := by
    have h2 : a (2 ^ 1) = nonRealSatakePrimePow 2 1 := ha_prime_pow 2 Nat.prime_two 1
    simpa only [pow_one, nonRealSatakePrimePow, ↓reduceIte] using h2
  have ha4 : a 4 = -5 := by
    have h4 : a 4 = nonRealSatakePrimePow 2 2 := ha_prime_pow 2 Nat.prime_two 2
    rw [h4]
    simp only [nonRealSatakePrimePow, ↓reduceIte]
    calc
      2 * Complex.I * (2 * Complex.I) - 1 = 4 * (Complex.I ^ 2) - 1 := by ring
      _ = -5 := by rw [Complex.I_sq]; norm_num
  have ha4_rec : a 4 = a 2 * a 2 - 1 := by
    rw [ha4, ha2]
    calc
      (-5 : ℂ) = 4 * Complex.I ^ 2 - 1 := by rw [Complex.I_sq]; norm_num
      _ = 2 * Complex.I * (2 * Complex.I) - 1 := by ring
  have hamul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n := by
    intro m n hcop
    rcases eq_or_ne m 0 with rfl | hm
    · have hn1 : n = 1 := by simpa using hcop
      subst hn1
      simp [ha0, ha1]
    rcases eq_or_ne n 0 with rfl | hn
    · have hm1 : m = 1 := by simpa using hcop
      subst hm1
      simp [ha0, ha1]
    simp only [a, Nat.factorization_mul hm hn, Nat.primeFactors_mul hm hn, Finsupp.add_apply]
    rw [Finset.prod_union hcop.disjoint_primeFactors]
    congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_not : p ∉ n.primeFactors :=
        Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
      have hndvd : ¬ p ∣ n := fun h ↦ hp_not (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hn⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_not : p ∉ m.primeFactors :=
        Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
      have hndvd : ¬ p ∣ m := fun h ↦ hp_not (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hm⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
  have harec : ∀ p : ℕ, p.Prime → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - (p : ℂ) ^ ((1 : ℤ) - 1) * a (p ^ r) := by
    intro p hp r
    rw [ha_prime_pow p hp (r + 2), ha_prime_pow p hp (r + 1), ha_prime_pow p hp r,
      ← pow_one p, ha_prime_pow p hp 1, sub_self, zpow_zero, one_mul]
    simp [nonRealSatakePrimePow]
  have hprime : HasDelignePrimeBound a 1 := by
    intro p hp
    rw [← pow_one p, ha_prime_pow p hp 1]
    simp only [nonRealSatakePrimePow, Int.cast_one, sub_self, zero_div, Real.rpow_zero, mul_one]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, le_refl]
    · simp [hp2]
  have hnot_div : ¬ HasDeligneDivisorBound a 1 := by
    intro hdiv
    have h4 := hdiv 4 (by omega)
    have hcard4 : (4 : ℕ).divisors.card = 3 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, card_divisors_prime_pow Nat.prime_two 2]
    rw [ha4, hcard4] at h4
    norm_num at h4
  exact ⟨a, ha1, ha2, ha4, ha4_rec, hamul, harec, hprime, hnot_div⟩

/-- Sharpness of the bad-prime constant `1`: relaxing `‖a p‖ ≤ p ^ ((k - 1) / 2)` to
`‖a p‖ ≤ 2 * p ^ ((k - 1) / 2)` in `f (r + 2) = a * f (r + 1)` violates the Deligne divisor
bound at `p ^ 2`. -/
theorem norm_badPrime_twice_bound_gt_divisor_bound (k : ℤ) {p : ℕ} (hp : p.Prime)
    {f : ℕ → ℂ} (hf0 : f 0 = 1) (hf1 : f 1 = (2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ))
    (hrec : ∀ r : ℕ, f (r + 2) = f 1 * f (r + 1)) :
    ((p ^ 2).divisors.card : ℝ) * ((p ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) < ‖f 2‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hr_pos : 0 < (p : ℝ) ^ (((k : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hp_pos _
  have hf2 : f 2 = f 1 ^ 2 := by
    rw [hecke_prime_pow_eq_pow_of_mul hf0 rfl hrec 2]
  have hnorm2 : ‖f 2‖ = 4 * ((p ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    rw [hf2, hf1, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      rpow_half_pow_eq_nat_pow_rpow hp.one_lt.le k 2]
    ring
  rw [hnorm2, card_divisors_prime_pow hp 2]
  have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    simpa only [← rpow_half_pow_eq_nat_pow_rpow hp.one_lt.le k 2] using pow_pos hr_pos 2
  have h34 : ((2 + 1 : ℕ) : ℝ) < 4 := by norm_num
  exact mul_lt_mul_of_pos_right h34 hp2_pos

/-! ### 3. Global Prime-to-Divisor Propagation -/

/-- A multiplicative sequence with `a 1 = 1` satisfying the Deligne divisor bound on every prime
power `p ^ r` satisfies `HasDeligneDivisorBound a k` everywhere. -/
theorem hasDeligneDivisorBound_of_prime_pow {a : ℕ → ℂ} {k : ℤ} (ha1 : a 1 = 1)
    (hamul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hapow : ∀ p r : ℕ, p.Prime →
      ‖a (p ^ r)‖ ≤ (r + 1 : ℝ) * ((p ^ r : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2)) :
    HasDeligneDivisorBound a k := by
  intro n hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p r hp _ =>
    rw [card_divisors_prime_pow hp r, Nat.cast_add, Nat.cast_one]
    exact hapow p r hp
  | zero => omega
  | one =>
    simp [ha1]
  | coprime m n hm hn' hcop ihm ihn =>
    have hm1 : 1 ≤ m := hm.le
    have hn1 : 1 ≤ n := hn'.le
    rw [hamul m n hcop, norm_mul, hcop.card_divisors_mul, Nat.cast_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    calc
      ‖a m‖ * ‖a n‖
        ≤ ((m.divisors.card : ℝ) * (m : ℝ) ^ (((k : ℝ) - 1) / 2)) *
            ((n.divisors.card : ℝ) * (n : ℝ) ^ (((k : ℝ) - 1) / 2)) :=
          mul_le_mul (ihm hm1) (ihn hn1) (norm_nonneg _) (by positivity)
      _ = (m.divisors.card : ℝ) * (n.divisors.card : ℝ) *
            ((m : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) - 1) / 2)) := by ring

/-- Helper: `(p ^ ((k - 1) / 2) : ℂ) ^ 2 = (p : ℂ) ^ (k - 1)` for `p : ℕ`. -/
private lemma ofReal_rpow_half_sq (p : ℕ) (k : ℤ) :
    (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ^ 2 = (p : ℂ) ^ (k - 1) := by
  have hk : (((k : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = ((k - 1 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), hk,
    Real.rpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast]

/-- Global prime-to-divisor propagation for multiplicative sequences with unit-symmetric Satake
recurrences at good primes and degenerate multiplicative recurrences at bad primes. -/
theorem HasDeligneGoodPrimeBound.hasDeligneDivisorBound_of_unit_symm_hecke {N : ℕ}
    {a : ℕ → ℂ} {k : ℤ} (hgood : HasDeligneGoodPrimeBound N a k) (ha1 : a 1 = 1)
    (hamul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) (χ : ℕ → ℂ)
    (hnorm : ∀ p : ℕ, p.Prime → p.Coprime N → ‖χ p‖ = 1)
    (hsym : ∀ p : ℕ, p.Prime → p.Coprime N → starRingEnd ℂ (a p) = (χ p)⁻¹ * a p)
    (hgood_rec : ∀ p : ℕ, p.Prime → p.Coprime N → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - χ p * (p : ℂ) ^ (k - 1) * a (p ^ r))
    (hbad_rec : ∀ p : ℕ, p.Prime → p ∣ N → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))
    (hbad_bound : ∀ p : ℕ, p.Prime → p ∣ N →
      ‖a p‖ ≤ (p : ℝ) ^ (((k : ℝ) - 1) / 2)) :
    HasDeligneDivisorBound a k := by
  refine hasDeligneDivisorBound_of_prime_pow ha1 hamul fun p r hp ↦ ?_
  by_cases hpN : p.Coprime N
  · have hbound := norm_hecke_prime_pow_le_of_unit_symm_deligne
      (R := (p : ℝ) ^ (((k : ℝ) - 1) / 2)) (by positivity) (hnorm p hp hpN)
      (hsym p hp hpN) (hgood p hp hpN) (f := fun j ↦ a (p ^ j)) (by simpa using ha1)
      (by simp) (fun m ↦ by simpa [ofReal_rpow_half_sq] using hgood_rec p hp hpN m) r
    simpa only [rpow_half_pow_eq_nat_pow_rpow hp.one_lt.le k r] using hbound
  · have hpdvd : p ∣ N := hp.dvd_iff_not_coprime.mpr hpN
    have hbound := norm_hecke_prime_pow_le_mul_of_zero_char hp (hbad_bound p hp hpdvd)
      (f := fun j ↦ a (p ^ j)) (by simpa using ha1) (by simp) (hbad_rec p hp hpdvd) r
    simpa only [card_divisors_prime_pow hp r, Nat.cast_add, Nat.cast_one] using hbound

/-- Global prime-to-divisor propagation from `HasDeligneGoodPrimeBound` for multiplicative
sequences with real good-prime coefficients and `a (p ^ (r + 2)) = a p * a (p ^ (r + 1))` at
bad primes. -/
theorem HasDeligneGoodPrimeBound.hasDeligneDivisorBound_of_real_hecke {N : ℕ} {a : ℕ → ℂ}
    {k : ℤ} (hgood : HasDeligneGoodPrimeBound N a k) (ha1 : a 1 = 1)
    (hamul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hreal : ∀ p : ℕ, p.Prime → p.Coprime N → (a p).im = 0)
    (hgood_rec : ∀ p : ℕ, p.Prime → p.Coprime N → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - (p : ℂ) ^ (k - 1) * a (p ^ r))
    (hbad_rec : ∀ p : ℕ, p.Prime → p ∣ N → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))
    (hbad_bound : ∀ p : ℕ, p.Prime → p ∣ N →
      ‖a p‖ ≤ (p : ℝ) ^ (((k : ℝ) - 1) / 2)) :
    HasDeligneDivisorBound a k :=
  hgood.hasDeligneDivisorBound_of_unit_symm_hecke ha1 hamul (fun _ ↦ 1)
    (fun _ _ _ ↦ norm_one)
    (fun p hp hpN ↦ by rw [inv_one, one_mul, Complex.conj_eq_iff_im.mpr (hreal p hp hpN)])
    (fun p hp hpN r ↦ by simpa using hgood_rec p hp hpN r) hbad_rec hbad_bound

/-- Global prime-to-divisor propagation from `HasDelignePrimeBound` for multiplicative sequences
with real good-prime coefficients, good-prime Hecke recurrences, and bounded bad-prime
coefficients. -/
theorem HasDelignePrimeBound.hasDeligneDivisorBound_of_real_hecke {a : ℕ → ℂ} {k : ℤ}
    (hprime : HasDelignePrimeBound a k) (N : ℕ) (ha1 : a 1 = 1)
    (hamul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hreal : ∀ p : ℕ, p.Prime → p.Coprime N → (a p).im = 0)
    (hgood_rec : ∀ p : ℕ, p.Prime → p.Coprime N → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - (p : ℂ) ^ (k - 1) * a (p ^ r))
    (hbad_rec : ∀ p : ℕ, p.Prime → p ∣ N → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))
    (hbad_bound : ∀ p : ℕ, p.Prime → p ∣ N →
      ‖a p‖ ≤ (p : ℝ) ^ (((k : ℝ) - 1) / 2)) :
    HasDeligneDivisorBound a k :=
  (hprime.hasDeligneGoodPrimeBound N).hasDeligneDivisorBound_of_real_hecke ha1 hamul hreal
    hgood_rec hbad_rec hbad_bound

end ModularForm

/-! ### 4. Eigenform and Newform Bridges -/

namespace HeckeRing.GL2

variable {N : ℕ} [NeZero N] {k : ℤ}

namespace Eigenform

/-- For a normalized full Hecke eigenform `f` of level `N` and weight `k`, the good-prime Deligne
bound and bad-prime bound `‖a p‖ ≤ p ^ ((k - 1) / 2)` for `p ∣ N` imply the Deligne divisor
bound. -/
theorem hasDeligneDivisorBound (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1)
    (hgood : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (hbad : ∀ p : ℕ, p.Prime → p ∣ N →
      ‖(qExpansion 1 f.toCuspForm).coeff p‖ ≤ (p : ℝ) ^ (((k : ℝ) - 1) / 2)) :
    ModularForm.HasDeligneDivisorBound (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k := by
  let χ₀ : DirichletCharacter ℂ N := MulChar.ofUnitHom f.χ
  refine hgood.hasDeligneDivisorBound_of_unit_symm_hecke h₁
    (fun _ _ hcop ↦ f.qExpansion_coeff_mul h₁ hcop) (fun p ↦ χ₀ p) ?_ ?_ ?_ ?_ hbad
  · intro p _ hpN
    rw [← ZMod.coe_unitOfCoprime p hpN]
    exact DirichletCharacter.unit_norm_eq_one χ₀ (ZMod.unitOfCoprime p hpN)
  · intro p hp hpN
    have heig := f.toEigenformAwayFromLevel.eigenvalue_eq_mul_conj hp hpN
    have hcoeff := f.qExpansion_coeff_eq_eigenvalue h₁ ⟨p, hp.pos⟩
    rw [PNat.mk_coe] at hcoeff
    have hcoeff' : (qExpansion 1 f.toCuspForm).coeff p =
        χ₀ p * conj ((qExpansion 1 f.toCuspForm).coeff p) := by
      rw [Eigenform.toEigenformAwayFromLevel_eigenvalue _ ⟨p, hp.pos⟩ hpN,
        Eigenform.toEigenformAwayFromLevel_χ, ← hcoeff] at heig
      simpa only [χ₀, ← ZMod.coe_unitOfCoprime p hpN, MulChar.ofUnitHom_coe] using heig
    have hχ_ne : χ₀ p ≠ 0 := by
      rw [← ZMod.coe_unitOfCoprime p hpN, show χ₀ = MulChar.ofUnitHom f.χ from rfl,
        MulChar.ofUnitHom_coe]
      exact Units.ne_zero _
    exact (eq_inv_mul_iff_mul_eq₀ hχ_ne).mpr hcoeff'.symm
  · intro p hp _ r
    simpa only [χ₀] using f.qExpansion_coeff_prime_pow_add_two h₁ hp r
  · intro p hp hpdvd r
    have hpN : ¬ p.Coprime N := hp.dvd_iff_not_coprime.mp hpdvd
    have hχ0 : χ₀ p = 0 := MulChar.map_nonunit χ₀ (by rwa [ZMod.isUnit_iff_coprime])
    have hrec := f.qExpansion_coeff_prime_pow_add_two h₁ hp r
    simpa only [χ₀, hχ0, zero_mul, sub_zero] using hrec

/-- For a normalized full Hecke eigenform satisfying the bad-prime bound at `p ∣ N`, the Deligne
divisor bound holds if and only if the Deligne good-prime bound holds. -/
theorem hasDeligneDivisorBound_iff_hasDeligneGoodPrimeBound (f : Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1)
    (hbad : ∀ p : ℕ, p.Prime → p ∣ N →
      ‖(qExpansion 1 f.toCuspForm).coeff p‖ ≤ (p : ℝ) ^ (((k : ℝ) - 1) / 2)) :
    ModularForm.HasDeligneDivisorBound (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k ↔
      ModularForm.HasDeligneGoodPrimeBound N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k :=
  ⟨fun h ↦ h.hasDeligneGoodPrimeBound N, fun h ↦ f.hasDeligneDivisorBound h₁ h hbad⟩

end Eigenform

namespace Newform

/-- **Unconditional bad-prime bound for newforms**: by Li's classification of bad-prime Hecke
eigenvalues, every newform `f` of level `N` and weight `k` satisfies
`‖a_p(f)‖ ≤ p ^ ((k - 1) / 2)` at every prime `p ∣ N`. -/
theorem norm_qExpansion_coeff_prime_le_of_dvd (f : Newform N k) {p : ℕ} (hp : p.Prime)
    (hpN : p ∣ N) :
    ‖(qExpansion 1 f.toCuspForm).coeff p‖ ≤ (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  have hle : f.dirichletLift.conductor.factorization p ≤ N.factorization p :=
    (Nat.factorization_le_iff_dvd f.dirichletLift.conductor_ne_zero (NeZero.ne N)).mpr
      f.dirichletLift.conductor_dvd_level p
  have hpos : 0 < N.factorization p := hp.factorization_pos_of_dvd (NeZero.ne N) hpN
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rcases hle.lt_or_eq with hc | hc
  · by_cases hN : N.factorization p = 1
    · have hc0 : f.dirichletLift.conductor.factorization p = 0 := by omega
      have hsq := f.qExpansion_coeff_prime_sq_of_factorization_eq_one hp hN hc0
      have hnorm_sq : ‖(qExpansion 1 f.toCuspForm).coeff p‖ ^ 2 ≤ (p : ℝ) ^ (k - 1) := by
        have h1 : ‖(qExpansion 1 f.toCuspForm).coeff p‖ ^ 2 =
            ‖TauCeti.primeToPart p f.dirichletLift p‖ * (p : ℝ) ^ (k - 2) := by
          simpa only [norm_pow, norm_mul, norm_zpow, Complex.norm_natCast] using congrArg norm hsq
        have hchar : ‖TauCeti.primeToPart p f.dirichletLift p‖ ≤ 1 :=
          DirichletCharacter.norm_le_one _ _
        have hp_le : (p : ℝ) ^ (k - 2) ≤ (p : ℝ) ^ (k - 1) :=
          zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
        calc
          ‖(qExpansion 1 f.toCuspForm).coeff p‖ ^ 2 ≤ 1 * (p : ℝ) ^ (k - 2) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_right hchar (by positivity)
          _ ≤ (p : ℝ) ^ (k - 1) := by simpa only [one_mul] using hp_le
      have hrhs : (p : ℝ) ^ (k - 1) = ((p : ℝ) ^ (((k : ℝ) - 1) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
          show (((k : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = ((k - 1 : ℤ) : ℝ) by push_cast; ring,
          Real.rpow_intCast]
      rw [hrhs] at hnorm_sq
      exact (abs_le_of_sq_le_sq' hnorm_sq (by positivity)).2
    · rw [f.qExpansion_coeff_prime_eq_zero_of_factorization_conductor_lt hp (by omega) hc,
        norm_zero]
      positivity
  · rw [f.norm_qExpansion_coeff_prime_of_factorization_conductor_eq hp hpN hc,
      Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hp_pos.le]
    refine le_of_eq ?_
    congr 1
    push_cast
    ring

/-- Every newform `f` of level `N` and weight `k` satisfies the Deligne divisor bound if and only if
it satisfies the Deligne good-prime bound at level `N`. -/
theorem hasDeligneDivisorBound_iff_hasDeligneGoodPrimeBound (f : Newform N k) :
    ModularForm.HasDeligneDivisorBound (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k ↔
      ModularForm.HasDeligneGoodPrimeBound N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k := by
  have heig : ModularForm.HasDeligneDivisorBound
        (fun n ↦ (qExpansion 1 f.toEigenform.toCuspForm).coeff n) k ↔
      ModularForm.HasDeligneGoodPrimeBound N
        (fun n ↦ (qExpansion 1 f.toEigenform.toCuspForm).coeff n) k :=
    f.toEigenform.hasDeligneDivisorBound_iff_hasDeligneGoodPrimeBound
      f.toEigenform_qExpansion_coeff_one fun p hp hpN ↦ by
        rw [f.toEigenform_toCuspForm]
        exact f.norm_qExpansion_coeff_prime_le_of_dvd hp hpN
  simpa only [Newform.toEigenform_toCuspForm] using heig

/-- At level `1`, a newform satisfies the Deligne divisor bound if and only if it satisfies the
Deligne prime bound. -/
theorem hasDeligneDivisorBound_iff_hasDelignePrimeBound_levelOne (f : Newform 1 k) :
    ModularForm.HasDeligneDivisorBound (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k ↔
      ModularForm.HasDelignePrimeBound (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k :=
  f.hasDeligneDivisorBound_iff_hasDeligneGoodPrimeBound.trans
    (ModularForm.hasDeligneGoodPrimeBound_one_iff _ _)

/-- A newform with trivial nebentypus `f.χ = 1` has purely real Fourier coefficients. -/
theorem qExpansion_coeff_im_eq_zero_of_χ_one (f : Newform N k) (hχ : f.χ = 1) (n : ℕ) :
    ((qExpansion 1 f.toCuspForm).coeff n).im = 0 :=
  (f.isSelfDual_iff_forall_im_coeff_eq_zero.mp (f.isSelfDual_of_χ_eq_one hχ)) n

namespace IsSelfDual

variable {f : Newform N k}

/-- For a self-dual newform, the extended nebentypus satisfies `χ(p) ^ 2 = 1` at every index `p`
coprime to `N`. -/
theorem dirichletLift_sq_eq_one (hf : f.IsSelfDual) {p : ℕ} (hpN : p.Coprime N) :
    f.dirichletLift p ^ 2 = 1 := by
  have hinv := hf.inv_χ
  have hu : f.χ (ZMod.unitOfCoprime p hpN) ^ 2 = 1 := by
    have h1 := DFunLike.congr_fun hinv (ZMod.unitOfCoprime p hpN)
    simp only [MonoidHom.inv_apply] at h1
    calc
      f.χ (ZMod.unitOfCoprime p hpN) ^ 2
        = f.χ (ZMod.unitOfCoprime p hpN) * f.χ (ZMod.unitOfCoprime p hpN) := sq _
      _ = (f.χ (ZMod.unitOfCoprime p hpN))⁻¹ * f.χ (ZMod.unitOfCoprime p hpN) :=
          congrArg (· * f.χ (ZMod.unitOfCoprime p hpN)) h1.symm
      _ = 1 := inv_mul_cancel _
  simpa only [f.dirichletLift_apply_of_coprime hpN, Units.val_pow_eq_pow_val,
    Units.val_one] using congrArg Units.val hu

/-- For a self-dual newform, `χ(p) = 1` or `χ(p) = -1` at every index `p` coprime to `N`. -/
theorem dirichletLift_eq_one_or_neg_one (hf : f.IsSelfDual) {p : ℕ} (hpN : p.Coprime N) :
    f.dirichletLift p = 1 ∨ f.dirichletLift p = -1 :=
  sq_eq_one_iff.mp (hf.dirichletLift_sq_eq_one hpN)

/-- At a good prime `p` where the nebentypus of a self-dual newform takes the value `-1`, the
`p`-th Fourier coefficient vanishes: `a_p(f) = 0`. -/
theorem qExpansion_coeff_prime_eq_zero_of_dirichletLift_eq_neg_one (hf : f.IsSelfDual) {p : ℕ}
    (hp : p.Prime) (hχ : f.dirichletLift p = -1) :
    (qExpansion 1 f.toCuspForm).coeff p = 0 := by
  have hpN : p.Coprime N := by
    by_contra h
    rw [f.dirichletLift_apply_eq_zero p h] at hχ
    norm_num at hχ
  have h1 := f.qExpansion_coeff_eq_dirichletLift_mul_conj hp hpN
  have h2 := (f.isSelfDual_iff_forall_conj_coeff_eq.mp hf) p
  rw [hχ, h2, neg_one_mul] at h1
  linear_combination h1 / 2

/-- At a prime `p` where the nebentypus of a self-dual newform takes the value `-1`, the Satake
parameters are `± p ^ ((k - 1) / 2)`. -/
theorem satakeParameters_of_dirichletLift_eq_neg_one (hf : f.IsSelfDual) {p : ℕ} (hp : p.Prime)
    (hχ : f.dirichletLift p = -1) :
    f.satakeParameters p =
      {(((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ),
        -(((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)} := by
  rw [f.satakeParameters_eq_pair_iff p,
    hf.qExpansion_coeff_prime_eq_zero_of_dirichletLift_eq_neg_one hp hχ, hχ]
  refine ⟨add_neg_cancel _, ?_⟩
  rw [mul_neg, ← sq, ModularForm.ofReal_rpow_half_sq p k, neg_one_mul]

/-- A self-dual newform satisfies the Deligne divisor bound if and only if
`‖a_p(f)‖ ≤ 2 * p ^ ((k - 1) / 2)` at every prime `p` with `χ(p) = 1`. -/
theorem hasDeligneDivisorBound_iff (hf : f.IsSelfDual) :
    ModularForm.HasDeligneDivisorBound (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k ↔
      ∀ p : ℕ, p.Prime → f.dirichletLift p = 1 →
        ‖(qExpansion 1 f.toCuspForm).coeff p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  rw [f.hasDeligneDivisorBound_iff_hasDeligneGoodPrimeBound,
    ModularForm.hasDeligneGoodPrimeBound_iff]
  refine ⟨fun h p hp hχ ↦ h p hp ?_, fun h p hp hpN ↦ ?_⟩
  · by_contra hncop
    rw [f.dirichletLift_apply_eq_zero p hncop] at hχ
    exact zero_ne_one hχ
  · rcases hf.dirichletLift_eq_one_or_neg_one hpN with hχ | hχ
    · exact h p hp hχ
    · rw [hf.qExpansion_coeff_prime_eq_zero_of_dirichletLift_eq_neg_one hp hχ, norm_zero]
      positivity

end IsSelfDual

end Newform

end HeckeRing.GL2

/-! ### 5. Eigenvalue Reality for Self-Adjoint Operators -/

namespace InnerProductSpace

/-- Every eigenvalue of a self-adjoint (symmetric) operator on a complex inner product space is
fixed by complex conjugation. -/
theorem conj_eigenvalue_eq_self_of_isSelfAdjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E → E} (hT : ∀ u w : E, ⟪T u, w⟫_ℂ = ⟪u, T w⟫_ℂ)
    {v : E} {μ : ℂ} (hv : T v = μ • v) (hv0 : v ≠ 0) :
    starRingEnd ℂ μ = μ := by
  have h1 : ⟪T v, v⟫_ℂ = starRingEnd ℂ μ * ⟪v, v⟫_ℂ := by
    rw [hv, inner_smul_left]
  have h2 : ⟪T v, v⟫_ℂ = μ * ⟪v, v⟫_ℂ := by
    rw [hT v v, hv, inner_smul_right]
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv0) (h1.symm.trans h2)

/-- Every eigenvalue of a self-adjoint (symmetric) operator on a complex inner product space has
zero imaginary part. -/
theorem im_eigenvalue_eq_zero_of_isSelfAdjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E → E} (hT : ∀ u w : E, ⟪T u, w⟫_ℂ = ⟪u, T w⟫_ℂ)
    {v : E} {μ : ℂ} (hv : T v = μ • v) (hv0 : v ≠ 0) :
    μ.im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_eigenvalue_eq_self_of_isSelfAdjoint hT hv hv0)

end InnerProductSpace

end
