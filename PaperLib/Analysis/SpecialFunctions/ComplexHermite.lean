/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.ComplexMGF
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction
import TauCeti.RingTheory.Polynomial.Hermite.Real

/-!
# Complex Probabilists' Hermite Polynomials, Gaussian Representations, and Diagonal Mehler Bounds

This module develops the complex-analytic theory of the probabilists' Hermite polynomials
`Polynomial.hermite n` (`He_n`), establishing the binomial translation identity over arbitrary
commutative rings, the exact horizontal-line $L^2(\gamma)$ norm identity, the Gaussian expectation
and Fourier--Hermite moment representations, the complex bilinear and diagonal Mehler expansions
for $|t| < 1$, and the resulting sharp pointwise complex Mehler envelope bound.

## Main declarations

* `Polynomial.hermite_aeval_add`, `Polynomial.hermite_comp_X_add_C`: binomial translation identity
  $\mathrm{He}_k(x + h) = \sum_{r=0}^k \binom{k}{r} \mathrm{He}_{k-r}(x) h^r$ over any commutative
  ring and its polynomial-composition form.
* `ProbabilityTheory.integrable_norm_sq_hermite_add_I_mul_gaussianReal`,
  `ProbabilityTheory.integral_norm_sq_hermite_add_I_mul_gaussianReal`,
  `ProbabilityTheory.integral_norm_sq_hermite_add_I_mul_gaussianReal_zero`,
  `ProbabilityTheory.integral_norm_sq_hermite_add_I_mul_gaussianReal_one`,
  `ProbabilityTheory.one_lt_integral_norm_sq_hermite_add_I_mul_gaussianReal_one`: horizontal-line
  $L^2(\gamma)$ integrability and norm identity with explicit witnesses at $k = 0$ and $k = 1$.
* `ProbabilityTheory.integrable_add_I_mul_pow_gaussianReal`,
  `ProbabilityTheory.hermite_aeval_complex_eq_integral`,
  `ProbabilityTheory.integrable_pow_mul_gaussianPDFReal_mul_cexp`,
  `ProbabilityTheory.integral_pow_mul_gaussianPDFReal_mul_cexp`: Gaussian expectation
  representation $\mathrm{He}_n(z) = \int_{\mathbb{R}} (z + i w)^n\,\mathrm{d}\gamma(w)$ and
  Fourier--Hermite moment transform of the standard Gaussian density.
* `Complex.hasSum_hermite_bilinear`, `Complex.hasSum_hermite_bilinear_cpow`,
  `Complex.hasSum_norm_sq_hermite_div_factorial`,
  `Complex.norm_hermite_div_sqrt_factorial_mul_exp_le`: complex bilinear Mehler series for
  $|t| < 1$, diagonal expansion, and sharp pointwise complex Mehler envelope bound for $0 < t < 1$.
* `Complex.not_norm_hermite_div_sqrt_factorial_mul_exp_le_zero`,
  `Complex.not_norm_hermite_div_sqrt_factorial_mul_exp_le_one`,
  `Complex.not_summable_norm_sq_hermite_div_factorial_one`: sharpness witnesses at $t = 0$
  ($n = 1, x = 1, y = 0$) and $t = 1$.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory TauCeti.Probability
open scoped ComplexConjugate Nat NNReal Topology

namespace Polynomial

/-! ### Binomial translation identity -/

private lemma hermite_aeval_add_pair {R : Type*} [CommRing R] (k : ℕ) (x h : R) :
    (aeval (x + h) (hermite k) =
      ∑ r ∈ Finset.range (k + 1),
        (Nat.choose k r : R) * aeval x (hermite (k - r)) * h ^ r) ∧
    (aeval (x + h) (hermite (k + 1)) =
      ∑ r ∈ Finset.range (k + 2),
        (Nat.choose (k + 1) r : R) * aeval x (hermite (k + 1 - r)) * h ^ r) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : aeval (x + h) (hermite (m + 2)) =
        (x + h) * aeval (x + h) (hermite (m + 1)) -
          ((m + 1 : ℕ) : R) * aeval (x + h) (hermite m) := by
      rw [hermite_add_two m, map_sub, map_mul, aeval_X, map_nsmul, nsmul_eq_mul]
    rw [hrec, ih.2, ih.1, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hxsplit :
        (∑ r ∈ Finset.range (m + 2),
          x * ((Nat.choose (m + 1) r : R) * aeval x (hermite (m + 1 - r)) * h ^ r)) -
          ∑ r ∈ Finset.range (m + 1),
            ((m + 1 : ℕ) : R) *
              ((Nat.choose m r : R) * aeval x (hermite (m - r)) * h ^ r) =
          ∑ r ∈ Finset.range (m + 2),
            (Nat.choose (m + 1) r : R) * aeval x (hermite (m + 2 - r)) * h ^ r := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m + 1)
        (fun r ↦ (Nat.choose (m + 1) r : R) * aeval x (hermite (m + 2 - r)) * h ^ r)]
      have hsub :
          (∑ r ∈ Finset.range (m + 1),
            x * ((Nat.choose (m + 1) r : R) * aeval x (hermite (m + 1 - r)) * h ^ r)) -
            ∑ r ∈ Finset.range (m + 1),
              ((m + 1 : ℕ) : R) *
                ((Nat.choose m r : R) * aeval x (hermite (m - r)) * h ^ r) =
            ∑ r ∈ Finset.range (m + 1),
              (Nat.choose (m + 1) r : R) * aeval x (hermite (m + 2 - r)) * h ^ r := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : m + 1 - r = (m - r) + 1 := by omega
        have h2 : m + 2 - r = (m - r) + 2 := by omega
        have hrec_r : x * aeval x (hermite ((m - r) + 1)) =
            aeval x (hermite ((m - r) + 2)) +
              ((m - r + 1 : ℕ) : R) * aeval x (hermite (m - r)) := by
          have hpol := congrArg (aeval x) (hermite_add_two (m - r))
          rw [map_sub, map_mul, aeval_X, map_nsmul, nsmul_eq_mul] at hpol
          linear_combination -hpol
        have hcomb : ((m + 1).choose r * (m - r + 1) : ℕ) = (m + 1) * m.choose r := by
          have hcm := Nat.choose_mul_succ_eq m r
          have hm1r : m + 1 - r = m - r + 1 := by omega
          rw [hm1r] at hcm
          linarith
        have hcombR : (Nat.choose (m + 1) r : R) * ((m - r + 1 : ℕ) : R) =
            ((m + 1 : ℕ) : R) * (Nat.choose m r : R) := by
          rw [← Nat.cast_mul, hcomb, Nat.cast_mul]
        rw [h1, h2]
        calc
          x * ((Nat.choose (m + 1) r : R) * aeval x (hermite ((m - r) + 1)) * h ^ r) -
              ((m + 1 : ℕ) : R) *
                ((Nat.choose m r : R) * aeval x (hermite (m - r)) * h ^ r)
              = (Nat.choose (m + 1) r : R) *
                  (x * aeval x (hermite ((m - r) + 1))) * h ^ r -
                  ((m + 1 : ℕ) : R) * (Nat.choose m r : R) *
                    aeval x (hermite (m - r)) * h ^ r := by ring
          _ = (Nat.choose (m + 1) r : R) * aeval x (hermite ((m - r) + 2)) * h ^ r +
                ((Nat.choose (m + 1) r : R) * ((m - r + 1 : ℕ) : R) -
                  ((m + 1 : ℕ) : R) * (Nat.choose m r : R)) *
                  aeval x (hermite (m - r)) * h ^ r := by
                rw [hrec_r]; ring
          _ = (Nat.choose (m + 1) r : R) * aeval x (hermite ((m - r) + 2)) * h ^ r := by
                rw [hcombR, sub_self, zero_mul, zero_mul, add_zero]
      have htop :
          x * ((Nat.choose (m + 1) (m + 1) : R) * aeval x (hermite (m + 1 - (m + 1))) *
              h ^ (m + 1)) =
            (Nat.choose (m + 1) (m + 1) : R) * aeval x (hermite (m + 2 - (m + 1))) *
              h ^ (m + 1) := by
        rw [Nat.sub_self, show m + 2 - (m + 1) = 1 by omega, hermite_zero, hermite_one]
        simp [mul_comm]
      linear_combination hsub + htop
    have hhsum :
        (∑ r ∈ Finset.range (m + 2),
          h * ((Nat.choose (m + 1) r : R) * aeval x (hermite (m + 1 - r)) * h ^ r)) =
          ∑ r ∈ Finset.range (m + 2),
            (Nat.choose (m + 1) r : R) * aeval x (hermite (m + 1 - r)) * h ^ (r + 1) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_succ']
      ring
    have hsplit :
        (∑ r ∈ Finset.range (m + 2),
            x * ((Nat.choose (m + 1) r : R) * aeval x (hermite (m + 1 - r)) * h ^ r)) +
          (∑ r ∈ Finset.range (m + 2),
            h * ((Nat.choose (m + 1) r : R) * aeval x (hermite (m + 1 - r)) * h ^ r)) -
          ∑ r ∈ Finset.range (m + 1),
            ((m + 1 : ℕ) : R) *
              ((Nat.choose m r : R) * aeval x (hermite (m - r)) * h ^ r) =
          (∑ r ∈ Finset.range (m + 2),
            (Nat.choose (m + 1) r : R) * aeval x (hermite (m + 2 - r)) * h ^ r) +
          ∑ r ∈ Finset.range (m + 2),
            (Nat.choose (m + 1) r : R) * aeval x (hermite (m + 1 - r)) * h ^ (r + 1) := by
      rw [add_sub_right_comm, hxsplit, hhsum]
    rw [hsplit]
    rw [Finset.sum_range_succ' (n := m + 1)
      (fun r ↦ (Nat.choose (m + 1) r : R) * aeval x (hermite (m + 2 - r)) * h ^ r),
      Finset.sum_range_succ (n := m + 1)
        (fun r ↦ (Nat.choose (m + 1) r : R) * aeval x (hermite (m + 1 - r)) * h ^ (r + 1))]
    rw [Finset.sum_range_succ' (n := m + 2)
      (fun r ↦ (Nat.choose (m + 2) r : R) * aeval x (hermite (m + 2 - r)) * h ^ r),
      Finset.sum_range_succ (n := m + 1)
        (fun r ↦ (Nat.choose (m + 2) (r + 1) : R) * aeval x (hermite (m + 2 - (r + 1))) *
          h ^ (r + 1))]
    have h0 :
        (Nat.choose (m + 1) 0 : R) * aeval x (hermite (m + 2 - 0)) * h ^ 0 =
          (Nat.choose (m + 2) 0 : R) * aeval x (hermite (m + 2 - 0)) * h ^ 0 := by simp
    have hlast :
        (Nat.choose (m + 1) (m + 1) : R) * aeval x (hermite (m + 1 - (m + 1))) *
            h ^ (m + 1 + 1) =
          (Nat.choose (m + 2) (m + 1 + 1) : R) *
            aeval x (hermite (m + 2 - (m + 1 + 1))) * h ^ (m + 1 + 1) := by
      simp
    have hmid :
        (∑ r ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) (r + 1) : R) * aeval x (hermite (m + 2 - (r + 1))) *
              h ^ (r + 1)) +
          ∑ r ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) r : R) * aeval x (hermite (m + 1 - r)) * h ^ (r + 1) =
          ∑ r ∈ Finset.range (m + 1),
            (Nat.choose (m + 2) (r + 1) : R) * aeval x (hermite (m + 2 - (r + 1))) *
              h ^ (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show m + 2 - (r + 1) = m + 1 - r by omega, Nat.choose_succ_succ (m + 1) r]
      push_cast
      ring
    linear_combination h0 + hlast + hmid

/-- **Binomial translation formula for probabilists' Hermite polynomials**: over any commutative
ring `R`, `He_k(x + h) = ∑ r ∈ range (k + 1), (k.choose r : R) * He_{k - r}(x) * h ^ r`. -/
theorem hermite_aeval_add {R : Type*} [CommRing R] (k : ℕ) (x h : R) :
    aeval (x + h) (hermite k) =
      ∑ r ∈ Finset.range (k + 1),
        (Nat.choose k r : R) * aeval x (hermite (k - r)) * h ^ r :=
  (hermite_aeval_add_pair k x h).1

/-- Polynomial-composition form of the binomial translation identity for `Polynomial.hermite`. -/
theorem hermite_comp_X_add_C (k : ℕ) (h : ℤ) :
    (hermite k).comp (X + C h) =
      ∑ r ∈ Finset.range (k + 1),
        C (Nat.choose k r : ℤ) * hermite (k - r) * C h ^ r := by
  have heq := hermite_aeval_add k X (C h)
  have hcomp : ∀ (m : ℕ) (p : ℤ[X]),
      eval₂ (Int.castRingHom ℤ[X]) p (hermite m) = (hermite m).comp p := fun m p ↦ by
    rw [eval₂_eq_sum, comp_eq_sum_left]
    simp [eq_intCast]
  simp only [aeval_def] at heq
  rw [← hcomp k (X + C h)]
  calc
    eval₂ (Int.castRingHom ℤ[X]) (X + C h) (hermite k)
        = ∑ r ∈ Finset.range (k + 1),
            ((Nat.choose k r : ℤ[X]) *
              eval₂ (Int.castRingHom ℤ[X]) X (hermite (k - r)) * C h ^ r) := by
          simpa using heq
    _ = ∑ r ∈ Finset.range (k + 1), C (Nat.choose k r : ℤ) * hermite (k - r) * C h ^ r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hcomp (k - r) X, comp_X]
          simp [eq_intCast]

end Polynomial

namespace ProbabilityTheory

/-! ### Horizontal-line $L^2(\gamma)$ norm identity -/

private lemma aeval_complex_add_I_mul_eq_sum (k : ℕ) (x y : ℝ) :
    aeval ((x : ℂ) + Complex.I * y) (hermite k) / Real.sqrt (k ! : ℝ) =
      ∑ r ∈ Finset.range (k + 1),
        ((Nat.choose k r : ℂ) * (Complex.I * y) ^ r / Real.sqrt (k ! : ℝ)) *
          (aeval x (hermite (k - r)) : ℂ) := by
  rw [Polynomial.hermite_aeval_add k (x : ℂ) (Complex.I * y), Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcast : aeval (x : ℂ) (hermite (k - r)) = (aeval x (hermite (k - r)) : ℂ) := by
    simpa using aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ) x (hermite (k - r))
  rw [hcast]
  ring

private lemma norm_sq_hermite_add_I_mul_eq_sum (k : ℕ) (x y : ℝ) :
    ‖aeval ((x : ℂ) + Complex.I * y) (hermite k) / Real.sqrt (k ! : ℝ)‖ ^ 2 =
      ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1),
        (((Nat.choose k r : ℂ) * (Complex.I * y) ^ r / Real.sqrt (k ! : ℝ)) *
            star ((Nat.choose k s : ℂ) * (Complex.I * y) ^ s / Real.sqrt (k ! : ℝ))).re *
          (aeval x (hermite (k - r)) * aeval x (hermite (k - s))) := by
  let c : ℕ → ℂ := fun r ↦
    (Nat.choose k r : ℂ) * (Complex.I * y) ^ r / Real.sqrt (k ! : ℝ)
  have hsum : aeval ((x : ℂ) + Complex.I * y) (hermite k) / Real.sqrt (k ! : ℝ) =
      ∑ r ∈ Finset.range (k + 1), c r * (aeval x (hermite (k - r)) : ℂ) :=
    aeval_complex_add_I_mul_eq_sum k x y
  have hmul :
      ((‖aeval ((x : ℂ) + Complex.I * y) (hermite k) / Real.sqrt (k ! : ℝ)‖ ^ 2 : ℝ) : ℂ) =
        (∑ r ∈ Finset.range (k + 1), c r * (aeval x (hermite (k - r)) : ℂ)) *
          star (∑ s ∈ Finset.range (k + 1), c s * (aeval x (hermite (k - s)) : ℂ)) := by
    rw [← hsum, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
    rfl
  have hre := congrArg Complex.re hmul
  rw [Complex.ofReal_re] at hre
  rw [hre, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hstar : star (c s * (aeval x (hermite (k - s)) : ℂ)) =
      star (c s) * (aeval x (hermite (k - s)) : ℂ) := by
    rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal]
  rw [hstar, show c r * (aeval x (hermite (k - r)) : ℂ) *
      (star (c s) * (aeval x (hermite (k - s)) : ℂ)) =
      (c r * star (c s)) *
        ((aeval x (hermite (k - r)) * aeval x (hermite (k - s)) : ℝ) : ℂ) by
    push_cast; ring, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re]

private lemma integrable_hermite_mul_hermite_gaussianReal (m n : ℕ) :
    Integrable (fun x : ℝ ↦ aeval x (hermite m) * aeval x (hermite n))
      (gaussianReal 0 1) := by
  have hm := TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ m)
  have hn := TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ n)
  exact (hm.integrable_mul hn).congr (Eventually.of_forall fun x ↦ by
    simp [TauCeti.eval_hermiteℝ])

/-- On every horizontal line `x ↦ x + I * y`, the squared modulus of `He_k(x + I * y) / √(k!)`
is integrable against the standard real Gaussian measure `gaussianReal 0 1`. -/
theorem integrable_norm_sq_hermite_add_I_mul_gaussianReal (k : ℕ) (y : ℝ) :
    Integrable
      (fun x : ℝ ↦
        ‖aeval ((x : ℂ) + Complex.I * y) (hermite k) / Real.sqrt (k ! : ℝ)‖ ^ 2)
      (gaussianReal 0 1) := by
  have heq :
      (fun x : ℝ ↦
        ‖aeval ((x : ℂ) + Complex.I * y) (hermite k) / Real.sqrt (k ! : ℝ)‖ ^ 2) =
      fun x : ℝ ↦ ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1),
        (((Nat.choose k r : ℂ) * (Complex.I * y) ^ r / Real.sqrt (k ! : ℝ)) *
            star ((Nat.choose k s : ℂ) * (Complex.I * y) ^ s / Real.sqrt (k ! : ℝ))).re *
          (aeval x (hermite (k - r)) * aeval x (hermite (k - s))) :=
    funext fun x ↦ norm_sq_hermite_add_I_mul_eq_sum k x y
  rw [heq]
  refine integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ ?_
  exact (integrable_hermite_mul_hermite_gaussianReal (k - r) (k - s)).const_mul _

/-- **Horizontal-line $L^2(\gamma)$ norm identity**: for every `k : ℕ` and `y : ℝ`,
`∫ x, ‖He_k(x + I * y) / √(k!)‖^2 ∂(gaussianReal 0 1)` equals
`∑ r ∈ range (k + 1), C(k, r) * y^(2r) / r!`. -/
theorem integral_norm_sq_hermite_add_I_mul_gaussianReal (k : ℕ) (y : ℝ) :
    ∫ x : ℝ,
        ‖aeval ((x : ℂ) + Complex.I * y) (hermite k) / Real.sqrt (k ! : ℝ)‖ ^ 2
          ∂(gaussianReal 0 1) =
      ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) * y ^ (2 * r) / (r ! : ℝ) := by
  let c : ℕ → ℂ := fun r ↦
    (Nat.choose k r : ℂ) * (Complex.I * y) ^ r / Real.sqrt (k ! : ℝ)
  have heq :
      (fun x : ℝ ↦
        ‖aeval ((x : ℂ) + Complex.I * y) (hermite k) / Real.sqrt (k ! : ℝ)‖ ^ 2) =
      fun x : ℝ ↦ ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1),
        (c r * star (c s)).re *
          (aeval x (hermite (k - r)) * aeval x (hermite (k - s))) :=
    funext fun x ↦ norm_sq_hermite_add_I_mul_eq_sum k x y
  rw [heq, integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦
    (integrable_hermite_mul_hermite_gaussianReal (k - r) (k - s)).const_mul _]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦
    (integrable_hermite_mul_hermite_gaussianReal (k - r) (k - s)).const_mul _]
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hinner :
      (∑ s ∈ Finset.range (k + 1),
        ∫ x : ℝ, (c r * star (c s)).re *
          (aeval x (hermite (k - r)) * aeval x (hermite (k - s))) ∂(gaussianReal 0 1)) =
        (c r * star (c r)).re * ((k - r)! : ℝ) := by
    have hterm : ∀ s ∈ Finset.range (k + 1),
        (∫ x : ℝ, (c r * star (c s)).re *
          (aeval x (hermite (k - r)) * aeval x (hermite (k - s))) ∂(gaussianReal 0 1)) =
          if s = r then (c r * star (c r)).re * ((k - r)! : ℝ) else 0 := by
      intro s hs
      have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
      by_cases hsr : s = r
      · subst hsr
        simp
      · have hne : k - r ≠ k - s := fun h ↦ hsr (by omega)
        simp [hsr, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hr]
  rw [hinner]
  have hnorm_c : (c r * star (c r)).re = ‖c r‖ ^ 2 := by
    have h1 : ((‖c r‖ ^ 2 : ℝ) : ℂ) = c r * star (c r) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
      rfl
    exact (congrArg Complex.re h1).symm
  rw [hnorm_c]
  dsimp only [c]
  rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [div_pow, mul_pow, ← pow_mul, mul_comm r 2, pow_mul, sq_abs, ← pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg k !)]
  have hfac_k : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfac_r : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hchoose : (Nat.choose k r : ℝ) * (r ! : ℝ) * ((k - r)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
  field_simp [hfac_k, hfac_r]
  linear_combination (Nat.choose k r : ℝ) * y ^ (2 * r) * hchoose

/-- Specialization of the horizontal-line $L^2(\gamma)$ norm identity at `k = 0`:
`∫ x, ‖He_0(x + I * y) / √(0!)‖^2 ∂(gaussianReal 0 1) = 1`. -/
theorem integral_norm_sq_hermite_add_I_mul_gaussianReal_zero (y : ℝ) :
    ∫ x : ℝ,
        ‖aeval ((x : ℂ) + Complex.I * y) (hermite 0) / Real.sqrt (0 ! : ℝ)‖ ^ 2
          ∂(gaussianReal 0 1) = 1 := by
  rw [integral_norm_sq_hermite_add_I_mul_gaussianReal 0 y]
  simp

/-- Specialization of the horizontal-line $L^2(\gamma)$ norm identity at `k = 1`:
`∫ x, ‖He_1(x + I * y) / √(1!)‖^2 ∂(gaussianReal 0 1) = 1 + y ^ 2`. -/
theorem integral_norm_sq_hermite_add_I_mul_gaussianReal_one (y : ℝ) :
    ∫ x : ℝ,
        ‖aeval ((x : ℂ) + Complex.I * y) (hermite 1) / Real.sqrt (1 ! : ℝ)‖ ^ 2
          ∂(gaussianReal 0 1) = 1 + y ^ 2 := by
  rw [integral_norm_sq_hermite_add_I_mul_gaussianReal 1 y, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num

/-- Strict amplification witness off the real axis: at `k = 1` and any `y ≠ 0`, the
horizontal-line `L²(γ)` norm strictly exceeds `1`. -/
theorem one_lt_integral_norm_sq_hermite_add_I_mul_gaussianReal_one {y : ℝ} (hy : y ≠ 0) :
    1 < ∫ x : ℝ,
        ‖aeval ((x : ℂ) + Complex.I * y) (hermite 1) / Real.sqrt (1 ! : ℝ)‖ ^ 2
          ∂(gaussianReal 0 1) := by
  rw [integral_norm_sq_hermite_add_I_mul_gaussianReal_one]
  linarith [sq_pos_of_ne_zero hy]

/-! ### Complex Gaussian expectation and Fourier--Hermite moment transform -/

/-- For every `n : ℕ` and `z : ℂ`, `w ↦ (z + I * w) ^ n` is integrable against
`gaussianReal 0 1`. -/
theorem integrable_add_I_mul_pow_gaussianReal (n : ℕ) (z : ℂ) :
    Integrable (fun w : ℝ ↦ (z + Complex.I * w) ^ n) (gaussianReal 0 1) := by
  have heq : (fun w : ℝ ↦ (z + Complex.I * w) ^ n) =
      fun w : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (z ^ k * Complex.I ^ (n - k) * (Nat.choose n k : ℂ)) * ((w ^ (n - k) : ℝ) : ℂ) := by
    funext w
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    push_cast
    ring
  rw [heq]
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have hpow : Integrable (fun w : ℝ ↦ ((w ^ (n - k) : ℝ) : ℂ)) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 (n - k)).ofReal
  exact hpow.const_mul _

private lemma hermite_aeval_complex_eq_integral_pair (n : ℕ) (z : ℂ) :
    (aeval z (hermite n) = ∫ w : ℝ, (z + Complex.I * w) ^ n ∂(gaussianReal 0 1)) ∧
    (aeval z (hermite (n + 1)) =
      ∫ w : ℝ, (z + Complex.I * w) ^ (n + 1) ∂(gaussianReal 0 1)) := by
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    have hint_z : Integrable (fun _ : ℝ ↦ z) (gaussianReal 0 1) := integrable_const z
    have hint_w : Integrable (fun w : ℝ ↦ Complex.I * (w : ℂ)) (gaussianReal 0 1) :=
      ((TauCeti.integrable_pow_gaussianReal 0 1 1).congr
        (Eventually.of_forall fun w ↦ by simp)).ofReal.const_mul Complex.I
    rw [hermite_one, aeval_X]
    simp_rw [zero_add, pow_one]
    rw [integral_add hint_z hint_w, integral_const, integral_const_mul,
      Complex.real_smul, integral_complex_ofReal, integral_id_gaussianReal]
    simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    let f : ℝ → ℂ := fun w ↦ (z + Complex.I * w) ^ (m + 1)
    let f' : ℝ → ℂ := fun w ↦ ((m + 1 : ℕ) : ℂ) * Complex.I * (z + Complex.I * w) ^ m
    have hf_deriv : ∀ w : ℝ, HasDerivAt f (f' w) w := fun w ↦ by
      have hlin : HasDerivAt (fun w : ℝ ↦ z + Complex.I * (w : ℂ)) Complex.I w := by
        have h1 : HasDerivAt (fun w : ℝ ↦ (w : ℂ)) 1 w := Complex.ofRealCLM.hasDerivAt
        simpa using (h1.const_mul Complex.I).const_add z
      have hpow : HasDerivAt (fun u : ℂ ↦ u ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (z + Complex.I * (w : ℂ)) ^ m) (z + Complex.I * (w : ℂ)) := by
        simpa using hasDerivAt_pow (m + 1) (z + Complex.I * (w : ℂ))
      refine (hpow.scomp w hlin).congr_deriv ?_
      dsimp only [f']
      rw [smul_eq_mul]
      ring
    have hderiv_eq : deriv f = f' := funext fun w ↦ (hf_deriv w).deriv
    have hwf_int : Integrable (fun w : ℝ ↦ (w - 0) • f w) (gaussianReal 0 1) := by
      have hmul_eq : (fun w : ℝ ↦ (w - 0) • f w) = fun w : ℝ ↦ (w : ℂ) * f w := by
        funext w; rw [sub_zero, Complex.real_smul]
      rw [hmul_eq]
      have hdecomp : (fun w : ℝ ↦ (w : ℂ) * f w) =
          fun w : ℝ ↦ Complex.I⁻¹ * (f w * (z + Complex.I * w) - z * f w) := by
        funext w
        dsimp only [f]
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]
        ring
      rw [hdecomp]
      refine Integrable.const_mul ?_ _
      exact (integrable_add_I_mul_pow_gaussianReal (m + 2) z |>.congr
        (Eventually.of_forall fun w ↦ by dsimp only [f]; rw [pow_succ])).sub
        ((integrable_add_I_mul_pow_gaussianReal (m + 1) z).const_mul z)
    have hdf_int : Integrable (deriv f) (gaussianReal 0 1) := by
      rw [hderiv_eq]
      exact (integrable_add_I_mul_pow_gaussianReal m z).const_mul _
    have hibp := integral_sub_smul_eq_smul_integral_deriv_gaussianReal 0 1 f
      (fun w ↦ (hf_deriv w).differentiableAt) hwf_int hdf_int
    have hibp' : ∫ w : ℝ, (w : ℂ) * (z + Complex.I * w) ^ (m + 1) ∂(gaussianReal 0 1) =
        ((m + 1 : ℕ) : ℂ) * Complex.I *
          ∫ w : ℝ, (z + Complex.I * w) ^ m ∂(gaussianReal 0 1) := by
      simpa only [sub_zero, Complex.real_smul, NNReal.coe_one, one_smul, hderiv_eq, f',
        integral_const_mul] using hibp
    have hsplit : (fun w : ℝ ↦ (z + Complex.I * w) ^ (m + 2)) =
        fun w : ℝ ↦ z * (z + Complex.I * w) ^ (m + 1) +
          Complex.I * ((w : ℂ) * (z + Complex.I * w) ^ (m + 1)) := by
      funext w
      rw [pow_succ']
      ring
    have hz_int : Integrable (fun w : ℝ ↦ z * (z + Complex.I * w) ^ (m + 1))
        (gaussianReal 0 1) :=
      (integrable_add_I_mul_pow_gaussianReal (m + 1) z).const_mul z
    have hiw_int : Integrable (fun w : ℝ ↦ Complex.I * ((w : ℂ) * (z + Complex.I * w) ^ (m + 1)))
        (gaussianReal 0 1) := by
      refine Integrable.const_mul ?_ Complex.I
      simpa [sub_zero, Complex.real_smul] using hwf_int
    rw [hsplit, integral_add hz_int hiw_int, integral_const_mul, integral_const_mul, hibp']
    rw [← ih.2, ← ih.1, hermite_add_two m, map_sub, map_mul, aeval_X, map_nsmul, nsmul_eq_mul]
    calc
      z * aeval z (hermite (m + 1)) - ((m + 1 : ℕ) : ℂ) * aeval z (hermite m)
          = z * aeval z (hermite (m + 1)) +
              Complex.I * (((m + 1 : ℕ) : ℂ) * Complex.I * aeval z (hermite m)) := by
            linear_combination -((m + 1 : ℕ) : ℂ) * aeval z (hermite m) * Complex.I_sq

/-- **Complex Gaussian expectation representation**: for every `n : ℕ` and `z : ℂ`,
`He_n(z) = ∫ w : ℝ, (z + I * w) ^ n ∂(gaussianReal 0 1)`. -/
theorem hermite_aeval_complex_eq_integral (n : ℕ) (z : ℂ) :
    aeval z (hermite n) = ∫ w : ℝ, (z + Complex.I * w) ^ n ∂(gaussianReal 0 1) :=
  (hermite_aeval_complex_eq_integral_pair n z).1

/-- Integrability of `u ↦ u ^ n * gaussianPDFReal 0 1 u * exp (I * u * z)` on `ℝ`. -/
theorem integrable_pow_mul_gaussianPDFReal_mul_cexp (n : ℕ) (z : ℂ) :
    Integrable (fun u : ℝ ↦
      (u : ℂ) ^ n * (gaussianPDFReal 0 1 u : ℂ) * Complex.exp (Complex.I * u * z)) := by
  have hi : Integrable (fun u : ℝ ↦ (u : ℂ) ^ n * Complex.exp ((Complex.I * z) * u))
      (gaussianReal 0 1) :=
    integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet (by simp) n
  rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero] at hi
  refine hi.congr (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [Complex.real_smul, mul_right_comm Complex.I z (u : ℂ)]
  ring

private lemma iteratedDeriv_cexp_half_sq (n : ℕ) (ζ : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (w ^ 2 / 2)) ζ =
      Complex.I ^ n * aeval (-Complex.I * ζ) (hermite n) * Complex.exp (ζ ^ 2 / 2) := by
  induction n generalizing ζ with
  | zero => simp
  | succ n ih =>
    have hP : HasDerivAt (fun w : ℂ ↦ aeval (-Complex.I * w) (hermite n))
        (aeval (-Complex.I * ζ) (derivative (hermite n)) * (-Complex.I)) ζ := by
      have hlin : HasDerivAt (fun w : ℂ ↦ -Complex.I * w) (-Complex.I) ζ := by
        simpa using (hasDerivAt_id' ζ).const_mul (-Complex.I)
      exact ((hermite n).hasDerivAt_aeval (-Complex.I * ζ)).comp ζ hlin
    have hE : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2 / 2))
        (ζ * Complex.exp (ζ ^ 2 / 2)) ζ := by
      have hq : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) ζ ζ := by
        simpa using (hasDerivAt_pow 2 ζ).div_const 2
      exact hq.cexp.congr_deriv (by ring)
    rw [iteratedDeriv_succ, funext ih]
    refine ((hP.const_mul (Complex.I ^ n)).mul hE).deriv.trans ?_
    rw [pow_succ, hermite_succ, map_sub, map_mul, aeval_X]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- **Fourier--Hermite moment transform of the standard Gaussian density**: for every `n : ℕ` and
`z : ℂ`,
`∫ u : ℝ, u ^ n * gaussianPDFReal 0 1 u * exp (I * u * z) = I ^ n * He_n(z) * exp (-z ^ 2 / 2)`. -/
theorem integral_pow_mul_gaussianPDFReal_mul_cexp (n : ℕ) (z : ℂ) :
    ∫ u : ℝ, (u : ℂ) ^ n * (gaussianPDFReal 0 1 u : ℂ) * Complex.exp (Complex.I * u * z) =
      Complex.I ^ n * aeval z (hermite n) * Complex.exp (-(z ^ 2 / 2)) := by
  have hm : complexMGF id (gaussianReal 0 1) = fun ζ : ℂ ↦ Complex.exp (ζ ^ 2 / 2) := by
    funext ζ
    simpa using complexMGF_id_gaussianReal (μ := 0) (v := 1) ζ
  have hz : (Complex.I * z).re ∈ interior (integrableExpSet (id : ℝ → ℝ) (gaussianReal 0 1)) := by
    simp
  have h1 := iteratedDeriv_complexMGF (X := id) (μ := gaussianReal 0 1) hz n
  rw [hm, iteratedDeriv_cexp_half_sq n (Complex.I * z)] at h1
  have harg : -Complex.I * (Complex.I * z) = z := by
    linear_combination -z * Complex.I_sq
  have hsq : (Complex.I * z) ^ 2 / 2 = -(z ^ 2 / 2) := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [harg, hsq] at h1
  rw [h1]
  simp only [id_eq]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [Complex.real_smul, mul_right_comm Complex.I z (u : ℂ)]
  ring

end ProbabilityTheory

namespace Complex

/-! ### Complex bilinear Mehler identity and diagonal envelope bound -/

private lemma integrable_exp_abs_mul_gaussianReal (a b : ℝ) (hb : b < 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (a * |x| + b * x ^ 2)) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have hε : 0 < (1 / 2 - b) / 2 := by linarith
  have hbound : Integrable
      (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (a ^ 2 / (2 * (1 / 2 - b))) *
        Real.exp (-((1 / 2 - b) / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hε).const_mul _
  refine hbound.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one,
    Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : 0 ≤ (|a| - (1 / 2 - b) * |x|) ^ 2 := sq_nonneg _
  have hquad : |a| * |x| ≤ a ^ 2 / (2 * (1 / 2 - b)) + ((1 / 2 - b) / 2) * x ^ 2 := by
    have h2 : 0 < 2 * (1 / 2 - b) := by linarith
    have hnum : (2 * (1 / 2 - b)) * (|a| * |x|) ≤
        a ^ 2 + (1 / 2 - b) ^ 2 * x ^ 2 := by
      rw [← sq_abs a, ← sq_abs x]
      nlinarith [hsq]
    have hdiv := div_le_div_of_nonneg_right hnum h2.le
    calc
      |a| * |x| = ((2 * (1 / 2 - b)) * (|a| * |x|)) / (2 * (1 / 2 - b)) := by
        rw [mul_div_cancel_left₀ _ h2.ne']
      _ ≤ (a ^ 2 + (1 / 2 - b) ^ 2 * x ^ 2) / (2 * (1 / 2 - b)) := hdiv
      _ = a ^ 2 / (2 * (1 / 2 - b)) + ((1 / 2 - b) / 2) * x ^ 2 := by
        rw [add_div]
        congr 1
        have h12 : (1 / 2 - b) ≠ 0 := by linarith
        field_simp [h2.ne', h12]
  have ha : a * |x| ≤ |a| * |x| := mul_le_mul_of_nonneg_right (le_abs_self a) (abs_nonneg x)
  linarith

private lemma integrable_exp_prod_gaussianReal {t : ℝ} (ht : |t| < 1) (z₁ z₂ : ℂ) :
    Integrable
      (fun p : ℝ × ℝ ↦ Real.exp (|t| * ‖z₁ + Complex.I * p.1‖ * ‖z₂ + Complex.I * p.2‖))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hb : |t| / 2 < 1 / 2 := by linarith
  have hf₁ : Integrable (fun u : ℝ ↦ Real.exp (|t| * ‖z₂‖ * |u| + |t| / 2 * u ^ 2))
      (gaussianReal 0 1) := integrable_exp_abs_mul_gaussianReal _ _ hb
  have hf₂ : Integrable (fun w : ℝ ↦ Real.exp (|t| * ‖z₁‖ * |w| + |t| / 2 * w ^ 2))
      (gaussianReal 0 1) := integrable_exp_abs_mul_gaussianReal _ _ hb
  have hprod : Integrable
      (fun p : ℝ × ℝ ↦
        Real.exp (|t| * ‖z₁‖ * ‖z₂‖) *
          (Real.exp (|t| * ‖z₂‖ * |p.1| + |t| / 2 * p.1 ^ 2) *
            Real.exp (|t| * ‖z₁‖ * |p.2| + |t| / 2 * p.2 ^ 2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (hf₁.mul_prod hf₂).const_mul _
  refine hprod.mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  gcongr
  have h1 : ‖z₁ + Complex.I * p.1‖ ≤ ‖z₁‖ + |p.1| := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖z₂ + Complex.I * p.2‖ ≤ ‖z₂‖ + |p.2| := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hmul : |t| * ‖z₁ + Complex.I * p.1‖ * ‖z₂ + Complex.I * p.2‖ ≤
      |t| * (‖z₁‖ + |p.1|) * (‖z₂‖ + |p.2|) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      (abs_nonneg t)
  have ham : 2 * |p.1| * |p.2| ≤ p.1 ^ 2 + p.2 ^ 2 := by
    rw [← sq_abs p.1, ← sq_abs p.2]
    nlinarith [sq_nonneg (|p.1| - |p.2|)]
  have hcross : |t| * |p.1| * |p.2| ≤ |t| / 2 * p.1 ^ 2 + |t| / 2 * p.2 ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ham (abs_nonneg t)
    linarith
  linarith

private lemma integrable_norm_add_I_mul_pow_gaussianReal (n : ℕ) (z : ℂ) :
    Integrable (fun w : ℝ ↦ ‖z + Complex.I * w‖ ^ n) (gaussianReal 0 1) := by
  have heq : (fun w : ℝ ↦ ‖z + Complex.I * w‖ ^ n) =
      fun w : ℝ ↦ ‖(z + Complex.I * w) ^ n‖ := by
    funext w; rw [norm_pow]
  rw [heq]
  exact (ProbabilityTheory.integrable_add_I_mul_pow_gaussianReal n z).norm

private lemma summable_norm_hermite_bilinear_integrand
    {t : ℝ} (ht : |t| < 1) (z₁ z₂ : ℂ) :
    Summable fun n : ℕ ↦
      ∫ w : ℝ, ‖(t : ℂ) ^ n / (n ! : ℂ) * aeval z₁ (hermite n) *
        (z₂ + Complex.I * w) ^ n‖ ∂(gaussianReal 0 1) := by
  let G : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    (|t| * ‖z₁ + Complex.I * p.1‖ * ‖z₂ + Complex.I * p.2‖) ^ n / (n ! : ℝ)
  have hG_int : ∀ n : ℕ, Integrable (G n) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    intro n
    have h1 := integrable_norm_add_I_mul_pow_gaussianReal n z₁
    have h2 := integrable_norm_add_I_mul_pow_gaussianReal n z₂
    refine ((h1.mul_prod h2).const_mul (|t| ^ n / (n ! : ℝ))).congr
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [G]
    rw [mul_pow, mul_pow]
    ring
  have hdom := hasSum_integral_of_dominated_convergence
    (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
    (f := fun p : ℝ × ℝ ↦ Real.exp (|t| * ‖z₁ + Complex.I * p.1‖ * ‖z₂ + Complex.I * p.2‖))
    G (fun n ↦ (hG_int n).1)
    (fun n ↦ Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (by dsimp only [G]; positivity)])
    (Eventually.of_forall fun p ↦ Real.summable_pow_div_factorial _)
    ((integrable_exp_prod_gaussianReal ht z₁ z₂).congr (Eventually.of_forall fun p ↦ by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]))
    (Eventually.of_forall fun p ↦ by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial _).hasSum)
  refine hdom.summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    fun n ↦ ?_
  have hprod_eq :
      ∫ p : ℝ × ℝ, G n p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
        (|t| ^ n / (n ! : ℝ)) *
          ((∫ u : ℝ, ‖z₁ + Complex.I * u‖ ^ n ∂(gaussianReal 0 1)) *
            (∫ w : ℝ, ‖z₂ + Complex.I * w‖ ^ n ∂(gaussianReal 0 1))) := by
    have hGe : (fun p : ℝ × ℝ ↦ G n p) = fun p : ℝ × ℝ ↦
        (|t| ^ n / (n ! : ℝ)) * (‖z₁ + Complex.I * p.1‖ ^ n * ‖z₂ + Complex.I * p.2‖ ^ n) := by
      funext p; dsimp only [G]; rw [mul_pow, mul_pow]; ring
    rw [hGe, integral_const_mul,
      integral_prod_mul (fun u : ℝ ↦ ‖z₁ + Complex.I * u‖ ^ n)
        (fun w : ℝ ↦ ‖z₂ + Complex.I * w‖ ^ n)]
  rw [hprod_eq]
  have hnorm_hermite : ‖aeval z₁ (hermite n)‖ ≤
      ∫ u : ℝ, ‖z₁ + Complex.I * u‖ ^ n ∂(gaussianReal 0 1) := by
    rw [ProbabilityTheory.hermite_aeval_complex_eq_integral n z₁]
    exact (norm_integral_le_integral_norm _).trans_eq (by
      congr 1 with u; exact norm_pow _ _)
  have heq_w :
      (fun w : ℝ ↦ ‖(t : ℂ) ^ n / (n ! : ℂ) * aeval z₁ (hermite n) *
        (z₂ + Complex.I * w) ^ n‖) =
      fun w : ℝ ↦ (|t| ^ n / (n ! : ℝ) * ‖aeval z₁ (hermite n)‖) *
        ‖z₂ + Complex.I * w‖ ^ n := by
    funext w
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, norm_pow]
  rw [heq_w, integral_const_mul]
  have hw_nn : 0 ≤ ∫ w : ℝ, ‖z₂ + Complex.I * w‖ ^ n ∂(gaussianReal 0 1) :=
    integral_nonneg fun _ ↦ by positivity
  calc
    |t| ^ n / (n ! : ℝ) * ‖aeval z₁ (hermite n)‖ *
        ∫ w : ℝ, ‖z₂ + Complex.I * w‖ ^ n ∂(gaussianReal 0 1)
        ≤ |t| ^ n / (n ! : ℝ) *
            (∫ u : ℝ, ‖z₁ + Complex.I * u‖ ^ n ∂(gaussianReal 0 1)) *
            ∫ w : ℝ, ‖z₂ + Complex.I * w‖ ^ n ∂(gaussianReal 0 1) := by gcongr
    _ = |t| ^ n / (n ! : ℝ) *
          ((∫ u : ℝ, ‖z₁ + Complex.I * u‖ ^ n ∂(gaussianReal 0 1)) *
            ∫ w : ℝ, ‖z₂ + Complex.I * w‖ ^ n ∂(gaussianReal 0 1)) := by ring

/-- **Complex bilinear Mehler series**: for every `t : ℝ` with `|t| < 1` and all `z₁, z₂ : ℂ`,
`∑' n, (t ^ n / n!) * He_n(z₁) * He_n(z₂) =`
`(√(1 - t²))⁻¹ * exp ((2 t z₁ z₂ - t² (z₁² + z₂²)) / (2 (1 - t²)))`. -/
theorem hasSum_hermite_bilinear {t : ℝ} (ht : |t| < 1) (z₁ z₂ : ℂ) :
    HasSum
      (fun n : ℕ ↦ (t : ℂ) ^ n / (n ! : ℂ) * aeval z₁ (hermite n) * aeval z₂ (hermite n))
      (((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ) *
        Complex.exp ((2 * (t : ℂ) * z₁ * z₂ - (t : ℂ) ^ 2 * (z₁ ^ 2 + z₂ ^ 2)) /
          (2 * (1 - (t : ℂ) ^ 2)))) := by
  let F : ℕ → ℝ → ℂ := fun n w ↦
    (t : ℂ) ^ n / (n ! : ℂ) * aeval z₁ (hermite n) * (z₂ + Complex.I * w) ^ n
  have hF_int : ∀ n : ℕ, Integrable (F n) (gaussianReal 0 1) := fun n ↦
    (ProbabilityTheory.integrable_add_I_mul_pow_gaussianReal n z₂).const_mul
      ((t : ℂ) ^ n / (n ! : ℂ) * aeval z₁ (hermite n))
  have hsum_int := hasSum_integral_of_summable_integral_norm hF_int
    (summable_norm_hermite_bilinear_integrand ht z₁ z₂)
  have hterm : ∀ n : ℕ,
      ∫ w : ℝ, F n w ∂(gaussianReal 0 1) =
        (t : ℂ) ^ n / (n ! : ℂ) * aeval z₁ (hermite n) * aeval z₂ (hermite n) := fun n ↦ by
    dsimp only [F]
    rw [integral_const_mul, ← ProbabilityTheory.hermite_aeval_complex_eq_integral n z₂]
  have hinner : ∀ w : ℝ,
      (∑' n : ℕ, F n w) =
        Complex.exp (z₁ * ((t : ℂ) * (z₂ + Complex.I * w)) -
          ((t : ℂ) * (z₂ + Complex.I * w)) ^ 2 / 2) := fun w ↦ by
    have hgen := Polynomial.hasSum_hermite_generating_function z₁ ((t : ℂ) * (z₂ + Complex.I * w))
    refine (hgen.congr_fun fun n ↦ ?_).tsum_eq
    dsimp only [F]
    rw [mul_pow]
    ring
  have h1t2 : 0 < 1 - t ^ 2 := by
    have : t ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg t) ht two_ne_zero
    linarith
  have h1t2C : (1 - (t : ℂ) ^ 2) ≠ 0 := by
    rw [show (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr h1t2.ne'
  set b : ℂ := -((1 - t ^ 2 : ℝ) : ℂ) / 2
  set c : ℂ := Complex.I * t * (z₁ - t * z₂)
  set d : ℂ := t * z₁ * z₂ - (t : ℂ) ^ 2 * z₂ ^ 2 / 2
  have hb_re : b.re < 0 := by
    dsimp only [b]
    rw [neg_div, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  have hquad := integral_cexp_quadratic hb_re c d
  have hgauss :
      (∫ w : ℝ, ∑' n : ℕ, F n w ∂(gaussianReal 0 1)) =
        ((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ) *
          Complex.exp ((2 * (t : ℂ) * z₁ * z₂ - (t : ℂ) ^ 2 * (z₁ ^ 2 + z₂ ^ 2)) /
            (2 * (1 - (t : ℂ) ^ 2))) := by
    simp_rw [hinner, integral_gaussianReal_eq_integral_smul one_ne_zero]
    have heq_w :
        (fun w : ℝ ↦ gaussianPDFReal 0 1 w •
          Complex.exp (z₁ * ((t : ℂ) * (z₂ + Complex.I * w)) -
            ((t : ℂ) * (z₂ + Complex.I * w)) ^ 2 / 2)) =
        fun w : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          Complex.exp (b * (w : ℂ) ^ 2 + c * (w : ℂ) + d) := by
      funext w
      rw [Complex.real_smul, TauCeti.Probability.gaussianPDFReal_zero_one]
      push_cast
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      dsimp only [b, c, d]
      push_cast
      linear_combination -((t : ℂ) ^ 2 * (w : ℂ) ^ 2 / 2) * Complex.I_sq
    rw [heq_w, integral_const_mul, hquad]
    have hsqrt_pref :
        (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.pi / -b) ^ (1 / 2 : ℂ) =
          ((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ) := by
      have harg : (Real.pi / -b : ℂ) = ((2 * Real.pi / (1 - t ^ 2) : ℝ) : ℂ) := by
        dsimp only [b]
        push_cast
        field_simp [h1t2C]
      rw [harg, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi / (1 - t ^ 2))]
      have hpi2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs1t2 : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t2).ne'
      norm_cast
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity)]
      field_simp [hpi2, hs1t2]
    have hexp_arg :
        d - c ^ 2 / (4 * b) =
          (2 * (t : ℂ) * z₁ * z₂ - (t : ℂ) ^ 2 * (z₁ ^ 2 + z₂ ^ 2)) /
            (2 * (1 - (t : ℂ) ^ 2)) := by
      dsimp only [b, c, d]
      push_cast
      field_simp [h1t2C]
      rw [Complex.I_sq]
      ring
    rw [← mul_assoc, hsqrt_pref, hexp_arg]
  rw [hgauss] at hsum_int
  simpa only [hterm] using hsum_int

/-- Complex-power variant of `Complex.hasSum_hermite_bilinear` with prefactor
`(1 - (t : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))`. -/
theorem hasSum_hermite_bilinear_cpow {t : ℝ} (ht : |t| < 1) (z₁ z₂ : ℂ) :
    HasSum
      (fun n : ℕ ↦ (t : ℂ) ^ n / (n ! : ℂ) * aeval z₁ (hermite n) * aeval z₂ (hermite n))
      ((1 - (t : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) *
        Complex.exp ((2 * (t : ℂ) * z₁ * z₂ - (t : ℂ) ^ 2 * (z₁ ^ 2 + z₂ ^ 2)) /
          (2 * (1 - (t : ℂ) ^ 2)))) := by
  have h1t2 : 0 < 1 - t ^ 2 := by
    have : t ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg t) ht two_ne_zero
    linarith
  have hpref : (1 - (t : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ) := by
    rw [show (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow h1t2.le, Real.rpow_neg h1t2.le, ← Real.sqrt_eq_rpow]
    push_cast
    rfl
  rw [hpref]
  exact hasSum_hermite_bilinear ht z₁ z₂

/-- **Diagonal complex Mehler series**: for `0 < t < 1` and `x, y : ℝ`,
`∑' n, t ^ n / n! * ‖He_n(x + I * y)‖^2 =`
`(1 - t^2)^(-1/2) * exp (t * x^2 / (1 + t) + t * y^2 / (1 - t))`. -/
theorem hasSum_norm_sq_hermite_div_factorial {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (x y : ℝ) :
    HasSum
      (fun n : ℕ ↦ t ^ n / (n ! : ℝ) * ‖aeval ((x : ℂ) + Complex.I * y) (hermite n)‖ ^ 2)
      ((1 - t ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (t * x ^ 2 / (1 + t) + t * y ^ 2 / (1 - t))) := by
  have ht : |t| < 1 := abs_lt.mpr ⟨by linarith, ht1⟩
  have h1t : (1 - t : ℝ) ≠ 0 := by linarith
  have h1tp : (1 + t : ℝ) ≠ 0 := by linarith
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  set z : ℂ := (x : ℂ) + Complex.I * y
  have hbil := hasSum_hermite_bilinear ht z (star z)
  have hconj : ∀ n : ℕ, aeval (star z) (hermite n) = star (aeval z (hermite n)) := fun n ↦ by
    rw [Complex.star_def, aeval_def, aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext m
    simp
  have hLHS : ∀ n : ℕ,
      (t : ℂ) ^ n / (n ! : ℂ) * aeval z (hermite n) * aeval (star z) (hermite n) =
        ((t ^ n / (n ! : ℝ) * ‖aeval z (hermite n)‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
    rw [hconj n]
    have hnorm : aeval z (hermite n) * star (aeval z (hermite n)) =
        ((‖aeval z (hermite n)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
      rfl
    rw [mul_assoc, hnorm]
    push_cast
    rfl
  have hRHS :
      ((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ) *
          Complex.exp ((2 * (t : ℂ) * z * star z - (t : ℂ) ^ 2 * (z ^ 2 + (star z) ^ 2)) /
            (2 * (1 - (t : ℂ) ^ 2))) =
        (((1 - t ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (t * x ^ 2 / (1 + t) + t * y ^ 2 / (1 - t)) : ℝ) : ℂ) := by
    have hz_star : star z = (x : ℂ) - Complex.I * y := by
      simp [z]
      ring
    have hprod : z * star z = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      rw [hz_star]
      dsimp only [z]
      push_cast
      linear_combination -((y : ℂ) ^ 2) * Complex.I_sq
    have hsq_sum : z ^ 2 + (star z) ^ 2 = ((2 * (x ^ 2 - y ^ 2) : ℝ) : ℂ) := by
      rw [hz_star]
      dsimp only [z]
      push_cast
      linear_combination (2 * (y : ℂ) ^ 2) * Complex.I_sq
    have hexp :
        (2 * (t : ℂ) * z * star z - (t : ℂ) ^ 2 * (z ^ 2 + (star z) ^ 2)) /
            (2 * (1 - (t : ℂ) ^ 2)) =
          ((t * x ^ 2 / (1 + t) + t * y ^ 2 / (1 - t) : ℝ) : ℂ) := by
      rw [mul_assoc (2 * (t : ℂ)), hprod, hsq_sum]
      push_cast
      have h1t2' : 1 - (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1t2.ne'
      have h1t' : 1 - (t : ℂ) ≠ 0 := by exact_mod_cast h1t
      have h1tp' : 1 + (t : ℂ) ≠ 0 := by exact_mod_cast h1tp
      field_simp [h1t2', h1t', h1tp']
      ring
    have hpref : (Real.sqrt (1 - t ^ 2))⁻¹ = (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg h1t2.le, ← Real.sqrt_eq_rpow]
    rw [hexp, ← hpref]
    push_cast
    rfl
  rw [hRHS] at hbil
  refine Complex.hasSum_ofReal.mp ?_
  exact hbil.congr_fun fun n ↦ (hLHS n).symm

/-- **Sharp pointwise complex Mehler envelope bound**: for `0 < t < 1`, `n : ℕ`, and `x, y : ℝ`,
`‖He_n(x + I * y)‖ / √(n!) * exp (-(x^2 - y^2) / 2) ≤`
`(1 - t^2)^(-1/4) * t^(-n/2) * exp (-x^2 / (2(1+t)) + y^2 / (2(1-t)))`. -/
theorem norm_hermite_div_sqrt_factorial_mul_exp_le
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) (x y : ℝ) :
    ‖aeval ((x : ℂ) + Complex.I * y) (hermite n)‖ / Real.sqrt (n ! : ℝ) *
        Real.exp (-((x ^ 2 - y ^ 2) / 2)) ≤
      (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) * t ^ (-(n : ℝ) / 2) *
        Real.exp (-(x ^ 2 / (2 * (1 + t))) + y ^ 2 / (2 * (1 - t))) := by
  have hs := hasSum_norm_sq_hermite_div_factorial ht0 ht1 x y
  have hle_sum :
      t ^ n / (n ! : ℝ) * ‖aeval ((x : ℂ) + Complex.I * y) (hermite n)‖ ^ 2 ≤
        (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (t * x ^ 2 / (1 + t) + t * y ^ 2 / (1 - t)) := by
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum n fun k _ ↦ by positivity
  have htn_pos : 0 < t ^ n := pow_pos ht0 n
  have hdiv :
      (‖aeval ((x : ℂ) + Complex.I * y) (hermite n)‖ / Real.sqrt (n ! : ℝ)) ^ 2 ≤
        (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) * (t ^ n)⁻¹ *
          Real.exp (t * x ^ 2 / (1 + t) + t * y ^ 2 / (1 - t)) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n !)]
    have h := mul_le_mul_of_nonneg_left hle_sum (inv_pos.mpr htn_pos).le
    have hL : (t ^ n)⁻¹ *
        (t ^ n / (n ! : ℝ) * ‖aeval ((x : ℂ) + Complex.I * y) (hermite n)‖ ^ 2) =
        ‖aeval ((x : ℂ) + Complex.I * y) (hermite n)‖ ^ 2 / (n ! : ℝ) := by
      field_simp [htn_pos.ne']
    have hR : (t ^ n)⁻¹ *
        ((1 - t ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (t * x ^ 2 / (1 + t) + t * y ^ 2 / (1 - t))) =
        (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) * (t ^ n)⁻¹ *
          Real.exp (t * x ^ 2 / (1 + t) + t * y ^ 2 / (1 - t)) := by ring
    rwa [hL, hR] at h
  have hsqrt := Real.sqrt_le_sqrt hdiv
  rw [Real.sqrt_sq (by positivity)] at hsqrt
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have hRHS_sqrt :
      Real.sqrt ((1 - t ^ 2) ^ (-(1 / 2 : ℝ)) * (t ^ n)⁻¹ *
          Real.exp (t * x ^ 2 / (1 + t) + t * y ^ 2 / (1 - t))) =
        (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) * t ^ (-(n : ℝ) / 2) *
          Real.exp ((t * x ^ 2 / (1 + t) + t * y ^ 2 / (1 - t)) / 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have ha : Real.sqrt ((1 - t ^ 2) ^ (-(1 / 2 : ℝ))) = (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1t2.le]
      norm_num
    have hb : Real.sqrt ((t ^ n)⁻¹) = t ^ (-(n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t n, ← Real.rpow_neg ht0.le,
        ← Real.rpow_mul ht0.le]
      ring_nf
    have hc : Real.sqrt (Real.exp (t * x ^ 2 / (1 + t) + t * y ^ 2 / (1 - t))) =
        Real.exp ((t * x ^ 2 / (1 + t) + t * y ^ 2 / (1 - t)) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
      ring_nf
    rw [ha, hb, hc]
  rw [hRHS_sqrt] at hsqrt
  have hmul := mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos (-((x ^ 2 - y ^ 2) / 2))).le
  refine hmul.trans_eq ?_
  rw [mul_assoc ((1 - t ^ 2) ^ (-(1 / 4 : ℝ)) * t ^ (-(n : ℝ) / 2)), ← Real.exp_add]
  congr 2
  have h1t : (1 - t : ℝ) ≠ 0 := by linarith
  have h1tp : (1 + t : ℝ) ≠ 0 := by linarith
  field_simp [h1t, h1tp]
  ring

/-! ### Sharpness witnesses at `t = 0` and `t = 1` -/

/-- Sharpness witness at `t = 0`: the pointwise complex Mehler bound fails at `t = 0` for
`n = 1, x = 1, y = 0`. -/
theorem not_norm_hermite_div_sqrt_factorial_mul_exp_le_zero :
    ¬ (‖aeval ((1 : ℂ) + Complex.I * (0 : ℝ)) (hermite 1)‖ / Real.sqrt (1 ! : ℝ) *
        Real.exp (-(((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2) / 2)) ≤
      (1 - (0 : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) * (0 : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) *
        Real.exp (-((1 : ℝ) ^ 2 / (2 * (1 + (0 : ℝ)))) + (0 : ℝ) ^ 2 / (2 * (1 - (0 : ℝ))))) := by
  have hzero : (0 : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
  rw [hzero, mul_zero, zero_mul]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, hermite_one, aeval_X,
    norm_one, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, div_one, one_mul, one_pow]
  exact not_le_of_gt (Real.exp_pos _)

/-- Sharpness witness at `t = 1`: the pointwise complex Mehler bound fails at `t = 1` for
`n = 0, x = 0, y = 0`. -/
theorem not_norm_hermite_div_sqrt_factorial_mul_exp_le_one :
    ¬ (‖aeval ((0 : ℂ) + Complex.I * (0 : ℝ)) (hermite 0)‖ / Real.sqrt (0 ! : ℝ) *
        Real.exp (-(((0 : ℝ) ^ 2 - (0 : ℝ) ^ 2) / 2)) ≤
      (1 - (1 : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) * (1 : ℝ) ^ (-((0 : ℕ) : ℝ) / 2) *
        Real.exp (-((0 : ℝ) ^ 2 / (2 * (1 + (1 : ℝ)))) + (0 : ℝ) ^ 2 / (2 * (1 - (1 : ℝ))))) := by
  have hzero : (1 - (1 : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) = 0 := by
    rw [one_pow, sub_self, Real.zero_rpow (by norm_num)]
  rw [hzero, zero_mul, zero_mul]
  simp

private lemma hermite_I_eq_I_pow_mul (n : ℕ) :
    ∃ a b : ℕ,
      aeval Complex.I (hermite n) = Complex.I ^ n * (a : ℂ) ∧
      aeval Complex.I (hermite (n + 1)) = Complex.I ^ (n + 1) * (b : ℂ) ∧
      n ! ≤ a ^ 2 ∧ (n + 1)! ≤ b ^ 2 := by
  induction n with
  | zero =>
    refine ⟨1, 1, ?_, ?_, by norm_num, by norm_num⟩
    · simp
    · simp
  | succ m ih =>
    rcases ih with ⟨a, b, ha, hb, ha2, hb2⟩
    refine ⟨b, b + (m + 1) * a, hb, ?_, hb2, ?_⟩
    · rw [hermite_add_two m, map_sub, map_mul, aeval_X, map_nsmul, nsmul_eq_mul, hb, ha]
      have hI2 : Complex.I ^ (m + 2) = -Complex.I ^ m := by
        rw [pow_add, Complex.I_sq]; ring
      push_cast
      rw [show m + 1 + 1 = m + 2 by ring]
      rw [show Complex.I * (Complex.I ^ (m + 1) * (b : ℂ)) = Complex.I ^ (m + 2) * (b : ℂ) by
        ring, hI2]
      ring
    · calc
        (m + 2)! = (m + 1 + 1) * (m + 1)! := Nat.factorial_succ (m + 1)
        _ = (m + 1)! + (m + 1) * ((m + 1) * m !) := by rw [Nat.factorial_succ m]; ring
        _ ≤ b ^ 2 + ((m + 1) * a) ^ 2 := by
          refine Nat.add_le_add hb2 ?_
          rw [mul_pow, ← mul_assoc, ← sq]
          exact Nat.mul_le_mul_left ((m + 1) ^ 2) ha2
        _ ≤ (b + (m + 1) * a) ^ 2 := by rw [add_sq]; omega

/-- Divergence witness at `t = 1`: the diagonal complex Mehler series diverges at `t = 1`
(`x = 0, y = 1`). -/
theorem not_summable_norm_sq_hermite_div_factorial_one :
    ¬ Summable (fun n : ℕ ↦
      (1 : ℝ) ^ n / (n ! : ℝ) * ‖aeval ((0 : ℂ) + Complex.I * (1 : ℝ)) (hermite n)‖ ^ 2) := by
  intro hsum
  have hge : ∀ n : ℕ,
      (1 : ℝ) ≤ (1 : ℝ) ^ n / (n ! : ℝ) *
        ‖aeval ((0 : ℂ) + Complex.I * (1 : ℝ)) (hermite n)‖ ^ 2 := by
    intro n
    rcases hermite_I_eq_I_pow_mul n with ⟨a, _, ha, _, ha2, _⟩
    have hnorm : ‖aeval ((0 : ℂ) + Complex.I * (1 : ℝ)) (hermite n)‖ = (a : ℝ) := by
      simp [ha]
    rw [hnorm, one_pow, one_div]
    have hfac : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have ha2' : (n ! : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast ha2
    rwa [inv_mul_eq_div, one_le_div hfac]
  have hlim : Tendsto (fun n : ℕ ↦
      (1 : ℝ) ^ n / (n ! : ℝ) * ‖aeval ((0 : ℂ) + Complex.I * (1 : ℝ)) (hermite n)‖ ^ 2)
      atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hge)
  norm_num at h10

end Complex
