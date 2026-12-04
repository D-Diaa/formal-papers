module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Fluctuating Two-Ray (FTR) Mixture Weights

This module develops the countable Gamma-mixture weights `fluctuatingTwoRayWeight m K Δ j` and
polynomial-regularized Zhang–Romero–Jerez coefficients `fluctuatingTwoRayAlpha m K Δ j` for the
Fluctuating Two-Ray (FTR) squared envelope fading distribution `FTR(m, K, sigmaSq, Δ)`
(Romero-Jerez et al., 2017; Zhang et al., 2017).

## Main declarations

* `ProbabilityTheory.fluctuatingTwoRayAlpha`: polynomial-regularized Zhang–Romero–Jerez series
  coefficients `α_j(m, K, Δ)` using explicit `ascPochhammer ℝ n` factors (regular at `K = 0` and
  `Δ = 0` with no negative powers of zero).
* `ProbabilityTheory.fluctuatingTwoRayWeight`: countable Gamma-mixture weights `w_j(m, K, Δ)`.
* `ProbabilityTheory.fluctuatingTwoRayWeight_eq_integral`: phase-integral representation of
  `fluctuatingTwoRayWeight m K Δ j` over `[0, 2π]`.
* `ProbabilityTheory.fluctuatingTwoRayWeight_nonneg`,
  `ProbabilityTheory.hasSum_fluctuatingTwoRayWeight`,
  `ProbabilityTheory.tsum_fluctuatingTwoRayWeight`: nonnegativity and unit-sum normalization of
  the FTR weights.
* `ProbabilityTheory.fluctuatingTwoRayWeight_zero_K`,
  `ProbabilityTheory.fluctuatingTwoRayWeight_zero_Delta`: reductions to Rayleigh (`K = 0`) and
  Rician-shadowed (`Δ = 0`) fading weights.
* `ProbabilityTheory.tsum_fluctuatingTwoRayWeight_tail_le`: explicit geometric truncation tail
  bound for the FTR mixture weights.

## References

* J. M. Romero-Jerez, F. J. Lopez-Martinez, J. F. Paris, and A. J. Goldsmith, "The Fluctuating
  Two-Ray Fading Model: Statistical Characterization and Performance Analysis," *IEEE Trans.
  Wireless Commun.*, vol. 16, no. 7, pp. 4420–4432, July 2017.
* J. Zhang, W. Zeng, T. Li, Q. L. Zhang, and K. P. Li, "New Results on the Fluctuating Two-Ray
  Model with Arbitrary Fading Parameters and Its Applications," *IEEE Trans. Veh. Technol.*,
  vol. 66, no. 3, pp. 2022–2036, Mar. 2017.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Nat NNReal Real Topology
open MeasureTheory ProbabilityTheory Real Set

namespace ProbabilityTheory

/-! ### 1. Mixture Coefficients, Integral Representation, and Normalization -/

section Weights

/-- Polynomial-regularized Zhang–Romero–Jerez series coefficients `α_j(m, K, Δ)` for the
Fluctuating Two-Ray distribution. Uses explicit ascending Pochhammer polynomials
`ascPochhammer ℝ n` so that all terms remain regular at `K = 0` and `Δ = 0`. -/
def fluctuatingTwoRayAlpha (m K Δ : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (k + 1),
    let μ : ℤ := (k : ℤ) - 2 * (l : ℤ)
    if 0 ≤ μ then
      let n : ℕ := μ.toNat
      (j.choose k : ℝ) * (k.choose l : ℝ) *
        Real.Gamma ((j : ℝ) + m + 2 * (l : ℝ) - (k : ℝ)) *
        (m + K) ^ (-(j : ℝ) - m - (n : ℝ)) *
        (-1 : ℝ) ^ (2 * (l : ℤ) - (k : ℤ)) *
        K ^ n * (Δ / 2) ^ (2 * l) * Δ ^ (2 * n) *
        (ascPochhammer ℝ n).eval (((j : ℝ) + m - (n : ℝ)) / 2) *
        (ascPochhammer ℝ n).eval (((j : ℝ) + m - (n : ℝ) + 1) / 2) / (n ! : ℝ) *
        ordinaryHypergeometric (((j : ℝ) + m + (n : ℝ)) / 2)
          (((j : ℝ) + m + (n : ℝ) + 1) / 2) (1 + (n : ℝ)) ((K * Δ / (m + K)) ^ 2)
    else
      let n : ℕ := (-μ).toNat
      (j.choose k : ℝ) * (k.choose l : ℝ) *
        Real.Gamma ((j : ℝ) + m + 2 * (l : ℝ) - (k : ℝ)) *
        (m + K) ^ (-(j : ℝ) - m - (n : ℝ)) *
        (-1 : ℝ) ^ (2 * (l : ℤ) - (k : ℤ)) *
        K ^ n * (Δ / 2) ^ (2 * l) / (n ! : ℝ) *
        ordinaryHypergeometric (((j : ℝ) + m + (n : ℝ)) / 2)
          (((j : ℝ) + m + (n : ℝ) + 1) / 2) (1 + (n : ℝ)) ((K * Δ / (m + K)) ^ 2)

/-- Defining equation for `fluctuatingTwoRayAlpha`. -/
theorem fluctuatingTwoRayAlpha_def (m K Δ : ℝ) (j : ℕ) :
    fluctuatingTwoRayAlpha m K Δ j =
      ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (k + 1),
        let μ : ℤ := (k : ℤ) - 2 * (l : ℤ)
        if 0 ≤ μ then
          let n : ℕ := μ.toNat
          (j.choose k : ℝ) * (k.choose l : ℝ) *
            Real.Gamma ((j : ℝ) + m + 2 * (l : ℝ) - (k : ℝ)) *
            (m + K) ^ (-(j : ℝ) - m - (n : ℝ)) *
            (-1 : ℝ) ^ (2 * (l : ℤ) - (k : ℤ)) *
            K ^ n * (Δ / 2) ^ (2 * l) * Δ ^ (2 * n) *
            (ascPochhammer ℝ n).eval (((j : ℝ) + m - (n : ℝ)) / 2) *
            (ascPochhammer ℝ n).eval (((j : ℝ) + m - (n : ℝ) + 1) / 2) / (n ! : ℝ) *
            ordinaryHypergeometric (((j : ℝ) + m + (n : ℝ)) / 2)
              (((j : ℝ) + m + (n : ℝ) + 1) / 2) (1 + (n : ℝ)) ((K * Δ / (m + K)) ^ 2)
        else
          let n : ℕ := (-μ).toNat
          (j.choose k : ℝ) * (k.choose l : ℝ) *
            Real.Gamma ((j : ℝ) + m + 2 * (l : ℝ) - (k : ℝ)) *
            (m + K) ^ (-(j : ℝ) - m - (n : ℝ)) *
            (-1 : ℝ) ^ (2 * (l : ℤ) - (k : ℤ)) *
            K ^ n * (Δ / 2) ^ (2 * l) / (n ! : ℝ) *
            ordinaryHypergeometric (((j : ℝ) + m + (n : ℝ)) / 2)
              (((j : ℝ) + m + (n : ℝ) + 1) / 2) (1 + (n : ℝ)) ((K * Δ / (m + K)) ^ 2) := by
  rfl

/-- Countable Gamma-mixture weights `w_j(m, K, Δ)` for the Fluctuating Two-Ray distribution. -/
def fluctuatingTwoRayWeight (m K Δ : ℝ) (j : ℕ) : ℝ :=
  (m ^ m / Real.Gamma m) * (K ^ j * fluctuatingTwoRayAlpha m K Δ j / (j ! : ℝ))

/-- Defining equation for `fluctuatingTwoRayWeight`. -/
theorem fluctuatingTwoRayWeight_def (m K Δ : ℝ) (j : ℕ) :
    fluctuatingTwoRayWeight m K Δ j =
      (m ^ m / Real.Gamma m) * (K ^ j * fluctuatingTwoRayAlpha m K Δ j / (j ! : ℝ)) := by
  rfl

/-- Duplication identity for ascending Pochhammer symbols:
`(a)_{2p} = 4^p (a/2)_p ((a+1)/2)_p`. -/
private lemma ascPochhammer_two_mul (a : ℝ) (p : ℕ) :
    (ascPochhammer ℝ (2 * p)).eval a =
      4 ^ p * (ascPochhammer ℝ p).eval (a / 2) * (ascPochhammer ℝ p).eval ((a + 1) / 2) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 2 * (p + 1) = (2 * p + 1) + 1 by ring,
      ascPochhammer_succ_right, ascPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_mul, ih]
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast
    ring

/-- Gamma shift identity for positive base: `Γ(x + n) = Γ(x) * (x)_n`. -/
private lemma gamma_add_nat_eq_mul_ascPochhammer {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + n) = Real.Gamma x * (ascPochhammer ℝ n).eval x := by
  have hne : ∀ k : ℕ, x ≠ -k := fun k h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiv := Real.Gamma_add_nat_div_Gamma_eq x hne (n := n)
  have hG : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  exact (div_eq_iff hG).mp hdiv |>.trans (mul_comm _ _)

/-- Factorial shift identity `(n + p)! = n! * (1 + n)_p`. -/
private lemma factorial_add_eq_mul_ascPochhammer (n p : ℕ) :
    ((n + p)! : ℝ) = (n ! : ℝ) * (ascPochhammer ℝ p).eval (1 + (n : ℝ)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, ascPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast
    ring

/-- Multichoose expressed as `(r)_q / q!` for any real `r`. -/
private lemma multichoose_eq_ascPochhammer_div (r : ℝ) (q : ℕ) :
    Ring.multichoose r q = (ascPochhammer ℝ q).eval r / (q ! : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r q
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hfac : (q ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  exact eq_div_of_mul_eq hfac (by rw [mul_comm]; exact h)

/-- Multichoose expressed as `Γ(r + q) / (q! Γ(r))` for positive `r`. -/
private lemma multichoose_eq_gamma_div {r : ℝ} (hr : 0 < r) (q : ℕ) :
    Ring.multichoose r q = Real.Gamma (r + q) / ((q ! : ℝ) * Real.Gamma r) := by
  have hG : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  have hfac : (q ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [multichoose_eq_ascPochhammer_div r q, gamma_add_nat_eq_mul_ascPochhammer hr q]
  field_simp

/-- Unified form of the `(k, l)` summand in `fluctuatingTwoRayAlpha m K Δ j` with `n = |k - 2l|`. -/
private lemma fluctuatingTwoRayAlpha_term_eq {m K Δ : ℝ} (hm : 0 < m) {j k l : ℕ}
    (hkj : k ≤ j) :
    (let μ : ℤ := (k : ℤ) - 2 * (l : ℤ)
    if 0 ≤ μ then
      let n : ℕ := μ.toNat
      (j.choose k : ℝ) * (k.choose l : ℝ) *
        Real.Gamma ((j : ℝ) + m + 2 * (l : ℝ) - (k : ℝ)) *
        (m + K) ^ (-(j : ℝ) - m - (n : ℝ)) *
        (-1 : ℝ) ^ (2 * (l : ℤ) - (k : ℤ)) *
        K ^ n * (Δ / 2) ^ (2 * l) * Δ ^ (2 * n) *
        (ascPochhammer ℝ n).eval (((j : ℝ) + m - (n : ℝ)) / 2) *
        (ascPochhammer ℝ n).eval (((j : ℝ) + m - (n : ℝ) + 1) / 2) / (n ! : ℝ) *
        ordinaryHypergeometric (((j : ℝ) + m + (n : ℝ)) / 2)
          (((j : ℝ) + m + (n : ℝ) + 1) / 2) (1 + (n : ℝ)) ((K * Δ / (m + K)) ^ 2)
    else
      let n : ℕ := (-μ).toNat
      (j.choose k : ℝ) * (k.choose l : ℝ) *
        Real.Gamma ((j : ℝ) + m + 2 * (l : ℝ) - (k : ℝ)) *
        (m + K) ^ (-(j : ℝ) - m - (n : ℝ)) *
        (-1 : ℝ) ^ (2 * (l : ℤ) - (k : ℤ)) *
        K ^ n * (Δ / 2) ^ (2 * l) / (n ! : ℝ) *
        ordinaryHypergeometric (((j : ℝ) + m + (n : ℝ)) / 2)
          (((j : ℝ) + m + (n : ℝ) + 1) / 2) (1 + (n : ℝ)) ((K * Δ / (m + K)) ^ 2)) =
    (let n : ℕ := ((k : ℤ) - 2 * (l : ℤ)).natAbs
    (j.choose k : ℝ) * (k.choose l : ℝ) * Real.Gamma ((j : ℝ) + m + (n : ℝ)) *
      (m + K) ^ (-(j : ℝ) - m - (n : ℝ)) * (-1 : ℝ) ^ n * K ^ n * (Δ / 2) ^ (k + n) /
      (n ! : ℝ) *
      ordinaryHypergeometric (((j : ℝ) + m + (n : ℝ)) / 2)
        (((j : ℝ) + m + (n : ℝ) + 1) / 2) (1 + (n : ℝ)) ((K * Δ / (m + K)) ^ 2)) := by
  dsimp only
  set μ : ℤ := (k : ℤ) - 2 * (l : ℤ)
  set n : ℕ := μ.natAbs
  split_ifs with hμ
  · have h1 : (μ.toNat : ℤ) = μ := Int.toNat_of_nonneg hμ
    have h2 : (n : ℤ) = μ := Int.ofNat_natAbs_of_nonneg hμ
    have hn_toNat : μ.toNat = n := by omega
    have hn_eq : (n : ℤ) = (k : ℤ) - 2 * (l : ℤ) := h2
    have hkn : k = 2 * l + n := by omega
    have hnj : n ≤ j := by omega
    have hbase_pos : 0 < (j : ℝ) + m - (n : ℝ) := by
      have : (n : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hnj
      linarith
    have harg1 : (j : ℝ) + m + 2 * (l : ℝ) - (k : ℝ) = (j : ℝ) + m - (n : ℝ) := by
      have : (2 : ℝ) * (l : ℝ) - (k : ℝ) = -(n : ℝ) := by
        exact_mod_cast (by omega : 2 * (l : ℤ) - k = -n)
      linarith
    have harg2 : (j : ℝ) + m + (n : ℝ) = ((j : ℝ) + m - (n : ℝ)) + ((2 * n : ℕ) : ℝ) := by
      push_cast
      ring
    have hGam : Real.Gamma ((j : ℝ) + m + (n : ℝ)) =
        Real.Gamma ((j : ℝ) + m - (n : ℝ)) * (4 : ℝ) ^ n *
          (ascPochhammer ℝ n).eval (((j : ℝ) + m - (n : ℝ)) / 2) *
          (ascPochhammer ℝ n).eval (((j : ℝ) + m - (n : ℝ) + 1) / 2) := by
      rw [harg2, gamma_add_nat_eq_mul_ascPochhammer hbase_pos (2 * n), ascPochhammer_two_mul]
      ring
    have hneg1 : (-1 : ℝ) ^ (2 * (l : ℤ) - (k : ℤ)) = (-1 : ℝ) ^ n := by
      rw [show (2 * (l : ℤ) - (k : ℤ)) = -(n : ℤ) by omega, zpow_neg, zpow_natCast,
        ← inv_pow]
      norm_num
    have h4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    have hDelta : (Δ / 2) ^ (k + n) = (Δ / 2) ^ (2 * l) * Δ ^ (2 * n) / (4 : ℝ) ^ n := by
      rw [show k + n = 2 * l + 2 * n by omega, pow_add, div_pow, div_pow, h4]
      ring
    rw [hn_toNat, harg1, hneg1, hGam, hDelta]
    congr 1
    have hfour : (4 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  · have hμ' : μ ≤ 0 := le_of_not_ge hμ
    have h1 : ((-μ).toNat : ℤ) = -μ := Int.toNat_of_nonneg (neg_nonneg.mpr hμ')
    have h2 : (n : ℤ) = -μ := Int.ofNat_natAbs_of_nonpos hμ'
    have hn_toNat : (-μ).toNat = n := by omega
    have hn_eq : (n : ℤ) = 2 * (l : ℤ) - (k : ℤ) := by omega
    have harg1 : (j : ℝ) + m + 2 * (l : ℝ) - (k : ℝ) = (j : ℝ) + m + (n : ℝ) := by
      have : (2 : ℝ) * (l : ℝ) - (k : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq.symm
      linarith
    have hneg1 : (-1 : ℝ) ^ (2 * (l : ℤ) - (k : ℤ)) = (-1 : ℝ) ^ n := by
      rw [← hn_eq, zpow_natCast]
    have hkn : k + n = 2 * l := by omega
    rw [hn_toNat, harg1, hneg1, hkn]

/-- Complex cosine-power Fourier integral on `[-π, π]` at `q = |μ| + 2p`. -/
private lemma integral_cos_pow_mul_cexp_neg_int_of_add (p : ℕ) (μ : ℤ) :
    ∫ θ in -Real.pi..Real.pi,
        (Real.cos θ : ℂ) ^ (μ.natAbs + 2 * p) * Complex.exp (-((μ : ℂ) * θ * Complex.I)) =
      2 * (Real.pi : ℂ) * (1 / 2 : ℂ) ^ (μ.natAbs + 2 * p) *
        ((μ.natAbs + 2 * p).choose p : ℂ) := by
  set n : ℕ := μ.natAbs
  set q : ℕ := n + 2 * p
  have heq : (∫ θ in -Real.pi..Real.pi,
      (Real.cos θ : ℂ) ^ q * Complex.exp (-((μ : ℂ) * θ * Complex.I))) =
      ∫ θ in -Real.pi..Real.pi,
        (Real.cos θ : ℂ) ^ q * Complex.exp (((-μ : ℤ) : ℂ) * θ * Complex.I) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    push_cast
    ring_nf
  rw [heq, TauCeti.integral_cos_pow_mul_cexp q (-μ)]
  rcases Int.natAbs_eq μ with hμ | hμ
  · have hr_mem : n + p ∈ Finset.range (q + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (n + p)]
    · rw [ite_eq_left (by rw [hμ]; omega)]
      have hch : q.choose (n + p) = q.choose p := by
        rw [← Nat.choose_symm (by omega : n + p ≤ q)]
        congr 1
        omega
      rw [hch]
      ring
    · intro r hr hne
      rw [Finset.mem_range] at hr
      rw [ite_eq_right (by rw [hμ]; omega), mul_zero]
    · intro hnot
      exact absurd hr_mem hnot
  · have hr_mem : p ∈ Finset.range (q + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single p]
    · rw [ite_eq_left (by rw [hμ]; omega)]
      ring
    · intro r hr hne
      rw [Finset.mem_range] at hr
      rw [ite_eq_right (by rw [hμ]; omega), mul_zero]
    · intro hnot
      exact absurd hr_mem hnot

/-- Complex cosine-power Fourier integral on `[-π, π]` vanishes when `q` is not `|μ| + 2p`. -/
private lemma integral_cos_pow_mul_cexp_neg_int_of_ne {q : ℕ} {μ : ℤ}
    (hq : ∀ p : ℕ, q ≠ μ.natAbs + 2 * p) :
    ∫ θ in -Real.pi..Real.pi,
        (Real.cos θ : ℂ) ^ q * Complex.exp (-((μ : ℂ) * θ * Complex.I)) = 0 := by
  have heq : (∫ θ in -Real.pi..Real.pi,
      (Real.cos θ : ℂ) ^ q * Complex.exp (-((μ : ℂ) * θ * Complex.I))) =
      ∫ θ in -Real.pi..Real.pi,
        (Real.cos θ : ℂ) ^ q * Complex.exp (((-μ : ℤ) : ℂ) * θ * Complex.I) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    push_cast
    ring_nf
  rw [heq, TauCeti.integral_cos_pow_mul_cexp q (-μ)]
  set n : ℕ := μ.natAbs
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hcond : ¬ (2 * (r : ℤ) - q + (-μ) = 0) := by
    intro heq0
    rcases Int.natAbs_eq μ with hμ | hμ
    · rw [hμ] at heq0
      exact hq (r - n) (by omega)
    · rw [hμ] at heq0
      exact hq r (by omega)
  rw [ite_eq_right hcond, mul_zero]

/-- Binomial-factorial identity `(n + 2p choose p) / (n + 2p)! = (p! (n + p)!)⁻¹`. -/
private lemma choose_div_factorial_add {n p q : ℕ} (hq : q = n + 2 * p) :
    (q.choose p : ℝ) / (q ! : ℝ) = ((p ! : ℝ) * ((n + p)! : ℝ))⁻¹ := by
  subst hq
  have hpq : p ≤ n + 2 * p := by omega
  have hsub : n + 2 * p - p = n + p := by omega
  have hnat := Nat.choose_mul_factorial_mul_factorial hpq
  rw [hsub] at hnat
  have hcast : ((n + 2 * p).choose p : ℝ) * ((p ! : ℝ) * ((n + p)! : ℝ)) =
      ((n + 2 * p)! : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast hnat
  have h1 : ((n + 2 * p)! : ℝ) ≠ 0 := by positivity
  have h2 : (p ! : ℝ) * ((n + p)! : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff h1, ← hcast]
  field_simp

/-- Series expansion of the `(k, l)` unified term in `fluctuatingTwoRayAlpha` over `q : ℕ`. -/
private lemma hasSum_fluctuatingTwoRayAlpha_term {m K Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (j k l : ℕ) :
    let n : ℕ := ((k : ℤ) - 2 * (l : ℤ)).natAbs
    HasSum (fun q : ℕ ↦
      Real.Gamma ((j : ℝ) + m + (q : ℝ)) / (q ! : ℝ) *
        (m + K) ^ (-(j : ℝ) - m) * (-K * Δ / (m + K)) ^ q *
        ((j.choose k : ℝ) * (k.choose l : ℝ) * (Δ / 2) ^ k *
          (1 / (2 * Real.pi)) *
          (∫ θ in -Real.pi..Real.pi,
            (Real.cos θ : ℂ) ^ q *
              Complex.exp (-((((k : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) * θ * Complex.I))).re))
      ((j.choose k : ℝ) * (k.choose l : ℝ) * Real.Gamma ((j : ℝ) + m + (n : ℝ)) *
        (m + K) ^ (-(j : ℝ) - m - (n : ℝ)) * (-1 : ℝ) ^ n * K ^ n * (Δ / 2) ^ (k + n) /
        (n ! : ℝ) *
        ordinaryHypergeometric (((j : ℝ) + m + (n : ℝ)) / 2)
          (((j : ℝ) + m + (n : ℝ) + 1) / 2) (1 + (n : ℝ)) ((K * Δ / (m + K)) ^ 2)) := by
  intro n
  set μ : ℤ := (k : ℤ) - 2 * (l : ℤ)
  set a : ℝ := ((j : ℝ) + m + (n : ℝ)) / 2
  set b : ℝ := ((j : ℝ) + m + (n : ℝ) + 1) / 2
  set c : ℝ := 1 + (n : ℝ)
  set x : ℝ := (K * Δ / (m + K)) ^ 2
  have hmK : 0 < m + K := by linarith
  have hx_nonneg : 0 ≤ x := sq_nonneg _
  have hx_lt_one : x < 1 := by
    have hnum_nonneg : 0 ≤ K * Δ := mul_nonneg hK hΔ0
    have hnum_lt : K * Δ < m + K := by nlinarith
    have hdiv_lt : K * Δ / (m + K) < 1 := (div_lt_one hmK).mpr hnum_lt
    have hdiv_nonneg : 0 ≤ K * Δ / (m + K) := div_nonneg hnum_nonneg hmK.le
    rw [sq_lt_one_iff_abs_lt_one, abs_of_nonneg hdiv_nonneg]
    exact hdiv_lt
  have hmem : x ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius := by
    have hrad : (1 : ℝ≥0∞) ≤ (ordinaryHypergeometricSeries ℝ a b c).radius :=
      TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a b c
    refine Metric.eball_subset_eball hrad ?_
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_one, abs_of_nonneg hx_nonneg]
    exact hx_lt_one
  have hhyp : HasSum (fun p : ℕ ↦
      ((p !⁻¹ : ℝ) * (ascPochhammer ℝ p).eval a * (ascPochhammer ℝ p).eval b *
        ((ascPochhammer ℝ p).eval c)⁻¹) * x ^ p)
      (ordinaryHypergeometric a b c x) := by
    simpa only [ordinaryHypergeometric, ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]
      using (ordinaryHypergeometricSeries ℝ a b c).hasSum hmem
  set pref : ℝ := (j.choose k : ℝ) * (k.choose l : ℝ) * Real.Gamma ((j : ℝ) + m + (n : ℝ)) *
    (m + K) ^ (-(j : ℝ) - m - (n : ℝ)) * (-1 : ℝ) ^ n * K ^ n * (Δ / 2) ^ (k + n) / (n ! : ℝ)
  have hhyp_mul := hhyp.mul_left pref
  have hinj : Function.Injective (fun p : ℕ ↦ n + 2 * p) := fun p₁ p₂ hp ↦ by
    dsimp only at hp
    omega
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro q hq
    have hnot : ∀ p : ℕ, q ≠ n + 2 * p := fun p hp ↦ hq ⟨p, hp.symm⟩
    rw [integral_cos_pow_mul_cexp_neg_int_of_ne hnot]
    simp
  · refine hhyp_mul.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_apply]
    set q : ℕ := n + 2 * p
    rw [integral_cos_pow_mul_cexp_neg_int_of_add p μ]
    have hcre : (2 * (Real.pi : ℂ) * (1 / 2 : ℂ) ^ q * (q.choose p : ℂ)).re =
        2 * Real.pi * (1 / 2 : ℝ) ^ q * (q.choose p : ℝ) := by
      have hc : (2 : ℂ) * (Real.pi : ℂ) * (1 / 2 : ℂ) ^ q * (q.choose p : ℂ) =
          ((2 * Real.pi * (1 / 2 : ℝ) ^ q * (q.choose p : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hc, Complex.ofReal_re]
    rw [hcre]
    have hjmn_pos : 0 < (j : ℝ) + m + (n : ℝ) := by positivity
    have harg_q : (j : ℝ) + m + (q : ℝ) = ((j : ℝ) + m + (n : ℝ)) + ((2 * p : ℕ) : ℝ) := by
      push_cast [q]
      ring
    have hGam_q : Real.Gamma ((j : ℝ) + m + (q : ℝ)) =
        Real.Gamma ((j : ℝ) + m + (n : ℝ)) * (4 : ℝ) ^ p *
          (ascPochhammer ℝ p).eval a * (ascPochhammer ℝ p).eval b := by
      rw [harg_q, gamma_add_nat_eq_mul_ascPochhammer hjmn_pos (2 * p), ascPochhammer_two_mul]
      dsimp only [a, b]
      ring
    have hch_fac := choose_div_factorial_add (n := n) (p := p) (q := q) rfl
    have hrpow_mK : (m + K) ^ (-(j : ℝ) - m - (n : ℝ)) =
        (m + K) ^ (-(j : ℝ) - m) * (m + K) ^ (-(n : ℝ)) := by
      rw [← Real.rpow_add hmK, show -(j : ℝ) - m - (n : ℝ) = (-(j : ℝ) - m) + -(n : ℝ) by ring]
    have hneg_pow : (-K * Δ / (m + K)) ^ q =
        (-1 : ℝ) ^ n * K ^ n * Δ ^ n * (m + K) ^ (-(n : ℝ)) * x ^ p := by
      have h1 : -K * Δ / (m + K) = (-1 : ℝ) * (K * Δ / (m + K)) := by ring
      rw [h1, mul_pow, show q = n + 2 * p by rfl, pow_add, pow_mul (-1 : ℝ) 2 p,
        neg_one_sq, one_pow, mul_one, pow_add, pow_mul (K * Δ / (m + K)) 2 p]
      change (-1 : ℝ) ^ n * ((K * Δ / (m + K)) ^ n * x ^ p) = _
      rw [div_pow, mul_pow, ← Real.rpow_natCast (m + K) n, Real.rpow_neg hmK.le]
      ring
    have h4 : (2 : ℝ) ^ (2 * p) = (4 : ℝ) ^ p := by rw [pow_mul]; norm_num
    have h4ne : (4 : ℝ) ^ p ≠ 0 := by positivity
    have hDelta_pow : (Δ / 2) ^ (k + n) = (Δ / 2) ^ k * (1 / 2 : ℝ) ^ q * Δ ^ n * (4 : ℝ) ^ p := by
      rw [show q = n + 2 * p by rfl]
      simp only [div_pow, one_div, inv_pow, pow_add, h4]
      calc
        Δ ^ k / 2 ^ k * (Δ ^ n / 2 ^ n)
            = Δ ^ k / 2 ^ k * ((2 ^ n)⁻¹ * Δ ^ n) * (4 ^ p * (4 ^ p)⁻¹) := by
              rw [mul_inv_cancel₀ h4ne, mul_one]
              ring
        _ = Δ ^ k / 2 ^ k * ((2 ^ n)⁻¹ * (4 ^ p)⁻¹) * Δ ^ n * 4 ^ p := by ring
    have hc_fac : (n ! : ℝ) * (ascPochhammer ℝ p).eval c = ((n + p)! : ℝ) := by
      dsimp only [c]
      exact (factorial_add_eq_mul_ascPochhammer n p).symm
    have hpi : (1 / (2 * Real.pi)) * (2 * Real.pi * (1 / 2 : ℝ) ^ q * (q.choose p : ℝ)) =
        (1 / 2 : ℝ) ^ q * (q.choose p : ℝ) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      rw [← mul_assoc, ← mul_assoc, one_div_mul_cancel h2pi, one_mul]
    rw [hGam_q, hneg_pow]
    have hstep0 : pref * (((p !⁻¹ : ℝ) * (ascPochhammer ℝ p).eval a * (ascPochhammer ℝ p).eval b *
        ((ascPochhammer ℝ p).eval c)⁻¹) * x ^ p) =
        (j.choose k : ℝ) * (k.choose l : ℝ) *
          (Real.Gamma ((j : ℝ) + m + (n : ℝ)) * (ascPochhammer ℝ p).eval a *
            (ascPochhammer ℝ p).eval b) *
          ((m + K) ^ (-(j : ℝ) - m) * (m + K) ^ (-(n : ℝ)) *
            (-1 : ℝ) ^ n * K ^ n * x ^ p) *
          (Δ / 2) ^ (k + n) *
          ((p ! : ℝ) * ((n ! : ℝ) * (ascPochhammer ℝ p).eval c))⁻¹ := by
      dsimp only [pref]
      rw [hrpow_mK]
      ring
    rw [hstep0, hc_fac, ← hch_fac, hDelta_pow]
    have hgroup : (j.choose k : ℝ) * (k.choose l : ℝ) *
        (Real.Gamma ((j : ℝ) + m + (n : ℝ)) * (ascPochhammer ℝ p).eval a *
          (ascPochhammer ℝ p).eval b) *
        ((m + K) ^ (-(j : ℝ) - m) * (m + K) ^ (-(n : ℝ)) *
          (-1 : ℝ) ^ n * K ^ n * x ^ p) *
        ((Δ / 2) ^ k * (1 / 2 : ℝ) ^ q * Δ ^ n * 4 ^ p) *
        ((q.choose p : ℝ) / (q ! : ℝ)) =
        Real.Gamma ((j : ℝ) + m + (n : ℝ)) * 4 ^ p * (ascPochhammer ℝ p).eval a *
          (ascPochhammer ℝ p).eval b / (q ! : ℝ) * (m + K) ^ (-(j : ℝ) - m) *
          ((-1 : ℝ) ^ n * K ^ n * Δ ^ n * (m + K) ^ (-(n : ℝ)) * x ^ p) *
          ((j.choose k : ℝ) * (k.choose l : ℝ) * (Δ / 2) ^ k *
            ((1 / 2 : ℝ) ^ q * (q.choose p : ℝ))) := by
      ring
    rw [hgroup, ← hpi]
    ring

/-- Finite Fourier expansion of `(1 + Δ cos θ)^j * cos θ ^ q` integrated over `[-π, π]`. -/
private lemma integral_one_add_mul_cos_pow_mul_cos_pow (Δ : ℝ) (j q : ℕ) :
    (1 / (2 * Real.pi)) * ∫ θ in -Real.pi..Real.pi, (1 + Δ * Real.cos θ) ^ j * Real.cos θ ^ q =
      ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (k + 1),
        (j.choose k : ℝ) * (k.choose l : ℝ) * (Δ / 2) ^ k * (1 / (2 * Real.pi)) *
          (∫ θ in -Real.pi..Real.pi,
            (Real.cos θ : ℂ) ^ q *
              Complex.exp (-((((k : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) * θ * Complex.I))).re := by
  have hpoint : ∀ θ : ℝ, ((1 + Δ * Real.cos θ) ^ j * Real.cos θ ^ q : ℝ) =
      (∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (k + 1),
        ((j.choose k : ℂ) * (k.choose l : ℂ) * ((Δ / 2 : ℝ) : ℂ) ^ k) *
          ((Real.cos θ : ℂ) ^ q *
            Complex.exp (-((((k : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) * θ * Complex.I)))).re := by
    intro θ
    have hbin : (1 + (Δ : ℂ) * Complex.cos (θ : ℂ)) ^ j =
        ∑ k ∈ Finset.range (j + 1),
          (j.choose k : ℂ) * (Δ : ℂ) ^ k * Complex.cos (θ : ℂ) ^ k := by
      rw [add_comm (1 : ℂ) ((Δ : ℂ) * Complex.cos (θ : ℂ)), add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hcos_k (k : ℕ) : (Real.cos θ : ℂ) ^ k =
        ∑ l ∈ Finset.range (k + 1), (1 / 2 : ℂ) ^ k * (k.choose l : ℂ) *
          Complex.exp (-((((k : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) * θ * Complex.I)) := by
      have h := TauCeti.cos_pow_mul_cexp k 0 θ
      simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, add_zero] at h
      rw [h]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 2
      push_cast
      ring
    have hprod : (((1 + Δ * Real.cos θ) ^ j * Real.cos θ ^ q : ℝ) : ℂ) =
        ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (k + 1),
          ((j.choose k : ℂ) * (k.choose l : ℂ) * ((Δ / 2 : ℝ) : ℂ) ^ k) *
            ((Real.cos θ : ℂ) ^ q *
              Complex.exp (-((((k : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) * θ * Complex.I))) := by
      push_cast
      rw [hbin, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.ofReal_cos θ, hcos_k k, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      push_cast
      ring
    exact (congrArg Complex.re hprod).trans (by simp)
  have hint_c : IntervalIntegrable (fun θ : ℝ ↦
      ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (k + 1),
        ((j.choose k : ℂ) * (k.choose l : ℂ) * ((Δ / 2 : ℝ) : ℂ) ^ k) *
          ((Real.cos θ : ℂ) ^ q *
            Complex.exp (-((((k : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) * θ * Complex.I))))
      volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_kl (k l : ℕ) : IntervalIntegrable (fun θ : ℝ ↦
      ((j.choose k : ℂ) * (k.choose l : ℂ) * ((Δ / 2 : ℝ) : ℂ) ^ k) *
        ((Real.cos θ : ℂ) ^ q *
          Complex.exp (-((((k : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) * θ * Complex.I))))
      volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpoint θ]
  have hre : (∫ θ in -Real.pi..Real.pi, (∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (k + 1),
      ((j.choose k : ℂ) * (k.choose l : ℂ) * ((Δ / 2 : ℝ) : ℂ) ^ k) *
        ((Real.cos θ : ℂ) ^ q *
          Complex.exp (-((((k : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) * θ * Complex.I)))).re) =
      (∫ θ in -Real.pi..Real.pi, ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (k + 1),
        ((j.choose k : ℂ) * (k.choose l : ℂ) * ((Δ / 2 : ℝ) : ℂ) ^ k) *
          ((Real.cos θ : ℂ) ^ q *
            Complex.exp (-((((k : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) * θ * Complex.I)))).re :=
    intervalIntegral.intervalIntegral_re hint_c
  rw [hre, intervalIntegral.integral_finsetSum fun k _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  simp_rw [intervalIntegral.integral_finsetSum fun l _ ↦ hint_kl _ l,
    intervalIntegral.integral_const_mul, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  set z : ℂ := ∫ θ in -Real.pi..Real.pi,
    (Real.cos θ : ℂ) ^ q * Complex.exp (-((((k : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) * θ * Complex.I))
  have hc : (j.choose k : ℂ) * (k.choose l : ℂ) * ((Δ / 2 : ℝ) : ℂ) ^ k =
      (((j.choose k : ℝ) * (k.choose l : ℝ) * (Δ / 2) ^ k : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc, Complex.re_ofReal_mul]
  ring

/-- Phase-integral representation of the FTR mixture weights:
`w_j(m, K, Δ) = (2π)⁻¹ ∫₀^{2π} (m^m / Γ(m)) (K^j Γ(m+j) / j!)
  (1 + Δ cos θ)^j / (m + K(1 + Δ cos θ))^{m+j} dθ`. -/
theorem fluctuatingTwoRayWeight_eq_integral {m K Δ : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (j : ℕ) :
    fluctuatingTwoRayWeight m K Δ j =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi,
        (m ^ m / Real.Gamma m) * (K ^ j * Real.Gamma (m + j) / (j ! : ℝ)) *
          ((1 + Δ * Real.cos θ) ^ j / (m + K * (1 + Δ * Real.cos θ)) ^ (m + j)) := by
  have hmK : 0 < m + K := by linarith
  have halpha_sum : HasSum (fun q : ℕ ↦
      Real.Gamma (m + j) *
        (Ring.multichoose (m + j) q * (m + K) ^ (-(j : ℝ) - m) * (-K * Δ / (m + K)) ^ q *
          ((1 / (2 * Real.pi)) *
            ∫ θ in -Real.pi..Real.pi, (1 + Δ * Real.cos θ) ^ j * Real.cos θ ^ q)))
      (fluctuatingTwoRayAlpha m K Δ j) := by
    have hterm : ∀ k ∈ Finset.range (j + 1), ∀ l ∈ Finset.range (k + 1), HasSum (fun q : ℕ ↦
        Real.Gamma ((j : ℝ) + m + (q : ℝ)) / (q ! : ℝ) *
          (m + K) ^ (-(j : ℝ) - m) * (-K * Δ / (m + K)) ^ q *
          ((j.choose k : ℝ) * (k.choose l : ℝ) * (Δ / 2) ^ k *
            (1 / (2 * Real.pi)) *
            (∫ θ in -Real.pi..Real.pi,
              (Real.cos θ : ℂ) ^ q *
                Complex.exp (-((((k : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) * θ * Complex.I))).re))
        (let μ : ℤ := (k : ℤ) - 2 * (l : ℤ)
        if 0 ≤ μ then
          let n : ℕ := μ.toNat
          (j.choose k : ℝ) * (k.choose l : ℝ) *
            Real.Gamma ((j : ℝ) + m + 2 * (l : ℝ) - (k : ℝ)) *
            (m + K) ^ (-(j : ℝ) - m - (n : ℝ)) *
            (-1 : ℝ) ^ (2 * (l : ℤ) - (k : ℤ)) *
            K ^ n * (Δ / 2) ^ (2 * l) * Δ ^ (2 * n) *
            (ascPochhammer ℝ n).eval (((j : ℝ) + m - (n : ℝ)) / 2) *
            (ascPochhammer ℝ n).eval (((j : ℝ) + m - (n : ℝ) + 1) / 2) / (n ! : ℝ) *
            ordinaryHypergeometric (((j : ℝ) + m + (n : ℝ)) / 2)
              (((j : ℝ) + m + (n : ℝ) + 1) / 2) (1 + (n : ℝ)) ((K * Δ / (m + K)) ^ 2)
        else
          let n : ℕ := (-μ).toNat
          (j.choose k : ℝ) * (k.choose l : ℝ) *
            Real.Gamma ((j : ℝ) + m + 2 * (l : ℝ) - (k : ℝ)) *
            (m + K) ^ (-(j : ℝ) - m - (n : ℝ)) *
            (-1 : ℝ) ^ (2 * (l : ℤ) - (k : ℤ)) *
            K ^ n * (Δ / 2) ^ (2 * l) / (n ! : ℝ) *
            ordinaryHypergeometric (((j : ℝ) + m + (n : ℝ)) / 2)
              (((j : ℝ) + m + (n : ℝ) + 1) / 2) (1 + (n : ℝ)) ((K * Δ / (m + K)) ^ 2)) := by
      intro k hk _ _
      rw [fluctuatingTwoRayAlpha_term_eq hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      exact hasSum_fluctuatingTwoRayAlpha_term hm hK hΔ0 hΔ1 j k _
    have hsum2 := hasSum_sum fun k hk ↦ hasSum_sum (hterm k hk)
    change HasSum _ (fluctuatingTwoRayAlpha m K Δ j) at hsum2
    refine hsum2.congr_fun fun q ↦ ?_
    have hmj_pos : 0 < m + (j : ℝ) := by positivity
    rw [multichoose_eq_gamma_div hmj_pos q]
    have hGam_cancel : Real.Gamma (m + (j : ℝ)) *
        (Real.Gamma (m + (j : ℝ) + (q : ℝ)) / ((q ! : ℝ) * Real.Gamma (m + (j : ℝ)))) =
        Real.Gamma ((j : ℝ) + m + (q : ℝ)) / (q ! : ℝ) := by
      have hG : Real.Gamma (m + (j : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hmj_pos).ne'
      rw [add_comm m (j : ℝ)]
      field_simp
    have hassoc : Real.Gamma (m + (j : ℝ)) *
        (Real.Gamma (m + (j : ℝ) + (q : ℝ)) / ((q ! : ℝ) * Real.Gamma (m + (j : ℝ))) *
          (m + K) ^ (-(j : ℝ) - m) * (-K * Δ / (m + K)) ^ q) =
        Real.Gamma ((j : ℝ) + m + (q : ℝ)) / (q ! : ℝ) *
          (m + K) ^ (-(j : ℝ) - m) * (-K * Δ / (m + K)) ^ q := by
      rw [← mul_assoc (Real.Gamma (m + (j : ℝ))),
        ← mul_assoc (Real.Gamma (m + (j : ℝ))), hGam_cancel]
    rw [← mul_assoc _ _ ((1 / (2 * Real.pi)) * _), hassoc,
      integral_one_add_mul_cos_pow_mul_cos_pow Δ j q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  have hint_sum : HasSum (fun q : ℕ ↦
      Ring.multichoose (m + j) q * (m + K) ^ (-(j : ℝ) - m) * (-K * Δ / (m + K)) ^ q *
        ∫ θ in -Real.pi..Real.pi, (1 + Δ * Real.cos θ) ^ j * Real.cos θ ^ q)
      (∫ θ in -Real.pi..Real.pi,
        (1 + Δ * Real.cos θ) ^ j / (m + K * (1 + Δ * Real.cos θ)) ^ (m + j)) := by
    have hrew : ∀ q : ℕ,
        Ring.multichoose (m + j) q * (m + K) ^ (-(j : ℝ) - m) * (-K * Δ / (m + K)) ^ q *
          (∫ θ in -Real.pi..Real.pi, (1 + Δ * Real.cos θ) ^ j * Real.cos θ ^ q) =
          ∫ θ in -Real.pi..Real.pi,
            Ring.multichoose (m + j) q * (m + K) ^ (-(j : ℝ) - m) * (-K * Δ / (m + K)) ^ q *
              ((1 + Δ * Real.cos θ) ^ j * Real.cos θ ^ q) := fun q ↦
      (intervalIntegral.integral_const_mul _ _).symm
    simp_rw [hrew]
    have hbound_sum : Summable fun q : ℕ ↦
        Ring.multichoose (m + j) q * (m + K) ^ (-(j : ℝ) - m) * (K * Δ / (m + K)) ^ q * 2 ^ j := by
      have habs : |K * Δ / (m + K)| < 1 := by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg hK hΔ0) hmK.le), div_lt_one hmK]
        nlinarith
      have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := m + j) habs
      exact (((h.mul_left ((m + K) ^ (-(j : ℝ) - m))).mul_right (2 ^ j)).congr_fun
        fun q ↦ by ring).summable
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun q _ ↦ Ring.multichoose (m + j) q * (m + K) ^ (-(j : ℝ) - m) *
        (K * Δ / (m + K)) ^ q * 2 ^ j)
      (fun q ↦ (by fun_prop : Continuous fun θ : ℝ ↦
        Ring.multichoose (m + j) q * (m + K) ^ (-(j : ℝ) - m) * (-K * Δ / (m + K)) ^ q *
          ((1 + Δ * Real.cos θ) ^ j * Real.cos θ ^ q)).aestronglyMeasurable)
      (fun q ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hbound_sum)
      intervalIntegrable_const
      (ae_of_all _ fun θ _ ↦ ?_)
    · have hmc_nonneg : 0 ≤ Ring.multichoose (m + j) q := by
        rw [multichoose_eq_gamma_div (by positivity)]
        positivity
      have hcos_le : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have h1cos_le : |1 + Δ * Real.cos θ| ≤ 2 := by
        have h1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
        have h2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
        rw [abs_le]
        constructor <;> nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_div, abs_mul,
        abs_of_nonneg hmc_nonneg, abs_of_pos (Real.rpow_pos_of_pos hmK _),
        abs_neg, abs_of_nonneg hK, abs_of_nonneg hΔ0, abs_of_pos hmK,
        abs_mul, abs_pow, abs_pow]
      have hpow1 : |1 + Δ * Real.cos θ| ^ j ≤ 2 ^ j := pow_le_pow_left₀ (abs_nonneg _) h1cos_le j
      have hpow2 : |Real.cos θ| ^ q ≤ 1 := pow_le_one₀ (abs_nonneg _) hcos_le
      calc
        Ring.multichoose (m + j) q * (m + K) ^ (-(j : ℝ) - m) * (K * Δ / (m + K)) ^ q *
            (|1 + Δ * Real.cos θ| ^ j * |Real.cos θ| ^ q)
            ≤ Ring.multichoose (m + j) q * (m + K) ^ (-(j : ℝ) - m) * (K * Δ / (m + K)) ^ q *
                (2 ^ j * 1) := by gcongr
        _ = Ring.multichoose (m + j) q * (m + K) ^ (-(j : ℝ) - m) *
              (K * Δ / (m + K)) ^ q * 2 ^ j := by ring
    · have habs : |(-K * Δ / (m + K)) * Real.cos θ| < 1 := by
        rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_nonneg hK, abs_of_nonneg hΔ0,
          abs_of_pos hmK]
        have h1 : K * Δ / (m + K) < 1 := (div_lt_one hmK).mpr (by nlinarith)
        have h2 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        calc
          K * Δ / (m + K) * |Real.cos θ| ≤ K * Δ / (m + K) * 1 :=
            mul_le_mul_of_nonneg_left h2 (div_nonneg (mul_nonneg hK hΔ0) hmK.le)
          _ < 1 := by linarith
      have hgeom := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := m + j) habs
      have hgeom' := (hgeom.mul_left ((m + K) ^ (-(j : ℝ) - m))).mul_right
        ((1 + Δ * Real.cos θ) ^ j)
      refine hgeom'.congr_fun (fun q ↦ ?_) |>.trans_eq ?_
      · rw [mul_pow]
        ring
      · have hpos1 : 0 < 1 - (-K * Δ / (m + K)) * Real.cos θ := by
          linarith [abs_lt.mp habs]
        have hbase : (m + K) * (1 - (-K * Δ / (m + K)) * Real.cos θ) =
            m + K * (1 + Δ * Real.cos θ) := by
          field_simp
          ring
        have hpos2 : 0 < m + K * (1 + Δ * Real.cos θ) := by
          have hcos1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
          have hu : 0 ≤ K * (1 + Δ * Real.cos θ) := mul_nonneg hK (by nlinarith)
          linarith
        rw [one_div, ← Real.rpow_neg hpos1.le,
          show -(j : ℝ) - m = -(m + (j : ℝ)) by ring,
          ← Real.mul_rpow hmK.le hpos1.le, hbase, Real.rpow_neg hpos2.le,
          div_eq_mul_inv, mul_comm]
  have halpha_eq : fluctuatingTwoRayAlpha m K Δ j =
      Real.Gamma (m + j) * (1 / (2 * Real.pi)) *
        ∫ θ in -Real.pi..Real.pi,
          (1 + Δ * Real.cos θ) ^ j / (m + K * (1 + Δ * Real.cos θ)) ^ (m + j) := by
    have h2 := (hint_sum.mul_left (1 / (2 * Real.pi))).mul_left (Real.Gamma (m + j))
    refine halpha_sum.unique (h2.congr_fun fun q ↦ ?_) |>.trans ?_
    · ring
    · ring
  have hper : Function.Periodic (fun θ : ℝ ↦
      (m ^ m / Real.Gamma m) * (K ^ j * Real.Gamma (m + j) / (j ! : ℝ)) *
        ((1 + Δ * Real.cos θ) ^ j / (m + K * (1 + Δ * Real.cos θ)) ^ (m + j))) (2 * Real.pi) := by
    intro θ
    simp only [Real.cos_add_two_pi]
  have hden_pos : ∀ θ : ℝ, 0 < m + K * (1 + Δ * Real.cos θ) := fun θ ↦ by
    have hcos1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hu : 0 ≤ K * (1 + Δ * Real.cos θ) := mul_nonneg hK (by nlinarith)
    linarith
  have hint_per : IntervalIntegrable (fun θ : ℝ ↦
      (m ^ m / Real.Gamma m) * (K ^ j * Real.Gamma (m + j) / (j ! : ℝ)) *
        ((1 + Δ * Real.cos θ) ^ j / (m + K * (1 + Δ * Real.cos θ)) ^ (m + j)))
      volume (-Real.pi) Real.pi := by
    refine Continuous.intervalIntegrable (Continuous.mul continuous_const
      (Continuous.div (by fun_prop) (Continuous.rpow_const (by fun_prop) fun θ ↦
        Or.inl (hden_pos θ).ne') fun θ ↦
        (Real.rpow_pos_of_pos (hden_pos θ) _).ne')) _ _
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  have hbound_eq : (-Real.pi : ℝ) + 2 * Real.pi = Real.pi := by ring
  have hbound_eq2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  rw [hbound_eq, hbound_eq2] at hshift
  rw [fluctuatingTwoRayWeight_def, halpha_eq, ← hshift, intervalIntegral.integral_const_mul]
  ring

/-- Every FTR mixture weight `w_j(m, K, Δ)` is nonnegative in the physical parameter domain. -/
theorem fluctuatingTwoRayWeight_nonneg {m K Δ : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (j : ℕ) :
    0 ≤ fluctuatingTwoRayWeight m K Δ j := by
  rw [fluctuatingTwoRayWeight_eq_integral hm hK hΔ0 hΔ1 j]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ ?_)
  have h1 : 0 ≤ 1 + Δ * Real.cos θ := by nlinarith [Real.neg_one_le_cos θ]
  have h2 : 0 < m + K * (1 + Δ * Real.cos θ) := by linarith [mul_nonneg hK h1]
  have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  have hGj : 0 < Real.Gamma (m + j) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Pointwise negative-binomial upper bound on `fluctuatingTwoRayWeight m K Δ j`. -/
private lemma fluctuatingTwoRayWeight_le_multichoose {m K Δ : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (j : ℕ) :
    fluctuatingTwoRayWeight m K Δ j ≤ Ring.multichoose m j * (2 * K / (m + 2 * K)) ^ j := by
  rw [fluctuatingTwoRayWeight_eq_integral hm hK hΔ0 hΔ1 j]
  have hden_pos : ∀ θ : ℝ, 0 < m + K * (1 + Δ * Real.cos θ) := fun θ ↦ by
    have hcos1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hu : 0 ≤ K * (1 + Δ * Real.cos θ) := mul_nonneg hK (by nlinarith)
    linarith
  have hle : (∫ θ in (0 : ℝ)..2 * Real.pi,
      (m ^ m / Real.Gamma m) * (K ^ j * Real.Gamma (m + j) / (j ! : ℝ)) *
        ((1 + Δ * Real.cos θ) ^ j / (m + K * (1 + Δ * Real.cos θ)) ^ (m + j))) ≤
      ∫ _ in (0 : ℝ)..2 * Real.pi, Ring.multichoose m j * (2 * K / (m + 2 * K)) ^ j := by
    refine intervalIntegral.integral_mono_on (by positivity) ?_ intervalIntegrable_const
      fun θ _ ↦ ?_
    · refine Continuous.intervalIntegrable (Continuous.mul continuous_const
        (Continuous.div (by fun_prop) (Continuous.rpow_const (by fun_prop) fun θ ↦
          Or.inl (hden_pos θ).ne') fun θ ↦
          (Real.rpow_pos_of_pos (hden_pos θ) _).ne')) _ _
    · set u : ℝ := K * (1 + Δ * Real.cos θ)
      have hu0 : 0 ≤ u := mul_nonneg hK (by nlinarith [Real.neg_one_le_cos θ])
      have hDcos : Δ * Real.cos θ ≤ 1 := by nlinarith [Real.cos_le_one θ]
      have hu2K : u ≤ 2 * K := by
        dsimp only [u]
        nlinarith
      have hmu : 0 < m + u := by linarith
      have hm2K : 0 < m + 2 * K := by linarith
      have hratio_le : u / (m + u) ≤ 2 * K / (m + 2 * K) := by
        rw [div_le_div_iff₀ hmu hm2K]
        nlinarith
      have hpow_le : (u / (m + u)) ^ j ≤ (2 * K / (m + 2 * K)) ^ j :=
        pow_le_pow_left₀ (div_nonneg hu0 hmu.le) hratio_le j
      have hm_le : (m / (m + u)) ^ m ≤ 1 :=
        Real.rpow_le_one (div_nonneg hm.le hmu.le) ((div_le_one hmu).mpr (by linarith)) hm.le
      have hmc_nonneg : 0 ≤ Ring.multichoose m j := by
        rw [multichoose_eq_gamma_div hm j]
        positivity
      have hid : (m ^ m / Real.Gamma m) * (K ^ j * Real.Gamma (m + j) / (j ! : ℝ)) *
          ((1 + Δ * Real.cos θ) ^ j / (m + u) ^ (m + j)) =
          (m / (m + u)) ^ m * (Ring.multichoose m j * (u / (m + u)) ^ j) := by
        rw [multichoose_eq_gamma_div hm j, Real.div_rpow hm.le hmu.le, div_pow, mul_pow,
          Real.rpow_add hmu, Real.rpow_natCast]
        have hG : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
        have hfac : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hm1 : (m + u) ^ m ≠ 0 := (Real.rpow_pos_of_pos hmu m).ne'
        have hm2 : (m + u) ^ j ≠ 0 := pow_ne_zero j hmu.ne'
        field_simp
      rw [hid]
      calc
        (m / (m + u)) ^ m * (Ring.multichoose m j * (u / (m + u)) ^ j)
            ≤ 1 * (Ring.multichoose m j * (2 * K / (m + 2 * K)) ^ j) := by
              gcongr
        _ = Ring.multichoose m j * (2 * K / (m + 2 * K)) ^ j := one_mul _
  have hpi : (1 / (2 * Real.pi)) *
      (∫ _ in (0 : ℝ)..2 * Real.pi, Ring.multichoose m j * (2 * K / (m + 2 * K)) ^ j) =
      Ring.multichoose m j * (2 * K / (m + 2 * K)) ^ j := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq hpi

/-- The FTR mixture weights sum to `1`: `HasSum (fluctuatingTwoRayWeight m K Δ) 1`. -/
theorem hasSum_fluctuatingTwoRayWeight {m K Δ : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    HasSum (fluctuatingTwoRayWeight m K Δ) 1 := by
  have hrew : ∀ j : ℕ, fluctuatingTwoRayWeight m K Δ j =
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        (1 / (2 * Real.pi)) * ((m ^ m / Real.Gamma m) * (K ^ j * Real.Gamma (m + j) / (j ! : ℝ)) *
          ((1 + Δ * Real.cos θ) ^ j / (m + K * (1 + Δ * Real.cos θ)) ^ (m + j))) := by
    intro j
    rw [fluctuatingTwoRayWeight_eq_integral hm hK hΔ0 hΔ1 j, ← intervalIntegral.integral_const_mul]
  rw [show fluctuatingTwoRayWeight m K Δ = fun j ↦ fluctuatingTwoRayWeight m K Δ j from rfl]
  simp_rw [hrew]
  have hm2K : 0 < m + 2 * K := by linarith
  have habs_bound : |2 * K / (m + 2 * K)| < 1 := by
    rw [abs_of_nonneg (div_nonneg (by positivity) hm2K.le), div_lt_one hm2K]
    linarith
  have hbound_sum : Summable fun j : ℕ ↦
      (1 / (2 * Real.pi)) * (Ring.multichoose m j * (2 * K / (m + 2 * K)) ^ j) :=
    (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := m) habs_bound).summable.mul_left _
  have hint_one : ∫ _ in (0 : ℝ)..2 * Real.pi, (1 / (2 * Real.pi) : ℝ) = 1 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp
  have hden_pos : ∀ θ : ℝ, 0 < m + K * (1 + Δ * Real.cos θ) := fun θ ↦ by
    have hcos1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hu : 0 ≤ K * (1 + Δ * Real.cos θ) := mul_nonneg hK (by nlinarith)
    linarith
  suffices HasSum (fun j : ℕ ↦
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        (1 / (2 * Real.pi)) * ((m ^ m / Real.Gamma m) * (K ^ j * Real.Gamma (m + j) / (j ! : ℝ)) *
          ((1 + Δ * Real.cos θ) ^ j / (m + K * (1 + Δ * Real.cos θ)) ^ (m + j))))
      (∫ _ in (0 : ℝ)..2 * Real.pi, (1 / (2 * Real.pi) : ℝ)) by
    rwa [hint_one] at this
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun j _ ↦ (1 / (2 * Real.pi)) * (Ring.multichoose m j * (2 * K / (m + 2 * K)) ^ j))
    (fun j ↦ (by
      refine Continuous.aestronglyMeasurable ?_
      refine Continuous.mul continuous_const (Continuous.mul continuous_const ?_)
      refine Continuous.div (by fun_prop) (Continuous.rpow_const (by fun_prop) fun θ ↦
        Or.inl (hden_pos θ).ne') fun θ ↦ (Real.rpow_pos_of_pos (hden_pos θ) _).ne' :
      AEStronglyMeasurable (fun θ : ℝ ↦
        (1 / (2 * Real.pi)) * ((m ^ m / Real.Gamma m) *
          (K ^ j * Real.Gamma (m + j) / (j ! : ℝ)) *
          ((1 + Δ * Real.cos θ) ^ j / (m + K * (1 + Δ * Real.cos θ)) ^ (m + j)))) _))
    (fun j ↦ ae_of_all _ fun θ _ ↦ ?_)
    (ae_of_all _ fun _ _ ↦ hbound_sum)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ ↦ ?_)
  · set u : ℝ := K * (1 + Δ * Real.cos θ)
    have hu0 : 0 ≤ u := mul_nonneg hK (by nlinarith [Real.neg_one_le_cos θ])
    have hDcos : Δ * Real.cos θ ≤ 1 := by nlinarith [Real.cos_le_one θ]
    have hu2K : u ≤ 2 * K := by
      dsimp only [u]
      nlinarith
    have hmu : 0 < m + u := by linarith
    have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
    have hGj : 0 < Real.Gamma (m + j) := Real.Gamma_pos_of_pos (by positivity)
    have h1cos : 0 ≤ 1 + Δ * Real.cos θ := by nlinarith [Real.neg_one_le_cos θ]
    have hnonneg : 0 ≤ (1 / (2 * Real.pi)) * ((m ^ m / Real.Gamma m) *
        (K ^ j * Real.Gamma (m + j) / (j ! : ℝ)) *
        ((1 + Δ * Real.cos θ) ^ j / (m + u) ^ (m + j))) := by
      positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hratio_le : u / (m + u) ≤ 2 * K / (m + 2 * K) := by
      rw [div_le_div_iff₀ hmu hm2K]
      nlinarith
    have hpow_le : (u / (m + u)) ^ j ≤ (2 * K / (m + 2 * K)) ^ j :=
      pow_le_pow_left₀ (div_nonneg hu0 hmu.le) hratio_le j
    have hm_le : (m / (m + u)) ^ m ≤ 1 :=
      Real.rpow_le_one (div_nonneg hm.le hmu.le) ((div_le_one hmu).mpr (by linarith)) hm.le
    have hmc_nonneg : 0 ≤ Ring.multichoose m j := by
      rw [multichoose_eq_gamma_div hm j]
      positivity
    have hid : (1 / (2 * Real.pi)) * ((m ^ m / Real.Gamma m) *
        (K ^ j * Real.Gamma (m + j) / (j ! : ℝ)) *
        ((1 + Δ * Real.cos θ) ^ j / (m + u) ^ (m + j))) =
        (1 / (2 * Real.pi)) * ((m / (m + u)) ^ m *
          (Ring.multichoose m j * (u / (m + u)) ^ j)) := by
      rw [multichoose_eq_gamma_div hm j, Real.div_rpow hm.le hmu.le, div_pow, mul_pow,
        Real.rpow_add hmu, Real.rpow_natCast]
      have hm1 : (m + u) ^ m ≠ 0 := (Real.rpow_pos_of_pos hmu m).ne'
      have hm2 : (m + u) ^ j ≠ 0 := pow_ne_zero j hmu.ne'
      field_simp
    rw [hid]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      (m / (m + u)) ^ m * (Ring.multichoose m j * (u / (m + u)) ^ j)
          ≤ 1 * (Ring.multichoose m j * (2 * K / (m + 2 * K)) ^ j) := by gcongr
      _ = Ring.multichoose m j * (2 * K / (m + 2 * K)) ^ j := one_mul _
  · set u : ℝ := K * (1 + Δ * Real.cos θ)
    have hu0 : 0 ≤ u := mul_nonneg hK (by nlinarith [Real.neg_one_le_cos θ])
    have hmu : 0 < m + u := by linarith
    have habs_u : |u / (m + u)| < 1 := by
      rw [abs_of_nonneg (div_nonneg hu0 hmu.le), div_lt_one hmu]
      linarith
    have hgeom := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := m) habs_u).mul_left
      ((1 / (2 * Real.pi)) * (m / (m + u)) ^ m)
    refine hgeom.congr_fun (fun j ↦ ?_) |>.trans_eq ?_
    · rw [multichoose_eq_gamma_div hm j, Real.div_rpow hm.le hmu.le, div_pow, mul_pow,
        Real.rpow_add hmu, Real.rpow_natCast]
      have hG : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
      have hfac : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hm1 : (m + u) ^ m ≠ 0 := (Real.rpow_pos_of_pos hmu m).ne'
      have hm2 : (m + u) ^ j ≠ 0 := pow_ne_zero j hmu.ne'
      field_simp
    · have hsub : 1 - u / (m + u) = m / (m + u) := by
        field_simp
        ring
      have hpos : 0 < (m / (m + u)) ^ m := Real.rpow_pos_of_pos (div_pos hm hmu) m
      rw [hsub]
      field_simp

/-- The FTR mixture weights have `tsum` equal to `1`. -/
@[simp]
theorem tsum_fluctuatingTwoRayWeight {m K Δ : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∑' j : ℕ, fluctuatingTwoRayWeight m K Δ j = 1 :=
  (hasSum_fluctuatingTwoRayWeight hm hK hΔ0 hΔ1).tsum_eq

/-- The FTR mixture weights are summable. -/
theorem summable_fluctuatingTwoRayWeight {m K Δ : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    Summable (fluctuatingTwoRayWeight m K Δ) :=
  (hasSum_fluctuatingTwoRayWeight hm hK hΔ0 hΔ1).summable

/-- Every FTR mixture weight is at most `1`. -/
theorem fluctuatingTwoRayWeight_le_one {m K Δ : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (j : ℕ) :
    fluctuatingTwoRayWeight m K Δ j ≤ 1 := by
  have h := (hasSum_fluctuatingTwoRayWeight hm hK hΔ0 hΔ1).summable.le_tsum j
    (fun k _ ↦ fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 k)
  rwa [tsum_fluctuatingTwoRayWeight hm hK hΔ0 hΔ1] at h

/-- At `K = 0` (Rayleigh fading), `fluctuatingTwoRayWeight m 0 Δ 0 = 1`. -/
@[simp]
theorem fluctuatingTwoRayWeight_zero_K_zero {m : ℝ} (hm : 0 < m) (Δ : ℝ) :
    fluctuatingTwoRayWeight m 0 Δ 0 = 1 := by
  rw [fluctuatingTwoRayWeight_def, fluctuatingTwoRayAlpha_def]
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, mul_zero, sub_zero,
    le_refl, ↓reduceIte, Int.toNat_zero, Nat.choose_self, Nat.cast_one, mul_one, zero_add,
    neg_zero, zpow_zero, pow_zero, ascPochhammer_zero, Polynomial.eval_one,
    Nat.factorial_zero, div_one, one_mul, add_zero]
  simp only [zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ordinaryHypergeometric_zero, mul_one, zero_sub, Real.rpow_neg hm.le]
  have hG : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hm_pow : m ^ m ≠ 0 := (Real.rpow_pos_of_pos hm m).ne'
  field_simp

/-- At `K = 0` (Rayleigh fading), all higher weights `j + 1` vanish. -/
@[simp]
theorem fluctuatingTwoRayWeight_zero_K_succ (m Δ : ℝ) (j : ℕ) :
    fluctuatingTwoRayWeight m 0 Δ (j + 1) = 0 := by
  simp [fluctuatingTwoRayWeight_def]

/-- Complete `K = 0` (Rayleigh fading) reduction of the FTR weights. -/
theorem fluctuatingTwoRayWeight_zero_K {m : ℝ} (hm : 0 < m) (Δ : ℝ) (j : ℕ) :
    fluctuatingTwoRayWeight m 0 Δ j = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [fluctuatingTwoRayWeight_zero_K_zero hm Δ]
  | succ j => simp

/-- Rician-shadowed (`Δ = 0`) special case of the FTR mixture weights:
`w_j(m, K, 0) = (Γ(m + j) / (j! Γ(m))) (m / (m + K))^m (K / (m + K))^j`. -/
theorem fluctuatingTwoRayWeight_zero_Delta {m K : ℝ} (hm : 0 < m) (hK : 0 ≤ K) (j : ℕ) :
    fluctuatingTwoRayWeight m K 0 j =
      (Real.Gamma (m + j) / ((j ! : ℝ) * Real.Gamma m)) *
        (m / (m + K)) ^ m * (K / (m + K)) ^ j := by
  rw [fluctuatingTwoRayWeight_eq_integral hm hK le_rfl zero_le_one j]
  simp only [zero_mul, add_zero, one_pow, mul_one]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hmK : 0 < m + K := by linarith
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [Real.div_rpow hm.le hmK.le, div_pow, Real.rpow_add hmK, Real.rpow_natCast]
  have hm1 : (m + K) ^ m ≠ 0 := (Real.rpow_pos_of_pos hmK m).ne'
  have hm2 : (m + K) ^ j ≠ 0 := pow_ne_zero j hmK.ne'
  have hG : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hfac : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

/-- Monotonicity of `Ring.multichoose` in the first argument for nonnegative base. -/
private lemma multichoose_le_natCast {m : ℝ} (hm : 0 ≤ m) {N : ℕ} (hmN : m ≤ (N : ℝ)) (j : ℕ) :
    Ring.multichoose m j ≤ Ring.multichoose (N : ℝ) j := by
  rw [multichoose_eq_ascPochhammer_div m j, multichoose_eq_ascPochhammer_div (N : ℝ) j]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  induction j with
  | zero => simp
  | succ k ihk =>
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    have h1 : 0 ≤ (ascPochhammer ℝ k).eval m := by
      clear ihk
      induction k with
      | zero => simp
      | succ r ihr =>
        simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_natCast]
        exact mul_nonneg ihr (by positivity)
    have h1N : 0 ≤ (ascPochhammer ℝ k).eval (N : ℝ) := h1.trans ihk
    have h2 : 0 ≤ (N : ℝ) + (k : ℝ) := by positivity
    gcongr

/-- Exponential upper bound on `Ring.multichoose (N : ℝ) j` for `1 ≤ N` and `δ > 0`. -/
private lemma multichoose_natCast_le {N : ℕ} (hN : 1 ≤ N) (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Ring.multichoose (N : ℝ) j ≤ ((δ + 1) / δ) ^ (N - 1) * (δ + 1) ^ j := by
  have hmc_bin : Ring.multichoose (N : ℝ) j = (((N - 1 + j).choose (N - 1) : ℕ) : ℝ) := by
    rw [multichoose_eq_ascPochhammer_div (N : ℝ) j]
    have hfac_eq := factorial_add_eq_mul_ascPochhammer (N - 1) j
    have hN_cast : (1 : ℝ) + ((N - 1 : ℕ) : ℝ) = (N : ℝ) := by
      have hNat : 1 + (N - 1) = N := by omega
      exact_mod_cast hNat
    rw [hN_cast] at hfac_eq
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : N - 1 ≤ N - 1 + j)
    have hsub : N - 1 + j - (N - 1) = j := by omega
    rw [hsub] at hnat
    have hcast : (((N - 1 + j).choose (N - 1) : ℕ) : ℝ) * (((N - 1)! : ℝ) * (j ! : ℝ)) =
        (((N - 1 + j)! : ℕ) : ℝ) := by
      rw [← mul_assoc]
      exact_mod_cast hnat
    have hjfac : (j ! : ℝ) ≠ 0 := by positivity
    have hNfac : (((N - 1)! : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff hjfac]
    apply mul_left_cancel₀ hNfac
    rw [← hfac_eq, ← hcast]
    ring
  rw [hmc_bin]
  have hsum := add_pow δ 1 (N - 1 + j)
  have hle := Finset.single_le_sum (f := fun i ↦ (δ ^ i * 1 ^ (N - 1 + j - i)) *
      (((N - 1 + j).choose i : ℕ) : ℝ))
    (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega : N - 1 < N - 1 + j + 1))
  simp only [one_pow, mul_one] at hle hsum
  have hbin : (((N - 1 + j).choose (N - 1) : ℕ) : ℝ) * δ ^ (N - 1) ≤ (δ + 1) ^ (N - 1 + j) := by
    rw [mul_comm]
    exact hle.trans_eq hsum.symm
  have hdiv : (((N - 1 + j).choose (N - 1) : ℕ) : ℝ) ≤
      (δ + 1) ^ (N - 1 + j) / δ ^ (N - 1) :=
    (le_div_iff₀ (pow_pos hδ (N - 1))).mpr hbin
  have hrhs : (δ + 1) ^ (N - 1 + j) / δ ^ (N - 1) =
      ((δ + 1) / δ) ^ (N - 1) * (δ + 1) ^ j := by
    rw [pow_add, mul_div_right_comm, ← div_pow]
  exact hdiv.trans_eq hrhs

/-- Explicit exponential upper bound on the tail sum `∑' j, w_{M + 1 + j}(m, K, Δ)` of the FTR
mixture weights for any truncation index `M : ℕ`. -/
theorem tsum_fluctuatingTwoRayWeight_tail_le {m K Δ : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (M : ℕ) :
    ∑' j : ℕ, fluctuatingTwoRayWeight m K Δ (M + 1 + j) ≤
      (2 * (m + 2 * K) / m) ^ (Nat.ceil m - 1) * ((m + 4 * K) / m) *
        (4 * K / (m + 4 * K)) ^ (M + 1) := by
  have hm4K : 0 < m + 4 * K := by linarith
  have hm2K : 0 < m + 2 * K := by linarith
  have hδ_pos : 0 < m / (m + 4 * K) := div_pos hm hm4K
  have hδ_add : m / (m + 4 * K) + 1 = 2 * (m + 2 * K) / (m + 4 * K) := by
    rw [div_add_one hm4K.ne']
    congr 1
    ring
  have hδ_ratio : (m / (m + 4 * K) + 1) / (m / (m + 4 * K)) = 2 * (m + 2 * K) / m := by
    rw [div_add_one hm4K.ne', div_div_div_cancel_right₀ hm4K.ne']
    congr 1
    ring
  have hρ_nonneg : 0 ≤ 4 * K / (m + 4 * K) := by positivity
  have hρ_lt_one : 4 * K / (m + 4 * K) < 1 := (div_lt_one hm4K).mpr (by linarith)
  have hterm_le : ∀ j : ℕ, fluctuatingTwoRayWeight m K Δ j ≤
      (2 * (m + 2 * K) / m) ^ (Nat.ceil m - 1) * (4 * K / (m + 4 * K)) ^ j := by
    intro j
    have hmc1 := multichoose_le_natCast hm.le (Nat.le_ceil m) j
    have hmc2 := multichoose_natCast_le (Nat.ceil_pos.mpr hm) j hδ_pos
    rw [hδ_ratio] at hmc2
    have hmc_exp : Ring.multichoose m j ≤
        (2 * (m + 2 * K) / m) ^ (Nat.ceil m - 1) * (m / (m + 4 * K) + 1) ^ j :=
      hmc1.trans hmc2
    have hw_le := fluctuatingTwoRayWeight_le_multichoose hm hK hΔ0 hΔ1 j
    have hsimp : (2 * (m + 2 * K) / (m + 4 * K)) * (2 * K / (m + 2 * K)) =
        4 * K / (m + 4 * K) := by
      rw [div_mul_div_comm, show 2 * (m + 2 * K) * (2 * K) = (4 * K) * (m + 2 * K) by ring,
        mul_div_mul_right _ _ hm2K.ne']
    have hpow_eq : (m / (m + 4 * K) + 1) ^ j * (2 * K / (m + 2 * K)) ^ j =
        (4 * K / (m + 4 * K)) ^ j := by
      rw [← mul_pow, hδ_add, hsimp]
    calc
      fluctuatingTwoRayWeight m K Δ j
          ≤ Ring.multichoose m j * (2 * K / (m + 2 * K)) ^ j := hw_le
      _ ≤ ((2 * (m + 2 * K) / m) ^ (Nat.ceil m - 1) * (m / (m + 4 * K) + 1) ^ j) *
            (2 * K / (m + 2 * K)) ^ j := by gcongr
      _ = (2 * (m + 2 * K) / m) ^ (Nat.ceil m - 1) *
            ((m / (m + 4 * K) + 1) ^ j * (2 * K / (m + 2 * K)) ^ j) := by rw [mul_assoc]
      _ = (2 * (m + 2 * K) / m) ^ (Nat.ceil m - 1) * (4 * K / (m + 4 * K)) ^ j := by
            rw [hpow_eq]
  have hgeom : HasSum (fun j : ℕ ↦
      (2 * (m + 2 * K) / m) ^ (Nat.ceil m - 1) * (4 * K / (m + 4 * K)) ^ (M + 1 + j))
      ((2 * (m + 2 * K) / m) ^ (Nat.ceil m - 1) * ((m + 4 * K) / m) *
        (4 * K / (m + 4 * K)) ^ (M + 1)) := by
    have hg := (hasSum_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_left
      ((2 * (m + 2 * K) / m) ^ (Nat.ceil m - 1) * (4 * K / (m + 4 * K)) ^ (M + 1))
    have h1ρ : 1 - 4 * K / (m + 4 * K) = m / (m + 4 * K) := by
      rw [one_sub_div hm4K.ne']
      congr 1
      ring
    have hinv : (1 - 4 * K / (m + 4 * K))⁻¹ = (m + 4 * K) / m := by rw [h1ρ, inv_div]
    rw [hinv] at hg
    refine (hg.congr_fun fun j ↦ ?_).trans_eq ?_
    · rw [pow_add, mul_assoc]
    · rw [mul_right_comm]
  have htail_sum : Summable (fun j : ℕ ↦ fluctuatingTwoRayWeight m K Δ (M + 1 + j)) := by
    simpa only [add_comm (M + 1)] using
      (summable_nat_add_iff (M + 1)).mpr (summable_fluctuatingTwoRayWeight hm hK hΔ0 hΔ1)
  exact hasSum_le (fun j ↦ hterm_le (M + 1 + j)) htail_sum.hasSum hgeom

end Weights

end ProbabilityTheory
