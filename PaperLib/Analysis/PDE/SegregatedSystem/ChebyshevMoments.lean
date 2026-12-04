module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev Polynomial Expansions and Unit-Circle Moment Equivalences

This module establishes the trigonometric and bivariate unit-circle representations of Chebyshev
polynomials of the first and second kinds, the inverse expansion of monomials $x^n$ into
first-kind Chebyshev polynomials $T_i(x)$ and into the span of second-kind Chebyshev polynomials
$U_\kappa(x)$, and the equivalence between vanishing Chebyshev, trigonometric, and bivariate
monomial moments of circle-integrable real-valued functions on the unit circle.

## Main declarations

* Multiple-angle binomial expansions and unit-circle Chebyshev representations:
  `SegregatedSystem.sin_nat_mul_eq_sum`, `SegregatedSystem.cos_nat_mul_eq_sum`,
  `SegregatedSystem.eval_T_eq_sum_of_sq_add_sq_eq_one`,
  `SegregatedSystem.mul_eval_U_eq_sum_of_sq_add_sq_eq_one`.
* Inverse Chebyshev-I expansion and Chebyshev-II span:
  `SegregatedSystem.X_pow_eq_sum_T`, `SegregatedSystem.X_pow_eq_sum_chebyshevT`,
  `SegregatedSystem.pow_two_ne_sum_chebyshevT_choose_index`,
  `SegregatedSystem.T_zero_eq_U_zero`, `SegregatedSystem.T_one_eq_half_U_one`,
  `SegregatedSystem.T_eq_half_U_sub_U`, `SegregatedSystem.eval_T_eq_half_eval_U_sub_U`,
  `SegregatedSystem.T_mem_span_U`, `SegregatedSystem.X_pow_mem_span_U`,
  `SegregatedSystem.pow_mem_span_U`, `SegregatedSystem.exists_pow_eq_sum_eval_U`.
* Unit-circle vanishing-moment predicates and equivalences:
  `SegregatedSystem.ChebyshevMomentsVanish`, `SegregatedSystem.MonomialMomentsVanish`,
  `SegregatedSystem.TrigMomentsVanish`,
  `SegregatedSystem.chebyshevMomentsVanish_iff_trigMomentsVanish`,
  `SegregatedSystem.chebyshevMomentsVanish_iff_monomialMomentsVanish`,
  `SegregatedSystem.trigMomentsVanish_iff_monomialMomentsVanish`,
  `SegregatedSystem.monomialMomentsVanish_iff_add_lt`,
  `SegregatedSystem.monomialMomentsVanish_one_iff`,
  `SegregatedSystem.monomialMomentsVanish_two_iff`,
  `SegregatedSystem.monomialMomentsVanish_three_iff`.
* Concrete non-constant unit-circle harmonic moment witness and order sharpness:
  `SegregatedSystem.chebyshevMomentsVanish_eval_T_three`,
  `SegregatedSystem.not_chebyshevMomentsVanish_eval_T_three_four`.
-/

@[expose] public section

noncomputable section

namespace SegregatedSystem

open MeasureTheory Polynomial

/-! ### 1. Multiple-Angle Binomial Expansions and Bivariate Chebyshev Identities -/

section TrigAndBivariateChebyshev

private lemma complex_I_pow_re (h : ℕ) :
    (Complex.I ^ h).re = if Even h then (-1 : ℝ) ^ (h / 2) else 0 := by
  rcases Nat.even_or_odd h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · split_ifs with hev
    · rw [show (k + k) / 2 = k by omega, ← two_mul, pow_mul, Complex.I_sq]
      exact_mod_cast Complex.ofReal_re ((-1 : ℝ) ^ k)
    · exact absurd ⟨k, rfl⟩ hev
  · split_ifs with hev
    · exact absurd hev (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)
    · rw [pow_add, pow_mul, pow_one, Complex.I_sq]
      have hcast : ((-1 : ℂ) ^ k * Complex.I) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
        push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring

private lemma complex_I_pow_im (h : ℕ) :
    (Complex.I ^ h).im = if Odd h then (-1 : ℝ) ^ ((h - 1) / 2) else 0 := by
  rcases Nat.even_or_odd h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · split_ifs with hod
    · exact absurd hod (Nat.not_odd_iff_even.mpr ⟨k, rfl⟩)
    · rw [← two_mul, pow_mul, Complex.I_sq]
      have hcast : ((-1 : ℂ) ^ k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_im]
  · split_ifs with hod
    · rw [show (2 * k + 1 - 1) / 2 = k by omega, pow_add, pow_mul, pow_one, Complex.I_sq]
      have hcast : ((-1 : ℂ) ^ k * Complex.I) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
        push_cast; rfl
      rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · exact absurd ⟨k, rfl⟩ hod

private lemma de_moivre_binom (j : ℕ) (θ : ℝ) :
    ((Real.cos (j * θ) : ℂ) + (Real.sin (j * θ) : ℂ) * Complex.I) =
      ∑ h ∈ Finset.range (j + 1),
        (((j.choose h : ℝ) * (Real.cos θ) ^ (j - h) * (Real.sin θ) ^ h : ℝ) : ℂ) *
          Complex.I ^ h := by
  have hexp :
      ((Real.cos (j * θ) : ℂ) + (Real.sin (j * θ) : ℂ) * Complex.I) =
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ j := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_I,
      Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_I,
      ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [hexp, add_comm (Real.cos θ : ℂ), add_pow]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [mul_pow]
  push_cast
  ring

/-- Binomial multiple-angle expansion for $\cos(j\theta)$ over even indices $0 \le h \le j$. -/
theorem cos_nat_mul_eq_sum (j : ℕ) (θ : ℝ) :
    Real.cos (j * θ) =
      ∑ h ∈ (Finset.range (j + 1)).filter Even,
        (-1 : ℝ) ^ (h / 2) * (j.choose h : ℝ) * (Real.cos θ) ^ (j - h) * (Real.sin θ) ^ h := by
  have hre := congrArg Complex.re (de_moivre_binom j θ)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.re_sum] at hre
  rw [hre, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [complex_I_pow_re]
  split_ifs <;> ring

/-- Binomial multiple-angle expansion for $\sin(j\theta)$ over odd indices $1 \le h \le j$. -/
theorem sin_nat_mul_eq_sum (j : ℕ) (θ : ℝ) :
    Real.sin (j * θ) =
      ∑ h ∈ (Finset.range (j + 1)).filter Odd,
        (-1 : ℝ) ^ ((h - 1) / 2) * (j.choose h : ℝ) *
          (Real.cos θ) ^ (j - h) * (Real.sin θ) ^ h := by
  have him := congrArg Complex.im (de_moivre_binom j θ)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, zero_mul, zero_add, add_zero, Complex.im_sum] at him
  rw [him, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [complex_I_pow_im]
  split_ifs <;> ring

private lemma exists_cos_sin_of_sq_add_sq_eq_one {ζ₁ ζ₂ : ℝ} (hζ : ζ₁ ^ 2 + ζ₂ ^ 2 = 1) :
    ∃ θ : ℝ, ζ₁ = Real.cos θ ∧ ζ₂ = Real.sin θ := by
  let z : ℂ := ⟨ζ₁, ζ₂⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have hsq : ζ₁ * ζ₁ + ζ₂ * ζ₂ = 1 := by linear_combination hζ
    rw [hsq, Real.sqrt_one]
  refine ⟨z.arg, ?_, ?_⟩
  · have h := Complex.cos_arg (x := z) (by intro hz; rw [hz, norm_zero] at hnorm; norm_num at hnorm)
    rw [hnorm, div_one] at h
    exact h.symm
  · have h := Complex.sin_arg z
    rw [hnorm, div_one] at h
    exact h.symm

/-- Bivariate homogeneous expansion of the first-kind Chebyshev polynomial $T_j(\zeta_1)$ for any
point $(\zeta_1, \zeta_2) \in \mathbb{R}^2$ on the unit circle $\zeta_1^2 + \zeta_2^2 = 1$. -/
theorem eval_T_eq_sum_of_sq_add_sq_eq_one {ζ₁ ζ₂ : ℝ} (hζ : ζ₁ ^ 2 + ζ₂ ^ 2 = 1) (j : ℕ) :
    (Polynomial.Chebyshev.T ℝ j).eval ζ₁ =
      ∑ h ∈ (Finset.range (j + 1)).filter Even,
        (-1 : ℝ) ^ (h / 2) * (j.choose h : ℝ) * ζ₁ ^ (j - h) * ζ₂ ^ h := by
  obtain ⟨θ, rfl, rfl⟩ := exists_cos_sin_of_sq_add_sq_eq_one hζ
  rw [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, cos_nat_mul_eq_sum]

/-- Bivariate homogeneous expansion of $\zeta_2 U_{j-1}(\zeta_1)$ for $j \ge 1$ and any point
$(\zeta_1, \zeta_2) \in \mathbb{R}^2$ on the unit circle $\zeta_1^2 + \zeta_2^2 = 1$. -/
theorem mul_eval_U_eq_sum_of_sq_add_sq_eq_one {ζ₁ ζ₂ : ℝ} (hζ : ζ₁ ^ 2 + ζ₂ ^ 2 = 1)
    {j : ℕ} (hj : 1 ≤ j) :
    ζ₂ * (Polynomial.Chebyshev.U ℝ (j - 1 : ℕ)).eval ζ₁ =
      ∑ h ∈ (Finset.range (j + 1)).filter Odd,
        (-1 : ℝ) ^ ((h - 1) / 2) * (j.choose h : ℝ) * ζ₁ ^ (j - h) * ζ₂ ^ h := by
  obtain ⟨θ, rfl, rfl⟩ := exists_cos_sin_of_sq_add_sq_eq_one hζ
  rw [mul_comm, Polynomial.Chebyshev.U_real_cos]
  have hcast : (((j - 1 : ℕ) : ℤ) : ℝ) + 1 = (j : ℝ) := by
    push_cast
    rw [Nat.cast_sub hj]
    ring
  rw [hcast, sin_nat_mul_eq_sum]

end TrigAndBivariateChebyshev

/-! ### 2. Inverse Chebyshev-I Expansion and Chebyshev-II Span -/

section InverseChebyshev

private lemma two_mul_X_pow_eq_sum_T (n : ℕ) :
    (2 * Polynomial.X : ℝ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (n.choose k : ℝ) * Polynomial.Chebyshev.T ℝ ((n : ℤ) - 2 * (k : ℤ)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have hstep : ∀ k : ℕ,
        (2 * Polynomial.X : ℝ[X]) *
            (Polynomial.C (n.choose k : ℝ) * Polynomial.Chebyshev.T ℝ ((n : ℤ) - 2 * (k : ℤ))) =
          Polynomial.C (n.choose k : ℝ) *
              Polynomial.Chebyshev.T ℝ (((n + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) +
            Polynomial.C (n.choose k : ℝ) *
              Polynomial.Chebyshev.T ℝ (((n + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
      intro k
      have hT := Polynomial.Chebyshev.T_mul_T ℝ ((n : ℤ) - 2 * (k : ℤ)) 1
      rw [Polynomial.Chebyshev.T_one] at hT
      have h1 : (n : ℤ) - 2 * (k : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) - 2 * (k : ℤ) := by omega
      have h2 : (n : ℤ) - 2 * (k : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) := by omega
      rw [h1, h2] at hT
      linear_combination Polynomial.C (n.choose k : ℝ) * hT
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ n,
      Finset.sum_range_succ _ n, Finset.sum_range_succ' _ n]
    simp only [Nat.choose_zero_right, Nat.cast_one, map_one, one_mul, Nat.cast_zero, mul_zero,
      sub_zero, Nat.choose_self]
    have hcomb :
        ∑ k ∈ Finset.range n,
            Polynomial.C ((n.choose (k + 1) : ℕ) : ℝ) *
              Polynomial.Chebyshev.T ℝ (((n + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) +
          ∑ k ∈ Finset.range n,
            Polynomial.C ((n.choose k : ℕ) : ℝ) *
              Polynomial.Chebyshev.T ℝ (((n + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range n,
          Polynomial.C (((n + 1).choose (k + 1) : ℕ) : ℝ) *
            Polynomial.Chebyshev.T ℝ (((n + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ n k]
      simp only [Nat.cast_add, map_add]
      ring
    linear_combination hcomb

private lemma fiber_natAbs_sub_two_mul {n i : ℕ} (hi : i ≤ n) (hmod : i ≡ n [MOD 2]) :
    (Finset.range (n + 1)).filter (fun k : ℕ ↦ Int.natAbs ((n : ℤ) - 2 * (k : ℤ)) = i) =
      {(n - i) / 2, (n + i) / 2} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  rw [Nat.ModEq] at hmod
  omega

/-- Polynomial-ring inverse Chebyshev expansion expressing `X ^ n : ℝ[X]` as an explicit linear
combination of `Polynomial.Chebyshev.T ℝ i` over `0 ≤ i ≤ n` with `i ≡ n [MOD 2]`, halving the
constant mode `i = 0`. -/
theorem X_pow_eq_sum_T (n : ℕ) :
    (Polynomial.X : ℝ[X]) ^ n =
      Polynomial.C ((2 : ℝ) ^ (1 - (n : ℤ))) *
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i ↦ i ≡ n [MOD 2]),
          Polynomial.C ((if i = 0 then (1 / 2 : ℝ) else 1) *
            (n.choose ((n - i) / 2) : ℝ)) * Polynomial.Chebyshev.T ℝ i := by
  have h2X := two_mul_X_pow_eq_sum_T n
  have hmap : ∀ k ∈ Finset.range (n + 1),
      Int.natAbs ((n : ℤ) - 2 * (k : ℤ)) ∈
        (Finset.range (n + 1)).filter (fun i ↦ i ≡ n [MOD 2]) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range, Nat.ModEq]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap] at h2X
  have hfib : ∀ i ∈ (Finset.range (n + 1)).filter (fun i ↦ i ≡ n [MOD 2]),
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ Int.natAbs ((n : ℤ) - 2 * (k : ℤ)) = i),
          Polynomial.C (n.choose k : ℝ) * Polynomial.Chebyshev.T ℝ ((n : ℤ) - 2 * (k : ℤ)) =
        Polynomial.C ((if i = 0 then (1 : ℝ) else 2) * (n.choose ((n - i) / 2) : ℝ)) *
          Polynomial.Chebyshev.T ℝ i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hi_le : i ≤ n := by omega
    rw [fiber_natAbs_sub_two_mul hi_le hi.2]
    have hmod2 : i % 2 = n % 2 := hi.2
    by_cases hi0 : i = 0
    · subst hi0
      have heq : (n - 0) / 2 = (n + 0) / 2 := by omega
      rw [heq, Finset.pair_eq_singleton, Finset.sum_singleton]
      have hsub : (n : ℤ) - 2 * (((n + 0) / 2 : ℕ) : ℤ) = 0 := by omega
      rw [hsub, Polynomial.Chebyshev.T_zero]
      simp
    · have hne : (n - i) / 2 ≠ (n + i) / 2 := by omega
      simp only [hi0, ↓reduceIte]
      rw [Finset.sum_pair hne]
      have h1 : (n : ℤ) - 2 * (((n - i) / 2 : ℕ) : ℤ) = (i : ℤ) := by omega
      have h2 : (n : ℤ) - 2 * (((n + i) / 2 : ℕ) : ℤ) = -(i : ℤ) := by omega
      have hsymm : (n + i) / 2 = n - (n - i) / 2 := by omega
      have hle_div : (n - i) / 2 ≤ n := by omega
      rw [h1, h2, Polynomial.Chebyshev.T_neg, hsymm, Nat.choose_symm hle_div]
      simp only [map_mul, map_ofNat]
      ring
  rw [Finset.sum_congr rfl hfib] at h2X
  have h2pow : (2 * Polynomial.X : ℝ[X]) ^ n = Polynomial.C ((2 : ℝ) ^ n) * Polynomial.X ^ n := by
    rw [mul_pow, ← Polynomial.C_ofNat, ← Polynomial.C_pow]
  rw [h2pow] at h2X
  have hinv := congrArg (fun p ↦ Polynomial.C ((2 : ℝ) ^ n)⁻¹ * p) h2X
  have hcancel : Polynomial.C ((2 : ℝ) ^ n)⁻¹ * (Polynomial.C ((2 : ℝ) ^ n) * Polynomial.X ^ n) =
      Polynomial.X ^ n := by
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]
  change Polynomial.C ((2 : ℝ) ^ n)⁻¹ * (Polynomial.C ((2 : ℝ) ^ n) * Polynomial.X ^ n) = _ at hinv
  rw [hcancel, Finset.mul_sum] at hinv
  rw [hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
  congr 2
  have hzpow : (2 : ℝ) ^ (1 - (n : ℤ)) = (2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one, zpow_neg, zpow_natCast]
  rw [hzpow]
  split_ifs <;> ring

/-- Inverse Chebyshev polynomial expansion expressing $x^n$ as an explicit real linear combination
of first-kind Chebyshev polynomials $T_i(x)$ over $0 \le i \le n$ with $i \equiv n \pmod{2}$,
halving the $i = 0$ term. -/
theorem X_pow_eq_sum_chebyshevT (n : ℕ) (x : ℝ) :
    x ^ n =
      (2 : ℝ) ^ (1 - (n : ℤ)) *
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i ↦ i ≡ n [MOD 2]),
          (if i = 0 then (1 / 2 : ℝ) else 1) *
            (n.choose ((n - i) / 2) : ℝ) * (Polynomial.Chebyshev.T ℝ i).eval x := by
  have hev := congrArg (Polynomial.evalRingHom x) (X_pow_eq_sum_T n)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hev
  rw [hev, ← Polynomial.coe_evalRingHom, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]

/-- Sharpness counterexample showing that replacing the binomial coefficient
$\binom{n}{(n - i)/2}$ in `X_pow_eq_sum_chebyshevT` with the unshifted index $\binom{n}{i}$ fails
already at $n = 2$ and $x = 1$ (evaluating to $3/4 \ne 1$). -/
theorem pow_two_ne_sum_chebyshevT_choose_index :
    (1 : ℝ) ^ 2 ≠
      (2 : ℝ) ^ (1 - (2 : ℤ)) *
        ∑ i ∈ (Finset.range (2 + 1)).filter (fun i ↦ i ≡ 2 [MOD 2]),
          (if i = 0 then (1 / 2 : ℝ) else 1) *
            (Nat.choose 2 i : ℝ) * (Polynomial.Chebyshev.T ℝ i).eval 1 := by
  have hset : (Finset.range 3).filter (fun i ↦ i ≡ 2 [MOD 2]) = {0, 2} := by decide
  rw [hset]
  norm_num [Polynomial.Chebyshev.T_eval_one]

/-- Degree-zero Chebyshev relation $T_0 = U_0$ in $\mathbb{R}[X]$. -/
theorem T_zero_eq_U_zero :
    Polynomial.Chebyshev.T ℝ 0 = Polynomial.Chebyshev.U ℝ 0 := by
  simp

/-- Degree-one Chebyshev relation $T_1 = \frac{1}{2} U_1$ in $\mathbb{R}[X]$. -/
theorem T_one_eq_half_U_one :
    Polynomial.Chebyshev.T ℝ 1 = (1 / 2 : ℝ) • Polynomial.Chebyshev.U ℝ 1 := by
  rw [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.U_one, Polynomial.smul_eq_C_mul]
  ext k
  simp [Polynomial.coeff_C_mul]

/-- Transition identity $T_\kappa = \frac{1}{2}(U_\kappa - U_{\kappa - 2})$ in $\mathbb{R}[X]$ for
every $\kappa \ge 2$. -/
theorem T_eq_half_U_sub_U {κ : ℕ} (hκ : 2 ≤ κ) :
    Polynomial.Chebyshev.T ℝ κ =
      (1 / 2 : ℝ) • (Polynomial.Chebyshev.U ℝ κ - Polynomial.Chebyshev.U ℝ (κ - 2 : ℕ)) := by
  have h := Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ (κ - 2 : ℕ)
  have hidx : ((κ - 2 : ℕ) : ℤ) + 2 = (κ : ℤ) := by omega
  rw [hidx] at h
  have hsmul := congrArg (fun p ↦ (1 / 2 : ℝ) • p) h
  change (1 / 2 : ℝ) • (2 * Polynomial.Chebyshev.T ℝ κ) =
    (1 / 2 : ℝ) • (Polynomial.Chebyshev.U ℝ κ - Polynomial.Chebyshev.U ℝ (κ - 2 : ℕ)) at hsmul
  rw [Polynomial.smul_eq_C_mul, ← mul_assoc] at hsmul
  have hc : Polynomial.C (1 / 2 : ℝ) * (2 : ℝ[X]) = 1 := by
    rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]
    norm_num
  rwa [hc, one_mul] at hsmul

/-- Pointwise evaluation form of $T_\kappa(x) = \frac{1}{2}(U_\kappa(x) - U_{\kappa - 2}(x))$ for
$\kappa \ge 2$. -/
theorem eval_T_eq_half_eval_U_sub_U {κ : ℕ} (hκ : 2 ≤ κ) (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ κ).eval x =
      (1 / 2 : ℝ) *
        ((Polynomial.Chebyshev.U ℝ κ).eval x - (Polynomial.Chebyshev.U ℝ (κ - 2 : ℕ)).eval x) := by
  rw [T_eq_half_U_sub_U hκ, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub]

/-- Every first-kind Chebyshev polynomial $T_\kappa$ belongs to the $\mathbb{R}$-linear span of
$\{U_j : 0 \le j \le \kappa\}$. -/
theorem T_mem_span_U (κ : ℕ) :
    Polynomial.Chebyshev.T ℝ κ ∈
      Submodule.span ℝ ((fun j : ℕ ↦ Polynomial.Chebyshev.U ℝ j) '' Set.Iic κ) := by
  match κ with
  | 0 =>
    rw [Nat.cast_zero, T_zero_eq_U_zero]
    exact Submodule.subset_span ⟨0, by simp, rfl⟩
  | 1 =>
    rw [Nat.cast_one, T_one_eq_half_U_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp, rfl⟩)
  | k + 2 =>
    rw [T_eq_half_U_sub_U (by omega : 2 ≤ k + 2)]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact Submodule.subset_span ⟨k + 2, by simp, rfl⟩
    · exact Submodule.subset_span ⟨k, by simp, by simp⟩

/-- Every monomial `X ^ m : ℝ[X]` belongs to the $\mathbb{R}$-linear span of
$\{U_\kappa : 0 \le \kappa \le m\}$. -/
theorem X_pow_mem_span_U (m : ℕ) :
    (Polynomial.X : ℝ[X]) ^ m ∈
      Submodule.span ℝ ((fun κ : ℕ ↦ Polynomial.Chebyshev.U ℝ κ) '' Set.Iic m) := by
  rw [X_pow_eq_sum_T m, ← Polynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  rw [← Polynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.span_mono (Set.image_mono ?_) (T_mem_span_U i)
  intro j hj
  simp only [Set.mem_Iic] at hj ⊢
  omega

/-- The monomial function $x \mapsto x^m$ on $\mathbb{R}$ belongs to the $\mathbb{R}$-linear span
of the Chebyshev-II polynomial functions $x \mapsto U_\kappa(x)$ for $\kappa \le m$. -/
theorem pow_mem_span_U (m : ℕ) :
    (fun x : ℝ ↦ x ^ m) ∈
      Submodule.span ℝ
        ((fun κ : ℕ ↦ fun x : ℝ ↦ (Polynomial.Chebyshev.U ℝ κ).eval x) '' Set.Iic m) := by
  let evLM : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun P x ↦ P.eval x
      map_add' := fun P Q ↦ by ext x; simp
      map_smul' := fun c P ↦ by ext x; simp [Polynomial.smul_eq_C_mul] }
  have himg : (fun κ : ℕ ↦ fun x : ℝ ↦ (Polynomial.Chebyshev.U ℝ κ).eval x) '' Set.Iic m =
      evLM '' ((fun κ : ℕ ↦ Polynomial.Chebyshev.U ℝ κ) '' Set.Iic m) := by
    ext g
    simp [evLM, Set.mem_image]
  rw [himg, ← Submodule.map_span]
  refine ⟨Polynomial.X ^ m, X_pow_mem_span_U m, ?_⟩
  ext x
  simp [evLM]

/-- Explicit finite-sum form of `pow_mem_span_U`: for every $m \in \mathbb{N}$, there exist real
coefficients $c_0, \dots, c_m$ such that $x^m = \sum_{\kappa = 0}^m c_\kappa U_\kappa(x)$ for all
$x \in \mathbb{R}$. -/
theorem exists_pow_eq_sum_eval_U (m : ℕ) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ,
      x ^ m = ∑ κ ∈ Finset.range (m + 1), c κ * (Polynomial.Chebyshev.U ℝ κ).eval x := by
  have hspan : ∀ P ∈ Submodule.span ℝ ((fun κ : ℕ ↦ Polynomial.Chebyshev.U ℝ κ) '' Set.Iic m),
      ∃ c : ℕ → ℝ,
        P = ∑ κ ∈ Finset.range (m + 1), Polynomial.C (c κ) * Polynomial.Chebyshev.U ℝ κ := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨j, hj, rfl⟩
      rw [Set.mem_Iic] at hj
      refine ⟨fun κ ↦ if κ = j then 1 else 0, ?_⟩
      have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have hsum : ∑ κ ∈ Finset.range (m + 1),
          Polynomial.C (if κ = j then (1 : ℝ) else 0) * Polynomial.Chebyshev.U ℝ κ =
          ∑ κ ∈ Finset.range (m + 1),
            if κ = j then Polynomial.Chebyshev.U ℝ κ else 0 := by
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        split_ifs <;> simp
      rw [hsum, Finset.sum_ite_eq' (Finset.range (m + 1)) j]
      simp [hmem]
    · exact ⟨fun _ ↦ 0, by simp⟩
    · rintro P₁ P₂ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      refine ⟨fun κ ↦ c₁ κ + c₂ κ, ?_⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [Polynomial.C_add, add_mul]
    · rintro a P₁ _ ⟨c₁, rfl⟩
      refine ⟨fun κ ↦ a * c₁ κ, ?_⟩
      rw [Polynomial.smul_eq_C_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [Polynomial.C_mul, mul_assoc]
  obtain ⟨c, hc⟩ := hspan _ (X_pow_mem_span_U m)
  refine ⟨c, fun x ↦ ?_⟩
  have hev := congrArg (Polynomial.evalRingHom x) hc
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X] at hev
  rw [hev, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]

end InverseChebyshev

/-! ### 3. Unit-Circle Vanishing-Moment Predicates and Equivalences -/

section CircleMoments

/-- Vanishing of the Chebyshev moments of $f : \mathbb{C} \to \mathbb{R}$ up to order $s$ on the
unit circle: $\int_{-\pi}^\pi f(e^{i\theta}) T_j(\mathrm{Re}\, e^{i\theta})\,d\theta = 0$ for
$0 \le j < s$ and $\int_{-\pi}^\pi f(e^{i\theta}) (\mathrm{Im}\, e^{i\theta})
U_{j-1}(\mathrm{Re}\, e^{i\theta})\,d\theta = 0$ for $1 \le j < s$. -/
def ChebyshevMomentsVanish (f : ℂ → ℝ) (s : ℕ) : Prop :=
  (∀ j < s, ∫ θ in (-Real.pi)..Real.pi,
    f (circleMap 0 1 θ) * (Polynomial.Chebyshev.T ℝ j).eval (circleMap 0 1 θ).re = 0) ∧
  (∀ j, 1 ≤ j → j < s → ∫ θ in (-Real.pi)..Real.pi,
    f (circleMap 0 1 θ) * (circleMap 0 1 θ).im *
      (Polynomial.Chebyshev.U ℝ (j - 1 : ℕ)).eval (circleMap 0 1 θ).re = 0)

theorem chebyshevMomentsVanish_def (f : ℂ → ℝ) (s : ℕ) :
    ChebyshevMomentsVanish f s =
      ((∀ j < s, ∫ θ in (-Real.pi)..Real.pi,
        f (circleMap 0 1 θ) * (Polynomial.Chebyshev.T ℝ j).eval (circleMap 0 1 θ).re = 0) ∧
      (∀ j, 1 ≤ j → j < s → ∫ θ in (-Real.pi)..Real.pi,
        f (circleMap 0 1 θ) * (circleMap 0 1 θ).im *
          (Polynomial.Chebyshev.U ℝ (j - 1 : ℕ)).eval (circleMap 0 1 θ).re = 0)) := rfl

@[simp, grind =]
theorem chebyshevMomentsVanish_iff {f : ℂ → ℝ} {s : ℕ} :
    ChebyshevMomentsVanish f s ↔
      (∀ j < s, ∫ θ in (-Real.pi)..Real.pi,
        f (circleMap 0 1 θ) * (Polynomial.Chebyshev.T ℝ j).eval (circleMap 0 1 θ).re = 0) ∧
      (∀ j, 1 ≤ j → j < s → ∫ θ in (-Real.pi)..Real.pi,
        f (circleMap 0 1 θ) * (circleMap 0 1 θ).im *
          (Polynomial.Chebyshev.U ℝ (j - 1 : ℕ)).eval (circleMap 0 1 θ).re = 0) := Iff.rfl

/-- Vanishing of the bivariate monomial moments of $f : \mathbb{C} \to \mathbb{R}$ of total degree
strictly less than $s$ on the unit circle:
$\int_{-\pi}^\pi f(e^{i\theta}) (\mathrm{Re}\, e^{i\theta})^{j - h}
(\mathrm{Im}\, e^{i\theta})^h\,d\theta = 0$ for all $0 \le j < s$ and $0 \le h \le j$. -/
def MonomialMomentsVanish (f : ℂ → ℝ) (s : ℕ) : Prop :=
  ∀ j < s, ∀ h ≤ j, ∫ θ in (-Real.pi)..Real.pi,
    f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ (j - h) * (circleMap 0 1 θ).im ^ h = 0

theorem monomialMomentsVanish_def (f : ℂ → ℝ) (s : ℕ) :
    MonomialMomentsVanish f s = (∀ j < s, ∀ h ≤ j, ∫ θ in (-Real.pi)..Real.pi,
      f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ (j - h) * (circleMap 0 1 θ).im ^ h = 0) := rfl

@[simp, grind =]
theorem monomialMomentsVanish_iff {f : ℂ → ℝ} {s : ℕ} :
    MonomialMomentsVanish f s ↔ ∀ j < s, ∀ h ≤ j, ∫ θ in (-Real.pi)..Real.pi,
      f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ (j - h) * (circleMap 0 1 θ).im ^ h = 0 := Iff.rfl

/-- Vanishing of the trigonometric Fourier moments of $f : \mathbb{C} \to \mathbb{R}$ up to order
$s$ on the unit circle: $\int_{-\pi}^\pi f(e^{i\theta}) \cos(j\theta)\,d\theta = 0$ for
$0 \le j < s$ and $\int_{-\pi}^\pi f(e^{i\theta}) \sin(j\theta)\,d\theta = 0$ for $1 \le j < s$. -/
def TrigMomentsVanish (f : ℂ → ℝ) (s : ℕ) : Prop :=
  (∀ j < s, ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) * Real.cos (j * θ) = 0) ∧
  (∀ j, 1 ≤ j → j < s → ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) * Real.sin (j * θ) = 0)

theorem trigMomentsVanish_def (f : ℂ → ℝ) (s : ℕ) :
    TrigMomentsVanish f s =
      ((∀ j < s, ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) * Real.cos (j * θ) = 0) ∧
      (∀ j, 1 ≤ j → j < s →
        ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) * Real.sin (j * θ) = 0)) := rfl

@[simp, grind =]
theorem trigMomentsVanish_iff {f : ℂ → ℝ} {s : ℕ} :
    TrigMomentsVanish f s ↔
      (∀ j < s, ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) * Real.cos (j * θ) = 0) ∧
      (∀ j, 1 ≤ j → j < s →
        ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) * Real.sin (j * θ) = 0) := Iff.rfl

/-- Monotonicity of `ChebyshevMomentsVanish` in the moment order $s$. -/
theorem ChebyshevMomentsVanish.mono {f : ℂ → ℝ} {s₁ s₂ : ℕ} (h : ChebyshevMomentsVanish f s₂)
    (hs : s₁ ≤ s₂) : ChebyshevMomentsVanish f s₁ :=
  ⟨fun j hj ↦ h.1 j (lt_of_lt_of_le hj hs), fun j hj1 hj ↦ h.2 j hj1 (lt_of_lt_of_le hj hs)⟩

/-- Monotonicity of `MonomialMomentsVanish` in the moment order $s$. -/
theorem MonomialMomentsVanish.mono {f : ℂ → ℝ} {s₁ s₂ : ℕ} (h : MonomialMomentsVanish f s₂)
    (hs : s₁ ≤ s₂) : MonomialMomentsVanish f s₁ :=
  fun j hj k hk ↦ h j (lt_of_lt_of_le hj hs) k hk

/-- Monotonicity of `TrigMomentsVanish` in the moment order $s$. -/
theorem TrigMomentsVanish.mono {f : ℂ → ℝ} {s₁ s₂ : ℕ} (h : TrigMomentsVanish f s₂)
    (hs : s₁ ≤ s₂) : TrigMomentsVanish f s₁ :=
  ⟨fun j hj ↦ h.1 j (lt_of_lt_of_le hj hs), fun j hj1 hj ↦ h.2 j hj1 (lt_of_lt_of_le hj hs)⟩

/-- Characterization of `MonomialMomentsVanish f s` indexed directly by exponent pairs `(a, b)` of
total degree `a + b < s`. -/
theorem monomialMomentsVanish_iff_add_lt {f : ℂ → ℝ} {s : ℕ} :
    MonomialMomentsVanish f s ↔
      ∀ a b : ℕ, a + b < s →
        ∫ θ in (-Real.pi)..Real.pi,
          f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ a * (circleMap 0 1 θ).im ^ b = 0 := by
  rw [monomialMomentsVanish_iff]
  constructor
  · intro h a b hab
    simpa [Nat.add_sub_cancel_right] using h (a + b) hab b (Nat.le_add_left b a)
  · intro h j hj b hb
    exact h (j - b) b (by omega)

/-- Equivalence between `ChebyshevMomentsVanish f s` and `TrigMomentsVanish f s` via
$\mathrm{Re}(e^{i\theta}) = \cos\theta$, $\mathrm{Im}(e^{i\theta}) = \sin\theta$,
$T_j(\cos\theta) = \cos(j\theta)$, and $\sin\theta\, U_{j-1}(\cos\theta) = \sin(j\theta)$. -/
theorem chebyshevMomentsVanish_iff_trigMomentsVanish {f : ℂ → ℝ} {s : ℕ} :
    ChebyshevMomentsVanish f s ↔ TrigMomentsVanish f s := by
  rw [chebyshevMomentsVanish_iff, trigMomentsVanish_iff]
  have hT : ∀ (j : ℕ) (θ : ℝ),
      f (circleMap 0 1 θ) * (Polynomial.Chebyshev.T ℝ j).eval (circleMap 0 1 θ).re =
        f (circleMap 0 1 θ) * Real.cos (j * θ) := by
    intro j θ
    rw [circleMap_zero_re, one_mul, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
  have hU : ∀ {j : ℕ}, 1 ≤ j → ∀ θ : ℝ,
      f (circleMap 0 1 θ) * (circleMap 0 1 θ).im *
          (Polynomial.Chebyshev.U ℝ (j - 1 : ℕ)).eval (circleMap 0 1 θ).re =
        f (circleMap 0 1 θ) * Real.sin (j * θ) := by
    intro j hj θ
    rw [circleMap_zero_re, circleMap_zero_im, one_mul, one_mul, mul_assoc, mul_comm (Real.sin θ),
      Polynomial.Chebyshev.U_real_cos]
    have hcast : (((j - 1 : ℕ) : ℤ) : ℝ) + 1 = (j : ℝ) := by
      push_cast
      rw [Nat.cast_sub hj]
      ring
    rw [hcast]
  refine and_congr (forall₂_congr fun j _ ↦ ?_)
    (forall₂_congr fun j hj1 ↦ imp_congr_right fun _ ↦ ?_)
  · simp_rw [hT]
  · simp_rw [hU hj1]

private lemma intervalIntegral_finset_sum {ι : Type*} (S : Finset ι) {g : ι → ℝ → ℝ} {a b : ℝ}
    (hg : ∀ i ∈ S, IntervalIntegrable (g i) MeasureTheory.volume a b) :
    ∫ θ in a..b, ∑ i ∈ S, g i θ = ∑ i ∈ S, ∫ θ in a..b, g i θ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hi_int : IntervalIntegrable (g i) MeasureTheory.volume a b :=
      hg i (Finset.mem_insert_self i S)
    have hS_int : ∀ j ∈ S, IntervalIntegrable (g j) MeasureTheory.volume a b :=
      fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun θ ↦ ∑ j ∈ S, g j θ) MeasureTheory.volume a b := by
      convert IntervalIntegrable.sum S hS_int with θ
      simp [Finset.sum_apply]
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hi_int hsum_int, ih hS_int]

private lemma intervalIntegrable_circleMap_mul_continuous {f : ℂ → ℝ}
    (hf : CircleIntegrable f 0 1) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun θ : ℝ ↦ f (circleMap 0 1 θ) * g θ)
      MeasureTheory.volume (-Real.pi) Real.pi :=
  (((periodic_circleMap 0 1).comp f).intervalIntegrable₀ Real.two_pi_pos.ne'
    hf (-Real.pi) Real.pi).mul_continuousOn hg.continuousOn

private lemma circleMap_zero_one_re_sq_add_im_sq (θ : ℝ) :
    (circleMap 0 1 θ).re ^ 2 + (circleMap 0 1 θ).im ^ 2 = 1 := by
  simp [circleMap_zero_re, circleMap_zero_im, Real.cos_sq_add_sin_sq]

private lemma integral_re_pow_eq_zero_of_chebyshevMomentsVanish {f : ℂ → ℝ} {s : ℕ}
    (hf : CircleIntegrable f 0 1) (hcheb : ChebyshevMomentsVanish f s) {m : ℕ} (hm : m < s) :
    ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ m = 0 := by
  have hexp : (fun θ : ℝ ↦ f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ m) =
      fun θ : ℝ ↦
        ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ i ≡ m [MOD 2]),
          ((2 : ℝ) ^ (1 - (m : ℤ)) * (if i = 0 then (1 / 2 : ℝ) else 1) *
            (m.choose ((m - i) / 2) : ℝ)) *
            (f (circleMap 0 1 θ) * (Polynomial.Chebyshev.T ℝ i).eval (circleMap 0 1 θ).re) := by
    ext θ
    rw [X_pow_eq_sum_chebyshevT m (circleMap 0 1 θ).re,
      mul_left_comm (f (circleMap 0 1 θ)), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp, intervalIntegral_finset_sum]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rw [intervalIntegral.integral_const_mul, hcheb.1 i (by omega), mul_zero]
  · intro i _
    have hcont :
        Continuous (fun θ : ℝ ↦ (Polynomial.Chebyshev.T ℝ i).eval (circleMap 0 1 θ).re) := by
      have heq : (fun θ : ℝ ↦ (Polynomial.Chebyshev.T ℝ i).eval (circleMap 0 1 θ).re) =
          fun θ : ℝ ↦ Real.cos ((i : ℝ) * θ) := by
        ext θ; rw [circleMap_zero_re, one_mul, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
      rw [heq]
      exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    exact (intervalIntegrable_circleMap_mul_continuous hf hcont).const_mul _

private lemma integral_im_mul_re_pow_eq_zero_of_chebyshevMomentsVanish {f : ℂ → ℝ} {s : ℕ}
    (hf : CircleIntegrable f 0 1) (hcheb : ChebyshevMomentsVanish f s) {m : ℕ} (hm : m + 1 < s) :
    ∫ θ in (-Real.pi)..Real.pi,
      f (circleMap 0 1 θ) * (circleMap 0 1 θ).im * (circleMap 0 1 θ).re ^ m = 0 := by
  obtain ⟨c, hc⟩ := exists_pow_eq_sum_eval_U m
  have hexp : (fun θ : ℝ ↦
      f (circleMap 0 1 θ) * (circleMap 0 1 θ).im * (circleMap 0 1 θ).re ^ m) =
      fun θ : ℝ ↦
        ∑ κ ∈ Finset.range (m + 1),
          c κ * (f (circleMap 0 1 θ) * (circleMap 0 1 θ).im *
            (Polynomial.Chebyshev.U ℝ κ).eval (circleMap 0 1 θ).re) := by
    ext θ
    rw [hc (circleMap 0 1 θ).re, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    ring
  rw [hexp, intervalIntegral_finset_sum]
  · refine Finset.sum_eq_zero fun κ hκ ↦ ?_
    simp only [Finset.mem_range] at hκ
    have hU := hcheb.2 (κ + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hU
    rw [intervalIntegral.integral_const_mul, hU, mul_zero]
  · intro κ _
    have hcont : Continuous (fun θ : ℝ ↦
        (circleMap 0 1 θ).im * (Polynomial.Chebyshev.U ℝ κ).eval (circleMap 0 1 θ).re) := by
      have heq : (fun θ : ℝ ↦
          (circleMap 0 1 θ).im * (Polynomial.Chebyshev.U ℝ κ).eval (circleMap 0 1 θ).re) =
          fun θ : ℝ ↦ Real.sin ((((κ : ℤ) : ℝ) + 1) * θ) := by
        ext θ
        rw [circleMap_zero_re, circleMap_zero_im, one_mul, one_mul, mul_comm,
          Polynomial.Chebyshev.U_real_cos]
      rw [heq]
      exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    have hint := (intervalIntegrable_circleMap_mul_continuous hf hcont).const_mul (c κ)
    simpa only [mul_assoc] using hint

private lemma intervalIntegrable_const_mul_monomial {f : ℂ → ℝ} (hf : CircleIntegrable f 0 1)
    (c : ℝ) (a b : ℕ) :
    IntervalIntegrable
      (fun θ : ℝ ↦ c * (f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ a * (circleMap 0 1 θ).im ^ b))
      MeasureTheory.volume (-Real.pi) Real.pi := by
  have hcont : Continuous (fun θ : ℝ ↦ (circleMap 0 1 θ).re ^ a * (circleMap 0 1 θ).im ^ b) :=
    ((Complex.continuous_re.comp (continuous_circleMap 0 1)).pow a).mul
      ((Complex.continuous_im.comp (continuous_circleMap 0 1)).pow b)
  simpa only [mul_assoc] using (intervalIntegrable_circleMap_mul_continuous hf hcont).const_mul c

private lemma one_sub_sq_pow_eq_sum (x : ℝ) (ℓ : ℕ) :
    (1 - x ^ 2) ^ ℓ =
      ∑ i ∈ Finset.range (ℓ + 1), ((-1 : ℝ) ^ i * (ℓ.choose i : ℝ)) * x ^ (2 * i) := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, one_pow, mul_one]
  ring

/-- For any circle-integrable function $f : \mathbb{C} \to \mathbb{R}$ on the unit circle,
vanishing of the Chebyshev moments up to order $s$ is equivalent to vanishing of all bivariate
monomial moments $(\mathrm{Re}\, \zeta)^{j - h} (\mathrm{Im}\, \zeta)^h$ of degree $0 \le j < s$. -/
theorem chebyshevMomentsVanish_iff_monomialMomentsVanish {f : ℂ → ℝ}
    (hf : CircleIntegrable f 0 1) (s : ℕ) :
    ChebyshevMomentsVanish f s ↔ MonomialMomentsVanish f s := by
  constructor
  · intro hcheb j hj h hh
    rcases Nat.even_or_odd h with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
    · have hexp : (fun θ : ℝ ↦
          f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ (j - (ℓ + ℓ)) *
            (circleMap 0 1 θ).im ^ (ℓ + ℓ)) =
          fun θ : ℝ ↦
            ∑ i ∈ Finset.range (ℓ + 1),
              ((-1 : ℝ) ^ i * (ℓ.choose i : ℝ)) *
                (f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ (j - (ℓ + ℓ) + 2 * i)) := by
        ext θ
        have hsq : (circleMap 0 1 θ).im ^ 2 = 1 - (circleMap 0 1 θ).re ^ 2 := by
          linear_combination circleMap_zero_one_re_sq_add_im_sq θ
        rw [← two_mul, pow_mul, hsq, one_sub_sq_pow_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_add]; ring
      rw [hexp, intervalIntegral_finset_sum]
      · refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_range] at hi
        rw [intervalIntegral.integral_const_mul,
          integral_re_pow_eq_zero_of_chebyshevMomentsVanish hf hcheb (by omega), mul_zero]
      · intro i _
        simpa using intervalIntegrable_const_mul_monomial hf _ (j - (ℓ + ℓ) + 2 * i) 0
    · have hexp : (fun θ : ℝ ↦
          f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ (j - (2 * ℓ + 1)) *
            (circleMap 0 1 θ).im ^ (2 * ℓ + 1)) =
          fun θ : ℝ ↦
            ∑ i ∈ Finset.range (ℓ + 1),
              ((-1 : ℝ) ^ i * (ℓ.choose i : ℝ)) *
                (f (circleMap 0 1 θ) * (circleMap 0 1 θ).im *
                  (circleMap 0 1 θ).re ^ (j - (2 * ℓ + 1) + 2 * i)) := by
        ext θ
        have hsq : (circleMap 0 1 θ).im ^ 2 = 1 - (circleMap 0 1 θ).re ^ 2 := by
          linear_combination circleMap_zero_one_re_sq_add_im_sq θ
        rw [pow_succ, pow_mul, hsq, mul_comm _ (circleMap 0 1 θ).im, one_sub_sq_pow_eq_sum,
          ← mul_assoc _ (circleMap 0 1 θ).im, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_add]; ring
      rw [hexp, intervalIntegral_finset_sum]
      · refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_range] at hi
        rw [intervalIntegral.integral_const_mul,
          integral_im_mul_re_pow_eq_zero_of_chebyshevMomentsVanish hf hcheb (by omega), mul_zero]
      · intro i _
        have hint := intervalIntegrable_const_mul_monomial hf
          ((-1 : ℝ) ^ i * (ℓ.choose i : ℝ)) (j - (2 * ℓ + 1) + 2 * i) 1
        convert hint using 1; ext θ; ring
  · intro hmono
    refine ⟨fun j hj ↦ ?_, fun j hj1 hj ↦ ?_⟩
    · have hexp : (fun θ : ℝ ↦
          f (circleMap 0 1 θ) * (Polynomial.Chebyshev.T ℝ j).eval (circleMap 0 1 θ).re) =
          fun θ : ℝ ↦
            ∑ h ∈ (Finset.range (j + 1)).filter Even,
              ((-1 : ℝ) ^ (h / 2) * (j.choose h : ℝ)) *
                (f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ (j - h) *
                  (circleMap 0 1 θ).im ^ h) := by
        ext θ
        rw [eval_T_eq_sum_of_sq_add_sq_eq_one (circleMap_zero_one_re_sq_add_im_sq θ) j,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        ring
      rw [hexp, intervalIntegral_finset_sum]
      · refine Finset.sum_eq_zero fun h hh ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hh
        rw [intervalIntegral.integral_const_mul, hmono j hj h (by omega), mul_zero]
      · intro h _
        exact intervalIntegrable_const_mul_monomial hf _ (j - h) h
    · have hexp : (fun θ : ℝ ↦
          f (circleMap 0 1 θ) * (circleMap 0 1 θ).im *
            (Polynomial.Chebyshev.U ℝ (j - 1 : ℕ)).eval (circleMap 0 1 θ).re) =
          fun θ : ℝ ↦
            ∑ h ∈ (Finset.range (j + 1)).filter Odd,
              ((-1 : ℝ) ^ ((h - 1) / 2) * (j.choose h : ℝ)) *
                (f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ (j - h) *
                  (circleMap 0 1 θ).im ^ h) := by
        ext θ
        rw [mul_assoc,
          mul_eval_U_eq_sum_of_sq_add_sq_eq_one (circleMap_zero_one_re_sq_add_im_sq θ) hj1,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        ring
      rw [hexp, intervalIntegral_finset_sum]
      · refine Finset.sum_eq_zero fun h hh ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hh
        rw [intervalIntegral.integral_const_mul, hmono j hj h (by omega), mul_zero]
      · intro h _
        exact intervalIntegrable_const_mul_monomial hf _ (j - h) h

/-- Equivalence between `TrigMomentsVanish f s` and `MonomialMomentsVanish f s` for any
circle-integrable function $f : \mathbb{C} \to \mathbb{R}$. -/
theorem trigMomentsVanish_iff_monomialMomentsVanish {f : ℂ → ℝ}
    (hf : CircleIntegrable f 0 1) (s : ℕ) :
    TrigMomentsVanish f s ↔ MonomialMomentsVanish f s :=
  chebyshevMomentsVanish_iff_trigMomentsVanish.symm.trans
    (chebyshevMomentsVanish_iff_monomialMomentsVanish hf s)

/-- Order $s = 1$ reduction of `MonomialMomentsVanish`: vanishing of the single mean-value moment
$\int_{-\pi}^\pi f(e^{i\theta})\,d\theta = 0$. -/
theorem monomialMomentsVanish_one_iff {f : ℂ → ℝ} :
    MonomialMomentsVanish f 1 ↔ ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) = 0 := by
  rw [monomialMomentsVanish_iff]
  refine ⟨fun h ↦ by simpa using h 0 (by omega) 0 (by omega), fun h0 j hj k hk ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by omega
  simpa using h0

/-- Order $s = 2$ reduction of `MonomialMomentsVanish` ($4$-species case): vanishing of the three
moments against $1$, $\mathrm{Re}\,\zeta$, and $\mathrm{Im}\,\zeta$. -/
theorem monomialMomentsVanish_two_iff {f : ℂ → ℝ} :
    MonomialMomentsVanish f 2 ↔
      (∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) = 0) ∧
      (∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) * (circleMap 0 1 θ).re = 0) ∧
      (∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) * (circleMap 0 1 θ).im = 0) := by
  rw [monomialMomentsVanish_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0 (by omega) 0 (by omega),
    by simpa using h 1 (by omega) 0 (by omega),
    by simpa using h 1 (by omega) 1 (by omega)⟩, ?_⟩
  rintro ⟨h0, h10, h11⟩ j hj k hk
  match j, k with
  | 0, 0 => simpa using h0
  | 1, 0 => simpa using h10
  | 1, 1 => simpa using h11

/-- Order $s = 3$ reduction of `MonomialMomentsVanish` ($6$-species case): for any
circle-integrable $f : \mathbb{C} \to \mathbb{R}$, the six monomial moment conditions for
$0 \le h \le j \le 2$ reduce to the five moments against $1$, $\mathrm{Re}\,\zeta$,
$\mathrm{Im}\,\zeta$, $(\mathrm{Re}\,\zeta)^2$, and $(\mathrm{Re}\,\zeta)(\mathrm{Im}\,\zeta)$
since $(\mathrm{Im}\,\zeta)^2 = 1 - (\mathrm{Re}\,\zeta)^2$ on the unit circle. -/
theorem monomialMomentsVanish_three_iff {f : ℂ → ℝ} (hf : CircleIntegrable f 0 1) :
    MonomialMomentsVanish f 3 ↔
      (∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) = 0) ∧
      (∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) * (circleMap 0 1 θ).re = 0) ∧
      (∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) * (circleMap 0 1 θ).im = 0) ∧
      (∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ 2 = 0) ∧
      (∫ θ in (-Real.pi)..Real.pi,
        f (circleMap 0 1 θ) * (circleMap 0 1 θ).re * (circleMap 0 1 θ).im = 0) := by
  rw [monomialMomentsVanish_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0 (by omega) 0 (by omega),
    by simpa using h 1 (by omega) 0 (by omega), by simpa using h 1 (by omega) 1 (by omega),
    by simpa using h 2 (by omega) 0 (by omega), by simpa using h 2 (by omega) 1 (by omega)⟩, ?_⟩
  rintro ⟨h0, h10, h11, h20, h21⟩ j hj k hk
  match j, k with
  | 0, 0 => simpa using h0
  | 1, 0 => simpa using h10
  | 1, 1 => simpa using h11
  | 2, 0 => simpa using h20
  | 2, 1 => simpa using h21
  | 2, 2 =>
    have heq : (fun θ : ℝ ↦
        f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ 0 * (circleMap 0 1 θ).im ^ 2) =
        fun θ : ℝ ↦ f (circleMap 0 1 θ) - f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ 2 := by
      ext θ
      have hsq : (circleMap 0 1 θ).im ^ 2 = 1 - (circleMap 0 1 θ).re ^ 2 := by
        linear_combination circleMap_zero_one_re_sq_add_im_sq θ
      rw [pow_zero, mul_one, hsq]; ring
    have hint0 : IntervalIntegrable (fun θ : ℝ ↦ f (circleMap 0 1 θ))
        MeasureTheory.volume (-Real.pi) Real.pi := by
      simpa using intervalIntegrable_const_mul_monomial hf 1 0 0
    have hint2 : IntervalIntegrable (fun θ : ℝ ↦ f (circleMap 0 1 θ) * (circleMap 0 1 θ).re ^ 2)
        MeasureTheory.volume (-Real.pi) Real.pi := by
      simpa using intervalIntegrable_const_mul_monomial hf 1 2 0
    rw [show 2 - 2 = 0 by rfl, heq, intervalIntegral.integral_sub hint0 hint2, h0, h20, sub_zero]

/-! ### 4. Intended-Domain 6-Species Boundary Witness and Order Sharpness -/

private lemma integral_cos_nat_mul_eq_zero {m : ℕ} (hm : m ≠ 0) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos (m * θ) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hcomp := intervalIntegral.integral_comp_mul_left Real.cos hmR (a := -Real.pi) (b := Real.pi)
  rw [smul_eq_mul, integral_cos, mul_neg, Real.sin_neg, Real.sin_nat_mul_pi] at hcomp
  simpa using hcomp

private lemma integral_sin_nat_mul_eq_zero (m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin (m * θ) = 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hcomp :=
      intervalIntegral.integral_comp_mul_left Real.sin hmR (a := -Real.pi) (b := Real.pi)
    rw [smul_eq_mul, integral_sin, mul_neg, Real.cos_neg, sub_self] at hcomp
    simpa using hcomp

private lemma intervalIntegrable_half_cos_nat_mul (m : ℕ) :
    IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (m * θ))
      MeasureTheory.volume (-Real.pi) Real.pi :=
  (continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

private lemma intervalIntegrable_half_sin_nat_mul (m : ℕ) :
    IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.sin (m * θ))
      MeasureTheory.volume (-Real.pi) Real.pi :=
  (continuous_const.mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- Concrete non-constant intended-domain witness: the cubic Chebyshev boundary profile
$f(\zeta) = T_3(\mathrm{Re}\,\zeta)$ (which equals $\cos(3\theta)$ on the unit circle, alternating
sign across six nodal arcs) satisfies `ChebyshevMomentsVanish` at order $s = 3$. -/
theorem chebyshevMomentsVanish_eval_T_three :
    ChebyshevMomentsVanish (fun ζ : ℂ ↦ (Polynomial.Chebyshev.T ℝ 3).eval ζ.re) 3 := by
  rw [chebyshevMomentsVanish_iff_trigMomentsVanish, trigMomentsVanish_iff]
  refine ⟨fun j hj ↦ ?_, fun j _ hj ↦ ?_⟩
  · have heq : (fun θ : ℝ ↦
        (Polynomial.Chebyshev.T ℝ 3).eval (circleMap 0 1 θ).re * Real.cos (j * θ)) =
        fun θ : ℝ ↦
          (1 / 2 : ℝ) * Real.cos ((3 + j : ℕ) * θ) +
            (1 / 2 : ℝ) * Real.cos ((3 - j : ℕ) * θ) := by
      ext θ
      rw [circleMap_zero_re, one_mul, Polynomial.Chebyshev.T_real_cos,
        show ((3 : ℤ) : ℝ) = 3 by norm_num]
      have hadd : ((3 + j : ℕ) : ℝ) * θ = 3 * θ + (j : ℝ) * θ := by push_cast; ring
      have hsub : ((3 - j : ℕ) : ℝ) * θ = 3 * θ - (j : ℝ) * θ := by
        rw [Nat.cast_sub (by omega : j ≤ 3)]; ring
      rw [hadd, hsub]
      have hprod := Real.cos_add_cos (3 * θ + (j : ℝ) * θ) (3 * θ - (j : ℝ) * θ)
      have harg1 : (3 * θ + (j : ℝ) * θ + (3 * θ - (j : ℝ) * θ)) / 2 = 3 * θ := by ring
      have harg2 : (3 * θ + (j : ℝ) * θ - (3 * θ - (j : ℝ) * θ)) / 2 = (j : ℝ) * θ := by ring
      rw [harg1, harg2] at hprod
      linarith
    rw [heq, intervalIntegral.integral_add (intervalIntegrable_half_cos_nat_mul _)
      (intervalIntegrable_half_cos_nat_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_nat_mul_eq_zero (by omega), integral_cos_nat_mul_eq_zero (by omega)]
    ring
  · have heq : (fun θ : ℝ ↦
        (Polynomial.Chebyshev.T ℝ 3).eval (circleMap 0 1 θ).re * Real.sin (j * θ)) =
        fun θ : ℝ ↦
          (1 / 2 : ℝ) * Real.sin ((3 + j : ℕ) * θ) -
            (1 / 2 : ℝ) * Real.sin ((3 - j : ℕ) * θ) := by
      ext θ
      rw [circleMap_zero_re, one_mul, Polynomial.Chebyshev.T_real_cos,
        show ((3 : ℤ) : ℝ) = 3 by norm_num]
      have hadd : ((3 + j : ℕ) : ℝ) * θ = (j : ℝ) * θ + 3 * θ := by push_cast; ring
      have hsub : ((3 - j : ℕ) : ℝ) * θ = 3 * θ - (j : ℝ) * θ := by
        rw [Nat.cast_sub (by omega : j ≤ 3)]; ring
      rw [hadd, hsub]
      have hprod := Real.sin_sub_sin ((j : ℝ) * θ + 3 * θ) (3 * θ - (j : ℝ) * θ)
      have harg1 : ((j : ℝ) * θ + 3 * θ + (3 * θ - (j : ℝ) * θ)) / 2 = 3 * θ := by ring
      have harg2 : ((j : ℝ) * θ + 3 * θ - (3 * θ - (j : ℝ) * θ)) / 2 = (j : ℝ) * θ := by ring
      rw [harg1, harg2] at hprod
      linarith
    rw [heq, intervalIntegral.integral_sub (intervalIntegrable_half_sin_nat_mul _)
      (intervalIntegrable_half_sin_nat_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_nat_mul_eq_zero, integral_sin_nat_mul_eq_zero]
    ring

/-- Order-sharpness witness: the cubic Chebyshev profile $f(\zeta) = T_3(\mathrm{Re}\,\zeta)$ does
not satisfy `ChebyshevMomentsVanish` at order $s = 4$, since its $j = 3$ moment equals
$\pi \ne 0$. -/
theorem not_chebyshevMomentsVanish_eval_T_three_four :
    ¬ ChebyshevMomentsVanish (fun ζ : ℂ ↦ (Polynomial.Chebyshev.T ℝ 3).eval ζ.re) 4 := by
  intro h
  have h3 := (chebyshevMomentsVanish_iff_trigMomentsVanish.mp h).1 3 (by omega)
  have heq : (fun θ : ℝ ↦
      (Polynomial.Chebyshev.T ℝ 3).eval (circleMap 0 1 θ).re * Real.cos ((3 : ℕ) * θ)) =
      fun θ : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos ((6 : ℕ) * θ) := by
    ext θ
    rw [circleMap_zero_re, one_mul, Polynomial.Chebyshev.T_real_cos]
    simp only [Int.cast_ofNat, Nat.cast_ofNat]
    have h6 : (6 : ℝ) * θ = 2 * (3 * θ) := by ring
    rw [h6, Real.cos_two_mul]
    ring
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegrable_half_cos_nat_mul 6), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_cos_nat_mul_eq_zero (by omega),
    smul_eq_mul, mul_zero, add_zero] at h3
  linarith [Real.pi_pos]

end CircleMoments

end SegregatedSystem
