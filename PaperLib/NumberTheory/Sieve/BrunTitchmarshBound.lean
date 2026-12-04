/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ProgressionSieve.Defs
public import PaperLib.NumberTheory.Sieve.ProgressionSieve.MultiplicativeSumG
public import PaperLib.NumberTheory.Sieve.ProgressionSieve.WeightedArithmeticSieve
public import PaperLib.NumberTheory.Sieve.ProgressionSieve.DenominatorAsymptotic
public import PaperLib.NumberTheory.Sieve.ProgressionSieve.ProgressionWheel
public import PaperLib.NumberTheory.Sieve.SelbergDiagonalQuadratic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# The Weighted Arithmetic Large Sieve and Montgomery–Vaughan's Brun–Titchmarsh Theorem

This module synthesizes the analytic, multiplicative, summation-by-parts, and wheel-sieve
components to establish Montgomery and Vaughan's weighted arithmetic large sieve and their
constant-free Brun–Titchmarsh theorem on primes in arithmetic progressions (Montgomery and Vaughan
1973, *Mathematika* 20, 119–134, Corollary 1 and Theorem 2, and Friedlander and Iwaniec 2010,
*Opera de Cribro*, Ch. 7):

1. **Unconditional Montgomery–Vaughan weighted arithmetic large sieve (MV Corollary 1)**:
   Combining per-modulus Diophantine Farey spacing on `fareyPairs q Z` with the weighted cosecant
   additive large sieve (`weighted_additive_large_sieve_mv`) and Montgomery's squarefree local DFT
   variance bound (`weighted_arithmetic_sieve_quad_le` and
   `weighted_arithmetic_large_sieve_card_le`) yields
   `montgomeryVaughan_weighted_arithmetic_sieve` unconditionally for all `q : ℕ`, `2 ≤ Z`, `M : ℤ`,
   `N : ℕ`, and locally sifted `A ⊆ Finset.Ioc M (M + N)`. We prove the structural comparison
   `montgomeryVaughan_vs_unweighted_sieve_denom` and strict improvement
   `montgomeryVaughan_strict_gt_unweighted_sieve_denom` over uniform `(N + (3 / 2) Z ^ 2)⁻¹`
   weighting, eliminate the `+ Z ^ 2` remainder from coprime interval sifting and compare strictly
   against Selberg's $\Lambda^2$ quadratic form (`montgomeryVaughan_coprime_interval_sieve_le` and
   `montgomeryVaughan_primorial_sieve_strict_lt_selberg`), and deduce the unconditional sifted
   progression bound `montgomeryVaughan_primeCountInterval_sieve_le` together with its
   modulus-factored form `montgomeryVaughan_primeCountInterval_totient_scaled_le`.
2. **Unconditional constant-free Brun–Titchmarsh theorem (MV Theorem 2)**:
   Coupling `montgomeryVaughan_primeCountInterval_sieve_le` at the optimal truncation
   `Z = (⌊√(2 (y / q) / 3)⌋₊ : ℝ)` with `totient_div_mul_totientSumG_one_le`,
   `log_add_985_le_totientSumG_one`, and `large_u_brunTitchmarsh_from_totientSumG` across
   `2500 ≤ y / q`, and joining seamlessly with `primeCountInterval_lt_brunTitchmarsh_le_3000`
   across `1 < y / q ≤ 3000`, establishes `brunTitchmarsh_strict_bound`,
   `brunTitchmarsh_diff_strict_bound`, `brunTitchmarsh_bound`, `brunTitchmarsh_initial_bound`
   (`x = 0`), and `brunTitchmarsh_zmod_bound` for **all** `1 ≤ q`, **all** residue classes `a`,
   **all** `0 ≤ x`, and **all** `(q : ℝ) < y`.
3. **Classical specializations and aggregate consequences**:
   Short-interval Chebyshev prime bounds (`chebyshevShortInterval_prime_bound` and
   `chebyshevShortInterval_initial_prime_bound` at `q = 1`), explicit prime-power and prime-modulus
   formulas (`brunTitchmarsh_prime_pow` and `brunTitchmarsh_prime_modulus`), exact `φ(q)`-cancelled
   aggregate bounds summed over all coprime residue classes (`brunTitchmarsh_sum_coprime_residues`),
   and dyadic progression intervals `(x, 2x]` (`brunTitchmarsh_dyadic_interval`).
4. **Sharpness counterexamples**:
   Unconditional refutation of replacing the constant `2` by any `C ≤ (3 / 2) * Real.log 2`—in
   particular the asymptotic Dirichlet constant `C = 1`—at `(q, a, x, y) = (1, 0, 1, 4)`
   (`brunTitchmarsh_constant_one_fails`), and sharpness of the regime threshold `y > q` across both
   infinite odd-prime counterexample families (`brunTitchmarsh_threshold_odd_prime_families`) and
   concrete boundary witnesses at `y = q` and `0 < y < q`
   (`brunTitchmarsh_threshold_y_gt_q_sharp`).

## Main declarations

All declarations below live in the namespace `PaperLib.NumberTheory.Sieve.ProgressionSieve`.

* `montgomeryVaughan_farey_additive_large_sieve`,
  `montgomeryVaughan_fiberwise_additive_large_sieve`,
  `montgomeryVaughan_weighted_arithmetic_sieve`,
  `montgomeryVaughan_sieve_denom_one_two_sub_unweighted`,
  `montgomeryVaughan_strict_gt_unweighted_sieve_denom`,
  `montgomeryVaughan_vs_unweighted_sieve_denom`,
  `montgomeryVaughan_unweighted_arithmetic_sieve_bound`,
  `montgomeryVaughan_coprime_interval_sieve_le`,
  `montgomeryVaughan_primorial_sieve_strict_lt_selberg`,
  `montgomeryVaughan_primeCountInterval_sieve_le`,
  `montgomeryVaughan_mvSieveDenom_totient_scaling`,
  `montgomeryVaughan_primeCountInterval_totient_scaled_le`.
* `brunTitchmarsh_asymptotic_sieve_bound`,
  `brunTitchmarsh_strict_bound`,
  `brunTitchmarsh_primeCountInterval_cast_eq`,
  `brunTitchmarsh_diff_strict_bound`,
  `brunTitchmarsh_bound`,
  `brunTitchmarsh_primeCountProg_of_lt_two`,
  `brunTitchmarsh_initial_bound`,
  `brunTitchmarsh_primeCountZMod_eq_val`,
  `brunTitchmarsh_zmod_bound`.
* `chebyshevShortInterval_primeCountProg_one_eq`,
  `chebyshevShortInterval_prime_bound`,
  `chebyshevShortInterval_initial_prime_bound`,
  `brunTitchmarsh_prime_pow`,
  `brunTitchmarsh_prime_modulus`,
  `brunTitchmarsh_sum_coprime_residues_eq_card`,
  `brunTitchmarsh_sum_coprime_residues`,
  `brunTitchmarsh_dyadic_interval`.
* `brunTitchmarsh_constant_one_fails`,
  `brunTitchmarsh_threshold_odd_prime_families`,
  `brunTitchmarsh_threshold_y_gt_q_sharp`.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

attribute [local simp] mem_fareyPairs_iff

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

/-! ### Internal Definitional Projections and Arithmetic Helpers (`btb_*`) -/

private lemma btb_mvSieveDenom_eq (q : ℕ) (N Z : ℝ) :
    mvSieveDenom q N Z =
      ∑ d ∈ coprimeSqfreeSupport q Z,
        ((Nat.totient d : ℝ) * (N + (3 / 2 : ℝ) * (d : ℝ) * Z))⁻¹ :=
  rfl

private lemma btb_primeCountProg_eq (q a : ℕ) (x : ℝ) :
    primeCountProg q a x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card :=
  rfl

private lemma btb_primeCountInterval_eq (q a : ℕ) (x y : ℝ) :
    primeCountInterval q a x y = primeCountProg q a (x + y) - primeCountProg q a x :=
  rfl

private lemma btb_primeCountZMod_eq (q : ℕ) (a : ZMod q) (x : ℝ) :
    primeCountZMod q a x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = a)).card :=
  rfl

private lemma btb_siftedWeightSum_eq (S : Finset ℕ) (a : ℕ → ℝ) (P : ℕ) :
    siftedWeightSum S a P = ∑ n ∈ S.filter (fun n ↦ Nat.Coprime n P), a n :=
  rfl

private lemma btb_isLocallySifted_iff (A : Finset ℤ) (q : ℕ) (Z : ℝ) :
    IsLocallySifted A q Z ↔
      ∀ ⦃p : ℕ⦄, p.Prime → (p : ℝ) ≤ Z → Nat.Coprime p q →
        ∃ r : ZMod p, ∀ n ∈ A, (n : ZMod p) ≠ r :=
  Iff.rfl

/-! ### 1. Unconditional Montgomery–Vaughan Weighted Arithmetic Large Sieve (MV Corollary 1) -/

/-- **Unconditional Per-Modulus Farey Additive Large Sieve** (Montgomery & Vaughan 1973, Theorem 1
specialized to reduced Farey fractions): for any modulus `q : ℕ`, truncation `2 ≤ Z`, interval
`Ioc M (M + N)`, and coefficients `c : ℤ → ℂ`, summing `‖S_c(M, N; b / d)‖²` with per-modulus
weights `(N + (3 / 2) * d * Z)⁻¹` over `(d, b) ∈ fareyPairs q Z` never exceeds `∑ ‖c_n‖²`. -/
theorem montgomeryVaughan_farey_additive_large_sieve
    (q : ℕ) {Z : ℝ} (hZ : 2 ≤ Z) (M : ℤ) (N : ℕ) (c : ℤ → ℂ) :
    ∑ x ∈ fareyPairs q Z,
        ((N : ℝ) + (3 / 2 : ℝ) * ((x.1 : ℝ) * Z))⁻¹ *
          ‖sieveTrigPoly c M N ((x.2 : ℝ) / (x.1 : ℝ))‖ ^ 2 ≤
      ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖c n‖ ^ 2 := by
  have hraw := fareyPairs_weighted_additive_large_sieve q hZ M N c
  refine le_trans (le_of_eq ?_) hraw
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [fareyPerModulusSpacing_apply, inv_inv, fareyPointFreq_apply]

/-- **Fiberwise Squarefree-Modulus Additive Large Sieve**: expanding `fareyPairs q Z` by squarefree
modulus `d ∈ coprimeSqfreeSupport q Z` and reduced residue `0 ≤ b < d` (`gcd(b, d) = 1`) bounds the
`(N + (3 / 2) * d * Z)⁻¹`-weighted exponential-sum variance directly by `∑ ‖c_n‖²`. -/
theorem montgomeryVaughan_fiberwise_additive_large_sieve
    (q : ℕ) {Z : ℝ} (hZ : 2 ≤ Z) (M : ℤ) (N : ℕ) (c : ℤ → ℂ) :
    ∑ d ∈ coprimeSqfreeSupport q Z,
        ((N : ℝ) + (3 / 2 : ℝ) * (d : ℝ) * Z)⁻¹ *
          (∑ b ∈ (Finset.range d).filter (fun b ↦ Nat.Coprime b d),
            ‖sieveTrigPoly c M N ((b : ℝ) / (d : ℝ))‖ ^ 2) ≤
      ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖c n‖ ^ 2 := by
  have hfarey := montgomeryVaughan_farey_additive_large_sieve q hZ M N c
  rw [sum_fareyPairs] at hfarey
  refine le_trans (le_of_eq ?_) hfarey
  refine Finset.sum_congr rfl (fun d _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  ring_nf

/-- **Montgomery–Vaughan Weighted Arithmetic Large Sieve** (Montgomery & Vaughan 1973, Corollary 1):
unconditionally, for every `q : ℕ`, every `Z ≥ 2`, every integer interval `Ioc M (M + N)`, and every
subset `A ⊆ Finset.Ioc M (M + N)` satisfying `IsLocallySifted A q Z`,
`mvSieveDenom q N Z * (#A)² ≤ #A` and `#A ≤ (mvSieveDenom q N Z)⁻¹`. -/
theorem montgomeryVaughan_weighted_arithmetic_sieve
    (q : ℕ) {Z : ℝ} (hZ : 2 ≤ Z) (M : ℤ) (N : ℕ)
    {A : Finset ℤ} (hA_sub : A ⊆ Finset.Ioc M (M + (N : ℤ)))
    (hA_sift : IsLocallySifted A q Z) :
    mvSieveDenom q (N : ℝ) Z * ((A.card : ℝ) ^ 2) ≤ (A.card : ℝ) ∧
      (A.card : ℝ) ≤ (mvSieveDenom q (N : ℝ) Z)⁻¹ :=
  ⟨weighted_arithmetic_sieve_quad_le hZ hA_sub hA_sift,
    weighted_arithmetic_large_sieve_card_le hZ hA_sub hA_sift⟩

/-- **Structural Comparison Against the Unweighted Large-Sieve Denominator** (Montgomery & Vaughan
1973, §1 and §4): for `0 < N` and `2 ≤ Z`, replacing each per-modulus factor `N + (3 / 2) * d * Z`
by the uniform worst-case bound `N + (3 / 2) * Z ^ 2` shows that `mvSieveDenom q N Z` dominates
`totientSumG q Z / (N + (3 / 2) * Z ^ 2)`, so `(mvSieveDenom q N Z)⁻¹` is always at least as sharp
as the classical unweighted bound `(N + (3 / 2) * Z ^ 2) / totientSumG q Z`. -/
theorem montgomeryVaughan_vs_unweighted_sieve_denom
    (q : ℕ) {N Z : ℝ} (hN : 0 < N) (hZ : 2 ≤ Z) :
    totientSumG q Z / (N + (3 / 2 : ℝ) * Z ^ 2) ≤ mvSieveDenom q N Z ∧
      (mvSieveDenom q N Z)⁻¹ ≤ (N + (3 / 2 : ℝ) * Z ^ 2) / totientSumG q Z := by
  have hZ_nn : 0 ≤ Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hden_unw_pos : 0 < N + (3 / 2 : ℝ) * Z ^ 2 := by positivity
  have hG_ge_one : 1 ≤ totientSumG q Z := one_le_totientSumG q hZ1
  have hG_pos : 0 < totientSumG q Z := lt_of_lt_of_le zero_lt_one hG_ge_one
  have hlhs_eq :
      totientSumG q Z / (N + (3 / 2 : ℝ) * Z ^ 2) =
        ∑ d ∈ coprimeSqfreeSupport q Z,
          ((Nat.totient d : ℝ) * (N + (3 / 2 : ℝ) * Z ^ 2))⁻¹ := by
    rw [totientSumG_eq_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d _ ↦ ?_)
    rw [← mul_inv]
  have hdom : totientSumG q Z / (N + (3 / 2 : ℝ) * Z ^ 2) ≤ mvSieveDenom q N Z := by
    rw [hlhs_eq, btb_mvSieveDenom_eq]
    refine Finset.sum_le_sum (fun d hd ↦ ?_)
    rw [mem_coprimeSqfreeSupport_iff] at hd
    have hd_le_Z : (d : ℝ) ≤ Z :=
      (Nat.cast_le.mpr hd.1.2).trans (Nat.floor_le hZ_nn)
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd.1.1))
    have hden_d_pos : 0 < N + (3 / 2 : ℝ) * (d : ℝ) * Z := by positivity
    have hdZ_le : (d : ℝ) * Z ≤ Z ^ 2 := by nlinarith
    exact inv_anti₀ (mul_pos hphi_pos hden_d_pos)
      (mul_le_mul_of_nonneg_left (by linarith) hphi_pos.le)
  refine ⟨hdom, ?_⟩
  have hquot_pos : 0 < totientSumG q Z / (N + (3 / 2 : ℝ) * Z ^ 2) :=
    div_pos hG_pos hden_unw_pos
  have hinv := inv_anti₀ hquot_pos hdom
  rwa [inv_div] at hinv

/-- **Strict Dominance of Per-Modulus Weighting Over Uniform Weighting**: for every `q : ℕ`,
`0 < N`, and `2 ≤ Z`, the `d = 1` summand satisfies `1 < Z`, so `mvSieveDenom q N Z` strictly
exceeds `totientSumG q Z / (N + (3 / 2) * Z ^ 2)` (with strict reciprocal improvement as well);
in particular at `q = 1, Z = 2`, `mvSieveDenom 1 N 2 - totientSumG 1 2 / (N + 6) =
3 / ((N + 3) * (N + 6)) > 0`. -/
theorem montgomeryVaughan_strict_gt_unweighted_sieve_denom
    (q : ℕ) {N Z : ℝ} (hN : 0 < N) (hZ : 2 ≤ Z) :
    totientSumG q Z / (N + (3 / 2 : ℝ) * Z ^ 2) < mvSieveDenom q N Z ∧
      (mvSieveDenom q N Z)⁻¹ < (N + (3 / 2 : ℝ) * Z ^ 2) / totientSumG q Z ∧
      mvSieveDenom 1 N 2 - totientSumG 1 2 / (N + (3 / 2 : ℝ) * (2 : ℝ) ^ 2) =
        3 / ((N + 3) * (N + 6)) := by
  have hZ_nn : 0 ≤ Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hden_unw_pos : 0 < N + (3 / 2 : ℝ) * Z ^ 2 := by positivity
  have hG_pos : 0 < totientSumG q Z :=
    lt_of_lt_of_le zero_lt_one (one_le_totientSumG q hZ1)
  have hlhs_eq :
      totientSumG q Z / (N + (3 / 2 : ℝ) * Z ^ 2) =
        ∑ d ∈ coprimeSqfreeSupport q Z,
          ((Nat.totient d : ℝ) * (N + (3 / 2 : ℝ) * Z ^ 2))⁻¹ := by
    rw [totientSumG_eq_sum, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ (mul_inv _ _).symm)
  have hstrict : totientSumG q Z / (N + (3 / 2 : ℝ) * Z ^ 2) < mvSieveDenom q N Z := by
    rw [hlhs_eq, btb_mvSieveDenom_eq]
    refine Finset.sum_lt_sum (fun d hd ↦ ?_) ?_
    · rw [mem_coprimeSqfreeSupport_iff] at hd
      have hd_le_Z : (d : ℝ) ≤ Z :=
        (Nat.cast_le.mpr hd.1.2).trans (Nat.floor_le hZ_nn)
      have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd.1.1))
      have hden_d_pos : 0 < N + (3 / 2 : ℝ) * (d : ℝ) * Z := by positivity
      have hdZ_le : (d : ℝ) * Z ≤ Z ^ 2 := by nlinarith
      exact inv_anti₀ (mul_pos hphi_pos hden_d_pos)
        (mul_le_mul_of_nonneg_left (by linarith) hphi_pos.le)
    · refine ⟨1, one_mem_coprimeSqfreeSupport q hZ1, ?_⟩
      rw [Nat.totient_one, Nat.cast_one, one_mul, one_mul, mul_one]
      have hden1_pos : 0 < N + (3 / 2 : ℝ) * Z := by linarith
      have hlt_sq : N + (3 / 2 : ℝ) * Z < N + (3 / 2 : ℝ) * Z ^ 2 := by nlinarith
      exact inv_strictAnti₀ hden1_pos hlt_sq
  have hinv_strict : (mvSieveDenom q N Z)⁻¹ < (N + (3 / 2 : ℝ) * Z ^ 2) / totientSumG q Z := by
    have hquot_pos : 0 < totientSumG q Z / (N + (3 / 2 : ℝ) * Z ^ 2) :=
      div_pos hG_pos hden_unw_pos
    have hinv := inv_strictAnti₀ hquot_pos hstrict
    rwa [inv_div] at hinv
  refine ⟨hstrict, hinv_strict, ?_⟩
  have hsupp12 : coprimeSqfreeSupport 1 2 = {1, 2} := by
    ext d
    rw [mem_coprimeSqfreeSupport_iff, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hd1, hd2⟩, _, _⟩ ↦ by omega, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, by omega⟩, squarefree_one, Nat.coprime_one_left 1⟩
    · exact ⟨⟨by omega, le_rfl⟩, Nat.prime_two.squarefree, Nat.coprime_one_right 2⟩
  have hmv12 : mvSieveDenom 1 N 2 = (N + 3)⁻¹ + (N + 6)⁻¹ := by
    rw [btb_mvSieveDenom_eq, hsupp12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Nat.totient_one, Nat.totient_prime Nat.prime_two]
    push_cast
    ring_nf
  have hN3_ne : N + 3 ≠ 0 := by linarith
  have hN6_ne : N + 6 ≠ 0 := by linarith
  rw [hmv12, totientSumG_one_two]
  rw [show N + (3 / 2 : ℝ) * (2 : ℝ) ^ 2 = N + 6 by ring]
  field_simp [hN3_ne, hN6_ne]
  ring

/-- **Classical Unweighted Arithmetic Large Sieve Corollary** (Montgomery 1968): for `1 ≤ N`,
`2 ≤ Z`, and locally sifted `A ⊆ Finset.Ioc M (M + N)`, combining
`montgomeryVaughan_weighted_arithmetic_sieve` with `montgomeryVaughan_vs_unweighted_sieve_denom`
recovers `#A ≤ ((N : ℝ) + (3 / 2) * Z ^ 2) / totientSumG q Z`. -/
theorem montgomeryVaughan_unweighted_arithmetic_sieve_bound
    (q : ℕ) {Z : ℝ} (hZ : 2 ≤ Z) (M : ℤ) {N : ℕ} (hN : 1 ≤ N)
    {A : Finset ℤ} (hA_sub : A ⊆ Finset.Ioc M (M + (N : ℤ)))
    (hA_sift : IsLocallySifted A q Z) :
    (A.card : ℝ) ≤ ((N : ℝ) + (3 / 2 : ℝ) * Z ^ 2) / totientSumG q Z := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmv := (montgomeryVaughan_weighted_arithmetic_sieve q hZ M N hA_sub hA_sift).2
  have hcmp := (montgomeryVaughan_vs_unweighted_sieve_denom q hN_pos hZ).2
  exact hmv.trans hcmp

/-- **Remainder-Free Coprime Interval Sifting Bound** (bridging `SiftedUpperBound` and
`montgomeryVaughan_weighted_arithmetic_sieve`): for `2 ≤ Z` and any sifting modulus `P : ℕ`
divisible by all primes `p ≤ Z`, the unit-weighted sifted count
`siftedWeightSum (Ioc M (M + N)) 1 P` satisfies `≤ (mvSieveDenom 1 N Z)⁻¹` directly, eliminating
the additive `+ Z ^ 2` level-distribution remainder term of `siftedWeightSum_Ioc_le_add_sq`. -/
theorem montgomeryVaughan_coprime_interval_sieve_le
    {P : ℕ} (M N : ℕ) {Z : ℝ} (hZ : 2 ≤ Z)
    (hP : ∀ ⦃p : ℕ⦄, p.Prime → (p : ℝ) ≤ Z → p ∣ P) :
    siftedWeightSum (Finset.Ioc M (M + N)) (fun _ ↦ (1 : ℝ)) P ≤
      (mvSieveDenom 1 (N : ℝ) Z)⁻¹ := by
  set F : Finset ℕ := (Finset.Ioc M (M + N)).filter (fun n ↦ Nat.Coprime n P)
  set A : Finset ℤ := F.image (fun n : ℕ ↦ (n : ℤ))
  have hA_sub : A ⊆ Finset.Ioc (M : ℤ) ((M : ℤ) + (N : ℤ)) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    rw [Finset.mem_Ioc]
    exact ⟨by exact_mod_cast hn.1.1, by exact_mod_cast hn.1.2⟩
  have hA_sift : IsLocallySifted A 1 Z := by
    rw [btb_isLocallySifted_iff]
    intro p hp hpZ _
    refine ⟨0, fun x hx hx0 ↦ ?_⟩
    rw [Finset.mem_image] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    rw [Finset.mem_filter] at hn
    rw [Int.cast_natCast] at hx0
    have hp_dvd_n : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp hx0
    have hp_dvd_P : p ∣ P := hP hp hpZ
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hp_dvd_n hp_dvd_P hn.2
  have hcard_eq : A.card = F.card :=
    Finset.card_image_of_injective F Nat.cast_injective
  have hsift_eq :
      siftedWeightSum (Finset.Ioc M (M + N)) (fun _ ↦ (1 : ℝ)) P = (A.card : ℝ) := by
    rw [btb_siftedWeightSum_eq, Finset.sum_const, nsmul_one, ← hcard_eq]
  rw [hsift_eq]
  exact (montgomeryVaughan_weighted_arithmetic_sieve 1 hZ (M : ℤ) N hA_sub hA_sift).2

/-- **Primorial Comparison Against Selberg's $\Lambda^2$ Quadratic Form**: on the concrete
primorial `P = ∏_{p ≤ Z, p prime} p` (`2 ≤ Z`, `1 ≤ N`), `siftedWeightSum (Ioc M (M + N)) 1 P` is
bounded above by `(mvSieveDenom 1 N Z)⁻¹`, which is strictly smaller than
`((N : ℝ) + (3 / 2) * Z ^ 2) * selbergQuadForm P (reciprocalSieveDensity P) Z lam` for every
normalized Selberg weight `lam : ℕ → ℝ` satisfying `lam 1 = 1`. -/
theorem montgomeryVaughan_primorial_sieve_strict_lt_selberg
    (M : ℕ) {N : ℕ} (hN : 1 ≤ N) {Z : ℝ} (hZ : 2 ≤ Z) {lam : ℕ → ℝ} (hlam : lam 1 = 1) :
    let P := ∏ p ∈ (Finset.Icc 1 ⌊Z⌋₊).filter (fun p ↦ p.Prime ∧ Nat.Coprime p 1), p
    siftedWeightSum (Finset.Ioc M (M + N)) (fun _ ↦ (1 : ℝ)) P ≤ (mvSieveDenom 1 (N : ℝ) Z)⁻¹ ∧
      (mvSieveDenom 1 (N : ℝ) Z)⁻¹ <
        ((N : ℝ) + (3 / 2 : ℝ) * Z ^ 2) *
          selbergQuadForm P (reciprocalSieveDensity P) Z lam := by
  intro P
  have hP_dvd : ∀ ⦃p : ℕ⦄, p.Prime → (p : ℝ) ≤ Z → p ∣ P := by
    intro p hp hpZ
    refine Finset.dvd_prod_of_mem _ ?_
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_floor hpZ⟩, hp, Nat.coprime_one_right p⟩
  refine ⟨montgomeryVaughan_coprime_interval_sieve_le M N hZ hP_dvd, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstrict := (montgomeryVaughan_strict_gt_unweighted_sieve_denom 1 hN_pos hZ).2.1
  have hG_eq : selbergSumG P (reciprocalSieveDensity P) Z = totientSumG 1 Z :=
    selbergSumG_coprimePrimorial_eq_totientSumG 1 Z
  have hmin := (selbergMinimization_affine_constraint P (reciprocalSieveDensity P)
    (by linarith : 1 ≤ Z) 1 hlam).2.1
  rw [one_pow, hG_eq] at hmin
  have hfac_pos : 0 < (N : ℝ) + (3 / 2 : ℝ) * Z ^ 2 := by positivity
  calc (mvSieveDenom 1 (N : ℝ) Z)⁻¹
      < ((N : ℝ) + (3 / 2 : ℝ) * Z ^ 2) / totientSumG 1 Z := hstrict
    _ = ((N : ℝ) + (3 / 2 : ℝ) * Z ^ 2) * (1 / totientSumG 1 Z) := by ring
    _ ≤ ((N : ℝ) + (3 / 2 : ℝ) * Z ^ 2) *
          selbergQuadForm P (reciprocalSieveDensity P) Z lam :=
        mul_le_mul_of_nonneg_left hmin hfac_pos.le

/-- **Unconditional Sifted Progression Prime Bound** (Montgomery & Vaughan 1973, §4): for every
modulus `1 ≤ q`, residue class `a : ℕ`, `0 ≤ x`, `0 ≤ y`, and truncation parameter `2 ≤ Z`,
`(primeCountInterval q a x y : ℝ) ≤ Z / 2 + 1 + (mvSieveDenom q (⌊y / q⌋₊ + 1) Z)⁻¹`. -/
theorem montgomeryVaughan_primeCountInterval_sieve_le
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {x y Z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hZ : 2 ≤ Z) :
    (primeCountInterval q a x y : ℝ) ≤
      Z / 2 + 1 + (mvSieveDenom q ((⌊y / (q : ℝ)⌋₊ + 1 : ℕ) : ℝ) Z)⁻¹ :=
  primeCountInterval_le_half_Z_add_inv_mvSieveDenom hq a hx hy hZ

/-- **Unconditional Totient Scaling for `mvSieveDenom`** (combining Montgomery–Vaughan Lemma 4 in
`MultiplicativeSumG` with Abel transfer in `DenominatorAsymptotic`): for all `1 ≤ q`, `0 < N`, and
`1 ≤ Z`, `((φ(q) : ℝ) / q) * mvSieveDenom 1 N Z ≤ mvSieveDenom q N Z` and reciprocally
`(mvSieveDenom q N Z)⁻¹ ≤ ((q : ℝ) / φ(q)) * (mvSieveDenom 1 N Z)⁻¹`. -/
theorem montgomeryVaughan_mvSieveDenom_totient_scaling
    {q : ℕ} (hq : 1 ≤ q) {N Z : ℝ} (hN : 0 < N) (hZ : 1 ≤ Z) :
    ((Nat.totient q : ℝ) / (q : ℝ)) * mvSieveDenom 1 N Z ≤ mvSieveDenom q N Z ∧
      (mvSieveDenom q N Z)⁻¹ ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * (mvSieveDenom 1 N Z)⁻¹ := by
  have hscale_denom :
      ((Nat.totient q : ℝ) / (q : ℝ)) * mvSieveDenom 1 N Z ≤ mvSieveDenom q N Z :=
    totient_div_mul_mvSieveDenom_one_le hN hZ
  refine ⟨hscale_denom, ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hD1_pos : 0 < mvSieveDenom 1 N Z := mvSieveDenom_pos 1 hN hZ
  have hlhs_pos : 0 < ((Nat.totient q : ℝ) / (q : ℝ)) * mvSieveDenom 1 N Z :=
    mul_pos (div_pos hphi_pos hq_pos) hD1_pos
  have hinv := inv_anti₀ hlhs_pos hscale_denom
  have hrew :
      (((Nat.totient q : ℝ) / (q : ℝ)) * mvSieveDenom 1 N Z)⁻¹ =
        ((q : ℝ) / (Nat.totient q : ℝ)) * (mvSieveDenom 1 N Z)⁻¹ := by
    rw [mul_inv, inv_div]
  rwa [hrew] at hinv

/-- **Modulus-Factored Sifted Progression Prime Bound**: for `1 ≤ q`, `a : ℕ`, `0 ≤ x`, `0 ≤ y`,
and `2 ≤ Z`, combining `montgomeryVaughan_primeCountInterval_sieve_le` with
`montgomeryVaughan_mvSieveDenom_totient_scaling` isolates the `q = 1` denominator `mvSieveDenom 1`.
-/
theorem montgomeryVaughan_primeCountInterval_totient_scaled_le
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {x y Z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hZ : 2 ≤ Z) :
    (primeCountInterval q a x y : ℝ) ≤
      Z / 2 + 1 +
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          (mvSieveDenom 1 ((⌊y / (q : ℝ)⌋₊ + 1 : ℕ) : ℝ) Z)⁻¹ := by
  have hsieve := montgomeryVaughan_primeCountInterval_sieve_le hq a hx hy hZ
  have hN_pos : (0 : ℝ) < ((⌊y / (q : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have hscale :=
    (montgomeryVaughan_mvSieveDenom_totient_scaling hq hN_pos (by linarith : 1 ≤ Z)).2
  linarith

/-! ### 2. Unconditional Constant-Free Montgomery–Vaughan Brun–Titchmarsh Theorem (MV Theorem 2) -/

/-- **Asymptotic-Regime Unconditional Brun–Titchmarsh Theorem** (`2500 ≤ y / q`): for every
modulus `1 ≤ q`, residue class `a : ℕ`, `0 ≤ x`, and `y` satisfying `2500 ≤ y / (q : ℝ)`, choosing
the optimal sifting scale `Z = (⌊√(2 (y / q) / 3)⌋₊ : ℝ) ≥ 40 ≥ 2` yields the strict constant-free
bound `(primeCountInterval q a x y : ℝ) < 2 * y / (φ(q) * Real.log (y / q))`. -/
theorem brunTitchmarsh_asymptotic_sieve_bound
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hu : 2500 ≤ y / (q : ℝ)) :
    (primeCountInterval q a x y : ℝ) <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hy_pos : 0 < y := by
    have hu_pos : 0 < y / (q : ℝ) := by linarith
    exact (div_pos_iff_of_pos_right hq_pos).mp hu_pos
  set Z : ℝ := (⌊Real.sqrt (2 * (y / (q : ℝ)) / 3)⌋₊ : ℝ)
  have hs_ge40 : (40 : ℝ) ≤ Real.sqrt (2 * (y / (q : ℝ)) / 3) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hZ_ge40 : (40 : ℝ) ≤ Z := by
    dsimp only [Z]
    exact_mod_cast Nat.le_floor (by exact_mod_cast hs_ge40)
  have hZ_ge2 : 2 ≤ Z := by linarith
  have hsieve :=
    montgomeryVaughan_primeCountInterval_sieve_le hq a hx hy_pos.le hZ_ge2
  have hasymp := large_u_brunTitchmarsh_from_totientSumG hq hu
  exact lt_of_le_of_lt hsieve hasymp

/-- **Montgomery–Vaughan Constant-Free Brun–Titchmarsh Theorem (Strict Form)**
(Montgomery & Vaughan 1973, *Mathematika* 20, Theorem 2; Friedlander & Iwaniec 2010, Ch. 7):
unconditionally for **all** `1 ≤ q`, **all** `a : ℕ`, **all** `0 ≤ x`, and **all** `(q : ℝ) < y`,
`(primeCountInterval q a x y : ℝ) < 2 * y / (φ(q) * Real.log (y / q))`. -/
theorem brunTitchmarsh_strict_bound
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : (q : ℝ) < y) :
    (primeCountInterval q a x y : ℝ) <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  rcases le_or_gt (y / (q : ℝ)) 3000 with hu_le | hu_gt
  · exact primeCountInterval_lt_brunTitchmarsh_le_3000 hq a hx hy hu_le
  · exact brunTitchmarsh_asymptotic_sieve_bound hq a hx (by linarith)

/-- **Exact Real-Difference Representation of `primeCountInterval`**: whenever `0 ≤ y`,
monotonicity `primeCountProg q a x ≤ primeCountProg q a (x + y)` lifts the `ℕ`-difference
`primeCountInterval q a x y` without truncation to `(primeCountProg q a (x + y) : ℝ) -
(primeCountProg q a x : ℝ)`. -/
theorem brunTitchmarsh_primeCountInterval_cast_eq
    (q a : ℕ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (primeCountInterval q a x y : ℝ) =
      (primeCountProg q a (x + y) : ℝ) - (primeCountProg q a x : ℝ) := by
  rw [btb_primeCountInterval_eq]
  exact Nat.cast_sub (primeCountProg_mono q a (by linarith : x ≤ x + y))

/-- **Strict Real-Difference Brun–Titchmarsh Inequality** (Montgomery & Vaughan 1973, Theorem 2):
for all `1 ≤ q`, `a : ℕ`, `0 ≤ x`, and `(q : ℝ) < y`,
`(primeCountProg q a (x + y) : ℝ) - (primeCountProg q a x : ℝ) < 2 * y / (φ(q) * log (y / q))`. -/
theorem brunTitchmarsh_diff_strict_bound
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : (q : ℝ) < y) :
    (primeCountProg q a (x + y) : ℝ) - (primeCountProg q a x : ℝ) <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hy_nn : 0 ≤ y := (lt_trans hq_pos hy).le
  rw [← brunTitchmarsh_primeCountInterval_cast_eq q a x hy_nn]
  exact brunTitchmarsh_strict_bound hq a hx hy

/-- **Montgomery–Vaughan Constant-Free Brun–Titchmarsh Bound (`≤` Headline Form)**
(Montgomery & Vaughan 1973, Theorem 2): for all `1 ≤ q`, `a : ℕ`, `0 ≤ x`, and `(q : ℝ) < y`,
both `(primeCountInterval q a x y : ℝ)` and `(primeCountProg q a (x + y) : ℝ) -
(primeCountProg q a x : ℝ)` are bounded above by `2 * y / (φ(q) * Real.log (y / q))`. -/
theorem brunTitchmarsh_bound
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : (q : ℝ) < y) :
    (primeCountInterval q a x y : ℝ) ≤
        2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) ∧
      (primeCountProg q a (x + y) : ℝ) - (primeCountProg q a x : ℝ) ≤
        2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) :=
  ⟨(brunTitchmarsh_strict_bound hq a hx hy).le,
    (brunTitchmarsh_diff_strict_bound hq a hx hy).le⟩

/-- Below `2`, no prime lies in `[1, ⌊x⌋₊]`, so `primeCountProg q a x = 0` for all `x < 2`
(in particular at `x = 0`). -/
theorem brunTitchmarsh_primeCountProg_of_lt_two
    (q a : ℕ) {x : ℝ} (hx : x < 2) :
    primeCountProg q a x = 0 := by
  rw [btb_primeCountProg_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hpr
  rw [Finset.mem_Icc] at hp
  have hfl_le_one : ⌊x⌋₊ ≤ 1 := by
    rcases lt_or_ge x 0 with hx_neg | hx_nn
    · rw [Nat.floor_of_nonpos hx_neg.le]
      omega
    · by_contra hgt
      have h2_le_fl : 2 ≤ ⌊x⌋₊ := by omega
      have hfl_le_x : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_nn
      have h2_le_x : (2 : ℝ) ≤ x := le_trans (by exact_mod_cast h2_le_fl) hfl_le_x
      linarith
  have hp2 : 2 ≤ p := hpr.1.two_le
  omega

/-- **Initial-Interval Brun–Titchmarsh Bound (`x = 0`)**: for all `1 ≤ q`, `a : ℕ`, and
`(q : ℝ) < y`, `π(y; q, a) < 2 * y / (φ(q) * Real.log (y / q))` (and `≤`). -/
theorem brunTitchmarsh_initial_bound
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {y : ℝ} (hy : (q : ℝ) < y) :
    (primeCountProg q a y : ℝ) <
        2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) ∧
      (primeCountProg q a y : ℝ) ≤
        2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  have hstrict :
      (primeCountProg q a y : ℝ) <
        2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
    have hdiff := brunTitchmarsh_diff_strict_bound hq a (le_rfl : (0 : ℝ) ≤ 0) hy
    rw [zero_add, brunTitchmarsh_primeCountProg_of_lt_two q a (by norm_num : (0 : ℝ) < 2),
      Nat.cast_zero, sub_zero] at hdiff
    exact hdiff
  exact ⟨hstrict, hstrict.le⟩

/-- Canonical `ZMod q` evaluation bridge: for `1 ≤ q` and any residue class `a : ZMod q`,
`primeCountZMod q a x` coincides with `primeCountProg q a.val x`. -/
theorem brunTitchmarsh_primeCountZMod_eq_val
    {q : ℕ} (hq : 1 ≤ q) (a : ZMod q) (x : ℝ) :
    primeCountZMod q a x = primeCountProg q a.val x := by
  have hcast : ((a.val : ℕ) : ZMod q) = a :=
    @ZMod.natCast_zmod_val q ⟨Nat.ne_of_gt hq⟩ a
  rw [primeCountProg_eq_primeCountZMod q a.val x, hcast]

/-- **`ZMod q` Formulation of the Montgomery–Vaughan Brun–Titchmarsh Theorem**: for all `1 ≤ q`,
`a : ZMod q`, `0 ≤ x`, and `(q : ℝ) < y`,
`(primeCountZMod q a (x + y) : ℝ) - (primeCountZMod q a x : ℝ) < 2 * y / (φ(q) * log (y / q))`
(together with the `≤` form). -/
theorem brunTitchmarsh_zmod_bound
    {q : ℕ} (hq : 1 ≤ q) (a : ZMod q) {x y : ℝ} (hx : 0 ≤ x) (hy : (q : ℝ) < y) :
    (primeCountZMod q a (x + y) : ℝ) - (primeCountZMod q a x : ℝ) <
        2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) ∧
      (primeCountZMod q a (x + y) : ℝ) - (primeCountZMod q a x : ℝ) ≤
        2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  rw [brunTitchmarsh_primeCountZMod_eq_val hq a (x + y),
    brunTitchmarsh_primeCountZMod_eq_val hq a x]
  have hstrict := brunTitchmarsh_diff_strict_bound hq a.val hx hy
  exact ⟨hstrict, hstrict.le⟩

/-! ### 3. Classical Specializations and Aggregate Residue-Class Consequences -/

/-- At modulus `q = 1`, every integer satisfies `p ≡ a [MOD 1]`, so `primeCountProg 1 a x` counts
all primes `p ∈ [1, ⌊x⌋₊]`. -/
theorem chebyshevShortInterval_primeCountProg_one_eq
    (a : ℕ) (x : ℝ) :
    primeCountProg 1 a x = ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card := by
  rw [btb_primeCountProg_eq]
  apply congrArg Finset.card
  refine Finset.filter_congr (fun p _ ↦ ?_)
  exact ⟨And.left, fun hp ↦ ⟨hp, Nat.modEq_one⟩⟩

/-- **Short-Interval Chebyshev / Montgomery–Vaughan Prime Bound (`q = 1`)**: unconditionally for
all `0 ≤ x` and `1 < y`, the number of primes in `(x, x + y]` satisfies `< 2 * y / Real.log y` on
`primeCountInterval 1 0 x y`, `(primeCountProg 1 0 (x + y) : ℝ) - (primeCountProg 1 0 x : ℝ)`, and
`#primes(≤ x + y) - #primes(≤ x)`. -/
theorem chebyshevShortInterval_prime_bound
    {x y : ℝ} (hx : 0 ≤ x) (hy : 1 < y) :
    (primeCountInterval 1 0 x y : ℝ) < 2 * y / Real.log y ∧
      (primeCountProg 1 0 (x + y) : ℝ) - (primeCountProg 1 0 x : ℝ) < 2 * y / Real.log y ∧
      (((Finset.Icc 1 ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) -
          (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card : ℝ) <
        2 * y / Real.log y := by
  have hy1 : ((1 : ℕ) : ℝ) < y := by exact_mod_cast hy
  have hbt := brunTitchmarsh_strict_bound le_rfl 0 hx hy1
  rw [Nat.totient_one, Nat.cast_one, one_mul, div_one] at hbt
  have hdiff : (primeCountProg 1 0 (x + y) : ℝ) - (primeCountProg 1 0 x : ℝ) <
      2 * y / Real.log y := by
    rw [← brunTitchmarsh_primeCountInterval_cast_eq 1 0 x (by linarith : 0 ≤ y)]
    exact hbt
  refine ⟨hbt, hdiff, ?_⟩
  rwa [← chebyshevShortInterval_primeCountProg_one_eq 0 (x + y),
    ← chebyshevShortInterval_primeCountProg_one_eq 0 x]

/-- **Global Chebyshev Initial Prime Bound (`x = 0, q = 1`)**: for every `1 < y`, the total number
of primes `≤ y` satisfies `π(y) < 2 * y / Real.log y`. -/
theorem chebyshevShortInterval_initial_prime_bound
    {y : ℝ} (hy : 1 < y) :
    (((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).card : ℝ) < 2 * y / Real.log y ∧
      (primeCountProg 1 0 y : ℝ) < 2 * y / Real.log y := by
  have hshort := (chebyshevShortInterval_prime_bound (le_rfl : (0 : ℝ) ≤ 0) hy).2.1
  rw [zero_add, brunTitchmarsh_primeCountProg_of_lt_two 1 0 (by norm_num : (0 : ℝ) < 2),
    Nat.cast_zero, sub_zero] at hshort
  refine ⟨?_, hshort⟩
  rwa [← chebyshevShortInterval_primeCountProg_one_eq 0 y]

/-- **Prime-Power Modulus Brun–Titchmarsh Theorem (`q = p ^ k`)**: for every prime `p`, exponent
`1 ≤ k`, residue class `a : ℕ`, `0 ≤ x`, and `(p : ℝ) ^ k < y`, substituting Euler's formula
`φ(p ^ k) = p ^ (k - 1) * (p - 1)` yields the closed-form upper bound
`2 * y / (p ^ (k - 1) * (p - 1) * Real.log (y / p ^ k))`. -/
theorem brunTitchmarsh_prime_pow
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (a : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : (p : ℝ) ^ k < y) :
    (primeCountInterval (p ^ k) a x y : ℝ) <
        2 * y / ((p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) * Real.log (y / (p : ℝ) ^ k)) ∧
      (primeCountProg (p ^ k) a (x + y) : ℝ) - (primeCountProg (p ^ k) a x : ℝ) <
        2 * y / ((p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) * Real.log (y / (p : ℝ) ^ k)) := by
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hy_cast : ((p ^ k : ℕ) : ℝ) < y := by
    rw [Nat.cast_pow]
    exact hy
  have htot_cast : (Nat.totient (p ^ k) : ℝ) = (p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) := by
    rw [Nat.totient_prime_pow hp (Nat.lt_of_lt_of_le Nat.zero_lt_one hk), Nat.cast_mul,
      Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
  have h1 := brunTitchmarsh_strict_bound hpk_pos a hx hy_cast
  have h2 := brunTitchmarsh_diff_strict_bound hpk_pos a hx hy_cast
  rw [htot_cast, Nat.cast_pow] at h1 h2
  exact ⟨h1, h2⟩

/-- **Prime-Modulus Brun–Titchmarsh Corollary (`q = p`)**: for any prime `p`, residue class `a : ℕ`,
`0 ≤ x`, and `(p : ℝ) < y`,
`π(x + y; p, a) - π(x; p, a) < 2 * y / ((p - 1) * Real.log (y / p))`. -/
theorem brunTitchmarsh_prime_modulus
    {p : ℕ} (hp : p.Prime) (a : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : (p : ℝ) < y) :
    (primeCountInterval p a x y : ℝ) <
        2 * y / (((p : ℝ) - 1) * Real.log (y / (p : ℝ))) ∧
      (primeCountProg p a (x + y) : ℝ) - (primeCountProg p a x : ℝ) <
        2 * y / (((p : ℝ) - 1) * Real.log (y / (p : ℝ))) := by
  have hpow := brunTitchmarsh_prime_pow hp le_rfl a hx (by simpa only [pow_one] using hy)
  simpa only [pow_one, Nat.sub_self, pow_zero, one_mul] using hpow

/-- **Residue-Class Partition Identity for Coprime Primes**: for `1 ≤ q` and any `x : ℝ`, summing
`primeCountProg q a x` across all `φ(q)` coprime residues `0 ≤ a < q` (`gcd(a, q) = 1`) counts
precisely all primes `p ∈ [1, ⌊x⌋₊]` coprime to `q`. -/
theorem brunTitchmarsh_sum_coprime_residues_eq_card
    {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), primeCountProg q a x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ Nat.Coprime p q)).card := by
  set R : Finset ℕ := (Finset.range q).filter (fun a ↦ Nat.Coprime a q)
  set S : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ Nat.Coprime p q)
  have hmaps : ∀ p ∈ S, p % q ∈ R := by
    intro p hp
    rw [Finset.mem_filter] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hq), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec q p, Nat.gcd_comm]
    exact hp.2.2.gcd_eq_one
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl (fun a ha ↦ ?_)
  rw [btb_primeCountProg_eq]
  apply congrArg Finset.card
  rw [Finset.mem_filter, Finset.mem_range] at ha
  ext p
  simp only [S, Finset.mem_filter]
  constructor
  · rintro ⟨hp_icc, hp_pr, hp_mod⟩
    have hcop_pq : Nat.Coprime p q := by
      have hmod_eq : p % q = a := by
        calc p % q = a % q := hp_mod
          _ = a := Nat.mod_eq_of_lt ha.1
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec q p, hmod_eq]
      exact ha.2.gcd_eq_one
    refine ⟨⟨hp_icc, hp_pr, hcop_pq⟩, ?_⟩
    calc p % q = a % q := hp_mod
      _ = a := Nat.mod_eq_of_lt ha.1
  · rintro ⟨⟨hp_icc, hp_pr, _⟩, hp_rem⟩
    refine ⟨hp_icc, hp_pr, ?_⟩
    change p % q = a % q
    rw [hp_rem, Nat.mod_eq_of_lt ha.1]

/-- **Aggregate Coprime Residue Sum and `φ(q)` Cancellation**: for `1 ≤ q`, `0 ≤ x`, and
`(q : ℝ) < y`, summing `(primeCountProg q a (x + y) : ℝ) - (primeCountProg q a x : ℝ)` over all
`φ(q)` coprime residues `a ∈ (Finset.range q).filter (·.Coprime q)` cancels `φ(q)` to yield
`< 2 * y / Real.log (y / q)`, simultaneously bounding the count of coprime primes `p ∈ (x, x + y]`.
-/
theorem brunTitchmarsh_sum_coprime_residues
    {q : ℕ} (hq : 1 ≤ q) {x y : ℝ} (hx : 0 ≤ x) (hy : (q : ℝ) < y) :
    ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q),
        ((primeCountProg q a (x + y) : ℝ) - (primeCountProg q a x : ℝ)) <
      2 * y / Real.log (y / (q : ℝ)) ∧
    (((Finset.Icc 1 ⌊x + y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ Nat.Coprime p q)).card : ℝ) -
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ Nat.Coprime p q)).card : ℝ) <
      2 * y / Real.log (y / (q : ℝ)) := by
  set R : Finset ℕ := (Finset.range q).filter (fun a ↦ Nat.Coprime a q)
  have hR_eq : R = (Finset.range q).filter q.Coprime := by
    refine Finset.filter_congr (fun a _ ↦ ?_)
    exact Nat.coprime_comm
  have hR_card : R.card = Nat.totient q := by
    rw [hR_eq, ← Nat.totient_eq_card_coprime q]
  have hphi_pos_nat : 0 < Nat.totient q := Nat.totient_pos.mpr hq
  have hR_ne : R.Nonempty := Finset.card_pos.mp (hR_card.symm ▸ hphi_pos_nat)
  have hsum_lt :
      ∑ a ∈ R, ((primeCountProg q a (x + y) : ℝ) - (primeCountProg q a x : ℝ)) <
        ∑ _a ∈ R, 2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) :=
    Finset.sum_lt_sum_of_nonempty hR_ne (fun a _ ↦ brunTitchmarsh_diff_strict_bound hq a hx hy)
  have hphi_ne : (Nat.totient q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hphi_pos_nat.ne'
  have hrhs_cancel :
      (∑ _a ∈ R, 2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ)))) =
        2 * y / Real.log (y / (q : ℝ)) := by
    rw [Finset.sum_const, hR_card, nsmul_eq_mul]
    calc (Nat.totient q : ℝ) * (2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))))
        = ((Nat.totient q : ℝ) * (2 * y)) /
            ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := (mul_div_assoc _ _ _).symm
      _ = 2 * y / Real.log (y / (q : ℝ)) := mul_div_mul_left _ _ hphi_ne
  rw [hrhs_cancel] at hsum_lt
  refine ⟨hsum_lt, ?_⟩
  have hpart_hi := congrArg (Nat.cast : ℕ → ℝ)
    (brunTitchmarsh_sum_coprime_residues_eq_card hq (x + y))
  have hpart_lo := congrArg (Nat.cast : ℕ → ℝ)
    (brunTitchmarsh_sum_coprime_residues_eq_card hq x)
  rw [Nat.cast_sum] at hpart_hi hpart_lo
  rw [← hpart_hi, ← hpart_lo, ← Finset.sum_sub_distrib]
  exact hsum_lt

/-- **Dyadic Progression Interval Bound (`y = x > q`)**: for every `1 ≤ q`, `a : ℕ`, and
`(q : ℝ) < x`, the dyadic interval `(x, 2x]` contains strictly fewer than
`2 * x / (φ(q) * Real.log (x / q))` primes congruent to `a` modulo `q`. -/
theorem brunTitchmarsh_dyadic_interval
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {x : ℝ} (hx : (q : ℝ) < x) :
    (primeCountInterval q a x x : ℝ) <
        2 * x / ((Nat.totient q : ℝ) * Real.log (x / (q : ℝ))) ∧
      (primeCountProg q a (2 * x) : ℝ) - (primeCountProg q a x : ℝ) <
        2 * x / ((Nat.totient q : ℝ) * Real.log (x / (q : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hx_nn : 0 ≤ x := (lt_trans hq_pos hx).le
  have h1 := brunTitchmarsh_strict_bound hq a hx_nn hx
  have h2 := brunTitchmarsh_diff_strict_bound hq a hx_nn hx
  rw [show x + x = 2 * x by ring] at h2
  exact ⟨h1, h2⟩

/-! ### 4. Concrete Numerical Witnesses and Sharpness Counterexamples -/

/-- **Simultaneous Concrete Witness for `montgomeryVaughan_weighted_arithmetic_sieve`**: on the
five odd integers `A = {1, 3, 5, 7, 9} ⊆ Finset.Ioc 0 10` at `q = 1, Z = 2`, certifies
`IsLocallySifted A 1 2`, `A.card = 5`, `mvSieveDenom 1 10 2 = 29 / 208`, and
`5 ≤ (mvSieveDenom 1 10 2)⁻¹ = 208 / 29` (contrasting with the unsifted full interval `Ioc 0 10`).
-/
private theorem montgomeryVaughan_sifted_odds_witness :
    let A : Finset ℤ := {1, 3, 5, 7, 9}
    A ⊆ Finset.Ioc 0 ((10 : ℕ) : ℤ) ∧
      IsLocallySifted A 1 2 ∧
      A.card = 5 ∧
      mvSieveDenom 1 (10 : ℝ) 2 = 29 / 208 ∧
      (A.card : ℝ) ≤ (mvSieveDenom 1 (10 : ℝ) 2)⁻¹ := by
  intro A
  have hsub : A ⊆ Finset.Ioc 0 ((10 : ℕ) : ℤ) := by decide
  have hsift : IsLocallySifted A 1 2 := by
    rw [btb_isLocallySifted_iff]
    intro p hp hp2 _
    have hp_le2 : p ≤ 2 := by exact_mod_cast hp2
    have hp_eq2 : p = 2 := le_antisymm hp_le2 hp.two_le
    subst hp_eq2
    refine ⟨0, fun n hn hn0 ↦ ?_⟩
    dsimp only [A] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact absurd hn0 (by decide)
    · exact absurd hn0 (by decide)
    · exact absurd hn0 (by decide)
    · exact absurd hn0 (by decide)
    · exact absurd hn0 (by decide)
  have hcard : A.card = 5 := by decide
  have hsupp12 : coprimeSqfreeSupport 1 2 = {1, 2} := by
    ext d
    rw [mem_coprimeSqfreeSupport_iff, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hd1, hd2⟩, _, _⟩ ↦ by omega, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, by omega⟩, squarefree_one, Nat.coprime_one_left 1⟩
    · exact ⟨⟨by omega, le_rfl⟩, Nat.prime_two.squarefree, Nat.coprime_one_right 2⟩
  have hdenom : mvSieveDenom 1 (10 : ℝ) 2 = 29 / 208 := by
    rw [btb_mvSieveDenom_eq, hsupp12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Nat.totient_one, Nat.totient_prime Nat.prime_two]
    norm_num
  have hbound := (montgomeryVaughan_weighted_arithmetic_sieve 1 (by norm_num : (2 : ℝ) ≤ 2)
    0 10 hsub hsift).2
  exact ⟨hsub, hsift, hcard, hdenom, hbound⟩

/-- **Concrete Progression Witness Modulo `4` (`q = 4, a = 3`)**:
(1) on `(2, 12]` (`x = 2, y = 10`), the primes `p ≡ 3 [MOD 4]` are `{3, 7, 11}`, giving
`primeCountInterval 4 3 2 10 = 3 < 2 * 10 / (φ(4) * log (10 / 4)) = 10 / log (5 / 2)`; and
(2) on `(5, 23]` (`x = 5, y = 18`), `primeCountProg 4 3 5 = 1 > 0`, `primeCountProg 4 3 23 = 5`,
and `primeCountInterval 4 3 5 18 = 4 < 2 * 18 / (φ(4) * log (18 / 4))`. -/
private theorem brunTitchmarsh_witness_mod_four :
    (Finset.Icc 1 12).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ 3 [MOD 4]) = ({3, 7, 11} : Finset ℕ) ∧
      primeCountProg 4 3 2 = 0 ∧
      primeCountProg 4 3 12 = 3 ∧
      primeCountInterval 4 3 2 10 = 3 ∧
      (primeCountInterval 4 3 2 10 : ℝ) <
        2 * (10 : ℝ) / ((Nat.totient 4 : ℝ) * Real.log ((10 : ℝ) / (4 : ℝ))) ∧
      (primeCountProg 4 3 5 = 1 ∧ primeCountProg 4 3 23 = 5 ∧ primeCountInterval 4 3 5 18 = 4) := by
  have hset12 :
      (Finset.Icc 1 12).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ 3 [MOD 4]) =
        ({3, 7, 11} : Finset ℕ) := by
    decide
  have hp2 : primeCountProg 4 3 2 = 0 := by
    rw [btb_primeCountProg_eq, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
    decide
  have hp12 : primeCountProg 4 3 12 = 3 := by
    rw [btb_primeCountProg_eq, show ⌊(12 : ℝ)⌋₊ = 12 by norm_num, hset12]
    decide
  have hint10 : primeCountInterval 4 3 2 10 = 3 := by
    rw [btb_primeCountInterval_eq, show (2 : ℝ) + (10 : ℝ) = 12 by norm_num, hp12, hp2]
  have hbt10 :
      (primeCountInterval 4 3 2 10 : ℝ) <
        2 * (10 : ℝ) / ((Nat.totient 4 : ℝ) * Real.log ((10 : ℝ) / (4 : ℝ))) :=
    brunTitchmarsh_strict_bound (by decide : 1 ≤ 4) 3 (by norm_num) (by norm_num)
  have hp5 : primeCountProg 4 3 5 = 1 := by
    rw [btb_primeCountProg_eq, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num]
    decide
  have hp23 : primeCountProg 4 3 23 = 5 := by
    rw [btb_primeCountProg_eq, show ⌊(23 : ℝ)⌋₊ = 23 by norm_num]
    decide
  have hint18 : primeCountInterval 4 3 5 18 = 4 := by
    rw [btb_primeCountInterval_eq, show (5 : ℝ) + (18 : ℝ) = 23 by norm_num, hp23, hp5]
  exact ⟨hset12, hp2, hp12, hint10, hbt10, ⟨hp5, hp23, hint18⟩⟩

/-- **Concrete Progression Witness Modulo `6` (`q = 6, a = 5, x = 4, y = 14`)**: on `(4, 18]`, the
primes `p ≡ 5 [MOD 6]` are `{5, 11, 17}`, so `primeCountProg 6 5 4 = 0`,
`primeCountProg 6 5 18 = 3`, `primeCountInterval 6 5 4 14 = 3`, and
`3 < 2 * 14 / (φ(6) * log (14 / 6)) = 14 / log (7 / 3)`. -/
private theorem brunTitchmarsh_witness_mod_six :
    (Finset.Icc 1 18).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ 5 [MOD 6]) = ({5, 11, 17} : Finset ℕ) ∧
      primeCountProg 6 5 4 = 0 ∧
      primeCountProg 6 5 18 = 3 ∧
      primeCountInterval 6 5 4 14 = 3 ∧
      (primeCountInterval 6 5 4 14 : ℝ) <
        2 * (14 : ℝ) / ((Nat.totient 6 : ℝ) * Real.log ((14 : ℝ) / (6 : ℝ))) := by
  have hset18 :
      (Finset.Icc 1 18).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ 5 [MOD 6]) =
        ({5, 11, 17} : Finset ℕ) := by
    decide
  have hp4 : primeCountProg 6 5 4 = 0 := by
    rw [btb_primeCountProg_eq, show ⌊(4 : ℝ)⌋₊ = 4 by norm_num]
    decide
  have hp18 : primeCountProg 6 5 18 = 3 := by
    rw [btb_primeCountProg_eq, show ⌊(18 : ℝ)⌋₊ = 18 by norm_num, hset18]
    decide
  have hint14 : primeCountInterval 6 5 4 14 = 3 := by
    rw [btb_primeCountInterval_eq, show (4 : ℝ) + (14 : ℝ) = 18 by norm_num, hp18, hp4]
  have hbt14 :
      (primeCountInterval 6 5 4 14 : ℝ) <
        2 * (14 : ℝ) / ((Nat.totient 6 : ℝ) * Real.log ((14 : ℝ) / (6 : ℝ))) :=
    brunTitchmarsh_strict_bound (by decide : 1 ≤ 6) 5 (by norm_num) (by norm_num)
  exact ⟨hset18, hp4, hp18, hint14, hbt14⟩

private lemma btb_two_div_three_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp2_eq : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have hexp2_lt : Real.exp 2 < (2 : ℝ) ^ 3 := by
    rw [hexp2_eq]
    have hsq : (Real.exp 1) ^ 2 < (2.7182818286 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide : 2 ≠ 0)
    linarith [show (2.7182818286 : ℝ) ^ 2 < (2 : ℝ) ^ 3 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2_lt
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Sharpness of Constant `2` vs `1` (`brunTitchmarsh_constant_one_fails`)**: at `q = 1, a = 0,
x = 1, y = 4` (`1 ≤ q`, `Nat.Coprime a q`, `0 ≤ x`, `(q : ℝ) < y`), the interval `(1, 5]` contains
the three primes `{2, 3, 5}`, so `primeCountInterval 1 0 1 4 = 3`, whereas the asymptotic Dirichlet
expression with constant `C = 1` equals `1 * 4 / (φ(1) * log (4 / 1)) = 2 / log 2 < 3` (since
`1 < (3 / 2) * log 2`). Consequently, no constant `C < (3 / 2) * Real.log 2` (in particular `C = 1`)
can replace `2` in `brunTitchmarsh_bound`, and no `C ≤ (3 / 2) * Real.log 2` can replace `2` in
`brunTitchmarsh_strict_bound`. -/
theorem brunTitchmarsh_constant_one_fails :
    primeCountInterval 1 0 1 4 = 3 ∧
      1 * (4 : ℝ) / ((Nat.totient 1 : ℝ) * Real.log ((4 : ℝ) / (1 : ℝ))) = 2 / Real.log 2 ∧
      1 * (4 : ℝ) / ((Nat.totient 1 : ℝ) * Real.log ((4 : ℝ) / (1 : ℝ))) <
        (primeCountInterval 1 0 1 4 : ℝ) ∧
      (1 : ℝ) < (3 / 2 : ℝ) * Real.log 2 ∧
      (∀ C : ℝ, C < (3 / 2 : ℝ) * Real.log 2 →
        ¬ (∀ (q a : ℕ) (x y : ℝ),
          1 ≤ q → Nat.Coprime a q → 0 ≤ x → (q : ℝ) < y →
            (primeCountInterval q a x y : ℝ) ≤
              C * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))))) ∧
      (∀ C : ℝ, C ≤ (3 / 2 : ℝ) * Real.log 2 →
        ¬ (∀ (q a : ℕ) (x y : ℝ),
          1 ≤ q → Nat.Coprime a q → 0 ≤ x → (q : ℝ) < y →
            (primeCountInterval q a x y : ℝ) <
              C * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))))) := by
  have hp1 : primeCountProg 1 0 1 = 0 :=
    brunTitchmarsh_primeCountProg_of_lt_two 1 0 (by norm_num : (1 : ℝ) < 2)
  have hp5 : primeCountProg 1 0 5 = 3 := by
    rw [btb_primeCountProg_eq, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num]
    decide
  have hint : primeCountInterval 1 0 1 4 = 3 := by
    rw [btb_primeCountInterval_eq, show (1 : ℝ) + (4 : ℝ) = 5 by norm_num, hp5, hp1]
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := btb_two_div_three_lt_log_two
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog4_eq : Real.log ((4 : ℝ) / (1 : ℝ)) = 2 * Real.log 2 := by
    rw [div_one, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast
    rfl
  have hrhs1 :
      1 * (4 : ℝ) / ((Nat.totient 1 : ℝ) * Real.log ((4 : ℝ) / (1 : ℝ))) = 2 / Real.log 2 := by
    rw [Nat.totient_one, Nat.cast_one, one_mul, one_mul, hlog4_eq]
    field_simp [hlog2_pos.ne']
    ring
  have hlt3 :
      1 * (4 : ℝ) / ((Nat.totient 1 : ℝ) * Real.log ((4 : ℝ) / (1 : ℝ))) <
        (primeCountInterval 1 0 1 4 : ℝ) := by
    rw [hrhs1, hint, Nat.cast_ofNat, div_lt_iff₀ hlog2_pos]
    linarith
  have hrhsC : ∀ C : ℝ,
      C * (4 : ℝ) / ((Nat.totient 1 : ℝ) * Real.log ((4 : ℝ) / (1 : ℝ))) =
        2 * C / Real.log 2 := fun C ↦ by
    rw [Nat.totient_one, Nat.cast_one, one_mul, hlog4_eq]
    field_simp [hlog2_pos.ne']
    ring
  refine ⟨hint, hrhs1, hlt3, by linarith, ?_, ?_⟩
  · intro C hC h_all
    have hinst := h_all 1 0 1 4 le_rfl (Nat.coprime_one_right 0) (by norm_num) (by norm_num)
    rw [hint, Nat.cast_ofNat, Nat.cast_one, hrhsC C, le_div_iff₀ hlog2_pos] at hinst
    linarith
  · intro C hC h_all
    have hinst := h_all 1 0 1 4 le_rfl (Nat.coprime_one_right 0) (by norm_num) (by norm_num)
    rw [hint, Nat.cast_ofNat, Nat.cast_one, hrhsC C, lt_div_iff₀ hlog2_pos] at hinst
    linarith

private lemma btb_prime_mem_interval_count_ge_one
    {q a p x_nat y_nat : ℕ} (hp : p.Prime) (hmod : p ≡ a [MOD q])
    (hgt : x_nat < p) (hle : p ≤ x_nat + y_nat) :
    1 ≤ primeCountInterval q a (x_nat : ℝ) (y_nat : ℝ) := by
  rw [btb_primeCountInterval_eq, btb_primeCountProg_eq, btb_primeCountProg_eq]
  have hfl_lo : ⌊(x_nat : ℝ)⌋₊ = x_nat := Nat.floor_natCast x_nat
  have hfl_hi : ⌊(x_nat : ℝ) + (y_nat : ℝ)⌋₊ = x_nat + y_nat := by
    rw [← Nat.cast_add]
    exact Nat.floor_natCast (x_nat + y_nat)
  rw [hfl_lo, hfl_hi]
  set P : ℕ → Prop := fun n : ℕ ↦ n.Prime ∧ n ≡ a [MOD q]
  have hsub :
      (Finset.Icc 1 x_nat).filter P ⊆ (Finset.Icc 1 (x_nat + y_nat)).filter P :=
    Finset.filter_subset_filter P (Finset.Icc_subset_Icc_right (Nat.le_add_right x_nat y_nat))
  rw [← Finset.card_sdiff_of_subset hsub]
  refine Finset.card_pos.mpr ⟨p, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hle⟩, hp, hmod⟩
  · intro hmem
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    omega

/-- **Infinite Odd-Prime Families of Boundary Counterexamples at `y = q` and `0 < y < q`**: for
every odd prime `p ≥ 3`:
(1) at `q = p - 1`, `a = 1` (`gcd(1, p - 1) = 1`), `x = p - 1`, `y = p - 1 = q`, the prime `p` lies
in `(p - 1, 2p - 2]` with `p ≡ 1 [MOD (p - 1)]`, giving `1 ≤ primeCountInterval` while `RHS = 0`;
(2) at `q = p + 1`, `a = p` (`gcd(p, p + 1) = 1`), `x = p - 1`, `y = p < q`, the prime `p` lies in
`(p - 1, 2p - 1]` with `p ≡ p [MOD (p + 1)]`, giving `1 ≤ primeCountInterval` while `RHS < 0`. -/
theorem brunTitchmarsh_threshold_odd_prime_families
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (Nat.Coprime 1 (p - 1) ∧
      1 ≤ primeCountInterval (p - 1) 1 ((p - 1 : ℕ) : ℝ) ((p - 1 : ℕ) : ℝ) ∧
      2 * ((p - 1 : ℕ) : ℝ) /
          ((Nat.totient (p - 1) : ℝ) * Real.log (((p - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ))) = 0) ∧
    (Nat.Coprime p (p + 1) ∧
      1 ≤ primeCountInterval (p + 1) p ((p - 1 : ℕ) : ℝ) (p : ℝ) ∧
      2 * (p : ℝ) /
          ((Nat.totient (p + 1) : ℝ) * Real.log ((p : ℝ) / ((p + 1 : ℕ) : ℝ))) < 0) := by
  refine ⟨?_, ?_⟩
  · have hmod_pm1 : p ≡ 1 [MOD (p - 1)] :=
      ((Nat.modEq_iff_dvd' hp.one_le).mpr dvd_rfl).symm
    have hcnt1 : 1 ≤ primeCountInterval (p - 1) 1 ((p - 1 : ℕ) : ℝ) ((p - 1 : ℕ) : ℝ) :=
      btb_prime_mem_interval_count_ge_one hp hmod_pm1 (by omega) (by omega)
    have hpm1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrhs0 :
        2 * ((p - 1 : ℕ) : ℝ) /
            ((Nat.totient (p - 1) : ℝ) * Real.log (((p - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ))) =
          0 := by
      rw [div_self hpm1_ne, Real.log_one, mul_zero, div_zero]
    exact ⟨Nat.coprime_one_left (p - 1), hcnt1, hrhs0⟩
  · have hcnt2 : 1 ≤ primeCountInterval (p + 1) p ((p - 1 : ℕ) : ℝ) (p : ℝ) :=
      btb_prime_mem_interval_count_ge_one hp Nat.ModEq.rfl (by omega) (by omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hquot_pos : 0 < (p : ℝ) / ((p + 1 : ℕ) : ℝ) := div_pos hp_pos hp1_pos
    have hquot_lt1 : (p : ℝ) / ((p + 1 : ℕ) : ℝ) < 1 :=
      (div_lt_one hp1_pos).mpr (by exact_mod_cast (Nat.lt_succ_self p))
    have hlog_neg : Real.log ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) < 0 :=
      Real.log_neg hquot_pos hquot_lt1
    have hphi_pos : (0 : ℝ) < (Nat.totient (p + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hrhs_neg :
        2 * (p : ℝ) /
            ((Nat.totient (p + 1) : ℝ) * Real.log ((p : ℝ) / ((p + 1 : ℕ) : ℝ))) < 0 :=
      div_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hphi_pos hlog_neg)
    exact ⟨Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p), hcnt2, hrhs_neg⟩

/-- **Sharpness of the Regime Threshold `y > q` (`brunTitchmarsh_threshold_y_gt_q_sharp`)**:
synthesizes both the logarithmic singularity at `y = q` (`q = 2, a = 1, x = 2, y = 2`, where
`RHS = 0 < 1 = primeCountInterval 2 1 2 2`) and the strict sign reversal for `0 < y < q`
(`q = 4, a = 3, x = 2, y = 2`, where `RHS < 0 < 1 = primeCountInterval 4 3 2 2`), proving that
`(q : ℝ) < y` cannot be relaxed to `0 < y ≤ (q : ℝ)` even for coprime residue classes and arbitrary
positive constants `C > 0`. -/
theorem brunTitchmarsh_threshold_y_gt_q_sharp :
    (primeCountInterval 2 1 2 2 = 1 ∧
      2 * (2 : ℝ) / ((Nat.totient 2 : ℝ) * Real.log ((2 : ℝ) / (2 : ℝ))) = 0 ∧
      2 * (2 : ℝ) / ((Nat.totient 2 : ℝ) * Real.log ((2 : ℝ) / (2 : ℝ))) <
        (primeCountInterval 2 1 2 2 : ℝ)) ∧
    (primeCountInterval 4 3 2 2 = 1 ∧
      2 * (2 : ℝ) / ((Nat.totient 4 : ℝ) * Real.log ((2 : ℝ) / (4 : ℝ))) < 0 ∧
      2 * (2 : ℝ) / ((Nat.totient 4 : ℝ) * Real.log ((2 : ℝ) / (4 : ℝ))) <
        (primeCountInterval 4 3 2 2 : ℝ)) ∧
    (∀ C : ℝ, 0 < C →
      ¬ (∀ (q a : ℕ) (x y : ℝ),
        1 ≤ q → Nat.Coprime a q → 0 ≤ x → 0 < y → y ≤ (q : ℝ) →
          (primeCountInterval q a x y : ℝ) ≤
            C * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))))) := by
  obtain ⟨hc_eq, _, hrhs_eq0, hlt_eq⟩ := brunTitchmarsh_singular_at_y_eq_q
  obtain ⟨hc_lt, hrhs_lt0, hlt_lt⟩ := brunTitchmarsh_fails_at_y_lt_q
  refine ⟨⟨hc_eq, hrhs_eq0, hlt_eq⟩, ⟨hc_lt, hrhs_lt0, hlt_lt⟩, fun C _ h_all ↦ ?_⟩
  have hinst := h_all 2 1 2 2 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  rw [hc_eq] at hinst
  norm_num at hinst

end PaperLib.NumberTheory.Sieve.ProgressionSieve
