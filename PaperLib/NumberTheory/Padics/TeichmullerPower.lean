/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.TeichmullerCharacter
public import TauCeti.NumberTheory.Padics.Factorial

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# `p`-adic Binomial Powers `(1 + x)^t` and `⟨a⟩^t` in `ℂ_p`

This module defines generalized binomial coefficients `PadicComplex.padicBinom`, the convergent
`p`-adic binomial power series `(1 + x)^t = ∑_{j=0}^∞ C(t, j) x^j` (`PadicComplex.oneAddPow`) on
`‖x‖ ≤ q⁻¹` and `‖t‖ < q p^(-1/(p-1))`, and the `p`-adic diamond power `⟨a⟩^t`
(`PadicComplex.diamondPow`).

## Main declarations

* `PadicComplex.padicBinom`: generalized binomial coefficients `C(t, k)` in `ℂ_[p]`, with
  Legendre factorial norm bounds and the Chu–Vandermonde identity.
* `PadicComplex.oneAddPow`: the convergent `p`-adic binomial series `(1 + x)^t`, with additivity
  in the exponent (`oneAddPow_add`), multiplicativity in the base (`oneAddPow_mul`), sharp
  first- and second-order ultrametric approximation bounds, and exact norm
  `‖(1 + x)^t - 1‖ = ‖t‖ * ‖x‖`.
* `PadicComplex.diamondPow`: `⟨a⟩^t` for `a : ℤ` and `t : ℂ_[p]`, with exponent additivity,
  base multiplicativity, congruence ratio formula, and non-vanishing of
  `1 - ω(2)^(1-i) ⟨2⟩^(1-s)` for odd `p` and `s ≠ 1`.

## Source correspondence

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer, 1997,
  Chapter 5 (binomial series for `⟨a⟩^s` on `|s| < q p^(-1/(p-1))`).
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, GTM 58, Springer, 1984,
  Chapter II (Legendre's formula `v_p(j!) = (j - S_p(j)) / (p - 1)`).
-/

public section

open Filter Topology Finset

namespace PadicComplex

variable {p : ℕ}

private theorem norm_intCast_le_one_aux [Fact p.Prime] (k : ℤ) : ‖(k : ℂ_[p])‖ ≤ 1 := by
  have hcast : (k : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (k : ℚ_[p]) := by rw [map_intCast]
  rw [hcast, norm_algebraMap']
  exact Padic.norm_int_le_one k

private theorem norm_natCast_le_one_aux [Fact p.Prime] (k : ℕ) : ‖(k : ℂ_[p])‖ ≤ 1 := by
  simpa using norm_intCast_le_one_aux (p := p) (k : ℤ)

private theorem norm_sub_le_max_aux [Fact p.Prime] (x y : ℂ_[p]) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

/-- Product of two summable sequences over `ℕ` in the ultrametric field `ℂ_[p]` is summable over
`ℕ × ℕ` and factors as the product of their `tsum`s. -/
private theorem summable_prod_mul_of_summable [Fact p.Prime] {f g : ℕ → ℂ_[p]}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun ij : ℕ × ℕ ↦ f ij.1 * g ij.2) ∧
      (∑' i, f i) * (∑' j, g j) = ∑' ij : ℕ × ℕ, f ij.1 * g ij.2 := by
  have hpair : Summable fun ij : ℕ × ℕ ↦ f ij.1 * g ij.2 := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    have hlim₁ : Tendsto (fun i : ℕ ↦ ‖f i‖) atTop (𝓝 0) := by
      have hf' := hf
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop] at hf'
      exact tendsto_zero_iff_norm_tendsto_zero.mp hf'
    have hlim₂ : Tendsto (fun j : ℕ ↦ ‖g j‖) atTop (𝓝 0) := by
      have hg' := hg
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop] at hg'
      exact tendsto_zero_iff_norm_tendsto_zero.mp hg'
    have hbd : ∀ (u : ℕ → ℂ_[p]), Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) →
        ∃ M : ℝ, 0 < M ∧ ∀ k, ‖u k‖ ≤ M := by
      intro u hu
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
      refine ⟨1 + ∑ k ∈ Finset.range N, ‖u k‖, by positivity, fun k ↦ ?_⟩
      by_cases hk : k < N
      · have hle := Finset.single_le_sum (fun m _ ↦ norm_nonneg (u m)) (Finset.mem_range.mpr hk)
        linarith
      · have hlt := hN k (not_lt.mp hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
        have hsum0 : 0 ≤ ∑ m ∈ Finset.range N, ‖u m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith
    obtain ⟨M₁, hM₁_pos, hM₁⟩ := hbd f hlim₁
    obtain ⟨M₂, hM₂_pos, hM₂⟩ := hbd g hlim₂
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim₁ (ε / M₂) (div_pos hε hM₂_pos)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim₂ (ε / M₁) (div_pos hε hM₁_pos)
    rw [Filter.eventually_cofinite]
    refine ((Finset.range N₁ ×ˢ Finset.range N₂ : Finset (ℕ × ℕ)).finite_toSet).subset
      fun ij hij ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    by_contra hnot
    push Not at hnot
    apply hij
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul]
    by_cases hi : N₁ ≤ ij.1
    · have h1 := hN₁ ij.1 hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      calc ‖f ij.1‖ * ‖g ij.2‖ ≤ ‖f ij.1‖ * M₂ := by gcongr; exact hM₂ _
        _ < (ε / M₂) * M₂ := by gcongr
        _ = ε := div_mul_cancel₀ ε hM₂_pos.ne'
    · have hj : N₂ ≤ ij.2 := hnot (not_le.mp hi)
      have h2 := hN₂ ij.2 hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h2
      calc ‖f ij.1‖ * ‖g ij.2‖ ≤ M₁ * ‖g ij.2‖ := by gcongr; exact hM₁ _
        _ < M₁ * (ε / M₁) := by gcongr
        _ = ε := mul_div_cancel₀ ε hM₁_pos.ne'
  refine ⟨hpair, ?_⟩
  rw [hpair.tsum_prod]
  simp_rw [tsum_mul_left, tsum_mul_right]

/-! ### 1. Generalized Binomial Coefficients and Legendre Factorial Norm Bounds -/

/-- The generalized binomial coefficient `C(t, k) = ∏_{i=0}^{k-1} (t - i) / k!` in `ℂ_[p]`. -/
noncomputable def padicBinom [Fact p.Prime] (t : ℂ_[p]) (k : ℕ) : ℂ_[p] :=
  (∏ i ∈ Finset.range k, (t - (i : ℂ_[p]))) / (k.factorial : ℂ_[p])

/-- Unfolding lemma for `PadicComplex.padicBinom`. -/
theorem padicBinom_def [Fact p.Prime] (t : ℂ_[p]) (k : ℕ) :
    padicBinom t k = (∏ i ∈ Finset.range k, (t - (i : ℂ_[p]))) / (k.factorial : ℂ_[p]) := by rfl

@[simp]
theorem padicBinom_zero [Fact p.Prime] (t : ℂ_[p]) : padicBinom t 0 = 1 := by
  simp [padicBinom_def]

@[simp]
theorem padicBinom_one [Fact p.Prime] (t : ℂ_[p]) : padicBinom t 1 = t := by
  simp [padicBinom_def]

theorem padicBinom_succ [Fact p.Prime] (t : ℂ_[p]) (k : ℕ) :
    padicBinom t (k + 1) = padicBinom t k * (t - (k : ℂ_[p])) / (k + 1 : ℂ_[p]) := by
  rw [padicBinom_def, padicBinom_def, Finset.prod_range_succ, Nat.factorial_succ]
  have hfac : (k.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k + 1 : ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  push_cast
  field_simp

theorem padicBinom_natCast [Fact p.Prime] (n k : ℕ) :
    padicBinom (n : ℂ_[p]) k = (n.choose k : ℂ_[p]) := by
  rw [padicBinom_def]
  have hcast : ∏ i ∈ Finset.range k, ((n : ℂ_[p]) - (i : ℂ_[p])) =
      ((n.descFactorial k : ℕ) : ℂ_[p]) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hkn : k ≤ n
      · rw [Nat.cast_mul, Nat.cast_sub hkn]; ring
      · have h0 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [h0]
  rw [hcast, Nat.descFactorial_eq_factorial_mul_choose n k]
  push_cast
  have hfac : (k.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

/-- Chu–Vandermonde identity for `padicBinom`:
`∑_{i=0}^n C(t₁, i) C(t₂, n - i) = C(t₁ + t₂, n)`. -/
theorem padicBinom_vandermonde [Fact p.Prime] (t₁ t₂ : ℂ_[p]) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), padicBinom t₁ i * padicBinom t₂ (n - i) =
      padicBinom (t₁ + t₂) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (n + 1 : ℂ_[p]) *
        ∑ i ∈ Finset.range (n + 2), padicBinom t₁ i * padicBinom t₂ (n + 1 - i) =
        (t₁ + t₂ - (n : ℂ_[p])) * padicBinom (t₁ + t₂) n := by
      have hterm : ∀ i ∈ Finset.range (n + 2),
          (n + 1 : ℂ_[p]) * (padicBinom t₁ i * padicBinom t₂ (n + 1 - i)) =
            (i : ℂ_[p]) * padicBinom t₁ i * padicBinom t₂ (n + 1 - i) +
            padicBinom t₁ i * ((n + 1 - i : ℕ) : ℂ_[p]) * padicBinom t₂ (n + 1 - i) := by
        intro i hi
        have hle : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have h1 : ∑ i ∈ Finset.range (n + 2),
          (i : ℂ_[p]) * padicBinom t₁ i * padicBinom t₂ (n + 1 - i) =
          ∑ j ∈ Finset.range (n + 1),
            padicBinom t₁ j * (t₁ - (j : ℂ_[p])) * padicBinom t₂ (n - j) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [padicBinom_succ, Nat.succ_sub_succ_eq_sub]
        have hj1 : (j + 1 : ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
        push_cast
        field_simp
      have h2 : ∑ i ∈ Finset.range (n + 2),
          padicBinom t₁ i * ((n + 1 - i : ℕ) : ℂ_[p]) * padicBinom t₂ (n + 1 - i) =
          ∑ j ∈ Finset.range (n + 1),
            padicBinom t₁ j * (padicBinom t₂ (n - j) * (t₂ - ((n - j : ℕ) : ℂ_[p]))) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, padicBinom_succ]
        have hj1 : ((n - j : ℕ) + 1 : ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n - j)
        push_cast
        field_simp
      rw [h1, h2, ← Finset.sum_add_distrib, ← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.cast_sub hle]
      ring
    rw [padicBinom_succ]
    have hn1 : (n + 1 : ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [eq_div_iff hn1, mul_comm, hmul, mul_comm]

/-- Exact Legendre formula for `‖(j! : ℂ_[p])⁻¹‖`:
`‖(j! : ℂ_[p])⁻¹‖ = p ^ ((j - S_p(j)) / (p - 1))`, where `S_p(j)` is the base-`p` digit sum. -/
theorem norm_inv_factorial_eq_rpow [hp : Fact p.Prime] (j : ℕ) :
    ‖((j.factorial : ℂ_[p]))⁻¹‖ =
      (p : ℝ) ^ (((j : ℝ) - ((p.digits j).sum : ℝ)) / ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hq : ‖((j.factorial : ℂ_[p]))‖ = ‖((j.factorial : ℚ_[p]))‖ := by
    have hcast : ((j.factorial : ℂ_[p])) = algebraMap ℚ_[p] ℂ_[p] (j.factorial : ℚ_[p]) := by
      rw [map_natCast]
    rw [hcast]
    exact PadicComplex.norm_extends' (p := p) (j.factorial : ℚ_[p])
  rw [norm_inv, hq, Padic.norm_natCast_eq_zpow (Nat.factorial_ne_zero j), ← zpow_neg, neg_neg,
    ← Real.rpow_intCast]
  congr 1
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (n := j) hp.out
  rw [← Nat.padicValNat_def] at hleg
  have hle : (p.digits j).sum ≤ j := Nat.digit_sum_le p j
  have hlegR : ((p : ℝ) - 1) * (padicValNat p j.factorial : ℝ) =
      (j : ℝ) - ((p.digits j).sum : ℝ) := by
    have h1 : ((p - 1 : ℕ) : ℝ) * (padicValNat p j.factorial : ℝ) =
        ((j - (p.digits j).sum : ℕ) : ℝ) := by exact_mod_cast hleg
    rw [Nat.cast_sub hp.out.one_le, Nat.cast_one, Nat.cast_sub hle] at h1
    exact h1
  have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
  simp only [Int.cast_natCast]
  rw [eq_div_iff hp_sub, mul_comm]
  exact hlegR

/-- For `j ≥ 1`, `‖(j! : ℂ_[p])⁻¹‖ ≤ p ^ ((j - 1) / (p - 1))`. -/
theorem norm_inv_factorial_le_rpow [hp : Fact p.Prime] {j : ℕ} (hj : 1 ≤ j) :
    ‖((j.factorial : ℂ_[p]))⁻¹‖ ≤ (p : ℝ) ^ (((j : ℝ) - 1) / ((p : ℝ) - 1)) := by
  rw [norm_inv_factorial_eq_rpow]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  apply div_le_div_of_nonneg_right _ (by linarith)
  have hsum : 1 ≤ (p.digits j).sum := by
    by_contra h0
    push Not at h0
    have hz : (p.digits j).sum = 0 := by omega
    have hdj : p.digits j ≠ [] := by
      simp [Nat.digits_eq_nil_iff_eq_zero, show j ≠ 0 by omega]
    have hlast : (p.digits j).getLast hdj ≠ 0 := Nat.getLast_digit_ne_zero p (by omega)
    have hmem : (p.digits j).getLast hdj ∈ p.digits j := List.getLast_mem hdj
    have hle := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hmem
    omega
  have : (1 : ℝ) ≤ ((p.digits j).sum : ℝ) := by exact_mod_cast hsum
  linarith

/-- Norm bound for generalized binomial coefficients: for `j ≥ 1`,
`‖padicBinom t j‖ ≤ ‖t‖ * (max ‖t‖ 1 * p^(1/(p-1)))^(j-1)`. -/
theorem norm_padicBinom_le_max [hp : Fact p.Prime] {t : ℂ_[p]} {j : ℕ} (hj : 1 ≤ j) :
    ‖padicBinom t j‖ ≤
      ‖t‖ * (max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ (j - 1) := by
  rw [padicBinom_def, div_eq_mul_inv, norm_mul, norm_prod]
  have hsplit : ∏ i ∈ Finset.range j, ‖t - (i : ℂ_[p])‖ =
      ‖t‖ * ∏ i ∈ Finset.Ico 1 j, ‖t - (i : ℂ_[p])‖ := by
    have h0 : (0 : ℕ) ∈ Finset.range j := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase _ _ h0]
    simp only [Nat.cast_zero, sub_zero]
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsplit]
  have hprod : ∏ i ∈ Finset.Ico 1 j, ‖t - (i : ℂ_[p])‖ ≤ (max ‖t‖ 1) ^ (j - 1) := by
    calc ∏ i ∈ Finset.Ico 1 j, ‖t - (i : ℂ_[p])‖
        ≤ ∏ _i ∈ Finset.Ico 1 j, max ‖t‖ 1 := by
          gcongr with i _
          exact (norm_sub_le_max_aux t (i : ℂ_[p])).trans
            (max_le_max_left _ (norm_natCast_le_one_aux i))
      _ = (max ‖t‖ 1) ^ (j - 1) := by simp
  have hfac := norm_inv_factorial_le_rpow (p := p) hj
  have hrpow : (p : ℝ) ^ (((j : ℝ) - 1) / ((p : ℝ) - 1)) =
      ((p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ (j - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast hp.out.pos.le),
      Nat.cast_sub hj, Nat.cast_one]
    congr 1; ring
  rw [hrpow] at hfac
  calc ‖t‖ * (∏ i ∈ Finset.Ico 1 j, ‖t - (i : ℂ_[p])‖) * ‖((j.factorial : ℂ_[p]))⁻¹‖
      ≤ ‖t‖ * (max ‖t‖ 1) ^ (j - 1) * ((p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ (j - 1) := by
        gcongr
    _ = ‖t‖ * (max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ (j - 1) := by
        rw [mul_pow]; ring

/-- Coarse norm bound: for `j ≥ 1` and `‖t‖ < q p^(-1/(p-1))`,
`‖padicBinom t j‖ ≤ ‖t‖ * q^(j-1)`. -/
theorem norm_padicBinom_le [hp : Fact p.Prime] {t : ℂ_[p]}
    (ht : ‖t‖ < padicPowerRadius p) {j : ℕ} (hj : 1 ≤ j) :
    ‖padicBinom t j‖ ≤ ‖t‖ * (teichmullerConductor p : ℝ) ^ (j - 1) := by
  refine (norm_padicBinom_le_max hj).trans ?_
  have hmax : max ‖t‖ 1 ≤ padicPowerRadius p := max_le ht.le one_lt_padicPowerRadius.le
  have hprod : max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) ≤
      (teichmullerConductor p : ℝ) := by
    calc max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))
        ≤ padicPowerRadius p * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := by gcongr
      _ = (teichmullerConductor p : ℝ) := by
          rw [padicPowerRadius_def, mul_assoc, ← Real.rpow_add (by exact_mod_cast hp.out.pos)]
          have : -(1 : ℝ) / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) = 0 := by ring
          rw [this, Real.rpow_zero, mul_one]
  gcongr

/-- Ratio helper: `max ‖t‖ 1 * p^(1/(p-1)) / q < 1` whenever `‖t‖ < padicPowerRadius p`. -/
theorem max_norm_mul_rpow_div_conductor_lt_one [hp : Fact p.Prime] {t : ℂ_[p]}
    (ht : ‖t‖ < padicPowerRadius p) :
    max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) / (teichmullerConductor p : ℝ) < 1 := by
  have hq : (0 : ℝ) < teichmullerConductor p := by exact_mod_cast teichmullerConductor_pos (p := p)
  rw [div_lt_one hq]
  have hmax : max ‖t‖ 1 < padicPowerRadius p := max_lt ht one_lt_padicPowerRadius
  have hp_rpow : 0 < (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _
  calc max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))
      < padicPowerRadius p * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := by gcongr
    _ = (teichmullerConductor p : ℝ) := by
        rw [padicPowerRadius_def, mul_assoc, ← Real.rpow_add (by exact_mod_cast hp.out.pos)]
        have : -(1 : ℝ) / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) = 0 := by ring
        rw [this, Real.rpow_zero, mul_one]

/-! ### 2. The `p`-adic Binomial Power `(1 + x)^t` -/

/-- The `p`-adic binomial power `(1 + x)^t = ∑_{j=0}^∞ C(t, j) x^j` in `ℂ_[p]`. -/
noncomputable def oneAddPow [Fact p.Prime] (x t : ℂ_[p]) : ℂ_[p] :=
  ∑' j : ℕ, padicBinom t j * x ^ j

/-- Unfolding lemma for `PadicComplex.oneAddPow`. -/
theorem oneAddPow_def [Fact p.Prime] (x t : ℂ_[p]) :
    oneAddPow x t = ∑' j : ℕ, padicBinom t j * x ^ j := by rfl

/-- Geometric decay of the terms of `oneAddPow x t` for `‖x‖ ≤ q⁻¹`. -/
theorem norm_padicBinom_mul_pow_le [hp : Fact p.Prime] {x t : ℂ_[p]}
    (hx : ‖x‖ ≤ (teichmullerConductor p : ℝ)⁻¹) {j : ℕ} (hj : 1 ≤ j) :
    ‖padicBinom t j * x ^ j‖ ≤
      ‖t‖ * ‖x‖ *
        (max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) / (teichmullerConductor p : ℝ)) ^
          (j - 1) := by
  rw [norm_mul, norm_pow]
  have h1 := norm_padicBinom_le_max (p := p) (t := t) hj
  have hxpow : ‖x‖ ^ j ≤ ‖x‖ * ((teichmullerConductor p : ℝ)⁻¹) ^ (j - 1) := by
    conv_lhs => rw [show j = 1 + (j - 1) by omega, pow_add, pow_one]
    gcongr
  calc ‖padicBinom t j‖ * ‖x‖ ^ j
      ≤ (‖t‖ * (max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ (j - 1)) *
          (‖x‖ * ((teichmullerConductor p : ℝ)⁻¹) ^ (j - 1)) := by gcongr
    _ = ‖t‖ * ‖x‖ *
          (max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) / (teichmullerConductor p : ℝ)) ^
            (j - 1) := by
        rw [div_eq_mul_inv, mul_pow]; ring

/-- Summability of the binomial series for `oneAddPow x t`. -/
theorem summable_oneAddPow_term [Fact p.Prime] {x t : ℂ_[p]}
    (hx : ‖x‖ ≤ (teichmullerConductor p : ℝ)⁻¹) (ht : ‖t‖ < padicPowerRadius p) :
    Summable fun j : ℕ ↦ padicBinom t j * x ^ j := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set θ := max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) / (teichmullerConductor p : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := max_norm_mul_rpow_div_conductor_lt_one ht
  have hlim : Tendsto (fun j : ℕ ↦ ‖t‖ * ‖x‖ * θ ^ (j - 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ ↦ θ ^ (j - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).comp (tendsto_sub_atTop_nat 1)
    simpa using hpow.const_mul (‖t‖ * ‖x‖)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  exact norm_padicBinom_mul_pow_le hx hj

@[simp]
theorem oneAddPow_zero_right [Fact p.Prime] (x : ℂ_[p]) : oneAddPow x 0 = 1 := by
  rw [oneAddPow_def, tsum_eq_single 0]
  · simp
  · intro j hj
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    rw [padicBinom_def]
    have h0 : (0 : ℕ) ∈ Finset.range j := Finset.mem_range.mpr (by omega)
    have hp0 : ∏ i ∈ Finset.range j, ((0 : ℂ_[p]) - (i : ℂ_[p])) = 0 :=
      Finset.prod_eq_zero h0 (by simp)
    rw [hp0, zero_div, zero_mul]

@[simp]
theorem oneAddPow_zero_left [Fact p.Prime] (t : ℂ_[p]) : oneAddPow (0 : ℂ_[p]) t = 1 := by
  rw [oneAddPow_def, tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]

@[simp]
theorem oneAddPow_one_right [Fact p.Prime] (x : ℂ_[p]) : oneAddPow x 1 = 1 + x := by
  rw [oneAddPow_def]
  have hfin : ∀ j : ℕ, j ∉ ({0, 1} : Finset ℕ) → padicBinom (1 : ℂ_[p]) j * x ^ j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj2 : 2 ≤ j := by omega
    rw [padicBinom_def]
    have h1 : (1 : ℕ) ∈ Finset.range j := Finset.mem_range.mpr (by omega)
    have hp0 : ∏ i ∈ Finset.range j, ((1 : ℂ_[p]) - (i : ℂ_[p])) = 0 :=
      Finset.prod_eq_zero h1 (by simp)
    rw [hp0, zero_div, zero_mul]
  rw [tsum_eq_sum hfin]
  simp

theorem oneAddPow_natCast [Fact p.Prime] (x : ℂ_[p]) (n : ℕ) :
    oneAddPow x (n : ℂ_[p]) = (1 + x) ^ n := by
  rw [oneAddPow_def]
  have hfin : ∀ j : ℕ, j ∉ Finset.range (n + 1) → padicBinom (n : ℂ_[p]) j * x ^ j = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [padicBinom_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [tsum_eq_sum hfin, add_comm (1 : ℂ_[p]) x, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [padicBinom_natCast]
  simp [mul_comm]

/-- Ultrametric norm bound: `‖(1 + x)^t - 1‖ ≤ ‖t‖ * ‖x‖`. -/
theorem norm_oneAddPow_sub_one_le [Fact p.Prime] {x t : ℂ_[p]}
    (hx : ‖x‖ ≤ (teichmullerConductor p : ℝ)⁻¹) (ht : ‖t‖ < padicPowerRadius p) :
    ‖oneAddPow x t - 1‖ ≤ ‖t‖ * ‖x‖ := by
  have hs := summable_oneAddPow_term hx ht
  have hsub : oneAddPow x t - 1 = ∑' j : ℕ, padicBinom t (j + 1) * x ^ (j + 1) := by
    rw [oneAddPow_def, hs.tsum_eq_zero_add]
    simp
  rw [hsub]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun j ↦ ?_
  have h1 := norm_padicBinom_mul_pow_le hx (t := t) (j := j + 1) (Nat.succ_pos j)
  have hθ1 := max_norm_mul_rpow_div_conductor_lt_one ht
  have hθ0 : 0 ≤ max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) / (teichmullerConductor p : ℝ) :=
    by positivity
  have hpow : (max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) /
      (teichmullerConductor p : ℝ)) ^ j ≤ 1 := pow_le_one₀ hθ0 hθ1.le
  calc ‖padicBinom t (j + 1) * x ^ (j + 1)‖
      ≤ ‖t‖ * ‖x‖ * (max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) /
          (teichmullerConductor p : ℝ)) ^ j := by simpa using h1
    _ ≤ ‖t‖ * ‖x‖ * 1 := by gcongr
    _ = ‖t‖ * ‖x‖ := mul_one _

/-- Second-order ultrametric approximation: `‖(1 + x)^t - (1 + t * x)‖ ≤ ‖t‖ * q * ‖x‖^2`. -/
theorem norm_oneAddPow_sub_linear_le [Fact p.Prime] {x t : ℂ_[p]}
    (hx : ‖x‖ ≤ (teichmullerConductor p : ℝ)⁻¹) (ht : ‖t‖ < padicPowerRadius p) :
    ‖oneAddPow x t - (1 + t * x)‖ ≤ ‖t‖ * (teichmullerConductor p : ℝ) * ‖x‖ ^ 2 := by
  have hs := summable_oneAddPow_term hx ht
  have hsub : oneAddPow x t - (1 + t * x) = ∑' j : ℕ, padicBinom t (j + 2) * x ^ (j + 2) := by
    rw [oneAddPow_def, hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
    have h0 : padicBinom t 0 * x ^ 0 = 1 := by simp
    have h1 : padicBinom t (0 + 1) * x ^ (0 + 1) = t * x := by simp
    rw [h0, h1]
    have hshift : (∑' j : ℕ, padicBinom t (j + 1 + 1) * x ^ (j + 1 + 1)) =
        ∑' j : ℕ, padicBinom t (j + 2) * x ^ (j + 2) := by rfl
    rw [hshift]
    ring
  rw [hsub]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun j ↦ ?_
  rw [norm_mul, norm_pow]
  have h1 := norm_padicBinom_le ht (j := j + 2) (by omega)
  have hq : (0 : ℝ) < teichmullerConductor p := by exact_mod_cast teichmullerConductor_pos (p := p)
  have hxpow : ‖x‖ ^ (j + 2) ≤ ‖x‖ ^ 2 * ((teichmullerConductor p : ℝ)⁻¹) ^ j := by
    rw [pow_add, mul_comm (‖x‖ ^ j)]
    gcongr
  calc ‖padicBinom t (j + 2)‖ * ‖x‖ ^ (j + 2)
      ≤ (‖t‖ * (teichmullerConductor p : ℝ) ^ (j + 1)) *
          (‖x‖ ^ 2 * ((teichmullerConductor p : ℝ)⁻¹) ^ j) := by
        simpa using mul_le_mul h1 hxpow (by positivity) (by positivity)
    _ = ‖t‖ * (teichmullerConductor p : ℝ) * ‖x‖ ^ 2 *
          ((teichmullerConductor p : ℝ) ^ j * ((teichmullerConductor p : ℝ)⁻¹) ^ j) := by
        rw [pow_succ]; ring
    _ = ‖t‖ * (teichmullerConductor p : ℝ) * ‖x‖ ^ 2 := by
        rw [← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, mul_one]

/-- Exact first-order norm: `‖(1 + x)^t - 1‖ = ‖t‖ * ‖x‖` for `‖x‖ ≤ q⁻¹`, `‖t‖ < R_p`. -/
theorem norm_oneAddPow_sub_one_eq [Fact p.Prime] {x t : ℂ_[p]}
    (hx : ‖x‖ ≤ (teichmullerConductor p : ℝ)⁻¹) (ht : ‖t‖ < padicPowerRadius p) :
    ‖oneAddPow x t - 1‖ = ‖t‖ * ‖x‖ := by
  by_cases htx : t = 0 ∨ x = 0
  · rcases htx with rfl | rfl <;> simp
  push Not at htx
  obtain ⟨ht0, hx0⟩ := htx
  have hs := summable_oneAddPow_term hx ht
  have hsub : oneAddPow x t - 1 = t * x + ∑' j : ℕ, padicBinom t (j + 2) * x ^ (j + 2) := by
    rw [oneAddPow_def, hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
    have h0 : padicBinom t 0 * x ^ 0 = 1 := by simp
    have h1 : padicBinom t (0 + 1) * x ^ (0 + 1) = t * x := by simp
    rw [h0, h1]
    have hshift : (∑' j : ℕ, padicBinom t (j + 1 + 1) * x ^ (j + 1 + 1)) =
        ∑' j : ℕ, padicBinom t (j + 2) * x ^ (j + 2) := by rfl
    rw [hshift]
    ring
  rw [hsub]
  set θ := max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) / (teichmullerConductor p : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := max_norm_mul_rpow_div_conductor_lt_one ht
  have htail : ‖∑' j : ℕ, padicBinom t (j + 2) * x ^ (j + 2)‖ ≤ ‖t‖ * ‖x‖ * θ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun j ↦ ?_
    have h1 := norm_padicBinom_mul_pow_le hx (t := t) (j := j + 2) (by omega)
    have hpow : θ ^ (j + 1) ≤ θ := by
      rw [pow_succ']
      exact mul_le_of_le_one_right hθ0 (pow_le_one₀ hθ0 hθ1.le)
    calc ‖padicBinom t (j + 2) * x ^ (j + 2)‖
        ≤ ‖t‖ * ‖x‖ * θ ^ (j + 1) := by simpa [θ] using h1
      _ ≤ ‖t‖ * ‖x‖ * θ := by gcongr
  have hlt : ‖∑' j : ℕ, padicBinom t (j + 2) * x ^ (j + 2)‖ < ‖t * x‖ := by
    rw [norm_mul]
    have hpos : 0 < ‖t‖ * ‖x‖ := mul_pos (norm_pos_iff.mpr ht0) (norm_pos_iff.mpr hx0)
    exact htail.trans_lt (by nlinarith)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_mul]

/-- `‖(1 + x)^t‖ = 1` for `‖x‖ ≤ q⁻¹` and `‖t‖ < q p^(-1/(p-1))`. -/
theorem norm_oneAddPow_eq_one [Fact p.Prime] {x t : ℂ_[p]}
    (hx : ‖x‖ ≤ (teichmullerConductor p : ℝ)⁻¹) (ht : ‖t‖ < padicPowerRadius p) :
    ‖oneAddPow x t‖ = 1 := by
  have hlt : ‖oneAddPow x t - 1‖ < 1 := by
    refine (norm_oneAddPow_sub_one_le hx ht).trans_lt ?_
    have hq : (0 : ℝ) < teichmullerConductor p := by
      exact_mod_cast teichmullerConductor_pos (p := p)
    have htq : ‖t‖ < teichmullerConductor p := ht.trans padicPowerRadius_lt_conductor
    calc ‖t‖ * ‖x‖ ≤ ‖t‖ * (teichmullerConductor p : ℝ)⁻¹ := by gcongr
      _ < (teichmullerConductor p : ℝ) * (teichmullerConductor p : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hq.ne'
  have h2 : oneAddPow x t = 1 + (oneAddPow x t - 1) := by ring
  rw [h2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hlt.ne'),
    norm_one, max_eq_left hlt.le]

/-- Exponent additivity: `(1 + x)^(t₁ + t₂) = (1 + x)^t₁ * (1 + x)^t₂`. -/
theorem oneAddPow_add [Fact p.Prime] {x t₁ t₂ : ℂ_[p]}
    (hx : ‖x‖ ≤ (teichmullerConductor p : ℝ)⁻¹)
    (ht₁ : ‖t₁‖ < padicPowerRadius p) (ht₂ : ‖t₂‖ < padicPowerRadius p) :
    oneAddPow x (t₁ + t₂) = oneAddPow x t₁ * oneAddPow x t₂ := by
  obtain ⟨hpair, hprod⟩ := summable_prod_mul_of_summable
    (summable_oneAddPow_term hx ht₁) (summable_oneAddPow_term hx ht₂)
  rw [oneAddPow_def, oneAddPow_def, oneAddPow_def, hprod]
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun q ↦ (q.2.1, q.1 - q.2.1)
      invFun := fun ij ↦ ⟨ij.1 + ij.2, ⟨ij.1, by omega⟩⟩
      left_inv := fun ⟨n, ⟨i, hi⟩⟩ ↦ by
        refine Sigma.ext (by dsimp; omega) ?_
        exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl
      right_inv := fun ⟨i, j⟩ ↦ by ext <;> simp }
  rw [← e.tsum_eq]
  have hsig : Summable fun q : Σ n : ℕ, Fin (n + 1) ↦
      (padicBinom t₁ (e q).1 * x ^ (e q).1) * (padicBinom t₂ (e q).2 * x ^ (e q).2) :=
    (e.summable_iff).mpr hpair
  rw [hsig.tsum_sigma]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype]
  have hfin : ∑ b : Fin (n + 1),
      padicBinom t₁ (e ⟨n, b⟩).1 * x ^ (e ⟨n, b⟩).1 *
        (padicBinom t₂ (e ⟨n, b⟩).2 * x ^ (e ⟨n, b⟩).2) =
      ∑ i ∈ Finset.range (n + 1),
        (padicBinom t₁ i * x ^ i) * (padicBinom t₂ (n - i) * x ^ (n - i)) := by
    exact Fin.sum_univ_eq_sum_range (fun i ↦
      (padicBinom t₁ i * x ^ i) * (padicBinom t₂ (n - i) * x ^ (n - i))) (n + 1)
  rw [hfin, ← padicBinom_vandermonde t₁ t₂ n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : x ^ i * x ^ (n - i) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
  calc padicBinom t₁ i * padicBinom t₂ (n - i) * x ^ n
      = padicBinom t₁ i * padicBinom t₂ (n - i) * (x ^ i * x ^ (n - i)) := by rw [hpow]
    _ = padicBinom t₁ i * x ^ i * (padicBinom t₂ (n - i) * x ^ (n - i)) := by ring

/-- Polynomial identity for the coefficient of `X^a Y^b` in `(1 + X + Y + XY)^t`:
`∑_{j = max a b}^{a + b} C(t, j) C(j, b) C(b, a + b - j) = C(t, a) C(t, b)`. -/
private theorem padicBinom_mul_coeff_eq [Fact p.Prime] (t : ℂ_[p]) (a b : ℕ) :
    ∑ j ∈ Finset.Icc (max a b) (a + b),
      padicBinom t j * ((j.choose b * b.choose (a + b - j) : ℕ) : ℂ_[p]) =
      padicBinom t a * padicBinom t b := by
  let binomPoly (k : ℕ) : Polynomial ℚ :=
    Polynomial.C ((k.factorial : ℚ)⁻¹) *
      ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℚ))
  have hbp : ∀ (k : ℕ) (z : ℂ_[p]),
      Polynomial.aeval z (binomPoly k) = padicBinom z k := by
    intro k z
    simp [binomPoly, padicBinom_def, div_eq_inv_mul, map_prod]
  let P : Polynomial ℚ :=
    ∑ j ∈ Finset.Icc (max a b) (a + b),
      binomPoly j * Polynomial.C ((j.choose b * b.choose (a + b - j) : ℕ) : ℚ) -
      binomPoly a * binomPoly b
  have hP_nat : ∀ n : ℕ, P.eval (n : ℚ) = 0 := by
    intro n
    have hbp_nat : ∀ k : ℕ, (binomPoly k).eval (n : ℚ) = (n.choose k : ℚ) := by
      intro k
      simp only [binomPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hdesc : ∏ i ∈ Finset.range k, ((n : ℚ) - (i : ℚ)) = (n.descFactorial k : ℚ) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
          by_cases hkn : k ≤ n
          · rw [Nat.cast_mul, Nat.cast_sub hkn]; ring
          · have h0 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            simp [h0]
      rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, hbp_nat, sub_eq_zero]
    norm_cast
    by_cases hbn : b ≤ n
    · have hterm : ∀ j ∈ Finset.Icc (max a b) (a + b),
          n.choose j * (j.choose b * b.choose (a + b - j)) =
            n.choose b * (b.choose (a + b - j) * (n - b).choose (j - b)) := by
        intro j hj
        have hbj : b ≤ j := (le_max_right a b).trans (Finset.mem_Icc.mp hj).1
        have h1 : n.choose j * j.choose b = n.choose b * (n - b).choose (j - b) := by
          have := Nat.choose_mul (n := n) (k := j) (s := b) hbj
          linarith
        calc n.choose j * (j.choose b * b.choose (a + b - j))
            = (n.choose j * j.choose b) * b.choose (a + b - j) := by ring
          _ = n.choose b * (n - b).choose (j - b) * b.choose (a + b - j) := by rw [h1]
          _ = n.choose b * (b.choose (a + b - j) * (n - b).choose (j - b)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_comm (n.choose a)]
      congr 1
      rw [← Nat.add_sub_of_le hbn, Nat.add_choose_eq, Nat.add_sub_cancel_left]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ b.choose x * (n - b).choose y)]
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left a b)))
        fun x hx hxnot ↦ ?_]
      · symm
        refine Finset.sum_nbij' (fun x ↦ a + b - x) (fun j ↦ a + b - j) ?_ ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro x hx; rw [Finset.mem_range] at hx; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; omega
        · intro x hx
          rw [Finset.mem_range] at hx
          have h1 : a + b - (a + b - x) = x := by omega
          have h2 : a + b - x - b = a - x := by omega
          rw [h1, h2]
      · rw [Finset.mem_range] at hx hxnot
        rw [Nat.choose_eq_zero_of_lt (by omega : b < x), zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < b), mul_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hbj : b ≤ j := (le_max_right a b).trans (Finset.mem_Icc.mp hj).1
      rw [Nat.choose_eq_zero_of_lt (by omega : n < j), zero_mul]
  have hP0 : P = 0 := by
    by_contra hne
    have hinf : Set.Infinite {x : ℚ | P.IsRoot x} :=
      Set.infinite_of_injective_forall_mem Nat.cast_injective fun n ↦ hP_nat n
    exact hinf (Polynomial.finite_setOfPred_isRoot hne)
  have heval := congrArg (Polynomial.aeval t) hP0
  simp only [P, map_sub, map_sum, map_mul, map_zero, Polynomial.aeval_C, hbp, sub_eq_zero] at heval
  simpa using heval

/-- Expansion of `(x + y + x * y)^j` into monomials `x^a y^b`. -/
private theorem add_add_mul_pow_eq [Fact p.Prime] (x y : ℂ_[p]) (j : ℕ) :
    (x + y + x * y) ^ j =
      ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1),
        if j ≤ a + b then ((j.choose b * b.choose (a + b - j) : ℕ) : ℂ_[p]) * x ^ a * y ^ b
        else 0 := by
  have h1 : x + y + x * y = y * (1 + x) + x := by ring
  rw [h1, add_pow]
  have hinner : ∀ b ∈ Finset.range (j + 1),
      (y * (1 + x)) ^ b * x ^ (j - b) * (j.choose b : ℂ_[p]) =
        ∑ m ∈ Finset.range (b + 1),
          ((j.choose b * b.choose m : ℕ) : ℂ_[p]) * x ^ (j - b + m) * y ^ b := by
    intro b _
    rw [mul_pow, add_comm (1 : ℂ_[p]) x, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [one_pow, mul_one, Nat.cast_mul, pow_add]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbj : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun a ↦ a + b - j) (fun m ↦ j - b + m) ?_ ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_filter, Finset.mem_range] at ha; rw [Finset.mem_range]; omega
  · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_filter, Finset.mem_range]; omega
  · intro a ha; rw [Finset.mem_filter, Finset.mem_range] at ha; omega
  · intro m hm; rw [Finset.mem_range] at hm; omega
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have : j - b + (a + b - j) = a := by omega
    rw [this]

/-- Base multiplicativity: `((1 + x)(1 + y))^t = (1 + x)^t * (1 + y)^t`. -/
theorem oneAddPow_mul [hp : Fact p.Prime] {x y t : ℂ_[p]}
    (hx : ‖x‖ ≤ (teichmullerConductor p : ℝ)⁻¹)
    (hy : ‖y‖ ≤ (teichmullerConductor p : ℝ)⁻¹)
    (ht : ‖t‖ < padicPowerRadius p) :
    oneAddPow (x + y + x * y) t = oneAddPow x t * oneAddPow y t := by
  let f : ℕ × (ℕ × ℕ) → ℂ_[p] := fun ⟨j, a, b⟩ ↦
    if max a b ≤ j ∧ j ≤ a + b then
      padicBinom t j * ((j.choose b * b.choose (a + b - j) : ℕ) : ℂ_[p]) * x ^ a * y ^ b
    else 0
  have hq_pos : (0 : ℝ) < teichmullerConductor p := by
    exact_mod_cast teichmullerConductor_pos (p := p)
  have hq_ge : (2 : ℝ) ≤ teichmullerConductor p := by
    have : 2 ≤ teichmullerConductor p := by
      rw [teichmullerConductor_def]
      split_ifs
      · decide
      · exact hp.out.two_le
    exact_mod_cast this
  set ρ := max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) / (teichmullerConductor p : ℝ)
  set θ := max ρ (teichmullerConductor p : ℝ)⁻¹
  have hθ0 : 0 ≤ θ := le_trans (by positivity) (le_max_left _ _)
  have hθ1 : θ < 1 := max_lt (max_norm_mul_rpow_div_conductor_lt_one ht)
    (inv_lt_one_of_one_lt₀ (by linarith))
  have hf_bound : ∀ u : ℕ × (ℕ × ℕ), ‖f u‖ ≤ max ‖t‖ 1 * θ ^ (u.2.1 + u.2.2) := by
    rintro ⟨j, a, b⟩
    dsimp only [f]
    split_ifs with hcond
    · obtain ⟨hmax, hsum⟩ := hcond
      have hnat : ‖((j.choose b * b.choose (a + b - j) : ℕ) : ℂ_[p])‖ ≤ 1 :=
        norm_natCast_le_one_aux _
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      have hxy : ‖x‖ ^ a * ‖y‖ ^ b ≤ ((teichmullerConductor p : ℝ)⁻¹) ^ (a + b) := by
        rw [pow_add]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx a)
          (pow_le_pow_left₀ (norm_nonneg _) hy b) (by positivity) (by positivity)
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0; subst hb0
        simp
      · have hbin := norm_padicBinom_le_max (p := p) (t := t) hj
        have hbin' : ‖padicBinom t j‖ ≤ max ‖t‖ 1 * (ρ * (teichmullerConductor p : ℝ)) ^ j := by
          have hρq : ρ * (teichmullerConductor p : ℝ) =
              max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := div_mul_cancel₀ _ hq_pos.ne'
          rw [hρq]
          have hge1 : 1 ≤ max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := by
            have h1 : (1 : ℝ) ≤ max ‖t‖ 1 := le_max_right _ _
            have h2 : (1 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) :=
              Real.one_le_rpow (by exact_mod_cast hp.out.one_lt.le) (by
                have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
                positivity)
            nlinarith
          have hpow : (max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ (j - 1) ≤
              (max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ j :=
            pow_le_pow_right₀ hge1 (Nat.sub_le j 1)
          have htmax : ‖t‖ ≤ max ‖t‖ 1 := le_max_left _ _
          calc ‖padicBinom t j‖
              ≤ ‖t‖ * (max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ (j - 1) := hbin
            _ ≤ max ‖t‖ 1 * (max ‖t‖ 1 * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ j := by gcongr
        have hpow_comb : (ρ * (teichmullerConductor p : ℝ)) ^ j *
            ((teichmullerConductor p : ℝ)⁻¹) ^ (a + b) ≤ θ ^ (a + b) := by
          rw [show a + b = j + (a + b - j) by omega, pow_add, mul_pow]
          have hcancel : (teichmullerConductor p : ℝ) ^ j *
              ((teichmullerConductor p : ℝ)⁻¹) ^ j = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow]
          calc ρ ^ j * (teichmullerConductor p : ℝ) ^ j *
                (((teichmullerConductor p : ℝ)⁻¹) ^ j *
                  ((teichmullerConductor p : ℝ)⁻¹) ^ (a + b - j))
              = ρ ^ j * ((teichmullerConductor p : ℝ)⁻¹) ^ (a + b - j) *
                  ((teichmullerConductor p : ℝ) ^ j * ((teichmullerConductor p : ℝ)⁻¹) ^ j) := by
                ring
            _ = ρ ^ j * ((teichmullerConductor p : ℝ)⁻¹) ^ (a + b - j) := by rw [hcancel, mul_one]
            _ ≤ θ ^ j * θ ^ (a + b - j) := by
                gcongr
                · exact le_max_left _ _
                · exact le_max_right _ _
            _ = θ ^ (j + (a + b - j)) := by rw [← pow_add]
        calc ‖padicBinom t j‖ * ‖((j.choose b * b.choose (a + b - j) : ℕ) : ℂ_[p])‖ *
              ‖x‖ ^ a * ‖y‖ ^ b
            ≤ ‖padicBinom t j‖ * 1 * (‖x‖ ^ a * ‖y‖ ^ b) := by
              rw [mul_assoc (‖padicBinom t j‖ * _)]; gcongr
          _ = ‖padicBinom t j‖ * (‖x‖ ^ a * ‖y‖ ^ b) := by ring
          _ ≤ (max ‖t‖ 1 * (ρ * (teichmullerConductor p : ℝ)) ^ j) *
                ((teichmullerConductor p : ℝ)⁻¹) ^ (a + b) := by gcongr
          _ = max ‖t‖ 1 * ((ρ * (teichmullerConductor p : ℝ)) ^ j *
                ((teichmullerConductor p : ℝ)⁻¹) ^ (a + b)) := by ring
          _ ≤ max ‖t‖ 1 * θ ^ (a + b) := by gcongr
    · rw [norm_zero]; positivity
  have hsf : Summable f := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ ↦ max ‖t‖ 1 * θ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul (max ‖t‖ 1)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    rw [Filter.eventually_cofinite]
    refine ((Finset.range (2 * N) ×ˢ (Finset.range N ×ˢ Finset.range N) :
        Finset (ℕ × (ℕ × ℕ))).finite_toSet).subset fun u hu ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    by_contra hnot
    apply hu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_cases hcond : max u.2.1 u.2.2 ≤ u.1 ∧ u.1 ≤ u.2.1 + u.2.2
    · have hab : N ≤ u.2.1 + u.2.2 := by omega
      have hlt := hN (u.2.1 + u.2.2) hab
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact (hf_bound u).trans_lt hlt
    · have hf0 : f u = 0 := by
        rcases u with ⟨j, a, b⟩
        dsimp only [f]
        exact ite_eq_right fun h ↦ (hcond h).elim
      rw [hf0, norm_zero]
      exact hε
  have h1 : ∑' u, f u = oneAddPow (x + y + x * y) t := by
    rw [hsf.tsum_prod, oneAddPow_def]
    refine tsum_congr fun j ↦ ?_
    rw [add_add_mul_pow_eq, Finset.mul_sum]
    have hfin : ∀ ab : ℕ × ℕ, ab ∉ (Finset.range (j + 1) ×ˢ Finset.range (j + 1)) →
        f (j, ab) = 0 := by
      rintro ⟨a, b⟩ hab
      simp only [Finset.mem_product, Finset.mem_range] at hab
      have hcond : ¬ (max a b ≤ j ∧ j ≤ a + b) := by omega
      dsimp only [f]
      exact ite_eq_right fun h ↦ (hcond h).elim
    rw [tsum_eq_sum hfin, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_range] at ha hb
    dsimp only [f]
    split_ifs with h1' h2'
    · ring
    · omega
    · omega
    · simp
  have h2 : ∑' u, f u = oneAddPow x t * oneAddPow y t := by
    have hswap : (∑' u, f u) = ∑' ab : ℕ × ℕ, ∑' j : ℕ, f (j, ab) := by
      rw [← (Equiv.prodComm (ℕ × ℕ) ℕ).tsum_eq f]
      exact (hsf.comp_injective (Equiv.prodComm (ℕ × ℕ) ℕ).injective).tsum_prod
    rw [hswap]
    have hpair : ∀ ab : ℕ × ℕ, (∑' j : ℕ, f (j, ab)) =
        (padicBinom t ab.1 * x ^ ab.1) * (padicBinom t ab.2 * y ^ ab.2) := by
      rintro ⟨a, b⟩
      have hfin : ∀ j : ℕ, j ∉ Finset.Icc (max a b) (a + b) → f (j, (a, b)) = 0 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        dsimp only [f]
        exact ite_eq_right fun h ↦ (hj h).elim
      rw [tsum_eq_sum hfin]
      have hterm : ∀ j ∈ Finset.Icc (max a b) (a + b),
          f (j, (a, b)) =
            (padicBinom t j * ((j.choose b * b.choose (a + b - j) : ℕ) : ℂ_[p])) *
              (x ^ a * y ^ b) := by
        intro j hj
        dsimp only [f]
        have hhj : max a b ≤ j ∧ j ≤ a + b := Finset.mem_Icc.mp hj
        simp only [hhj, and_self, ↓reduceIte]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, padicBinom_mul_coeff_eq]
      ring
    exact (tsum_congr hpair).trans (summable_prod_mul_of_summable
      (summable_oneAddPow_term hx ht) (summable_oneAddPow_term hy ht)).2.symm
  exact h1.symm.trans h2

theorem oneAddPow_neg_right [Fact p.Prime] {x t : ℂ_[p]}
    (hx : ‖x‖ ≤ (teichmullerConductor p : ℝ)⁻¹) (ht : ‖t‖ < padicPowerRadius p) :
    oneAddPow x (-t) = (oneAddPow x t)⁻¹ := by
  have hnt : ‖-t‖ < padicPowerRadius p := by rwa [norm_neg]
  have hmul := oneAddPow_add hx ht hnt
  rw [add_neg_cancel, oneAddPow_zero_right] at hmul
  exact eq_inv_of_mul_eq_one_right hmul.symm

theorem oneAddPow_intCast [Fact p.Prime] {x : ℂ_[p]}
    (hx : ‖x‖ ≤ (teichmullerConductor p : ℝ)⁻¹) (m : ℤ) :
    oneAddPow x (m : ℂ_[p]) = (1 + x) ^ m := by
  cases m with
  | ofNat n =>
    simp [oneAddPow_natCast]
  | negSucc n =>
    have hn : ‖((n + 1 : ℕ) : ℂ_[p])‖ < padicPowerRadius p :=
      (norm_natCast_le_one_aux (n + 1)).trans_lt one_lt_padicPowerRadius
    have hcast : (Int.negSucc n : ℂ_[p]) = -((n + 1 : ℕ) : ℂ_[p]) := by
      simp [Int.negSucc_eq]
    rw [hcast, oneAddPow_neg_right hx hn, oneAddPow_natCast, zpow_negSucc]

/-! ### 3. The `p`-adic Power `⟨a⟩^t` (`PadicComplex.diamondPow`) -/

/-- The `p`-adic power `⟨a⟩^t = (1 + (⟨a⟩ - 1))^t` for `p ∤ a` (and `0` if `p ∣ a`). -/
noncomputable def diamondPow (p : ℕ) [Fact p.Prime] (a : ℤ) (t : ℂ_[p]) : ℂ_[p] :=
  if (p : ℤ) ∣ a then 0 else oneAddPow (diamondBracket p a - 1) t

/-- Unfolding lemma for `PadicComplex.diamondPow`. -/
theorem diamondPow_def [Fact p.Prime] (a : ℤ) (t : ℂ_[p]) :
    diamondPow p a t =
      if (p : ℤ) ∣ a then 0 else oneAddPow (diamondBracket p a - 1) t := by rfl

theorem diamondPow_eq_zero_of_dvd [Fact p.Prime] {a : ℤ} (ha : (p : ℤ) ∣ a) (t : ℂ_[p]) :
    diamondPow p a t = 0 := by
  simp [diamondPow_def, ha]

theorem diamondPow_of_not_dvd [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) (t : ℂ_[p]) :
    diamondPow p a t = oneAddPow (diamondBracket p a - 1) t := by
  simp [diamondPow_def, ha]

theorem diamondPow_zero_right [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    diamondPow p a 0 = 1 := by
  rw [diamondPow_of_not_dvd ha, oneAddPow_zero_right]

theorem diamondPow_one_right [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    diamondPow p a 1 = diamondBracket p a := by
  rw [diamondPow_of_not_dvd ha, oneAddPow_one_right, add_sub_cancel]

theorem diamondPow_intCast [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) (m : ℤ) :
    diamondPow p a (m : ℂ_[p]) = (diamondBracket p a) ^ m := by
  rw [diamondPow_of_not_dvd ha, oneAddPow_intCast (norm_diamondBracket_sub_one_le ha),
    add_sub_cancel]

theorem diamondPow_natCast [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) (n : ℕ) :
    diamondPow p a (n : ℂ_[p]) = (diamondBracket p a) ^ n := by
  simpa using diamondPow_intCast ha (n : ℤ)

theorem diamondPow_add [Fact p.Prime] (a : ℤ) {t₁ t₂ : ℂ_[p]}
    (ht₁ : ‖t₁‖ < padicPowerRadius p) (ht₂ : ‖t₂‖ < padicPowerRadius p) :
    diamondPow p a (t₁ + t₂) = diamondPow p a t₁ * diamondPow p a t₂ := by
  by_cases ha : (p : ℤ) ∣ a
  · simp [diamondPow_eq_zero_of_dvd ha]
  · rw [diamondPow_of_not_dvd ha, diamondPow_of_not_dvd ha, diamondPow_of_not_dvd ha]
    exact oneAddPow_add (norm_diamondBracket_sub_one_le ha) ht₁ ht₂

theorem diamondPow_neg_right [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) {t : ℂ_[p]}
    (ht : ‖t‖ < padicPowerRadius p) :
    diamondPow p a (-t) = (diamondPow p a t)⁻¹ := by
  rw [diamondPow_of_not_dvd ha, diamondPow_of_not_dvd ha]
  exact oneAddPow_neg_right (norm_diamondBracket_sub_one_le ha) ht

theorem diamondPow_one_sub [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) {s : ℂ_[p]}
    (hs : ‖s‖ < padicPowerRadius p) :
    diamondPow p a (1 - s) = diamondBracket p a * diamondPow p a (-s) := by
  have h1 : ‖(1 : ℂ_[p])‖ < padicPowerRadius p := by rw [norm_one]; exact one_lt_padicPowerRadius
  have hns : ‖-s‖ < padicPowerRadius p := by rwa [norm_neg]
  rw [sub_eq_add_neg, diamondPow_add a h1 hns, diamondPow_one_right ha]

theorem diamondPow_mul [hp : Fact p.Prime] (a b : ℤ) {t : ℂ_[p]}
    (ht : ‖t‖ < padicPowerRadius p) :
    diamondPow p (a * b) t = diamondPow p a t * diamondPow p b t := by
  by_cases ha : (p : ℤ) ∣ a
  · rw [diamondPow_eq_zero_of_dvd (dvd_mul_of_dvd_left ha b), diamondPow_eq_zero_of_dvd ha,
      zero_mul]
  · by_cases hb : (p : ℤ) ∣ b
    · rw [diamondPow_eq_zero_of_dvd (dvd_mul_of_dvd_right hb a), diamondPow_eq_zero_of_dvd hb,
        mul_zero]
    · have hab : ¬ (p : ℤ) ∣ a * b := fun h ↦
        ((Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd h).elim ha hb
      rw [diamondPow_of_not_dvd hab, diamondPow_of_not_dvd ha, diamondPow_of_not_dvd hb]
      have hid : diamondBracket p (a * b) - 1 =
          (diamondBracket p a - 1) + (diamondBracket p b - 1) +
            (diamondBracket p a - 1) * (diamondBracket p b - 1) := by
        rw [diamondBracket_mul]; ring
      rw [hid]
      exact oneAddPow_mul (norm_diamondBracket_sub_one_le ha)
        (norm_diamondBracket_sub_one_le hb) ht

theorem diamondPow_neg_base [Fact p.Prime] (a : ℤ) (t : ℂ_[p]) :
    diamondPow p (-a) t = diamondPow p a t := by
  by_cases ha : (p : ℤ) ∣ a
  · rw [diamondPow_eq_zero_of_dvd (dvd_neg.mpr ha), diamondPow_eq_zero_of_dvd ha]
  · have hna : ¬ (p : ℤ) ∣ -a := mt dvd_neg.mp ha
    rw [diamondPow_of_not_dvd hna, diamondPow_of_not_dvd ha, diamondBracket_neg]

theorem norm_diamondPow_eq_one [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) {t : ℂ_[p]}
    (ht : ‖t‖ < padicPowerRadius p) :
    ‖diamondPow p a t‖ = 1 := by
  rw [diamondPow_of_not_dvd ha]
  exact norm_oneAddPow_eq_one (norm_diamondBracket_sub_one_le ha) ht

/-- Ratio formula for congruent integers modulo a multiple `F` of `q`:
`⟨a⟩^t = ⟨b⟩^t * (1 + (a - b) / b)^t`. -/
theorem diamondPow_eq_mul_oneAddPow [Fact p.Prime] {a b F : ℤ}
    (hF : (teichmullerConductor p : ℤ) ∣ F) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b)
    (hab : F ∣ a - b) {t : ℂ_[p]} (ht : ‖t‖ < padicPowerRadius p) :
    diamondPow p a t =
      diamondPow p b t * oneAddPow (((a : ℂ_[p]) - (b : ℂ_[p])) / (b : ℂ_[p])) t := by
  have hb0 : (b : ℂ_[p]) ≠ 0 := by
    intro h0
    have : b = 0 := by exact_mod_cast h0
    subst this; exact hb (dvd_zero _)
  have hnb : ‖(b : ℂ_[p])‖ = 1 := by
    have hcast : (b : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (b : ℚ_[p]) := by rw [map_intCast]
    rw [hcast, norm_algebraMap']
    have hnat : ‖(b : ℚ_[p])‖ = ‖(b.natAbs : ℚ_[p])‖ := by
      cases Int.natAbs_eq b with
      | inl h =>
        have h' : (b : ℚ_[p]) = (b.natAbs : ℚ_[p]) := by
          simpa using congrArg (Int.cast (R := ℚ_[p])) h
        rw [h']
      | inr h =>
        have h' : (b : ℚ_[p]) = -(b.natAbs : ℚ_[p]) := by
          simpa using congrArg (Int.cast (R := ℚ_[p])) h
        rw [h', norm_neg]
    rw [hnat]
    have hb_ne : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by rintro rfl; exact hb (dvd_zero _))
    rw [Padic.norm_natCast_eq_zpow hb_ne]
    have hv : padicValNat p b.natAbs = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hb (Int.natCast_dvd.mpr hdvd)
    simp [hv]
  have hnx : ‖((a : ℂ_[p]) - (b : ℂ_[p])) / (b : ℂ_[p])‖ ≤ (teichmullerConductor p : ℝ)⁻¹ := by
    rw [norm_div, hnb, div_one]
    obtain ⟨k, hk⟩ := hF.trans hab
    have hcast : (a : ℂ_[p]) - (b : ℂ_[p]) = (teichmullerConductor p : ℂ_[p]) * (k : ℂ_[p]) := by
      have : a - b = (teichmullerConductor p : ℤ) * k := hk
      exact_mod_cast this
    rw [hcast, norm_mul, norm_teichmullerConductor]
    have hk1 : ‖(k : ℂ_[p])‖ ≤ 1 := norm_intCast_le_one_aux k
    have hq0 : (0 : ℝ) ≤ (teichmullerConductor p : ℝ)⁻¹ := by positivity
    nlinarith
  have hrat : diamondBracket p a =
      diamondBracket p b * (1 + ((a : ℂ_[p]) - (b : ℂ_[p])) / (b : ℂ_[p])) := by
    have hdiv := diamondBracket_div_eq_of_dvd hF ha hb hab
    have hdb0 : diamondBracket p b ≠ 0 := by
      intro h0
      have := norm_diamondBracket_eq_one hb
      rw [h0, norm_zero] at this
      norm_num at this
    rw [div_eq_iff hdb0] at hdiv
    rw [hdiv]
    field_simp
    ring
  rw [diamondPow_of_not_dvd ha, diamondPow_of_not_dvd hb]
  have hid : diamondBracket p a - 1 =
      (diamondBracket p b - 1) + ((a : ℂ_[p]) - (b : ℂ_[p])) / (b : ℂ_[p]) +
        (diamondBracket p b - 1) * (((a : ℂ_[p]) - (b : ℂ_[p])) / (b : ℂ_[p])) := by
    rw [hrat]; ring
  rw [hid]
  exact oneAddPow_mul (norm_diamondBracket_sub_one_le hb) hnx ht

/-- Non-vanishing of `1 - ω(2)^(1-i) * ⟨2⟩^(1-s)` for odd `p`, `‖s‖ < R_p`, and `s ≠ 1`. -/
theorem one_sub_teichmuller_two_mul_diamondPow_ne_zero [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (i : ℤ) {s : ℂ_[p]} (hs : ‖s‖ < padicPowerRadius p) (hs1 : s ≠ 1) :
    1 - (teichmullerDirichletChar p (2 : ZMod (teichmullerConductor p))) ^ (1 - i) *
      diamondPow p 2 (1 - s) ≠ 0 := by
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have : p ∣ 2 := Int.ofNat_dvd.mp h
    have := Nat.le_of_dvd (by decide) this
    have := hp.out.two_le
    omega
  have h1s : ‖1 - s‖ < padicPowerRadius p :=
    (norm_sub_le_max_aux 1 s).trans_lt
      (max_lt (by rw [norm_one]; exact one_lt_padicPowerRadius) hs)
  set ζ := (teichmullerDirichletChar p (2 : ZMod (teichmullerConductor p))) ^ (1 - i)
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_zpow]
    have h2' : teichmullerDirichletChar p (2 : ZMod (teichmullerConductor p)) =
        teichmullerDirichletChar p ((2 : ℤ) : ZMod (teichmullerConductor p)) := by simp
    rw [h2', norm_teichmullerDirichletChar_eq_one h2, one_zpow]
  have hdiff_lt : ‖diamondPow p 2 (1 - s) - 1‖ < 1 := by
    rw [diamondPow_of_not_dvd h2]
    refine (norm_oneAddPow_sub_one_le (norm_diamondBracket_sub_one_le h2) h1s).trans_lt ?_
    have hq : (0 : ℝ) < teichmullerConductor p := by
      exact_mod_cast teichmullerConductor_pos (p := p)
    calc ‖1 - s‖ * ‖diamondBracket p 2 - 1‖
        ≤ ‖1 - s‖ * (teichmullerConductor p : ℝ)⁻¹ := by
          gcongr; exact norm_diamondBracket_sub_one_le h2
      _ < (teichmullerConductor p : ℝ) * (teichmullerConductor p : ℝ)⁻¹ := by
          gcongr; exact h1s.trans padicPowerRadius_lt_conductor
      _ = 1 := mul_inv_cancel₀ hq.ne'
  by_cases hζ1 : ζ = 1
  · rw [hζ1, one_mul]
    intro h0
    have heq : diamondPow p 2 (1 - s) = 1 := by linear_combination -h0
    have hnorm := norm_oneAddPow_sub_one_eq (norm_diamondBracket_sub_one_le h2) h1s
    rw [← diamondPow_of_not_dvd h2, heq, sub_self, norm_zero] at hnorm
    have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hd0 : diamondBracket p 2 - 1 ≠ 0 := sub_ne_zero.mpr (diamondBracket_two_ne_one hp2)
    have hpos : 0 < ‖1 - s‖ * ‖diamondBracket p 2 - 1‖ :=
      mul_pos (norm_pos_iff.mpr h1s0) (norm_pos_iff.mpr hd0)
    linarith
  · have hζ_sub_norm : ‖1 - ζ‖ = 1 := by
      have h2z : IsUnit ((2 : ℤ) : ZMod p) :=
        (ZMod.isUnit_intCast_iff_isCoprime 2 p).mpr
          ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr h2)
      let u : (ZMod p)ˣ := h2z.unit ^ (1 - i)
      let emb : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
      have hu : ζ = emb (ZMod.teichmullerChar p (u : ZMod p)) := by
        have h2c : (2 : ZMod (teichmullerConductor p)) =
            ((2 : ℤ) : ZMod (teichmullerConductor p)) := by simp
        change (teichmullerDirichletChar p (2 : ZMod (teichmullerConductor p))) ^ (1 - i) = _
        rw [h2c, teichmullerDirichletChar_intCast_of_ne_two hp2]
        change (emb (ZMod.teichmullerChar p ((2 : ℤ) : ZMod p))) ^ (1 - i) = _
        have hunit_val : ZMod.teichmullerChar p (u : ZMod p) =
            ((ZMod.teichmullerChar p).toUnitHom h2z.unit ^ (1 - i) : ℤ_[p]ˣ) := by
          rw [← map_zpow, MulChar.coe_toUnitHom]
        rw [hunit_val]
        let v : ℤ_[p]ˣ := (ZMod.teichmullerChar p).toUnitHom h2z.unit
        have h1 : emb ((v ^ (1 - i) : ℤ_[p]ˣ) : ℤ_[p]) = (emb (v : ℤ_[p])) ^ (1 - i) := by
          have hhom : Units.map (emb : ℤ_[p] →* ℂ_[p]) (v ^ (1 - i)) =
              (Units.map (emb : ℤ_[p] →* ℂ_[p]) v) ^ (1 - i) := map_zpow _ v (1 - i)
          have hval : ((Units.map (emb : ℤ_[p] →* ℂ_[p]) (v ^ (1 - i)) : ℂ_[p]ˣ) : ℂ_[p]) =
              (((Units.map (emb : ℤ_[p] →* ℂ_[p]) v) ^ (1 - i) : ℂ_[p]ˣ) : ℂ_[p]) :=
            congrArg Units.val hhom
          rw [Units.coe_map, MonoidHom.coe_ofClass, Units.val_zpow_eq_zpow_val, Units.coe_map,
            MonoidHom.coe_ofClass] at hval
          exact hval
        rw [h1]
        have h2_eq : (v : ℤ_[p]) = ZMod.teichmullerChar p ((2 : ℤ) : ZMod p) := by
          simp [v]
        rw [h2_eq]
      have hu1 : (u : ZMod p) ≠ 1 := by
        intro h
        apply hζ1
        rw [hu, h, map_one, map_one]
      have hres : PadicInt.toZMod ((1 : ℤ_[p]) - ZMod.teichmullerChar p (u : ZMod p)) ≠ 0 := by
        rw [map_sub, map_one, ZMod.toZMod_teichmullerChar]
        exact sub_ne_zero.mpr hu1.symm
      have hn : ‖((1 : ℤ_[p]) - ZMod.teichmullerChar p (u : ZMod p))‖ = 1 := by
        have hnotlt : ¬ ‖((1 : ℤ_[p]) - ZMod.teichmullerChar p (u : ZMod p))‖ < 1 := by
          rw [PadicInt.norm_lt_one_iff_dvd]
          intro hdvd
          apply hres
          have hmem : (1 : ℤ_[p]) - ZMod.teichmullerChar p (u : ZMod p) ∈
              IsLocalRing.maximalIdeal ℤ_[p] := by
            rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
            exact hdvd
          rw [← PadicInt.ker_toZMod] at hmem
          exact hmem
        exact le_antisymm ((1 : ℤ_[p]) - ZMod.teichmullerChar p (u : ZMod p)).norm_le_one
          (not_lt.mp hnotlt)
      rw [hu, ← map_one emb, ← map_sub emb]
      have hemb : ‖emb ((1 : ℤ_[p]) - ZMod.teichmullerChar p (u : ZMod p))‖ =
          ‖((1 : ℤ_[p]) - ZMod.teichmullerChar p (u : ZMod p))‖ := by
        change ‖algebraMap ℚ_[p] ℂ_[p] (((1 : ℤ_[p]) - ZMod.teichmullerChar p (u : ZMod p) :
          ℤ_[p]) : ℚ_[p])‖ = _
        rw [norm_algebraMap', PadicInt.norm_def]
      rw [hemb, hn]
    have hsplit : 1 - ζ * diamondPow p 2 (1 - s) =
        (1 - ζ) + (-(ζ * (diamondPow p 2 (1 - s) - 1))) := by ring
    rw [hsplit]
    have hlt : ‖-(ζ * (diamondPow p 2 (1 - s) - 1))‖ < ‖1 - ζ‖ := by
      rw [norm_neg, norm_mul, hζ_norm, one_mul, hζ_sub_norm]
      exact hdiff_lt
    have hnorm : ‖(1 - ζ) + (-(ζ * (diamondPow p 2 (1 - s) - 1)))‖ = 1 := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
        hζ_sub_norm]
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm

end PadicComplex
