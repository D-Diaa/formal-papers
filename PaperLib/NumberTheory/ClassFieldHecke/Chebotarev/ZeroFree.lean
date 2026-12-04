/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeZeroDensity
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta

/-!
# Fejér kernel inequality, local zero counts, and classical zero-free region for `ζ_K`

This module establishes the analytic prerequisites for the Deuring–Heilbronn zero-repulsion
theorem and effective Chebotarev least-prime theorem:

* `fejer_sum_nonneg`, `fejer_weighted_nonneg`, `fejer_weighted_bound`: pure-algebraic
  Fejér–Poisson kernel positivity on the closed unit disk `‖z‖ ≤ 1`.
* `hasSum_neg_logDeriv_heckeL_one` and the trigonometric positivity inequalities
  `neg_re_logDeriv_heckeL_one_nonneg`, `neg_re_logDeriv_heckeL_one_add_nonneg`, and
  `three_four_one_neg_re_logDeriv_heckeL_one` for `ζ_K = heckeL 1`.
* `heckeZeroBall` and `sum_heckeZeroMult_ball_le`: local zero-count bound inside any disk
  `‖1 + i u - ρ‖ ≤ R` of radius `0 < R ≤ α`.
* `zeroFree_heckeL_one_of_im_ne_zero`, `heckeZeroMult_one_eq_one_of_zeroFree`, and
  `unique_zero_in_zeroFree_heckeL_one`: the classical zero-free region
  `1 - β > 1 / (20000 * logConductorHeight 1 γ)` for `ζ_K`, with at most one simple real
  exceptional zero.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField Set Topology
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace TauCeti.LFunctions

/-! ### 1. Pure-algebraic Fejér kernel inequality on the closed unit disk -/

/-- The unnormalized degree-`m` Fejér trigonometric sum
`F_m(θ) = (m + 1) + 2 ∑_{k=1}^m (m + 1 - k) cos (k θ)`. -/
private def fejerTrig (m : ℕ) (θ : ℝ) : ℝ :=
  ((m : ℝ) + 1) +
    2 * ∑ k ∈ Finset.Icc 1 m, (((m : ℝ) + 1) - (k : ℝ)) * Real.cos ((k : ℝ) * θ)

private theorem fejerTrig_eq_normSq (m : ℕ) (θ : ℝ) :
    fejerTrig m θ =
      Complex.normSq (∑ j ∈ Finset.range (m + 1), Complex.exp (((j : ℝ) * θ : ℂ) * I)) := by
  induction m with
  | zero =>
    simp [fejerTrig]
  | succ m ih =>
    set S : ℂ := ∑ j ∈ Finset.range (m + 1), Complex.exp (((j : ℝ) * θ : ℂ) * I)
    set w : ℂ := Complex.exp ((((m + 1 : ℕ) : ℝ) * θ : ℂ) * I)
    have hS_succ : ∑ j ∈ Finset.range (m + 2), Complex.exp (((j : ℝ) * θ : ℂ) * I) = S + w := by
      rw [Finset.sum_range_succ]
    have hw_sq : Complex.normSq w = 1 := by
      rw [Complex.normSq_eq_norm_sq]
      dsimp only [w]
      rw [show ((((m + 1 : ℕ) : ℝ) * θ : ℂ) * I) = ((((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * I by
        push_cast; rfl, Complex.norm_exp_ofReal_mul_I]
      norm_num
    have hnormSq_add : Complex.normSq (S + w) =
        Complex.normSq S + Complex.normSq w + 2 * (S * conj w).re :=
      Complex.normSq_add S w
    have hcross : (S * conj w).re =
        ∑ k ∈ Finset.Icc 1 (m + 1), Real.cos ((k : ℝ) * θ) := by
      have hw_conj : conj w = Complex.exp (-((((m + 1 : ℕ) : ℝ) * θ : ℂ) * I)) := by
        dsimp only [w]
        rw [← Complex.exp_conj]
        congr 1
        simp [Complex.conj_ofReal]
      rw [hw_conj, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_bij (fun j _ ↦ m + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt : j < m + 1 := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h₁ : j₁ < m + 1 := Finset.mem_range.mp hj₁
        have h₂ : j₂ < m + 1 := Finset.mem_range.mp hj₂
        omega
      · intro k hk
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact ⟨m + 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hlt : j < m + 1 := Finset.mem_range.mp hj
        rw [← Complex.exp_add]
        have hexp : (((j : ℝ) * θ : ℂ) * I) + -((((m + 1 : ℕ) : ℝ) * θ : ℂ) * I) =
            (((-((m + 1 - j : ℕ) : ℝ) * θ : ℝ) : ℂ) * I) := by
          have hcast : ((m + 1 - j : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (j : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          rw [hcast]
          push_cast
          ring
        rw [hexp, Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg]
    have hfejer_step : fejerTrig (m + 1) θ =
        fejerTrig m θ + 1 + 2 * ∑ k ∈ Finset.Icc 1 (m + 1), Real.cos ((k : ℝ) * θ) := by
      unfold fejerTrig
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      have hsplit : ∑ k ∈ Finset.Icc 1 m,
          (((m + 1 : ℕ) : ℝ) + 1 - (k : ℝ)) * Real.cos ((k : ℝ) * θ) =
          (∑ k ∈ Finset.Icc 1 m, (((m : ℝ) + 1) - (k : ℝ)) * Real.cos ((k : ℝ) * θ)) +
            ∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * θ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
      rw [hsplit]
      push_cast
      ring
    rw [hS_succ, hnormSq_add, hw_sq, hcross, hfejer_step, ih]

private theorem fejerTrig_nonneg (m : ℕ) (θ : ℝ) : 0 ≤ fejerTrig m θ := by
  rw [fejerTrig_eq_normSq]
  exact Complex.normSq_nonneg _

/-- Telescoping double Abel summation:
`∑_{m=0}^{N-1} (a_m - 2 a_{m+1} + a_{m+2}) (m + 1) = a_0 - (N + 1) a_N + N a_{N+1}`. -/
private theorem sum_second_diff_mul_succ (a : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, (a m - 2 * a (m + 1) + a (m + 2)) * ((m : ℝ) + 1) =
      a 0 - ((N : ℝ) + 1) * a N + (N : ℝ) * a (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Pure-algebraic Fejér–Poisson kernel inequality**: for any `K : ℕ` and any `z : ℂ` with
`‖z‖ ≤ 1`,
`0 ≤ 1 + 2 ∑_{k=1}^K (1 - k / (K + 1)) Re(z^k)`. -/
theorem fejer_sum_nonneg (K : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 K, (1 - (k : ℝ) / ((K : ℝ) + 1)) * (z ^ k).re := by
  by_cases hz0 : z = 0
  · subst hz0
    have hzero : ∑ k ∈ Finset.Icc 1 K,
        (1 - (k : ℝ) / ((K : ℝ) + 1)) * ((0 : ℂ) ^ k).re = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : k ≠ 0 := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      simp [zero_pow hk1]
    rw [hzero]
    norm_num
  set r : ℝ := ‖z‖
  set θ : ℝ := z.arg
  have hr_nn : 0 ≤ r := norm_nonneg z
  have hpow_re : ∀ k : ℕ, (z ^ k).re = r ^ k * Real.cos ((k : ℝ) * θ) := fun k ↦ by
    have hz_polar : z = (r : ℂ) * Complex.exp ((θ : ℂ) * I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    have hzk : z ^ k = ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * I) := by
      conv_lhs => rw [hz_polar]
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [hzk, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  let a : ℕ → ℝ := fun k ↦ if k ≤ K then (1 - (k : ℝ) / ((K : ℝ) + 1)) * r ^ k else 0
  have ha0 : a 0 = 1 := by simp [a]
  have haK1 : a (K + 1) = 0 := by simp [a]
  have haK2 : a (K + 2) = 0 := by simp [a]
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  -- Second differences of `a` are nonnegative on `0 ≤ m ≤ K`.
  have hdiff_nn : ∀ m ∈ Finset.range (K + 1), 0 ≤ a m - 2 * a (m + 1) + a (m + 2) := by
    intro m hm
    have hm_le : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases h2 : m + 2 ≤ K
    · have h1 : m + 1 ≤ K := by omega
      have h0 : m ≤ K := by omega
      simp only [a, h0, h1, h2, ↓reduceIte]
      have hK_ge : (0 : ℝ) ≤ (K : ℝ) - 1 - (m : ℝ) := by
        have : (m : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast h2
        linarith
      have heq :
          (1 - (m : ℝ) / ((K : ℝ) + 1)) * r ^ m -
            2 * ((1 - ((m + 1 : ℕ) : ℝ) / ((K : ℝ) + 1)) * r ^ (m + 1)) +
            (1 - ((m + 2 : ℕ) : ℝ) / ((K : ℝ) + 1)) * r ^ (m + 2) =
          r ^ m * (((K : ℝ) - 1 - (m : ℝ)) * (1 - r) ^ 2 + 2 * (1 - r)) / ((K : ℝ) + 1) := by
        push_cast
        field_simp [hK1_pos.ne']
        ring
      rw [heq]
      have h1r : 0 ≤ 1 - r := by linarith
      positivity
    · by_cases h1 : m + 1 ≤ K
      · have hm1 : m + 1 = K := by omega
        simp only [a, hm_le, h1, h2, ↓reduceIte, add_zero]
        have hKcast : (K : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm1.symm
        have heq :
            (1 - (m : ℝ) / ((K : ℝ) + 1)) * r ^ m -
              2 * ((1 - ((m + 1 : ℕ) : ℝ) / ((K : ℝ) + 1)) * r ^ (m + 1)) =
            2 * r ^ m * (1 - r) / ((K : ℝ) + 1) := by
          rw [hKcast]
          push_cast
          field_simp [show (m : ℝ) + 1 + 1 ≠ 0 by positivity]
          ring
        rw [heq]
        have h1r : 0 ≤ 1 - r := by linarith
        positivity
      · have hmK : m = K := by omega
        simp only [a, hm_le, h1, h2, ↓reduceIte, mul_zero, sub_zero, add_zero]
        have hKcast : (K : ℝ) = (m : ℝ) := by exact_mod_cast hmK.symm
        have heq : (1 - (m : ℝ) / ((K : ℝ) + 1)) * r ^ m = r ^ m / ((K : ℝ) + 1) := by
          rw [hKcast]
          field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
          ring
        rw [heq]
        positivity
  -- Double Abel identity equating `∑_{m=0}^K Δ²a_m F_m(θ)` with the target Fejér sum.
  have habel :
      ∑ m ∈ Finset.range (K + 1), (a m - 2 * a (m + 1) + a (m + 2)) * fejerTrig m θ =
        1 + 2 * ∑ k ∈ Finset.Icc 1 K, (1 - (k : ℝ) / ((K : ℝ) + 1)) * (z ^ k).re := by
    have hexpand :
        ∑ m ∈ Finset.range (K + 1), (a m - 2 * a (m + 1) + a (m + 2)) * fejerTrig m θ =
          (∑ m ∈ Finset.range (K + 1), (a m - 2 * a (m + 1) + a (m + 2)) * ((m : ℝ) + 1)) +
            2 * ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc 1 m,
              (a m - 2 * a (m + 1) + a (m + 2)) * (((m : ℝ) + 1) - (k : ℝ)) *
                Real.cos ((k : ℝ) * θ) := by
      simp only [fejerTrig, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hexpand, sum_second_diff_mul_succ a (K + 1), ha0, haK1, haK2]
    have hconst : (1 : ℝ) - (((K + 1 : ℕ) : ℝ) + 1) * 0 + ((K + 1 : ℕ) : ℝ) * 0 = 1 := by ring
    rw [hconst]
    congr 1
    congr 1
    -- Swap the double sum over `0 ≤ m ≤ K`, `1 ≤ k ≤ m` to `1 ≤ k ≤ K`, `k ≤ m ≤ K`.
    have hswap :
        ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc 1 m,
          (a m - 2 * a (m + 1) + a (m + 2)) * (((m : ℝ) + 1) - (k : ℝ)) *
            Real.cos ((k : ℝ) * θ) =
        ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc k K,
          (a m - 2 * a (m + 1) + a (m + 2)) * (((m : ℝ) + 1) - (k : ℝ)) *
            Real.cos ((k : ℝ) * θ) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        omega
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        simp [h.1, h.2]
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
        omega
      · intro p _
        rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    rw [← Finset.sum_mul]
    have hinner :
        ∑ m ∈ Finset.Icc k K, (a m - 2 * a (m + 1) + a (m + 2)) * (((m : ℝ) + 1) - (k : ℝ)) =
          a k := by
      have hshift :
          ∑ m ∈ Finset.Icc k K, (a m - 2 * a (m + 1) + a (m + 2)) * (((m : ℝ) + 1) - (k : ℝ)) =
            ∑ j ∈ Finset.range (K + 1 - k),
              (a (k + j) - 2 * a (k + j + 1) + a (k + j + 2)) * ((j : ℝ) + 1) := by
        refine Finset.sum_bij (fun m _ ↦ m - k) ?_ ?_ ?_ ?_
        · intro m hm
          obtain ⟨hkm, hmK⟩ := Finset.mem_Icc.mp hm
          exact Finset.mem_range.mpr (by omega)
        · intro m₁ hm₁ m₂ hm₂ heq
          obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hm₁
          obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hm₂
          omega
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          exact ⟨k + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          obtain ⟨hkm, _⟩ := Finset.mem_Icc.mp hm
          have hadd : k + (m - k) = m := by omega
          have hsub : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm
          rw [hadd, hsub]
          ring
      rw [hshift]
      have htele := sum_second_diff_mul_succ (fun j ↦ a (k + j)) (K + 1 - k)
      have hadd1 : k + (K + 1 - k) = K + 1 := by omega
      have hadd2 : k + (K + 1 - k + 1) = K + 2 := by omega
      have hfun : ∀ j, a (k + j) - 2 * a (k + (j + 1)) + a (k + (j + 2)) =
          a (k + j) - 2 * a (k + j + 1) + a (k + j + 2) := fun j ↦ by
        simp only [add_assoc]
      simp_rw [hfun] at htele
      rw [htele, add_zero, hadd1, hadd2, haK1, haK2]
      ring
    rw [hinner, hpow_re k]
    simp only [a, hkK, ↓reduceIte]
    ring
  rw [← habel]
  exact Finset.sum_nonneg fun m hm ↦ mul_nonneg (hdiff_nn m hm) (fejerTrig_nonneg m θ)

private theorem fejer_weighted_eq {α : Type*} (S : Finset α) (b : α → ℝ) (w : α → ℂ) (K : ℕ) :
    ∑ i ∈ S, b i * (1 + 2 * ∑ k ∈ Finset.Icc 1 K,
        (1 - (k : ℝ) / ((K : ℝ) + 1)) * (w i ^ k).re) =
      (∑ i ∈ S, b i) +
        2 * ∑ k ∈ Finset.Icc 1 K,
          (1 - (k : ℝ) / ((K : ℝ) + 1)) * (∑ i ∈ S, (b i : ℂ) * w i ^ k).re := by
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
  congr 1
  have h1 : ∀ i ∈ S,
      b i * (2 * ∑ k ∈ Finset.Icc 1 K, (1 - (k : ℝ) / ((K : ℝ) + 1)) * (w i ^ k).re) =
      2 * ∑ k ∈ Finset.Icc 1 K, b i * ((1 - (k : ℝ) / ((K : ℝ) + 1)) * (w i ^ k).re) := by
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Weighted Fejér nonnegativity for any finite nonnegative combination of points in the closed
unit disk. -/
theorem fejer_weighted_nonneg {α : Type*} (S : Finset α) (b : α → ℝ) (w : α → ℂ)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) (K : ℕ) :
    0 ≤ (∑ i ∈ S, b i) +
      2 * ∑ k ∈ Finset.Icc 1 K,
        (1 - (k : ℝ) / ((K : ℝ) + 1)) * (∑ i ∈ S, (b i : ℂ) * w i ^ k).re := by
  rw [← fejer_weighted_eq]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hb i hi) (fejer_sum_nonneg K (hw i hi))

/-- Weighted Fejér lower bound when one distinguished element `i₀ ∈ S` satisfies `w i₀ = 1` and
`1 ≤ b i₀`: the weighted Fejér sum is at least `K + 1`. -/
theorem fejer_weighted_bound {α : Type*} (S : Finset α) (b : α → ℝ) (w : α → ℂ)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hw : ∀ i ∈ S, ‖w i‖ ≤ 1)
    {i₀ : α} (hi₀ : i₀ ∈ S) (hw₀ : w i₀ = 1) (hb₀ : 1 ≤ b i₀) (K : ℕ) :
    (K : ℝ) + 1 ≤ (∑ i ∈ S, b i) +
      2 * ∑ k ∈ Finset.Icc 1 K,
        (1 - (k : ℝ) / ((K : ℝ) + 1)) * (∑ i ∈ S, (b i : ℂ) * w i ^ k).re := by
  rw [← fejer_weighted_eq]
  have hfejer1 : 1 + 2 * ∑ k ∈ Finset.Icc 1 K,
      (1 - (k : ℝ) / ((K : ℝ) + 1)) * ((1 : ℂ) ^ k).re = (K : ℝ) + 1 := by
    have hsum_k : ∑ k ∈ Finset.Icc 1 K, (k : ℝ) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
      induction K with
      | zero => simp
      | succ K ih =>
        have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        push_cast
        ring
    have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
    simp only [one_pow, Complex.one_re, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.sum_div, hsum_k]
    field_simp [hK1_ne]
    ring
  have hsingle : (K : ℝ) + 1 ≤
      b i₀ * (1 + 2 * ∑ k ∈ Finset.Icc 1 K,
        (1 - (k : ℝ) / ((K : ℝ) + 1)) * (w i₀ ^ k).re) := by
    rw [hw₀, hfejer1]
    nlinarith
  exact hsingle.trans (Finset.single_le_sum (fun i hi ↦
    mul_nonneg (hb i hi) (fejer_sum_nonneg K (hw i hi))) hi₀)

/-! ### 2. Monotonicity helpers for `logConductorHeight` -/

variable {K : Type*} [Field K] [NumberField K]

theorem logConductorHeight_le_of_abs_le (ψ : PrimitiveRayClassCharacter K) {T₁ T₂ : ℝ}
    (h : |T₁| ≤ |T₂|) :
    logConductorHeight ψ T₁ ≤ logConductorHeight ψ T₂ := by
  rw [logConductorHeight_def, logConductorHeight_def]
  have hn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hlog : Real.log (|T₁| + 4) ≤ Real.log (|T₂| + 4) :=
    Real.log_le_log (by positivity) (by linarith)
  nlinarith

theorem logConductorHeight_zero_le (ψ : PrimitiveRayClassCharacter K) (T : ℝ) :
    logConductorHeight ψ 0 ≤ logConductorHeight ψ T :=
  logConductorHeight_le_of_abs_le ψ (by simp [abs_nonneg])

theorem logConductorHeight_two_mul_le (ψ : PrimitiveRayClassCharacter K) (T : ℝ) :
    logConductorHeight ψ (2 * T) ≤ 2 * logConductorHeight ψ T := by
  rw [logConductorHeight_def, logConductorHeight_def]
  have hD : 0 ≤ Real.log (analyticConductor ψ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
  have hn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hle : |2 * T| + 4 ≤ (|T| + 4) ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg T]
  have hlog : Real.log (|2 * T| + 4) ≤ 2 * Real.log (|T| + 4) := by
    calc Real.log (|2 * T| + 4) ≤ Real.log ((|T| + 4) ^ 2) :=
          Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (|T| + 4) := by rw [Real.log_pow]; norm_num
  nlinarith

theorem logConductorHeight_le_two_mul_zero (ψ : PrimitiveRayClassCharacter K) {T : ℝ}
    (hT : |T| ≤ 2) :
    logConductorHeight ψ T ≤ 2 * logConductorHeight ψ 0 := by
  rw [logConductorHeight_def, logConductorHeight_def]
  have hD : 0 ≤ Real.log (analyticConductor ψ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
  have hn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hlog : Real.log (|T| + 4) ≤ 2 * Real.log (|(0 : ℝ)| + 4) := by
    rw [abs_zero, zero_add]
    calc Real.log (|T| + 4) ≤ Real.log ((4 : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log 4 := by rw [Real.log_pow]; norm_num
  nlinarith

/-! ### 3. Dirichlet series positivity for `-Re (ζ_K'/ζ_K)` on `Re s > 1` -/

/-- On `Re s > 1`, the Dirichlet series of `primeVonMangoldtCoeff K Set.univ` sums to
`-logDeriv (heckeL 1) s`. -/
theorem hasSum_neg_logDeriv_heckeL_one {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n ↦ (primeVonMangoldtCoeff K Set.univ n : ℂ)) s)
      (-logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) s) := by
  have hev : heckeL (1 : PrimitiveRayClassCharacter K) =ᶠ[𝓝 s] dedekindZeta K := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    rw [heckeL_eq_heckeLSeries 1 hz, heckeLSeries_one]
  have hld : -logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) s =
      -deriv (dedekindZeta K) s / dedekindZeta K s := by
    rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, neg_div]
  rw [hld]
  exact LSeriesHasSum_primeVonMangoldtCoeff_univ hs

/-- Real part of a real-valued `LSeries.term` at `σ + i t`. -/
private theorem re_LSeries_term_ofReal (c : ℕ → ℝ) (σ t : ℝ) (n : ℕ) :
    (LSeries.term (fun k ↦ (c k : ℂ)) ((σ : ℂ) + (t : ℂ) * I) n).re =
      if n = 0 then 0 else c n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow : ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I))⁻¹ =
        (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (((-(t * Real.log n) : ℝ) : ℂ) * I) := by
      rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
        Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [div_eq_mul_inv, hpow, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero,
      Real.cos_neg]

/-- On the real half-line `σ > 1`, `-Re (ζ_K'/ζ_K(σ)) ≥ 0`. -/
theorem neg_re_logDeriv_heckeL_one_nonneg {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ -(logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ) + ((0 : ℝ) : ℂ) * I).re := by simpa using hσ
  have hsum := Complex.reCLM.hasSum (hasSum_neg_logDeriv_heckeL_one (K := K) hs)
  simp only [Complex.reCLM_apply, Complex.ofReal_zero, zero_mul, add_zero, Complex.neg_re] at hsum
  rw [← hsum.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  have hterm := re_LSeries_term_ofReal (fun k ↦ primeVonMangoldtCoeff K Set.univ k) σ 0 n
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.cos_zero, mul_one] at hterm
  rw [hterm]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (primeVonMangoldtCoeff_nonneg _ n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- For `σ > 1` and any `t : ℝ`, `(-Re ζ_K'/ζ_K(σ)) + (-Re ζ_K'/ζ_K(σ + i t)) ≥ 0`. -/
theorem neg_re_logDeriv_heckeL_one_add_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ -(logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) (σ : ℂ)).re +
      (-(logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) ((σ : ℂ) + (t : ℂ) * I)).re) := by
  have h0 := Complex.reCLM.hasSum
    (hasSum_neg_logDeriv_heckeL_one (K := K) (s := (σ : ℂ)) (by simpa using hσ))
  have ht := Complex.reCLM.hasSum
    (hasSum_neg_logDeriv_heckeL_one (K := K) (s := (σ : ℂ) + (t : ℂ) * I) (by simpa using hσ))
  have hcomb := h0.add ht
  simp only [Complex.reCLM_apply, Complex.neg_re] at hcomb
  rw [← hcomb.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  have h1 := re_LSeries_term_ofReal (fun k ↦ primeVonMangoldtCoeff K Set.univ k) σ 0 n
  have h2 := re_LSeries_term_ofReal (fun k ↦ primeVonMangoldtCoeff K Set.univ k) σ t n
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.cos_zero, mul_one] at h1
  rw [h1, h2]
  split_ifs
  · norm_num
  · have hc := primeVonMangoldtCoeff_nonneg (K := K) Set.univ n
    have hr : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hcos : 0 ≤ 1 + Real.cos (t * Real.log n) := by
      linarith [Real.neg_one_le_cos (t * Real.log n)]
    have heq : primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-σ) +
        primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) =
        primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-σ) * (1 + Real.cos (t * Real.log n)) := by
      ring
    rw [heq]
    positivity

/-- The classical 3–4–1 positivity inequality for `-Re (ζ_K'/ζ_K)` on `Re s > 1`. -/
theorem three_four_one_neg_re_logDeriv_heckeL_one {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) (σ : ℂ)).re) +
      4 * (-(logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) ((σ : ℂ) + (t : ℂ) * I)).re) +
      (-(logDeriv (heckeL (1 : PrimitiveRayClassCharacter K))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re) := by
  have h0 := (Complex.reCLM.hasSum
    (hasSum_neg_logDeriv_heckeL_one (K := K) (s := (σ : ℂ)) (by simpa using hσ))).mul_left 3
  have h1 := (Complex.reCLM.hasSum
    (hasSum_neg_logDeriv_heckeL_one (K := K) (s := (σ : ℂ) + (t : ℂ) * I)
      (by simpa using hσ))).mul_left 4
  have h2 := Complex.reCLM.hasSum
    (hasSum_neg_logDeriv_heckeL_one (K := K) (s := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)
      (by simpa using hσ))
  have hcomb := (h0.add h1).add h2
  simp only [Complex.reCLM_apply, Complex.neg_re] at hcomb
  rw [← hcomb.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  have ht0 := re_LSeries_term_ofReal (fun k ↦ primeVonMangoldtCoeff K Set.univ k) σ 0 n
  have ht1 := re_LSeries_term_ofReal (fun k ↦ primeVonMangoldtCoeff K Set.univ k) σ t n
  have ht2 := re_LSeries_term_ofReal (fun k ↦ primeVonMangoldtCoeff K Set.univ k) σ (2 * t) n
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.cos_zero, mul_one] at ht0
  rw [ht0, ht1, ht2]
  split_ifs
  · norm_num
  · have hc := primeVonMangoldtCoeff_nonneg (K := K) Set.univ n
    have hr : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have htrig : 3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * t * Real.log n) =
        2 * (1 + Real.cos (t * Real.log n)) ^ 2 := by
      have h2cos : Real.cos (2 * t * Real.log n) =
          2 * Real.cos (t * Real.log n) ^ 2 - 1 := by
        rw [show 2 * t * Real.log n = 2 * (t * Real.log n) by ring, Real.cos_two_mul]
      rw [h2cos]
      ring
    have heq :
        3 * (primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-σ)) +
          4 * (primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-σ) *
            Real.cos (t * Real.log n)) +
          primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-σ) *
            Real.cos (2 * t * Real.log n) =
        primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-σ) *
          (2 * (1 + Real.cos (t * Real.log n)) ^ 2) := by
      rw [← htrig]
      ring
    rw [heq]
    positivity

/-! ### 4. Upper bound on `-Re (ζ_K'/ζ_K)` and local zero count in disks -/

/-- Each zero term `m_1(ρ) * Re ((s - ρ)⁻¹)` is nonnegative when `1 < s.re`. -/
theorem heckeZeroMult_mul_re_inv_sub_nonneg {s : ℂ} (hs : 1 < s.re) (ρ : ℂ) :
    0 ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) * ((s - ρ)⁻¹).re := by
  by_cases hm : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ = 0
  · rw [hm]; simp
  · have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero (1 : PrimitiveRayClassCharacter K) hm
    rw [Complex.inv_re, Complex.sub_re]
    exact mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (by linarith) (Complex.normSq_nonneg _))

/-- Explicit Hadamard real-part upper bound for `ζ_K = heckeL 1` on `1 < s.re ≤ 3`. -/
theorem neg_re_logDeriv_heckeL_one_le {s : ℂ} (hlo : 1 < s.re) (hhi : s.re ≤ 3) :
    -(logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) s).re ≤
      ((s - 1)⁻¹).re + 27 * logConductorHeight (1 : PrimitiveRayClassCharacter K) s.im -
        ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) * ((s - ρ)⁻¹).re := by
  rw [neg_re_logDeriv_heckeL_eq (1 : PrimitiveRayClassCharacter K) hlo]
  simp only [↓reduceIte, Complex.add_re]
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hlo; norm_num at hlo
  have hs_norm : (1 : ℝ) ≤ ‖s‖ := (le_of_lt hlo).trans (Complex.re_le_norm s)
  have hinv_re : (s⁻¹).re ≤ 1 := by
    calc (s⁻¹).re ≤ ‖s⁻¹‖ := Complex.re_le_norm _
      _ = ‖s‖⁻¹ := norm_inv s
      _ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hs_norm
  have hΓ := norm_logDeriv_heckeGammaFactor_le (1 : PrimitiveRayClassCharacter K)
    (by linarith) hhi hs0
  have hinv_le : ‖s‖⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hs_norm
  have hlog_gt : 1 < Real.log (|s.im| + 4) :=
    one_lt_log_four.trans_le
      (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im]))
  have hn_nn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hΓ_re : (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K)) s).re ≤
      26 * ((Module.finrank ℚ K : ℝ) * Real.log (|s.im| + 4)) := by
    calc (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K)) s).re
        ≤ ‖logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K)) s‖ :=
          Complex.re_le_norm _
      _ ≤ (Module.finrank ℚ K : ℝ) * (25 * Real.log (|s.im| + 4) + ‖s‖⁻¹) := hΓ
      _ ≤ (Module.finrank ℚ K : ℝ) * (25 * Real.log (|s.im| + 4) + 1) := by gcongr
      _ ≤ (Module.finrank ℚ K : ℝ) * (25 * Real.log (|s.im| + 4) + Real.log (|s.im| + 4)) := by
          gcongr
      _ = 26 * ((Module.finrank ℚ K : ℝ) * Real.log (|s.im| + 4)) := by ring
  have hD_nn : 0 ≤ Real.log (analyticConductor (1 : PrimitiveRayClassCharacter K)) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos _))
  have hL_gt := one_lt_logConductorHeight (1 : PrimitiveRayClassCharacter K) s.im
  have hL_def := logConductorHeight_def (1 : PrimitiveRayClassCharacter K) s.im
  linarith

/-- Finset-truncated version of `neg_re_logDeriv_heckeL_one_le`. -/
theorem neg_re_logDeriv_heckeL_one_le_sub_finset {s : ℂ} (hlo : 1 < s.re) (hhi : s.re ≤ 3)
    (S : Finset ℂ) :
    -(logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) s).re ≤
      ((s - 1)⁻¹).re + 27 * logConductorHeight (1 : PrimitiveRayClassCharacter K) s.im -
        ∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) * ((s - ρ)⁻¹).re := by
  have hξ : entireHeckeL (1 : PrimitiveRayClassCharacter K) s ≠ 0 :=
    entireHeckeL_ne_zero_of_one_le_re _ hlo.le
  have hsum := summable_heckeZeroMult_mul_re_inv_sub (1 : PrimitiveRayClassCharacter K) hξ
  have hle : ∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) * ((s - ρ)⁻¹).re ≤
      ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) * ((s - ρ)⁻¹).re :=
    hsum.sum_le_tsum S (fun ρ _ ↦ heckeZeroMult_mul_re_inv_sub_nonneg hlo ρ)
  linarith [neg_re_logDeriv_heckeL_one_le (K := K) hlo hhi]

/-- Finiteness of zeros of `entireHeckeL ψ` in the closed disk `‖1 + i u - ρ‖ ≤ R`. -/
theorem finite_heckeZeroMult_ball (ψ : PrimitiveRayClassCharacter K) (u R : ℝ) :
    {ρ : ℂ | heckeZeroMult ψ ρ ≠ 0 ∧ ‖(1 : ℂ) + (u : ℂ) * I - ρ‖ ≤ R}.Finite :=
  (finite_heckeZeroMult_ne_zero_im_le ψ u R).subset fun ρ ⟨hm, hle⟩ ↦ ⟨hm, by
    have him : ((1 : ℂ) + (u : ℂ) * I - ρ).im = u - ρ.im := by simp
    have h1 := Complex.abs_im_le_norm ((1 : ℂ) + (u : ℂ) * I - ρ)
    rw [him, abs_sub_comm] at h1
    exact h1.trans hle⟩

/-- The finite set of all zeros of `entireHeckeL ψ` in the closed disk `‖1 + i u - ρ‖ ≤ R`. -/
def heckeZeroBall (ψ : PrimitiveRayClassCharacter K) (u R : ℝ) : Finset ℂ :=
  (finite_heckeZeroMult_ball ψ u R).toFinset

@[simp]
theorem mem_heckeZeroBall (ψ : PrimitiveRayClassCharacter K) (u R : ℝ) {ρ : ℂ} :
    ρ ∈ heckeZeroBall ψ u R ↔
      heckeZeroMult ψ ρ ≠ 0 ∧ ‖(1 : ℂ) + (u : ℂ) * I - ρ‖ ≤ R :=
  Set.Finite.mem_toFinset _

/-- **Local zero count in disks**: for any `u : ℝ` and `0 < R ≤ α`, the multiplicity-weighted
count of zeros of `ζ_K` in `‖1 + i u - ρ‖ ≤ R` satisfies
`∑ m_1(ρ) ≤ 4 + (108 + 150 * (1 + α)) * R * logConductorHeight 1 u`. -/
theorem sum_heckeZeroMult_ball_le (u : ℝ) {R α : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ α) :
    ∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R,
        (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) ≤
      4 + (108 + 150 * (1 + α)) * R * logConductorHeight (1 : PrimitiveRayClassCharacter K) u := by
  have hα_pos : 0 < α := lt_of_lt_of_le hR_pos hR_le
  have hL_pos : 0 < logConductorHeight (1 : PrimitiveRayClassCharacter K) u :=
    lt_trans zero_lt_one (one_lt_logConductorHeight _ _)
  by_cases hR2 : R ≤ 2
  · -- Small radius `R ≤ 2`: evaluate `(-Re ζ'/ζ(1+R)) + (-Re ζ'/ζ(1+R+iu)) ≥ 0`.
    have hσ1 : 1 < 1 + R := by linarith
    have hpos := neg_re_logDeriv_heckeL_one_add_nonneg (K := K) hσ1 u
    have hb0 := neg_re_logDeriv_heckeL_one_le_sub_finset (K := K)
      (s := ((1 + R : ℝ) : ℂ)) (by simpa using hσ1) (by simpa using by linarith) ∅
    have hbu := neg_re_logDeriv_heckeL_one_le_sub_finset (K := K)
      (s := ((1 + R : ℝ) : ℂ) + (u : ℂ) * I) (by simpa using hσ1) (by simpa using by linarith)
      (heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R)
    simp only [Finset.sum_empty, sub_zero, Complex.ofReal_im] at hb0
    have hpole0 : ((((1 + R : ℝ) : ℂ) - 1)⁻¹).re = R⁻¹ := by
      have : ((1 + R : ℝ) : ℂ) - 1 = (R : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hpoleu : (((((1 + R : ℝ) : ℂ) + (u : ℂ) * I) - 1)⁻¹).re ≤ R⁻¹ := by
      have heq : (((1 + R : ℝ) : ℂ) + (u : ℂ) * I) - 1 = (R : ℂ) + (u : ℂ) * I := by
        push_cast; ring
      rw [heq, Complex.inv_re, Complex.normSq_apply]
      have hre_z : ((R : ℂ) + (u : ℂ) * I).re = R := by simp
      have him_z : ((R : ℂ) + (u : ℂ) * I).im = u := by simp
      rw [hre_z, him_z, inv_eq_one_div, div_le_div_iff₀ (by nlinarith) hR_pos]
      nlinarith
    have him_u : (((1 + R : ℝ) : ℂ) + (u : ℂ) * I).im = u := by simp
    rw [hpole0] at hb0
    rw [him_u] at hbu
    have hL0_le := logConductorHeight_zero_le (1 : PrimitiveRayClassCharacter K) u
    -- Every zero `ρ` in the closed ball contributes `Re ((1 + R + i u - ρ)⁻¹) ≥ (2 R)⁻¹`.
    have hzero_ge :
        (2 * R)⁻¹ * ∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R,
            (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) ≤
          ∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R,
            (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) *
              (((((1 + R : ℝ) : ℂ) + (u : ℂ) * I) - ρ)⁻¹).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      obtain ⟨hm, hdist⟩ := (mem_heckeZeroBall _ u R).mp hρ
      have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hm
      set a : ℝ := 1 - ρ.re
      set b : ℝ := u - ρ.im
      have ha_pos : 0 < a := by linarith
      have hab_sq : a ^ 2 + b ^ 2 ≤ R ^ 2 := by
        have hns : Complex.normSq ((1 : ℂ) + (u : ℂ) * I - ρ) = a ^ 2 + b ^ 2 := by
          rw [Complex.normSq_apply]
          have h1 : ((1 : ℂ) + (u : ℂ) * I - ρ).re = a := by simp [a]
          have h2 : ((1 : ℂ) + (u : ℂ) * I - ρ).im = b := by simp [b]
          rw [h1, h2]
          ring
        rw [← hns, Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg ((1 : ℂ) + (u : ℂ) * I - ρ)]
      have hsub_re : ((((1 + R : ℝ) : ℂ) + (u : ℂ) * I) - ρ).re = R + a := by
        simp [a]; ring
      have hsub_im : ((((1 + R : ℝ) : ℂ) + (u : ℂ) * I) - ρ).im = b := by simp [b]
      have hsub_ns : Complex.normSq ((((1 + R : ℝ) : ℂ) + (u : ℂ) * I) - ρ) =
          (R + a) ^ 2 + b ^ 2 := by
        rw [Complex.normSq_apply, hsub_re, hsub_im]; ring
      have hinv_ge : (2 * R)⁻¹ ≤ (((((1 + R : ℝ) : ℂ) + (u : ℂ) * I) - ρ)⁻¹).re := by
        rw [Complex.inv_re, hsub_re, hsub_ns, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      calc (2 * R)⁻¹ * (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ)
          = (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) * (2 * R)⁻¹ := mul_comm _ _
        _ ≤ _ := by gcongr
    have hcomb : (2 * R)⁻¹ * ∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R,
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) ≤
        2 * R⁻¹ + 54 * logConductorHeight (1 : PrimitiveRayClassCharacter K) u := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 2 * R by positivity)
    have hleft : (2 * R) * ((2 * R)⁻¹ *
        ∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R,
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ)) =
        ∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R,
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) := by
      field_simp [hR_pos.ne']
    have hright :
        (2 * R) * (2 * R⁻¹ + 54 * logConductorHeight (1 : PrimitiveRayClassCharacter K) u) =
        4 + 108 * R * logConductorHeight (1 : PrimitiveRayClassCharacter K) u := by
      field_simp [hR_pos.ne']
      ring
    rw [hleft, hright] at hmul
    have hnonneg :
        0 ≤ 150 * (1 + α) * R * logConductorHeight (1 : PrimitiveRayClassCharacter K) u := by
      positivity
    linarith
  · -- Large radius `2 < R ≤ α`: use `sum_heckeZeroMult_le` on the strip `|ρ.im - u| ≤ R`.
    push Not at hR2
    have hsub : heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R ⊆
        heckeZeroFinset (1 : PrimitiveRayClassCharacter K) u R := by
      intro ρ hρ
      obtain ⟨hm, hdist⟩ := (mem_heckeZeroBall _ u R).mp hρ
      refine (mem_heckeZeroFinset _ u R).mpr ⟨hm, ?_⟩
      have him : ((1 : ℂ) + (u : ℂ) * I - ρ).im = u - ρ.im := by simp
      have h1 := Complex.abs_im_le_norm ((1 : ℂ) + (u : ℂ) * I - ρ)
      rw [him, abs_sub_comm] at h1
      exact h1.trans hdist
    have hle1 : ∑ ρ ∈ heckeZeroBall (1 : PrimitiveRayClassCharacter K) u R,
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) ≤
        ∑ ρ ∈ heckeZeroFinset (1 : PrimitiveRayClassCharacter K) u R,
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.cast_nonneg _)
    have hle2 := sum_heckeZeroMult_le (1 : PrimitiveRayClassCharacter K) u hR_pos.le
    have hpoly : 1 + R ^ 2 ≤ (1 + α) * R := by nlinarith
    have hstep : 150 * (1 + R ^ 2) * logConductorHeight (1 : PrimitiveRayClassCharacter K) u ≤
        150 * (1 + α) * R * logConductorHeight (1 : PrimitiveRayClassCharacter K) u := by
      have : 150 * (1 + R ^ 2) ≤ 150 * ((1 + α) * R) := by nlinarith
      nlinarith
    have hnn : 0 ≤ 4 + 108 * R * logConductorHeight (1 : PrimitiveRayClassCharacter K) u := by
      positivity
    linarith

/-! ### 5. Classical LMO zero-free region and uniqueness/simplicity of any real zero -/

/-- **Box zero-count lemma**: inside the rectangle `1 - Re ρ ≤ 1 / (20000 * L(0))` and
`|Im ρ| ≤ 1 / (200 * L(0))`, the total zero multiplicity of `ζ_K` is at most `1`. -/
theorem sum_heckeZeroMult_zeroFreeBox_le_one (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ ≠ 0 ∧
      1 - ρ.re ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0) ∧
      |ρ.im| ≤ 1 / (200 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0)) :
    ∑ ρ ∈ S, heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ ≤ 1 := by
  set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter K) 0
  have hL₀ : 1 < L₀ := one_lt_logConductorHeight _ 0
  set t₀ : ℝ := 1 / (100 * L₀)
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_le : t₀ ≤ 1 := by
    dsimp only [t₀]
    rw [div_le_one (by positivity)]
    linarith
  have hσ1 : 1 < 1 + t₀ := by linarith
  have hnonneg := neg_re_logDeriv_heckeL_one_nonneg (K := K) hσ1
  have hub := neg_re_logDeriv_heckeL_one_le_sub_finset (K := K)
    (s := ((1 + t₀ : ℝ) : ℂ)) (by simpa using hσ1) (by simpa using by linarith) S
  have hpole : ((((1 + t₀ : ℝ) : ℂ) - 1)⁻¹).re = t₀⁻¹ := by
    have : ((1 + t₀ : ℝ) : ℂ) - 1 = (t₀ : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hpole, Complex.ofReal_im] at hub
  -- Each `ρ ∈ S` contributes `Re ((1 + t₀ - ρ)⁻¹) ≥ 10 / (13 * t₀)`.
  have hzero_ge : (10 / (13 * t₀)) *
        ∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) ≤
      ∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) *
        ((((1 + t₀ : ℝ) : ℂ) - ρ)⁻¹).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    obtain ⟨hm, hre_le, him_le⟩ := hS ρ hρ
    have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hm
    set a : ℝ := 1 - ρ.re
    have ha_pos : 0 < a := by linarith
    have ha_le : a ≤ t₀ / 200 := by
      dsimp only [a, t₀]; field_simp [show L₀ ≠ 0 by positivity] at hre_le ⊢; linarith
    have hb_le : |ρ.im| ≤ t₀ / 2 := by
      dsimp only [t₀]; field_simp [show L₀ ≠ 0 by positivity] at him_le ⊢; linarith
    have hsub_re : (((1 + t₀ : ℝ) : ℂ) - ρ).re = t₀ + a := by simp [a]; ring
    have hsub_im : (((1 + t₀ : ℝ) : ℂ) - ρ).im = -ρ.im := by simp
    have hns_le : Complex.normSq (((1 + t₀ : ℝ) : ℂ) - ρ) ≤ (13 / 10 : ℝ) * t₀ ^ 2 := by
      rw [Complex.normSq_apply, hsub_re, hsub_im]
      have hsq : ρ.im ^ 2 ≤ (t₀ / 2) ^ 2 := by
        nlinarith [sq_abs ρ.im, abs_nonneg ρ.im]
      nlinarith
    have hns_pos : 0 < Complex.normSq (((1 + t₀ : ℝ) : ℂ) - ρ) := by
      rw [Complex.normSq_apply, hsub_re]; nlinarith
    have hinv_ge : 10 / (13 * t₀) ≤ ((((1 + t₀ : ℝ) : ℂ) - ρ)⁻¹).re := by
      rw [Complex.inv_re, hsub_re, div_le_div_iff₀ (by positivity) hns_pos]
      nlinarith
    calc (10 / (13 * t₀)) * (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ)
        = (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) * (10 / (13 * t₀)) :=
          mul_comm _ _
      _ ≤ _ := by gcongr
  have hsum_cast : (∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ)) =
      ((∑ ρ ∈ S, heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℕ) : ℝ) := by
    push_cast; rfl
  by_contra hgt
  push Not at hgt
  have hge2 : (2 : ℝ) ≤ ∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) := by
    rw [hsum_cast]
    exact_mod_cast hgt
  have h1 : (10 / (13 * t₀)) * 2 ≤
      (10 / (13 * t₀)) * ∑ ρ ∈ S, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) := by
    gcongr
  have hL₀_eq : L₀ = (100 * t₀)⁻¹ := by
    dsimp only [t₀]; field_simp [show L₀ ≠ 0 by positivity]
  have hcontra : (10 / (13 * t₀)) * 2 ≤ t₀⁻¹ + 27 * L₀ := by linarith
  rw [hL₀_eq] at hcontra
  have hmul := mul_le_mul_of_nonneg_left hcontra ht₀_pos.le
  have hsimp1 : t₀ * ((10 / (13 * t₀)) * 2) = 20 / 13 := by field_simp [ht₀_pos.ne']; ring
  have hsimp2 : t₀ * (t₀⁻¹ + 27 * (100 * t₀)⁻¹) = 127 / 100 := by
    field_simp [ht₀_pos.ne']; ring
  rw [hsimp1, hsimp2] at hmul
  norm_num at hmul

/-- **Classical zero-free region for non-real zeros of `ζ_K`**: every non-real zero `ρ` of
`entireHeckeL 1` satisfies `1 - ρ.re > 1 / (20000 * logConductorHeight 1 ρ.im)`. -/
theorem zeroFree_heckeL_one_of_im_ne_zero {ρ : ℂ}
    (hρ : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ ≠ 0) (him : ρ.im ≠ 0) :
    1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ.im) < 1 - ρ.re := by
  by_contra hle
  push Not at hle
  set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter K) 0
  set L : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ.im
  have hL₀_gt : 1 < L₀ := one_lt_logConductorHeight _ 0
  have hL₀_le : L₀ ≤ L := logConductorHeight_zero_le _ ρ.im
  have hL_gt : 1 < L := lt_of_lt_of_le hL₀_gt hL₀_le
  by_cases hsmall : |ρ.im| ≤ 1 / (200 * L₀)
  · -- Small imaginary part: `ρ` and `conj ρ` both lie in the Case 1 box, contradiction.
    have hre₀ : 1 - ρ.re ≤ 1 / (20000 * L₀) :=
      hle.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
    have hne : ρ ≠ conj ρ := by
      intro heq
      have := congrArg Complex.im heq
      simp only [Complex.conj_im] at this
      exact him (by linarith)
    have hconj_m : heckeZeroMult (1 : PrimitiveRayClassCharacter K) (conj ρ) ≠ 0 := by
      rw [heckeZeroMult_conj, PrimitiveRayClassCharacter.inv_one]
      exact hρ
    have hbox := sum_heckeZeroMult_zeroFreeBox_le_one (K := K) ({ρ, conj ρ} : Finset ℂ) (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨hρ, hre₀, hsmall⟩
      · refine ⟨hconj_m, ?_, ?_⟩
        · simpa using hre₀
        · simpa [abs_neg] using hsmall)
    rw [Finset.sum_pair hne] at hbox
    have h1 : 1 ≤ heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ := Nat.pos_of_ne_zero hρ
    have h2 : 1 ≤ heckeZeroMult (1 : PrimitiveRayClassCharacter K) (conj ρ) :=
      Nat.pos_of_ne_zero hconj_m
    omega
  · -- Large imaginary part `|ρ.im| > 1 / (200 * L₀)`: apply 3–4–1 at `σ = 1 + 1 / (1000 * L)`.
    push Not at hsmall
    set γ : ℝ := ρ.im
    set η : ℝ := 1 / (1000 * L)
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 := by
      dsimp only [η]; rw [div_le_one (by positivity)]; linarith
    have hσ1 : 1 < 1 + η := by linarith
    have h341 := three_four_one_neg_re_logDeriv_heckeL_one (K := K) hσ1 γ
    have hb0 := neg_re_logDeriv_heckeL_one_le_sub_finset (K := K)
      (s := ((1 + η : ℝ) : ℂ)) (by simpa using hσ1) (by simpa using by linarith) ∅
    have hb1 := neg_re_logDeriv_heckeL_one_le_sub_finset (K := K)
      (s := ((1 + η : ℝ) : ℂ) + (γ : ℂ) * I) (by simpa using hσ1) (by simpa using by linarith) {ρ}
    have hb2 := neg_re_logDeriv_heckeL_one_le_sub_finset (K := K)
      (s := ((1 + η : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * I)
      (by simpa using hσ1) (by simpa using by linarith) ∅
    simp only [Finset.sum_empty, sub_zero, Finset.sum_singleton, Complex.ofReal_im] at hb0 hb1 hb2
    have him1 : (((1 + η : ℝ) : ℂ) + (γ : ℂ) * I).im = γ := by simp
    have him2 : (((1 + η : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * I).im = 2 * γ := by simp
    rw [him1] at hb1
    rw [him2] at hb2
    have hL2_le : logConductorHeight (1 : PrimitiveRayClassCharacter K) (2 * γ) ≤ 2 * L :=
      logConductorHeight_two_mul_le _ γ
    -- Compare `|γ|` against `5 * η`.
    have h5η_lt : 5 * η < |γ| := by
      have h1 : 5 * η = 1 / (200 * L) := by
        dsimp only [η]; field_simp [show L ≠ 0 by positivity]; ring
      have h2 : 1 / (200 * L) ≤ 1 / (200 * L₀) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
    have hγ_sq : 25 * η ^ 2 ≤ γ ^ 2 := by
      have h1 : (5 * η) ^ 2 ≤ |γ| ^ 2 := by nlinarith
      rw [sq_abs] at h1
      linarith
    -- Pole bounds for the three terms.
    have hp0 : ((((1 + η : ℝ) : ℂ) - 1)⁻¹).re = η⁻¹ := by
      have : ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hp1 : (((((1 + η : ℝ) : ℂ) + (γ : ℂ) * I) - 1)⁻¹).re ≤ (25 * η)⁻¹ := by
      have heq : (((1 + η : ℝ) : ℂ) + (γ : ℂ) * I) - 1 = (η : ℂ) + (γ : ℂ) * I := by
        push_cast; ring
      rw [heq, Complex.inv_re, Complex.normSq_apply]
      have hre_z : ((η : ℂ) + (γ : ℂ) * I).re = η := by simp
      have him_z : ((η : ℂ) + (γ : ℂ) * I).im = γ := by simp
      rw [hre_z, him_z, inv_eq_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    have hp2 : (((((1 + η : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * I) - 1)⁻¹).re ≤ (100 * η)⁻¹ := by
      have heq : (((1 + η : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * I) - 1 =
          (η : ℂ) + ((2 * γ : ℝ) : ℂ) * I := by push_cast; ring
      rw [heq, Complex.inv_re, Complex.normSq_apply]
      have hre_z : ((η : ℂ) + ((2 * γ : ℝ) : ℂ) * I).re = η := by simp
      have him_z : ((η : ℂ) + ((2 * γ : ℝ) : ℂ) * I).im = 2 * γ := by simp
      rw [hre_z, him_z, inv_eq_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    -- Zero contribution from `ρ` at `s = 1 + η + i γ`.
    have hzero : 20 / (21 * η) ≤
        (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) *
          (((((1 + η : ℝ) : ℂ) + (γ : ℂ) * I) - ρ)⁻¹).re := by
      have hm1 : (1 : ℝ) ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) :=
        Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hρ)
      have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hρ
      have hsub : (((1 + η : ℝ) : ℂ) + (γ : ℂ) * I) - ρ = ((η + (1 - ρ.re) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [γ]; ring
      have hden_pos : 0 < η + (1 - ρ.re) := by linarith
      have h1sub_le : 1 - ρ.re ≤ η / 20 := by
        dsimp only [η]; field_simp [show L ≠ 0 by positivity] at hle ⊢; linarith
      have hinv : 20 / (21 * η) ≤ (η + (1 - ρ.re))⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hden_pos]
        linarith
      rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re]
      calc 20 / (21 * η) = 1 * (20 / (21 * η)) := (one_mul _).symm
        _ ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) * (η + (1 - ρ.re))⁻¹ :=
          mul_le_mul hm1 hinv (by positivity) (by positivity)
    rw [hp0] at hb0
    have hL_eq : L = (1000 * η)⁻¹ := by
      dsimp only [η]; field_simp [show L ≠ 0 by positivity]
    have hcomb : 0 ≤ 3 * (η⁻¹ + 27 * L₀) +
        4 * ((25 * η)⁻¹ + 27 * L - 20 / (21 * η)) +
        ((100 * η)⁻¹ + 27 * (2 * L)) := by
      linarith
    have hcomb' : 0 ≤ 3 * η⁻¹ + 4 * (25 * η)⁻¹ + (100 * η)⁻¹ - 4 * (20 / (21 * η)) +
        243 * L := by
      linarith
    rw [hL_eq] at hcomb'
    have hmul := mul_le_mul_of_nonneg_left hcomb' hη_pos.le
    have hsimp : η * (3 * η⁻¹ + 4 * (25 * η)⁻¹ + (100 * η)⁻¹ - 4 * (20 / (21 * η)) +
        243 * (1000 * η)⁻¹) = -(8327 / 21000 : ℝ) := by
      field_simp [hη_pos.ne']
      ring
    rw [mul_zero, hsimp] at hmul
    norm_num at hmul

/-- Any zero `ρ` of `ζ_K` inside the classical zero-free region
`1 - ρ.re ≤ 1 / (20000 * logConductorHeight 1 ρ.im)` must be real and simple
(`heckeZeroMult 1 ρ = 1`). -/
theorem heckeZeroMult_one_eq_one_of_zeroFree {ρ : ℂ}
    (hρ : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ ≠ 0)
    (hle : 1 - ρ.re ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ.im)) :
    ρ.im = 0 ∧ heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ = 1 := by
  have him : ρ.im = 0 := by
    by_contra hne
    exact absurd hle (not_le.mpr (zeroFree_heckeL_one_of_im_ne_zero hρ hne))
  refine ⟨him, ?_⟩
  have hL₀ : 1 < logConductorHeight (1 : PrimitiveRayClassCharacter K) 0 :=
    one_lt_logConductorHeight _ 0
  have hbox := sum_heckeZeroMult_zeroFreeBox_le_one (K := K) ({ρ} : Finset ℂ) (by
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    refine ⟨hρ, by rwa [him] at hle, ?_⟩
    rw [him, abs_zero]
    positivity)
  rw [Finset.sum_singleton] at hbox
  have hpos : 1 ≤ heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ := Nat.pos_of_ne_zero hρ
  omega

/-- **Uniqueness of the exceptional zero**: `ζ_K` has at most one zero (counted with multiplicity)
in `1 - ρ.re ≤ 1 / (20000 * logConductorHeight 1 ρ.im)`. -/
theorem unique_zero_in_zeroFree_heckeL_one {ρ₁ ρ₂ : ℂ}
    (h₁ : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ₁ ≠ 0)
    (hle₁ : 1 - ρ₁.re ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₁.im))
    (h₂ : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ₂ ≠ 0)
    (hle₂ : 1 - ρ₂.re ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₂.im)) :
    ρ₁ = ρ₂ := by
  by_contra hne
  have him₁ := (heckeZeroMult_one_eq_one_of_zeroFree h₁ hle₁).1
  have him₂ := (heckeZeroMult_one_eq_one_of_zeroFree h₂ hle₂).1
  have hL₀ : 1 < logConductorHeight (1 : PrimitiveRayClassCharacter K) 0 :=
    one_lt_logConductorHeight _ 0
  have hbox := sum_heckeZeroMult_zeroFreeBox_le_one (K := K) ({ρ₁, ρ₂} : Finset ℂ) (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · refine ⟨h₁, by rwa [him₁] at hle₁, ?_⟩
      rw [him₁, abs_zero]; positivity
    · refine ⟨h₂, by rwa [him₂] at hle₂, ?_⟩
      rw [him₂, abs_zero]; positivity)
  rw [Finset.sum_pair hne] at hbox
  have hp₁ : 1 ≤ heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ₁ := Nat.pos_of_ne_zero h₁
  have hp₂ : 1 ≤ heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ₂ := Nat.pos_of_ne_zero h₂
  omega

end TauCeti.LFunctions

end
