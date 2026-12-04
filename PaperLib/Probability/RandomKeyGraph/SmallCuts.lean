/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomKeyGraph.TreeCutBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Combinatorial Inequalities and Small-Range Cut Asymptotics in Random Key Graphs

This module establishes elementary binomial and convexity estimates together with the asymptotic
vanishing of small-component (`2 ≤ r ≤ R`) cut sums and divergence of the cutoff sequence
`keyCutCutoff` for strongly admissible random key graph scalings:

1. **Elementary combinatorial and convexity inequalities**:
   - `SimpleGraph.choose_le_exp_mul_div_pow`: `n.choose r ≤ (exp 1 * n / r) ^ r` (`1 ≤ r`);
   - `SimpleGraph.choose_mono_of_le_half`: unimodality `m.choose a ≤ m.choose b` (`a ≤ b ≤ m / 2`);
   - `SimpleGraph.sum_choose_le_two_pow`: `∑ r ∈ s, n.choose r ≤ 2 ^ n` when `s ⊆ [0, n]`;
   - `SimpleGraph.add_rpow_le_two_rpow_sub_one_mul`: `(x + y) ^ p ≤ 2 ^ (p - 1) * (x ^ p + y ^ p)`
     for `0 ≤ x`, `0 ≤ y`, and `1 ≤ p`.
2. **Cutoff divergence and fixed-size component limits (`2 ≤ r ≤ R`)**:
   `SimpleGraph.keyCutCutoff n K P = min (P / K - 1) (n / 2)` diverges to `+∞`, and both pieces of
   the two-piece threshold bound at `x = ⌊(1 + ε) K_n⌋₊` (`0 < ε < 1 / 2`) tend to `0` for each
   fixed `r ≥ 2`, yielding `SimpleGraph.tendsto_small_cuts_sum_zero`.

## Main declarations

* `SimpleGraph.choose_le_exp_mul_div_pow`, `SimpleGraph.choose_mono_of_le_half`,
  `SimpleGraph.sum_choose_le_two_pow`, `SimpleGraph.add_rpow_le_two_rpow_sub_one_mul`.
* `SimpleGraph.tendsto_rpow_neg_mul_log_add_keyDeviationSeq_decay`.
* `SimpleGraph.keyCutCutoff`, `SimpleGraph.tendsto_keyCutCutoff_atTop`.
* `SimpleGraph.tendsto_fixed_cut_connected_piece_zero`,
  `SimpleGraph.tendsto_fixed_cut_keyUnion_piece_zero`,
  `SimpleGraph.tendsto_small_cuts_sum_zero`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

namespace SimpleGraph

/-! ### 1. Combinatorial, Convexity, and Exponential-Decay Helpers -/

section CombinatorialAndAnalyticHelpers

/-- Stirling-free binomial upper bound: for `1 ≤ r`, `(n.choose r : ℝ) ≤ (exp 1 * n / r) ^ r`. -/
theorem choose_le_exp_mul_div_pow (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (n.choose r : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hdesc_nat : r.factorial * n.choose r ≤ n ^ r := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n r
  have hdesc : (n.choose r : ℝ) ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := by
    rw [le_div_iff₀ hrf_pos, mul_comm]
    exact_mod_cast hdesc_nat
  have htaylor : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (Real.exp 1) ^ r := by
    calc (r : ℝ) ^ r / (r.factorial : ℝ)
        ≤ Real.exp (r : ℝ) := Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg (α := ℝ) r) r
      _ = (Real.exp 1) ^ r := by rw [← Real.exp_nat_mul, mul_one]
  calc (n.choose r : ℝ)
      ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := hdesc
    _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) * (((n : ℝ) / (r : ℝ)) ^ r) := by
        rw [div_pow]
        field_simp [hr_pos.ne', hrf_pos.ne']
    _ ≤ (Real.exp 1) ^ r * (((n : ℝ) / (r : ℝ)) ^ r) :=
        mul_le_mul_of_nonneg_right htaylor (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r := by
        rw [← mul_pow, mul_div_assoc]

/-- Monotonicity of binomial coefficients on the lower half `a ≤ b ≤ m / 2`. -/
theorem choose_mono_of_le_half {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m / 2) :
    m.choose a ≤ m.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Subset sum bound `∑ r ∈ s, (n.choose r : ℝ) ≤ 2 ^ n` whenever every `r ∈ s` satisfies `r ≤ n`.
-/
theorem sum_choose_le_two_pow {n : ℕ} {s : Finset ℕ} (hs : ∀ r ∈ s, r ≤ n) :
    (∑ r ∈ s, (n.choose r : ℝ)) ≤ (2 : ℝ) ^ n := by
  have hsub : s ⊆ Finset.range (n + 1) := fun r hr ↦
    Finset.mem_range.mpr (by have := hs r hr; omega)
  calc (∑ r ∈ s, (n.choose r : ℝ))
      ≤ ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
    _ = ((∑ r ∈ Finset.range (n + 1), n.choose r : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
    _ = (2 : ℝ) ^ n := by rw [Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- Convexity inequality `(x + y) ^ p ≤ 2 ^ (p - 1) * (x ^ p + y ^ p)` for `0 ≤ x, y` and `1 ≤ p`.
-/
theorem add_rpow_le_two_rpow_sub_one_mul {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    (x + y) ^ p ≤ (2 : ℝ) ^ (p - 1) * (x ^ p + y ^ p) := by
  have h2 := (convexOn_rpow hp).2
  have hconv := @h2 x (Set.mem_Ici.mpr hx) y (Set.mem_Ici.mpr hy)
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hm := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
  have hlhs : (2 : ℝ) ^ p * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ^ p = (x + y) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    congr 1
    ring
  have hrhs : (2 : ℝ) ^ p * ((1 / 2 : ℝ) * x ^ p + (1 / 2 : ℝ) * y ^ p) =
      (2 : ℝ) ^ (p - 1) * (x ^ p + y ^ p) := by
    have h2 : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p / 2 := by
      rw [Real.rpow_sub two_pos, Real.rpow_one]
    rw [h2]
    ring
  linarith

private lemma tendsto_nat_rpow_neg_mul_log_rpow {β : ℝ} (hβ : 0 < β) (q : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-β) * (Real.log (n : ℝ)) ^ q) atTop (nhds 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q β hβ).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [Function.comp_def]
  rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-β), mul_comm]

/-- Asymptotic decay of
`(n : ℝ) ^ (-β) * (log n + keyDeviationSeq K P n) ^ p * exp (-c * keyDeviationSeq K P n)` to `0`
whenever `keyDeviationSeq K P → +∞`, `0 < β`, `0 < c`, and `1 ≤ p`. -/
theorem tendsto_rpow_neg_mul_log_add_keyDeviationSeq_decay {K P : ℕ → ℕ}
    (hα : Tendsto (keyDeviationSeq K P) atTop atTop)
    {β c p : ℝ} (hβ : 0 < β) (hc : 0 < c) (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (-β) * (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ p *
        Real.exp (-c * keyDeviationSeq K P n))
      atTop (nhds 0) := by
  let α : ℕ → ℝ := keyDeviationSeq K P
  have htermA : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (-β) * (Real.log (n : ℝ)) ^ p * Real.exp (-c * α n)) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_nat_rpow_neg_mul_log_rpow hβ p)
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      positivity
    · filter_upwards [eventually_ge_atTop 1, hα.eventually (eventually_ge_atTop 0)] with n hn1 hα0
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hexp_le : Real.exp (-c * α n) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      calc (n : ℝ) ^ (-β) * (Real.log (n : ℝ)) ^ p * Real.exp (-c * α n)
          ≤ (n : ℝ) ^ (-β) * (Real.log (n : ℝ)) ^ p * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (n : ℝ) ^ (-β) * (Real.log (n : ℝ)) ^ p := mul_one _
  have htermB : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (-β) * (α n) ^ p * Real.exp (-c * α n)) atTop (nhds 0) := by
    have hα_exp : Tendsto (fun n : ℕ ↦ (α n) ^ p * Real.exp (-c * α n)) atTop (nhds 0) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc).comp hα
    refine squeeze_zero' ?_ ?_ hα_exp
    · filter_upwards [hα.eventually (eventually_ge_atTop 0)] with n hα0
      positivity
    · filter_upwards [eventually_ge_atTop 1, hα.eventually (eventually_ge_atTop 0)] with n hn1 hα0
      have hn_le : (n : ℝ) ^ (-β) ≤ 1 := by
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1R (by linarith)
      calc (n : ℝ) ^ (-β) * (α n) ^ p * Real.exp (-c * α n)
          = (n : ℝ) ^ (-β) * ((α n) ^ p * Real.exp (-c * α n)) := by ring
        _ ≤ 1 * ((α n) ^ p * Real.exp (-c * α n)) :=
            mul_le_mul_of_nonneg_right hn_le (by positivity)
        _ = (α n) ^ p * Real.exp (-c * α n) := one_mul _
  have hupper : Tendsto (fun n : ℕ ↦
      (2 : ℝ) ^ (p - 1) *
        ((n : ℝ) ^ (-β) * (Real.log (n : ℝ)) ^ p * Real.exp (-c * α n) +
          (n : ℝ) ^ (-β) * (α n) ^ p * Real.exp (-c * α n))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ (p - 1))).mul (htermA.add htermB)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 1, hα.eventually (eventually_ge_atTop 0)] with n hn1 hα0
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    positivity
  · filter_upwards [eventually_ge_atTop 1, hα.eventually (eventually_ge_atTop 0)] with n hn1 hα0
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hconv := add_rpow_le_two_rpow_sub_one_mul hlog_nn hα0 hp
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hconv (Real.exp_pos (-c * α n)).le)
      (Real.rpow_nonneg (Nat.cast_nonneg n) (-β))
    linarith

end CombinatorialAndAnalyticHelpers

/-! ### 2. Cut Cutoff and Fixed-Size Cut Asymptotics (`2 ≤ r ≤ R`) -/

section SmallCuts

/-- Cutoff index `r_n(K, P) = min (P / K - 1) (n / 2)` separating medium and large cut regimes. -/
def keyCutCutoff (n K P : ℕ) : ℕ :=
  min (P / K - 1) (n / 2)

/-- Definitional unfolding of `SimpleGraph.keyCutCutoff`. -/
theorem keyCutCutoff_def (n K P : ℕ) :
    keyCutCutoff n K P = min (P / K - 1) (n / 2) := rfl

/-- Under any strongly admissible key-ring scaling `(K, P)`, `keyCutCutoff n (K n) (P n) → +∞`. -/
theorem tendsto_keyCutCutoff_atTop {K P : ℕ → ℕ} (hS : IsStronglyAdmissibleKeyScaling K P) :
    Tendsto (fun n : ℕ ↦ keyCutCutoff n (K n) (P n)) atTop atTop := by
  obtain ⟨_, hlin0, _, _⟩ := IsStronglyAdmissibleKeyScaling.consequences hS
  refine Filter.tendsto_atTop.mpr fun R ↦ ?_
  have hhalf : ∀ᶠ n : ℕ in atTop, R ≤ n / 2 := by
    filter_upwards [eventually_ge_atTop (2 * R)] with n hn
    omega
  have hdiv : ∀ᶠ n : ℕ in atTop, R ≤ P n / K n - 1 := by
    have hpos : (0 : ℝ) < 1 / ((R : ℝ) + 2) := by positivity
    filter_upwards [hlin0.eventually (Iio_mem_nhds hpos), eventually_ge_atTop 1] with n hlt hn1
    obtain ⟨hK1, _⟩ := hS.1.1 n hn1
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR2_pos : (0 : ℝ) < (R : ℝ) + 2 := by positivity
    have hmul : (K n : ℝ) * ((R : ℝ) + 2) < (P n : ℝ) := by
      have := (div_lt_div_iff₀ hP_pos hR2_pos).mp hlt
      linarith
    have hnat : K n * (R + 2) ≤ P n := le_of_lt (by exact_mod_cast hmul)
    have hquot : R + 2 ≤ P n / K n := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    omega
  filter_upwards [hdiv, hhalf] with n h1 h2
  exact le_min h1 h2

private lemma fixed_cut_connected_exp_le {K P : ℕ → ℕ} {n r : ℕ} {ε : ℝ}
    (hr : 1 ≤ r) (h2r : 2 * r ≤ n) (hε : 0 < ε) (hα0 : 0 ≤ keyDeviationSeq K P n)
    (hlog_small : Real.log (n : ℝ) / (n : ℝ) < 1 / ((r : ℝ) * (1 + ε))) :
    Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
        ((Nat.floor ((1 + ε) * (K n : ℝ)) : ℝ) + 1)) ≤
      Real.exp 1 * (n : ℝ) ^ (-(1 + ε)) *
        Real.exp (-((1 + ε) / 2) * keyDeviationSeq K P n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfloor_gt : (1 + ε) * (K n : ℝ) ≤ (Nat.floor ((1 + ε) * (K n : ℝ)) : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have hexp1 : -((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
        ((Nat.floor ((1 + ε) * (K n : ℝ)) : ℝ) + 1) ≤
      -((n - r : ℕ) : ℝ) * (1 + ε) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hfloor_gt
      (show 0 ≤ ((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) by positivity)
    have hrew : ((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) * ((1 + ε) * (K n : ℝ)) =
        ((n - r : ℕ) : ℝ) * (1 + ε) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) := by ring
    linarith
  rw [sq_div_eq_log_add_keyDeviationSeq (by omega), Nat.cast_sub (by omega : r ≤ n)] at hexp1
  have hrlog : (r : ℝ) * (1 + ε) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
    have hp_re : (0 : ℝ) < (r : ℝ) * (1 + ε) := by positivity
    have := (lt_div_iff₀' hp_re).mp hlog_small
    linarith
  have hhalf_nr : (1 / 2 : ℝ) ≤ ((n : ℝ) - (r : ℝ)) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have : 2 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2r
    linarith
  have hexp2 : -((n : ℝ) - (r : ℝ)) * (1 + ε) *
        ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) ≤
      1 - (1 + ε) * Real.log (n : ℝ) - ((1 + ε) / 2) * keyDeviationSeq K P n := by
    have hsplit : -((n : ℝ) - (r : ℝ)) * (1 + ε) *
          ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) =
        -(1 + ε) * Real.log (n : ℝ) +
          (r : ℝ) * (1 + ε) * (Real.log (n : ℝ) / (n : ℝ)) -
          (1 + ε) * (((n : ℝ) - (r : ℝ)) / (n : ℝ)) * keyDeviationSeq K P n := by
      field_simp [hn_pos.ne']
      ring
    have hα_mul : (1 + ε) * (1 / 2 : ℝ) * keyDeviationSeq K P n ≤
        (1 + ε) * (((n : ℝ) - (r : ℝ)) / (n : ℝ)) * keyDeviationSeq K P n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hhalf_nr (by positivity)) hα0
    linarith
  calc Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
          ((Nat.floor ((1 + ε) * (K n : ℝ)) : ℝ) + 1))
      = Real.exp (-((n : ℝ) - (r : ℝ)) * ((K n : ℝ) / (P n : ℝ)) *
          ((Nat.floor ((1 + ε) * (K n : ℝ)) : ℝ) + 1)) := by
        rw [Nat.cast_sub (by omega : r ≤ n)]
    _ ≤ Real.exp (1 - (1 + ε) * Real.log (n : ℝ) -
          ((1 + ε) / 2) * keyDeviationSeq K P n) := by
        exact Real.exp_le_exp.mpr (hexp1.trans hexp2)
    _ = Real.exp 1 * (n : ℝ) ^ (-(1 + ε)) *
          Real.exp (-((1 + ε) / 2) * keyDeviationSeq K P n) := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- **Fixed-`r` Connected-Component Exponential Decay**: for any strongly admissible scaling
`(K, P)` with `keyDeviationSeq K P → +∞`, integer `r ≥ 2`, and `ε > 0`,
`n.choose r * ℙ[inducedConnectedEvent (prefixVertFinset n r)] *
exp (-(n - r) * (K_n / P_n) * (⌊(1 + ε) K_n⌋₊ + 1)) → 0`. -/
theorem tendsto_fixed_cut_connected_piece_zero {K P : ℕ → ℕ}
    (hS : IsStronglyAdmissibleKeyScaling K P)
    (hα : Tendsto (keyDeviationSeq K P) atTop atTop)
    {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (n.choose r : ℝ) *
        (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
          (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
        Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
          ((Nat.floor ((1 + ε) * (K n : ℝ)) : ℝ) + 1)))
      atTop (nhds 0) := by
  obtain ⟨hsq0, _, _, _⟩ := IsStronglyAdmissibleKeyScaling.consequences hS
  have hdiv_1q := tendsto_one_sub_keyRingDisjointProb_div hS.1.1 hsq0
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hcore := tendsto_rpow_neg_mul_log_add_keyDeviationSeq_decay hα hε (c := (1 + ε) / 2)
    (p := ((r - 1 : ℕ) : ℝ)) (by positivity) (by exact_mod_cast (show 1 ≤ r - 1 by omega))
  let Cconst : ℝ := (Real.exp 1) ^ (r + 1) * (2 : ℝ) ^ (r - 1)
  have hbound_lim : Tendsto (fun n : ℕ ↦
      Cconst * ((n : ℝ) ^ (-ε) *
        (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ (((r - 1 : ℕ) : ℝ)) *
        Real.exp (-((1 + ε) / 2) * keyDeviationSeq K P n))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := Cconst)).mul hcore
  refine squeeze_zero' ?_ ?_ hbound_lim
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_ge_atTop (max 2 (2 * r)),
      hα.eventually (eventually_ge_atTop 0),
      hdiv_1q.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hlog_div.eventually (Iio_mem_nhds (show 0 < 1 / ((r : ℝ) * (1 + ε)) by positivity))]
      with n hn hα0 h1q_lt2 hlog_small
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have h2r : 2 * r ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨hK1, hKP⟩ := hS.1.1 n (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpref_ne : (prefixVertFinset n r).Nonempty := by
      rw [← Finset.card_pos, card_prefixVertFinset (by omega)]
      omega
    have hcay := keyRingAssignmentMeasure_real_inducedConnectedEvent_le_cayley
      (V := Fin n) (W := Fin (P n)) (K := K n) (by simpa using hKP) hpref_ne
    rw [Fintype.card_fin, card_prefixVertFinset (by omega)] at hcay
    have hbin := choose_le_exp_mul_div_pow n (r := r) (by omega)
    have hcomb : (n.choose r : ℝ) * ((r : ℝ) ^ (r - 2)) ≤ (Real.exp 1) ^ r * (n : ℝ) ^ r := by
      calc (n.choose r : ℝ) * ((r : ℝ) ^ (r - 2))
          ≤ (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r * (r : ℝ) ^ (r - 2) :=
            mul_le_mul_of_nonneg_right hbin (by positivity)
        _ = (Real.exp 1) ^ r * (n : ℝ) ^ r / (r : ℝ) ^ (2 : ℕ) := by
            have hr_sp : (r : ℝ) ^ r = (r : ℝ) ^ (r - 2) * (r : ℝ) ^ (2 : ℕ) := by
              rw [← pow_add, show r - 2 + 2 = r by omega]
            rw [div_pow, mul_pow, hr_sp]
            field_simp [pow_ne_zero (r - 2) hr_pos.ne', hr_pos.ne']
        _ ≤ (Real.exp 1) ^ r * (n : ℝ) ^ r :=
            div_le_self (by positivity) (by
              have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
              nlinarith)
    have h1q_le : 1 - keyRingDisjointProb (K n) (P n) ≤
        2 * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) := by
      have ht_pos : 0 < (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) :=
        div_pos (pow_pos (Nat.cast_pos.mpr hK1) 2) hP_pos
      have := (div_lt_iff₀ ht_pos).mp h1q_lt2
      rw [sq_div_eq_log_add_keyDeviationSeq (by omega)] at this
      linarith
    have hexp_le := fixed_cut_connected_exp_le (by omega) h2r hε hα0 hlog_small
    have hlogα_nn : 0 ≤ Real.log (n : ℝ) + keyDeviationSeq K P n :=
      add_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) hα0
    calc (n.choose r : ℝ) *
            (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
              (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
            Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
              ((Nat.floor ((1 + ε) * (K n : ℝ)) : ℝ) + 1))
        ≤ ((Real.exp 1) ^ r * (n : ℝ) ^ r *
            (2 * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ))) ^ (r - 1)) *
            (Real.exp 1 * (n : ℝ) ^ (-(1 + ε)) *
              Real.exp (-((1 + ε) / 2) * keyDeviationSeq K P n)) := by
          refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
          calc (n.choose r : ℝ) *
                (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                  (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r))
              ≤ (n.choose r : ℝ) * (((r : ℝ) ^ (r - 2)) *
                  (1 - keyRingDisjointProb (K n) (P n)) ^ (r - 1)) :=
                mul_le_mul_of_nonneg_left hcay (Nat.cast_nonneg _)
            _ = ((n.choose r : ℝ) * (r : ℝ) ^ (r - 2)) *
                  (1 - keyRingDisjointProb (K n) (P n)) ^ (r - 1) := by ring
            _ ≤ ((Real.exp 1) ^ r * (n : ℝ) ^ r) *
                  (2 * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ))) ^ (r - 1) :=
                mul_le_mul hcomb
                  (pow_le_pow_left₀ (sub_nonneg.mpr (keyRingDisjointProb_le_one _ _))
                    h1q_le (r - 1))
                  (pow_nonneg (sub_nonneg.mpr (keyRingDisjointProb_le_one _ _)) _)
                  (by positivity)
      _ = Cconst * ((n : ℝ) ^ (-ε) *
            (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ (((r - 1 : ℕ) : ℝ)) *
            Real.exp (-((1 + ε) / 2) * keyDeviationSeq K P n)) := by
          dsimp only [Cconst]
          rw [mul_pow, div_pow, Real.rpow_natCast]
          have hn_cancel : (n : ℝ) ^ r / (n : ℝ) ^ (r - 1) * (n : ℝ) ^ (-(1 + ε)) =
              (n : ℝ) ^ (-ε) := by
            have hdiv_n : (n : ℝ) ^ r / (n : ℝ) ^ (r - 1) = (n : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one, div_eq_iff (pow_ne_zero _ hn_pos.ne')]
              conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
            rw [hdiv_n, ← Real.rpow_add hn_pos]
            congr 1
            ring
          have hpow_e : (Real.exp 1) ^ r * Real.exp 1 = (Real.exp 1) ^ (r + 1) := by
            rw [pow_succ]
          calc ((Real.exp 1) ^ r * (n : ℝ) ^ r *
                  ((2 : ℝ) ^ (r - 1) *
                    ((Real.log (n : ℝ) + keyDeviationSeq K P n) ^ (r - 1) / (n : ℝ) ^ (r - 1)))) *
                  (Real.exp 1 * (n : ℝ) ^ (-(1 + ε)) *
                    Real.exp (-((1 + ε) / 2) * keyDeviationSeq K P n))
              = ((Real.exp 1) ^ r * Real.exp 1) * (2 : ℝ) ^ (r - 1) *
                  (((n : ℝ) ^ r / (n : ℝ) ^ (r - 1) * (n : ℝ) ^ (-(1 + ε))) *
                    (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ (r - 1) *
                    Real.exp (-((1 + ε) / 2) * keyDeviationSeq K P n)) := by ring
            _ = (Real.exp 1) ^ (r + 1) * (2 : ℝ) ^ (r - 1) *
                  ((n : ℝ) ^ (-ε) *
                    (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ (r - 1) *
                    Real.exp (-((1 + ε) / 2) * keyDeviationSeq K P n)) := by
                rw [hpow_e, hn_cancel]

private lemma fixed_cut_keyUnion_prod_le {K P r x : ℕ} {ε : ℝ}
    (hr : 2 ≤ r) (hK2 : 2 ≤ K) (hP1 : 1 ≤ P) (hx_pos : 1 ≤ x)
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hx_le : (x : ℝ) ≤ (1 + ε) * (K : ℝ)) (hx_lt : x < r * K)
    (hlin_Γ : (K : ℝ) / (P : ℝ) < 1 / ((1 + ε) * Real.exp ((1 + ε) / (1 - ε)))) :
    (P.choose x : ℝ) * ((x : ℝ) / (P : ℝ)) ^ (r * K) ≤
      (((1 + ε) * Real.exp ((1 + ε) / (1 - ε))) *
        ((K : ℝ) ^ (2 : ℕ) / (P : ℝ))) ^ (2 * ((r : ℝ) - 1 - ε)) := by
  let Γ : ℝ := (1 + ε) * Real.exp ((1 + ε) / (1 - ε))
  let p : ℝ := 2 * ((r : ℝ) - 1 - ε)
  have hΓ_pos : 0 < Γ := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_posR : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_pos
  have hdiff_pos : 0 < ((r * K - x : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbin_P := choose_le_exp_mul_div_pow P hx_pos
  have h1 : (P.choose x : ℝ) * ((x : ℝ) / (P : ℝ)) ^ (r * K) ≤
      (Real.exp ((x : ℝ) / ((r * K - x : ℕ) : ℝ)) * ((x : ℝ) / (P : ℝ))) ^ (r * K - x) := by
    calc (P.choose x : ℝ) * ((x : ℝ) / (P : ℝ)) ^ (r * K)
        ≤ (Real.exp 1 * (P : ℝ) / (x : ℝ)) ^ x * ((x : ℝ) / (P : ℝ)) ^ (r * K) :=
          mul_le_mul_of_nonneg_right hbin_P (by positivity)
      _ = (Real.exp 1) ^ x * ((x : ℝ) / (P : ℝ)) ^ (r * K - x) := by
          conv_lhs => rw [show r * K = x + (r * K - x) by omega, pow_add]
          rw [mul_div_assoc, mul_pow, mul_assoc]
          congr 1
          rw [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hx_posR.ne',
            div_self hP_pos.ne', one_pow, one_mul]
      _ = (Real.exp ((x : ℝ) / ((r * K - x : ℕ) : ℝ)) * ((x : ℝ) / (P : ℝ))) ^ (r * K - x) := by
          rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one,
            mul_div_cancel₀ _ hdiff_pos.ne']
  have hdiff_ge : (K : ℝ) * ((r : ℝ) - 1 - ε) ≤ ((r * K - x : ℕ) : ℝ) := by
    rw [Nat.cast_sub hx_lt.le, Nat.cast_mul]
    nlinarith
  have hratio_exp : (x : ℝ) / ((r * K - x : ℕ) : ℝ) ≤ (1 + ε) / (1 - ε) := by
    have h1e_pos : 0 < 1 - ε := by linarith
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr1e_pos : 0 < (r : ℝ) - 1 - ε := by linarith
    calc (x : ℝ) / ((r * K - x : ℕ) : ℝ)
        ≤ ((1 + ε) * (K : ℝ)) / ((K : ℝ) * ((r : ℝ) - 1 - ε)) := by
          rw [div_le_div_iff₀ hdiff_pos (mul_pos hK_pos hr1e_pos)]
          nlinarith
      _ = (1 + ε) / ((r : ℝ) - 1 - ε) := by field_simp [hK_pos.ne', hr1e_pos.ne']
      _ ≤ (1 + ε) / (1 - ε) := div_le_div_of_nonneg_left (by positivity) h1e_pos (by linarith)
  have hbase_le : Real.exp ((x : ℝ) / ((r * K - x : ℕ) : ℝ)) * ((x : ℝ) / (P : ℝ)) ≤
      Γ * ((K : ℝ) / (P : ℝ)) := by
    calc Real.exp ((x : ℝ) / ((r * K - x : ℕ) : ℝ)) * ((x : ℝ) / (P : ℝ))
        ≤ Real.exp ((1 + ε) / (1 - ε)) * (((1 + ε) * (K : ℝ)) / (P : ℝ)) :=
          mul_le_mul (Real.exp_le_exp.mpr hratio_exp)
            (div_le_div_of_nonneg_right hx_le hP_pos.le) (by positivity) (Real.exp_pos _).le
      _ = Γ * ((K : ℝ) / (P : ℝ)) := by dsimp only [Γ]; ring
  have hΓKP_lt1 : Γ * ((K : ℝ) / (P : ℝ)) < 1 := by
    have := (lt_div_iff₀' hΓ_pos).mp hlin_Γ
    linarith
  have hexp_ge_p : p ≤ ((r * K - x : ℕ) : ℝ) := by
    have hK2R : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp only [p]
    nlinarith
  have hp_pos : 0 ≤ p := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp only [p]
    linarith
  calc (P.choose x : ℝ) * ((x : ℝ) / (P : ℝ)) ^ (r * K)
      ≤ (Γ * ((K : ℝ) / (P : ℝ))) ^ (r * K - x) :=
        h1.trans (pow_le_pow_left₀ (by positivity) hbase_le _)
    _ = (Γ * ((K : ℝ) / (P : ℝ))) ^ (((r * K - x : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
    _ ≤ (Γ * ((K : ℝ) / (P : ℝ))) ^ p :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hΓKP_lt1.le hexp_ge_p
    _ ≤ (Γ * ((K : ℝ) ^ (2 : ℕ) / (P : ℝ))) ^ p := by
        refine Real.rpow_le_rpow (by positivity) ?_ hp_pos
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hP_pos.le) hΓ_pos.le
        have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
        nlinarith

private lemma fixed_cut_keyUnion_exp_le {K P : ℕ → ℕ} {n r : ℕ}
    (hr : 2 ≤ r) (h2r : 2 * r ≤ n) (hα0 : 0 ≤ keyDeviationSeq K P n)
    (hlog_small : Real.log (n : ℝ) / (n : ℝ) < 1 / (r : ℝ)) :
    Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) ≤
      Real.exp 1 * (n : ℝ) ^ (-1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * keyDeviationSeq K P n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [sq_div_eq_log_add_keyDeviationSeq (by omega), Nat.cast_sub (by omega : r ≤ n)]
  have hrlog : (r : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [(lt_div_iff₀' hr_pos).mp hlog_small]
  have hhalf_nr : (1 / 2 : ℝ) ≤ ((n : ℝ) - (r : ℝ)) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have : 2 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2r
    linarith
  have hineq : -((n : ℝ) - (r : ℝ)) * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) ≤
      1 - Real.log (n : ℝ) - (1 / 2 : ℝ) * keyDeviationSeq K P n := by
    have hsplit : -((n : ℝ) - (r : ℝ)) * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) =
        -Real.log (n : ℝ) + (r : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) -
          (((n : ℝ) - (r : ℝ)) / (n : ℝ)) * keyDeviationSeq K P n := by
      field_simp [hn_pos.ne']
      ring
    linarith [mul_le_mul_of_nonneg_right hhalf_nr hα0]
  calc Real.exp (-((n : ℝ) - (r : ℝ)) * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)))
      ≤ Real.exp (1 - Real.log (n : ℝ) - (1 / 2 : ℝ) * keyDeviationSeq K P n) :=
        Real.exp_le_exp.mpr hineq
    _ = Real.exp 1 * (n : ℝ) ^ (-1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * keyDeviationSeq K P n) := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- **Fixed-`r` Key-Union Tail Decay**: for any strongly admissible scaling `(K, P)` with
`keyDeviationSeq K P → +∞`, integer `r ≥ 2`, and `ε ∈ (0, 1 / 2)`,
`n.choose r * ℙ[|keyUnion (prefixVertFinset n r)| ≤ ⌊(1 + ε) K_n⌋₊] *
exp (-(n - r) * K_n^2 / P_n) → 0`. -/
theorem tendsto_fixed_cut_keyUnion_piece_zero {K P : ℕ → ℕ}
    (hS : IsStronglyAdmissibleKeyScaling K P)
    (hα : Tendsto (keyDeviationSeq K P) atTop atTop)
    {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦
      (n.choose r : ℝ) *
        (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
          {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ Nat.floor ((1 + ε) * (K n : ℝ))} *
        Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))))
      atTop (nhds 0) := by
  obtain ⟨_, hlin0, _, _⟩ := IsStronglyAdmissibleKeyScaling.consequences hS
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hreal.comp tendsto_natCast_atTop_atTop
  let Γ : ℝ := (1 + ε) * Real.exp ((1 + ε) / (1 - ε))
  have hΓ_pos : 0 < Γ := by positivity
  let p : ℝ := 2 * ((r : ℝ) - 1 - ε)
  have hp1 : 1 ≤ p := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp only [p]
    linarith
  let β : ℝ := (r : ℝ) - 1 - 2 * ε
  have hβ : 0 < β := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp only [β]
    linarith
  have hcore := tendsto_rpow_neg_mul_log_add_keyDeviationSeq_decay hα hβ
    (c := 1 / 2) (p := p) (by norm_num) hp1
  let Cconst : ℝ := Real.exp 1 * Γ ^ p
  have hbound_lim : Tendsto (fun n : ℕ ↦
      Cconst * ((n : ℝ) ^ (-β) *
        (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ p *
        Real.exp (-(1 / 2 : ℝ) * keyDeviationSeq K P n))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := Cconst)).mul hcore
  refine squeeze_zero' ?_ ?_ hbound_lim
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_ge_atTop (max 2 (2 * r)),
      hS.1.2,
      hα.eventually (eventually_ge_atTop 0),
      hlin0.eventually (Iio_mem_nhds (show 0 < min (1 / 2) (1 / Γ) by positivity)),
      hlog_div.eventually (Iio_mem_nhds (show 0 < 1 / (r : ℝ) by positivity))]
      with n hn hK2 hα0 hlin_small hlog_small
    have h2r : 2 * r ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨hK1, hKP⟩ := hS.1.1 n (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK_pos : (0 : ℝ) < (K n : ℝ) := Nat.cast_pos.mpr hK1
    set x : ℕ := Nat.floor ((1 + ε) * (K n : ℝ))
    have hx_ge_K : K n ≤ x :=
      Nat.le_floor (by nlinarith : (K n : ℝ) ≤ (1 + ε) * (K n : ℝ))
    have hx_le_real : (x : ℝ) ≤ (1 + ε) * (K n : ℝ) :=
      Nat.floor_le (by positivity)
    have hlin_half : (K n : ℝ) / (P n : ℝ) < 1 / 2 :=
      lt_of_lt_of_le hlin_small (min_le_left _ _)
    have hlin_Γ : (K n : ℝ) / (P n : ℝ) < 1 / Γ :=
      lt_of_lt_of_le hlin_small (min_le_right _ _)
    have hxP : x ≤ P n := by
      have : (x : ℝ) < (P n : ℝ) := by
        have := (div_lt_iff₀ hP_pos).mp hlin_half
        nlinarith
      exact le_of_lt (by exact_mod_cast this)
    have hx_pos : 1 ≤ x := le_trans hK1 hx_ge_K
    have hx_lt_rK : x < r * K n := by
      have : (x : ℝ) < (r : ℝ) * (K n : ℝ) := by
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        nlinarith
      exact_mod_cast this
    have hu_prob := keyRingAssignmentMeasure_real_card_keyUnion_le
      (V := Fin n) (W := Fin (P n)) (K := K n) (x := x)
      (by simpa using (show 1 ≤ P n by omega))
      (by simpa using hKP) (prefixVertFinset n r) (by simpa using hxP)
    rw [Fintype.card_fin, card_prefixVertFinset (by omega)] at hu_prob
    have hbin_n : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
      have hdesc : r.factorial * n.choose r ≤ n ^ r := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n r
      have h1 : 1 * n.choose r ≤ r.factorial * n.choose r :=
        Nat.mul_le_mul_right _ (Nat.factorial_pos r)
      exact_mod_cast (by omega : n.choose r ≤ n ^ r)
    have hprod_Gamma : ((P n).choose x : ℝ) * ((x : ℝ) / (P n : ℝ)) ^ (r * K n) ≤
        (Γ * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) ^ p :=
      fixed_cut_keyUnion_prod_le hr hK2 (by omega) hx_pos hε0 hε_half hx_le_real hx_lt_rK hlin_Γ
    have hexp_second := fixed_cut_keyUnion_exp_le hr h2r hα0 hlog_small
    have hlogα_nn : 0 ≤ Real.log (n : ℝ) + keyDeviationSeq K P n :=
      add_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) hα0
    calc (n.choose r : ℝ) *
            (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
              {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ x} *
            Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)))
        ≤ ((n : ℝ) ^ r * (Γ * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) ^ p) *
            (Real.exp 1 * (n : ℝ) ^ (-1 : ℝ) *
              Real.exp (-(1 / 2 : ℝ) * keyDeviationSeq K P n)) := by
          refine mul_le_mul ?_ hexp_second (Real.exp_pos _).le (by positivity)
          calc (n.choose r : ℝ) *
                (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                  {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ x}
              ≤ (n : ℝ) ^ r * (((P n).choose x : ℝ) * ((x : ℝ) / (P n : ℝ)) ^ (r * K n)) :=
                mul_le_mul hbin_n hu_prob measureReal_nonneg (by positivity)
            _ ≤ (n : ℝ) ^ r * (Γ * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) ^ p :=
                mul_le_mul_of_nonneg_left hprod_Gamma (by positivity)
      _ = Cconst * ((n : ℝ) ^ (-β) *
            (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ p *
            Real.exp (-(1 / 2 : ℝ) * keyDeviationSeq K P n)) := by
          dsimp only [Cconst]
          rw [sq_div_eq_log_add_keyDeviationSeq (by omega),
            Real.mul_rpow hΓ_pos.le (by positivity),
            Real.div_rpow hlogα_nn hn_pos.le]
          have hn_comb : (n : ℝ) ^ r / (n : ℝ) ^ p * (n : ℝ) ^ (-1 : ℝ) = (n : ℝ) ^ (-β) := by
            rw [← Real.rpow_natCast (n : ℝ) r, ← Real.rpow_sub hn_pos, ← Real.rpow_add hn_pos]
            congr 1
            dsimp only [p, β]
            ring
          calc ((n : ℝ) ^ r * (Γ ^ p *
                  ((Real.log (n : ℝ) + keyDeviationSeq K P n) ^ p / (n : ℝ) ^ p))) *
                  (Real.exp 1 * (n : ℝ) ^ (-1 : ℝ) *
                    Real.exp (-(1 / 2 : ℝ) * keyDeviationSeq K P n))
              = Real.exp 1 * Γ ^ p *
                  (((n : ℝ) ^ r / (n : ℝ) ^ p * (n : ℝ) ^ (-1 : ℝ)) *
                    (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ p *
                    Real.exp (-(1 / 2 : ℝ) * keyDeviationSeq K P n)) := by ring
            _ = Real.exp 1 * Γ ^ p *
                  ((n : ℝ) ^ (-β) *
                    (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ p *
                    Real.exp (-(1 / 2 : ℝ) * keyDeviationSeq K P n)) := by
                rw [hn_comb]

/-- **Small-Component Cut Sum Vanishing (`2 ≤ r ≤ R`)**: for any fixed `R : ℕ` and any strongly
admissible scaling `(K, P)` with `keyDeviationSeq K P → +∞`,
`∑ r ∈ Finset.Icc 2 R, (n.choose r : ℝ) * ℙ[isolatedComponentEvent (prefixVertFinset n r)] → 0`. -/
theorem tendsto_small_cuts_sum_zero {K P : ℕ → ℕ}
    (hS : IsStronglyAdmissibleKeyScaling K P)
    (hα : Tendsto (keyDeviationSeq K P) atTop atTop) (R : ℕ) :
    Tendsto (fun n : ℕ ↦
      ∑ r ∈ Finset.Icc 2 R, (n.choose r : ℝ) *
        (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
          (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r)))
      atTop (nhds 0) := by
  have hsum_fin : ∀ (s : Finset ℕ),
      (∀ r ∈ s, Tendsto (fun n : ℕ ↦ (n.choose r : ℝ) *
        (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
          (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r))) atTop (nhds 0)) →
      Tendsto (fun n : ℕ ↦ ∑ r ∈ s, (n.choose r : ℝ) *
        (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
          (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r))) atTop (nhds 0) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' hna ih =>
      have ha := hs a (Finset.mem_insert_self a s')
      have hs' := ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
      have hadd := ha.add hs'
      rw [add_zero] at hadd
      exact hadd.congr fun n ↦ (Finset.sum_insert hna).symm
  refine hsum_fin (Finset.Icc 2 R) ?_
  intro r hr
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  have hp1 := tendsto_fixed_cut_connected_piece_zero hS hα hr2 (ε := (1 / 4 : ℝ)) (by norm_num)
  have hp2 := tendsto_fixed_cut_keyUnion_piece_zero hS hα hr2 (ε := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  have hsum := hp2.add hp1
  rw [add_zero] at hsum
  refine squeeze_zero' (by filter_upwards with n; positivity) ?_ hsum
  filter_upwards [eventually_ge_atTop (max 1 r)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hrn : r ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hK1, hKP⟩ := hS.1.1 n hn1
  have hpref_ne : (prefixVertFinset n r).Nonempty := by
    rw [← Finset.card_pos, card_prefixVertFinset hrn]
    omega
  have htwo := keyRingAssignmentMeasure_real_isolatedComponentEvent_le_two_piece
    (V := Fin n) (W := Fin (P n)) (K := K n)
    (by simpa using (show 1 ≤ P n by omega))
    (by simpa using hKP) hpref_ne (Nat.floor ((1 + (1 / 4 : ℝ)) * (K n : ℝ)))
  rw [Fintype.card_fin, Fintype.card_fin, card_prefixVertFinset hrn] at htwo
  have hm := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (n.choose r))
  linarith

end SmallCuts

end SimpleGraph
