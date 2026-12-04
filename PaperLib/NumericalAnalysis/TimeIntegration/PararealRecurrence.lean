/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Two-Parameter Parareal Error Recurrences and Predictor–Corrector Bounds

This module develops the discrete comparison theory and closed-form binomial error bounds for
two-parameter parareal and surrogate-accelerated predictor–corrector recurrences:
1. **Exact reference recurrence and binomial bounds (`pararealRecurrenceExact`,
   `pararealHomogBound`, `pararealRecurrenceBound`)**: recursive reference sequence
   $E_{k, i}$ with $E_{k, 0} = 0$, $E_{0, i+1} = B E_{0, i} + \gamma$, and
   $E_{k+1, i+1} = B E_{k+1, i} + A E_{k, i} + \Lambda$, closed-form homogeneous and inhomogeneous
   binomial sums over `Finset.range (i - k)` (vanishing automatically on the subdiagonal $i \le k$),
   closed-interval `Finset.Icc 0 (i - k - 1)` representation when $k + 1 \le i$, and unconditional
   algebraic equality `pararealRecurrenceExact A B γ Λ k i = pararealRecurrenceBound A B γ Λ k i`
   for all $A, B, \gamma, \Lambda \in \mathbb{R}$ and $k, i \in \mathbb{N}$.
2. **Double-index comparison principles (`pararealRecurrence_le_on`, `pararealRecurrence_le`,
   `pararealRecurrence_le_of_nonneg_init`, `pararealRecurrence_le_homogeneous`)**: finite-horizon
   and global comparison theorems under $A \ge 0$ and $B \ge 0$, relaxation of the initial sweep
   growth factor $\beta_0 \le B$ for non-negative initial sweeps, homogeneous ($\Lambda = 0$)
   bounds, and subdiagonal vanishing $E_{k, i} \le 0$ ($E_{k, i} = 0$ when $E_{k, i} \ge 0$) for
   $i \le k$.
3. **Hockey-stick identity, power envelopes, and monotonicity (`sum_range_choose_add_eq`,
   `pararealHomogBound_le_choose_mul_max_pow`)**: upper-index hockey-stick summation
   $\sum_{l=0}^{m-1} \binom{l+k}{l} = \binom{m+k}{k+1}$, exact evaluation at $B = 1$,
   superlinear factor-$\binom{i}{k+1}$ envelope bound with $\max(1, B)^{i - k - 1}$, and
   non-negativity and monotonicity in all parameters $A, B, \gamma, \Lambda$ and in the slice
   index $i$.
4. **Seminormed predictor–corrector parareal error bounds
   (`norm_sub_seqTraj_pararealPredictor_le`, `norm_sub_seqTraj_pararealIter_le`)**: finite-horizon
   error estimates on arbitrary seminormed abelian groups for surrogate-corrected parareal
   iterations with defect $\eta \|U^{k+1}_i - U^k_i\| + \Lambda$, homogeneous and power-envelope
   specializations, and classical `pararealIter` error bounds.
5. **Sign-sharpness counterexamples (`exists_gt_pararealRecurrenceBound_of_neg_left`,
   `exists_gt_pararealRecurrenceBound_of_neg_right`)**: explicit counterexample sequences showing
   failure of the comparison principle whenever $A < 0$ or $B < 0$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `NumericalAnalysis.pararealRecurrenceExact`: recursive two-parameter parareal reference sequence.
- `NumericalAnalysis.pararealHomogBound`: closed-form homogeneous parareal binomial bound.
- `NumericalAnalysis.pararealRecurrenceBound`: closed-form inhomogeneous parareal binomial bound.

## Main results

- `NumericalAnalysis.pararealHomogBound_eq_Icc`,
  `NumericalAnalysis.pararealRecurrenceBound_eq_add_sum_homog`,
  `NumericalAnalysis.pararealRecurrenceExact_eq_bound`: closed-interval summation rewriting for
  $k + 1 \le i$, additive superposition over inhomogeneous sweeps, and unconditional equality
  between the recursive reference sequence and the closed-form binomial formula.
- `NumericalAnalysis.pararealRecurrence_le_on`, `NumericalAnalysis.pararealRecurrence_le`,
  `NumericalAnalysis.pararealRecurrence_le_on_of_nonneg_init`,
  `NumericalAnalysis.pararealRecurrence_le_of_nonneg_init`,
  `NumericalAnalysis.pararealRecurrence_le_on_homogeneous`,
  `NumericalAnalysis.pararealRecurrence_le_homogeneous`,
  `NumericalAnalysis.pararealRecurrence_le_zero_of_le`,
  `NumericalAnalysis.pararealRecurrence_eq_zero_of_le`: double-index comparison theorems and
  subdiagonal vanishing.
- `NumericalAnalysis.sum_range_choose_add_eq`, `NumericalAnalysis.pararealHomogBound_one_right`,
  `NumericalAnalysis.pararealHomogBound_le_choose_mul_max_pow`,
  `NumericalAnalysis.pararealHomogBound_nonneg`,
  `NumericalAnalysis.pararealRecurrenceBound_nonneg`,
  `NumericalAnalysis.pararealHomogBound_mono_params`,
  `NumericalAnalysis.pararealRecurrenceBound_mono_params`,
  `NumericalAnalysis.pararealHomogBound_mono_right`,
  `NumericalAnalysis.pararealRecurrenceBound_mono_right`: hockey-stick identity, power-envelope
  bound, non-negativity, and parameter and slice monotonicity.
- `NumericalAnalysis.norm_sub_seqTraj_pararealPredictor_le`,
  `NumericalAnalysis.norm_sub_seqTraj_pararealPredictor_le_homog`,
  `NumericalAnalysis.norm_sub_seqTraj_pararealPredictor_le_choose_mul_max_pow`,
  `NumericalAnalysis.norm_sub_seqTraj_pararealIter_le`: seminormed error bounds for surrogate
  predictor–corrector and classical parareal iterations.
- `NumericalAnalysis.exists_gt_pararealRecurrenceBound_of_neg_left`,
  `NumericalAnalysis.exists_gt_pararealRecurrenceBound_of_neg_right`: sign-sharpness
  counterexamples for $A < 0$ and $B < 0$.

## References

- J.-L. Lions, Y. Maday, and G. Turinici, *Résolution d'EDP par un schéma en temps «pararéel»*,
  C. R. Acad. Sci. Paris Sér. I Math. **332** (2001), no. 7, 661–668.
- M. J. Gander and S. Vandewalle, *Analysis of the parareal time-parallel time-integration
  method*, SIAM J. Sci. Comput. **29** (2007), no. 2, 556–578.
- M. J. Gander and E. Hairer, *Nonlinear convergence analysis for the parareal algorithm*, in
  *Domain Decomposition Methods in Science and Engineering XVII*, Lect. Notes Comput. Sci. Eng.
  **60**, Springer, Berlin, 2008, 45–56.

## Tags

parareal, time integration, predictor-corrector, two-parameter recurrence, binomial bound
-/

public section

namespace NumericalAnalysis

section ExactRecurrenceAndBounds

/-- Exact two-parameter parareal reference sequence $\mathcal{E}_{A, B, \gamma, \Lambda}(k, i)$ on
$\mathbb{N} \times \mathbb{N}$, defined recursively by $\mathcal{E}(k, 0) = 0$,
$\mathcal{E}(0, i + 1) = B \mathcal{E}(0, i) + \gamma$, and
$\mathcal{E}(k + 1, i + 1) = B \mathcal{E}(k + 1, i) + A \mathcal{E}(k, i) + \Lambda$. -/
@[expose] def pararealRecurrenceExact (A B γ Λ : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, i + 1 => B * pararealRecurrenceExact A B γ Λ 0 i + γ
  | k + 1, i + 1 =>
      B * pararealRecurrenceExact A B γ Λ (k + 1) i +
        A * pararealRecurrenceExact A B γ Λ k i + Λ

/-- Equational unfolding of `pararealRecurrenceExact` at outer sweep $k$ and slice index $i$. -/
lemma pararealRecurrenceExact_def (A B γ Λ : ℝ) (k i : ℕ) :
    pararealRecurrenceExact A B γ Λ k i =
      match k, i with
      | _, 0 => 0
      | 0, m + 1 => B * pararealRecurrenceExact A B γ Λ 0 m + γ
      | m + 1, n + 1 =>
          B * pararealRecurrenceExact A B γ Λ (m + 1) n +
            A * pararealRecurrenceExact A B γ Λ m n + Λ := by
  cases k <;> cases i <;> rfl

/-- Initial-slice boundary condition $\mathcal{E}_{A, B, \gamma, \Lambda}(k, 0) = 0$. -/
@[simp, grind =]
lemma pararealRecurrenceExact_zero_right (A B γ Λ : ℝ) (k : ℕ) :
    pararealRecurrenceExact A B γ Λ k 0 = 0 := by
  cases k <;> rfl

/-- Initial-sweep recurrence
$\mathcal{E}_{A, B, \gamma, \Lambda}(0, i + 1) =
B \mathcal{E}_{A, B, \gamma, \Lambda}(0, i) + \gamma$. -/
@[simp, grind =]
lemma pararealRecurrenceExact_zero_left_succ (A B γ Λ : ℝ) (i : ℕ) :
    pararealRecurrenceExact A B γ Λ 0 (i + 1) = B * pararealRecurrenceExact A B γ Λ 0 i + γ := rfl

/-- Two-parameter step recurrence
$\mathcal{E}(k + 1, i + 1) = B \mathcal{E}(k + 1, i) + A \mathcal{E}(k, i) + \Lambda$. -/
@[simp, grind =]
lemma pararealRecurrenceExact_succ_succ (A B γ Λ : ℝ) (k i : ℕ) :
    pararealRecurrenceExact A B γ Λ (k + 1) (i + 1) =
      B * pararealRecurrenceExact A B γ Λ (k + 1) i +
        A * pararealRecurrenceExact A B γ Λ k i + Λ := rfl

/-- Closed-form homogeneous parareal binomial bound
$\mathcal{H}_{A, B, \gamma}(k, i) = \gamma A^k \sum_{l=0}^{i-k-1} \binom{l + k}{l} B^l$, indexed
over `Finset.range (i - k)` so that $\mathcal{H}_{A, B, \gamma}(k, i) = 0$ whenever $i \le k$. -/
@[expose] def pararealHomogBound (A B γ : ℝ) (k i : ℕ) : ℝ :=
  γ * A ^ k * ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B ^ l

/-- Definitional unfolding of `pararealHomogBound`. -/
lemma pararealHomogBound_def (A B γ : ℝ) (k i : ℕ) :
    pararealHomogBound A B γ k i =
      γ * A ^ k * ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B ^ l := rfl

/-- At slice $i = 0$, `pararealHomogBound` vanishes for every sweep $k \in \mathbb{N}$. -/
@[simp, grind =]
lemma pararealHomogBound_zero_right (A B γ : ℝ) (k : ℕ) :
    pararealHomogBound A B γ k 0 = 0 := by
  simp only [pararealHomogBound_def, Nat.zero_sub, Finset.range_zero, Finset.sum_empty, mul_zero]

/-- On the subdiagonal $i \le k$, `pararealHomogBound` vanishes identically. -/
@[grind =]
lemma pararealHomogBound_of_le (A B γ : ℝ) {k i : ℕ} (hik : i ≤ k) :
    pararealHomogBound A B γ k i = 0 := by
  rw [pararealHomogBound_def, Nat.sub_eq_zero_of_le hik, Finset.range_zero, Finset.sum_empty,
    mul_zero]

/-- At sweep $k = 0$, `pararealHomogBound` reduces to the geometric sum
$\gamma \sum_{l=0}^{i-1} B^l$. -/
lemma pararealHomogBound_zero_left (A B γ : ℝ) (i : ℕ) :
    pararealHomogBound A B γ 0 i = γ * ∑ l ∈ Finset.range i, B ^ l := by
  rw [pararealHomogBound_def, pow_zero, mul_one, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [add_zero, Nat.choose_self, Nat.cast_one, one_mul]

/-- Initial-sweep recurrence
$\mathcal{H}_{A, B, \gamma}(0, i + 1) = B \mathcal{H}_{A, B, \gamma}(0, i) + \gamma$. -/
@[simp, grind =]
lemma pararealHomogBound_zero_left_succ (A B γ : ℝ) (i : ℕ) :
    pararealHomogBound A B γ 0 (i + 1) = B * pararealHomogBound A B γ 0 i + γ := by
  rw [pararealHomogBound_zero_left, pararealHomogBound_zero_left, Finset.sum_range_succ', pow_zero]
  have hsum : ∑ x ∈ Finset.range i, B ^ (x + 1) = B * ∑ x ∈ Finset.range i, B ^ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ pow_succ' B x
  rw [hsum]
  ring

private lemma binomial_power_step (B : ℝ) (k d : ℕ) :
    B * (∑ l ∈ Finset.range d, ((l + (k + 1)).choose l : ℝ) * B ^ l) +
        ∑ l ∈ Finset.range (d + 1), ((l + k).choose l : ℝ) * B ^ l =
      ∑ l ∈ Finset.range (d + 1), ((l + (k + 1)).choose l : ℝ) * B ^ l := by
  rw [Finset.sum_range_succ' _ d, Finset.sum_range_succ' _ d, zero_add, zero_add,
    Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Finset.mul_sum]
  have hmerge :
      (∑ x ∈ Finset.range d, B * (((x + (k + 1)).choose x : ℝ) * B ^ x)) +
          ∑ x ∈ Finset.range d, (((x + 1 + k).choose (x + 1) : ℝ) * B ^ (x + 1)) =
        ∑ x ∈ Finset.range d, (((x + 1 + (k + 1)).choose (x + 1) : ℝ) * B ^ (x + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hchoose : (l + k + 1).choose l + (l + k + 1).choose (l + 1) =
        (l + 1 + (k + 1)).choose (l + 1) := by
      have hp := (Nat.choose_succ_succ (l + k + 1) l).symm
      have hidx : (l + k + 1).succ = l + 1 + (k + 1) := by omega
      rwa [hidx] at hp
    have hidx' : l + (k + 1) = l + k + 1 := by omega
    have hidx'' : l + 1 + k = l + k + 1 := by omega
    rw [hidx', hidx'', ← hchoose, Nat.cast_add]
    ring
  linarith [hmerge]

/-- Homogeneous two-parameter step identity
$\mathcal{H}_{A, B, \gamma}(k + 1, i + 1) =
B \mathcal{H}_{A, B, \gamma}(k + 1, i) + A \mathcal{H}_{A, B, \gamma}(k, i)$. -/
@[simp, grind =]
lemma pararealHomogBound_succ_succ (A B γ : ℝ) (k i : ℕ) :
    pararealHomogBound A B γ (k + 1) (i + 1) =
      B * pararealHomogBound A B γ (k + 1) i + A * pararealHomogBound A B γ k i := by
  by_cases hik : i ≤ k
  · have hik1 : i + 1 ≤ k + 1 := Nat.succ_le_succ hik
    have hik' : i ≤ k + 1 := Nat.le_succ_of_le hik
    rw [pararealHomogBound_of_le A B γ hik1, pararealHomogBound_of_le A B γ hik',
      pararealHomogBound_of_le A B γ hik]
    ring
  · set d := i - (k + 1)
    have hsub1 : (i + 1) - (k + 1) = d + 1 := by omega
    have hsub2 : i - k = d + 1 := by omega
    have hsub3 : i - (k + 1) = d := rfl
    rw [pararealHomogBound_def, pararealHomogBound_def, pararealHomogBound_def,
      hsub1, hsub2, hsub3, pow_succ' A k]
    calc
      γ * (A * A ^ k) * ∑ l ∈ Finset.range (d + 1), ((l + (k + 1)).choose l : ℝ) * B ^ l
        = γ * (A * A ^ k) *
            (B * (∑ l ∈ Finset.range d, ((l + (k + 1)).choose l : ℝ) * B ^ l) +
              ∑ l ∈ Finset.range (d + 1), ((l + k).choose l : ℝ) * B ^ l) := by
          rw [binomial_power_step]
      _ = B * (γ * (A * A ^ k) * ∑ l ∈ Finset.range d, ((l + (k + 1)).choose l : ℝ) * B ^ l) +
            A * (γ * A ^ k * ∑ l ∈ Finset.range (d + 1), ((l + k).choose l : ℝ) * B ^ l) := by
          ring

/-- When $\gamma = 0$, `pararealHomogBound` vanishes for all $A, B \in \mathbb{R}$ and
$k, i \in \mathbb{N}$. -/
lemma pararealHomogBound_zero_gamma (A B : ℝ) (k i : ℕ) :
    pararealHomogBound A B 0 k i = 0 := by
  rw [pararealHomogBound_def, zero_mul, zero_mul]

/-- Closed-interval summation form of `pararealHomogBound`: whenever $k + 1 \le i$, the range
`Finset.range (i - k)` coincides with `Finset.Icc 0 (i - k - 1)`. -/
theorem pararealHomogBound_eq_Icc (A B γ : ℝ) {k i : ℕ} (hki : k + 1 ≤ i) :
    pararealHomogBound A B γ k i =
      γ * A ^ k * ∑ l ∈ Finset.Icc 0 (i - k - 1), ((l + k).choose l : ℝ) * B ^ l := by
  rw [pararealHomogBound_def]
  congr 1
  have hset : Finset.range (i - k) = Finset.Icc 0 (i - k - 1) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_Icc, zero_le, true_and]
    omega
  rw [hset]

/-- Full inhomogeneous parareal binomial recurrence bound
$\mathcal{B}_{A, B, \gamma, \Lambda}(k, i) = \mathcal{H}_{A, B, \gamma}(k, i) +
\Lambda \sum_{j=0}^{k-1} A^j \sum_{l=0}^{i-j-1} \binom{l + j}{l} B^l$. -/
@[expose] def pararealRecurrenceBound (A B γ Λ : ℝ) (k i : ℕ) : ℝ :=
  pararealHomogBound A B γ k i +
    Λ * ∑ j ∈ Finset.range k, A ^ j * ∑ l ∈ Finset.range (i - j), ((l + j).choose l : ℝ) * B ^ l

/-- Definitional unfolding of `pararealRecurrenceBound`. -/
lemma pararealRecurrenceBound_def (A B γ Λ : ℝ) (k i : ℕ) :
    pararealRecurrenceBound A B γ Λ k i =
      pararealHomogBound A B γ k i +
        Λ * ∑ j ∈ Finset.range k,
          A ^ j * ∑ l ∈ Finset.range (i - j), ((l + j).choose l : ℝ) * B ^ l := rfl

/-- Superposition representation expressing `pararealRecurrenceBound` as `pararealHomogBound` plus
the sum of homogeneous kernels with initial forcing $\Lambda$ across sweeps $0 \le j < k$. -/
lemma pararealRecurrenceBound_eq_add_sum_homog (A B γ Λ : ℝ) (k i : ℕ) :
    pararealRecurrenceBound A B γ Λ k i =
      pararealHomogBound A B γ k i + ∑ j ∈ Finset.range k, pararealHomogBound A B Λ j i := by
  rw [pararealRecurrenceBound_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pararealHomogBound_def, mul_assoc]

/-- Homogeneous specialization ($\Lambda = 0$) of `pararealRecurrenceBound`. -/
@[simp, grind =]
lemma pararealRecurrenceBound_zero_inhomog (A B γ : ℝ) (k i : ℕ) :
    pararealRecurrenceBound A B γ 0 k i = pararealHomogBound A B γ k i := by
  rw [pararealRecurrenceBound_def, zero_mul, add_zero]

/-- At slice $i = 0$, `pararealRecurrenceBound` vanishes for every sweep $k \in \mathbb{N}$. -/
@[simp, grind =]
lemma pararealRecurrenceBound_zero_right (A B γ Λ : ℝ) (k : ℕ) :
    pararealRecurrenceBound A B γ Λ k 0 = 0 := by
  rw [pararealRecurrenceBound_eq_add_sum_homog, pararealHomogBound_zero_right, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ pararealHomogBound_zero_right A B Λ j

/-- At sweep $k = 0$, `pararealRecurrenceBound` coincides with `pararealHomogBound`. -/
lemma pararealRecurrenceBound_zero_left (A B γ Λ : ℝ) (i : ℕ) :
    pararealRecurrenceBound A B γ Λ 0 i = pararealHomogBound A B γ 0 i := by
  rw [pararealRecurrenceBound_def, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]

/-- Initial-sweep recurrence
$\mathcal{B}_{A, B, \gamma, \Lambda}(0, i + 1) =
B \mathcal{B}_{A, B, \gamma, \Lambda}(0, i) + \gamma$. -/
@[simp, grind =]
lemma pararealRecurrenceBound_zero_left_succ (A B γ Λ : ℝ) (i : ℕ) :
    pararealRecurrenceBound A B γ Λ 0 (i + 1) = B * pararealRecurrenceBound A B γ Λ 0 i + γ := by
  rw [pararealRecurrenceBound_zero_left, pararealRecurrenceBound_zero_left,
    pararealHomogBound_zero_left_succ]

/-- Full two-parameter step identity
$\mathcal{B}(k + 1, i + 1) = B \mathcal{B}(k + 1, i) + A \mathcal{B}(k, i) + \Lambda$. -/
@[simp, grind =]
lemma pararealRecurrenceBound_succ_succ (A B γ Λ : ℝ) (k i : ℕ) :
    pararealRecurrenceBound A B γ Λ (k + 1) (i + 1) =
      B * pararealRecurrenceBound A B γ Λ (k + 1) i +
        A * pararealRecurrenceBound A B γ Λ k i + Λ := by
  rw [pararealRecurrenceBound_eq_add_sum_homog A B γ Λ (k + 1) (i + 1),
    pararealRecurrenceBound_eq_add_sum_homog A B γ Λ (k + 1) i,
    pararealRecurrenceBound_eq_add_sum_homog A B γ Λ k i,
    pararealHomogBound_succ_succ, Finset.sum_range_succ' _ k, Finset.sum_range_succ' _ k,
    pararealHomogBound_zero_left_succ]
  have hsum :
      ∑ j ∈ Finset.range k, pararealHomogBound A B Λ (j + 1) (i + 1) =
        B * (∑ j ∈ Finset.range k, pararealHomogBound A B Λ (j + 1) i) +
          A * (∑ j ∈ Finset.range k, pararealHomogBound A B Λ j i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ pararealHomogBound_succ_succ A B Λ j i
  linarith [hsum]

/-- Homogeneous subdiagonal vanishing of `pararealRecurrenceBound`: when $\Lambda = 0$ and
$i \le k$, $\mathcal{B}_{A, B, \gamma, 0}(k, i) = 0$. -/
@[grind =]
lemma pararealRecurrenceBound_of_le (A B γ : ℝ) {k i : ℕ} (hik : i ≤ k) :
    pararealRecurrenceBound A B γ 0 k i = 0 := by
  rw [pararealRecurrenceBound_zero_inhomog, pararealHomogBound_of_le A B γ hik]

/-- Exact closed-form representation of the two-parameter parareal recurrence: for all parameters
$A, B, \gamma, \Lambda \in \mathbb{R}$ and all indices $k, i \in \mathbb{N}$ (with zero sign
restrictions), `pararealRecurrenceExact` equals `pararealRecurrenceBound`. -/
theorem pararealRecurrenceExact_eq_bound (A B γ Λ : ℝ) (k i : ℕ) :
    pararealRecurrenceExact A B γ Λ k i = pararealRecurrenceBound A B γ Λ k i := by
  induction i generalizing k with
  | zero =>
    rw [pararealRecurrenceExact_zero_right, pararealRecurrenceBound_zero_right]
  | succ i ih =>
    cases k with
    | zero =>
      rw [pararealRecurrenceExact_zero_left_succ, ih 0, pararealRecurrenceBound_zero_left_succ]
    | succ k =>
      rw [pararealRecurrenceExact_succ_succ, ih (k + 1), ih k, pararealRecurrenceBound_succ_succ]

/-- Homogeneous specialization ($\Lambda = 0$) of `pararealRecurrenceExact`: for all
$A, B, \gamma \in \mathbb{R}$ and $k, i \in \mathbb{N}$,
$\mathcal{E}_{A, B, \gamma, 0}(k, i) = \mathcal{H}_{A, B, \gamma}(k, i)$. -/
lemma pararealRecurrenceExact_zero_inhomog (A B γ : ℝ) (k i : ℕ) :
    pararealRecurrenceExact A B γ 0 k i = pararealHomogBound A B γ k i := by
  rw [pararealRecurrenceExact_eq_bound, pararealRecurrenceBound_zero_inhomog]

/-- When $\Lambda = 0$ and $i \le k$, `pararealRecurrenceExact` vanishes identically. -/
lemma pararealRecurrenceExact_of_le (A B γ : ℝ) {k i : ℕ} (hik : i ≤ k) :
    pararealRecurrenceExact A B γ 0 k i = 0 := by
  rw [pararealRecurrenceExact_zero_inhomog, pararealHomogBound_of_le A B γ hik]

end ExactRecurrenceAndBounds

section DoubleIndexComparison

/-- Finite-horizon double-index comparison theorem: if $A \ge 0$, $B \ge 0$, $E_{k, 0} \le 0$ for
$k \le K$, $E_{0, i+1} \le B E_{0, i} + \gamma$ for $i < N$, and
$E_{k+1, i+1} \le B E_{k+1, i} + A E_{k, i} + \Lambda$ for $k < K$ and $i < N$, then
$E_{k, i} \le \mathcal{B}_{A, B, \gamma, \Lambda}(k, i)$ for all $k \le K$ and $i \le N$. -/
theorem pararealRecurrence_le_on {E : ℕ → ℕ → ℝ} {A B γ Λ : ℝ} {K N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k ≤ K, E k 0 ≤ 0)
    (hinit : ∀ i < N, E 0 (i + 1) ≤ B * E 0 i + γ)
    (hstep : ∀ k < K, ∀ i < N, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ N) :
    E k i ≤ pararealRecurrenceBound A B γ Λ k i := by
  induction i generalizing k with
  | zero =>
    rw [pararealRecurrenceBound_zero_right]
    exact h0 k hk
  | succ i ih =>
    have hi_lt : i < N := Nat.lt_of_succ_le hi
    have hi_le : i ≤ N := Nat.le_of_lt hi_lt
    cases k with
    | zero =>
      rw [pararealRecurrenceBound_zero_left_succ]
      have h1 := hinit i hi_lt
      have h2 := mul_le_mul_of_nonneg_left (ih (Nat.zero_le K) hi_le) hB
      linarith
    | succ k =>
      have hk_lt : k < K := Nat.lt_of_succ_le hk
      have hk_le : k ≤ K := Nat.le_of_lt hk_lt
      rw [pararealRecurrenceBound_succ_succ]
      have h1 := hstep k hk_lt i hi_lt
      have h2 := mul_le_mul_of_nonneg_left (ih hk hi_le) hB
      have h3 := mul_le_mul_of_nonneg_left (ih hk_le hi_le) hA
      linarith

/-- Global double-index comparison theorem: if $A \ge 0$, $B \ge 0$, $E_{k, 0} \le 0$ for all $k$,
$E_{0, i+1} \le B E_{0, i} + \gamma$ for all $i$, and
$E_{k+1, i+1} \le B E_{k+1, i} + A E_{k, i} + \Lambda$ for all $k, i \in \mathbb{N}$, then
$E_{k, i} \le \mathcal{B}_{A, B, \gamma, \Lambda}(k, i)$ for all $k, i \in \mathbb{N}$. -/
theorem pararealRecurrence_le {E : ℕ → ℕ → ℝ} {A B γ Λ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k, E k 0 ≤ 0)
    (hinit : ∀ i, E 0 (i + 1) ≤ B * E 0 i + γ)
    (hstep : ∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ)
    (k i : ℕ) :
    E k i ≤ pararealRecurrenceBound A B γ Λ k i :=
  pararealRecurrence_le_on hA hB (fun m _ ↦ h0 m) (fun m _ ↦ hinit m)
    (fun m _ n _ ↦ hstep m n) le_rfl le_rfl

/-- Finite-horizon comparison theorem with relaxed initial growth factor $\beta_0 \le B$: when
$E_{0, i} \ge 0$ and $E_{0, i+1} \le \beta_0 E_{0, i} + \gamma$ for $i < N$, the bound
$E_{k, i} \le \mathcal{B}_{A, B, \gamma, \Lambda}(k, i)$ holds for all $k \le K$ and $i \le N$. -/
theorem pararealRecurrence_le_on_of_nonneg_init {E : ℕ → ℕ → ℝ} {A B β₀ γ Λ : ℝ} {K N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hβ₀ : β₀ ≤ B)
    (hE0_nonneg : ∀ i < N, 0 ≤ E 0 i)
    (h0 : ∀ k ≤ K, E k 0 ≤ 0)
    (hinit : ∀ i < N, E 0 (i + 1) ≤ β₀ * E 0 i + γ)
    (hstep : ∀ k < K, ∀ i < N, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ N) :
    E k i ≤ pararealRecurrenceBound A B γ Λ k i := by
  refine pararealRecurrence_le_on hA hB h0 (fun m hm ↦ ?_) hstep hk hi
  linarith [hinit m hm, mul_le_mul_of_nonneg_right hβ₀ (hE0_nonneg m hm)]

/-- Global comparison theorem with relaxed initial growth factor $\beta_0 \le B$: when
$E_{0, i} \ge 0$ and $E_{0, i+1} \le \beta_0 E_{0, i} + \gamma$ for all $i \in \mathbb{N}$, one has
$E_{k, i} \le \mathcal{B}_{A, B, \gamma, \Lambda}(k, i)$ for all $k, i \in \mathbb{N}$. -/
theorem pararealRecurrence_le_of_nonneg_init {E : ℕ → ℕ → ℝ} {A B β₀ γ Λ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hβ₀ : β₀ ≤ B)
    (hE0_nonneg : ∀ i, 0 ≤ E 0 i)
    (h0 : ∀ k, E k 0 ≤ 0)
    (hinit : ∀ i, E 0 (i + 1) ≤ β₀ * E 0 i + γ)
    (hstep : ∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ)
    (k i : ℕ) :
    E k i ≤ pararealRecurrenceBound A B γ Λ k i :=
  pararealRecurrence_le_on_of_nonneg_init hA hB hβ₀ (fun m _ ↦ hE0_nonneg m)
    (fun m _ ↦ h0 m) (fun m _ ↦ hinit m) (fun m _ n _ ↦ hstep m n) le_rfl le_rfl

/-- Finite-horizon homogeneous ($\Lambda = 0$) comparison theorem bounding $E_{k, i}$ by
`pararealHomogBound A B γ k i` for $k \le K$ and $i \le N$. -/
theorem pararealRecurrence_le_on_homogeneous {E : ℕ → ℕ → ℝ} {A B γ : ℝ} {K N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k ≤ K, E k 0 ≤ 0)
    (hinit : ∀ i < N, E 0 (i + 1) ≤ B * E 0 i + γ)
    (hstep : ∀ k < K, ∀ i < N, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ N) :
    E k i ≤ pararealHomogBound A B γ k i := by
  have h := pararealRecurrence_le_on (Λ := 0) hA hB h0 hinit
    (fun m hm n hn ↦ by simpa only [add_zero] using hstep m hm n hn) hk hi
  rwa [pararealRecurrenceBound_zero_inhomog] at h

/-- Global homogeneous ($\Lambda = 0$) comparison theorem bounding $E_{k, i}$ by
`pararealHomogBound A B γ k i` for all $k, i \in \mathbb{N}$. -/
theorem pararealRecurrence_le_homogeneous {E : ℕ → ℕ → ℝ} {A B γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k, E k 0 ≤ 0)
    (hinit : ∀ i, E 0 (i + 1) ≤ B * E 0 i + γ)
    (hstep : ∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i)
    (k i : ℕ) :
    E k i ≤ pararealHomogBound A B γ k i :=
  pararealRecurrence_le_on_homogeneous hA hB (fun m _ ↦ h0 m) (fun m _ ↦ hinit m)
    (fun m _ n _ ↦ hstep m n) le_rfl le_rfl

/-- Subdiagonal non-positivity for homogeneous two-parameter error recurrences: if $A \ge 0$,
$B \ge 0$, $E_{k, 0} \le 0$ for all $k$, and
$E_{k+1, i+1} \le B E_{k+1, i} + A E_{k, i}$ for all $k, i \in \mathbb{N}$, then $E_{k, i} \le 0$
whenever $i \le k$ (completely independent of the initial sweep $E_{0, i+1}$). -/
theorem pararealRecurrence_le_zero_of_le {E : ℕ → ℕ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k, E k 0 ≤ 0)
    (hstep : ∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i)
    {k i : ℕ} (hik : i ≤ k) :
    E k i ≤ 0 := by
  induction i generalizing k with
  | zero => exact h0 k
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hik' : i ≤ k := Nat.le_of_succ_le_succ hik
      have h1 := hstep k i
      have h2 : B * E (k + 1) i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hB (ih (Nat.le_succ_of_le hik'))
      have h3 : A * E k i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA (ih hik')
      linarith

/-- Subdiagonal exact vanishing for non-negative homogeneous error recurrences: if $A \ge 0$,
$B \ge 0$, $E_{k, 0} \le 0$ for all $k$, $E_{k+1, i+1} \le B E_{k+1, i} + A E_{k, i}$ for all
$k, i \in \mathbb{N}$, $i \le k$, and $0 \le E_{k, i}$, then $E_{k, i} = 0$. -/
theorem pararealRecurrence_eq_zero_of_le {E : ℕ → ℕ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k, E k 0 ≤ 0)
    (hstep : ∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i)
    {k i : ℕ} (hik : i ≤ k) (hnonneg : 0 ≤ E k i) :
    E k i = 0 :=
  le_antisymm (pararealRecurrence_le_zero_of_le hA hB h0 hstep hik) hnonneg

end DoubleIndexComparison

section HockeyStickAndEnvelopeBounds

/-- Hockey-stick binomial summation identity over `Finset.range m`: for all $m, k \in \mathbb{N}$,
$\sum_{l=0}^{m-1} \binom{l + k}{l} = \binom{m + k}{k + 1}$ in $\mathbb{R}$ (with both sides equal
to $0$ at $m = 0$). -/
theorem sum_range_choose_add_eq (m k : ℕ) :
    ∑ l ∈ Finset.range m, ((l + k).choose l : ℝ) = ((m + k).choose (k + 1) : ℝ) := by
  induction m with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.cast_add]
    congr 1
    have hsymm : (m + k).choose m = (m + k).choose k := Nat.choose_symm_add
    have hpasc : (m + k).choose k + (m + k).choose (k + 1) = (m + 1 + k).choose (k + 1) := by
      have hp := (Nat.choose_succ_succ (m + k) k).symm
      have hidx : (m + k).succ = m + 1 + k := by omega
      rwa [hidx] at hp
    omega

/-- At unit amplification $B = 1$, `pararealHomogBound` simplifies unconditionally to
$\gamma A^k \binom{i}{k + 1}$ for all $A, \gamma \in \mathbb{R}$ and $k, i \in \mathbb{N}$. -/
theorem pararealHomogBound_one_right (A γ : ℝ) (k i : ℕ) :
    pararealHomogBound A 1 γ k i = γ * A ^ k * (i.choose (k + 1) : ℝ) := by
  by_cases hik : i ≤ k
  · rw [pararealHomogBound_of_le A 1 γ hik,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hik), Nat.cast_zero, mul_zero]
  · rw [pararealHomogBound_def]
    congr 1
    have h1 : ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * (1 : ℝ) ^ l =
        ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) :=
      Finset.sum_congr rfl fun l _ ↦ by rw [one_pow, mul_one]
    rw [h1, sum_range_choose_add_eq, Nat.sub_add_cancel (Nat.le_of_not_ge hik)]

/-- Power-envelope upper bound on `pararealHomogBound`: whenever $A \ge 0$, $B \ge 0$, and
$\gamma \ge 0$, for all $k, i \in \mathbb{N}$ one has
$\mathcal{H}_{A, B, \gamma}(k, i) \le \gamma A^k \binom{i}{k + 1} \max(1, B)^{i - k - 1}$. -/
theorem pararealHomogBound_le_choose_mul_max_pow {A B γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (k i : ℕ) :
    pararealHomogBound A B γ k i ≤
      γ * A ^ k * (i.choose (k + 1) : ℝ) * (max 1 B) ^ (i - k - 1) := by
  by_cases hik : i ≤ k
  · rw [pararealHomogBound_of_le A B γ hik,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hik), Nat.cast_zero, mul_zero, zero_mul]
  · rw [pararealHomogBound_def, mul_assoc (γ * A ^ k)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hγ (pow_nonneg hA k))
    calc
      ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B ^ l
        ≤ ∑ l ∈ Finset.range (i - k),
            ((l + k).choose l : ℝ) * (max 1 B) ^ (i - k - 1) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl_lt : l < i - k := Finset.mem_range.mp hl
          have hl_le : l ≤ i - k - 1 := by omega
          have hpow1 : B ^ l ≤ (max 1 B) ^ l := pow_le_pow_left₀ hB (le_max_right 1 B) l
          have hpow2 : (max 1 B) ^ l ≤ (max 1 B) ^ (i - k - 1) :=
            pow_le_pow_right₀ (le_max_left 1 B) hl_le
          exact mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (Nat.cast_nonneg _)
      _ = (∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ)) * (max 1 B) ^ (i - k - 1) := by
          rw [← Finset.sum_mul]
      _ = (i.choose (k + 1) : ℝ) * (max 1 B) ^ (i - k - 1) := by
          rw [sum_range_choose_add_eq, Nat.sub_add_cancel (Nat.le_of_not_ge hik)]

/-- Non-negativity of `pararealHomogBound` for $A, B, \gamma \ge 0$. -/
theorem pararealHomogBound_nonneg {A B γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (k i : ℕ) :
    0 ≤ pararealHomogBound A B γ k i := by
  rw [pararealHomogBound_def]
  exact mul_nonneg (mul_nonneg hγ (pow_nonneg hA k))
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB l))

/-- Non-negativity of `pararealRecurrenceBound` for $A, B, \gamma, \Lambda \ge 0$. -/
theorem pararealRecurrenceBound_nonneg {A B γ Λ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hΛ : 0 ≤ Λ) (k i : ℕ) :
    0 ≤ pararealRecurrenceBound A B γ Λ k i := by
  rw [pararealRecurrenceBound_eq_add_sum_homog]
  exact add_nonneg (pararealHomogBound_nonneg hA hB hγ k i)
    (Finset.sum_nonneg fun j _ ↦ pararealHomogBound_nonneg hA hB hΛ j i)

/-- Joint parameter monotonicity of `pararealHomogBound` in $(A, B, \gamma)$ on $[0, \infty)^3$. -/
theorem pararealHomogBound_mono_params {A₁ A₂ B₁ B₂ γ₁ γ₂ : ℝ}
    (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂)
    (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (k i : ℕ) :
    pararealHomogBound A₁ B₁ γ₁ k i ≤ pararealHomogBound A₂ B₂ γ₂ k i := by
  rw [pararealHomogBound_def, pararealHomogBound_def]
  have hA₂ : 0 ≤ A₂ := hA₁.trans hA
  have hγA : γ₁ * A₁ ^ k ≤ γ₂ * A₂ ^ k :=
    mul_le_mul hγ (pow_le_pow_left₀ hA₁ hA k) (pow_nonneg hA₁ k) (hγ₁.trans hγ)
  have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B₁ ^ l :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB₁ l)
  have hsum_le :
      ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B₁ ^ l ≤
        ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B₂ ^ l :=
    Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₁ hB l) (Nat.cast_nonneg _)
  exact mul_le_mul hγA hsum_le hsum_nonneg (mul_nonneg (hγ₁.trans hγ) (pow_nonneg hA₂ k))

/-- Joint parameter monotonicity of `pararealRecurrenceBound` in $(A, B, \gamma, \Lambda)$ on
$[0, \infty)^4$. -/
theorem pararealRecurrenceBound_mono_params {A₁ A₂ B₁ B₂ γ₁ γ₂ Λ₁ Λ₂ : ℝ}
    (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂)
    (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂)
    (hΛ₁ : 0 ≤ Λ₁) (hΛ : Λ₁ ≤ Λ₂) (k i : ℕ) :
    pararealRecurrenceBound A₁ B₁ γ₁ Λ₁ k i ≤ pararealRecurrenceBound A₂ B₂ γ₂ Λ₂ k i := by
  rw [pararealRecurrenceBound_eq_add_sum_homog, pararealRecurrenceBound_eq_add_sum_homog]
  exact add_le_add (pararealHomogBound_mono_params hA₁ hA hB₁ hB hγ₁ hγ k i)
    (Finset.sum_le_sum fun j _ ↦ pararealHomogBound_mono_params hA₁ hA hB₁ hB hΛ₁ hΛ j i)

/-- Slice-index monotonicity of `pararealHomogBound`: when $A, B, \gamma \ge 0$, the bound
$\mathcal{H}_{A, B, \gamma}(k, i)$ is non-decreasing in $i$. -/
theorem pararealHomogBound_mono_right {A B γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (k : ℕ) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) :
    pararealHomogBound A B γ k i₁ ≤ pararealHomogBound A B γ k i₂ := by
  rw [pararealHomogBound_def, pararealHomogBound_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hγ (pow_nonneg hA k))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le_sub_right hi k))
    fun l _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB l)

/-- Slice-index monotonicity of `pararealRecurrenceBound`: when $A, B, \gamma, \Lambda \ge 0$, the
bound $\mathcal{B}_{A, B, \gamma, \Lambda}(k, i)$ is non-decreasing in $i$. -/
theorem pararealRecurrenceBound_mono_right {A B γ Λ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hΛ : 0 ≤ Λ) (k : ℕ) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) :
    pararealRecurrenceBound A B γ Λ k i₁ ≤ pararealRecurrenceBound A B γ Λ k i₂ := by
  rw [pararealRecurrenceBound_eq_add_sum_homog, pararealRecurrenceBound_eq_add_sum_homog]
  exact add_le_add (pararealHomogBound_mono_right hA hB hγ k hi)
    (Finset.sum_le_sum fun j _ ↦ pararealHomogBound_mono_right hA hB hΛ j hi)

end HockeyStickAndEnvelopeBounds

section NormedPredictorCorrectorBounds

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma norm_fine_sub_coarse_le {F G : E → E} {β γ : ℝ} {u v : E}
    (hG : ‖G u - G v‖ ≤ β * ‖u - v‖) (hcons : ‖F u - G u‖ ≤ γ) :
    ‖F u - G v‖ ≤ β * ‖u - v‖ + γ := by
  have hsplit : F u - G v = (G u - G v) + (F u - G u) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hG hcons)

/-- **Generic seminormed predictor–corrector parareal error theorem**: let $F, G : E \to E$ be fine
and coarse propagators on a seminormed abelian group $E$, let $U_i := \mathcal{T}_{(F)}(U_0)(i)$ be
the autonomous fine rollout from $U_0 \in E$, and let $U^k_i$ satisfy $U^k_0 = U_0$,
$U^0_{i+1} = G(U^0_i)$ for $i < N$, and
$U^{k+1}_{i+1} = G(U^{k+1}_i) + \widehat{f}_{k, i}(U^{k+1}_i)$ for $i < N$. If $G$ is
$\beta$-Lipschitz, $F - G$ is $\alpha$-Lipschitz, $\|F(U_i) - G(U_i)\| \le \gamma$ for $i < N$,
and the surrogate defect satisfies
$\|(F(U^{k+1}_i) - G(U^{k+1}_i)) - \widehat{f}_{k, i}(U^{k+1}_i)\| \le
\eta \|U^{k+1}_i - U^k_i\| + \Lambda$ for $i < N$ with $\alpha, \beta, \eta \ge 0$, then for every
$k \in \mathbb{N}$ and $i \le N$,
$\|U_i - U^k_i\| \le \mathcal{B}_{\eta, \alpha + \beta + \eta, \gamma, \Lambda}(k, i)$. -/
theorem norm_sub_seqTraj_pararealPredictor_le
    {F G : E → E} {U₀ : E} {UIter : ℕ → ℕ → E} {fHat : ℕ → ℕ → E → E}
    {α β γ η Λ : ℝ} {N : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hG : ∀ u v, ‖G u - G v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ u v, ‖(F u - G u) - (F v - G v)‖ ≤ α * ‖u - v‖)
    (hcons : ∀ i < N, ‖F (seqTraj (fun _ ↦ F) U₀ i) - G (seqTraj (fun _ ↦ F) U₀ i)‖ ≤ γ)
    (hfHat : ∀ k i, i < N →
      ‖(F (UIter (k + 1) i) - G (UIter (k + 1) i)) - fHat k i (UIter (k + 1) i)‖ ≤
        η * ‖UIter (k + 1) i - UIter k i‖ + Λ)
    (hU0 : ∀ k, UIter k 0 = U₀)
    (hUinit : ∀ i < N, UIter 0 (i + 1) = G (UIter 0 i))
    (hUstep : ∀ k i, i < N →
      UIter (k + 1) (i + 1) = G (UIter (k + 1) i) + fHat k i (UIter (k + 1) i))
    (k : ℕ) {i : ℕ} (hi : i ≤ N) :
    ‖seqTraj (fun _ ↦ F) U₀ i - UIter k i‖ ≤
      pararealRecurrenceBound η (α + β + η) γ Λ k i := by
  let U : ℕ → E := seqTraj (fun _ ↦ F) U₀
  let err : ℕ → ℕ → ℝ := fun m n ↦ ‖U n - UIter m n‖
  have hB : 0 ≤ α + β + η := by linarith
  have hβ_le : β ≤ α + β + η := by linarith
  refine pararealRecurrence_le_on_of_nonneg_init (E := err) (K := k) (N := N)
    hη hB hβ_le (fun _ _ ↦ norm_nonneg _) (fun m _ ↦ ?_) (fun m hm ↦ ?_)
    (fun m _ n hn ↦ ?_) le_rfl hi
  · -- Step 1: initial slice `i = 0` matches `U₀`.
    dsimp only [err, U]
    rw [seqTraj_zero, hU0 m, sub_self, norm_zero]
  · -- Step 2: coarse initial sweep `k = 0`.
    dsimp only [err, U]
    rw [seqTraj_succ, hUinit m hm]
    exact norm_fine_sub_coarse_le (hG (U m) (UIter 0 m)) (hcons m hm)
  · -- Step 3: predictor–corrector step `k + 1` via Lipschitz and surrogate defect splitting.
    dsimp only [err, U]
    rw [seqTraj_succ, hUstep m n hn]
    set u := U n
    set v := UIter (m + 1) n
    set w := fHat m n v
    have hsplit : F u - (G v + w) =
        (G u - G v) + ((F u - G u) - (F v - G v)) + ((F v - G v) - w) := by
      abel
    rw [hsplit]
    have htri1 := norm_add_le ((G u - G v) + ((F u - G u) - (F v - G v))) ((F v - G v) - w)
    have htri2 := norm_add_le (G u - G v) ((F u - G u) - (F v - G v))
    have hdiff : v - UIter m n = (u - UIter m n) - (u - v) := by abel
    have hinc : ‖v - UIter m n‖ ≤ ‖u - UIter m n‖ + ‖u - v‖ := by
      rw [hdiff]
      exact norm_sub_le (u - UIter m n) (u - v)
    have hη_mul : η * ‖v - UIter m n‖ ≤ η * (‖u - UIter m n‖ + ‖u - v‖) :=
      mul_le_mul_of_nonneg_left hinc hη
    linarith [hG u v, hFG u v, hfHat m n hn]

/-- Homogeneous ($\Lambda = 0$) surrogate predictor–corrector error corollary: when the surrogate
defect satisfies $\|(F(U^{k+1}_i) - G(U^{k+1}_i)) - \widehat{f}_{k, i}(U^{k+1}_i)\| \le
\eta \|U^{k+1}_i - U^k_i\|$ for $i < N$, one has
$\|U_i - U^k_i\| \le \mathcal{H}_{\eta, \alpha + \beta + \eta, \gamma}(k, i)$ for all $k$ and
$i \le N$. -/
theorem norm_sub_seqTraj_pararealPredictor_le_homog
    {F G : E → E} {U₀ : E} {UIter : ℕ → ℕ → E} {fHat : ℕ → ℕ → E → E}
    {α β γ η : ℝ} {N : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hG : ∀ u v, ‖G u - G v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ u v, ‖(F u - G u) - (F v - G v)‖ ≤ α * ‖u - v‖)
    (hcons : ∀ i < N, ‖F (seqTraj (fun _ ↦ F) U₀ i) - G (seqTraj (fun _ ↦ F) U₀ i)‖ ≤ γ)
    (hfHat : ∀ k i, i < N →
      ‖(F (UIter (k + 1) i) - G (UIter (k + 1) i)) - fHat k i (UIter (k + 1) i)‖ ≤
        η * ‖UIter (k + 1) i - UIter k i‖)
    (hU0 : ∀ k, UIter k 0 = U₀)
    (hUinit : ∀ i < N, UIter 0 (i + 1) = G (UIter 0 i))
    (hUstep : ∀ k i, i < N →
      UIter (k + 1) (i + 1) = G (UIter (k + 1) i) + fHat k i (UIter (k + 1) i))
    (k : ℕ) {i : ℕ} (hi : i ≤ N) :
    ‖seqTraj (fun _ ↦ F) U₀ i - UIter k i‖ ≤
      pararealHomogBound η (α + β + η) γ k i := by
  have h := norm_sub_seqTraj_pararealPredictor_le (Λ := 0) hα hβ hη hG hFG hcons
    (fun m n hn ↦ by simpa only [add_zero] using hfHat m n hn) hU0 hUinit hUstep k hi
  rwa [pararealRecurrenceBound_zero_inhomog] at h

/-- Power-envelope surrogate predictor–corrector error bound: under the homogeneous surrogate
defect hypothesis ($\Lambda = 0$), for every $k \in \mathbb{N}$ and $i \le N$,
$\|U_i - U^k_i\| \le \gamma \eta^k \binom{i}{k + 1} \max(1, \alpha + \beta + \eta)^{i - k - 1}$. -/
theorem norm_sub_seqTraj_pararealPredictor_le_choose_mul_max_pow
    {F G : E → E} {U₀ : E} {UIter : ℕ → ℕ → E} {fHat : ℕ → ℕ → E → E}
    {α β γ η : ℝ} {N : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hG : ∀ u v, ‖G u - G v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ u v, ‖(F u - G u) - (F v - G v)‖ ≤ α * ‖u - v‖)
    (hcons : ∀ i < N, ‖F (seqTraj (fun _ ↦ F) U₀ i) - G (seqTraj (fun _ ↦ F) U₀ i)‖ ≤ γ)
    (hfHat : ∀ k i, i < N →
      ‖(F (UIter (k + 1) i) - G (UIter (k + 1) i)) - fHat k i (UIter (k + 1) i)‖ ≤
        η * ‖UIter (k + 1) i - UIter k i‖)
    (hU0 : ∀ k, UIter k 0 = U₀)
    (hUinit : ∀ i < N, UIter 0 (i + 1) = G (UIter 0 i))
    (hUstep : ∀ k i, i < N →
      UIter (k + 1) (i + 1) = G (UIter (k + 1) i) + fHat k i (UIter (k + 1) i))
    (k : ℕ) {i : ℕ} (hi : i ≤ N) :
    ‖seqTraj (fun _ ↦ F) U₀ i - UIter k i‖ ≤
      γ * η ^ k * (i.choose (k + 1) : ℝ) * (max 1 (α + β + η)) ^ (i - k - 1) := by
  have hhom := norm_sub_seqTraj_pararealPredictor_le_homog hα hβ hη hG hFG hcons hfHat
    hU0 hUinit hUstep k hi
  by_cases hik : i ≤ k
  · rw [pararealHomogBound_of_le _ _ _ hik] at hhom
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hik), Nat.cast_zero, mul_zero, zero_mul]
    exact hhom
  · have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le k) (lt_of_lt_of_le (Nat.lt_of_not_ge hik) hi)
    have hγ : 0 ≤ γ := (norm_nonneg _).trans (hcons 0 hNpos)
    have hB : 0 ≤ α + β + η := by linarith
    exact hhom.trans (pararealHomogBound_le_choose_mul_max_pow hη hB hγ k i)

/-- Classical parareal error bound for `pararealIter` initialized at the coarse trajectory
$\mathcal{T}_{(G)}(U_0)$: if $G$ is $\beta$-Lipschitz, $F - G$ is $\alpha$-Lipschitz, and
$\|F(U_i) - G(U_i)\| \le \gamma$ for $i < N$ with $\alpha, \beta \ge 0$, then for every
$k \in \mathbb{N}$ and $i \le N$,
$\|U_i - y^k(i)\| \le \mathcal{H}_{\alpha, \beta, \gamma}(k, i)$. -/
theorem norm_sub_seqTraj_pararealIter_le
    {F G : E → E} {U₀ : E} {α β γ : ℝ} {N : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hG : ∀ u v, ‖G u - G v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ u v, ‖(F u - G u) - (F v - G v)‖ ≤ α * ‖u - v‖)
    (hcons : ∀ i < N, ‖F (seqTraj (fun _ ↦ F) U₀ i) - G (seqTraj (fun _ ↦ F) U₀ i)‖ ≤ γ)
    (k : ℕ) {i : ℕ} (hi : i ≤ N) :
    ‖seqTraj (fun _ ↦ F) U₀ i -
        pararealIter (fun _ ↦ G) (fun _ ↦ F) U₀ (seqTraj (fun _ ↦ G) U₀) k i‖ ≤
      pararealHomogBound α β γ k i := by
  let U : ℕ → E := seqTraj (fun _ ↦ F) U₀
  let y : ℕ → ℕ → E := pararealIter (fun _ ↦ G) (fun _ ↦ F) U₀ (seqTraj (fun _ ↦ G) U₀)
  let err : ℕ → ℕ → ℝ := fun m n ↦ ‖U n - y m n‖
  refine pararealRecurrence_le_on_homogeneous (E := err) (K := k) (N := N) hα hβ
    (fun m _ ↦ ?_) (fun m hm ↦ ?_) (fun m _ n _ ↦ ?_) le_rfl hi
  · -- Step 1: initial slice `i = 0` matches `U₀`.
    dsimp only [err, U, y]
    cases m with
    | zero => rw [seqTraj_zero, pararealIter_zero, seqTraj_zero, sub_self, norm_zero]
    | succ m => rw [seqTraj_zero, pararealIter_succ_zero, sub_self, norm_zero]
  · -- Step 2: coarse initial sweep `k = 0`.
    dsimp only [err]
    have hy0 : ∀ n, y 0 n = seqTraj (fun _ ↦ G) U₀ n := fun _ ↦ rfl
    rw [show U (m + 1) = F (U m) from seqTraj_succ (fun _ ↦ F) U₀ m,
      hy0 (m + 1), seqTraj_succ, ← hy0 m]
    exact norm_fine_sub_coarse_le (hG (U m) (y 0 m)) (hcons m hm)
  · -- Step 3: parareal correction step `k + 1`.
    dsimp only [err]
    have hstep_y : y (m + 1) (n + 1) = G (y (m + 1) n) + (F (y m n) - G (y m n)) := by
      dsimp only [y]
      rw [pararealIter_succ, pararealStep_succ]
    rw [show U (n + 1) = F (U n) from seqTraj_succ (fun _ ↦ F) U₀ n, hstep_y]
    have hsplit :
        F (U n) - (G (y (m + 1) n) + (F (y m n) - G (y m n))) =
          (G (U n) - G (y (m + 1) n)) + ((F (U n) - G (U n)) - (F (y m n) - G (y m n))) := by
      abel
    rw [hsplit]
    linarith [norm_add_le (G (U n) - G (y (m + 1) n))
      ((F (U n) - G (U n)) - (F (y m n) - G (y m n))),
      hG (U n) (y (m + 1) n), hFG (U n) (y m n)]

end NormedPredictorCorrectorBounds

section Sharpness

private def negLeftCounterexample : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, _ + 1 => -1
  | k + 1, i + 1 => (-1) * negLeftCounterexample k i

/-- Sharpness of the non-negativity hypothesis $0 \le A$ in `pararealRecurrence_le`: at
$A = -1 < 0$, $B = 0 \ge 0$, $\gamma = 0$, and $\Lambda = 0$, there exists a sequence
$E : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ satisfying $E_{k, 0} = 0$ for all $k$,
$E_{0, i+1} \le B E_{0, i} + \gamma$ for all $i$, and
$E_{k+1, i+1} \le B E_{k+1, i} + A E_{k, i} + \Lambda$ for all $k, i$, yet
$E_{1, 2} = 1 > 0 = \mathcal{B}_{-1, 0, 0, 0}(1, 2)$. -/
theorem exists_gt_pararealRecurrenceBound_of_neg_left :
    ∃ (E : ℕ → ℕ → ℝ) (A B γ Λ : ℝ),
      A < 0 ∧ 0 ≤ B ∧
        (∀ k, E k 0 = 0) ∧
        (∀ i, E 0 (i + 1) ≤ B * E 0 i + γ) ∧
        (∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ) ∧
        pararealRecurrenceBound A B γ Λ 1 2 < E 1 2 := by
  refine ⟨negLeftCounterexample, -1, 0, 0, 0, by linarith, le_rfl, fun k ↦ ?_, fun i ↦ ?_,
    fun k i ↦ ?_, ?_⟩
  · cases k <;> rfl
  · change (-1 : ℝ) ≤ 0 * negLeftCounterexample 0 i + 0
    linarith
  · change (-1 : ℝ) * negLeftCounterexample k i ≤
      0 * negLeftCounterexample (k + 1) i + (-1) * negLeftCounterexample k i + 0
    linarith
  · rw [pararealRecurrenceBound_zero_inhomog, pararealHomogBound_zero_gamma]
    change (0 : ℝ) < (-1 : ℝ) * (-1 : ℝ)
    linarith

private def negRightCounterexample : ℕ → ℕ → ℝ
  | 0 => fun
    | 0 => 0
    | i + 1 => (-1 : ℝ) ^ (i + 1)
  | _ + 1 => fun _ ↦ 0

/-- Sharpness of the non-negativity hypothesis $0 \le B$ in `pararealRecurrence_le`: at
$A = 0 \ge 0$, $B = -1 < 0$, $\gamma = 0$, and $\Lambda = 0$, there exists a sequence
$E : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ satisfying $E_{k, 0} = 0$ for all $k$,
$E_{0, i+1} \le B E_{0, i} + \gamma$ for all $i$, and
$E_{k+1, i+1} \le B E_{k+1, i} + A E_{k, i} + \Lambda$ for all $k, i$, yet
$E_{0, 2} = 1 > 0 = \mathcal{B}_{0, -1, 0, 0}(0, 2)$. -/
theorem exists_gt_pararealRecurrenceBound_of_neg_right :
    ∃ (E : ℕ → ℕ → ℝ) (A B γ Λ : ℝ),
      0 ≤ A ∧ B < 0 ∧
        (∀ k, E k 0 = 0) ∧
        (∀ i, E 0 (i + 1) ≤ B * E 0 i + γ) ∧
        (∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ) ∧
        pararealRecurrenceBound A B γ Λ 0 2 < E 0 2 := by
  refine ⟨negRightCounterexample, 0, -1, 0, 0, le_rfl, by linarith, fun k ↦ ?_, fun i ↦ ?_,
    fun k i ↦ ?_, ?_⟩
  · cases k <;> rfl
  · cases i with
    | zero =>
      change (-1 : ℝ) ^ 1 ≤ (-1) * 0 + 0
      linarith
    | succ i =>
      change (-1 : ℝ) ^ (i + 1 + 1) ≤ (-1) * (-1 : ℝ) ^ (i + 1) + 0
      rw [pow_succ']
      linarith
  · change (0 : ℝ) ≤ (-1) * 0 + 0 * negRightCounterexample k i + 0
    linarith
  · rw [pararealRecurrenceBound_zero_inhomog, pararealHomogBound_zero_gamma]
    change (0 : ℝ) < (-1 : ℝ) ^ 2
    linarith

end Sharpness

end NumericalAnalysis
