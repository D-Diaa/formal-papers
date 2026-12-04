module

public import PaperLib.Probability.Distributions.DiscreteLogConcave

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Sub-Exponential Tail Bounds for Discrete Log-Concave Distributions

This module establishes the Marsiglietti–Pandey sub-exponential tail inequality for discrete
log-concave probability distributions on `ℤ`, together with one-sided tail bounds, finite-support
corollaries via zero-extension, variance-based relaxations, and concrete nontrivial witnesses.

## Main declarations

- `ProbabilityTheory.absDevMeanInt`: first absolute central moment
  $\sum_{k \in \mathbb{Z}} |k - \mathrm{meanInt}\, p| p_k$, with `absDevMeanInt_def`,
  `absDevMeanInt_apply`, `absDevMeanInt_nonneg`, `meanInt_comp_neg`, `absDevMeanInt_comp_neg`,
  `summable_abs_sub_meanInt_mul`, and `summable_abs_sub_meanInt_mul_of_sq`.
- `ProbabilityTheory.IsDiscreteLogConcaveDist.upperTail_sub_meanInt_le_exp_of_lt`,
  `ProbabilityTheory.IsDiscreteLogConcaveDist.lowerTail_sub_meanInt_le_exp_of_lt`: sharp
  one-sided sub-exponential tail bounds without the factor of `2` for deviations
  $\alpha > 2\,\mathrm{absDevMeanInt}\, p + 1$.
- `ProbabilityTheory.IsDiscreteLogConcaveDist.tail_bound_abs_sub_meanInt`,
  `ProbabilityTheory.upperTail_sub_meanInt_le`, `ProbabilityTheory.lowerTail_sub_meanInt_le`:
  Marsiglietti–Pandey two-sided and one-sided sub-exponential tail bounds on `ℤ`.
- `ProbabilityTheory.tail_bound_abs_sub_mean_fin`,
  `ProbabilityTheory.upperTail_sub_mean_fin_le`, `ProbabilityTheory.lowerTail_sub_mean_fin_le`:
  finite-sum corollaries on `Fin (n + 1)` via `zeroExtendFin`.
- `ProbabilityTheory.absDevMeanInt_le_sqrt_varInt`,
  `ProbabilityTheory.IsDiscreteLogConcaveDist.tail_bound_abs_sub_meanInt_sqrt_varInt`,
  `ProbabilityTheory.tail_bound_abs_sub_mean_sqrt_var_fin`: variance-based sub-exponential tail
  corollaries.
- `ProbabilityTheory.isDiscreteLogConcaveDist_twoPointHalf`,
  `ProbabilityTheory.twoPointHalf_tail_bound_witness`,
  `ProbabilityTheory.isDiscreteLogConcaveDist_binomialTwoHalf`,
  `ProbabilityTheory.binomialTwoHalf_tail_bound_witness`: concrete nontrivial distribution
  witnesses.
-/

public section

open Finset

namespace ProbabilityTheory

/-! ### 1. First Absolute Central Moment, Summability, and Reflection Symmetry -/

/-- First absolute central moment $\sum_{k \in \mathbb{Z}} |k - \mathrm{meanInt}\, p| p_k$ of a
function $p : \mathbb{Z} \to \mathbb{R}$. -/
noncomputable def absDevMeanInt (p : ℤ → ℝ) : ℝ :=
  ∑' k : ℤ, |(k : ℝ) - meanInt p| * p k

/-- Definitional equation for `absDevMeanInt`. -/
lemma absDevMeanInt_def (p : ℤ → ℝ) :
    absDevMeanInt p = ∑' k : ℤ, |(k : ℝ) - meanInt p| * p k := by
  rfl

/-- Definitional equation for `absDevMeanInt` (alias of `absDevMeanInt_def`). -/
lemma absDevMeanInt_apply (p : ℤ → ℝ) :
    absDevMeanInt p = ∑' k : ℤ, |(k : ℝ) - meanInt p| * p k :=
  absDevMeanInt_def p

/-- Nonnegativity of `absDevMeanInt` when $p_k \ge 0$ for all $k \in \mathbb{Z}$. -/
lemma absDevMeanInt_nonneg {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) : 0 ≤ absDevMeanInt p := by
  rw [absDevMeanInt_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (abs_nonneg _) (hp0 k)

private lemma summable_mul_of_abs {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k)) :
    Summable (fun k : ℤ ↦ (k : ℝ) * p k) :=
  Summable.of_norm_bounded h1 fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 k)]

/-- If $p \ge 0$ is summable and $\sum_{k \in \mathbb{Z}} |k| p_k < \infty$, then
$|k - \mathrm{meanInt}\, p| p_k$ is summable over $k \in \mathbb{Z}$. -/
theorem summable_abs_sub_meanInt_mul {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k)) :
    Summable (fun k : ℤ ↦ |(k : ℝ) - meanInt p| * p k) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (abs_nonneg _) (hp0 k)) (fun k ↦ ?_)
    (h1.add (hsum.mul_left |meanInt p|))
  have htri : |(k : ℝ) - meanInt p| ≤ |(k : ℝ)| + |meanInt p| := abs_sub _ _
  nlinarith [hp0 k]

private lemma summable_abs_mul_of_sq {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k)) :
    Summable (fun k : ℤ ↦ |(k : ℝ)| * p k) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (abs_nonneg _) (hp0 k)) (fun k ↦ ?_) h2
  have hle : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      nlinarith [sq_abs (k : ℝ)]
  exact mul_le_mul_of_nonneg_right hle (hp0 k)

/-- If $p \ge 0$ is summable and $\sum_{k \in \mathbb{Z}} k^2 p_k < \infty$, then
$|k - \mathrm{meanInt}\, p| p_k$ is summable over $k \in \mathbb{Z}$. -/
theorem summable_abs_sub_meanInt_mul_of_sq {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k)) :
    Summable (fun k : ℤ ↦ |(k : ℝ) - meanInt p| * p k) :=
  summable_abs_sub_meanInt_mul hp0 hsum (summable_abs_mul_of_sq hp0 h2)

/-- Reflection $k \mapsto p_{-k}$ negates `meanInt`. -/
theorem meanInt_comp_neg (p : ℤ → ℝ) :
    meanInt (fun k ↦ p (-k)) = -meanInt p := by
  rw [meanInt_def, meanInt_def, ← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun k ↦ by simp

/-- Reflection $k \mapsto p_{-k}$ preserves `absDevMeanInt`. -/
theorem absDevMeanInt_comp_neg (p : ℤ → ℝ) :
    absDevMeanInt (fun k ↦ p (-k)) = absDevMeanInt p := by
  rw [absDevMeanInt_def, absDevMeanInt_def, meanInt_comp_neg, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg, neg_neg, sub_neg_eq_add]
  rw [show (-(k : ℝ) + meanInt p) = -((k : ℝ) - meanInt p) by ring, abs_neg]

private lemma summable_abs_mul_comp_neg {p : ℤ → ℝ}
    (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k)) :
    Summable (fun k : ℤ ↦ |(k : ℝ)| * p (-k)) := by
  have h := (Equiv.neg ℤ).summable_iff.mpr h1
  convert h using 1
  ext k
  simp [abs_neg]

private lemma tsum_max_zero_sub_meanInt {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (htsum : ∑' k, p k = 1) (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k)) :
    ∑' k : ℤ, max 0 ((k : ℝ) - meanInt p) * p k = absDevMeanInt p / 2 := by
  have habs := summable_abs_sub_meanInt_mul hp0 hsum h1
  have hlin : Summable (fun k : ℤ ↦ ((k : ℝ) - meanInt p) * p k) := by
    have heq : (fun k : ℤ ↦ ((k : ℝ) - meanInt p) * p k) =
        fun k : ℤ ↦ (k : ℝ) * p k - meanInt p * p k := by ext k; ring
    rw [heq]
    exact (summable_mul_of_abs hp0 h1).sub (hsum.mul_left _)
  have hlin_zero : ∑' k : ℤ, ((k : ℝ) - meanInt p) * p k = 0 := by
    have heq : (fun k : ℤ ↦ ((k : ℝ) - meanInt p) * p k) =
        fun k : ℤ ↦ (k : ℝ) * p k - meanInt p * p k := by ext k; ring
    rw [heq, (summable_mul_of_abs hp0 h1).tsum_sub (hsum.mul_left _), tsum_mul_left,
      ← meanInt_def, htsum, mul_one, sub_self]
  have hmax : (fun k : ℤ ↦ max 0 ((k : ℝ) - meanInt p) * p k) =
      fun k : ℤ ↦ (|(k : ℝ) - meanInt p| * p k + ((k : ℝ) - meanInt p) * p k) / 2 := by
    ext k
    rcases le_total 0 ((k : ℝ) - meanInt p) with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  rw [hmax, tsum_div_const, habs.tsum_add hlin, hlin_zero, add_zero, ← absDevMeanInt_def]

private lemma tsum_max_zero_meanInt_sub {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (htsum : ∑' k, p k = 1) (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k)) :
    ∑' k : ℤ, max 0 (meanInt p - (k : ℝ)) * p k = absDevMeanInt p / 2 := by
  have h := tsum_max_zero_sub_meanInt (p := fun k ↦ p (-k)) (fun k ↦ hp0 (-k))
    ((Equiv.neg ℤ).summable_iff.mpr hsum)
    (by simpa using (Equiv.neg ℤ).tsum_eq p |>.trans htsum)
    (summable_abs_mul_comp_neg h1)
  rw [meanInt_comp_neg, absDevMeanInt_comp_neg, ← (Equiv.neg ℤ).tsum_eq] at h
  convert h using 1
  exact tsum_congr fun k ↦ by simp [sub_eq_add_neg, add_comm]

/-! ### 2. Elementary Exponential Bounds and Markov Regime (`1 < x ≤ 6.4`) -/

private lemma exp_half_le_four_mul {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 32 / 5) :
    Real.exp (x / 2) ≤ 4 * x := by
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hhalf : Real.exp (1 / 2) < 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hexp025 : 5 / 4 ≤ Real.exp (1 / 4) := by
    linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  have hexp01 : Real.exp (1 / 10) ≤ 10 / 9 := by
    have hle : 9 / 10 ≤ Real.exp (-(1 / 10 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    rw [Real.exp_neg] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (1 / 10)).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rcases le_or_gt x 2 with h12 | h2_gt
  · have hle : Real.exp (x / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    linarith
  · rcases le_or_gt x 4 with h24 | h4_gt
    · have hle : Real.exp (x / 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      rw [h2] at hle; nlinarith [Real.exp_pos 1]
    · rcases le_or_gt x 5 with h45 | h5_gt
      · have hle : Real.exp (x / 2) ≤ Real.exp (2 + 1 / 2) := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_add, h2] at hle
        nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2)]
      · rcases le_or_gt x (11 / 2) with h55 | h55_gt
        · have hle : Real.exp (x / 2) ≤ Real.exp (3 - 1 / 4) := Real.exp_le_exp.mpr (by linarith)
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, h3] at hle
          have h3_ub : Real.exp 1 ^ 3 < 20.1 := by nlinarith [Real.exp_pos 1]
          have hinv : (Real.exp (1 / 4))⁻¹ ≤ 4 / 5 :=
            (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
          nlinarith [Real.exp_pos 1, pow_pos (Real.exp_pos 1) 3]
        · rcases le_or_gt x 6 with h56 | h6_gt
          · have hle : Real.exp (x / 2) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
            rw [h3] at hle
            have h3_ub : Real.exp 1 ^ 3 < 20.1 := by nlinarith [Real.exp_pos 1]
            linarith
          · rcases le_or_gt x (31 / 5) with h62 | h62_gt
            · have hle : Real.exp (x / 2) ≤ Real.exp (3 + 1 / 10) :=
                Real.exp_le_exp.mpr (by linarith)
              rw [Real.exp_add, h3] at hle
              have h3_ub : Real.exp 1 ^ 3 < 20.1 := by nlinarith [Real.exp_pos 1]
              have hmul : Real.exp 1 ^ 3 * Real.exp (1 / 10) ≤ 20.1 * (10 / 9) :=
                mul_le_mul h3_ub.le hexp01 (Real.exp_pos _).le (by positivity)
              linarith
            · have hle : Real.exp (x / 2) ≤ Real.exp (3 + (1 / 10 + 1 / 10)) :=
                Real.exp_le_exp.mpr (by linarith)
              rw [Real.exp_add, Real.exp_add, h3] at hle
              have h3_ub : Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by
                have hpos : 0 < Real.exp 1 := Real.exp_pos 1
                nlinarith
              have h01_sq : Real.exp (1 / 10) * Real.exp (1 / 10) ≤ (10 / 9) ^ 2 := by
                have hp : 0 ≤ Real.exp (1 / 10) := (Real.exp_pos _).le
                nlinarith
              have hmul : Real.exp 1 ^ 3 * (Real.exp (1 / 10) * Real.exp (1 / 10)) ≤
                  2.7182818286 ^ 3 * (10 / 9) ^ 2 :=
                mul_le_mul h3_ub.le h01_sq (by positivity) (by positivity)
              linarith

private lemma markov_upperTail_le {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p)
    (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k)) (α : ℝ) :
    α * upperTailInt p ⌈meanInt p + α⌉ ≤ absDevMeanInt p / 2 := by
  have hsum_tail : Summable (fun k : ℤ ↦ if ⌈meanInt p + α⌉ ≤ k then p k else 0) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hp.nonneg k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp.nonneg k]) hp.summable
  have hsum_max : Summable (fun k : ℤ ↦ max 0 ((k : ℝ) - meanInt p) * p k) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (le_max_left _ _) (hp.nonneg k)) (fun k ↦ ?_)
      (summable_abs_sub_meanInt_mul hp.nonneg hp.summable h1)
    exact mul_le_mul_of_nonneg_right (max_le (abs_nonneg _) (le_abs_self _)) (hp.nonneg k)
  rw [upperTailInt_apply, ← tsum_mul_left, ← tsum_max_zero_sub_meanInt hp.nonneg hp.summable
    hp.tsum_eq_one h1]
  refine (hsum_tail.mul_left α).tsum_le_tsum (fun k ↦ ?_) hsum_max
  split_ifs with hk
  · have hle : α ≤ (k : ℝ) - meanInt p := by
      have : meanInt p + α ≤ (k : ℝ) := Int.ceil_le.mp hk
      linarith
    exact mul_le_mul_of_nonneg_right (hle.trans (le_max_right _ _)) (hp.nonneg k)
  · rw [mul_zero]
    exact mul_nonneg (le_max_left _ _) (hp.nonneg k)

/-! ### 3. Log-Concave Tail Decay Regime (`x ≥ 6.4`) -/

private lemma upperTailInt_antitone {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) : upperTailInt p m₂ ≤ upperTailInt p m₁ := by
  have hs1 : Summable (fun k : ℤ ↦ if m₁ ≤ k then p k else 0) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hp0 k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp0 k]) hsum
  have hs2 : Summable (fun k : ℤ ↦ if m₂ ≤ k then p k else 0) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hp0 k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp0 k]) hsum
  rw [upperTailInt_apply, upperTailInt_apply]
  refine hs2.tsum_le_tsum (fun k ↦ ?_) hs1
  split_ifs with h2 h1
  · exact le_rfl
  · omega
  · exact hp0 k
  · exact le_rfl

private lemma upperTailInt_le_one {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (htsum : ∑' k, p k = 1) (m : ℤ) : upperTailInt p m ≤ 1 := by
  have hs : Summable (fun k : ℤ ↦ if m ≤ k then p k else 0) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hp0 k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp0 k]) hsum
  rw [upperTailInt_apply, ← htsum]
  exact hs.tsum_le_tsum (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp0 k]) hsum

private lemma one_sub_upperTailInt_eq {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (htsum : ∑' k, p k = 1) (m : ℤ) :
    1 - upperTailInt p m = ∑' k : ℤ, if k < m then p k else 0 := by
  have hs1 : Summable (fun k : ℤ ↦ if m ≤ k then p k else 0) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hp0 k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp0 k]) hsum
  have hs2 : Summable (fun k : ℤ ↦ if k < m then p k else 0) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hp0 k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp0 k]) hsum
  have hsum_eq : ∑' k : ℤ, p k =
      (∑' k : ℤ, if m ≤ k then p k else 0) + ∑' k : ℤ, if k < m then p k else 0 := by
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : m ≤ k
    · simp [hk, not_lt.mpr hk]
    · simp [hk, not_le.mp hk]
  rw [upperTailInt_apply]
  linarith

private lemma logConcave_ratio_antitone {U : ℤ → ℝ} (hU : IsLogConcaveSeq U) {s : ℤ}
    (hpos : ∀ i : ℤ, i ≤ s → 0 < U i) {a b : ℤ} (hab : a ≤ b) (hbs : b + 1 ≤ s) :
    U (b + 1) / U b ≤ U (a + 1) / U a := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  rw [show b = a + (d : ℤ) by omega] at hbs ⊢
  clear hab hd b
  induction d with
  | zero => simp
  | succ n ih =>
    have hn1 : a + (n : ℤ) + 1 ≤ s := by omega
    have hstep := hU.mul_le_sq (a + (n : ℤ) + 1)
    rw [show a + (n : ℤ) + 1 - 1 = a + (n : ℤ) by omega,
      show a + (n : ℤ) + 1 + 1 = a + ((n + 1 : ℕ) : ℤ) + 1 by omega] at hstep
    have ha_pos := hpos (a + (n : ℤ)) (by omega)
    have hb_pos := hpos (a + (n : ℤ) + 1) (by omega)
    have hdiv : U (a + ((n + 1 : ℕ) : ℤ) + 1) / U (a + ((n + 1 : ℕ) : ℤ)) ≤
        U (a + (n : ℤ) + 1) / U (a + (n : ℤ)) := by
      rw [show a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 by omega]
      rw [div_le_div_iff₀ hb_pos ha_pos]
      simpa [sq, mul_comm, add_assoc] using hstep
    exact hdiv.trans (ih (by omega))

private lemma prod_range_ratio_eq {U : ℤ → ℝ} {s : ℤ} (hpos : ∀ i : ℤ, i ≤ s → 0 < U i)
    (a : ℤ) (d : ℕ) (had : a + (d : ℤ) ≤ s) :
    ∏ i ∈ Finset.range d, (U (a + (i : ℤ) + 1) / U (a + (i : ℤ))) = U (a + (d : ℤ)) / U a := by
  induction d with
  | zero => simp [(hpos a (by omega)).ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (by omega),
      show a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 by omega]
    have ha := (hpos a (by omega)).ne'
    have han := (hpos (a + (n : ℤ)) (by omega)).ne'
    field_simp

private lemma logConcave_geom_mid_ge {U : ℤ → ℝ} (hU : IsLogConcaveSeq U) {s : ℕ}
    (hpos : ∀ i : ℤ, i ≤ (s : ℤ) → 0 < U i) {j : ℕ} (hjs : j ≤ s) :
    U 0 ^ (s - j) * U (s : ℤ) ^ j ≤ U (j : ℤ) ^ s := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
  · simp
  · rcases eq_or_lt_of_le hjs with rfl | hjlts
    · simp
    · let r : ℤ → ℝ := fun i ↦ U (i + 1) / U i
      have hr0 : ∀ i, i < (s : ℤ) → 0 < r i := fun i hi ↦
        div_pos (hpos (i + 1) (by omega)) (hpos i (by omega))
      have hleft : r ((j : ℤ) - 1) ^ j ≤ U (j : ℤ) / U 0 := by
        have hpr := prod_range_ratio_eq hpos 0 j (by omega)
        simp only [zero_add] at hpr
        rw [← hpr]
        calc r ((j : ℤ) - 1) ^ j
            = ∏ _ ∈ Finset.range j, r ((j : ℤ) - 1) := by rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ i ∈ Finset.range j, r (i : ℤ) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ (hr0 _ (by omega)).le) fun i hi ↦ ?_
                rw [Finset.mem_range] at hi
                exact logConcave_ratio_antitone hU hpos (by omega) (by omega)
      have hright : U (s : ℤ) / U (j : ℤ) ≤ r ((j : ℤ) - 1) ^ (s - j) := by
        have hpr := prod_range_ratio_eq hpos (j : ℤ) (s - j) (by omega)
        rw [show (j : ℤ) + ((s - j : ℕ) : ℤ) = (s : ℤ) by omega] at hpr
        rw [← hpr]
        calc ∏ i ∈ Finset.range (s - j), r ((j : ℤ) + (i : ℤ))
            ≤ ∏ _ ∈ Finset.range (s - j), r ((j : ℤ) - 1) := by
                refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i hi ↦ ?_
                · rw [Finset.mem_range] at hi
                  exact (hr0 _ (by omega)).le
                · rw [Finset.mem_range] at hi
                  exact logConcave_ratio_antitone hU hpos (by omega) (by omega)
          _ = r ((j : ℤ) - 1) ^ (s - j) := by rw [Finset.prod_const, Finset.card_range]
      have hpow1 : (U (s : ℤ) / U (j : ℤ)) ^ j ≤ (r ((j : ℤ) - 1) ^ (s - j)) ^ j :=
        pow_le_pow_left₀ (div_pos (hpos _ le_rfl) (hpos _ (by omega))).le hright j
      have hpow2 : (r ((j : ℤ) - 1) ^ j) ^ (s - j) ≤ (U (j : ℤ) / U 0) ^ (s - j) :=
        pow_le_pow_left₀ (pow_nonneg (hr0 _ (by omega)).le _) hleft (s - j)
      have hpow_eq : (r ((j : ℤ) - 1) ^ (s - j)) ^ j = (r ((j : ℤ) - 1) ^ j) ^ (s - j) := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      have hcomb : (U (s : ℤ) / U (j : ℤ)) ^ j ≤ (U (j : ℤ) / U 0) ^ (s - j) :=
        hpow1.trans (hpow_eq ▸ hpow2)
      rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos (hpos _ (by omega)) j)
        (pow_pos (hpos 0 (by omega)) (s - j))] at hcomb
      have hUj : U (j : ℤ) ^ j * U (j : ℤ) ^ (s - j) = U (j : ℤ) ^ s := by
        rw [← pow_add, Nat.add_sub_cancel' hjs]
      nlinarith [hUj]

private lemma logConcave_geom_neg_le {U : ℤ → ℝ} (hU : IsLogConcaveSeq U) {s : ℕ}
    (hpos : ∀ i : ℤ, i ≤ (s : ℤ) → 0 < U i) (k : ℕ) :
    U (-(k : ℤ)) ^ s * U (s : ℤ) ^ k ≤ U 0 ^ (s + k) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp
  · let r : ℤ → ℝ := fun i ↦ U (i + 1) / U i
    have hr0 : ∀ i, i < (s : ℤ) → 0 < r i := fun i hi ↦
      div_pos (hpos (i + 1) (by omega)) (hpos i (by omega))
    have hleft : r 0 ^ k ≤ U 0 / U (-(k : ℤ)) := by
      have hpr := prod_range_ratio_eq hpos (-(k : ℤ)) k (by omega)
      rw [show -(k : ℤ) + (k : ℤ) = 0 by omega] at hpr
      rw [← hpr]
      calc r 0 ^ k
          = ∏ _ ∈ Finset.range k, r 0 := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range k, r (-(k : ℤ) + (i : ℤ)) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ (hr0 0 (by omega)).le) fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              exact logConcave_ratio_antitone hU hpos (by omega) (by omega)
    have hright : U (s : ℤ) / U 0 ≤ r 0 ^ s := by
      have hpr := prod_range_ratio_eq hpos 0 s (by omega)
      simp only [zero_add] at hpr
      rw [← hpr]
      calc ∏ i ∈ Finset.range s, r (i : ℤ)
          ≤ ∏ _ ∈ Finset.range s, r 0 := by
              refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i hi ↦ ?_
              · rw [Finset.mem_range] at hi
                exact (hr0 _ (by omega)).le
              · rw [Finset.mem_range] at hi
                exact logConcave_ratio_antitone hU hpos (by omega) (by omega)
        _ = r 0 ^ s := by rw [Finset.prod_const, Finset.card_range]
    have hpow1 : (U (s : ℤ) / U 0) ^ k ≤ (r 0 ^ s) ^ k :=
      pow_le_pow_left₀ (div_pos (hpos _ le_rfl) (hpos _ (by omega))).le hright k
    have hpow2 : (r 0 ^ k) ^ s ≤ (U 0 / U (-(k : ℤ))) ^ s :=
      pow_le_pow_left₀ (pow_nonneg (hr0 0 (by omega)).le _) hleft s
    have hpow_eq : (r 0 ^ s) ^ k = (r 0 ^ k) ^ s := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hcomb : (U (s : ℤ) / U 0) ^ k ≤ (U 0 / U (-(k : ℤ))) ^ s :=
      hpow1.trans (hpow_eq ▸ hpow2)
    rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos (hpos 0 (by omega)) k)
      (pow_pos (hpos _ (by omega)) s)] at hcomb
    rw [pow_add, mul_comm (U (-(k : ℤ)) ^ s) (U (s : ℤ) ^ k)]
    exact hcomb

private lemma sum_upperTailInt_le {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (htsum : ∑' k, p k = 1) (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k))
    (s : ℕ) :
    ∑ j ∈ Finset.Icc 1 s, upperTailInt p (⌈meanInt p⌉ + (j : ℤ)) ≤ absDevMeanInt p / 2 := by
  have hs_mem : ∀ j ∈ Finset.Icc 1 s,
      Summable (fun k : ℤ ↦ if ⌈meanInt p⌉ + (j : ℤ) ≤ k then p k else 0) := fun j _ ↦
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hp0 k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp0 k]) hsum
  have hsum_max : Summable (fun k : ℤ ↦ max 0 ((k : ℝ) - meanInt p) * p k) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (le_max_left _ _) (hp0 k)) (fun k ↦ ?_)
      (summable_abs_sub_meanInt_mul hp0 hsum h1)
    exact mul_le_mul_of_nonneg_right (max_le (abs_nonneg _) (le_abs_self _)) (hp0 k)
  simp_rw [upperTailInt_apply]
  rw [← Summable.tsum_finsetSum hs_mem, ← tsum_max_zero_sub_meanInt hp0 hsum htsum h1]
  refine (summable_sum hs_mem).tsum_le_tsum (fun k ↦ ?_) hsum_max
  have hpt : ∑ j ∈ Finset.Icc 1 s, (if ⌈meanInt p⌉ + (j : ℤ) ≤ k then p k else 0) =
      ((Finset.Icc 1 s).filter (fun j : ℕ ↦ ⌈meanInt p⌉ + (j : ℤ) ≤ k)).card * p k := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hpt]
  refine mul_le_mul_of_nonneg_right ?_ (hp0 k)
  by_cases hk : ⌈meanInt p⌉ < k
  · have hsub : (Finset.Icc 1 s).filter (fun j : ℕ ↦ ⌈meanInt p⌉ + (j : ℤ) ≤ k) ⊆
        Finset.Icc 1 (k - ⌈meanInt p⌉).toNat := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_Icc]
      exact ⟨hj.1.1, by omega⟩
    have hcard : (((Finset.Icc 1 s).filter (fun j : ℕ ↦ ⌈meanInt p⌉ + (j : ℤ) ≤ k)).card : ℝ) ≤
        (k - ⌈meanInt p⌉ : ℝ) := by
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      have hcast : ((k - ⌈meanInt p⌉).toNat : ℝ) = (k : ℝ) - (⌈meanInt p⌉ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      exact (Nat.cast_le.mpr hc).trans hcast.le
    have hceil : (k : ℝ) - (⌈meanInt p⌉ : ℝ) ≤ (k : ℝ) - meanInt p :=
      sub_le_sub_left (Int.le_ceil _) _
    exact hcard.trans (hceil.trans (le_max_right _ _))
  · have hemp : (Finset.Icc 1 s).filter (fun j : ℕ ↦ ⌈meanInt p⌉ + (j : ℤ) ≤ k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact le_max_left _ _

private lemma sum_one_sub_upperTailInt_neg_le {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (htsum : ∑' k, p k = 1) (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k))
    (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 - upperTailInt p (⌈meanInt p⌉ - (k : ℤ))) ≤ absDevMeanInt p / 2 := by
  have hs_mem : ∀ k ∈ Finset.Icc 1 K,
      Summable (fun n : ℤ ↦ if n < ⌈meanInt p⌉ - (k : ℤ) then p n else 0) := fun k _ ↦
    Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact hp0 n; exact le_rfl])
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact hp0 n]) hsum
  have hsum_max : Summable (fun n : ℤ ↦ max 0 (meanInt p - (n : ℝ)) * p n) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (le_max_left _ _) (hp0 n)) (fun n ↦ ?_)
      (summable_abs_sub_meanInt_mul hp0 hsum h1)
    refine mul_le_mul_of_nonneg_right (max_le (abs_nonneg _) ?_) (hp0 n)
    rw [← abs_neg, neg_sub]; exact le_abs_self _
  simp_rw [one_sub_upperTailInt_eq hp0 hsum htsum]
  rw [← Summable.tsum_finsetSum hs_mem, ← tsum_max_zero_meanInt_sub hp0 hsum htsum h1]
  refine (summable_sum hs_mem).tsum_le_tsum (fun n ↦ ?_) hsum_max
  have hpt : ∑ k ∈ Finset.Icc 1 K, (if n < ⌈meanInt p⌉ - (k : ℤ) then p n else 0) =
      ((Finset.Icc 1 K).filter (fun k : ℕ ↦ n < ⌈meanInt p⌉ - (k : ℤ))).card * p n := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hpt]
  refine mul_le_mul_of_nonneg_right ?_ (hp0 n)
  by_cases hn : n < ⌈meanInt p⌉ - 1
  · have hsub : (Finset.Icc 1 K).filter (fun k : ℕ ↦ n < ⌈meanInt p⌉ - (k : ℤ)) ⊆
        Finset.Icc 1 (⌈meanInt p⌉ - 1 - n).toNat := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      exact ⟨hk.1.1, by omega⟩
    have hcard : (((Finset.Icc 1 K).filter (fun k : ℕ ↦ n < ⌈meanInt p⌉ - (k : ℤ))).card : ℝ) ≤
        ((⌈meanInt p⌉ : ℝ) - 1 - (n : ℝ)) := by
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      have hcast : ((⌈meanInt p⌉ - 1 - n).toNat : ℝ) = (⌈meanInt p⌉ : ℝ) - 1 - (n : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      exact (Nat.cast_le.mpr hc).trans hcast.le
    have hceil : (⌈meanInt p⌉ : ℝ) - 1 - (n : ℝ) ≤ meanInt p - (n : ℝ) := by
      linarith [Int.ceil_lt_add_one (meanInt p)]
    exact hcard.trans (hceil.trans (le_max_right _ _))
  · have hemp : (Finset.Icc 1 K).filter (fun k : ℕ ↦ n < ⌈meanInt p⌉ - (k : ℤ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk
      rw [Finset.mem_Icc] at hk
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact le_max_left _ _

private lemma rpow_le_exp_neg_half_of_pow {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (n d : ℕ) (hd : 0 < d) (hpow : b ^ n * Real.exp (d : ℝ) ≤ 1)
    {r x : ℝ} (hx : 0 ≤ x) (hr : ((n : ℝ) / (2 * (d : ℝ))) * x ≤ r) :
    b ^ r ≤ Real.exp (-x / 2) := by
  have hbc : b ^ ((n : ℝ) / (2 * (d : ℝ))) ≤ Real.exp (-1 / 2) := by
    refine le_of_pow_le_pow_left₀ (by positivity : 2 * d ≠ 0) (Real.exp_pos _).le ?_
    rw [← Real.rpow_natCast (b ^ _), ← Real.rpow_mul hb0.le]
    have hmul : ((n : ℝ) / (2 * (d : ℝ))) * ((2 * d : ℕ) : ℝ) = (n : ℝ) := by
      push_cast; field_simp
    rw [hmul, Real.rpow_natCast, ← Real.exp_nat_mul]
    have hneg : ((2 * d : ℕ) : ℝ) * (-1 / 2 : ℝ) = -((d : ℝ)) := by push_cast; ring
    rw [hneg, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    exact hpow
  calc b ^ r ≤ b ^ (((n : ℝ) / (2 * (d : ℝ))) * x) :=
        Real.rpow_le_rpow_of_exponent_ge hb0 hb1 hr
    _ = (b ^ ((n : ℝ) / (2 * (d : ℝ)))) ^ x := Real.rpow_mul hb0.le _ _
    _ ≤ (Real.exp (-1 / 2)) ^ x := Real.rpow_le_rpow (Real.rpow_nonneg hb0.le _) hbc hx
    _ = Real.exp (-x / 2) := by rw [← Real.exp_mul]; ring_nf

private lemma exp_16_lt_three_pow_16 : Real.exp (16 : ℝ) < 3 ^ 16 := by
  have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ hexp1_lt3 (Real.exp_pos 1).le (by norm_num)

private lemma upperTailInt_large_ge_third {q M₁ x : ℝ} {s : ℕ} (hs : 6 ≤ s)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hx0 : 0 ≤ x)
    (hs_gt_x : (27 / 32 : ℝ) * (2 * M₁ + 1) * x < (s : ℝ))
    (hs_gt_M : 54 / 5 * M₁ + 27 / 5 < (s : ℝ))
    (hsum_q : ∑ j ∈ Finset.Icc 1 s, q ^ j ≤ 3 / 2 * M₁) :
    q ^ s ≤ Real.exp (-x / 2) := by
  have h16 := exp_16_lt_three_pow_16
  rcases le_or_gt q (1 / 2) with hq_half | hq_half
  · have hq_pow_le : q ^ (s : ℝ) ≤ (1 / 2 : ℝ) ^ (s : ℝ) :=
      Real.rpow_le_rpow hq0.le hq_half (Nat.cast_nonneg s)
    have h27 : (27 : ℝ) / (2 * (16 : ℝ)) * x ≤ (s : ℝ) := by
      have hM : 0 ≤ M₁ := by
        have h0 : 0 ≤ ∑ j ∈ Finset.Icc 1 s, q ^ j :=
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0.le _
        linarith
      nlinarith
    have hexp_le : (1 / 2 : ℝ) ^ (s : ℝ) ≤ Real.exp (-x / 2) :=
      rpow_le_exp_neg_half_of_pow (by norm_num) (by norm_num) 27 16 (by norm_num)
        (by nlinarith [show (1 / 2 : ℝ) ^ 27 * 3 ^ 16 ≤ 1 by norm_num]) hx0 h27
    exact (Real.rpow_natCast q s).symm ▸ hq_pow_le.trans hexp_le
  · rcases le_or_gt q (2 / 3) with hq_twothirds | hq_twothirds
    · have hq_le_sum : q ≤ ∑ j ∈ Finset.Icc 1 s, q ^ j := by
        calc q = q ^ (1 : ℕ) := (pow_one q).symm
          _ ≤ ∑ j ∈ Finset.Icc 1 s, q ^ j :=
            Finset.single_le_sum (f := fun j ↦ q ^ j)
              (fun _ _ ↦ pow_nonneg hq0.le _) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hM₁_third : 1 / 3 < M₁ := by linarith
      have h45 : (45 : ℝ) / (2 * (16 : ℝ)) * x ≤ (s : ℝ) := by
        have : (5 / 3 : ℝ) < 2 * M₁ + 1 := by linarith
        nlinarith [show ((45 : ℝ) / (2 * (16 : ℝ))) = (27 / 32 : ℝ) * (5 / 3) by norm_num]
      have hq_pow_le : q ^ (s : ℝ) ≤ (2 / 3 : ℝ) ^ (s : ℝ) :=
        Real.rpow_le_rpow hq0.le hq_twothirds (Nat.cast_nonneg s)
      have hexp_le : (2 / 3 : ℝ) ^ (s : ℝ) ≤ Real.exp (-x / 2) :=
        rpow_le_exp_neg_half_of_pow (by norm_num) (by norm_num) 45 16 (by norm_num)
          (by nlinarith [show (2 / 3 : ℝ) ^ 45 * 3 ^ 16 ≤ 1 by norm_num]) hx0 h45
      exact (Real.rpow_natCast q s).symm ▸ hq_pow_le.trans hexp_le
    · have hq_pow_lt_sixth : q ^ s < 1 / 6 := by
        by_contra! hge
        have hsum_ge : (s : ℝ) / 6 ≤ ∑ j ∈ Finset.Icc 1 s, q ^ j := by
          calc (s : ℝ) / 6 = ∑ _ ∈ Finset.Icc 1 s, (1 / 6 : ℝ) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
            _ ≤ ∑ j ∈ Finset.Icc 1 s, q ^ j := by
                refine Finset.sum_le_sum fun j hj ↦ hge.trans ?_
                exact pow_le_pow_of_le_one hq0.le hq1 (Finset.mem_Icc.mp hj).2
        linarith
      have hq_lt1 : q < 1 := by
        by_contra! hge
        have : q = 1 := le_antisymm hq1 hge
        rw [this, one_pow] at hq_pow_lt_sixth
        linarith
      have hgeom_sum : ∑ j ∈ Finset.Icc 1 s, q ^ j = q * (1 - q ^ s) / (1 - q) := by
        have hsub : ∑ j ∈ Finset.range s, q ^ j = (1 - q ^ s) / (1 - q) := by
          rw [geom_sum_eq hq_lt1.ne s]
          have hne1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt1.ne
          have hne2 : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt1.ne'
          field_simp; ring
        have hshift : ∑ j ∈ Finset.Icc 1 s, q ^ j = q * ∑ j ∈ Finset.range s, q ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun j ↦ j - 1) (fun j hj ↦ ?_) (fun a ha b hb h ↦ ?_)
            (fun i hi ↦ ⟨i + 1, ?_, by simp⟩) (fun j hj ↦ ?_)
          · rw [Finset.mem_Icc] at hj
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
          · rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at h; omega
          · rw [Finset.mem_coe, Finset.mem_range] at hi
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega))
          · rw [Finset.mem_Icc] at hj
            have hj1 : j - 1 + 1 = j := by omega
            calc q ^ j = q ^ (j - 1 + 1) := by rw [hj1]
              _ = q * q ^ (j - 1) := by rw [pow_succ']
        rw [hshift, hsub]; ring
      have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
      have hgeom_lb : 5 / (9 * (1 - q)) < ∑ j ∈ Finset.Icc 1 s, q ^ j := by
        have hnum : (5 : ℝ) / 9 < q * (1 - q ^ s) := by nlinarith
        have hdiv := div_lt_div_of_pos_right hnum h1q_pos
        rw [hgeom_sum]
        calc 5 / (9 * (1 - q)) = (5 / 9 : ℝ) / (1 - q) := by field_simp
          _ < q * (1 - q ^ s) / (1 - q) := hdiv
      have hM₁_pos : 0 < M₁ := by
        have : (0 : ℝ) < 3 / 2 * M₁ :=
          (div_pos (by norm_num) (by positivity)).trans (hgeom_lb.trans_le hsum_q)
        linarith
      have h1q_lb : 10 / (27 * M₁) < 1 - q := by
        have hlt : 5 / (9 * (1 - q)) < 3 / 2 * M₁ := hgeom_lb.trans_le hsum_q
        rw [div_lt_iff₀ (by positivity)] at hlt ⊢
        nlinarith
      have hq_exp : q ≤ Real.exp (-(1 - q)) := by
        simpa [neg_sub] using Real.add_one_le_exp (q - 1)
      have hexp_s : q ^ s ≤ Real.exp (-(s : ℝ) * (1 - q)) := by
        calc q ^ s ≤ (Real.exp (-(1 - q))) ^ s := pow_le_pow_left₀ hq0.le hq_exp s
          _ = Real.exp ((s : ℝ) * -(1 - q)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-(s : ℝ) * (1 - q)) := by ring_nf
      refine hexp_s.trans (Real.exp_le_exp.mpr ?_)
      have hs_ge : (27 / 16 : ℝ) * M₁ * x < (s : ℝ) := by nlinarith
      have hmul : (27 / 16 : ℝ) * M₁ * x * (10 / (27 * M₁)) ≤ (s : ℝ) * (1 - q) :=
        mul_le_mul hs_ge.le h1q_lb.le (by positivity) (by positivity)
      have hsimp : (27 / 16 : ℝ) * M₁ * x * (10 / (27 * M₁)) = 5 / 8 * x := by
        field_simp [hM₁_pos.ne']; ring
      linarith

private lemma upperTailInt_large_lt_third_lt_one {U0 q M₁ x : ℝ} {s : ℕ}
    (hU0 : U0 < 1 / 3) (hM₁ : 0 ≤ M₁) (hM₁_lt : M₁ < 1)
    (hq0 : 0 < q) (hx0 : 0 ≤ x)
    (hs_gt_x : (27 / 32 : ℝ) * (2 * M₁ + 1) * x < (s : ℝ))
    (hq_ub : q ≤ U0 / (1 - M₁ / 2)) :
    q ^ s ≤ Real.exp (-x / 2) := by
  have h16 := exp_16_lt_three_pow_16
  rcases le_or_gt M₁ (2 / 3) with hM₁_twothirds | hM₁_twothirds
  · have hq_half : q ≤ 1 / 2 := by
      have h1m : 2 / 3 ≤ 1 - M₁ / 2 := by linarith
      have hdiv : U0 / (1 - M₁ / 2) ≤ (1 / 3) / (2 / 3) :=
        div_le_div₀ (by positivity) hU0.le (by positivity) h1m
      exact hq_ub.trans (hdiv.trans_eq (by norm_num))
    have h27 : (27 : ℝ) / (2 * (16 : ℝ)) * x ≤ (s : ℝ) := by nlinarith
    have hq_pow_le : q ^ (s : ℝ) ≤ (1 / 2 : ℝ) ^ (s : ℝ) :=
      Real.rpow_le_rpow hq0.le hq_half (Nat.cast_nonneg s)
    have hexp_le : (1 / 2 : ℝ) ^ (s : ℝ) ≤ Real.exp (-x / 2) :=
      rpow_le_exp_neg_half_of_pow (by norm_num) (by norm_num) 27 16 (by norm_num)
        (by nlinarith [show (1 / 2 : ℝ) ^ 27 * 3 ^ 16 ≤ 1 by norm_num]) hx0 h27
    exact (Real.rpow_natCast q s).symm ▸ hq_pow_le.trans hexp_le
  · have hq_twothirds : q ≤ 2 / 3 := by
      have h1m : 1 / 2 ≤ 1 - M₁ / 2 := by linarith
      have hdiv : U0 / (1 - M₁ / 2) ≤ (1 / 3) / (1 / 2) :=
        div_le_div₀ (by positivity) hU0.le (by positivity) h1m
      exact hq_ub.trans (hdiv.trans_eq (by norm_num))
    have h45 : (45 : ℝ) / (2 * (16 : ℝ)) * x ≤ (s : ℝ) := by
      have : (5 / 3 : ℝ) < 2 * M₁ + 1 := by linarith
      nlinarith [show ((45 : ℝ) / (2 * (16 : ℝ))) = (27 / 32 : ℝ) * (5 / 3) by norm_num]
    have hq_pow_le : q ^ (s : ℝ) ≤ (2 / 3 : ℝ) ^ (s : ℝ) :=
      Real.rpow_le_rpow hq0.le hq_twothirds (Nat.cast_nonneg s)
    have hexp_le : (2 / 3 : ℝ) ^ (s : ℝ) ≤ Real.exp (-x / 2) :=
      rpow_le_exp_neg_half_of_pow (by norm_num) (by norm_num) 45 16 (by norm_num)
        (by nlinarith [show (2 / 3 : ℝ) ^ 45 * 3 ^ 16 ≤ 1 by norm_num]) hx0 h45
    exact (Real.rpow_natCast q s).symm ▸ hq_pow_le.trans hexp_le

private lemma upperTailInt_large_lt_third_ge_one {U : ℤ → ℝ} {q M₁ x : ℝ} {s : ℕ}
    (hU0 : U 0 < 1 / 3) (hU0_nonneg : 0 ≤ U 0) (hM₁_ge : 1 ≤ M₁)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hx0 : 0 ≤ x)
    (hs_gt_x : (27 / 32 : ℝ) * (2 * M₁ + 1) * x < (s : ℝ))
    (hUneg_le : ∀ k : ℕ, U (-(k : ℤ)) ≤ U 0 * q ^ (-(k : ℤ)))
    (hsum_neg : ∀ K : ℕ, ∑ k ∈ Finset.Icc 1 K, (1 - U (-(k : ℤ))) ≤ M₁ / 2) :
    q ^ s ≤ Real.exp (-x / 2) := by
  set K : ℕ := ⌊5 / 4 * M₁⌋₊ + 1
  have hK_gt : 5 / 4 * M₁ < (K : ℝ) := by
    dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
  have hK_le : (K : ℝ) ≤ 5 / 4 * M₁ + 1 := by
    dsimp [K]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 5 / 4 * M₁)]
  have hqK_gt : 3 / 5 < U 0 * q ^ (-(K : ℤ)) := by
    by_contra! hle
    have hsum_lb : (K : ℝ) * (2 / 5) ≤ ∑ k ∈ Finset.Icc 1 K, (1 - U (-(k : ℤ))) := by
      calc (K : ℝ) * (2 / 5) = ∑ _ ∈ Finset.Icc 1 K, (2 / 5 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 - U (-(k : ℤ))) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            have hk_le : U (-(k : ℤ)) ≤ U 0 * q ^ (-(K : ℤ)) := by
              refine (hUneg_le k).trans (mul_le_mul_of_nonneg_left ?_ hU0_nonneg)
              rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
                inv_le_inv₀ (pow_pos hq0 k) (pow_pos hq0 K)]
              exact pow_le_pow_of_le_one hq0.le hq1 hk.2
            linarith
    linarith [hsum_neg K]
  have hqK_lt : q ^ K < 5 / 9 := by
    rw [zpow_neg, zpow_natCast, lt_mul_inv_iff₀ (pow_pos hq0 K)] at hqK_gt
    linarith
  have hratio_K : (9 / 8 : ℝ) * x ≤ (s : ℝ) / (K : ℝ) := by
    have h1 : (K : ℝ) ≤ 3 / 4 * (2 * M₁ + 1) := by linarith
    have h2 : (9 / 8 : ℝ) * x * (K : ℝ) ≤ (27 / 32 : ℝ) * (2 * M₁ + 1) * x := by
      have : (9 / 8 : ℝ) * (K : ℝ) ≤ (27 / 32 : ℝ) * (2 * M₁ + 1) := by linarith
      nlinarith
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < K)).mpr (h2.trans hs_gt_x.le)
  have hqK_pow : q ^ (s : ℝ) = (q ^ K) ^ ((s : ℝ) / (K : ℝ)) := by
    rw [← Real.rpow_natCast q K, ← Real.rpow_mul hq0.le]
    congr 1; exact (mul_div_cancel₀ (s : ℝ) (by linarith : (K : ℝ) ≠ 0)).symm
  have hq_pow_le : q ^ (s : ℝ) ≤ (5 / 9 : ℝ) ^ ((s : ℝ) / (K : ℝ)) :=
    hqK_pow ▸ Real.rpow_le_rpow (pow_nonneg hq0.le K) hqK_lt.le (by positivity)
  have hexp4 : Real.exp (4 : ℝ) < 3 ^ 4 := by
    have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hexp1_lt3 (Real.exp_pos 1).le (by norm_num)
  have hexp_le : (5 / 9 : ℝ) ^ ((s : ℝ) / (K : ℝ)) ≤ Real.exp (-x / 2) :=
    rpow_le_exp_neg_half_of_pow (by norm_num) (by norm_num) 9 4 (by norm_num)
      (by nlinarith [show (5 / 9 : ℝ) ^ 9 * 3 ^ 4 ≤ 1 by norm_num]) hx0
      (by simpa [show ((9 : ℝ) / (2 * (4 : ℝ))) = 9 / 8 by norm_num] using hratio_K)
  exact (Real.rpow_natCast q s).symm ▸ hq_pow_le.trans hexp_le

private lemma upperTailInt_le_exp_large {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p)
    (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k))
    {α : ℝ} (hx : 32 / 5 ≤ α / (2 * absDevMeanInt p + 1)) :
    upperTailInt p ⌈meanInt p + α⌉ ≤ Real.exp (-α / (2 * (2 * absDevMeanInt p + 1))) := by
  set M₁ := absDevMeanInt p
  set x := α / (2 * M₁ + 1)
  have hM₁ : 0 ≤ M₁ := absDevMeanInt_nonneg hp.nonneg
  have hdenom : 0 < 2 * M₁ + 1 := by linarith
  have hα_eq : α = x * (2 * M₁ + 1) := by dsimp [x]; field_simp
  have hα_ge : 32 / 5 ≤ α := by rw [hα_eq]; nlinarith
  have hx0 : 0 ≤ x := by linarith
  set m₀ : ℤ := ⌈meanInt p⌉
  set m₁ : ℤ := ⌈meanInt p + α⌉
  let U : ℤ → ℝ := fun k ↦ upperTailInt p (m₀ + k)
  have hU_lc : IsLogConcaveSeq U := by
    simpa [U, add_comm] using hp.isLogConcaveSeq_upperTailInt.shift m₀
  have hU_anti : ∀ {a b : ℤ}, a ≤ b → U b ≤ U a := fun hab ↦
    upperTailInt_antitone hp.nonneg hp.summable (by omega)
  have hm_diff_gt : α - 1 < ((m₁ - m₀ : ℤ) : ℝ) := by
    have h1_lt : (m₀ : ℝ) < meanInt p + 1 := Int.ceil_lt_add_one _
    have h2_le : meanInt p + α ≤ (m₁ : ℝ) := Int.le_ceil _
    push_cast; linarith
  have hm_diff_pos : 6 ≤ m₁ - m₀ := by
    have h5 : (5 : ℝ) < ((m₁ - m₀ : ℤ) : ℝ) := by linarith
    have h5z : (5 : ℤ) < m₁ - m₀ := by exact_mod_cast h5
    omega
  set s : ℕ := (m₁ - m₀).toNat
  have hs6 : 6 ≤ s := by dsimp [s]; omega
  have hs0 : 0 < s := by omega
  have hs_int : (s : ℤ) = m₁ - m₀ := Int.toNat_of_nonneg (by omega)
  have hs_gt : (27 / 32 : ℝ) * α < (s : ℝ) := by
    have hs_eq : (s : ℝ) = ((m₁ - m₀ : ℤ) : ℝ) := by exact_mod_cast hs_int
    rw [hs_eq]
    nlinarith
  have hs_gt_x : (27 / 32 : ℝ) * (2 * M₁ + 1) * x < (s : ℝ) := by
    have : (2 * M₁ + 1) * x = α := by rw [hα_eq]; ring
    linarith
  have hs_gt_M : 54 / 5 * M₁ + 27 / 5 < (s : ℝ) := by
    have : (32 / 5 : ℝ) * (2 * M₁ + 1) ≤ α := by rw [hα_eq]; nlinarith
    nlinarith
  have hUs_eq : U (s : ℤ) = upperTailInt p m₁ := by dsimp [U]; congr 1; omega
  have hexp_arg : -α / (2 * (2 * M₁ + 1)) = -x / 2 := by simp only [x]; field_simp
  rw [← hUs_eq, hexp_arg]
  rcases eq_or_lt_of_le (hU_lc.nonneg (s : ℤ)) with hUs0 | hUs_pos
  · rw [← hUs0]; exact (Real.exp_pos _).le
  · have hU_pos : ∀ i : ℤ, i ≤ (s : ℤ) → 0 < U i := fun i hi ↦
      lt_of_lt_of_le hUs_pos (hU_anti hi)
    have hU0_pos : 0 < U 0 := hU_pos 0 (by omega)
    let q : ℝ := (U (s : ℤ) / U 0) ^ ((1 : ℝ) / (s : ℝ))
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (div_pos hUs_pos hU0_pos) _
    have hq_le_one : q ≤ 1 := Real.rpow_le_one (div_pos hUs_pos hU0_pos).le
      ((div_le_one hU0_pos).mpr (hU_anti (by omega : (0 : ℤ) ≤ s))) (by positivity)
    have hq_pow_s : q ^ s = U (s : ℤ) / U 0 := by
      dsimp [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hUs_pos hU0_pos).le]
      have : (1 / (s : ℝ)) * (s : ℝ) = 1 := one_div_mul_cancel (by positivity)
      rw [this, Real.rpow_one]
    have hU0_le : U 0 ≤ 1 := upperTailInt_le_one hp.nonneg hp.summable hp.tsum_eq_one _
    have hUs_le_qs : U (s : ℤ) ≤ q ^ s := by
      have : U (s : ℤ) = U 0 * q ^ s := by rw [hq_pow_s]; field_simp [hU0_pos.ne']
      nlinarith [pow_nonneg hq_pos.le s]
    have hUj_ge : ∀ j ∈ Finset.Icc 1 s, U 0 * q ^ j ≤ U (j : ℤ) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      refine le_of_pow_le_pow_left₀ hs0.ne' (hU_pos (j : ℤ) (by omega)).le ?_
      have hpow_lhs : (U 0 * q ^ j) ^ s = U 0 ^ (s - j) * U (s : ℤ) ^ j := by
        rw [mul_pow, ← pow_mul, mul_comm j s, pow_mul, hq_pow_s, div_pow]
        have hU0_ne : U 0 ≠ 0 := hU0_pos.ne'
        have hsp : U 0 ^ s = U 0 ^ (s - j) * U 0 ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hj.2]
        rw [hsp]; field_simp
      rw [hpow_lhs]
      exact logConcave_geom_mid_ge hU_lc hU_pos hj.2
    have hUneg_le : ∀ k : ℕ, U (-(k : ℤ)) ≤ U 0 * q ^ (-(k : ℤ)) := by
      intro k
      refine le_of_pow_le_pow_left₀ hs0.ne' (mul_nonneg hU0_pos.le (zpow_nonneg hq_pos.le _)) ?_
      have hpow_rhs : (U 0 * q ^ (-(k : ℤ))) ^ s * U (s : ℤ) ^ k = U 0 ^ (s + k) := by
        rw [mul_pow, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm k s, pow_mul,
          hq_pow_s, div_pow]
        have hUs_ne : U (s : ℤ) ≠ 0 := hUs_pos.ne'
        have hU0_ne : U 0 ≠ 0 := hU0_pos.ne'
        rw [pow_add]; field_simp
      refine le_of_mul_le_mul_right ?_ (pow_pos hUs_pos k)
      rw [hpow_rhs]
      exact logConcave_geom_neg_le hU_lc hU_pos k
    have hsum_pos : ∑ j ∈ Finset.Icc 1 s, U (j : ℤ) ≤ M₁ / 2 :=
      sum_upperTailInt_le hp.nonneg hp.summable hp.tsum_eq_one h1 s
    have hsum_neg : ∀ K : ℕ, ∑ k ∈ Finset.Icc 1 K, (1 - U (-(k : ℤ))) ≤ M₁ / 2 := fun K ↦
      sum_one_sub_upperTailInt_neg_le hp.nonneg hp.summable hp.tsum_eq_one h1 K
    refine hUs_le_qs.trans ?_
    by_cases hU0_third : 1 / 3 ≤ U 0
    · have hsum_q : ∑ j ∈ Finset.Icc 1 s, q ^ j ≤ 3 / 2 * M₁ := by
        have h_le : (1 / 3 : ℝ) * ∑ j ∈ Finset.Icc 1 s, q ^ j ≤
            ∑ j ∈ Finset.Icc 1 s, U (j : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact (mul_le_mul_of_nonneg_right hU0_third (pow_nonneg hq_pos.le j)).trans (hUj_ge j hj)
        linarith
      exact upperTailInt_large_ge_third hs6 hq_pos hq_le_one hx0 hs_gt_x hs_gt_M hsum_q
    · push Not at hU0_third
      rcases lt_or_ge M₁ 1 with hM₁_lt | hM₁_ge
      · have hsum1 : ∑ k ∈ Finset.Icc (1 : ℕ) 1, (1 - U (-(k : ℤ))) = 1 - U (-1) := by simp
        have hUm1 : 1 - M₁ / 2 ≤ U (-1) := by linarith [hsum_neg 1, hsum1]
        have hq_ub : q ≤ U 0 / (1 - M₁ / 2) := by
          have h1u : 1 - M₁ / 2 ≤ U 0 * q ^ (-1 : ℤ) :=
            hUm1.trans (by simpa using hUneg_le 1)
          rw [zpow_neg_one, le_mul_inv_iff₀ hq_pos] at h1u
          exact (le_div_iff₀ (by linarith)).mpr (by linarith)
        exact upperTailInt_large_lt_third_lt_one hU0_third hM₁ hM₁_lt hq_pos hx0 hs_gt_x hq_ub
      · exact upperTailInt_large_lt_third_ge_one hU0_third hU0_pos.le hM₁_ge hq_pos hq_le_one hx0
          hs_gt_x hUneg_le hsum_neg

/-! ### 4. Main Marsiglietti–Pandey Sub-Exponential Tail Bounds -/

/-- **Marsiglietti–Pandey sharp one-sided upper-tail bound** for deviations exceeding
$2\,\mathrm{absDevMeanInt}\, p + 1$: if $p$ is a discrete log-concave distribution with finite
first absolute moment and $2\,\mathrm{absDevMeanInt}\, p + 1 < \alpha$, then
$\sum_{k : k - \mathrm{meanInt}\, p \ge \alpha} p_k \le
\exp\!\bigl(-\alpha / (2(2\,\mathrm{absDevMeanInt}\, p + 1))\bigr)$. -/
theorem IsDiscreteLogConcaveDist.upperTail_sub_meanInt_le_exp_of_lt {p : ℤ → ℝ}
    (hp : IsDiscreteLogConcaveDist p) (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k))
    {α : ℝ} (hα : 2 * absDevMeanInt p + 1 < α) :
    ∑' k : ℤ, (if α ≤ (k : ℝ) - meanInt p then p k else 0) ≤
      Real.exp (-α / (2 * (2 * absDevMeanInt p + 1))) := by
  have hM₁ : 0 ≤ absDevMeanInt p := absDevMeanInt_nonneg hp.nonneg
  have hdenom : 0 < 2 * absDevMeanInt p + 1 := by linarith
  have hα_pos : 0 < α := by linarith
  have heq : (fun k : ℤ ↦ if α ≤ (k : ℝ) - meanInt p then p k else 0) =
      fun k : ℤ ↦ if ⌈meanInt p + α⌉ ≤ k then p k else 0 := by
    ext k; congr 1; exact propext ⟨fun h ↦ Int.ceil_le.mpr (by linarith),
      fun h ↦ by have := Int.ceil_le.mp h; linarith⟩
  rw [heq, ← upperTailInt_apply]
  set x := α / (2 * absDevMeanInt p + 1)
  have hx1 : 1 < x := (one_lt_div hdenom).mpr hα
  rcases le_or_gt x (32 / 5) with hx_mid | hx_large
  · have hmk := markov_upperTail_le hp h1 α
    have hR1 : upperTailInt p ⌈meanInt p + α⌉ ≤ absDevMeanInt p / (2 * α) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hR2 : absDevMeanInt p / (2 * α) ≤ 1 / (4 * x) := by
      have hα_eq : α = x * (2 * absDevMeanInt p + 1) := by dsimp [x]; field_simp
      rw [hα_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hR3 : 1 / (4 * x) ≤ Real.exp (-x / 2) := by
      have hexp := exp_half_le_four_mul hx1.le hx_mid
      rw [show -x / 2 = -(x / 2) by ring, Real.exp_neg, div_le_iff₀ (by positivity)]
      have hprod := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.exp_pos (x / 2)).le)
      rw [inv_mul_cancel₀ (Real.exp_pos (x / 2)).ne'] at hprod
      linarith
    have hexp_arg : -α / (2 * (2 * absDevMeanInt p + 1)) = -x / 2 := by
      simp only [x]; field_simp
    rw [hexp_arg]
    exact hR1.trans (hR2.trans hR3)
  · exact upperTailInt_le_exp_large hp h1 hx_large.le

/-- **Marsiglietti–Pandey sharp one-sided lower-tail bound** for deviations exceeding
$2\,\mathrm{absDevMeanInt}\, p + 1$: if $p$ is a discrete log-concave distribution with finite
first absolute moment and $2\,\mathrm{absDevMeanInt}\, p + 1 < \alpha$, then
$\sum_{k : \mathrm{meanInt}\, p - k \ge \alpha} p_k \le
\exp\!\bigl(-\alpha / (2(2\,\mathrm{absDevMeanInt}\, p + 1))\bigr)$. -/
theorem IsDiscreteLogConcaveDist.lowerTail_sub_meanInt_le_exp_of_lt {p : ℤ → ℝ}
    (hp : IsDiscreteLogConcaveDist p) (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k))
    {α : ℝ} (hα : 2 * absDevMeanInt p + 1 < α) :
    ∑' k : ℤ, (if α ≤ meanInt p - (k : ℝ) then p k else 0) ≤
      Real.exp (-α / (2 * (2 * absDevMeanInt p + 1))) := by
  have h := hp.comp_neg.upperTail_sub_meanInt_le_exp_of_lt (summable_abs_mul_comp_neg h1)
    (by rwa [absDevMeanInt_comp_neg])
  rw [absDevMeanInt_comp_neg, meanInt_comp_neg, ← (Equiv.neg ℤ).tsum_eq] at h
  convert h using 1
  exact tsum_congr fun k ↦ by simp [sub_eq_add_neg, add_comm]

/-- **Marsiglietti–Pandey sub-exponential tail bound on $\mathbb{Z}$**: for any discrete
log-concave distribution $p$ with $\sum_{k \in \mathbb{Z}} |k| p_k < \infty$ and any
$\alpha \ge 0$,
$\sum_{k : |k - \mathrm{meanInt}\, p| \ge \alpha} p_k \le
2 \exp\!\bigl(-\alpha / (2(2\,\mathrm{absDevMeanInt}\, p + 1))\bigr)$. -/
theorem IsDiscreteLogConcaveDist.tail_bound_abs_sub_meanInt {p : ℤ → ℝ}
    (hp : IsDiscreteLogConcaveDist p) (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k))
    {α : ℝ} (hα : 0 ≤ α) :
    ∑' k : ℤ, (if α ≤ |(k : ℝ) - meanInt p| then p k else 0) ≤
      2 * Real.exp (-α / (2 * (2 * absDevMeanInt p + 1))) := by
  have hsum_abs : Summable (fun k : ℤ ↦ if α ≤ |(k : ℝ) - meanInt p| then p k else 0) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hp.nonneg k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp.nonneg k]) hp.summable
  have hle_one : ∑' k : ℤ, (if α ≤ |(k : ℝ) - meanInt p| then p k else 0) ≤ 1 := by
    rw [← hp.tsum_eq_one]
    exact hsum_abs.tsum_le_tsum (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp.nonneg k])
      hp.summable
  rcases eq_or_lt_of_le hα with rfl | _
  · simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith
  · set M₁ := absDevMeanInt p
    have hM₁ : 0 ≤ M₁ := absDevMeanInt_nonneg hp.nonneg
    have hdenom : 0 < 2 * M₁ + 1 := by linarith
    set x := α / (2 * M₁ + 1)
    have hexp_arg : -α / (2 * (2 * M₁ + 1)) = -x / 2 := by simp only [x]; field_simp
    rw [hexp_arg]
    rcases le_or_gt x 1 with hx1 | hx1
    · have hexp_half : 1 / 2 ≤ Real.exp (-1 / 2) := by
        have hsq : Real.exp (1 / 2) ^ 2 < 4 := by
          rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
        have hlt2 : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
        calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
          _ ≤ (Real.exp (1 / 2))⁻¹ := (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr hlt2.le
          _ = Real.exp (-1 / 2) := by rw [← Real.exp_neg]; congr 1; ring
      have hmono : Real.exp (-1 / 2) ≤ Real.exp (-x / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    · have hα_gt : 2 * M₁ + 1 < α := (one_lt_div hdenom).mp hx1
      have hup := hp.upperTail_sub_meanInt_le_exp_of_lt h1 hα_gt
      have hlo := hp.lowerTail_sub_meanInt_le_exp_of_lt h1 hα_gt
      have hsum_up : Summable (fun k : ℤ ↦ if α ≤ (k : ℝ) - meanInt p then p k else 0) :=
        Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hp.nonneg k; exact le_rfl])
          (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp.nonneg k]) hp.summable
      have hsum_lo : Summable (fun k : ℤ ↦ if α ≤ meanInt p - (k : ℝ) then p k else 0) :=
        Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hp.nonneg k; exact le_rfl])
          (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp.nonneg k]) hp.summable
      have hsplit : ∑' k : ℤ, (if α ≤ |(k : ℝ) - meanInt p| then p k else 0) ≤
          (∑' k : ℤ, if α ≤ (k : ℝ) - meanInt p then p k else 0) +
            ∑' k : ℤ, if α ≤ meanInt p - (k : ℝ) then p k else 0 := by
        rw [← hsum_up.tsum_add hsum_lo]
        refine hsum_abs.tsum_le_tsum (fun k ↦ ?_) (hsum_up.add hsum_lo)
        rcases le_total 0 ((k : ℝ) - meanInt p) with h | h
        · rw [abs_of_nonneg h]
          split_ifs with h1' h2' <;> linarith [hp.nonneg k]
        · rw [abs_of_nonpos h, neg_sub]
          split_ifs with h1' h2' <;> linarith [hp.nonneg k]
      rw [← hexp_arg]
      linarith

/-- One-sided upper-tail version of the Marsiglietti–Pandey bound for all $\alpha \ge 0$. -/
theorem upperTail_sub_meanInt_le {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p)
    (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k)) {α : ℝ} (hα : 0 ≤ α) :
    ∑' k : ℤ, (if α ≤ (k : ℝ) - meanInt p then p k else 0) ≤
      2 * Real.exp (-α / (2 * (2 * absDevMeanInt p + 1))) := by
  have hsum_up : Summable (fun k : ℤ ↦ if α ≤ (k : ℝ) - meanInt p then p k else 0) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hp.nonneg k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp.nonneg k]) hp.summable
  have hsum_abs : Summable (fun k : ℤ ↦ if α ≤ |(k : ℝ) - meanInt p| then p k else 0) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hp.nonneg k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hp.nonneg k]) hp.summable
  have hle : ∑' k : ℤ, (if α ≤ (k : ℝ) - meanInt p then p k else 0) ≤
      ∑' k : ℤ, (if α ≤ |(k : ℝ) - meanInt p| then p k else 0) := by
    refine hsum_up.tsum_le_tsum (fun k ↦ ?_) hsum_abs
    split_ifs with h1' h2'
    · exact le_rfl
    · exact absurd (h1'.trans (le_abs_self _)) h2'
    · exact hp.nonneg k
    · exact le_rfl
  exact hle.trans (hp.tail_bound_abs_sub_meanInt h1 hα)

/-- One-sided lower-tail version of the Marsiglietti–Pandey bound for all $\alpha \ge 0$. -/
theorem lowerTail_sub_meanInt_le {p : ℤ → ℝ} (hp : IsDiscreteLogConcaveDist p)
    (h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k)) {α : ℝ} (hα : 0 ≤ α) :
    ∑' k : ℤ, (if α ≤ meanInt p - (k : ℝ) then p k else 0) ≤
      2 * Real.exp (-α / (2 * (2 * absDevMeanInt p + 1))) := by
  have h := upperTail_sub_meanInt_le hp.comp_neg (summable_abs_mul_comp_neg h1) hα
  rw [absDevMeanInt_comp_neg, meanInt_comp_neg, ← (Equiv.neg ℤ).tsum_eq] at h
  convert h using 1
  exact tsum_congr fun k ↦ by simp [sub_eq_add_neg, add_comm]

/-! ### 5. Finite-Support Corollaries via `zeroExtendFin` -/

private lemma tsum_zeroExtendFin_mul {n : ℕ} (a : Fin (n + 1) → ℝ) (g : ℤ → ℝ) :
    ∑' k : ℤ, g k * zeroExtendFin a k = ∑ i : Fin (n + 1), g (i : ℤ) * a i := by
  rw [tsum_eq_sum (s := (Finset.range (n + 1)).map ⟨Nat.cast, Nat.cast_injective⟩)]
  · rw [Finset.sum_map, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Function.Embedding.coeFn_mk]
      rw [zeroExtendFin_natCast a i.isLt]
  · intro z hz
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, not_exists,
      not_and] at hz
    by_cases hz0 : z < 0
    · rw [zeroExtendFin_of_neg a hz0, mul_zero]
    · have hzm : ((n + 1 : ℕ) : ℤ) ≤ z := by
        by_contra! hlt
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hz0)
        exact hz k (by omega) rfl
      rw [zeroExtendFin_of_le a hzm, mul_zero]

private lemma tsum_ite_zeroExtendFin {n : ℕ} (a : Fin (n + 1) → ℝ) (P : ℤ → Prop)
    [DecidablePred P] :
    ∑' k : ℤ, (if P k then zeroExtendFin a k else 0) =
      ∑ i : Fin (n + 1), (if P (i : ℤ) then a i else 0) := by
  have heq : (fun k : ℤ ↦ if P k then zeroExtendFin a k else 0) =
      fun k : ℤ ↦ (if P k then (1 : ℝ) else 0) * zeroExtendFin a k := by
    ext k; split_ifs <;> simp
  rw [heq, tsum_zeroExtendFin_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private lemma summable_abs_mul_zeroExtendFin {n : ℕ} (a : Fin (n + 1) → ℝ) :
    Summable (fun k : ℤ ↦ |(k : ℝ)| * zeroExtendFin a k) := by
  refine summable_of_ne_finset_zero (s := Finset.Ico 0 (n + 1 : ℤ)) fun z hz ↦ ?_
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hz
  rcases hz with hz | hz
  · rw [zeroExtendFin_of_neg a hz, mul_zero]
  · rw [zeroExtendFin_of_le a hz, mul_zero]

private lemma meanInt_zeroExtendFin {n : ℕ} (a : Fin (n + 1) → ℝ) :
    meanInt (zeroExtendFin a) = ∑ i : Fin (n + 1), (i : ℝ) * a i := by
  rw [meanInt_def, tsum_zeroExtendFin_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma absDevMeanInt_zeroExtendFin {n : ℕ} (a : Fin (n + 1) → ℝ) :
    absDevMeanInt (zeroExtendFin a) =
      ∑ i : Fin (n + 1), |(i : ℝ) - ∑ j : Fin (n + 1), (j : ℝ) * a j| * a i := by
  rw [absDevMeanInt_apply, tsum_zeroExtendFin_mul, meanInt_zeroExtendFin]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma varInt_zeroExtendFin {n : ℕ} (a : Fin (n + 1) → ℝ) :
    varInt (zeroExtendFin a) =
      ∑ i : Fin (n + 1), ((i : ℝ) - ∑ j : Fin (n + 1), (j : ℝ) * a j) ^ 2 * a i := by
  rw [varInt_def, tsum_zeroExtendFin_mul, meanInt_zeroExtendFin]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Finite-sum Marsiglietti–Pandey two-sided tail bound on `Fin (n + 1)` via `zeroExtendFin`. -/
theorem tail_bound_abs_sub_mean_fin {n : ℕ} {a : Fin (n + 1) → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hlc : IsLogConcaveFin a) (hnoz : HasNoInternalZerosFin a) (hsum : ∑ i, a i = 1)
    {α : ℝ} (hα : 0 ≤ α) :
    ∑ i : Fin (n + 1),
        (if α ≤ |(i : ℝ) - ∑ j : Fin (n + 1), (j : ℝ) * a j| then a i else 0) ≤
      2 * Real.exp (-α / (2 * (2 * ∑ i : Fin (n + 1),
        |(i : ℝ) - ∑ j : Fin (n + 1), (j : ℝ) * a j| * a i + 1))) := by
  have hp := isDiscreteLogConcaveDist_zeroExtendFin ha0 hlc hnoz hsum
  have hb := hp.tail_bound_abs_sub_meanInt (summable_abs_mul_zeroExtendFin a) hα
  rw [absDevMeanInt_zeroExtendFin] at hb
  have hlhs : ∑ i : Fin (n + 1),
        (if α ≤ |(i : ℝ) - ∑ j : Fin (n + 1), (j : ℝ) * a j| then a i else 0) =
      ∑' k : ℤ, (if α ≤ |(k : ℝ) - meanInt (zeroExtendFin a)| then zeroExtendFin a k else 0) := by
    rw [tsum_ite_zeroExtendFin]; simp only [Int.cast_natCast, meanInt_zeroExtendFin]
  exact hlhs ▸ hb

/-- Finite-sum one-sided upper-tail bound on `Fin (n + 1)` via `zeroExtendFin`. -/
theorem upperTail_sub_mean_fin_le {n : ℕ} {a : Fin (n + 1) → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hlc : IsLogConcaveFin a) (hnoz : HasNoInternalZerosFin a) (hsum : ∑ i, a i = 1)
    {α : ℝ} (hα : 0 ≤ α) :
    ∑ i : Fin (n + 1),
        (if α ≤ (i : ℝ) - ∑ j : Fin (n + 1), (j : ℝ) * a j then a i else 0) ≤
      2 * Real.exp (-α / (2 * (2 * ∑ i : Fin (n + 1),
        |(i : ℝ) - ∑ j : Fin (n + 1), (j : ℝ) * a j| * a i + 1))) := by
  have hp := isDiscreteLogConcaveDist_zeroExtendFin ha0 hlc hnoz hsum
  have hb := upperTail_sub_meanInt_le hp (summable_abs_mul_zeroExtendFin a) hα
  rw [absDevMeanInt_zeroExtendFin] at hb
  have hlhs : ∑ i : Fin (n + 1),
        (if α ≤ (i : ℝ) - ∑ j : Fin (n + 1), (j : ℝ) * a j then a i else 0) =
      ∑' k : ℤ, (if α ≤ (k : ℝ) - meanInt (zeroExtendFin a) then zeroExtendFin a k else 0) := by
    rw [tsum_ite_zeroExtendFin]; simp only [Int.cast_natCast, meanInt_zeroExtendFin]
  exact hlhs ▸ hb

/-- Finite-sum one-sided lower-tail bound on `Fin (n + 1)` via `zeroExtendFin`. -/
theorem lowerTail_sub_mean_fin_le {n : ℕ} {a : Fin (n + 1) → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hlc : IsLogConcaveFin a) (hnoz : HasNoInternalZerosFin a) (hsum : ∑ i, a i = 1)
    {α : ℝ} (hα : 0 ≤ α) :
    ∑ i : Fin (n + 1),
        (if α ≤ (∑ j : Fin (n + 1), (j : ℝ) * a j) - (i : ℝ) then a i else 0) ≤
      2 * Real.exp (-α / (2 * (2 * ∑ i : Fin (n + 1),
        |(i : ℝ) - ∑ j : Fin (n + 1), (j : ℝ) * a j| * a i + 1))) := by
  have hp := isDiscreteLogConcaveDist_zeroExtendFin ha0 hlc hnoz hsum
  have hb := lowerTail_sub_meanInt_le hp (summable_abs_mul_zeroExtendFin a) hα
  rw [absDevMeanInt_zeroExtendFin] at hb
  have hlhs : ∑ i : Fin (n + 1),
        (if α ≤ (∑ j : Fin (n + 1), (j : ℝ) * a j) - (i : ℝ) then a i else 0) =
      ∑' k : ℤ, (if α ≤ meanInt (zeroExtendFin a) - (k : ℝ) then zeroExtendFin a k else 0) := by
    rw [tsum_ite_zeroExtendFin]; simp only [Int.cast_natCast, meanInt_zeroExtendFin]
  exact hlhs ▸ hb

/-! ### 6. Variance Relaxation (Jensen / AM-GM) -/

/-- For any probability distribution $p$ on $\mathbb{Z}$ with finite second moment,
$\mathrm{absDevMeanInt}\, p \le \sqrt{\mathrm{varInt}\, p}$. -/
theorem absDevMeanInt_le_sqrt_varInt {p : ℤ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (htsum : ∑' k, p k = 1) (h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k)) :
    absDevMeanInt p ≤ Real.sqrt (varInt p) := by
  set σ := Real.sqrt (varInt p)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have h1 : Summable (fun k : ℤ ↦ |(k : ℝ)| * p k) := summable_abs_mul_of_sq hp0 h2
  have habs_sum : Summable (fun k : ℤ ↦ |(k : ℝ) - meanInt p| * p k) :=
    summable_abs_sub_meanInt_mul hp0 hsum h1
  have hvar_sum : Summable (fun k : ℤ ↦ ((k : ℝ) - meanInt p) ^ 2 * p k) := by
    have heq : (fun k : ℤ ↦ ((k : ℝ) - meanInt p) ^ 2 * p k) =
        fun k : ℤ ↦ (k : ℝ) ^ 2 * p k - 2 * meanInt p * ((k : ℝ) * p k) +
          meanInt p ^ 2 * p k := by ext k; ring
    rw [heq]
    exact (h2.sub ((summable_mul_of_abs hp0 h1).mul_left _)).add (hsum.mul_left _)
  rcases eq_or_lt_of_le hσ0 with hσz | hσ_pos
  · have hvar0 : varInt p = 0 := by
      have : σ ^ 2 = varInt p := Real.sq_sqrt (varInt_nonneg hp0)
      rw [← hσz] at this; linarith
    rw [varInt_def] at hvar0
    have hterm0 : ∀ k : ℤ, ((k : ℝ) - meanInt p) ^ 2 * p k = 0 := fun k ↦
      le_antisymm
        (hvar0 ▸ hvar_sum.le_tsum k fun j _ ↦ mul_nonneg (sq_nonneg _) (hp0 j))
        (mul_nonneg (sq_nonneg _) (hp0 k))
    have habs0 : ∀ k : ℤ, |(k : ℝ) - meanInt p| * p k = 0 := fun k ↦ by
      rcases mul_eq_zero.mp (hterm0 k) with hsq | hpz
      · rw [sq_eq_zero_iff.mp hsq, abs_zero, zero_mul]
      · rw [hpz, mul_zero]
    rw [absDevMeanInt_apply, tsum_congr habs0, tsum_zero, ← hσz]
  · have hpt : ∀ k : ℤ, 2 * σ * (|(k : ℝ) - meanInt p| * p k) ≤
        ((k : ℝ) - meanInt p) ^ 2 * p k + σ ^ 2 * p k := fun k ↦ by
      have hsq : 0 ≤ (|(k : ℝ) - meanInt p| - σ) ^ 2 := sq_nonneg _
      have habs_sq : |(k : ℝ) - meanInt p| ^ 2 = ((k : ℝ) - meanInt p) ^ 2 := sq_abs _
      nlinarith [hp0 k]
    have hts := (habs_sum.mul_left (2 * σ)).tsum_le_tsum hpt (hvar_sum.add (hsum.mul_left _))
    rw [tsum_mul_left, ← absDevMeanInt_apply, hvar_sum.tsum_add (hsum.mul_left _),
      ← varInt_def, tsum_mul_left, htsum, mul_one] at hts
    have hσ2 : σ ^ 2 = varInt p := Real.sq_sqrt (varInt_nonneg hp0)
    have hmul : 2 * σ * absDevMeanInt p ≤ 2 * σ * σ := by nlinarith
    exact le_of_mul_le_mul_left hmul (by positivity)

/-- Variance-based Marsiglietti–Pandey sub-exponential tail bound on $\mathbb{Z}$:
for any discrete log-concave distribution $p$ with $\sum_{k \in \mathbb{Z}} k^2 p_k < \infty$ and
any $\alpha \ge 0$,
$\sum_{k : |k - \mathrm{meanInt}\, p| \ge \alpha} p_k \le
2 \exp\!\bigl(-\alpha / (2(2\sqrt{\mathrm{varInt}\, p} + 1))\bigr)$. -/
theorem IsDiscreteLogConcaveDist.tail_bound_abs_sub_meanInt_sqrt_varInt {p : ℤ → ℝ}
    (hp : IsDiscreteLogConcaveDist p) (h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * p k))
    {α : ℝ} (hα : 0 ≤ α) :
    ∑' k : ℤ, (if α ≤ |(k : ℝ) - meanInt p| then p k else 0) ≤
      2 * Real.exp (-α / (2 * (2 * Real.sqrt (varInt p) + 1))) := by
  have h1 := summable_abs_mul_of_sq hp.nonneg h2
  have hbd := hp.tail_bound_abs_sub_meanInt h1 hα
  have hM₁ : absDevMeanInt p ≤ Real.sqrt (varInt p) :=
    absDevMeanInt_le_sqrt_varInt hp.nonneg hp.summable hp.tsum_eq_one h2
  have hM₁0 : 0 ≤ absDevMeanInt p := absDevMeanInt_nonneg hp.nonneg
  have hdiv : α / (2 * (2 * Real.sqrt (varInt p) + 1)) ≤
      α / (2 * (2 * absDevMeanInt p + 1)) :=
    div_le_div_of_nonneg_left hα (by linarith) (by linarith)
  have hexp : Real.exp (-α / (2 * (2 * absDevMeanInt p + 1))) ≤
      Real.exp (-α / (2 * (2 * Real.sqrt (varInt p) + 1))) := by
    rw [neg_div, neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg hdiv)
  linarith

/-- Finite-sum variance-based Marsiglietti–Pandey tail bound on `Fin (n + 1)` via
`zeroExtendFin`. -/
theorem tail_bound_abs_sub_mean_sqrt_var_fin {n : ℕ} {a : Fin (n + 1) → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hlc : IsLogConcaveFin a) (hnoz : HasNoInternalZerosFin a) (hsum : ∑ i, a i = 1)
    {α : ℝ} (hα : 0 ≤ α) :
    ∑ i : Fin (n + 1),
        (if α ≤ |(i : ℝ) - ∑ j : Fin (n + 1), (j : ℝ) * a j| then a i else 0) ≤
      2 * Real.exp (-α / (2 * (2 * Real.sqrt (∑ i : Fin (n + 1),
        ((i : ℝ) - ∑ j : Fin (n + 1), (j : ℝ) * a j) ^ 2 * a i) + 1))) := by
  have hp := isDiscreteLogConcaveDist_zeroExtendFin ha0 hlc hnoz hsum
  have h2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * zeroExtendFin a k) := by
    refine summable_of_ne_finset_zero (s := Finset.Ico 0 (n + 1 : ℤ)) fun z hz ↦ ?_
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hz
    rcases hz with hz | hz <;> simp [hz]
  have hb := hp.tail_bound_abs_sub_meanInt_sqrt_varInt h2 hα
  rw [varInt_zeroExtendFin] at hb
  have hlhs : ∑ i : Fin (n + 1),
        (if α ≤ |(i : ℝ) - ∑ j : Fin (n + 1), (j : ℝ) * a j| then a i else 0) =
      ∑' k : ℤ, (if α ≤ |(k : ℝ) - meanInt (zeroExtendFin a)| then zeroExtendFin a k else 0) := by
    rw [tsum_ite_zeroExtendFin]; simp only [Int.cast_natCast, meanInt_zeroExtendFin]
  exact hlhs ▸ hb

/-! ### 7. Concrete Nontrivial Distribution Witnesses -/

/-- The symmetric two-point distribution $(1/2, 1/2)$ on $\{0, 1\}$, zero-extended to
$\mathbb{Z}$, is a discrete log-concave distribution. -/
theorem isDiscreteLogConcaveDist_twoPointHalf :
    IsDiscreteLogConcaveDist (zeroExtendFin (![1 / 2, 1 / 2] : Fin 2 → ℝ)) := by
  refine isDiscreteLogConcaveDist_zeroExtendFin (fun i ↦ by fin_cases i <;> norm_num)
    (isLogConcaveFin_of_le_two le_rfl _)
    (hasNoInternalZerosFin_of_pos fun i ↦ by fin_cases i <;> norm_num) ?_
  simp [Fin.sum_univ_two]; norm_num

/-- Witness verifying the Marsiglietti–Pandey tail bound on the symmetric two-point distribution
$(1/2, 1/2)$ at $\alpha = 1/2$: `meanInt` is $1/2$, `absDevMeanInt` is $1/2$, `varInt` is $1/4$,
the tail at $\alpha = 1/2$ equals $1$, and $1 \le 2 \exp(-1/8)$. -/
theorem twoPointHalf_tail_bound_witness :
    let p := zeroExtendFin (![1 / 2, 1 / 2] : Fin 2 → ℝ)
    meanInt p = 1 / 2 ∧ absDevMeanInt p = 1 / 2 ∧ varInt p = 1 / 4 ∧
      (∑' k : ℤ, if (1 / 2 : ℝ) ≤ |(k : ℝ) - meanInt p| then p k else 0) = 1 ∧
      (1 : ℝ) ≤ 2 * Real.exp (-((1 / 2 : ℝ) / (2 * (2 * absDevMeanInt p + 1)))) := by
  dsimp only
  set p := zeroExtendFin (![1 / 2, 1 / 2] : Fin 2 → ℝ)
  have hmean : meanInt p = 1 / 2 := by
    rw [meanInt_zeroExtendFin]; simp [Fin.sum_univ_two]
  have habs : absDevMeanInt p = 1 / 2 := by
    rw [absDevMeanInt_zeroExtendFin]; simp [Fin.sum_univ_two]; norm_num
  have hvar : varInt p = 1 / 4 := by
    rw [varInt_zeroExtendFin]; simp [Fin.sum_univ_two]; norm_num
  have htail : (∑' k : ℤ, if (1 / 2 : ℝ) ≤ |(k : ℝ) - meanInt p| then p k else 0) = 1 := by
    rw [tsum_ite_zeroExtendFin, hmean]
    simp [Fin.sum_univ_two]; norm_num
  have hbd := isDiscreteLogConcaveDist_twoPointHalf.tail_bound_abs_sub_meanInt
    (summable_abs_mul_zeroExtendFin _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [htail, neg_div] at hbd
  exact ⟨hmean, habs, hvar, htail, hbd⟩

/-- The three-point binomial distribution $\mathrm{Bin}(2, 1/2)$ with masses $(1/4, 1/2, 1/4)$
on $\{0, 1, 2\}$, zero-extended to $\mathbb{Z}$, is a discrete log-concave distribution. -/
theorem isDiscreteLogConcaveDist_binomialTwoHalf :
    IsDiscreteLogConcaveDist (zeroExtendFin (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ)) := by
  refine isDiscreteLogConcaveDist_zeroExtendFin (fun i ↦ by fin_cases i <;> norm_num) ?_
    (hasNoInternalZerosFin_of_pos fun i ↦ by fin_cases i <;> norm_num) ?_
  · intro k hk
    obtain rfl : k = 0 := by omega
    norm_num
  · simp [Fin.sum_univ_three]; norm_num

/-- Witness verifying both the first-absolute-moment and variance Marsiglietti–Pandey tail
bounds on $\mathrm{Bin}(2, 1/2)$ at $\alpha = 1$: `meanInt` is $1$, `absDevMeanInt` is $1/2$,
`varInt` is $1/2$, the tail at $\alpha = 1$ equals $1/2$, and
$1/2 \le 2 \exp(-1/4) \le 2 \exp(-1/(2(2\sqrt{1/2} + 1)))$. -/
theorem binomialTwoHalf_tail_bound_witness :
    let q := zeroExtendFin (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ)
    meanInt q = 1 ∧ absDevMeanInt q = 1 / 2 ∧ varInt q = 1 / 2 ∧
      (∑' k : ℤ, if (1 : ℝ) ≤ |(k : ℝ) - meanInt q| then q k else 0) = 1 / 2 ∧
      (1 / 2 : ℝ) ≤ 2 * Real.exp (-((1 : ℝ) / (2 * (2 * absDevMeanInt q + 1)))) ∧
      (1 / 2 : ℝ) ≤ 2 * Real.exp (-((1 : ℝ) / (2 * (2 * Real.sqrt (varInt q) + 1)))) := by
  dsimp only
  set q := zeroExtendFin (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ)
  have hmean : meanInt q = 1 := by
    rw [meanInt_zeroExtendFin]; simp [Fin.sum_univ_three]; norm_num
  have habs : absDevMeanInt q = 1 / 2 := by
    rw [absDevMeanInt_zeroExtendFin]; simp [Fin.sum_univ_three]; norm_num
  have hvar : varInt q = 1 / 2 := by
    rw [varInt_zeroExtendFin]; simp [Fin.sum_univ_three]; norm_num
  have htail : (∑' k : ℤ, if (1 : ℝ) ≤ |(k : ℝ) - meanInt q| then q k else 0) = 1 / 2 := by
    rw [tsum_ite_zeroExtendFin, hmean]
    simp [Fin.sum_univ_three]; norm_num
  have hbd1 := isDiscreteLogConcaveDist_binomialTwoHalf.tail_bound_abs_sub_meanInt
    (summable_abs_mul_zeroExtendFin _) (by norm_num : (0 : ℝ) ≤ 1)
  have hbd2 := isDiscreteLogConcaveDist_binomialTwoHalf.tail_bound_abs_sub_meanInt_sqrt_varInt
    (summable_sq_mul_of_finite_support <| Set.Finite.subset (Set.finite_Ico 0 (3 : ℤ)) fun z hz ↦ by
      by_contra hmem
      have h0 : q z = 0 := by
        simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hmem
        rcases hmem with hz0 | hz3
        · exact zeroExtendFin_of_neg _ hz0
        · exact zeroExtendFin_of_le _ hz3
      exact hz h0)
    (by norm_num : (0 : ℝ) ≤ 1)
  rw [htail, neg_div] at hbd1 hbd2
  exact ⟨hmean, habs, hvar, htail, hbd1, hbd2⟩

end ProbabilityTheory
