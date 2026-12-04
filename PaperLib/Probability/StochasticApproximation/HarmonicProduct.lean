module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Harmonic Step-Size Integrating Factors and Diffusive Sum Asymptotics

This module develops integrating-factor products, power-law ratio bounds, and diffusive-regime
weighted-sum asymptotics for one-dimensional linear stochastic approximation recursions with
harmonic step sizes $\gamma_k = (k + 1)^{-1}$ under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.harmonicProd`, `ProbabilityTheory.harmonicLinearRec_eq`: the discrete
  integrating-factor product $\prod_{j = k_0}^{n - 1} (1 - \lambda / (j + 1))$ and exact variation
  of constants for harmonic linear recursions.
* `ProbabilityTheory.harmonicProdConst`, `ProbabilityTheory.harmonicProdConst_pos`,
  `ProbabilityTheory.tendsto_rpow_mul_harmonicProd`,
  `ProbabilityTheory.exists_abs_rpow_mul_harmonicProd_sub_le`,
  `ProbabilityTheory.exists_abs_harmonicProd_sub_div_rpow_le`,
  `ProbabilityTheory.exists_harmonicProd_le_div_rpow`,
  `ProbabilityTheory.exists_abs_harmonicProd_step_diff_le`: positive scaling limit
  $(n + 1)^\lambda \prod_{j = k_0}^{n - 1} (1 - \lambda / (j + 1)) \to c(\lambda, k_0) > 0$,
  quantitative $O((n + 1)^{-1})$ and power-ratio bounds, and single-step weight differences when
  $2|\lambda| \le k_0 + 1$.
* `ProbabilityTheory.integral_exp_neg_sub_one_eq`,
  `ProbabilityTheory.tendsto_harmonicProd_sum_of_one_lt_add`,
  `ProbabilityTheory.tendsto_diffusive_harmonicProd_sum`,
  `ProbabilityTheory.tendsto_diffusive_harmonicProd_l1_zero`: diffusive-regime
  ($\lambda_1 + \lambda_2 > 1$ and $\lambda_i > 1/2$) quadratic kernel limits and square-root
  remainder vanishing.
* `ProbabilityTheory.harmonicProd_one_one`, `ProbabilityTheory.harmonicProd_one_one_succ`,
  `ProbabilityTheory.harmonicProdConst_one_one`: closed-form unit-damping ($\lambda = 1$)
  witnesses.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Discrete harmonic product and linear recursion -/

/-- The discrete harmonic integrating-factor product
$\prod_{j = k_0}^{n - 1} (1 - \lambda / (j + 1))$. -/
noncomputable def harmonicProd (lam : ℝ) (k₀ n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico k₀ n, (1 - lam / ((j : ℝ) + 1))

/-- Explicit product formula for `ProbabilityTheory.harmonicProd`. -/
theorem harmonicProd_def (lam : ℝ) (k₀ n : ℕ) :
    harmonicProd lam k₀ n = ∏ j ∈ Finset.Ico k₀ n, (1 - lam / ((j : ℝ) + 1)) := by rfl

/-- On an empty interval `[k₀, k₀)`, the harmonic product equals `1`. -/
@[simp, grind =] theorem harmonicProd_self (lam : ℝ) (k₀ : ℕ) :
    harmonicProd lam k₀ k₀ = 1 := by simp [harmonicProd]

/-- Whenever `n ≤ k₀`, the harmonic product over `[k₀, n)` equals `1`. -/
theorem harmonicProd_of_le (lam : ℝ) {k₀ n : ℕ} (h : n ≤ k₀) :
    harmonicProd lam k₀ n = 1 := by simp [harmonicProd, Finset.Ico_eq_empty_of_le h]

/-- Right-endpoint step recurrence for `ProbabilityTheory.harmonicProd` when `k₀ ≤ n`. -/
theorem harmonicProd_succ_right (lam : ℝ) {k₀ n : ℕ} (h : k₀ ≤ n) :
    harmonicProd lam k₀ (n + 1) = harmonicProd lam k₀ n * (1 - lam / ((n : ℝ) + 1)) := by
  rw [harmonicProd, harmonicProd, Finset.prod_Ico_succ_top h]

/-- Multiplicative cocycle property of `ProbabilityTheory.harmonicProd` for `k₀ ≤ m ≤ n`. -/
theorem harmonicProd_mul (lam : ℝ) {k₀ m n : ℕ} (hkm : k₀ ≤ m) (hmn : m ≤ n) :
    harmonicProd lam k₀ m * harmonicProd lam m n = harmonicProd lam k₀ n := by
  rw [harmonicProd, harmonicProd, harmonicProd, Finset.prod_Ico_consecutive _ hkm hmn]

/-- Strict positivity of `ProbabilityTheory.harmonicProd` when `lam < j + 1` on `[k₀, n)`. -/
theorem harmonicProd_pos {lam : ℝ} {k₀ n : ℕ}
    (h : ∀ j ∈ Finset.Ico k₀ n, lam < (j : ℝ) + 1) : 0 < harmonicProd lam k₀ n :=
  Finset.prod_pos fun j hj ↦ sub_pos.mpr ((div_lt_one (by positivity)).mpr (h j hj))

private lemma harmonicProd_pos_of_le {lam : ℝ} {k₀ m : ℕ} (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1)
    (hkm : k₀ ≤ m) (n : ℕ) : 0 < harmonicProd lam m n :=
  harmonicProd_pos fun j hj ↦ by
    have : (k₀ : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hkm.trans (Finset.mem_Ico.mp hj).1) 1
    linarith [le_abs_self lam]

/-- Variation-of-constants formula for a one-dimensional harmonic linear recursion
`z (k + 1) = (1 - lam / (k + 1)) * z k + ζ k / (k + 1)` on `[k₀, n)`. -/
theorem harmonicLinearRec_eq {lam : ℝ} {z ζ : ℕ → ℝ} {k₀ n : ℕ} (hkn : k₀ ≤ n)
    (hrec : ∀ k ∈ Finset.Ico k₀ n,
      z (k + 1) = (1 - lam / ((k : ℝ) + 1)) * z k + ζ k / ((k : ℝ) + 1)) :
    z n = harmonicProd lam k₀ n * z k₀ +
      ∑ k ∈ Finset.Ico k₀ n, harmonicProd lam (k + 1) n * (ζ k / ((k : ℝ) + 1)) := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    have ih' := ih fun k hk ↦ hrec k (Finset.Ico_subset_Ico_right m.le_succ hk)
    rw [hrec m (Finset.mem_Ico.mpr ⟨hkm, m.lt_succ_self⟩), ih', mul_add, Finset.mul_sum,
      Finset.sum_Ico_succ_top hkm, harmonicProd_self, one_mul, harmonicProd_succ_right lam hkm]
    have hsum : ∑ k ∈ Finset.Ico k₀ m, (1 - lam / ((m : ℝ) + 1)) *
        (harmonicProd lam (k + 1) m * (ζ k / ((k : ℝ) + 1))) =
        ∑ k ∈ Finset.Ico k₀ m, harmonicProd lam (k + 1) (m + 1) * (ζ k / ((k : ℝ) + 1)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [harmonicProd_succ_right lam (Finset.mem_Ico.mp hk).2]; ring
    rw [hsum]; ring

/-! ### 2. Power-law asymptotics of the harmonic product -/

/-- Asymptotic scaling constant
$c(\lambda, k_0) = \lim_{n \to \infty} (n + 1)^\lambda \prod_{j = k_0}^{n - 1} (1 - \lambda/(j+1))$
associated with `ProbabilityTheory.harmonicProd`. -/
noncomputable def harmonicProdConst (lam : ℝ) (k₀ : ℕ) : ℝ :=
  limUnder atTop fun n : ℕ ↦ ((n : ℝ) + 1) ^ lam * harmonicProd lam k₀ n

/-- Definitional unfolding of `ProbabilityTheory.harmonicProdConst` as a filter limit. -/
theorem harmonicProdConst_def (lam : ℝ) (k₀ : ℕ) :
    harmonicProdConst lam k₀ =
      limUnder atTop fun n : ℕ ↦ ((n : ℝ) + 1) ^ lam * harmonicProd lam k₀ n := by rfl

private noncomputable def logDefect (lam : ℝ) (j : ℕ) : ℝ :=
  Real.log (1 - lam / ((j : ℝ) + 1)) + lam * (Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1))

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : -1 / 2 ≤ u) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h1u : 0 < 1 + u := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hinv
  have hlower : -(2 * u ^ 2) ≤ Real.log (1 + u) - u := by
    have heq : u + ((1 + u)⁻¹ - 1) = u ^ 2 / (1 + u) := by field_simp [h1u.ne']; ring
    have hb : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by rw [div_le_iff₀ h1u]; nlinarith [sq_nonneg u]
    linarith
  have hupper : Real.log (1 + u) - u ≤ 2 * u ^ 2 := by
    have h0 : Real.log (1 + u) - u ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1u]
    exact h0.trans (by positivity)
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma abs_logDefect_le {lam : ℝ} {k₀ j : ℕ} (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1)
    (hj : k₀ ≤ j) : |logDefect lam j| ≤ (2 * lam ^ 2 + 2 * |lam|) / ((j : ℝ) + 1) ^ 2 := by
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hj_ge : (k₀ : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hj 1
  have hu1 : -1 / 2 ≤ -lam / ((j : ℝ) + 1) := (le_div_iff₀ hj1).mpr (by linarith [le_abs_self lam])
  have hlog2 : Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1) =
      Real.log (1 + (1 : ℝ) / ((j : ℝ) + 1)) := by
    rw [← Real.log_div (by positivity) hj1.ne']; congr 1; field_simp [hj1.ne']; ring
  have hdec : logDefect lam j =
      (Real.log (1 + (-lam / ((j : ℝ) + 1))) - (-lam / ((j : ℝ) + 1))) +
        lam * (Real.log (1 + (1 : ℝ) / ((j : ℝ) + 1)) - (1 : ℝ) / ((j : ℝ) + 1)) := by
    dsimp [logDefect]
    rw [hlog2, show 1 - lam / ((j : ℝ) + 1) = 1 + (-lam / ((j : ℝ) + 1)) by ring]
    ring
  rw [hdec]
  have h1 := abs_log_one_add_sub_le hu1
  have h2 := abs_log_one_add_sub_le (show -1 / 2 ≤ (1 : ℝ) / ((j : ℝ) + 1) by
    linarith [show (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) by positivity])
  calc
    |_ + _| ≤ |_| + |lam| * |_| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ 2 * (-lam / ((j : ℝ) + 1)) ^ 2 + |lam| * (2 * ((1 : ℝ) / ((j : ℝ) + 1)) ^ 2) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg lam))
    _ = (2 * lam ^ 2 + 2 * |lam|) / ((j : ℝ) + 1) ^ 2 := by field_simp [hj1.ne']

private lemma sum_Ico_inv_sq_le (m n : ℕ) :
    ∑ j ∈ Finset.Ico m n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 / ((m : ℝ) + 1) := by
  rcases le_or_gt n m with hnm | hmn
  · rw [Finset.Ico_eq_empty_of_le hnm, Finset.sum_empty]; positivity
  · have htel : ∑ j ∈ Finset.Ico m n, ((1 : ℝ) / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) =
        1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
      simpa [neg_sub, Finset.sum_neg_distrib, Nat.cast_add, add_assoc, one_add_one_eq_two] using
        congrArg Neg.neg (Finset.sum_Ico_sub (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) hmn.le)
    calc
      ∑ j ∈ Finset.Ico m n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2
        ≤ ∑ j ∈ Finset.Ico m n, 2 * ((1 : ℝ) / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hj1 : 0 < (j : ℝ) + 1 := by positivity
            have hj2 : 0 < (j : ℝ) + 2 := by positivity
            rw [show (1 : ℝ) / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) =
                1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) by field_simp [hj1.ne', hj2.ne']; ring,
              mul_one_div, div_le_div_iff₀ (pow_pos hj1 2) (mul_pos hj1 hj2)]; nlinarith
      _ = 2 / ((m : ℝ) + 1) - 2 / ((n : ℝ) + 1) := by rw [← Finset.mul_sum, htel]; ring
      _ ≤ 2 / ((m : ℝ) + 1) := sub_le_self _ (by positivity)

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| * |x| := by
  rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx)), abs_of_nonpos hx]
    nlinarith [Real.add_one_le_exp x, Real.one_le_exp (neg_nonneg.mpr hx)]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)), abs_of_nonneg hx]
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 - x ≤ Real.exp (-x) by linarith [Real.add_one_le_exp (-x)]) (Real.exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_sub, mul_one] at hmul; linarith

private lemma harmonicProd_eq_rpow_mul_exp_sum {lam : ℝ} {k₀ m n : ℕ}
    (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1) (hkm : k₀ ≤ m) (hmn : m ≤ n) :
    harmonicProd lam m n =
      (((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam * Real.exp (∑ j ∈ Finset.Ico m n, logDefect lam j) := by
  have hfac : ∀ j ∈ Finset.Ico m n, 0 < 1 - lam / ((j : ℝ) + 1) := fun j hj ↦ by
    have : (k₀ : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hkm.trans (Finset.mem_Ico.mp hj).1) 1
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [le_abs_self lam]))
  have hpos : 0 < harmonicProd lam m n := Finset.prod_pos hfac
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have htel : ∑ j ∈ Finset.Ico m n, (Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1)) =
      Real.log ((n : ℝ) + 1) - Real.log ((m : ℝ) + 1) := by
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using
      Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) hmn
  have hlog : Real.log (harmonicProd lam m n) =
      lam * Real.log (((m : ℝ) + 1) / ((n : ℝ) + 1)) + ∑ j ∈ Finset.Ico m n, logDefect lam j := by
    rw [harmonicProd, Real.log_prod fun j hj ↦ (hfac j hj).ne']
    dsimp [logDefect]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel,
      Real.log_div hm1.ne' hn1.ne']; ring
  rw [← Real.exp_log hpos, hlog, Real.exp_add, Real.rpow_def_of_pos (div_pos hm1 hn1)]; ring_nf

private lemma sum_range_add_eq_sum_Ico (f : ℕ → ℝ) (m d : ℕ) :
    ∑ i ∈ Finset.range d, f (i + m) = ∑ j ∈ Finset.Ico m (d + m), f j := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.add_comm]

private lemma summable_logDefect_shift {lam : ℝ} {k₀ : ℕ} (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1) :
    Summable fun d : ℕ ↦ logDefect lam (d + k₀) := by
  have hsq : Summable fun d : ℕ ↦ (1 : ℝ) / (((d + k₀ : ℕ) : ℝ) + 1) ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ by positivity) fun N ↦
      (sum_range_add_eq_sum_Ico (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1) ^ 2) k₀ N).trans_le
        (sum_Ico_inv_sq_le k₀ (N + k₀))
  refine Summable.of_norm_bounded (hsq.mul_left (2 * lam ^ 2 + 2 * |lam|)) fun d ↦ ?_
  rw [Real.norm_eq_abs, mul_one_div]; exact abs_logDefect_le hlam (Nat.le_add_left k₀ d)

private lemma sum_norm_logDefect_Ico_le {lam : ℝ} {k₀ m n : ℕ}
    (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1) (hkm : k₀ ≤ m) :
    ∑ j ∈ Finset.Ico m n, |logDefect lam j| ≤ 2 * (2 * lam ^ 2 + 2 * |lam|) / ((m : ℝ) + 1) := by
  calc
    ∑ j ∈ Finset.Ico m n, |logDefect lam j|
      ≤ (2 * lam ^ 2 + 2 * |lam|) * ∑ j ∈ Finset.Ico m n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj ↦ by
          rw [mul_one_div]; exact abs_logDefect_le hlam (hkm.trans (Finset.mem_Ico.mp hj).1)
    _ ≤ (2 * lam ^ 2 + 2 * |lam|) * (2 / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le m n) (by positivity)
    _ = 2 * (2 * lam ^ 2 + 2 * |lam|) / ((m : ℝ) + 1) := by ring

private lemma tendsto_rpow_mul_harmonicProd_exp {lam : ℝ} {k₀ : ℕ}
    (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ lam * harmonicProd lam k₀ n) atTop
      (𝓝 (((k₀ : ℝ) + 1) ^ lam * Real.exp (∑' d : ℕ, logDefect lam (d + k₀)))) := by
  have hexp := ((Real.continuous_exp.tendsto _).comp
    (summable_logDefect_shift hlam).hasSum.tendsto_sum_nat).const_mul (((k₀ : ℝ) + 1) ^ lam)
  refine (tendsto_add_atTop_iff_nat k₀).mp (hexp.congr fun d ↦ ?_)
  have hkd : 0 < ((d + k₀ : ℕ) : ℝ) + 1 := by positivity
  dsimp only [Function.comp_def]
  rw [sum_range_add_eq_sum_Ico,
    harmonicProd_eq_rpow_mul_exp_sum hlam le_rfl (Nat.le_add_left k₀ d),
    Real.div_rpow (by positivity) hkd.le, ← mul_assoc,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hkd lam).ne']

/-- When `2 * |lam| ≤ k₀ + 1`, the asymptotic constant `harmonicProdConst lam k₀` is strictly
positive. -/
theorem harmonicProdConst_pos {lam : ℝ} {k₀ : ℕ} (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1) :
    0 < harmonicProdConst lam k₀ := by
  rw [harmonicProdConst, (tendsto_rpow_mul_harmonicProd_exp hlam).limUnder_eq]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) lam) (Real.exp_pos _)

/-- When `2 * |lam| ≤ k₀ + 1`, `(n + 1) ^ lam * harmonicProd lam k₀ n` converges to
`harmonicProdConst lam k₀` as `n → ∞`. -/
theorem tendsto_rpow_mul_harmonicProd {lam : ℝ} {k₀ : ℕ} (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ lam * harmonicProd lam k₀ n) atTop
      (𝓝 (harmonicProdConst lam k₀)) := by
  have ht := tendsto_rpow_mul_harmonicProd_exp hlam
  rwa [harmonicProdConst, ht.limUnder_eq]

/-- Quantitative `O((n + 1)⁻¹)` convergence rate of `(n + 1) ^ lam * harmonicProd lam k₀ n` to
`harmonicProdConst lam k₀` when `2 * |lam| ≤ k₀ + 1`. -/
theorem exists_abs_rpow_mul_harmonicProd_sub_le {lam : ℝ} {k₀ : ℕ}
    (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1) :
    ∃ C > 0, ∀ n ≥ k₀,
      |((n : ℝ) + 1) ^ lam * harmonicProd lam k₀ n - harmonicProdConst lam k₀| ≤
        C / ((n : ℝ) + 1) := by
  set K : ℝ := 2 * (2 * lam ^ 2 + 2 * |lam|)
  set c : ℝ := harmonicProdConst lam k₀
  have hc : 0 < c := harmonicProdConst_pos hlam
  refine ⟨c * Real.exp K * K + 1, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm k₀ m]
  have hsum_s := summable_logDefect_shift hlam
  have htail_s : Summable fun d : ℕ ↦ logDefect lam (d + m + k₀) :=
    (summable_nat_add_iff m).mpr hsum_s
  set R : ℝ := ∑' d : ℕ, logDefect lam (d + m + k₀)
  have hR : |R| ≤ K / (((m + k₀ : ℕ) : ℝ) + 1) :=
    (norm_tsum_le_tsum_norm htail_s.norm).trans (htail_s.norm.tsum_le_of_sum_range_le fun N ↦ by
      have heq : ∑ d ∈ Finset.range N, ‖logDefect lam (d + m + k₀)‖ =
          ∑ j ∈ Finset.Ico (m + k₀) (N + (m + k₀)), |logDefect lam j| := by
        simpa [Real.norm_eq_abs, Nat.add_assoc] using
          sum_range_add_eq_sum_Ico (fun j ↦ |logDefect lam j|) (m + k₀) N
      rw [heq]; exact sum_norm_logDefect_Ico_le hlam (Nat.le_add_left k₀ m))
  have hmk_nn : (0 : ℝ) ≤ ((m + k₀ : ℕ) : ℝ) := Nat.cast_nonneg (m + k₀)
  have hR_K : |R| ≤ K := hR.trans (div_le_self (by positivity) (by linarith))
  have hkm : 0 < ((m + k₀ : ℕ) : ℝ) + 1 := by positivity
  have hprod : (((m + k₀ : ℕ) : ℝ) + 1) ^ lam * harmonicProd lam k₀ (m + k₀) =
      c * Real.exp (-R) := by
    rw [harmonicProd_eq_rpow_mul_exp_sum hlam le_rfl (Nat.le_add_left k₀ m),
      Real.div_rpow (by positivity) hkm.le, ← mul_assoc,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hkm lam).ne', ← sum_range_add_eq_sum_Ico]
    dsimp [c]; rw [harmonicProdConst, (tendsto_rpow_mul_harmonicProd_exp hlam).limUnder_eq,
      (hsum_s.sum_add_tsum_nat_add m).symm, Real.exp_add, mul_assoc, mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one]
  rw [hprod, show c * Real.exp (-R) - c = c * (Real.exp (-R) - 1) by ring, abs_mul, abs_of_pos hc]
  have h1 : |Real.exp (-R) - 1| ≤ Real.exp K * (K / (((m + k₀ : ℕ) : ℝ) + 1)) := by
    refine (abs_exp_sub_one_le (-R)).trans ?_; rw [abs_neg]
    exact mul_le_mul (Real.exp_le_exp.mpr hR_K) hR (abs_nonneg R) (Real.exp_pos K).le
  calc
    c * |Real.exp (-R) - 1| ≤ (c * Real.exp K * K) / (((m + k₀ : ℕ) : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_left h1 hc.le; linarith [show c * (Real.exp K *
        (K / (((m + k₀ : ℕ) : ℝ) + 1))) = (c * Real.exp K * K) / (((m + k₀ : ℕ) : ℝ) + 1) by ring]
    _ ≤ (c * Real.exp K * K + 1) / (((m + k₀ : ℕ) : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith) hkm.le

/-- Quantitative power-law approximation of `harmonicProd lam (k + 1) n` by
`((k + 2) / (n + 1)) ^ lam` with relative error `O((k + 1)⁻¹)` for `k₀ ≤ k < n`. -/
theorem exists_abs_harmonicProd_sub_div_rpow_le {lam : ℝ} {k₀ : ℕ}
    (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1) :
    ∃ C > 0, ∀ k ≥ k₀, ∀ n > k,
      |harmonicProd lam (k + 1) n - (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam| ≤
        C * (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam / ((k : ℝ) + 1) := by
  set K : ℝ := 2 * (2 * lam ^ 2 + 2 * |lam|)
  refine ⟨Real.exp K * K + 1, by positivity, fun k hk n hnk ↦ ?_⟩
  have hid := harmonicProd_eq_rpow_mul_exp_sum hlam (hk.trans k.le_succ) hnk
  have hk2 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
  rw [hk2] at hid
  set S : ℝ := ∑ j ∈ Finset.Ico (k + 1) n, logDefect lam j
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hS : |S| ≤ K / ((k : ℝ) + 1) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((sum_norm_logDefect_Ico_le hlam (hk.trans k.le_succ)).trans
        (by rw [hk2]; exact div_le_div_of_nonneg_left (by positivity) hk1 (by linarith)))
  have hS_K : |S| ≤ K := hS.trans (div_le_self (by positivity) (by linarith))
  have hr : 0 < (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam := Real.rpow_pos_of_pos (by positivity) lam
  rw [hid, show _ * Real.exp S - _ = _ * (Real.exp S - 1) by ring, abs_mul, abs_of_pos hr]
  have h1 : |Real.exp S - 1| ≤ Real.exp K * (K / ((k : ℝ) + 1)) :=
    (abs_exp_sub_one_le S).trans
      (mul_le_mul (Real.exp_le_exp.mpr hS_K) hS (abs_nonneg S) (Real.exp_pos K).le)
  calc
    (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam * |Real.exp S - 1|
      ≤ (Real.exp K * K) * (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam / ((k : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left h1 hr.le
        linarith [show (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam * (Real.exp K * (K / ((k : ℝ) + 1))) =
          (Real.exp K * K) * (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam / ((k : ℝ) + 1) by ring]
    _ ≤ (Real.exp K * K + 1) * (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr.le) hk1.le

private lemma rpow_succ_div_le (lam : ℝ) (k n : ℕ) :
    (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam ≤
      (2 : ℝ) ^ |lam| * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam := by
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hsplit : (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam =
      (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ lam * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp [hk1.ne', hn1.ne']
  rw [hsplit]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) lam)
  rcases le_or_gt 0 lam with h0 | h0
  · rw [abs_of_nonneg h0]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hk1).mpr (by linarith)) h0
  · exact (Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hk1).mpr (by linarith)) h0.le).trans
      (Real.one_le_rpow one_le_two (abs_nonneg lam))

/-- Uniform power-ratio upper bound `harmonicProd lam (k + 1) n ≤ C₀ * ((k + 1) / (n + 1)) ^ lam`
for all `k₀ ≤ k ≤ n` when `2 * |lam| ≤ k₀ + 1`. -/
theorem exists_harmonicProd_le_div_rpow {lam : ℝ} {k₀ : ℕ} (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1) :
    ∃ C₀ > 0, ∀ k ≥ k₀, ∀ n ≥ k,
      harmonicProd lam (k + 1) n ≤ C₀ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam := by
  obtain ⟨C, hC, hb⟩ := exists_abs_harmonicProd_sub_div_rpow_le hlam
  refine ⟨(1 + C) * (2 : ℝ) ^ |lam|, by positivity, fun k hk n hkn ↦ ?_⟩
  rcases hkn.eq_or_lt with rfl | hnk
  · rw [harmonicProd_of_le lam k.le_succ, div_self (by positivity), Real.one_rpow, mul_one]
    nlinarith [Real.one_le_rpow one_le_two (abs_nonneg lam)]
  · have h1 : harmonicProd lam (k + 1) n ≤ (1 + C) * (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hc := div_le_self hC.le (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
      have hm := mul_le_mul_of_nonneg_right hc
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 2) / ((n : ℝ) + 1)) lam)
      linarith [(le_abs_self _).trans (hb k hk n hnk),
        show C * (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam / ((k : ℝ) + 1) =
          (C / ((k : ℝ) + 1)) * (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam by ring]
    exact h1.trans ((mul_le_mul_of_nonneg_left (rpow_succ_div_le lam k n) (by positivity)).trans_eq
      (by ring))

/-- Single-step difference bound for harmonic-product weights: when `2 * |lam| ≤ k₀ + 1`,
`|harmonicProd lam (k + 1) n / (k + 1) - harmonicProd lam (k + 2) n / (k + 2)|` is bounded by
`M * ((k + 1) / (n + 1)) ^ lam / (k + 1) ^ 2` for `k ≥ k₀` and `n > k + 1`. -/
theorem exists_abs_harmonicProd_step_diff_le {lam : ℝ} {k₀ : ℕ}
    (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1) :
    ∃ M > 0, ∀ k ≥ k₀, ∀ n > k + 1,
      |harmonicProd lam (k + 1) n / ((k : ℝ) + 1) -
        harmonicProd lam (k + 2) n / ((k : ℝ) + 2)| ≤
        M * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam / ((k : ℝ) + 1) ^ 2 := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_harmonicProd_le_div_rpow hlam
  refine ⟨C₀ * (2 : ℝ) ^ |lam| * (|lam| + 1), by positivity, fun k hk n hkn ↦ ?_⟩
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hk2 : 0 < (k : ℝ) + 2 := by positivity
  have hstep : harmonicProd lam (k + 1) n =
      (1 - lam / ((k : ℝ) + 2)) * harmonicProd lam (k + 2) n := by
    have hcoc := harmonicProd_mul lam (k + 1).le_succ hkn
    rw [harmonicProd_succ_right lam le_rfl, harmonicProd_self, one_mul] at hcoc
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hcoc.symm
  have hPbound : harmonicProd lam (k + 2) n ≤
      C₀ * (2 : ℝ) ^ |lam| * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam := by
    have hb := hbound (k + 1) (hk.trans k.le_succ) n hkn.le
    rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring] at hb
    exact hb.trans
      ((mul_le_mul_of_nonneg_left (rpow_succ_div_le lam k n) hC₀.le).trans_eq (by ring))
  rw [hstep, show (1 - lam / ((k : ℝ) + 2)) * harmonicProd lam (k + 2) n / ((k : ℝ) + 1) -
      harmonicProd lam (k + 2) n / ((k : ℝ) + 2) =
      harmonicProd lam (k + 2) n * ((1 - lam) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) by
      field_simp [hk1.ne', hk2.ne']; ring,
    abs_mul, abs_of_pos (harmonicProd_pos_of_le hlam (hk.trans (by omega)) n),
    abs_div, abs_of_pos (mul_pos hk1 hk2)]
  have h1lam : |1 - lam| ≤ |lam| + 1 := by
    have := abs_sub (1 : ℝ) lam; rw [abs_one] at this; linarith
  exact (mul_le_mul hPbound (div_le_div₀ (by positivity) h1lam (pow_pos hk1 2) (by nlinarith))
    (by positivity) (by positivity)).trans_eq (by ring)

/-! ### 3. Diffusive-regime sum and integral limits -/

/-- Exact improper exponential integral $\int_0^\infty e^{-(a - 1) u}\,du = (a - 1)^{-1}$ for
`1 < a`. -/
theorem integral_exp_neg_sub_one_eq {a : ℝ} (ha : 1 < a) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(a - 1) * u) = 1 / (a - 1) := by
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  let g : ℝ → ℝ := fun u ↦ -(1 / (a - 1)) * Real.exp (-(a - 1) * u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-(a - 1) * u)) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(a - 1) * t) (-(a - 1)) u := by
      simpa using (hasDerivAt_id u).const_mul (-(a - 1))
    convert (hlin.exp.const_mul (-(1 / (a - 1)))) using 1; field_simp [ha1.ne']
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos ha1) tendsto_id)).const_mul (-(1 / (a - 1)))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun _ _ ↦ (Real.exp_pos _).le) hlim]
  simp [g]

private lemma tendsto_sum_div_rpow_of_tendsto {r L : ℝ} (hr : 0 < r) {u : ℕ → ℝ}
    (hu : Tendsto (fun n : ℕ ↦ u n / ((n : ℝ) + 1) ^ (r - 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, u k) / ((n : ℝ) + 1) ^ r) atTop (𝓝 (L / r)) := by
  have htop1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hb_mono : StrictMono (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r) := fun m n hmn ↦
    Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1) hr
  have hs_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp htop1,
      Filter.Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity)⟩
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := r) (Or.inl (by norm_num))
  have hslope : Tendsto
      (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) + 1) ^ r - ((n : ℝ) + 1) ^ r) / ((n : ℝ) + 1) ^ (r - 1))
      atTop (𝓝 r) :=
    (hderiv.tendsto_slope_zero_right.comp hs_tendsto).congr fun n ↦ by
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      have hsp : ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)⁻¹) := by
        push_cast; rw [mul_add, mul_one, mul_inv_cancel₀ hn1.ne']
      simp only [Function.comp_def, zero_add, add_zero, Real.one_rpow, smul_eq_mul, inv_inv]
      rw [hsp, Real.mul_rpow hn1.le (by positivity), ← mul_sub_one, Real.rpow_sub_one hn1.ne',
        div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hn1 r).ne',
        mul_comm]
  have hquot : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) + 1) ^ r - ((n : ℝ) + 1) ^ r)⁻¹ •
      ((∑ k ∈ Finset.range (n + 1), u k) - ∑ k ∈ Finset.range n, u k)) atTop (𝓝 (L / r)) :=
    (hu.div hslope hr.ne').congr fun n ↦ by
      have hpos : 0 < ((n : ℝ) + 1) ^ (r - 1) := Real.rpow_pos_of_pos (by positivity) _
      dsimp only [Pi.div_apply]
      rw [Finset.sum_range_succ, add_sub_cancel_left, smul_eq_mul, inv_mul_eq_div,
        div_div_div_cancel_right₀ hpos.ne']
  exact (Filter.tendsto_stolz_cesaro_atTop (b := fun n : ℕ ↦ ((n : ℝ) + 1) ^ r)
    (a := fun n : ℕ ↦ ∑ k ∈ Finset.range n, u k) hb_mono ((tendsto_rpow_atTop hr).comp htop1)
    hquot).congr fun _ ↦ by rw [smul_eq_mul, inv_mul_eq_div]

private lemma tendsto_nat_div_succ : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  exact h1.congr fun n ↦ by
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    rw [sub_eq_iff_eq_add]; field_simp [hn1.ne']

private lemma tendsto_rpow_weighted_Ico_sum {p L : ℝ} (hp : 1 < p) (k₀ : ℕ) {w : ℕ → ℝ}
    (hw : Tendsto w atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
        ((((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ p / ((k : ℝ) + 1) ^ 2) * w k)
      atTop (𝓝 (L / (p - 1))) := by
  have hrat : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ p) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
    have hc : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) ^ p) atTop (𝓝 ((1 : ℝ) ^ p)) :=
      (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp h1
    rw [Real.one_rpow] at hc
    exact hc.congr fun n ↦ by
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      congr 1; field_simp [hn1.ne']; ring
  let u : ℕ → ℝ := fun k ↦ if k₀ ≤ k then (((k : ℝ) + 2) ^ p / ((k : ℝ) + 1) ^ 2) * w k else 0
  have hu : Tendsto (fun n : ℕ ↦ u n / ((n : ℝ) + 1) ^ (p - 1 - 1)) atTop (𝓝 L) := by
    have hprod : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ p * w n) atTop (𝓝 L) := by
      simpa [one_mul] using hrat.mul hw
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with n hn
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    simp only [u, hn, ↓reduceIte, Real.div_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2) hn1.le,
      show p - 1 - 1 = p - 2 by ring, Real.rpow_sub hn1, Real.rpow_two]
    field_simp [hn1.ne', (Real.rpow_pos_of_pos hn1 p).ne']
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) *
      ((∑ k ∈ Finset.range n, u k) / ((n : ℝ) + 1) ^ (p - 1))) atTop (𝓝 (L / (p - 1))) := by
    simpa [one_mul] using
      tendsto_nat_div_succ.mul (tendsto_sum_div_rpow_of_tendsto (sub_pos.mpr hp) hu)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k₀] with n hn
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hsum : ∑ k ∈ Finset.range n, u k =
      ∑ k ∈ Finset.Ico k₀ n, (((k : ℝ) + 2) ^ p / ((k : ℝ) + 1) ^ 2) * w k := by
    rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_eq_zero fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) (not_lt.mpr h), zero_add]
    exact Finset.sum_congr rfl fun k hk ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hk).1 h
  rw [hsum, show ((n : ℝ) / ((n : ℝ) + 1)) *
      ((∑ k ∈ Finset.Ico k₀ n, (((k : ℝ) + 2) ^ p / ((k : ℝ) + 1) ^ 2) * w k) /
        ((n : ℝ) + 1) ^ (p - 1)) =
      (n : ℝ) * (((n : ℝ) + 1) ^ (-p) *
        ∑ k ∈ Finset.Ico k₀ n, (((k : ℝ) + 2) ^ p / ((k : ℝ) + 1) ^ 2) * w k) by
      rw [Real.rpow_sub_one hn1.ne', Real.rpow_neg hn1.le]
      field_simp [hn1.ne', (Real.rpow_pos_of_pos hn1 p).ne'], Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2) hn1.le, Real.rpow_neg hn1.le]
  field_simp [(Real.rpow_pos_of_pos hn1 p).ne']

private lemma exists_abs_harmonicProd_mul_sub_rpow {lam₁ lam₂ : ℝ} {k₀ : ℕ}
    (hk₁ : 2 * |lam₁| ≤ (k₀ : ℝ) + 1) (hk₂ : 2 * |lam₂| ≤ (k₀ : ℝ) + 1) :
    ∃ K > 0, ∀ k ≥ k₀, ∀ n > k,
      |harmonicProd lam₁ (k + 1) n * harmonicProd lam₂ (k + 1) n -
        (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ (lam₁ + lam₂)| ≤
        K * (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ (lam₁ + lam₂) / ((k : ℝ) + 1) := by
  obtain ⟨C₁, _, hb₁⟩ := exists_abs_harmonicProd_sub_div_rpow_le hk₁
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_abs_harmonicProd_sub_div_rpow_le hk₂
  refine ⟨C₁ * (1 + C₂) + C₂, by positivity, fun k hkk₀ n hkn ↦ ?_⟩
  set P₁ := harmonicProd lam₁ (k + 1) n; set P₂ := harmonicProd lam₂ (k + 1) n
  set A₁ := (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam₁
  set A₂ := (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam₂
  have hP₂ : |P₂| ≤ (1 + C₂) * A₂ := by
    rw [abs_of_pos (harmonicProd_pos_of_le hk₂ (hkk₀.trans k.le_succ) n)]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hm := mul_le_mul_of_nonneg_right
      (div_le_self hC₂.le (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)) (by positivity : 0 ≤ A₂)
    linarith [(le_abs_self _).trans (hb₂ k hkk₀ n hkn),
      show C₂ * A₂ / ((k : ℝ) + 1) = (C₂ / ((k : ℝ) + 1)) * A₂ by ring]
  rw [Real.rpow_add (by positivity) lam₁ lam₂]
  change |P₁ * P₂ - A₁ * A₂| ≤ (C₁ * (1 + C₂) + C₂) * (A₁ * A₂) / ((k : ℝ) + 1)
  calc
    |P₁ * P₂ - A₁ * A₂| = |(P₁ - A₁) * P₂ + A₁ * (P₂ - A₂)| := by ring_nf
    _ ≤ |P₁ - A₁| * |P₂| + A₁ * |P₂ - A₂| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < A₁)])
    _ ≤ (C₁ * A₁ / ((k : ℝ) + 1)) * ((1 + C₂) * A₂) + A₁ * (C₂ * A₂ / ((k : ℝ) + 1)) :=
        add_le_add (mul_le_mul (hb₁ k hkk₀ n hkn) hP₂ (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (hb₂ k hkk₀ n hkn) (by positivity))
    _ = (C₁ * (1 + C₂) + C₂) * (A₁ * A₂) / ((k : ℝ) + 1) := by ring

/-- **Bilinear harmonic sum limit for `1 < lam₁ + lam₂`.** Whenever `1 < lam₁ + lam₂`,
`2 * |lam₁| ≤ k₀ + 1`, `2 * |lam₂| ≤ k₀ + 1`, and `v n → γ`, the `n`-scaled bilinear
harmonic-product sum converges to `γ / (lam₁ + lam₂ - 1)`. -/
theorem tendsto_harmonicProd_sum_of_one_lt_add {lam₁ lam₂ γ : ℝ} {k₀ : ℕ} {v : ℕ → ℝ}
    (hp : 1 < lam₁ + lam₂) (hk₁ : 2 * |lam₁| ≤ (k₀ : ℝ) + 1) (hk₂ : 2 * |lam₂| ≤ (k₀ : ℝ) + 1)
    (hv : Tendsto v atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
        (harmonicProd lam₁ (k + 1) n / ((k : ℝ) + 1)) *
          (harmonicProd lam₂ (k + 1) n / ((k : ℝ) + 1)) * v k)
      atTop (𝓝 (γ / (lam₁ + lam₂ - 1))) := by
  obtain ⟨K, _, hK⟩ := exists_abs_harmonicProd_mul_sub_rpow hk₁ hk₂
  have hv_div : Tendsto (fun k : ℕ ↦ |v k| / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hv.abs.mul (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have hB : Tendsto (fun n : ℕ ↦ K * ((n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
      ((((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ (lam₁ + lam₂) / ((k : ℝ) + 1) ^ 2) *
        (|v k| / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_weighted_Ico_sum hp k₀ hv_div).const_mul K
  have hdiff : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * ∑ k ∈ Finset.Ico k₀ n, (harmonicProd lam₁ (k + 1) n / ((k : ℝ) + 1)) *
        (harmonicProd lam₂ (k + 1) n / ((k : ℝ) + 1)) * v k) -
      ((n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
        ((((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ (lam₁ + lam₂) / ((k : ℝ) + 1) ^ 2) * v k))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hB
    rw [Real.norm_eq_abs, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg n)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hkk₀, hkn⟩ := Finset.mem_Ico.mp hk
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    rw [show (harmonicProd lam₁ (k + 1) n / ((k : ℝ) + 1)) *
        (harmonicProd lam₂ (k + 1) n / ((k : ℝ) + 1)) * v k -
        ((((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ (lam₁ + lam₂) / ((k : ℝ) + 1) ^ 2) * v k =
        ((harmonicProd lam₁ (k + 1) n * harmonicProd lam₂ (k + 1) n -
          (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ (lam₁ + lam₂)) / ((k : ℝ) + 1) ^ 2) * v k by
        field_simp [hk1.ne'], abs_mul, abs_div, abs_of_pos (pow_pos hk1 2)]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hK k hkk₀ n hkn) (by positivity))
      (abs_nonneg _)).trans_eq (by ring)
  have hmain := hdiff.add (tendsto_rpow_weighted_Ico_sum hp k₀ hv)
  rw [zero_add] at hmain
  exact hmain.congr fun _ ↦ sub_add_cancel _ _

/-- **Diffusive harmonic sum limit.** For `1 / 2 < lam₁`, `1 / 2 < lam₂`, `2 * |lam₁| ≤ k₀ + 1`,
`2 * |lam₂| ≤ k₀ + 1`, and `v n → γ`, the `n`-scaled bilinear harmonic-product sum converges to
`γ / (lam₁ + lam₂ - 1)`. -/
theorem tendsto_diffusive_harmonicProd_sum {lam₁ lam₂ γ : ℝ} {k₀ : ℕ} {v : ℕ → ℝ}
    (hlam₁ : 1 / 2 < lam₁) (hlam₂ : 1 / 2 < lam₂)
    (hk₁ : 2 * |lam₁| ≤ (k₀ : ℝ) + 1) (hk₂ : 2 * |lam₂| ≤ (k₀ : ℝ) + 1)
    (hv : Tendsto v atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
        (harmonicProd lam₁ (k + 1) n / ((k : ℝ) + 1)) *
          (harmonicProd lam₂ (k + 1) n / ((k : ℝ) + 1)) * v k)
      atTop (𝓝 (γ / (lam₁ + lam₂ - 1))) :=
  tendsto_harmonicProd_sum_of_one_lt_add (by linarith) hk₁ hk₂ hv

/-- **Diffusive remainder vanishing.** If `1 / 2 < lam`, `2 * |lam| ≤ k₀ + 1`, `e ≥ 0`, and
`√(k + 1) * e k → 0`, then `√n * ∑_{k = k₀}^{n - 1} (harmonicProd lam (k + 1) n / (k + 1)) * e k`
converges to `0`. -/
theorem tendsto_diffusive_harmonicProd_l1_zero {lam : ℝ} {k₀ : ℕ} {e : ℕ → ℝ}
    (hlam : 1 / 2 < lam) (hk₀ : 2 * |lam| ≤ (k₀ : ℝ) + 1) (he_nn : ∀ k, 0 ≤ e k)
    (he : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1) * e k) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
        (harmonicProd lam (k + 1) n / ((k : ℝ) + 1)) * e k) atTop (𝓝 0) := by
  obtain ⟨C₀, _, hbound⟩ := exists_harmonicProd_le_div_rpow hk₀
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (lam - 1) * e k
  have hu : Tendsto (fun n : ℕ ↦ u n / ((n : ℝ) + 1) ^ (lam - 1 / 2 - 1)) atTop (𝓝 0) :=
    he.congr fun n ↦ by
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      dsimp [u]; rw [Real.sqrt_eq_rpow, mul_div_right_comm, ← Real.rpow_sub hn1]; congr 2; ring
  have hup : Tendsto (fun n : ℕ ↦ C₀ * ((∑ k ∈ Finset.range n, u k) /
      ((n : ℝ) + 1) ^ (lam - 1 / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_sum_div_rpow_of_tendsto (sub_pos.mpr hlam) hu).const_mul C₀
  refine squeeze_zero (fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun k hk ↦
    mul_nonneg (div_nonneg (harmonicProd_pos_of_le hk₀ ((Finset.mem_Ico.mp hk).1.trans k.le_succ)
      n).le (by positivity)) (he_nn k))) (fun n ↦ ?_) hup
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hsqn : Real.sqrt (n : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
  have hsum : ∑ k ∈ Finset.Ico k₀ n, (harmonicProd lam (k + 1) n / ((k : ℝ) + 1)) * e k ≤
      C₀ / ((n : ℝ) + 1) ^ lam * ∑ k ∈ Finset.range n, u k := by
    calc
      ∑ k ∈ Finset.Ico k₀ n, (harmonicProd lam (k + 1) n / ((k : ℝ) + 1)) * e k
        ≤ ∑ k ∈ Finset.Ico k₀ n, (C₀ / ((n : ℝ) + 1) ^ lam) * u k :=
          Finset.sum_le_sum fun k hk ↦ by
            obtain ⟨hkk₀, hkn⟩ := Finset.mem_Ico.mp hk
            have hk1 : 0 < (k : ℝ) + 1 := by positivity
            refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (hbound k hkk₀ n hkn.le) hk1.le) (he_nn k)).trans_eq ?_
            dsimp [u]; rw [Real.div_rpow hk1.le hn1.le, Real.rpow_sub_one hk1.ne']
            field_simp [hk1.ne', (Real.rpow_pos_of_pos hn1 lam).ne']
      _ ≤ C₀ / ((n : ℝ) + 1) ^ lam * ∑ k ∈ Finset.range n, u k := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            fun _ _ _ ↦ mul_nonneg (by positivity) (he_nn _)) (by positivity)
  refine (mul_le_mul hsqn hsum
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg (div_nonneg
      (harmonicProd_pos_of_le hk₀ ((Finset.mem_Ico.mp hk).1.trans k.le_succ) n).le (by positivity))
      (he_nn k)) (by positivity)).trans_eq ?_
  rw [Real.rpow_sub hn1]
  field_simp [(Real.rpow_pos_of_pos hn1 lam).ne', (Real.rpow_pos_of_pos hn1 (1 / 2)).ne']

/-! ### 4. Closed-form witnesses at unit damping -/

/-- Exact closed form at `lam = 1`, `k₀ = 1`: `harmonicProd 1 1 n = 1 / n` for all `1 ≤ n`. -/
theorem harmonicProd_one_one {n : ℕ} (hn : 1 ≤ n) : harmonicProd 1 1 n = 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [harmonicProd_succ_right 1 hm, ih]
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast; field_simp [hm0.ne', hm1.ne']; ring

/-- Exact closed form at `lam = 1`, `k₀ = 1` shifted by one:
`harmonicProd 1 1 (n + 1) = 1 / ((n : ℝ) + 1)` for every `n : ℕ`. -/
theorem harmonicProd_one_one_succ (n : ℕ) : harmonicProd 1 1 (n + 1) = 1 / ((n : ℝ) + 1) := by
  simpa [Nat.cast_add, Nat.cast_one] using harmonicProd_one_one (Nat.succ_le_succ (Nat.zero_le n))

/-- Exact constant witness at `lam = 1`, `k₀ = 1`: `harmonicProdConst 1 1 = 1`. -/
theorem harmonicProdConst_one_one : harmonicProdConst 1 1 = 1 := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 : ℝ) * harmonicProd 1 1 n) atTop (𝓝 1) :=
    hinv.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      dsimp only
      rw [Real.rpow_one, harmonicProd_one_one hn]; field_simp [hn0.ne'])
  exact tendsto_nhds_unique (tendsto_rpow_mul_harmonicProd (lam := 1) (k₀ := 1) (by norm_num)) h1

end ProbabilityTheory
