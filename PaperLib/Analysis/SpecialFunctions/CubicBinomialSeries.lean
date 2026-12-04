module

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.GammaBinomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries

/-!
# Reciprocal Cubic-Binomial Power Series and Batir's Parametric Identities

This module develops the analytic theory and closed-form evaluations of
$$S_m(z) := \sum_{k = 1}^\infty \frac{z^k}{k^m \binom{3k}{k}} \qquad (m \in \{0, 1, 2\}):$$
(1) sharp bounds $(27/4)^k/(3\sqrt{k}) \le \binom{3k}{k} < (27/4)^k$, continuity of $S_2$ on
$[-27/4, 27/4]$, termwise derivatives on $(-27/4, 27/4)$, and sharp boundary/exterior divergence;
(2) Euler Beta integral for $S_1(z)$ and rational cube-root substitution $z(u) = 27 u^3/(u^3+1)^2$,
plus conditional convergence at $z = -27/4$; (3) Batir's formula via `Real.batirPhi`, closed forms
for $S_2, S_0$, homogeneous two-parameter identities, and evaluations at $z = 27/4$ and $z = 8/3$.

## Main declarations

* `Nat.four_pow_mul_choose_three_mul_lt`, `Real.choose_three_mul_lt_pow`,
  `Real.div_mul_sqrt_le_choose_three_mul`, `Real.summable_cubicBinomial_sq`,
  `Real.summable_cubicBinomial_sq_nat`, `Real.continuousOn_tsum_cubicBinomial_sq`,
  `Real.continuousOn_tsum_cubicBinomial_sq_nat`, `Real.summable_cubicBinomial_one`,
  `Real.summable_cubicBinomial_one_nat`, `Real.summable_cubicBinomial_zero`,
  `Real.hasDerivAt_tsum_cubicBinomial_sq`, `Real.hasDerivAt_tsum_cubicBinomial_one`.
* `Real.tendsto_abs_cubicBinomial_atTop_of_lt_abs`, `Real.not_summable_cubicBinomial_of_lt_abs`,
  `Real.not_exists_tendsto_sum_Icc_cubicBinomial_of_lt_abs`,
  `Real.not_exists_tendsto_sum_Icc_cubicBinomial_zero_of_lt_abs`,
  `Real.one_lt_abs_cubicBinomial_zero_of_abs_eq`, `Real.not_summable_cubicBinomial_zero_of_abs_eq`,
  `Real.not_exists_tendsto_sum_Icc_cubicBinomial_zero_of_abs_eq`,
  `Real.not_summable_cubicBinomial_one_of_abs_eq`,
  `Real.not_exists_tendsto_sum_Icc_cubicBinomial_one_twentySeven_div_four`.
* `Real.intervalIntegral_pow_mul_one_sub_pow_two_mul`, `Real.hasSum_cubicBinomial_one_integral`,
  `Real.arctan_triple_cubicBinomial`, `Real.intervalIntegral_cubicBinomial_rational`,
  `Real.hasSum_cubicBinomial_one_param_u`,
  `Real.tendsto_sum_Icc_cubicBinomial_one_neg_twentySeven_div_four`, `Real.batirPhi`,
  `Real.batirPhi_def`, `Real.batirPhi_zero`, `Real.batirPhi_pow_three_eq`,
  `Real.twentySeven_mul_batirPhi_cube_div`, `Real.batirPhi_bounds`, `Real.batirPhi_param_u`,
  `Real.hasSum_cubicBinomial_sq_param_u`, `Real.hasSum_cubicBinomial_sq_batir`,
  `Real.tendsto_batirRhs_zero`, `Real.hasSum_cubicBinomial_zero_param_u`,
  `Real.hasSum_cubicBinomial_twoParam_sq`, `Real.hasSum_cubicBinomial_twoParam_one`,
  `Real.tendsto_sum_Icc_cubicBinomial_twoParam_one`, `Real.hasSum_cubicBinomial_twoParam_zero`,
  `Real.tsum_cubicBinomial_sq_twentySeven_div_four`, `Real.tsum_cubicBinomial_sq_eight_div_three`,
  `Real.tsum_cubicBinomial_one_eight_div_three`, `Real.tsum_cubicBinomial_zero_eight_div_three`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Part 1: Sharp Binomial Bounds, Convergence Disk, and Boundary Divergence -/

namespace Nat

/-- Strict upper bound `4 ^ k * (3 * k).choose k < 27 ^ k` for `1 ≤ k`. -/
theorem four_pow_mul_choose_three_mul_lt {k : ℕ} (hk : 1 ≤ k) :
    4 ^ k * (3 * k).choose k < 27 ^ k := by
  have h27 : 27 ^ k = (2 + 1) ^ (3 * k) := by rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← Nat.pow_mul]
  have hle := Finset.sum_le_sum_of_subset (fun j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp hj']; exact Finset.mem_range.mpr (by omega) :
      ({0, 2 * k} : Finset ℕ) ⊆ Finset.range (3 * k + 1))
    (f := fun m ↦ 2 ^ m * 1 ^ (3 * k - m) * (3 * k).choose m)
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 2 * k)] at hle
  have hadd := _root_.add_pow (2 : ℕ) 1 (3 * k); simp only [Nat.cast_id] at hadd; rw [← h27] at hadd
  have h0 : 2 ^ 0 * 1 ^ (3 * k - 0) * (3 * k).choose 0 = 1 := by simp
  have h2k : 2 ^ (2 * k) * 1 ^ (3 * k - 2 * k) * (3 * k).choose (2 * k) =
      4 ^ k * (3 * k).choose k := by
    rw [one_pow, mul_one, Nat.pow_mul 2 2 k, show (2 ^ 2 : ℕ) = 4 by norm_num,
      show (3 * k).choose (2 * k) = (3 * k).choose k from by
        simpa [show 3 * k - k = 2 * k by omega] using Nat.choose_symm (show k ≤ 3 * k by omega)]
  omega

end Nat

namespace Real

/-- Real form of the strict upper bound on $\binom{3k}{k}$ for `1 ≤ k`. -/
theorem choose_three_mul_lt_pow {k : ℕ} (hk : 1 ≤ k) :
    ((3 * k).choose k : ℝ) < (27 / 4 : ℝ) ^ k := by
  have hnat : (4 : ℝ) ^ k * ((3 * k).choose k : ℝ) < (27 : ℝ) ^ k := by
    exact_mod_cast Nat.four_pow_mul_choose_three_mul_lt hk
  rw [div_pow, lt_div_iff₀ (by positivity)]; linarith

private lemma choose_three_mul_succ_recurrence (k : ℕ) :
    2 * (k + 1) * (2 * k + 1) * (3 * (k + 1)).choose (k + 1) =
      3 * (3 * k + 2) * (3 * k + 1) * (3 * k).choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 3 * (k + 1) by omega)
  rw [show 3 * k - k = 2 * k by omega] at h1
  rw [show 3 * (k + 1) - (k + 1) = 2 * k + 2 by omega] at h2
  have hprod : (3 * (k + 1)).choose (k + 1) * ((k + 1) * (2 * k + 2) * (2 * k + 1)) *
      (k.factorial * (2 * k).factorial) = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
      (3 * k).choose k * (k.factorial * (2 * k).factorial) := by
    calc _ = (3 * (k + 1)).choose (k + 1) * (k + 1).factorial * (2 * k + 2).factorial := by
              rw [Nat.factorial_succ k, Nat.factorial_succ (2 * k + 1),
                Nat.factorial_succ (2 * k)]; ring
      _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := by
              rw [h2, show 3 * (k + 1) = 3 * k + 3 by omega]; simp only [Nat.factorial_succ]; ring
      _ = _ := by rw [← h1]; ring
  have hcanc := Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (2 * k))) hprod
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) (by linarith)

/-- Sharp lower bound `(27 / 4 : ℝ) ^ k / (3 * √(k : ℝ)) ≤ ((3 * k).choose k : ℝ)` for `1 ≤ k`. -/
theorem div_mul_sqrt_le_choose_three_mul {k : ℕ} (hk : 1 ≤ k) :
    (27 / 4 : ℝ) ^ k / (3 * √(k : ℝ)) ≤ ((3 * k).choose k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => rw [Nat.cast_one, sqrt_one, pow_one, show Nat.choose 3 1 = 3 by decide]; norm_num
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hrec_R : 2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) *
        ((3 * (k + 1)).choose (k + 1) : ℝ) =
        3 * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * ((3 * k).choose k : ℝ) := by
      exact_mod_cast choose_three_mul_succ_recurrence k
    set D : ℝ := 2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)
    set N : ℝ := 3 * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1)
    have hchoose_eq : ((3 * (k + 1)).choose (k + 1) : ℝ) = (N / D) * ((3 * k).choose k : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity : D ≠ 0)]; linarith [hrec_R]
    have hpoly : (27 / 4 : ℝ) ^ 2 * D ^ 2 * (k : ℝ) ≤ N ^ 2 * ((k : ℝ) + 1) := by
      have hid : N ^ 2 * ((k : ℝ) + 1) - (27 / 4 : ℝ) ^ 2 * D ^ 2 * (k : ℝ) =
          (9 / 4 : ℝ) * ((k : ℝ) + 1) * (63 * (k : ℝ) ^ 2 + 63 * (k : ℝ) + 16) := by
        dsimp only [N, D]; ring
      linarith [show 0 ≤ (9 / 4 : ℝ) * ((k : ℝ) + 1) *
        (63 * (k : ℝ) ^ 2 + 63 * (k : ℝ) + 16) by positivity]
    have hratio := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) (by
      simp only [Nat.cast_add_one, div_pow, mul_pow, sq_sqrt hk_pos.le,
        sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [hpoly] :
      ((27 / 4 : ℝ) * √(k : ℝ) / √((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (N / D) ^ 2)
    rw [hchoose_eq]
    calc (27 / 4 : ℝ) ^ (k + 1) / (3 * √((k + 1 : ℕ) : ℝ))
        = ((27 / 4 : ℝ) * √(k : ℝ) / √((k + 1 : ℕ) : ℝ)) *
            ((27 / 4 : ℝ) ^ k / (3 * √(k : ℝ))) := by
            rw [pow_succ]; have := (sqrt_pos.mpr hk_pos).ne'
            have := (sqrt_pos.mpr hk1_pos).ne'; field
      _ ≤ (N / D) * ((3 * k).choose k : ℝ) := by gcongr

private lemma sum_Icc_one_eq_sum_range_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range N, f (k + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm]

private lemma not_exists_tendsto_sum_Icc_of_not_tendsto_zero {f : ℕ → ℝ}
    (hf : ¬ Tendsto (fun k : ℕ ↦ f (k + 1)) atTop (𝓝 0)) :
    ¬ ∃ S : ℝ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, f k) atTop (𝓝 S) := by
  rintro ⟨S, hS⟩
  have hdiff : Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.Icc 1 (N + 1), f k) - ∑ k ∈ Finset.Icc 1 N, f k) atTop (𝓝 0) := by
    simpa using (hS.comp (tendsto_add_atTop_nat 1)).sub hS
  refine hf (hdiff.congr fun N ↦ ?_)
  rw [sum_Icc_one_eq_sum_range_succ, sum_Icc_one_eq_sum_range_succ, Finset.sum_range_succ,
    add_sub_cancel_left]

private lemma tsum_succ_eq_tsum_of_zero {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    (∑' k : ℕ, f (k + 1)) = ∑' k : ℕ, f k := by
  by_cases hf : Summable f
  · rw [hf.tsum_eq_zero_add, hf0, zero_add]
  · have hf' : ¬ Summable (fun k : ℕ ↦ f (k + 1)) := by rwa [summable_nat_add_iff 1]
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hf']

private lemma cubicBinomial_sq_bound {z : ℝ} (hz : |z| ≤ 27 / 4) (k : ℕ) :
    ‖z ^ (k + 1) / ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))‖ ≤
      3 / ((k + 1 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hlow := div_mul_sqrt_le_choose_three_mul (Nat.succ_pos k); rw [Nat.cast_add_one] at hlow
  have hch_pos : (0 : ℝ) < ((3 * (k + 1)).choose (k + 1) : ℝ) := lt_of_lt_of_le (by positivity) hlow
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (mul_pos (sq_pos_of_pos hk_pos) hch_pos)]
  calc |z| ^ (k + 1) / ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))
      ≤ (27 / 4 : ℝ) ^ (k + 1) /
          ((k + 1 : ℝ) ^ 2 * ((27 / 4 : ℝ) ^ (k + 1) / (3 * √(k + 1 : ℝ)))) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg z) hz _) (by positivity)
          (mul_le_mul_of_nonneg_left hlow (by positivity))
    _ = 3 * √(k + 1 : ℝ) / (k + 1 : ℝ) ^ 2 := by
        have : (27 / 4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        have : 3 * √(k + 1 : ℝ) ≠ 0 := by positivity
        field
    _ = 3 / ((k + 1 : ℝ) ^ ((3 : ℝ) / 2)) := by
        rw [sqrt_eq_rpow, div_eq_div_iff (by positivity) (by positivity), mul_assoc,
          ← rpow_add hk_pos]; norm_num

private lemma summable_three_div_rpow_three_halves :
    Summable (fun k : ℕ ↦ 3 / ((k + 1 : ℝ) ^ ((3 : ℝ) / 2))) := by
  have hp1 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) :=
    (summable_nat_add_iff 1).mpr (summable_one_div_nat_rpow.mpr (by norm_num))
  simpa [Nat.cast_add_one, div_eq_mul_inv, mul_comm (3 : ℝ)] using hp1.mul_left 3

/-- Absolute convergence of $\sum_{k=1}^\infty z^k / (k^2 \binom{3k}{k})$ on $|z| \le 27 / 4$. -/
theorem summable_cubicBinomial_sq {z : ℝ} (hz : |z| ≤ 27 / 4) :
    Summable (fun k : ℕ ↦
      z ^ (k + 1) / ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))) :=
  Summable.of_norm_bounded summable_three_div_rpow_three_halves (cubicBinomial_sq_bound hz)

/-- Unshifted `ℕ`-indexed summability of `z ^ k / (k ^ 2 * choose(3k, k))` for `|z| ≤ 27 / 4`. -/
theorem summable_cubicBinomial_sq_nat {z : ℝ} (hz : |z| ≤ 27 / 4) :
    Summable (fun k : ℕ ↦ z ^ k / ((k : ℝ) ^ 2 * ((3 * k).choose k : ℝ))) := by
  rw [← summable_nat_add_iff 1]; simpa [Nat.cast_add_one] using summable_cubicBinomial_sq hz

/-- Equality of shifted and unshifted `tsum`s for weight `m = 2`. -/
theorem tsum_cubicBinomial_sq_nat_eq (z : ℝ) :
    (∑' k : ℕ, z ^ k / ((k : ℝ) ^ 2 * ((3 * k).choose k : ℝ))) =
      ∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ)) := by
  simpa [Nat.cast_add_one] using (tsum_succ_eq_tsum_of_zero
    (f := fun k : ℕ ↦ z ^ k / ((k : ℝ) ^ 2 * ((3 * k).choose k : ℝ))) (by simp)).symm

/-- Continuity of $z \mapsto \sum_{k=1}^\infty z^k / (k^2 \binom{3k}{k})$ on `[-27 / 4, 27 / 4]`. -/
theorem continuousOn_tsum_cubicBinomial_sq :
    ContinuousOn
      (fun z : ℝ ↦ ∑' k : ℕ,
        z ^ (k + 1) / ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      (Icc (-27 / 4) (27 / 4)) := by
  refine continuousOn_tsum (fun _ ↦ by fun_prop) summable_three_div_rpow_three_halves ?_
  intro k z hz; rw [mem_Icc] at hz; exact cubicBinomial_sq_bound (abs_le.mpr ⟨by linarith, hz.2⟩) k

/-- Continuity of the unshifted `tsum` for weight `m = 2` on `[-27 / 4, 27 / 4]`. -/
theorem continuousOn_tsum_cubicBinomial_sq_nat :
    ContinuousOn (fun z : ℝ ↦ ∑' k : ℕ, z ^ k / ((k : ℝ) ^ 2 * ((3 * k).choose k : ℝ)))
      (Icc (-27 / 4) (27 / 4)) := by
  simpa only [tsum_cubicBinomial_sq_nat_eq] using continuousOn_tsum_cubicBinomial_sq

private lemma choose_three_mul_ge_div_three_mul {k : ℕ} (hk : 1 ≤ k) :
    (27 / 4 : ℝ) ^ k / (3 * (k : ℝ)) ≤ ((3 * k).choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsqrt_le : √(k : ℝ) ≤ k :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hk_pos.le (by rw [sq_sqrt hk_pos.le]; nlinarith)
  calc (27 / 4 : ℝ) ^ k / (3 * (k : ℝ)) ≤ (27 / 4 : ℝ) ^ k / (3 * √(k : ℝ)) := by gcongr
    _ ≤ ((3 * k).choose k : ℝ) := div_mul_sqrt_le_choose_three_mul hk

private lemma summable_mul_pow_of_lt_twentySeven_div_four {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < 27 / 4) :
    Summable (fun k : ℕ ↦ 3 * (k + 1 : ℝ) * (R / (27 / 4)) ^ (k + 1)) := by
  have hr : ‖R / (27 / 4 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR0 (by norm_num))]
    exact (div_lt_one (by norm_num)).mpr hR
  have h1 : Summable (fun n : ℕ ↦ 3 * ((n : ℝ) ^ 1 * (R / (27 / 4)) ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 3
  refine ((summable_nat_add_iff 1).mpr h1).congr fun k ↦ ?_; rw [Nat.cast_add_one, pow_one]; ring

private lemma cubicBinomial_zero_bound {w R : ℝ} (hw : |w| ≤ R) (hR0 : 0 ≤ R) (k : ℕ) :
    ‖w ^ (k + 1) / ((3 * (k + 1)).choose (k + 1) : ℝ)‖ ≤
      3 * (k + 1 : ℝ) * (R / (27 / 4)) ^ (k + 1) := by
  have hlow := choose_three_mul_ge_div_three_mul (Nat.succ_pos k); rw [Nat.cast_add_one] at hlow
  have hch_pos : (0 : ℝ) < ((3 * (k + 1)).choose (k + 1) : ℝ) := lt_of_lt_of_le (by positivity) hlow
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hch_pos]
  calc |w| ^ (k + 1) / ((3 * (k + 1)).choose (k + 1) : ℝ)
      ≤ R ^ (k + 1) / ((27 / 4 : ℝ) ^ (k + 1) / (3 * (k + 1 : ℝ))) :=
        div_le_div₀ (pow_nonneg hR0 _) (pow_le_pow_left₀ (abs_nonneg w) hw _) (by positivity) hlow
    _ = 3 * (k + 1 : ℝ) * (R / (27 / 4)) ^ (k + 1) := by
        have hp : (27 / 4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        rw [div_pow R (27 / 4) (k + 1)]; field_simp [hp]

/-- Absolute convergence of $\sum_{k=1}^\infty z^k / \binom{3k}{k}$ on $|z| < 27 / 4$. -/
theorem summable_cubicBinomial_zero {z : ℝ} (hz : |z| < 27 / 4) :
    Summable (fun k : ℕ ↦ z ^ (k + 1) / ((3 * (k + 1)).choose (k + 1) : ℝ)) :=
  Summable.of_norm_bounded (summable_mul_pow_of_lt_twentySeven_div_four (abs_nonneg z) hz)
    (cubicBinomial_zero_bound le_rfl (abs_nonneg z))

/-- Absolute convergence of $\sum_{k=1}^\infty z^k / (k \binom{3k}{k})$ on $|z| < 27 / 4$. -/
theorem summable_cubicBinomial_one {z : ℝ} (hz : |z| < 27 / 4) :
    Summable (fun k : ℕ ↦
      z ^ (k + 1) / ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ))) := by
  refine Summable.of_norm_bounded (summable_cubicBinomial_zero hz).norm fun k ↦ ?_
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hch_pos : (0 : ℝ) < ((3 * (k + 1)).choose (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
    abs_of_pos (mul_pos (by positivity) hch_pos), abs_of_pos hch_pos]
  gcongr; exact le_mul_of_one_le_left hch_pos.le hk1

/-- Unshifted `ℕ`-indexed summability of `z ^ k / (k * choose(3k, k))` for `|z| < 27 / 4`. -/
theorem summable_cubicBinomial_one_nat {z : ℝ} (hz : |z| < 27 / 4) :
    Summable (fun k : ℕ ↦ z ^ k / ((k : ℝ) * ((3 * k).choose k : ℝ))) := by
  rw [← summable_nat_add_iff 1]; simpa [Nat.cast_add_one] using summable_cubicBinomial_one hz

/-- Equality of shifted and unshifted `tsum`s for weight `m = 1`. -/
theorem tsum_cubicBinomial_one_nat_eq (z : ℝ) :
    (∑' k : ℕ, z ^ k / ((k : ℝ) * ((3 * k).choose k : ℝ))) =
      ∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ)) := by
  simpa [Nat.cast_add_one] using (tsum_succ_eq_tsum_of_zero
    (f := fun k : ℕ ↦ z ^ k / ((k : ℝ) * ((3 * k).choose k : ℝ))) (by simp)).symm

private lemma hasDerivAt_tsum_cubicBinomial_aux {z : ℝ} (hz : |z| < 27 / 4) (m : ℕ) :
    HasDerivAt
      (fun w : ℝ ↦ ∑' k : ℕ,
        w ^ (k + 1) / ((k + 1 : ℝ) ^ (m + 1) * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      (∑' k : ℕ, z ^ k / ((k + 1 : ℝ) ^ m * ((3 * (k + 1)).choose (k + 1) : ℝ))) z := by
  set R : ℝ := (|z| + 27 / 4) / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith [abs_nonneg z]
  refine hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
    (g := fun (k : ℕ) (w : ℝ) ↦
      w ^ (k + 1) / ((k + 1 : ℝ) ^ (m + 1) * ((3 * (k + 1)).choose (k + 1) : ℝ)))
    (g' := fun (k : ℕ) (w : ℝ) ↦ w ^ k / ((k + 1 : ℝ) ^ m * ((3 * (k + 1)).choose (k + 1) : ℝ)))
    ((summable_mul_pow_of_lt_twentySeven_div_four hR_pos.le
      (by dsimp only [R]; linarith)).div_const R)
    isOpen_Ioo isPreconnected_Ioo (fun k w _ ↦ ?_) (fun k w hw ↦ ?_)
    ⟨by linarith, hR_pos⟩ (by simp) (abs_lt.mp (by dsimp only [R]; linarith))
  · refine ((hasDerivAt_pow (k + 1) w).div_const _).congr_deriv ?_
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_add_one, Nat.add_sub_cancel, pow_succ' ((k : ℝ) + 1) m]; field_simp [hk]
  · have hch_pos : (0 : ℝ) < ((3 * (k + 1)).choose (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1 : ‖w ^ k / ((k + 1 : ℝ) ^ m * ((3 * (k + 1)).choose (k + 1) : ℝ))‖ ≤
        R ^ k / ((3 * (k + 1)).choose (k + 1) : ℝ) := by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (mul_pos (by positivity) hch_pos)]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg w) (abs_lt.mpr hw).le k)
        hch_pos (le_mul_of_one_le_left hch_pos.le
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])))
    have h2 : R ^ k / ((3 * (k + 1)).choose (k + 1) : ℝ) =
        ‖R ^ (k + 1) / ((3 * (k + 1)).choose (k + 1) : ℝ)‖ / R := by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hR_pos.le _) hch_pos.le),
        pow_succ]; field
    exact h1.trans (h2.trans_le (div_le_div_of_nonneg_right
      (cubicBinomial_zero_bound (abs_of_pos hR_pos).le hR_pos.le k) hR_pos.le))

/-- Termwise derivative of $S_2(w)$ at $|z| < 27 / 4$. -/
theorem hasDerivAt_tsum_cubicBinomial_sq {z : ℝ} (hz : |z| < 27 / 4) :
    HasDerivAt (fun w : ℝ ↦ ∑' k : ℕ,
        w ^ (k + 1) / ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      (∑' k : ℕ, z ^ k / ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ))) z := by
  simpa using hasDerivAt_tsum_cubicBinomial_aux hz 1

/-- Termwise derivative of $S_1(w)$ at $|z| < 27 / 4$. -/
theorem hasDerivAt_tsum_cubicBinomial_one {z : ℝ} (hz : |z| < 27 / 4) :
    HasDerivAt (fun w : ℝ ↦ ∑' k : ℕ,
        w ^ (k + 1) / ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      (∑' k : ℕ, z ^ k / ((3 * (k + 1)).choose (k + 1) : ℝ)) z := by
  simpa using hasDerivAt_tsum_cubicBinomial_aux hz 0

/-- Outside the disk (`27 / 4 < |z|`), `|z ^ k / (k ^ m * choose(3k, k))| → +∞`. -/
theorem tendsto_abs_cubicBinomial_atTop_of_lt_abs {z : ℝ} (hz : 27 / 4 < |z|) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ |z ^ k / ((k : ℝ) ^ m * ((3 * k).choose k : ℝ))|) atTop atTop := by
  set r : ℝ := |z| / (27 / 4)
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < (k : ℝ) ^ m / r ^ k :=
    eventually_ge_atTop 1 |>.mono fun k hk ↦ by
      have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; positivity
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_pow_const_div_const_pow_of_one_lt m ((one_lt_div (by norm_num)).mpr hz), hpos⟩))
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hup := choose_three_mul_lt_pow hk
  have hch_pos : (0 : ℝ) < ((3 * k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  simp only [Pi.inv_apply, inv_div]
  rw [abs_div, abs_pow, abs_of_pos (mul_pos (pow_pos hk_pos m) hch_pos)]
  calc r ^ k / (k : ℝ) ^ m
      = |z| ^ k / ((k : ℝ) ^ m * (27 / 4 : ℝ) ^ k) := by dsimp only [r]; rw [div_pow]; field
    _ ≤ |z| ^ k / ((k : ℝ) ^ m * ((3 * k).choose k : ℝ)) := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hup.le (by positivity))

/-- Sharp exterior non-summability for `27 / 4 < |z|` and any `m : ℕ`. -/
theorem not_summable_cubicBinomial_of_lt_abs {z : ℝ} (hz : 27 / 4 < |z|) (m : ℕ) :
    ¬ Summable (fun k : ℕ ↦
      z ^ (k + 1) / ((k + 1 : ℝ) ^ m * ((3 * (k + 1)).choose (k + 1) : ℝ))) := fun hsum ↦ by
  refine not_tendsto_nhds_of_tendsto_atTop
    ((tendsto_abs_cubicBinomial_atTop_of_lt_abs hz m).comp (tendsto_add_atTop_nat 1)) 0 ?_
  simpa only [Nat.cast_add_one, abs_zero, Function.comp_def] using hsum.tendsto_atTop_zero.abs

/-- Sharp exterior divergence of ordered partial sums for `27 / 4 < |z|` and any `m : ℕ`. -/
theorem not_exists_tendsto_sum_Icc_cubicBinomial_of_lt_abs {z : ℝ} (hz : 27 / 4 < |z|) (m : ℕ) :
    ¬ ∃ S : ℝ, Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc 1 N, z ^ k / ((k : ℝ) ^ m * ((3 * k).choose k : ℝ))) atTop (𝓝 S) :=
  not_exists_tendsto_sum_Icc_of_not_tendsto_zero fun h0 ↦ not_tendsto_nhds_of_tendsto_atTop
    ((tendsto_abs_cubicBinomial_atTop_of_lt_abs hz m).comp (tendsto_add_atTop_nat 1)) 0
    (by simpa only [Nat.cast_add_one, abs_zero, Function.comp_def] using h0.abs)

/-- Sharp exterior divergence of ordered partial sums for weight `m = 0`. -/
theorem not_exists_tendsto_sum_Icc_cubicBinomial_zero_of_lt_abs {z : ℝ} (hz : 27 / 4 < |z|) :
    ¬ ∃ S : ℝ, Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc 1 N, z ^ k / ((3 * k).choose k : ℝ)) atTop (𝓝 S) := by
  simpa using not_exists_tendsto_sum_Icc_cubicBinomial_of_lt_abs hz 0

/-- At `|z| = 27 / 4`, every term `|z ^ k / choose(3k, k)|` (`k ≥ 1`) strictly exceeds `1`. -/
theorem one_lt_abs_cubicBinomial_zero_of_abs_eq {z : ℝ} (hz : |z| = 27 / 4) {k : ℕ}
    (hk : 1 ≤ k) : 1 < |z ^ k / ((3 * k).choose k : ℝ)| := by
  have hch_pos : (0 : ℝ) < ((3 * k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [abs_div, abs_pow, hz, abs_of_pos hch_pos, one_lt_div hch_pos]
  exact choose_three_mul_lt_pow hk

/-- Boundary non-summability for weight `m = 0` when `|z| = 27 / 4`. -/
theorem not_summable_cubicBinomial_zero_of_abs_eq {z : ℝ} (hz : |z| = 27 / 4) :
    ¬ Summable (fun k : ℕ ↦ z ^ (k + 1) / ((3 * (k + 1)).choose (k + 1) : ℝ)) := fun hsum ↦ by
  have h0 := hsum.tendsto_atTop_zero.abs; rw [abs_zero] at h0
  obtain ⟨N, _⟩ := (h0.eventually (gt_mem_nhds zero_lt_one)).exists
  linarith [one_lt_abs_cubicBinomial_zero_of_abs_eq hz (Nat.succ_pos N)]

/-- Boundary partial-sum divergence for weight `m = 0` when `|z| = 27 / 4`. -/
theorem not_exists_tendsto_sum_Icc_cubicBinomial_zero_of_abs_eq {z : ℝ} (hz : |z| = 27 / 4) :
    ¬ ∃ S : ℝ, Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc 1 N, z ^ k / ((3 * k).choose k : ℝ)) atTop (𝓝 S) :=
  not_exists_tendsto_sum_Icc_of_not_tendsto_zero fun h0 ↦ by
    have habs := h0.abs; rw [abs_zero] at habs
    obtain ⟨N, _⟩ := (habs.eventually (gt_mem_nhds zero_lt_one)).exists
    linarith [one_lt_abs_cubicBinomial_zero_of_abs_eq hz (Nat.succ_pos N)]

/-- Boundary non-summability for weight `m = 1` when `|z| = 27 / 4`. -/
theorem not_summable_cubicBinomial_one_of_abs_eq {z : ℝ} (hz : |z| = 27 / 4) :
    ¬ Summable (fun k : ℕ ↦
      z ^ (k + 1) / ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ))) := fun hsum ↦ by
  refine ((summable_nat_add_iff (f := fun k : ℕ ↦ (1 : ℝ) / k) 1).not.mpr
    Real.not_summable_one_div_natCast) (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ ?_) hsum.norm)
  have h1 := one_lt_abs_cubicBinomial_zero_of_abs_eq hz (Nat.succ_pos k)
  calc (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
      ≤ |z ^ (k + 1) / ((3 * (k + 1)).choose (k + 1) : ℝ)| / (k + 1 : ℝ) := by
        rw [Nat.cast_add_one]; exact div_le_div_of_nonneg_right h1.le (by positivity)
    _ = ‖z ^ (k + 1) / ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ))‖ := by
        rw [Real.norm_eq_abs, abs_div, abs_div, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ)), div_div, mul_comm (k + 1 : ℝ)]

/-- Divergence of ordered partial sums at `z = 27 / 4` for weight `m = 1`. -/
theorem not_exists_tendsto_sum_Icc_cubicBinomial_one_twentySeven_div_four :
    ¬ ∃ S : ℝ, Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc 1 N, (27 / 4 : ℝ) ^ k / ((k : ℝ) * ((3 * k).choose k : ℝ)))
      atTop (𝓝 S) := by
  rintro ⟨S, hS⟩
  have hnn : ∀ k : ℕ, 0 ≤
      (27 / 4 : ℝ) ^ (k + 1) / ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ)) :=
    fun _ ↦ by positivity
  have hS' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (27 / 4 : ℝ) ^ (k + 1) /
      ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ))) atTop (𝓝 S) :=
    hS.congr fun N ↦ by
      rw [sum_Icc_one_eq_sum_range_succ]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_add_one]
  have hmono : Monotone (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (27 / 4 : ℝ) ^ (k + 1) /
      ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ))) := monotone_nat_of_le_succ fun N ↦ by
    rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (hnn N)
  exact not_summable_cubicBinomial_one_of_abs_eq (z := 27 / 4) (by norm_num)
    (summable_of_sum_range_le hnn fun N ↦ hmono.ge_of_tendsto hS' N)

/-! ### Part 2: Euler Beta Integral and Rational Cube-Root Antiderivative -/

/-- Euler Beta integral representation for `1 / (k * choose(3k, k))` (`1 ≤ k`). -/
theorem intervalIntegral_pow_mul_one_sub_pow_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, t ^ (k - 1) * (1 - t) ^ (2 * k) =
      1 / ((k : ℝ) * ((3 * k).choose k : ℝ)) := by
  have hbeta := intervalIntegral_rpow_mul_one_sub_div_rpow (M := 1) (p := (k : ℝ))
    (r := ((2 * k : ℕ) : ℝ)) one_pos (Nat.cast_pos.mpr hk)
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])
  have hcongr : (∫ t in (0 : ℝ)..1, t ^ (k - 1) * (1 - t) ^ (2 * k)) =
      ∫ t in (0 : ℝ)..1, t ^ ((k : ℝ) - 1) * (1 - t / 1) ^ ((2 * k : ℕ) : ℝ) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by
      rw [div_one, show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk, Nat.cast_one],
        rpow_natCast, rpow_natCast])
  rw [hcongr, hbeta, one_rpow, show (k : ℝ) + ((2 * k : ℕ) : ℝ) = ((3 * k : ℕ) : ℝ) by
      push_cast; ring, gammaChoose_natCast,
    show (3 * k).choose (2 * k) = (3 * k).choose k from by
      simpa [show 3 * k - k = 2 * k by omega] using Nat.choose_symm (show k ≤ 3 * k by omega)]

/-- Nonnegativity of `t * (1 - t) ^ 2` on `[0, 1]`. -/
theorem mul_one_sub_sq_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ t * (1 - t) ^ 2 :=
  mul_nonneg ht.1 (sq_nonneg _)

/-- Sharp AM-GM upper bound: `t * (1 - t) ^ 2 ≤ 4 / 27` for all `t ≤ 4 / 3`. -/
theorem mul_one_sub_sq_le_four_div_twentySeven {t : ℝ} (ht : t ≤ 4 / 3) :
    t * (1 - t) ^ 2 ≤ 4 / 27 := by
  linarith [show 0 ≤ (4 - 3 * t) * (3 * t - 1) ^ 2 / 27 from
    div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num),
    show 4 / 27 - t * (1 - t) ^ 2 = (4 - 3 * t) * (3 * t - 1) ^ 2 / 27 by ring]

/-- Strict inequality `t * (1 - t) ^ 2 < 4 / 27` for `t < 4 / 3` with `t ≠ 1 / 3`. -/
theorem mul_one_sub_sq_lt_four_div_twentySeven {t : ℝ} (ht : t < 4 / 3) (hne : t ≠ 1 / 3) :
    t * (1 - t) ^ 2 < 4 / 27 := by
  linarith [show 0 < (4 - 3 * t) * (3 * t - 1) ^ 2 / 27 from
    div_pos (mul_pos (by linarith) (sq_pos_of_ne_zero fun h ↦ hne (by linarith))) (by norm_num),
    show 4 / 27 - t * (1 - t) ^ 2 = (4 - 3 * t) * (3 * t - 1) ^ 2 / 27 by ring]

private lemma cubicBinomial_beta_term (z : ℝ) (n : ℕ) :
    ∫ t in (0 : ℝ)..1, z ^ (n + 1) * (t ^ n * (1 - t) ^ (2 * (n + 1))) =
      z ^ (n + 1) / ((n + 1 : ℝ) * ((3 * (n + 1)).choose (n + 1) : ℝ)) := by
  rw [intervalIntegral.integral_const_mul,
    show (fun t : ℝ ↦ t ^ n * (1 - t) ^ (2 * (n + 1))) =
      (fun t : ℝ ↦ t ^ ((n + 1) - 1) * (1 - t) ^ (2 * (n + 1))) from rfl,
    intervalIntegral_pow_mul_one_sub_pow_two_mul (Nat.succ_pos n), Nat.cast_add_one, mul_one_div]

private lemma cubicBinomial_geom_factor (z t : ℝ) (n : ℕ) :
    z ^ (n + 1) * (t ^ n * (1 - t) ^ (2 * (n + 1))) =
      z * (1 - t) ^ 2 * (z * t * (1 - t) ^ 2) ^ n := by
  rw [pow_succ', pow_mul (1 - t) 2 (n + 1), pow_succ' ((1 - t) ^ 2) n, mul_pow, mul_pow]; ring

/-- Rational integral representation of $S_1(z)$ on $|z| < 27 / 4$. -/
theorem hasSum_cubicBinomial_one_integral {z : ℝ} (hz : |z| < 27 / 4) :
    HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      (∫ t in (0 : ℝ)..1, z * (1 - t) ^ 2 / (1 - z * t * (1 - t) ^ 2)) := by
  set r : ℝ := |z| * (4 / 27); have hr1 : r < 1 := by dsimp only [r]; linarith
  simp_rw [← cubicBinomial_beta_term z]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ |z| * r ^ n)
    (fun n ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun n ↦ Eventually.of_forall fun t ht ↦ ?_)
    (Eventually.of_forall fun _ _ ↦ (summable_geometric_of_lt_one (by positivity) hr1).mul_left |z|)
    intervalIntegrable_const (Eventually.of_forall fun t ht ↦ ?_)
  · rw [uIoc_of_le zero_le_one] at ht
    have hqt : |z * t * (1 - t) ^ 2| ≤ r := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1.le, abs_of_nonneg (sq_nonneg (1 - t)), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_one_sub_sq_le_four_div_twentySeven (t := t) (by linarith [ht.2])) (abs_nonneg z)
    have h1mt : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    rw [cubicBinomial_geom_factor, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg (1 - t)), abs_pow]
    calc |z| * (1 - t) ^ 2 * |z * t * (1 - t) ^ 2| ^ n ≤ |z| * 1 * r ^ n := by gcongr
      _ = |z| * r ^ n := by ring
  · rw [uIoc_of_le zero_le_one] at ht
    have hqt_lt : |z * t * (1 - t) ^ 2| < 1 := by
      rw [abs_mul, abs_mul, abs_of_pos ht.1, abs_of_nonneg (sq_nonneg (1 - t)), mul_assoc]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (mul_one_sub_sq_le_four_div_twentySeven (t := t) (by linarith [ht.2])) (abs_nonneg z)) hr1
    have hgeom := (hasSum_geometric_of_abs_lt_one hqt_lt).mul_left (z * (1 - t) ^ 2)
    rw [← div_eq_mul_inv] at hgeom; exact hgeom.congr_fun fun n ↦ cubicBinomial_geom_factor z t n

private lemma eq_of_hasDerivAt_zero_Ioi {f : ℝ → ℝ} {a c : ℝ}
    (hd : ∀ u > a, HasDerivAt f 0 u) (hlim : Tendsto f atTop (𝓝 c)) {u : ℝ} (hu : a < u) :
    f u = c := by
  have heq : ∀ v ≥ u, f v = f u := fun v hvu ↦ by
    rcases hvu.eq_or_lt with rfl | hlt
    · rfl
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
        (fun w hw ↦ (hd w (lt_of_lt_of_le hu hw.1)).continuousAt.continuousWithinAt)
        (fun w hw ↦ hd w (hu.trans hw.1))
      exact sub_eq_zero.mp
        ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    (eventually_ge_atTop u |>.mono fun _ hv ↦ (heq _ hv).symm)) hlim

private lemma eq_of_hasDerivAt_zero_Iio {f : ℝ → ℝ} {a c : ℝ}
    (hd : ∀ u < a, HasDerivAt f 0 u) (hlim : Tendsto f atBot (𝓝 c)) {u : ℝ} (hu : u < a) :
    f u = c := by
  have hd' : ∀ x > -a, HasDerivAt (fun t : ℝ ↦ f (-t)) 0 x := fun x hx ↦ by
    have h := (hd (-x) (by linarith)).comp x (hasDerivAt_neg x)
    simpa [Function.comp_def] using h
  simpa using eq_of_hasDerivAt_zero_Ioi hd' (hlim.comp tendsto_neg_atTop_atBot) (u := -u)
    (by linarith)

private lemma one_lt_abs_props {u : ℝ} (hu : 1 < |u|) :
    u ≠ 0 ∧ u - 1 ≠ 0 ∧ u + 1 ≠ 0 ∧ u ^ 2 - 1 ≠ 0 ∧ u ^ 3 - 1 ≠ 0 ∧
      u ^ 3 + 1 ≠ 0 ∧ 2 * u - 1 ≠ 0 ∧ 0 < u ^ 2 - u + 1 ∧ 0 < u ^ 2 + u + 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; norm_num at hu
  have hu1 : u - 1 ≠ 0 := fun h ↦ by
    have : u = 1 := sub_eq_zero.mp h; rw [this, abs_one] at hu; exact lt_irrefl 1 hu
  have hup1 : u + 1 ≠ 0 := fun h ↦ by
    have hu' : u = -1 := eq_neg_of_add_eq_zero_left h; rw [hu', abs_neg, abs_one] at hu
    exact lt_irrefl 1 hu
  have hu21 : u ^ 2 - 1 ≠ 0 := by
    rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring]; exact mul_ne_zero hu1 hup1
  have hq1 : 0 < u ^ 2 - u + 1 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hq2 : 0 < u ^ 2 + u + 1 := by nlinarith [sq_nonneg (u + 1 / 2)]
  have hu31 : u ^ 3 - 1 ≠ 0 := by
    rw [show u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) by ring]; exact mul_ne_zero hu1 hq2.ne'
  have hu3p1 : u ^ 3 + 1 ≠ 0 := by
    rw [show u ^ 3 + 1 = (u + 1) * (u ^ 2 - u + 1) by ring]; exact mul_ne_zero hup1 hq1.ne'
  have h2u1 : 2 * u - 1 ≠ 0 := fun h ↦ by
    have hu' : u = 1 / 2 := by linarith
    rw [hu'] at hu; norm_num at hu
  exact ⟨hu0, hu1, hup1, hu21, hu31, hu3p1, h2u1, hq1, hq2⟩

private lemma hasDerivAt_arctan_sqrt_three_div_two_mul_sub_one {u : ℝ} (hu : 2 * u - 1 ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ arctan (√3 / (2 * x - 1))) (-√3 / (2 * (u ^ 2 - u + 1))) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
  have hquot : HasDerivAt (fun x : ℝ ↦ √3 / (2 * x - 1)) (-(√3 * 2) / (2 * u - 1) ^ 2) u := by
    simpa using (hasDerivAt_const u √3).fun_div hlin hu
  refine hquot.arctan.congr_deriv ?_
  have hs3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  have hq_pos : 0 < u ^ 2 - u + 1 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have h1 : 1 + (√3 / (2 * u - 1)) ^ 2 = 4 * (u ^ 2 - u + 1) / (2 * u - 1) ^ 2 := by
    rw [div_pow, hs3, one_add_div (pow_ne_zero 2 hu)]; ring
  rw [h1, one_div, inv_div, div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (by norm_num) hq_pos.ne') (pow_ne_zero 2 hu))
    (mul_ne_zero (by norm_num) hq_pos.ne')]; ring

private lemma hasDerivAt_log_cubic_ratio {u : ℝ} (hup1 : u + 1 ≠ 0) (hu3p1 : u ^ 3 + 1 ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ log ((x ^ 3 + 1) / (x + 1) ^ 3)) (3 * (u - 1) / (u ^ 3 + 1)) u := by
  have hn : HasDerivAt (fun x : ℝ ↦ x ^ 3 + 1) (3 * u ^ 2) u := by
    simpa using (hasDerivAt_pow 3 u).add_const 1
  have hd : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 3) (3 * (u + 1) ^ 2) u := by
    simpa using ((hasDerivAt_id u).add_const 1).fun_pow 3
  refine ((hn.fun_div hd (pow_ne_zero 3 hup1)).log
    (div_ne_zero hu3p1 (pow_ne_zero 3 hup1))).congr_deriv ?_; field

private lemma hasDerivAt_paramZ {u : ℝ} (hu3p1 : u ^ 3 + 1 ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 27 * x ^ 3 / (x ^ 3 + 1) ^ 2)
      (-81 * u ^ 2 * (u ^ 3 - 1) / (u ^ 3 + 1) ^ 3) u := by
  have hn : HasDerivAt (fun x : ℝ ↦ 27 * x ^ 3) (27 * (3 * u ^ 2)) u :=
    (hasDerivAt_pow 3 u).const_mul 27
  have hd : HasDerivAt (fun x : ℝ ↦ (x ^ 3 + 1) ^ 2) (2 * (u ^ 3 + 1) * (3 * u ^ 2)) u := by
    simpa [mul_assoc] using ((hasDerivAt_pow 3 u).add_const 1).fun_pow 2
  refine (hn.fun_div hd (pow_ne_zero 2 hu3p1)).congr_deriv ?_; field

private lemma tendsto_sqrt_three_div_two_mul_sub_one {l : Filter ℝ} (hne : ∀ᶠ x in l, x ≠ 0)
    (hinv : Tendsto (fun x : ℝ ↦ x⁻¹) l (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ √3 / (2 * x - 1)) l (𝓝 0) := by
  have ht := (hinv.const_mul √3).div ((tendsto_const_nhds (x := (2 : ℝ))).sub hinv) (by norm_num)
  norm_num at ht; exact ht.congr' (hne.mono fun x hx ↦ by dsimp only [Pi.div_apply]; field)

/-- Triple-angle arctangent identity valid on `(-∞, -1) ∪ (1, ∞)`. -/
theorem arctan_triple_cubicBinomial {u : ℝ} (hu : 1 < |u|) :
    arctan ((u + 1) / (√3 * (u - 1))) -
        arctan ((u ^ 2 - 4 * u + 1) / (√3 * (u ^ 2 - 1))) =
      3 * arctan (√3 / (2 * u - 1)) := by
  let Δ : ℝ → ℝ := fun x ↦ arctan ((x + 1) / (√3 * (x - 1))) -
    arctan ((x ^ 2 - 4 * x + 1) / (√3 * (x ^ 2 - 1))) - 3 * arctan (√3 / (2 * x - 1))
  have hs3_ne : (√3 : ℝ) ≠ 0 := by positivity
  have hs3_sq : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  have hΔ_deriv : ∀ x : ℝ, 1 < |x| → HasDerivAt Δ 0 x := fun x hx ↦ by
    obtain ⟨_, hx1, _, hx21, _, _, h2x1, hq_pos, _⟩ := one_lt_abs_props hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y + 1) / (√3 * (y - 1)))
        (-2 * √3 / (√3 * (x - 1)) ^ 2) x := by
      have hd : HasDerivAt (fun y : ℝ ↦ √3 * (y - 1)) √3 x := by
        simpa using ((hasDerivAt_id x).sub_const 1).const_mul √3
      refine (((hasDerivAt_id x).add_const 1).fun_div hd (mul_ne_zero hs3_ne hx1)).congr_deriv ?_
      simp only [id_eq]; field
    have hd2 : HasDerivAt (fun y : ℝ ↦ (y ^ 2 - 4 * y + 1) / (√3 * (y ^ 2 - 1)))
        (4 * √3 * (x ^ 2 - x + 1) / (√3 * (x ^ 2 - 1)) ^ 2) x := by
      have hn : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 4 * y + 1) (2 * x - 4) x := by
        simpa using ((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul 4)).add_const 1
      have hd : HasDerivAt (fun y : ℝ ↦ √3 * (y ^ 2 - 1)) (√3 * (2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).sub_const 1).const_mul √3
      refine (hn.fun_div hd (mul_ne_zero hs3_ne hx21)).congr_deriv ?_; field
    refine ((hd1.arctan.fun_sub hd2.arctan).fun_sub
      ((hasDerivAt_arctan_sqrt_three_div_two_mul_sub_one h2x1).const_mul 3)).congr_deriv ?_
    rw [show 1 + ((x + 1) / (√3 * (x - 1))) ^ 2 = 4 * (x ^ 2 - x + 1) / (3 * (x - 1) ^ 2) by
        rw [div_pow, mul_pow, hs3_sq]; field,
      show 1 + ((x ^ 2 - 4 * x + 1) / (√3 * (x ^ 2 - 1))) ^ 2 =
        4 * (x ^ 2 - x + 1) ^ 2 / (3 * (x ^ 2 - 1) ^ 2) by
        rw [div_pow, mul_pow, hs3_sq]; field,
      mul_pow, mul_pow, hs3_sq]
    have hq_ne : x ^ 2 - x + 1 ≠ 0 := hq_pos.ne'; field
  have hΔ_lim : ∀ l : Filter ℝ, (∀ᶠ x in l, x ≠ 0) →
      Tendsto (fun x : ℝ ↦ x⁻¹) l (𝓝 0) → Tendsto Δ l (𝓝 0) := fun l hne hinv ↦ by
    have h1 : Tendsto (fun x : ℝ ↦ (x + 1) / (√3 * (x - 1))) l (𝓝 (1 / √3)) := by
      have ht := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).div
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul √3) (by norm_num [hs3_ne])
      rw [add_zero, sub_zero, mul_one] at ht
      exact ht.congr' (hne.mono fun x hx ↦ by dsimp only [Pi.div_apply]; field)
    have h2 : Tendsto (fun x : ℝ ↦ (x ^ 2 - 4 * x + 1) / (√3 * (x ^ 2 - 1))) l (𝓝 (1 / √3)) := by
      have ht := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 4)).add
        (hinv.pow 2)).div
        (((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.pow 2)).const_mul √3) (by norm_num [hs3_ne])
      rw [mul_zero, sub_zero, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, sub_zero, mul_one] at ht
      exact ht.congr' (hne.mono fun x hx ↦ by dsimp only [Pi.div_apply]; field)
    have ht := (((continuous_arctan.tendsto (1 / √3)).comp h1).sub
      ((continuous_arctan.tendsto (1 / √3)).comp h2)).sub (by
      simpa using ((continuous_arctan.tendsto 0).comp
        (tendsto_sqrt_three_div_two_mul_sub_one hne hinv)).const_mul 3)
    rw [sub_self, sub_zero] at ht; exact ht
  have hzero : Δ u = 0 := by
    rcases lt_or_gt_of_ne (one_lt_abs_props hu).1 with hneg | hpos
    · exact eq_of_hasDerivAt_zero_Iio (a := -1)
        (fun x hx ↦ hΔ_deriv x (by rw [abs_of_neg (by linarith)]; linarith))
        (hΔ_lim atBot (eventually_lt_atBot 0 |>.mono fun _ h ↦ h.ne) tendsto_inv_atBot_zero)
        (by rw [abs_of_neg hneg] at hu; linarith)
    · exact eq_of_hasDerivAt_zero_Ioi (a := 1)
        (fun x hx ↦ hΔ_deriv x (by rw [abs_of_pos (by linarith)]; exact hx))
        (hΔ_lim atTop (eventually_gt_atTop 0 |>.mono fun _ h ↦ h.ne') tendsto_inv_atTop_zero)
        (by rw [abs_of_pos hpos] at hu; exact hu)
  dsimp only [Δ] at hzero; linarith

private lemma param_denom_pos_L1 {u t : ℝ} (hu : 1 < |u|) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (u + 1) ^ 2 - 3 * u * t := by
  obtain ⟨hu0, _, hup1, _, _, _, _, hq1, _⟩ := one_lt_abs_props hu
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · linarith [sq_pos_of_ne_zero hup1,
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (by linarith : 0 ≤ -u)) ht.1]
  · have hu1 : 1 < u := by rwa [abs_of_pos hpos] at hu
    linarith [hq1, show 3 * u * t ≤ 3 * u by nlinarith [ht.2],
      show (u + 1) ^ 2 - 3 * u = u ^ 2 - u + 1 by ring]

private lemma param_denom_pos_Q {u : ℝ} (hu : 1 < |u|) (t : ℝ) :
    0 < 9 * u ^ 2 * t ^ 2 + 3 * u * (u ^ 2 - 4 * u + 1) * t + (u ^ 2 - u + 1) ^ 2 := by
  have h2 : 0 < 3 * ((u ^ 2 - 1) / 2) ^ 2 := by
    have : u ^ 2 - 1 ≠ 0 := (one_lt_abs_props hu).2.2.2.1; positivity
  linarith [sq_nonneg (3 * u * t + (u ^ 2 - 4 * u + 1) / 2),
    show 9 * u ^ 2 * t ^ 2 + 3 * u * (u ^ 2 - 4 * u + 1) * t + (u ^ 2 - u + 1) ^ 2 =
      (3 * u * t + (u ^ 2 - 4 * u + 1) / 2) ^ 2 + 3 * ((u ^ 2 - 1) / 2) ^ 2 by ring]

/-- Exact unit-interval rational integral evaluation for `z(u) = 27 * u ^ 3 / (u ^ 3 + 1) ^ 2`
whenever `1 < |u|`. -/
theorem intervalIntegral_cubicBinomial_rational {u : ℝ} (hu : 1 < |u|) :
    ∫ t in (0 : ℝ)..1,
        (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) * (1 - t) ^ 2 /
          (1 - (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) * t * (1 - t) ^ 2) =
      u / (u ^ 3 - 1) *
        (2 * √3 * (u + 1) * arctan (√3 / (2 * u - 1)) +
          (u - 1) * log ((u ^ 3 + 1) / (u + 1) ^ 3)) := by
  obtain ⟨_, hu1, hup1, hu21, hu31, hu3p1, _, hq1, hq2⟩ := one_lt_abs_props hu
  let L1 : ℝ → ℝ := fun t ↦ (u + 1) ^ 2 - 3 * u * t
  let Q : ℝ → ℝ := fun t ↦
    9 * u ^ 2 * t ^ 2 + 3 * u * (u ^ 2 - 4 * u + 1) * t + (u ^ 2 - u + 1) ^ 2
  let X : ℝ → ℝ := fun t ↦ (6 * u * t + u ^ 2 - 4 * u + 1) / (√3 * (u ^ 2 - 1))
  let H : ℝ → ℝ := fun t ↦
    (-(u ^ 2 - u + 1) * log (L1 t) - (u + 1) ^ 2 * log (Q t)) / (3 * (u ^ 2 + u + 1)) +
      (2 * √3 / 3) * (u * (u + 1) / (u ^ 3 - 1)) * arctan (X t)
  have hs3_ne : (√3 : ℝ) ≠ 0 := by positivity
  have hs3_sq : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt H (27 * u ^ 3 * (1 - t) ^ 2 / (L1 t * Q t)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hL1_ne : L1 t ≠ 0 := (param_denom_pos_L1 hu ht).ne'
    have hQ_ne : Q t ≠ 0 := (param_denom_pos_Q hu t).ne'
    have hL1_d : HasDerivAt L1 (-3 * u) t := by
      simpa [L1] using (hasDerivAt_const t _).fun_sub ((hasDerivAt_id t).const_mul (3 * u))
    have hQ_d : HasDerivAt Q (18 * u ^ 2 * t + 3 * u * (u ^ 2 - 4 * u + 1)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 9 * u ^ 2 * s ^ 2) (9 * u ^ 2 * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (9 * u ^ 2)
      have h2 : HasDerivAt (fun s : ℝ ↦ 3 * u * (u ^ 2 - 4 * u + 1) * s)
          (3 * u * (u ^ 2 - 4 * u + 1)) t := by
        simpa using (hasDerivAt_id t).const_mul (3 * u * (u ^ 2 - 4 * u + 1))
      refine ((h1.fun_add h2).add_const ((u ^ 2 - u + 1) ^ 2)).congr_deriv ?_; ring
    have hX_d : HasDerivAt X (6 * u / (√3 * (u ^ 2 - 1))) t :=
      (by simpa [add_sub_assoc, add_assoc] using
        ((((hasDerivAt_id t).const_mul (6 * u)).add_const (u ^ 2)).sub_const (4 * u)).add_const 1 :
        HasDerivAt (fun s : ℝ ↦ 6 * u * s + u ^ 2 - 4 * u + 1) (6 * u) t).div_const _
    refine ((((hL1_d.log hL1_ne).const_mul (-(u ^ 2 - u + 1))).fun_sub
      ((hQ_d.log hQ_ne).const_mul ((u + 1) ^ 2))).div_const (3 * (u ^ 2 + u + 1)) |>.fun_add
      (hX_d.arctan.const_mul _)).congr_deriv ?_
    have hX2 : 1 + X t ^ 2 = 4 * Q t / (3 * (u ^ 2 - 1) ^ 2) := by
      dsimp only [X, Q]; rw [div_pow, mul_pow, hs3_sq]; field
    have hlog_simp : (-(u ^ 2 - u + 1) * (-3 * u / L1 t) - (u + 1) ^ 2 *
        ((18 * u ^ 2 * t + 3 * u * (u ^ 2 - 4 * u + 1)) / Q t)) / (3 * (u ^ 2 + u + 1)) =
        ((u ^ 2 - u + 1) * u * Q t -
          (u + 1) ^ 2 * (6 * u ^ 2 * t + u * (u ^ 2 - 4 * u + 1)) * L1 t) /
          ((u ^ 2 + u + 1) * L1 t * Q t) := by
      rw [div_eq_div_iff (mul_ne_zero (by norm_num) hq2.ne')
        (mul_ne_zero (mul_ne_zero hq2.ne' hL1_ne) hQ_ne)]; field_simp [hL1_ne, hQ_ne]; ring
    have hatan_simp : (2 * √3 / 3) * (u * (u + 1) / (u ^ 3 - 1)) *
        (1 / (1 + X t ^ 2) * (6 * u / (√3 * (u ^ 2 - 1)))) =
        3 * u ^ 2 * (u + 1) ^ 2 * L1 t / ((u ^ 2 + u + 1) * L1 t * Q t) := by
      rw [hX2, show u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) by ring]
      field_simp [hs3_ne, hu1, hup1, hu21, hq2.ne', hL1_ne, hQ_ne]; ring
    rw [hlog_simp, hatan_simp, ← add_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hq2.ne' hL1_ne) hQ_ne) (mul_ne_zero hL1_ne hQ_ne)]
    dsimp only [L1, Q]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ 27 * u ^ 3 * (1 - t) ^ 2 / (L1 t * Q t))
      volume 0 1 := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le zero_le_one]; exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
      mul_ne_zero (param_denom_pos_L1 hu ht).ne' (param_denom_pos_Q hu t).ne')
  have hcongr : (∫ t in (0 : ℝ)..1, (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) * (1 - t) ^ 2 /
        (1 - (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) * t * (1 - t) ^ 2)) =
      ∫ t in (0 : ℝ)..1, 27 * u ^ 3 * (1 - t) ^ 2 / (L1 t * Q t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hden_ne : L1 t * Q t ≠ 0 :=
        mul_ne_zero (param_denom_pos_L1 hu ht).ne' (param_denom_pos_Q hu t).ne'
      rw [← show (u ^ 3 + 1) ^ 2 - 27 * u ^ 3 * t * (1 - t) ^ 2 = L1 t * Q t by
        dsimp only [L1, Q]; ring]; field
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp only [H]
  rw [show L1 1 = u ^ 2 - u + 1 by dsimp only [L1]; ring,
    show L1 0 = (u + 1) ^ 2 by dsimp only [L1]; ring,
    show Q 1 = (u + 1) ^ 2 * (u ^ 2 - u + 1) by dsimp only [Q]; ring,
    show Q 0 = (u ^ 2 - u + 1) ^ 2 by dsimp only [Q]; ring,
    show X 1 = (u + 1) / (√3 * (u - 1)) by dsimp only [X]; field,
    show X 0 = (u ^ 2 - 4 * u + 1) / (√3 * (u ^ 2 - 1)) by dsimp only [X]; ring,
    log_mul (sq_pos_of_ne_zero hup1).ne' hq1.ne', log_pow, log_pow]; push_cast
  have hlog_eq : log ((u ^ 3 + 1) / (u + 1) ^ 3) = log (u ^ 2 - u + 1) - 2 * log (u + 1) := by
    rw [show (u ^ 3 + 1) / (u + 1) ^ 3 = (u ^ 2 - u + 1) / (u + 1) ^ 2 by field,
      log_div hq1.ne' (sq_pos_of_ne_zero hup1).ne', log_pow]; push_cast; rfl
  have harc : (2 * √3 / 3) * (u * (u + 1) / (u ^ 3 - 1)) * arctan ((u + 1) / (√3 * (u - 1))) -
      (2 * √3 / 3) * (u * (u + 1) / (u ^ 3 - 1)) *
        arctan ((u ^ 2 - 4 * u + 1) / (√3 * (u ^ 2 - 1))) =
      u / (u ^ 3 - 1) * (2 * √3 * (u + 1) * arctan (√3 / (2 * u - 1))) := by
    rw [← mul_sub, arctan_triple_cubicBinomial hu]; ring
  have hlog : (-(u ^ 2 - u + 1) * log (u ^ 2 - u + 1) -
        (u + 1) ^ 2 * (2 * log (u + 1) + log (u ^ 2 - u + 1))) / (3 * (u ^ 2 + u + 1)) -
      (-(u ^ 2 - u + 1) * (2 * log (u + 1)) - (u + 1) ^ 2 * (2 * log (u ^ 2 - u + 1))) /
        (3 * (u ^ 2 + u + 1)) =
      u / (u ^ 3 - 1) * ((u - 1) * log ((u ^ 3 + 1) / (u + 1) ^ 3)) := by
    rw [hlog_eq, show u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) by ring]; field
  linarith [harc, hlog]

private lemma cbrt_three_add_two_sqrt_two_gt_one : 1 < signedCbrt (3 + 2 * √2) := by
  rw [← signedCbrt_one, signedCbrt_lt_signedCbrt_iff]
  linarith [sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

private lemma neg_endpoint_abs_gt_one : 1 < |-signedCbrt (3 + 2 * √2)| := by
  have h := cbrt_three_add_two_sqrt_two_gt_one; rw [abs_of_neg (by linarith)]; linarith

private lemma abs_paramZ_lt_of_param_cond {u : ℝ}
    (hu : 1 < u ∨ u < -signedCbrt (3 + 2 * √2)) :
    |27 * u ^ 3 / (u ^ 3 + 1) ^ 2| < 27 / 4 := by
  have hcube : 1 < u ^ 3 ∨ u ^ 3 < -(3 + 2 * √2) := by
    rcases hu with h1 | h2
    · refine Or.inl ?_; have h12 : 1 < u ^ 2 := by nlinarith
      nlinarith
    · have hs := (Odd.strictMono_pow (by decide : Odd 3)) h2; dsimp only at hs
      rw [neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num, signedCbrt_pow_three] at hs
      exact Or.inr (by linarith)
  have hden_pos : 0 < (u ^ 3 + 1) ^ 2 := sq_pos_of_ne_zero (by
    rcases hcube with h | h <;> linarith [sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
  have hup : 27 * u ^ 3 / (u ^ 3 + 1) ^ 2 < 27 / 4 := by
    have hsq : 0 < (u ^ 3 - 1) ^ 2 := sq_pos_of_ne_zero (by
      rcases hcube with h | h <;> linarith [sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]; linarith
  have hlow : -(27 / 4 : ℝ) < 27 * u ^ 3 / (u ^ 3 + 1) ^ 2 := by
    rcases hcube with h1 | h2'
    · linarith [show 0 ≤ 27 * u ^ 3 / (u ^ 3 + 1) ^ 2 by positivity]
    · have hpos : 0 < (u ^ 3 + 1) ^ 2 + 4 * u ^ 3 := by
        rw [show (u ^ 3 + 1) ^ 2 + 4 * u ^ 3 = (u ^ 3 + 3 + 2 * √2) * (u ^ 3 + 3 - 2 * √2) by
          ring_nf; rw [sq_sqrt (by norm_num)]; ring]
        exact mul_pos_of_neg_of_neg (by linarith)
          (by linarith [sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
      rw [show -(27 / 4 : ℝ) = (-27) / 4 by ring, div_lt_div_iff₀ (by norm_num) hden_pos]; linarith
  exact abs_lt.mpr ⟨hlow, hup⟩

private lemma one_lt_abs_of_param_cond {u : ℝ}
    (hu : 1 < u ∨ u < -signedCbrt (3 + 2 * √2)) : 1 < |u| := by
  have hs1 := cbrt_three_add_two_sqrt_two_gt_one
  rcases hu with h1 | h2
  · rw [abs_of_pos (by linarith)]; exact h1
  · rw [abs_of_neg (by linarith)]; linarith

/-- Closed-form series evaluation for weight `m = 1` along `z(u) = 27 * u ^ 3 / (u ^ 3 + 1) ^ 2`. -/
theorem hasSum_cubicBinomial_one_param_u {u : ℝ}
    (hu : 1 < u ∨ u < -signedCbrt (3 + 2 * √2)) :
    HasSum (fun k : ℕ ↦ (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) ^ (k + 1) /
        ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      (u / (u ^ 3 - 1) * (2 * √3 * (u + 1) * arctan (√3 / (2 * u - 1)) +
        (u - 1) * log ((u ^ 3 + 1) / (u + 1) ^ 3))) := by
  have hint := hasSum_cubicBinomial_one_integral (abs_paramZ_lt_of_param_cond hu)
  rwa [intervalIntegral_cubicBinomial_rational (one_lt_abs_of_param_cond hu)] at hint

/-- `tsum` form of `Real.hasSum_cubicBinomial_one_param_u`. -/
theorem tsum_cubicBinomial_one_param_u {u : ℝ}
    (hu : 1 < u ∨ u < -signedCbrt (3 + 2 * √2)) :
    (∑' k : ℕ, (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) ^ (k + 1) /
        ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ))) =
      u / (u ^ 3 - 1) * (2 * √3 * (u + 1) * arctan (√3 / (2 * u - 1)) +
        (u - 1) * log ((u ^ 3 + 1) / (u + 1) ^ 3)) :=
  (hasSum_cubicBinomial_one_param_u hu).tsum_eq

private lemma paramZ_at_neg_endpoint :
    let u₀ := -signedCbrt (3 + 2 * √2)
    27 * u₀ ^ 3 / (u₀ ^ 3 + 1) ^ 2 = -27 / 4 := by
  intro u₀
  have hu3 : u₀ ^ 3 = -(3 + 2 * √2) := by
    dsimp only [u₀]; rw [neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num, signedCbrt_pow_three]; ring
  rw [hu3, show (-(3 + 2 * √2) + 1) ^ 2 = 4 * (3 + 2 * √2) by
    ring_nf; rw [sq_sqrt (by norm_num)]; ring]
  have hpos : 0 < 3 + 2 * √2 := by positivity
  field

/-- Conditional convergence of ordered partial sums at `z = -27 / 4` for weight `m = 1`. -/
theorem tendsto_sum_Icc_cubicBinomial_one_neg_twentySeven_div_four :
    let u₀ := -signedCbrt (3 + 2 * √2)
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (-27 / 4 : ℝ) ^ k / ((k : ℝ) * ((3 * k).choose k : ℝ))) atTop
      (𝓝 (u₀ / (u₀ ^ 3 - 1) * (2 * √3 * (u₀ + 1) * arctan (√3 / (2 * u₀ - 1)) +
        (u₀ - 1) * log ((u₀ ^ 3 + 1) / (u₀ + 1) ^ 3)))) := by
  intro u₀
  have hu0_abs : 1 < |u₀| := neg_endpoint_abs_gt_one
  have hz0 := paramZ_at_neg_endpoint; dsimp only at hz0
  have hint_rhs := intervalIntegral_cubicBinomial_rational hu0_abs; rw [hz0] at hint_rhs
  let q : ℝ → ℝ := fun t ↦ (-27 / 4 : ℝ) * t * (1 - t) ^ 2
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, (-27 / 4 : ℝ) ^ k /
      ((k : ℝ) * ((3 * k).choose k : ℝ)) =
      ∫ t in (0 : ℝ)..1, (-27 / 4 * (1 - t) ^ 2) * (1 - q t ^ N) / (1 - q t) := fun N ↦ by
    rw [sum_Icc_one_eq_sum_range_succ]
    simp_rw [Nat.cast_add_one, ← cubicBinomial_beta_term (-27 / 4 : ℝ)]
    rw [← intervalIntegral.integral_finsetSum fun n _ ↦
      (by fun_prop : Continuous _).intervalIntegrable 0 1]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le zero_le_one] at ht
    have hq_nonpos : q t ≤ 0 := by dsimp only [q]; nlinarith [mul_one_sub_sq_nonneg ht]
    have h1mq_pos : 0 < 1 - q t := by linarith
    have hsum : ∑ n ∈ Finset.range N, (-27 / 4 : ℝ) ^ (n + 1) * (t ^ n * (1 - t) ^ (2 * (n + 1))) =
        (-27 / 4 * (1 - t) ^ 2) * ∑ n ∈ Finset.range N, q t ^ n := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [q]; exact cubicBinomial_geom_factor (-27 / 4 : ℝ) t n
    rw [hsum, eq_div_iff h1mq_pos.ne', mul_assoc (-27 / 4 * (1 - t) ^ 2),
      show (∑ n ∈ Finset.range N, q t ^ n) * (1 - q t) = 1 - q t ^ N by
        linarith [geom_sum_mul (q t) N]]
  simp_rw [hpart, ← hint_rhs]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 27 / 2)
    (Eventually.of_forall fun N ↦ ContinuousOn.aestronglyMeasurable (by
      rw [uIoc_of_le zero_le_one]; exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
        have : q t ≤ 0 := by dsimp only [q]; nlinarith [mul_one_sub_sq_nonneg ⟨ht.1.le, ht.2⟩]
        linarith) measurableSet_uIoc)
    (Eventually.of_forall fun N ↦ Eventually.of_forall fun t ht ↦ ?_) intervalIntegrable_const ?_
  · rw [uIoc_of_le zero_le_one] at ht
    have hq_abs : |q t| ≤ 1 := abs_le.mpr ⟨by
      dsimp only [q]
      linarith [mul_one_sub_sq_le_four_div_twentySeven (t := t) (by linarith [ht.2])],
      by dsimp only [q]; nlinarith [mul_one_sub_sq_nonneg ⟨ht.1.le, ht.2⟩]⟩
    have hnum_abs : |1 - q t ^ N| ≤ 2 := (abs_sub 1 (q t ^ N)).trans (by
      rw [abs_one, abs_pow]; linarith [pow_le_one₀ (abs_nonneg (q t)) hq_abs (n := N)])
    have h1mt : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hden_ge : 1 ≤ 1 - q t := by
      dsimp only [q]; nlinarith [mul_one_sub_sq_nonneg ⟨ht.1.le, ht.2⟩]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 - q t), abs_mul]
    calc |-27 / 4 * (1 - t) ^ 2| * |1 - q t ^ N| / (1 - q t) ≤ ((27 / 4 : ℝ) * 1) * 2 / 1 := by
          refine div_le_div₀ (by positivity) (mul_le_mul ?_ hnum_abs (abs_nonneg _) (by norm_num))
            (by norm_num) hden_ge
          rw [abs_mul, show (-27 / 4 : ℝ) = -(27 / 4) by norm_num, abs_neg,
            abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg (1 - t))]; gcongr
      _ = 27 / 2 := by norm_num
  · filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 1 / 3 by rw [ae_iff]; simp [measure_singleton]]
      with t ht_ne ht
    rw [uIoc_of_le zero_le_one] at ht
    have hq_lt : |q t| < 1 := by
      dsimp only [q]
      rw [abs_mul, abs_mul, show (-27 / 4 : ℝ) = -(27 / 4) by norm_num, abs_neg,
        abs_of_nonneg (by norm_num), abs_of_pos ht.1, abs_of_nonneg (sq_nonneg (1 - t)), mul_assoc]
      linarith [mul_one_sub_sq_lt_four_div_twentySeven (t := t) (by linarith [ht.2]) ht_ne]
    convert (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq_lt)).const_mul
      (-27 / 4 * (1 - t) ^ 2)).div_const (1 - q t) using 2; dsimp only [q]; ring

/-! ### Part 3: Batir's Closed Form, Weight `m = 0`, and Two-Parameter Identities -/

/-- Batir's cube-root parameter `signedCbrt ((27 - 2 * z + 3 * √(81 - 12 * z)) / (2 * z))`. -/
noncomputable def batirPhi (z : ℝ) : ℝ := signedCbrt ((27 - 2 * z + 3 * √(81 - 12 * z)) / (2 * z))

/-- Definitional expansion of `Real.batirPhi`. -/
theorem batirPhi_def (z : ℝ) :
    batirPhi z = signedCbrt ((27 - 2 * z + 3 * √(81 - 12 * z)) / (2 * z)) := rfl

@[simp, grind =] theorem batirPhi_zero : batirPhi 0 = 0 := by simp [batirPhi_def]

/-- Rational cube identity for `Real.batirPhi` on `[-27 / 4, 27 / 4] \ {0}`. -/
theorem batirPhi_pow_three_eq {z : ℝ} (hz : z ∈ Icc (-27 / 4 : ℝ) (27 / 4)) (hz0 : z ≠ 0) :
    √(81 - 12 * z) ≠ 9 ∧ batirPhi z ^ 3 = (9 + √(81 - 12 * z)) / (9 - √(81 - 12 * z)) := by
  set s : ℝ := √(81 - 12 * z); have hs_sq : s ^ 2 = 81 - 12 * z := sq_sqrt (by linarith [hz.2])
  have hs_ne9 : s ≠ 9 := fun hs9 ↦ hz0 (by linarith [show s ^ 2 = 81 by rw [hs9]; norm_num])
  refine ⟨hs_ne9, ?_⟩; rw [batirPhi_def, signedCbrt_pow_three]
  have h9ps : 9 + s ≠ 0 := by linarith [sqrt_nonneg (81 - 12 * z)]
  have h9ms : 9 - s ≠ 0 := sub_ne_zero.mpr hs_ne9.symm
  rw [show (27 - 2 * z + 3 * s) / (2 * z) = (6 * (27 - 2 * z + 3 * s)) / (12 * z) by ring,
    show 6 * (27 - 2 * z + 3 * s) = (9 + s) ^ 2 by linarith [hs_sq],
    show 12 * z = (9 - s) * (9 + s) by linarith [hs_sq]]; field

/-- Inversion identity for `Real.batirPhi` on `[-27 / 4, 27 / 4] \ {0}`. -/
theorem twentySeven_mul_batirPhi_cube_div {z : ℝ} (hz : z ∈ Icc (-27 / 4 : ℝ) (27 / 4))
    (hz0 : z ≠ 0) : 27 * batirPhi z ^ 3 / (batirPhi z ^ 3 + 1) ^ 2 = z := by
  obtain ⟨hs_ne9, hcube⟩ := batirPhi_pow_three_eq hz hz0; set s : ℝ := √(81 - 12 * z)
  have h9ms : 9 - s ≠ 0 := sub_ne_zero.mpr hs_ne9.symm
  rw [hcube, show 27 * ((9 + s) / (9 - s)) / ((9 + s) / (9 - s) + 1) ^ 2 = (81 - s ^ 2) / 12 by
    field, sq_sqrt (by linarith [hz.2])]; ring

/-- Range bounds for `Real.batirPhi` on `[-27 / 4, 27 / 4] \ {0}`. -/
theorem batirPhi_bounds {z : ℝ} (hz : z ∈ Icc (-27 / 4 : ℝ) (27 / 4)) (hz0 : z ≠ 0) :
    (0 < z → 1 ≤ batirPhi z) ∧ (z < 0 → batirPhi z ≤ -signedCbrt (3 + 2 * √2)) := by
  obtain ⟨_, hcube⟩ := batirPhi_pow_three_eq hz hz0
  set s : ℝ := √(81 - 12 * z); have hs_sq : s ^ 2 = 81 - 12 * z := sq_sqrt (by linarith [hz.2])
  constructor
  · intro hz_pos; have hs_lt9 : s < 9 := by nlinarith [sqrt_nonneg (81 - 12 * z)]
    rw [← signedCbrt_one, ← signedCbrt_cube (batirPhi z), signedCbrt_le_signedCbrt_iff, hcube,
      le_div_iff₀ (by linarith)]; linarith [sqrt_nonneg (81 - 12 * z)]
  · intro hz_neg; have hs_gt9 : 9 < s := by nlinarith [sqrt_nonneg (81 - 12 * z)]
    have hs_le : s ≤ 9 * √2 := by
      have : s ^ 2 ≤ (9 * √2) ^ 2 := by rw [hs_sq, mul_pow, sq_sqrt (by norm_num)]; linarith [hz.1]
      nlinarith [sqrt_nonneg (81 - 12 * z), sqrt_nonneg 2]
    have hcube_le : batirPhi z ^ 3 ≤ -(3 + 2 * √2) := by
      have hrew : (9 + s) / (9 - s) = -(1 + 18 / (s - 9)) := by
        have h9ms : 9 - s ≠ 0 := by linarith
        field
      have hs2 : 0 < √2 - 1 := by
        have : 1 < √2 := by rw [← sqrt_one]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      have hdiv_ge := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 18)
        (by linarith : 0 < s - 9) (by linarith : s - 9 ≤ 9 * (√2 - 1))
      have hid : 1 + 18 / (9 * (√2 - 1)) = 3 + 2 * √2 := by
        have hsq2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
        field_simp [hs2.ne']; nlinarith [hsq2]
      rw [hcube, hrew]; linarith
    rwa [← signedCbrt_cube (batirPhi z), ← signedCbrt_neg, signedCbrt_le_signedCbrt_iff]

/-- Left-inverse property of `Real.batirPhi` on `1 ≤ u ∨ u < -1`. -/
theorem batirPhi_param_u {u : ℝ} (hu : 1 ≤ u ∨ u < -1) :
    batirPhi (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) = u := by
  have hu0 : u ≠ 0 := by rcases hu with h | h <;> linarith
  have hu3p1 : u ^ 3 + 1 ≠ 0 := by
    rcases hu with h | h
    · have : 1 ≤ u ^ 3 := one_le_pow₀ h; linarith
    · have : u ^ 3 < -1 := by nlinarith [sq_nonneg u]
      linarith
  have hratio_nn : 0 ≤ 9 * (u ^ 3 - 1) / (u ^ 3 + 1) := by
    rcases hu with h | h
    · have : 1 ≤ u ^ 3 := one_le_pow₀ h; exact div_nonneg (by linarith) (by linarith)
    · have : u ^ 3 < -1 := by nlinarith [sq_nonneg u]
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
  have hs_eq : √(81 - 12 * (27 * u ^ 3 / (u ^ 3 + 1) ^ 2)) = 9 * (u ^ 3 - 1) / (u ^ 3 + 1) := by
    rw [show 81 - 12 * (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) =
      (9 * (u ^ 3 - 1) / (u ^ 3 + 1)) ^ 2 by field, sqrt_sq hratio_nn]
  suffices h : (27 - 2 * (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) +
      3 * √(81 - 12 * (27 * u ^ 3 / (u ^ 3 + 1) ^ 2))) /
      (2 * (27 * u ^ 3 / (u ^ 3 + 1) ^ 2)) = u ^ 3 by rw [batirPhi_def, h, signedCbrt_cube]
  rw [hs_eq]; field

private lemma hasDerivAt_G_sq {u : ℝ} (hu3p1 : u ^ 3 + 1 ≠ 0) (hup1 : u + 1 ≠ 0)
    (h2u1 : 2 * u - 1 ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 6 * arctan (√3 / (2 * x - 1)) ^ 2 -
        1 / 2 * log ((x ^ 3 + 1) / (x + 1) ^ 3) ^ 2)
      (-6 * √3 / (u ^ 2 - u + 1) * arctan (√3 / (2 * u - 1)) -
        3 * (u - 1) / (u ^ 3 + 1) * log ((u ^ 3 + 1) / (u + 1) ^ 3)) u := by
  have ha := ((hasDerivAt_arctan_sqrt_three_div_two_mul_sub_one h2u1).fun_pow 2).const_mul 6
  have hl := ((hasDerivAt_log_cubic_ratio hup1 hu3p1).fun_pow 2).const_mul (1 / 2 : ℝ)
  refine (ha.fun_sub hl).congr_deriv ?_
  have hq : u ^ 2 - u + 1 ≠ 0 := by nlinarith [sq_nonneg (u - 1 / 2)]
  field

private lemma hasDerivAt_S2_paramZ {u : ℝ} (hu : 1 < u ∨ u < -signedCbrt (3 + 2 * √2)) :
    HasDerivAt (fun x : ℝ ↦ ∑' k : ℕ, (27 * x ^ 3 / (x ^ 3 + 1) ^ 2) ^ (k + 1) /
        ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      (-6 * √3 / (u ^ 2 - u + 1) * arctan (√3 / (2 * u - 1)) -
        3 * (u - 1) / (u ^ 3 + 1) * log ((u ^ 3 + 1) / (u + 1) ^ 3)) u := by
  obtain ⟨hu0, hu1, hup1, _, hu31, hu3p1, _, hq1, _⟩ :=
    one_lt_abs_props (one_lt_abs_of_param_cond hu)
  set z : ℝ := 27 * u ^ 3 / (u ^ 3 + 1) ^ 2
  have hz_ne : z ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu0)) (pow_ne_zero 2 hu3p1)
  refine ((hasDerivAt_tsum_cubicBinomial_sq (abs_paramZ_lt_of_param_cond hu)).comp u
    (hasDerivAt_paramZ hu3p1)).congr_deriv ?_
  have hs1 : z * ∑' k : ℕ, z ^ k / ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ)) =
      ∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ)) := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ']; ring
  rw [show (∑' k : ℕ, z ^ k / ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ))) *
      (-81 * u ^ 2 * (u ^ 3 - 1) / (u ^ 3 + 1) ^ 3) =
      (z * ∑' k : ℕ, z ^ k / ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ))) *
        ((-81 * u ^ 2 * (u ^ 3 - 1) / (u ^ 3 + 1) ^ 3) / z) by field,
    hs1, tsum_cubicBinomial_one_param_u hu]
  dsimp only [z]; rw [show u ^ 3 + 1 = (u + 1) * (u ^ 2 - u + 1) by ring]; field

private lemma tsum_cubicBinomial_sq_param_u_open {u : ℝ}
    (hu : 1 < u ∨ u < -signedCbrt (3 + 2 * √2)) :
    (∑' k : ℕ, (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) ^ (k + 1) /
        ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))) =
      6 * arctan (√3 / (2 * u - 1)) ^ 2 - 1 / 2 * log ((u ^ 3 + 1) / (u + 1) ^ 3) ^ 2 := by
  let S₂ : ℝ → ℝ := fun z ↦
    ∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))
  let G : ℝ → ℝ := fun x ↦
    6 * arctan (√3 / (2 * x - 1)) ^ 2 - 1 / 2 * log ((x ^ 3 + 1) / (x + 1) ^ 3) ^ 2
  let D : ℝ → ℝ := fun x ↦ S₂ (27 * x ^ 3 / (x ^ 3 + 1) ^ 2) - G x
  have hS₂_cont0 : ContinuousAt S₂ 0 :=
    continuousOn_tsum_cubicBinomial_sq.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hD_lim : ∀ l : Filter ℝ, (∀ᶠ x in l, x ≠ 0) →
      Tendsto (fun x : ℝ ↦ x⁻¹) l (𝓝 0) → Tendsto D l (𝓝 0) := fun l hne hinv ↦ by
    have hz : Tendsto (fun x : ℝ ↦ 27 * x ^ 3 / (x ^ 3 + 1) ^ 2) l (𝓝 0) := by
      have ht := ((hinv.pow 3).const_mul 27).div
        ((((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 3))).pow 2) (by norm_num)
      rw [show (0 : ℝ) ^ 3 = 0 by norm_num, mul_zero, add_zero, one_pow, zero_div] at ht
      exact ht.congr' (hne.mono fun x hx ↦ by dsimp only [Pi.div_apply]; field)
    have hl : Tendsto (fun x : ℝ ↦ (x ^ 3 + 1) / (x + 1) ^ 3) l (𝓝 1) := by
      have ht := ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 3)).div
        (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow 3) (by norm_num)
      norm_num at ht; exact ht.congr' (hne.mono fun x hx ↦ by dsimp only [Pi.div_apply]; field)
    have hF := hS₂_cont0.tendsto.comp hz; rw [Function.comp_def, show S₂ 0 = 0 by simp [S₂]] at hF
    have hG : Tendsto G l (𝓝 0) := by
      have h1 := (((continuous_arctan.tendsto 0).comp
        (tendsto_sqrt_three_div_two_mul_sub_one hne hinv)).pow 2).const_mul 6
      have h2 := (((continuousAt_log (by norm_num)).tendsto.comp hl).pow 2).const_mul (1 / 2 : ℝ)
      simpa [G, arctan_zero, log_one] using h1.sub h2
    simpa [D] using hF.sub hG
  have hD_deriv : ∀ x : ℝ, (1 < x ∨ x < -signedCbrt (3 + 2 * √2)) → HasDerivAt D 0 x := by
    intro x hx
    obtain ⟨_, _, hup1, _, _, hu3p1, h2u1, _, _⟩ := one_lt_abs_props (one_lt_abs_of_param_cond hx)
    simpa [D, S₂, G, sub_self] using
      (hasDerivAt_S2_paramZ hx).fun_sub (hasDerivAt_G_sq hu3p1 hup1 h2u1)
  rcases hu with hu_gt | hu_lt
  · exact sub_eq_zero.mp (eq_of_hasDerivAt_zero_Ioi (a := 1) (fun x hx ↦ hD_deriv x (Or.inl hx))
      (hD_lim atTop (eventually_gt_atTop 0 |>.mono fun _ h ↦ h.ne') tendsto_inv_atTop_zero) hu_gt)
  · exact sub_eq_zero.mp (eq_of_hasDerivAt_zero_Iio (a := -signedCbrt (3 + 2 * √2))
      (fun x hx ↦ hD_deriv x (Or.inr hx))
      (hD_lim atBot (eventually_lt_atBot 0 |>.mono fun _ h ↦ h.ne) tendsto_inv_atBot_zero) hu_lt)

private lemma S2_endpoint_limit_eq {u₀ : ℝ} {s : Set ℝ} (hl : (𝓝[s] u₀).NeBot)
    (hs_mem : ∀ x ∈ s, |27 * x ^ 3 / (x ^ 3 + 1) ^ 2| ≤ 27 / 4)
    (hs_eq : ∀ x ∈ s, (∑' k : ℕ, (27 * x ^ 3 / (x ^ 3 + 1) ^ 2) ^ (k + 1) /
        ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))) =
      6 * arctan (√3 / (2 * x - 1)) ^ 2 - 1 / 2 * log ((x ^ 3 + 1) / (x + 1) ^ 3) ^ 2)
    (hz_cont : ContinuousAt (fun x : ℝ ↦ 27 * x ^ 3 / (x ^ 3 + 1) ^ 2) u₀)
    (hz_mem : |27 * u₀ ^ 3 / (u₀ ^ 3 + 1) ^ 2| ≤ 27 / 4)
    (hG_cont : ContinuousAt (fun x : ℝ ↦
      6 * arctan (√3 / (2 * x - 1)) ^ 2 - 1 / 2 * log ((x ^ 3 + 1) / (x + 1) ^ 3) ^ 2) u₀) :
    (∑' k : ℕ, (27 * u₀ ^ 3 / (u₀ ^ 3 + 1) ^ 2) ^ (k + 1) /
      ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))) =
      6 * arctan (√3 / (2 * u₀ - 1)) ^ 2 - 1 / 2 * log ((u₀ ^ 3 + 1) / (u₀ + 1) ^ 3) ^ 2 := by
  have hmem : 27 * u₀ ^ 3 / (u₀ ^ 3 + 1) ^ 2 ∈ Icc (-27 / 4 : ℝ) (27 / 4) := by
    constructor <;> linarith [(abs_le.mp hz_mem).1, (abs_le.mp hz_mem).2]
  exact tendsto_nhds_unique
    ((continuousOn_tsum_cubicBinomial_sq.continuousWithinAt hmem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz_cont.continuousWithinAt,
        eventually_mem_nhdsWithin.mono fun x hx ↦ by
          have := abs_le.mp (hs_mem x hx); constructor <;> linarith⟩))
    (hG_cont.continuousWithinAt.tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun x hx ↦ (hs_eq x hx).symm))

/-- Closed-form series evaluation for weight `m = 2` along `z(u)`, including both endpoints. -/
theorem hasSum_cubicBinomial_sq_param_u {u : ℝ} (hu : 1 ≤ u ∨ u ≤ -signedCbrt (3 + 2 * √2)) :
    HasSum (fun k : ℕ ↦ (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) ^ (k + 1) /
        ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      (6 * arctan (√3 / (2 * u - 1)) ^ 2 - 1 / 2 * log ((u ^ 3 + 1) / (u + 1) ^ 3) ^ 2) := by
  have hz_abs : ∀ x : ℝ, (1 ≤ x ∨ x ≤ -signedCbrt (3 + 2 * √2)) →
      |27 * x ^ 3 / (x ^ 3 + 1) ^ 2| ≤ 27 / 4 := fun x hx ↦ by
    rcases hx with h1 | h2
    · rcases h1.eq_or_lt with rfl | h1'; · norm_num
      · exact (abs_paramZ_lt_of_param_cond (Or.inl h1')).le
    · rcases h2.eq_or_lt with rfl | h2'
      · have hz0 := paramZ_at_neg_endpoint; dsimp only at hz0; rw [hz0]; norm_num
      · exact (abs_paramZ_lt_of_param_cond (Or.inr h2')).le
  have htsum : (∑' k : ℕ, (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) ^ (k + 1) /
        ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))) =
      6 * arctan (√3 / (2 * u - 1)) ^ 2 - 1 / 2 * log ((u ^ 3 + 1) / (u + 1) ^ 3) ^ 2 := by
    rcases hu with h1 | h2
    · rcases h1.eq_or_lt with rfl | h1'
      · exact S2_endpoint_limit_eq (u₀ := 1) (s := Ioi 1) inferInstance
          (fun x hx ↦ hz_abs x (Or.inl hx.le))
          (fun x hx ↦ tsum_cubicBinomial_sq_param_u_open (Or.inl hx))
          (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)
          (hasDerivAt_G_sq (by norm_num) (by norm_num) (by norm_num)).continuousAt
      · exact tsum_cubicBinomial_sq_param_u_open (Or.inl h1')
    · rcases h2.eq_or_lt with rfl | h2'
      · set u₀ : ℝ := -signedCbrt (3 + 2 * √2)
        obtain ⟨_, _, hup1, _, _, hu3p1, h2u1, _, _⟩ := one_lt_abs_props neg_endpoint_abs_gt_one
        exact S2_endpoint_limit_eq (u₀ := u₀) (s := Iio u₀) inferInstance
          (fun x hx ↦ hz_abs x (Or.inr hx.le))
          (fun x hx ↦ tsum_cubicBinomial_sq_param_u_open (Or.inr hx))
          (ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 hu3p1))
          (hz_abs u₀ (Or.inr le_rfl)) (hasDerivAt_G_sq hu3p1 hup1 h2u1).continuousAt
      · exact tsum_cubicBinomial_sq_param_u_open (Or.inr h2')
  rw [← htsum]; exact (summable_cubicBinomial_sq (hz_abs u hu)).hasSum

/-- `tsum` form of `Real.hasSum_cubicBinomial_sq_param_u`. -/
theorem tsum_cubicBinomial_sq_param_u {u : ℝ} (hu : 1 ≤ u ∨ u ≤ -signedCbrt (3 + 2 * √2)) :
    (∑' k : ℕ, (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) ^ (k + 1) /
        ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))) =
      6 * arctan (√3 / (2 * u - 1)) ^ 2 - 1 / 2 * log ((u ^ 3 + 1) / (u + 1) ^ 3) ^ 2 :=
  (hasSum_cubicBinomial_sq_param_u hu).tsum_eq

/-- Batir's closed-form formula (`HasSum` version) for `z ∈ [-27 / 4, 27 / 4] \ {0}`. -/
theorem hasSum_cubicBinomial_sq_batir {z : ℝ} (hz : z ∈ Icc (-27 / 4 : ℝ) (27 / 4)) (hz0 : z ≠ 0) :
    HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      (6 * arctan (√3 / (2 * batirPhi z - 1)) ^ 2 -
        1 / 2 * log ((batirPhi z ^ 3 + 1) / (batirPhi z + 1) ^ 3) ^ 2) := by
  obtain ⟨hpos, hneg⟩ := batirPhi_bounds hz hz0
  have hparam := hasSum_cubicBinomial_sq_param_u (by
    rcases lt_or_gt_of_ne hz0 with hlt | hgt; exacts [Or.inr (hneg hlt), Or.inl (hpos hgt)])
  rwa [twentySeven_mul_batirPhi_cube_div hz hz0] at hparam

/-- `tsum` form of Batir's closed-form formula `Real.hasSum_cubicBinomial_sq_batir`. -/
theorem tsum_cubicBinomial_sq_batir {z : ℝ} (hz : z ∈ Icc (-27 / 4 : ℝ) (27 / 4))
    (hz0 : z ≠ 0) :
    (∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))) =
      6 * arctan (√3 / (2 * batirPhi z - 1)) ^ 2 -
        1 / 2 * log ((batirPhi z ^ 3 + 1) / (batirPhi z + 1) ^ 3) ^ 2 :=
  (hasSum_cubicBinomial_sq_batir hz hz0).tsum_eq

/-- Unshifted `ℕ`-indexed `tsum` form of Batir's closed-form formula. -/
theorem tsum_cubicBinomial_sq_nat_batir {z : ℝ} (hz : z ∈ Icc (-27 / 4 : ℝ) (27 / 4))
    (hz0 : z ≠ 0) :
    (∑' k : ℕ, z ^ k / ((k : ℝ) ^ 2 * ((3 * k).choose k : ℝ))) =
      6 * arctan (√3 / (2 * batirPhi z - 1)) ^ 2 -
        1 / 2 * log ((batirPhi z ^ 3 + 1) / (batirPhi z + 1) ^ 3) ^ 2 := by
  rw [tsum_cubicBinomial_sq_nat_eq]; exact tsum_cubicBinomial_sq_batir hz hz0

/-- Removable-singularity limit of Batir's right-hand side as `z → 0` (`z ≠ 0`). -/
theorem tendsto_batirRhs_zero :
    Tendsto (fun z : ℝ ↦ 6 * arctan (√3 / (2 * batirPhi z - 1)) ^ 2 -
        1 / 2 * log ((batirPhi z ^ 3 + 1) / (batirPhi z + 1) ^ 3) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have hIcc := Icc_mem_nhds (by norm_num : (-27 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 27 / 4)
  have ht := (continuousOn_tsum_cubicBinomial_sq.continuousAt hIcc).tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ))
  rw [show (∑' k : ℕ, (0 : ℝ) ^ (k + 1) /
    ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))) = 0 by simp] at ht
  refine ht.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hIcc, self_mem_nhdsWithin] with z hz hz0
  exact tsum_cubicBinomial_sq_batir hz hz0

/-- Closed-form series evaluation for weight `m = 0` along `z(u) = 27 * u ^ 3 / (u ^ 3 + 1) ^ 2`. -/
theorem hasSum_cubicBinomial_zero_param_u {u : ℝ} (hu : 1 < u ∨ u < -signedCbrt (3 + 2 * √2)) :
    HasSum (fun k : ℕ ↦ (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) ^ (k + 1) /
        ((3 * (k + 1)).choose (k + 1) : ℝ))
      (4 * u ^ 3 / (u ^ 3 - 1) ^ 2 + u * (u ^ 3 + 1) / (3 * (u ^ 3 - 1) ^ 3) *
        (2 * √3 * (2 * u * (u ^ 2 + 1) + u ^ 4 + 1) * arctan (√3 / (2 * u - 1)) -
          (2 * u * (u ^ 2 - 1) - u ^ 4 + 1) * log ((u ^ 3 + 1) / (u + 1) ^ 3))) := by
  obtain ⟨hu0, hu1, hup1, _, hu31, hu3p1, h2u1, hq1, _⟩ :=
    one_lt_abs_props (one_lt_abs_of_param_cond hu)
  have hz_abs := abs_paramZ_lt_of_param_cond hu; set z : ℝ := 27 * u ^ 3 / (u ^ 3 + 1) ^ 2
  have hS1_deriv : HasDerivAt (fun x : ℝ ↦ ∑' k : ℕ, (27 * x ^ 3 / (x ^ 3 + 1) ^ 2) ^ (k + 1) /
        ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      ((-3 * (u ^ 3 - 1) / (u * (u ^ 3 + 1))) *
        ∑' k : ℕ, z ^ (k + 1) / ((3 * (k + 1)).choose (k + 1) : ℝ)) u := by
    refine ((hasDerivAt_tsum_cubicBinomial_one hz_abs).comp u
      (hasDerivAt_paramZ hu3p1)).congr_deriv ?_
    rw [← show z * ∑' k : ℕ, z ^ k / ((3 * (k + 1)).choose (k + 1) : ℝ) =
        ∑' k : ℕ, z ^ (k + 1) / ((3 * (k + 1)).choose (k + 1) : ℝ) by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ']; ring]
    dsimp only [z]; field
  let B : ℝ → ℝ := fun x ↦ 2 * √3 * (x * (x + 1)) / (x ^ 3 - 1) * arctan (√3 / (2 * x - 1)) +
    (x * (x - 1)) / (x ^ 3 - 1) * log ((x ^ 3 + 1) / (x + 1) ^ 3)
  have hP_d : HasDerivAt (fun x : ℝ ↦ 2 * √3 * (x * (x + 1)) / (x ^ 3 - 1))
      (2 * √3 * (-u ^ 4 - 2 * u ^ 3 - 2 * u - 1) / (u ^ 3 - 1) ^ 2) u := by
    have hn : HasDerivAt (fun x : ℝ ↦ 2 * √3 * (x * (x + 1))) (2 * √3 * (2 * u + 1)) u :=
      (((hasDerivAt_id u).fun_mul ((hasDerivAt_id u).add_const 1)).const_mul (2 * √3)).congr_deriv
        (by simp; ring)
    refine (hn.fun_div ((hasDerivAt_pow 3 u).sub_const 1) hu31).congr_deriv ?_; field
  have hQ_d : HasDerivAt (fun x : ℝ ↦ x * (x - 1) / (x ^ 3 - 1))
      ((-u ^ 4 + 2 * u ^ 3 - 2 * u + 1) / (u ^ 3 - 1) ^ 2) u := by
    have hn : HasDerivAt (fun x : ℝ ↦ x * (x - 1)) (2 * u - 1) u :=
      ((hasDerivAt_id u).fun_mul ((hasDerivAt_id u).sub_const 1)).congr_deriv (by simp; ring)
    refine (hn.fun_div ((hasDerivAt_pow 3 u).sub_const 1) hu31).congr_deriv ?_; field
  let A : ℝ := arctan (√3 / (2 * u - 1)); let L : ℝ := log ((u ^ 3 + 1) / (u + 1) ^ 3)
  let B' : ℝ := 2 * √3 * (-u ^ 4 - 2 * u ^ 3 - 2 * u - 1) / (u ^ 3 - 1) ^ 2 * A +
    2 * √3 * (u * (u + 1)) / (u ^ 3 - 1) * (-√3 / (2 * (u ^ 2 - u + 1))) +
    ((-u ^ 4 + 2 * u ^ 3 - 2 * u + 1) / (u ^ 3 - 1) ^ 2 * L +
      u * (u - 1) / (u ^ 3 - 1) * (3 * (u - 1) / (u ^ 3 + 1)))
  have hB_d : HasDerivAt B B' u := (hP_d.fun_mul
    (hasDerivAt_arctan_sqrt_three_div_two_mul_sub_one h2u1)).fun_add
      (hQ_d.fun_mul (hasDerivAt_log_cubic_ratio hup1 hu3p1))
  have hEq_open : ∀ᶠ x in 𝓝 u, (∑' k : ℕ, (27 * x ^ 3 / (x ^ 3 + 1) ^ 2) ^ (k + 1) /
      ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ))) = B x := by
    filter_upwards [(isOpen_Ioi.union isOpen_Iio).mem_nhds hu] with x hx
    rw [tsum_cubicBinomial_one_param_u hx]; dsimp only [B]; ring
  have hcoeff_ne : -3 * (u ^ 3 - 1) / (u * (u ^ 3 + 1)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hu31) (mul_ne_zero hu0 hu3p1)
  have htsum_div : (∑' k : ℕ, z ^ (k + 1) / ((3 * (k + 1)).choose (k + 1) : ℝ)) =
      B' / (-3 * (u ^ 3 - 1) / (u * (u ^ 3 + 1))) := (eq_div_iff hcoeff_ne).mpr
    (by rw [mul_comm]; exact hS1_deriv.unique (hB_d.congr_of_eventuallyEq hEq_open))
  have hrat : 2 * √3 * (u * (u + 1)) / (u ^ 3 - 1) * (-√3 / (2 * (u ^ 2 - u + 1))) +
      u * (u - 1) / (u ^ 3 - 1) * (3 * (u - 1) / (u ^ 3 + 1)) =
      -12 * u ^ 2 / ((u ^ 3 - 1) * (u ^ 3 + 1)) := by
    have hs3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
    rw [show u ^ 3 + 1 = (u + 1) * (u ^ 2 - u + 1) by ring]
    field_simp [hu1, hup1, hu31, hq1.ne']; rw [hs3]; ring
  have htsum : (∑' k : ℕ, z ^ (k + 1) / ((3 * (k + 1)).choose (k + 1) : ℝ)) =
      4 * u ^ 3 / (u ^ 3 - 1) ^ 2 + u * (u ^ 3 + 1) / (3 * (u ^ 3 - 1) ^ 3) *
        (2 * √3 * (2 * u * (u ^ 2 + 1) + u ^ 4 + 1) * A -
          (2 * u * (u ^ 2 - 1) - u ^ 4 + 1) * L) := by
    rw [htsum_div, show B' = 2 * √3 * (-u ^ 4 - 2 * u ^ 3 - 2 * u - 1) / (u ^ 3 - 1) ^ 2 * A +
      (-u ^ 4 + 2 * u ^ 3 - 2 * u + 1) / (u ^ 3 - 1) ^ 2 * L +
      (-12 * u ^ 2 / ((u ^ 3 - 1) * (u ^ 3 + 1))) by dsimp only [B']; linarith [hrat]]
    field_simp [hu0, hu31, hu3p1]; ring
  rw [← htsum]; exact (summable_cubicBinomial_zero hz_abs).hasSum

/-- `tsum` form of `Real.hasSum_cubicBinomial_zero_param_u`. -/
theorem tsum_cubicBinomial_zero_param_u {u : ℝ} (hu : 1 < u ∨ u < -signedCbrt (3 + 2 * √2)) :
    (∑' k : ℕ, (27 * u ^ 3 / (u ^ 3 + 1) ^ 2) ^ (k + 1) / ((3 * (k + 1)).choose (k + 1) : ℝ)) =
      4 * u ^ 3 / (u ^ 3 - 1) ^ 2 + u * (u ^ 3 + 1) / (3 * (u ^ 3 - 1) ^ 3) *
        (2 * √3 * (2 * u * (u ^ 2 + 1) + u ^ 4 + 1) * arctan (√3 / (2 * u - 1)) -
          (2 * u * (u ^ 2 - 1) - u ^ 4 + 1) * log ((u ^ 3 + 1) / (u + 1) ^ 3)) :=
  (hasSum_cubicBinomial_zero_param_u hu).tsum_eq

private lemma sqrt_two_add_one_sq : (√2 + 1) ^ 2 = 3 + 2 * √2 := by
  ring_nf; rw [sq_sqrt (by norm_num)]; ring

private lemma twoParam_sub_helper (x y : ℝ) (hy : y ≠ 0) :
    let u := signedCbrt x / signedCbrt y; let cy := signedCbrt y
    cy ≠ 0 ∧ signedCbrt x = u * cy ∧ x - y = (u ^ 3 - 1) * cy ^ 3 ∧
      x + y = (u ^ 3 + 1) * cy ^ 3 ∧ x * y = u ^ 3 * cy ^ 6 ∧
      27 * x * y / (x + y) ^ 2 = 27 * u ^ 3 / (u ^ 3 + 1) ^ 2 ∧
      √3 * cy / (2 * signedCbrt x - cy) = √3 / (2 * u - 1) ∧
      (x + y) / (signedCbrt x + cy) ^ 3 = (u ^ 3 + 1) / (u + 1) ^ 3 := by
  intro u cy; have hcy_ne : cy ≠ 0 := fun h ↦ hy (signedCbrt_eq_zero_iff.mp h)
  have hcx_eq : signedCbrt x = u * cy := (div_mul_cancel₀ _ hcy_ne).symm
  have hx_eq : x = u ^ 3 * cy ^ 3 := by rw [← signedCbrt_pow_three x, hcx_eq, mul_pow]
  have hy_eq : y = cy ^ 3 := (signedCbrt_pow_three y).symm
  have hadd : x + y = (u ^ 3 + 1) * cy ^ 3 := by rw [hx_eq, hy_eq]; ring
  have hmul : x * y = u ^ 3 * cy ^ 6 := by rw [hx_eq, hy_eq]; ring
  exact ⟨hcy_ne, hcx_eq, by rw [hx_eq, hy_eq]; ring, hadd, hmul,
    by rw [mul_assoc 27 x y, hmul, hadd]; field, by rw [hcx_eq]; field, by rw [hadd, hcx_eq]; field⟩

private lemma twoParam_cond_strict {x y : ℝ} (hxy : 1 < x / y ∨ x / y < -(√2 + 1) ^ 2) :
    1 < signedCbrt x / signedCbrt y ∨
      signedCbrt x / signedCbrt y < -signedCbrt (3 + 2 * √2) := by
  rw [← signedCbrt_div]
  rcases hxy with h1 | h2
  · exact Or.inl (by rw [← signedCbrt_one, signedCbrt_lt_signedCbrt_iff]; exact h1)
  · rw [sqrt_two_add_one_sq] at h2
    exact Or.inr (by rw [← signedCbrt_neg, signedCbrt_lt_signedCbrt_iff]; exact h2)

private lemma twoParam_rhs_one {x y u : ℝ} (hy : y ≠ 0) (hu : u = signedCbrt x / signedCbrt y)
    (hu3 : u ^ 3 - 1 ≠ 0) :
    u / (u ^ 3 - 1) * (2 * √3 * (u + 1) * arctan (√3 / (2 * u - 1)) +
        (u - 1) * log ((u ^ 3 + 1) / (u + 1) ^ 3)) =
      signedCbrt (x * y) / (x - y) *
        (2 * √3 * (signedCbrt x + signedCbrt y) *
            arctan (√3 * signedCbrt y / (2 * signedCbrt x - signedCbrt y)) +
          (signedCbrt x - signedCbrt y) * log ((x + y) / (signedCbrt x + signedCbrt y) ^ 3)) := by
  obtain ⟨hcy_ne, hcx_eq, hsub, _, _, _, ha_eq, hl_eq⟩ := twoParam_sub_helper x y hy
  rw [← hu] at hcx_eq hsub ha_eq hl_eq
  rw [ha_eq, hl_eq,
    show signedCbrt (x * y) = u * signedCbrt y ^ 2 by rw [signedCbrt_mul, hcx_eq]; ring,
    hcx_eq, hsub]
  generalize arctan (√3 / (2 * u - 1)) = A; generalize log ((u ^ 3 + 1) / (u + 1) ^ 3) = L
  field_simp [hcy_ne, hu3]

private lemma twoParam_rhs_zero {x y u : ℝ} (hy : y ≠ 0) (hu : u = signedCbrt x / signedCbrt y)
    (hu3 : u ^ 3 - 1 ≠ 0) :
    4 * u ^ 3 / (u ^ 3 - 1) ^ 2 + u * (u ^ 3 + 1) / (3 * (u ^ 3 - 1) ^ 3) *
        (2 * √3 * (2 * u * (u ^ 2 + 1) + u ^ 4 + 1) * arctan (√3 / (2 * u - 1)) -
          (2 * u * (u ^ 2 - 1) - u ^ 4 + 1) * log ((u ^ 3 + 1) / (u + 1) ^ 3)) =
      4 * x * y / (x - y) ^ 2 + signedCbrt (x * y) / 3 * ((x + y) / (x - y) ^ 3) *
        (2 * √3 * (2 * signedCbrt (x * y) * (signedCbrt (x ^ 2) + signedCbrt (y ^ 2)) +
            signedCbrt (x ^ 4) + signedCbrt (y ^ 4)) *
            arctan (√3 * signedCbrt y / (2 * signedCbrt x - signedCbrt y)) -
          (2 * signedCbrt (x * y) * (signedCbrt (x ^ 2) - signedCbrt (y ^ 2)) -
            signedCbrt (x ^ 4) + signedCbrt (y ^ 4)) *
            log ((x + y) / (signedCbrt x + signedCbrt y) ^ 3)) := by
  obtain ⟨hcy_ne, hcx_eq, hsub, hadd, hmul, _, ha_eq, hl_eq⟩ := twoParam_sub_helper x y hy
  rw [← hu] at hcx_eq hsub hadd hmul ha_eq hl_eq
  rw [ha_eq, hl_eq,
    show signedCbrt (x * y) = u * signedCbrt y ^ 2 by rw [signedCbrt_mul, hcx_eq]; ring,
    show signedCbrt (x ^ 2) = u ^ 2 * signedCbrt y ^ 2 by rw [signedCbrt_pow, hcx_eq]; ring,
    signedCbrt_pow y 2,
    show signedCbrt (x ^ 4) = u ^ 4 * signedCbrt y ^ 4 by rw [signedCbrt_pow, hcx_eq]; ring,
    signedCbrt_pow y 4, hsub, hadd, mul_assoc 4 x y, hmul]
  generalize arctan (√3 / (2 * u - 1)) = A; generalize log ((u ^ 3 + 1) / (u + 1) ^ 3) = L
  field_simp [hcy_ne, hu3]

/-- Homogeneous two-parameter weight-`2` reciprocal cubic-binomial series (`HasSum` form). -/
theorem hasSum_cubicBinomial_twoParam_sq {x y : ℝ} (hy : y ≠ 0)
    (hxy : 1 ≤ x / y ∨ x / y ≤ -(√2 + 1) ^ 2) :
    HasSum (fun k : ℕ ↦ (27 * x * y) ^ (k + 1) /
        ((k + 1 : ℝ) ^ 2 * (x + y) ^ (2 * (k + 1)) * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      (6 * arctan (√3 * signedCbrt y / (2 * signedCbrt x - signedCbrt y)) ^ 2 -
        1 / 2 * log ((x + y) / (signedCbrt x + signedCbrt y) ^ 3) ^ 2) := by
  have hu : 1 ≤ signedCbrt x / signedCbrt y ∨
      signedCbrt x / signedCbrt y ≤ -signedCbrt (3 + 2 * √2) := by
    rw [← signedCbrt_div]; rcases hxy with h1 | h2
    · exact Or.inl (by rw [← signedCbrt_one, signedCbrt_le_signedCbrt_iff]; exact h1)
    · rw [sqrt_two_add_one_sq] at h2
      exact Or.inr (by rw [← signedCbrt_neg, signedCbrt_le_signedCbrt_iff]; exact h2)
  obtain ⟨_, _, _, _, _, hz_eq, ha_eq, hl_eq⟩ := twoParam_sub_helper x y hy
  have hparam := hasSum_cubicBinomial_sq_param_u hu; rw [← hz_eq, ← ha_eq, ← hl_eq] at hparam
  refine hparam.congr_fun fun k ↦ ?_; rw [div_pow, ← pow_mul, div_div]; congr 1; ring

/-- `tsum` form of `Real.hasSum_cubicBinomial_twoParam_sq`. -/
theorem tsum_cubicBinomial_twoParam_sq {x y : ℝ} (hy : y ≠ 0)
    (hxy : 1 ≤ x / y ∨ x / y ≤ -(√2 + 1) ^ 2) :
    (∑' k : ℕ, (27 * x * y) ^ (k + 1) /
        ((k + 1 : ℝ) ^ 2 * (x + y) ^ (2 * (k + 1)) * ((3 * (k + 1)).choose (k + 1) : ℝ))) =
      6 * arctan (√3 * signedCbrt y / (2 * signedCbrt x - signedCbrt y)) ^ 2 -
        1 / 2 * log ((x + y) / (signedCbrt x + signedCbrt y) ^ 3) ^ 2 :=
  (hasSum_cubicBinomial_twoParam_sq hy hxy).tsum_eq

/-- Unshifted `ℕ`-indexed `tsum` form of `Real.hasSum_cubicBinomial_twoParam_sq`. -/
theorem tsum_cubicBinomial_twoParam_sq_nat {x y : ℝ} (hy : y ≠ 0)
    (hxy : 1 ≤ x / y ∨ x / y ≤ -(√2 + 1) ^ 2) :
    (∑' k : ℕ, (27 * x * y) ^ k / ((k : ℝ) ^ 2 * (x + y) ^ (2 * k) * ((3 * k).choose k : ℝ))) =
      6 * arctan (√3 * signedCbrt y / (2 * signedCbrt x - signedCbrt y)) ^ 2 -
        1 / 2 * log ((x + y) / (signedCbrt x + signedCbrt y) ^ 3) ^ 2 := by
  have h := tsum_succ_eq_tsum_of_zero (f := fun k : ℕ ↦
    (27 * x * y) ^ k / ((k : ℝ) ^ 2 * (x + y) ^ (2 * k) * ((3 * k).choose k : ℝ))) (by simp)
  rw [← h]; simpa [Nat.cast_add_one] using tsum_cubicBinomial_twoParam_sq hy hxy

/-- Homogeneous two-parameter weight-`1` reciprocal cubic-binomial series (`HasSum` form). -/
theorem hasSum_cubicBinomial_twoParam_one {x y : ℝ} (hy : y ≠ 0)
    (hxy : 1 < x / y ∨ x / y < -(√2 + 1) ^ 2) :
    HasSum (fun k : ℕ ↦ (27 * x * y) ^ (k + 1) /
        ((k + 1 : ℝ) * (x + y) ^ (2 * (k + 1)) * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      (signedCbrt (x * y) / (x - y) * (2 * √3 * (signedCbrt x + signedCbrt y) *
          arctan (√3 * signedCbrt y / (2 * signedCbrt x - signedCbrt y)) +
        (signedCbrt x - signedCbrt y) * log ((x + y) / (signedCbrt x + signedCbrt y) ^ 3))) := by
  have hu := twoParam_cond_strict hxy
  have hne_u3 : (signedCbrt x / signedCbrt y) ^ 3 - 1 ≠ 0 :=
    (one_lt_abs_props (one_lt_abs_of_param_cond hu)).2.2.2.2.1
  have hz_eq := (twoParam_sub_helper x y hy).2.2.2.2.2.1
  have hparam := hasSum_cubicBinomial_one_param_u hu
  rw [← hz_eq, twoParam_rhs_one hy rfl hne_u3] at hparam
  refine hparam.congr_fun fun k ↦ ?_; rw [div_pow, ← pow_mul, div_div]; congr 1; ring

/-- `tsum` form of `Real.hasSum_cubicBinomial_twoParam_one`. -/
theorem tsum_cubicBinomial_twoParam_one {x y : ℝ} (hy : y ≠ 0)
    (hxy : 1 < x / y ∨ x / y < -(√2 + 1) ^ 2) :
    (∑' k : ℕ, (27 * x * y) ^ (k + 1) /
        ((k + 1 : ℝ) * (x + y) ^ (2 * (k + 1)) * ((3 * (k + 1)).choose (k + 1) : ℝ))) =
      signedCbrt (x * y) / (x - y) * (2 * √3 * (signedCbrt x + signedCbrt y) *
          arctan (√3 * signedCbrt y / (2 * signedCbrt x - signedCbrt y)) +
        (signedCbrt x - signedCbrt y) * log ((x + y) / (signedCbrt x + signedCbrt y) ^ 3)) :=
  (hasSum_cubicBinomial_twoParam_one hy hxy).tsum_eq

/-- Unshifted `ℕ`-indexed `tsum` form of `Real.hasSum_cubicBinomial_twoParam_one`. -/
theorem tsum_cubicBinomial_twoParam_one_nat {x y : ℝ} (hy : y ≠ 0)
    (hxy : 1 < x / y ∨ x / y < -(√2 + 1) ^ 2) :
    (∑' k : ℕ, (27 * x * y) ^ k / ((k : ℝ) * (x + y) ^ (2 * k) * ((3 * k).choose k : ℝ))) =
      signedCbrt (x * y) / (x - y) * (2 * √3 * (signedCbrt x + signedCbrt y) *
          arctan (√3 * signedCbrt y / (2 * signedCbrt x - signedCbrt y)) +
        (signedCbrt x - signedCbrt y) * log ((x + y) / (signedCbrt x + signedCbrt y) ^ 3)) := by
  have h := tsum_succ_eq_tsum_of_zero (f := fun k : ℕ ↦
    (27 * x * y) ^ k / ((k : ℝ) * (x + y) ^ (2 * k) * ((3 * k).choose k : ℝ))) (by simp)
  rw [← h]; simpa [Nat.cast_add_one] using tsum_cubicBinomial_twoParam_one hy hxy

/-- Ordered partial-sum convergence for the weight-`1` two-parameter series across
`1 < x / y ∨ x / y ≤ -(√2 + 1) ^ 2`. -/
theorem tendsto_sum_Icc_cubicBinomial_twoParam_one {x y : ℝ} (hy : y ≠ 0)
    (hxy : 1 < x / y ∨ x / y ≤ -(√2 + 1) ^ 2) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (27 * x * y) ^ k / ((k : ℝ) * (x + y) ^ (2 * k) * ((3 * k).choose k : ℝ))) atTop
      (𝓝 (signedCbrt (x * y) / (x - y) * (2 * √3 * (signedCbrt x + signedCbrt y) *
          arctan (√3 * signedCbrt y / (2 * signedCbrt x - signedCbrt y)) +
        (signedCbrt x - signedCbrt y) * log ((x + y) / (signedCbrt x + signedCbrt y) ^ 3)))) := by
  rcases hxy with h1 | h2
  · refine (hasSum_cubicBinomial_twoParam_one hy (Or.inl h1)).tendsto_sum_nat.congr fun N ↦ ?_
    rw [sum_Icc_one_eq_sum_range_succ]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_add_one]
  · rcases h2.eq_or_lt with h_eq | h2'
    · set u₀ : ℝ := -signedCbrt (3 + 2 * √2)
      have hu_eq : u₀ = signedCbrt x / signedCbrt y := by
        rw [← signedCbrt_div, h_eq, sqrt_two_add_one_sq, signedCbrt_neg]
      have hz_eq := (twoParam_sub_helper x y hy).2.2.2.2.2.1; rw [← hu_eq] at hz_eq
      have hz0 := paramZ_at_neg_endpoint; dsimp only at hz0; rw [hz0] at hz_eq
      have hlim := tendsto_sum_Icc_cubicBinomial_one_neg_twentySeven_div_four
      dsimp only at hlim
      rw [twoParam_rhs_one hy hu_eq (one_lt_abs_props neg_endpoint_abs_gt_one).2.2.2.2.1] at hlim
      refine hlim.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hz_eq, div_pow, ← pow_mul, div_div]; congr 1; ring
    · refine (hasSum_cubicBinomial_twoParam_one hy (Or.inr h2')).tendsto_sum_nat.congr fun N ↦ ?_
      rw [sum_Icc_one_eq_sum_range_succ]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_add_one]

/-- Homogeneous two-parameter weight-`0` reciprocal cubic-binomial series (`HasSum` form). -/
theorem hasSum_cubicBinomial_twoParam_zero {x y : ℝ} (hy : y ≠ 0)
    (hxy : 1 < x / y ∨ x / y < -(√2 + 1) ^ 2) :
    HasSum (fun k : ℕ ↦ (27 * x * y) ^ (k + 1) /
        ((x + y) ^ (2 * (k + 1)) * ((3 * (k + 1)).choose (k + 1) : ℝ)))
      (4 * x * y / (x - y) ^ 2 + signedCbrt (x * y) / 3 * ((x + y) / (x - y) ^ 3) *
        (2 * √3 * (2 * signedCbrt (x * y) * (signedCbrt (x ^ 2) + signedCbrt (y ^ 2)) +
            signedCbrt (x ^ 4) + signedCbrt (y ^ 4)) *
            arctan (√3 * signedCbrt y / (2 * signedCbrt x - signedCbrt y)) -
          (2 * signedCbrt (x * y) * (signedCbrt (x ^ 2) - signedCbrt (y ^ 2)) -
            signedCbrt (x ^ 4) + signedCbrt (y ^ 4)) *
            log ((x + y) / (signedCbrt x + signedCbrt y) ^ 3))) := by
  have hu := twoParam_cond_strict hxy
  have hne_u3 := (one_lt_abs_props (one_lt_abs_of_param_cond hu)).2.2.2.2.1
  have hz_eq := (twoParam_sub_helper x y hy).2.2.2.2.2.1
  have hparam := hasSum_cubicBinomial_zero_param_u hu
  rw [← hz_eq, twoParam_rhs_zero hy rfl hne_u3] at hparam
  refine hparam.congr_fun fun k ↦ ?_; rw [div_pow, ← pow_mul, div_div]

/-- `tsum` form of `Real.hasSum_cubicBinomial_twoParam_zero`. -/
theorem tsum_cubicBinomial_twoParam_zero {x y : ℝ} (hy : y ≠ 0)
    (hxy : 1 < x / y ∨ x / y < -(√2 + 1) ^ 2) :
    (∑' k : ℕ, (27 * x * y) ^ (k + 1) /
        ((x + y) ^ (2 * (k + 1)) * ((3 * (k + 1)).choose (k + 1) : ℝ))) =
      4 * x * y / (x - y) ^ 2 + signedCbrt (x * y) / 3 * ((x + y) / (x - y) ^ 3) *
        (2 * √3 * (2 * signedCbrt (x * y) * (signedCbrt (x ^ 2) + signedCbrt (y ^ 2)) +
            signedCbrt (x ^ 4) + signedCbrt (y ^ 4)) *
            arctan (√3 * signedCbrt y / (2 * signedCbrt x - signedCbrt y)) -
          (2 * signedCbrt (x * y) * (signedCbrt (x ^ 2) - signedCbrt (y ^ 2)) -
            signedCbrt (x ^ 4) + signedCbrt (y ^ 4)) *
            log ((x + y) / (signedCbrt x + signedCbrt y) ^ 3)) :=
  (hasSum_cubicBinomial_twoParam_zero hy hxy).tsum_eq

/-! ### Classical Benchmark Evaluations at `z = 27 / 4` and `z = 8 / 3` -/

private lemma arctan_sqrt_three_div_three : arctan (√3 / 3) = π / 6 := by
  have h : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  rw [show √3 / 3 = (√3)⁻¹ by field_simp; linarith, arctan_inv_sqrt_three]

private lemma log_one_div_three : log (1 / 3 : ℝ) = -log 3 := by rw [one_div, log_inv]

/-- Exact evaluation at `z = 27 / 4` for weight `m = 2`. -/
theorem tsum_cubicBinomial_sq_twentySeven_div_four :
    (∑' k : ℕ, (27 / 4 : ℝ) ^ (k + 1) /
        ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))) =
      2 * π ^ 2 / 3 - 2 * log 2 ^ 2 := by
  have h := tsum_cubicBinomial_sq_param_u (u := 1) (Or.inl le_rfl); norm_num at h
  rw [show log (1 / 4 : ℝ) = -2 * log 2 by
    rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, log_inv, log_pow]; norm_num] at h; linarith

/-- Exact evaluation at `z = 8 / 3` for weight `m = 2`. -/
theorem tsum_cubicBinomial_sq_eight_div_three :
    (∑' k : ℕ, (8 / 3 : ℝ) ^ (k + 1) /
        ((k + 1 : ℝ) ^ 2 * ((3 * (k + 1)).choose (k + 1) : ℝ))) = π ^ 2 / 6 - log 3 ^ 2 / 2 := by
  have h := tsum_cubicBinomial_sq_param_u (u := 2) (Or.inl (by norm_num))
  norm_num at h; rw [arctan_sqrt_three_div_three, log_one_div_three] at h; linarith

/-- Exact evaluation at `z = 8 / 3` for weight `m = 1`. -/
theorem tsum_cubicBinomial_one_eight_div_three :
    (∑' k : ℕ, (8 / 3 : ℝ) ^ (k + 1) /
        ((k + 1 : ℝ) * ((3 * (k + 1)).choose (k + 1) : ℝ))) = 2 * √3 * π / 7 - 2 / 7 * log 3 := by
  have h := tsum_cubicBinomial_one_param_u (u := 2) (Or.inl (by norm_num))
  norm_num at h; rw [arctan_sqrt_three_div_three, log_one_div_three] at h; linarith

/-- Exact evaluation at `z = 8 / 3` for weight `m = 0`. -/
theorem tsum_cubicBinomial_zero_eight_div_three :
    (∑' k : ℕ, (8 / 3 : ℝ) ^ (k + 1) / ((3 * (k + 1)).choose (k + 1) : ℝ)) =
      32 / 49 + 74 * √3 * π / 343 - 18 / 343 * log 3 := by
  have h := tsum_cubicBinomial_zero_param_u (u := 2) (Or.inl (by norm_num))
  norm_num at h; rw [arctan_sqrt_three_div_three, log_one_div_three] at h; linarith

end Real
