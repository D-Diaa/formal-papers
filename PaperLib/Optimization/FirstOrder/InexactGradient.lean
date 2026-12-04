module

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inexact Gradient Descent: Discrete Convolution Decay, Step Sizes, and Hilbert Convergence

Reusable discrete-time convergence and $\ell^2$-summability infrastructure for inexact first-order
methods on real inner product spaces, building on
`PaperLib.Probability.StochasticApproximation.StepSize`:

1. **Exponential-kernel discrete convolution decay and $\ell^2$ summability**:
   asymptotic convergence to zero (`Optimization.tendsto_zero_of_exp_conv_bound`), sharp finite-sum
   Cauchy--Schwarz and double-sum swap bounds giving $\ell^2$ summability and sharp energy
   estimates with factor `1 / (1 - γ)^2`
   (`Optimization.summable_sq_and_tsum_le_of_exp_conv_bound`,
   `Optimization.summable_sq_and_tsum_le_of_exp_conv_bound_of_forall`,
   `Optimization.tsum_sq_le_of_exp_conv_bound_of_le`,
   `Optimization.tsum_sq_le_of_exp_conv_bound_of_forall`), Minkowski $\ell^2$ root bounds with
   explicit factor `b / √(1 - γ^2)` (`Optimization.sqrt_tsum_sq_le_of_exp_conv_bound`,
   `Optimization.sqrt_tsum_sq_le_of_exp_conv_bound_of_forall`), and a counterexample showing the
   initial term `z 0 ^ 2` cannot be omitted when `b < z 0` and the hypothesis only holds for
   `k ≥ 1` (`Optimization.exists_exp_conv_tsum_sq_counterexample`).
2. **Polynomial step-size convolution dominance**:
   asymptotic polynomial dominance for exponential-kernel discrete convolutions against
   `ProbabilityTheory.polyStepSize` and `(k + r₀) ^ (-θ)` (`0 < r₀`, `1 / 2 < θ ≤ 1`,
   `Optimization.exists_const_exp_conv_le_rpow`,
   `Optimization.exists_const_exp_conv_polyStepSize`).
3. **General inexact gradient descent on real inner product spaces**:
   one-step Lyapunov inequalities in convex (`Optimization.inexact_gd_one_step_convex`) and
   strongly convex (`Optimization.inexact_gd_one_step_strongConvex`) regimes, global iterate
   boundedness under square-summable step sizes and errors
   (`Optimization.inexact_gd_bounded_of_convex`,
   `Optimization.inexact_gd_bounded_of_convex_trajectory`), exponential-product decay and
   convergence to zero (`Optimization.inexact_gd_exp_product_and_tendsto`,
   `Optimization.inexact_gd_exp_product_and_tendsto_of_K₀`,
   `Optimization.inexact_gd_exp_product_and_tendsto_of_forall`,
   `Optimization.inexact_gd_tendsto_of_strongConvex`), and an initial-transient counterexample when
   the contraction recurrence starts at `K₀ > 0`
   (`Optimization.exists_exp_product_init_counterexample`).

## Main declarations

- **Exponential-kernel discrete convolutions**:
  `Optimization.tendsto_zero_of_exp_conv_bound`,
  `Optimization.summable_sq_and_tsum_le_of_exp_conv_bound`,
  `Optimization.summable_sq_and_tsum_le_of_exp_conv_bound_of_forall`,
  `Optimization.tsum_sq_le_of_exp_conv_bound_of_le`,
  `Optimization.tsum_sq_le_of_exp_conv_bound_of_forall`,
  `Optimization.sqrt_tsum_sq_le_of_exp_conv_bound`,
  `Optimization.sqrt_tsum_sq_le_of_exp_conv_bound_of_forall`,
  `Optimization.exists_exp_conv_tsum_sq_counterexample`.
- **Polynomial step-size convolution dominance**:
  `Optimization.exists_const_exp_conv_le_rpow`,
  `Optimization.exists_const_exp_conv_polyStepSize`.
- **Inexact gradient descent on inner product spaces**:
  `Optimization.inexact_gd_one_step_convex`,
  `Optimization.inexact_gd_one_step_strongConvex`,
  `Optimization.inexact_gd_bounded_of_convex`,
  `Optimization.inexact_gd_bounded_of_convex_trajectory`,
  `Optimization.inexact_gd_exp_product_and_tendsto`,
  `Optimization.inexact_gd_exp_product_and_tendsto_of_K₀`,
  `Optimization.inexact_gd_exp_product_and_tendsto_of_forall`,
  `Optimization.inexact_gd_tendsto_of_strongConvex`,
  `Optimization.exists_exp_product_init_counterexample`.
-/

public section

namespace Optimization

open Filter Topology

/-! ### 1. Exponential-Kernel Discrete Convolution Decay and `ℓ²` Summability -/

private lemma sum_range_geom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, γ ^ j ≤ 1 / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have htel : (1 - γ) * ∑ j ∈ Finset.range k, γ ^ j = 1 - γ ^ k := by
    rw [Finset.mul_sum]
    have hterm : ∀ j, (1 - γ) * γ ^ j = γ ^ j - γ ^ (j + 1) := fun j ↦ by ring
    simp_rw [hterm, Finset.sum_range_sub' (fun j ↦ γ ^ j) k, pow_zero]
  have hle1 : (1 - γ) * ∑ j ∈ Finset.range k, γ ^ j ≤ 1 := by
    rw [htel]
    linarith [pow_nonneg hγ0 k]
  exact (le_div_iff₀' h1γ).mpr hle1

private lemma sum_range_pow_sub_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k : ℕ) :
    ∑ l ∈ Finset.range k, γ ^ (k - l) ≤ 1 / (1 - γ) := by
  have hrefl : ∑ l ∈ Finset.range k, γ ^ (k - l) = ∑ m ∈ Finset.range k, γ ^ (m + 1) := by
    rw [← Finset.sum_range_reflect (fun m ↦ γ ^ (m + 1)) k]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l < k := Finset.mem_range.mp hl; congr 1; omega
  rw [hrefl]
  exact (Finset.sum_le_sum fun m _ ↦ (pow_succ' γ m).symm ▸
    mul_le_of_le_one_left (pow_nonneg hγ0 m) hγ1.le).trans (sum_range_geom_le hγ0 hγ1 k)

private lemma sum_Ico_pow_sub_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (l N : ℕ) :
    ∑ k ∈ Finset.Ico (l + 1) N, γ ^ (k - l) ≤ 1 / (1 - γ) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hcongr : ∑ m ∈ Finset.range (N - (l + 1)), γ ^ (l + 1 + m - l) =
      ∑ m ∈ Finset.range (N - (l + 1)), γ ^ (m + 1) :=
    Finset.sum_congr rfl fun m _ ↦ by congr 1; omega
  rw [hcongr]
  exact (Finset.sum_le_sum fun m _ ↦ (pow_succ' γ m).symm ▸
    mul_le_of_le_one_left (pow_nonneg hγ0 m) hγ1.le).trans
    (sum_range_geom_le hγ0 hγ1 (N - (l + 1)))

private lemma tendsto_exp_conv_zero {α : ℕ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hα : ∀ k, 0 ≤ α k) (hlim : Tendsto α atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ l ∈ Finset.range k, γ ^ (k - l) * α l) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set δ : ℝ := ε * (1 - γ) / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  set A₀ : ℝ := ∑ l ∈ Finset.range K₀, α l
  have hA₀ : 0 ≤ A₀ := Finset.sum_nonneg fun l _ ↦ hα l
  have hpow : Tendsto (fun n : ℕ ↦ γ ^ n * (A₀ + 1)) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (A₀ + 1)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (half_pos hε)
  refine ⟨K₀ + M₀, fun k hk ↦ ?_⟩
  have hkK₀ : K₀ ≤ k := le_trans (Nat.le_add_right K₀ M₀) hk
  have hnonneg : 0 ≤ ∑ l ∈ Finset.range k, γ ^ (k - l) * α l :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (pow_nonneg hγ0 _) (hα l)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, ← Finset.sum_range_add_sum_Ico _ hkK₀]
  have hhead : ∑ l ∈ Finset.range K₀, γ ^ (k - l) * α l < ε / 2 := by
    have hle1 : ∑ l ∈ Finset.range K₀, γ ^ (k - l) * α l ≤ γ ^ (k - K₀) * A₀ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlK₀ : l < K₀ := Finset.mem_range.mp hl
      have hpow_le : γ ^ (k - l) ≤ γ ^ (k - K₀) := by
        rw [show k - l = (k - K₀) + (K₀ - l) from by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hγ0 _) (pow_le_one₀ hγ0 hγ1.le)
      exact mul_le_mul_of_nonneg_right hpow_le (hα l)
    have hle2 : γ ^ (k - K₀) * A₀ ≤ γ ^ (k - K₀) * (A₀ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hγ0 _)
    have hlt3 : γ ^ (k - K₀) * (A₀ + 1) < ε / 2 := by
      have hm := hM₀ (k - K₀) (by omega)
      have hn0 : 0 ≤ γ ^ (k - K₀) * (A₀ + 1) := mul_nonneg (pow_nonneg hγ0 _) (by linarith)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hn0] at hm
    linarith
  have htail : ∑ l ∈ Finset.Ico K₀ k, γ ^ (k - l) * α l ≤ ε / 2 := by
    calc
      ∑ l ∈ Finset.Ico K₀ k, γ ^ (k - l) * α l
        ≤ ∑ l ∈ Finset.Ico K₀ k, γ ^ (k - l) * δ := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hm := hK₀ l (Finset.mem_Ico.mp hl).1
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (hα l)] at hm
            exact mul_le_mul_of_nonneg_left hm.le (pow_nonneg hγ0 _)
      _ = (∑ l ∈ Finset.Ico K₀ k, γ ^ (k - l)) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ l ∈ Finset.range k, γ ^ (k - l)) * δ := mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg
              (fun l hl ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2)
              fun l _ _ ↦ pow_nonneg hγ0 _) hδ.le
      _ ≤ (1 / (1 - γ)) * δ := mul_le_mul_of_nonneg_right (sum_range_pow_sub_le hγ0 hγ1 k) hδ.le
      _ = ε / 2 := by dsimp [δ]; field_simp [h1γ.ne']
  linarith

/-- If a nonnegative sequence `z` is eventually bounded by an exponential-kernel discrete
convolution `a * ∑_{l < k} γ^{k - l} α_l` plus a decaying geometric term `b * γ^k`, then
`z → 0`. -/
theorem tendsto_zero_of_exp_conv_bound {z α : ℕ → ℝ} {a b γ : ℝ}
    (hz : ∀ k, 0 ≤ z k) (hα : ∀ k, 0 ≤ α k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbound : ∀ k ≥ 1, z k ≤ a * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l + b * γ ^ k)
    (hlim : Tendsto α atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  have hconv := tendsto_exp_conv_zero hγ0 hγ1 hα hlim
  have hrhs0 : Tendsto (fun k ↦ a * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l + b * γ ^ k)
      atTop (𝓝 0) := by
    simpa [mul_zero, zero_add] using (tendsto_const_nhds.mul hconv).add
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs0
    (Eventually.of_forall hz) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact hbound k hk

private lemma sum_range_exp_conv_sq_le {α : ℕ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) (N : ℕ) :
    ∑ k ∈ Finset.range N, (∑ l ∈ Finset.range k, γ ^ (k - l) * α l) ^ 2 ≤
      (1 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hcs : ∀ k, (∑ l ∈ Finset.range k, γ ^ (k - l) * α l) ^ 2 ≤
      (1 / (1 - γ)) * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l ^ 2 := by
    intro k
    have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
      (fun l ↦ Real.sqrt (γ ^ (k - l))) (fun l ↦ Real.sqrt (γ ^ (k - l)) * α l)
    have h1 :
        ∑ l ∈ Finset.range k, Real.sqrt (γ ^ (k - l)) * (Real.sqrt (γ ^ (k - l)) * α l) =
          ∑ l ∈ Finset.range k, γ ^ (k - l) * α l :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hγ0 _)]
    have h2 :
        ∑ l ∈ Finset.range k, Real.sqrt (γ ^ (k - l)) ^ 2 =
          ∑ l ∈ Finset.range k, γ ^ (k - l) :=
      Finset.sum_congr rfl fun l _ ↦ Real.sq_sqrt (pow_nonneg hγ0 _)
    have h3 :
        ∑ l ∈ Finset.range k, (Real.sqrt (γ ^ (k - l)) * α l) ^ 2 =
          ∑ l ∈ Finset.range k, γ ^ (k - l) * α l ^ 2 :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [mul_pow, Real.sq_sqrt (pow_nonneg hγ0 _)]
    rw [h1, h2, h3] at hcs_raw
    exact hcs_raw.trans (mul_le_mul_of_nonneg_right (sum_range_pow_sub_le hγ0 hγ1 k)
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (pow_nonneg hγ0 _) (sq_nonneg (α l))))
  have hswap :
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range k, γ ^ (k - l) * α l ^ 2 =
        ∑ l ∈ Finset.range N, (∑ k ∈ Finset.Ico (l + 1) N, γ ^ (k - l)) * α l ^ 2 := by
    have hfilter :
        ∀ k ∈ Finset.range N,
          ∑ l ∈ Finset.range k, γ ^ (k - l) * α l ^ 2 =
            ∑ l ∈ Finset.range N, if l < k then γ ^ (k - l) * α l ^ 2 else 0 := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl hfilter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlN : l < N := Finset.mem_range.mp hl
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  calc
    ∑ k ∈ Finset.range N, (∑ l ∈ Finset.range k, γ ^ (k - l) * α l) ^ 2
      ≤ ∑ k ∈ Finset.range N,
          (1 / (1 - γ)) * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hcs k
    _ = (1 / (1 - γ)) *
          ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range k, γ ^ (k - l) * α l ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ = (1 / (1 - γ)) *
          ∑ l ∈ Finset.range N, (∑ k ∈ Finset.Ico (l + 1) N, γ ^ (k - l)) * α l ^ 2 := by
          rw [hswap]
    _ ≤ (1 / (1 - γ)) * ∑ l ∈ Finset.range N, (1 / (1 - γ)) * α l ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_right (sum_Ico_pow_sub_le hγ0 hγ1 l N) (sq_nonneg (α l))
    _ = (1 / (1 - γ) ^ 2) * ∑ l ∈ Finset.range N, α l ^ 2 := by
          rw [← Finset.mul_sum]; field_simp [h1γ.ne']
    _ ≤ (1 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hα_sq.sum_le_tsum (Finset.range N) fun k _ ↦ sq_nonneg (α k)

private lemma tsum_sq_pow_eq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Summable (fun k : ℕ ↦ (γ ^ 2) ^ k) ∧
      ∑' k : ℕ, (γ ^ 2) ^ k = 1 / (1 - γ ^ 2) ∧
      ∑' k : ℕ, (γ ^ 2) ^ k ≤ 1 / (1 - γ) ^ 2 := by
  have hγ2_0 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hγ2_1 : γ ^ 2 < 1 := by nlinarith
  have hsum : Summable (fun k : ℕ ↦ (γ ^ 2) ^ k) := summable_geometric_of_lt_one hγ2_0 hγ2_1
  have htsum : ∑' k : ℕ, (γ ^ 2) ^ k = 1 / (1 - γ ^ 2) := by
    rw [tsum_geometric_of_lt_one hγ2_0 hγ2_1, one_div]
  refine ⟨hsum, htsum, ?_⟩
  rw [htsum, one_div, one_div]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hle : (1 - γ) ^ 2 ≤ 1 - γ ^ 2 := by nlinarith
  exact inv_anti₀ (sq_pos_of_pos h1γ) hle

/-- Sharp `ℓ²` summability and energy estimates when `z k ≤ a * ∑_{l < k} γ^{k - l} α_l + b * γ^k`
holds for all `k : ℕ` (including `k = 0`, so `z 0 ≤ b`). -/
theorem summable_sq_and_tsum_le_of_exp_conv_bound_of_forall {z α : ℕ → ℝ} {a b γ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : ∀ k, 0 ≤ z k) (hα : ∀ k, 0 ≤ α k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbound : ∀ k : ℕ, z k ≤ a * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l + b * γ ^ k)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    (Summable (fun k ↦ z k ^ 2) ∧
      Summable (fun k ↦ (∑ l ∈ Finset.range k, γ ^ (k - l) * α l) ^ 2)) ∧
    ∑' k, (∑ l ∈ Finset.range k, γ ^ (k - l) * α l) ^ 2 ≤
      (1 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 ∧
    ∑' k, z k ^ 2 ≤
      (2 * a ^ 2 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 + (2 * b ^ 2 / (1 - γ) ^ 2) := by
  let c : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.range k, γ ^ (k - l) * α l
  have hrhs_nonneg : ∀ k, 0 ≤ a * c k + b * γ ^ k := fun k ↦
    add_nonneg
      (mul_nonneg ha (Finset.sum_nonneg fun l _ ↦ mul_nonneg (pow_nonneg hγ0 _) (hα l)))
      (mul_nonneg hb (pow_nonneg hγ0 k))
  have hc_range : ∀ N, ∑ k ∈ Finset.range N, c k ^ 2 ≤ (1 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 :=
    sum_range_exp_conv_sq_le hγ0 hγ1 hα_sq
  have hc_sq : Summable (fun k ↦ c k ^ 2) :=
    summable_of_sum_range_le (fun k ↦ sq_nonneg (c k)) hc_range
  have hc_tsum : ∑' k, c k ^ 2 ≤ (1 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 :=
    le_of_tendsto hc_sq.tendsto_sum_tsum_nat (Eventually.of_forall hc_range)
  obtain ⟨hγ2_sum, _, hγ2_tsum⟩ := tsum_sq_pow_eq hγ0 hγ1
  have hz_range : ∀ N, ∑ k ∈ Finset.range N, z k ^ 2 ≤
      (2 * a ^ 2 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 + (2 * b ^ 2 / (1 - γ) ^ 2) := by
    intro N
    have hstep : ∀ k, z k ^ 2 ≤ 2 * a ^ 2 * c k ^ 2 + 2 * b ^ 2 * (γ ^ 2) ^ k := by
      intro k
      have hzk : z k ^ 2 ≤ (a * c k + b * γ ^ k) ^ 2 :=
        sq_le_sq' (by linarith [hz k, hrhs_nonneg k]) (hbound k)
      have hadd : (a * c k + b * γ ^ k) ^ 2 ≤ 2 * (a * c k) ^ 2 + 2 * (b * γ ^ k) ^ 2 := by
        nlinarith [sq_nonneg (a * c k - b * γ ^ k)]
      have hid : 2 * (a * c k) ^ 2 + 2 * (b * γ ^ k) ^ 2 =
          2 * a ^ 2 * c k ^ 2 + 2 * b ^ 2 * (γ ^ 2) ^ k := by
        rw [← pow_mul, mul_comm 2 k, pow_mul]
        ring
      linarith
    calc
      ∑ k ∈ Finset.range N, z k ^ 2
        ≤ ∑ k ∈ Finset.range N, (2 * a ^ 2 * c k ^ 2 + 2 * b ^ 2 * (γ ^ 2) ^ k) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
      _ = 2 * a ^ 2 * ∑ k ∈ Finset.range N, c k ^ 2 +
            2 * b ^ 2 * ∑ k ∈ Finset.range N, (γ ^ 2) ^ k := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * a ^ 2 * ((1 / (1 - γ) ^ 2) * ∑' k, α k ^ 2) +
            2 * b ^ 2 * (1 / (1 - γ) ^ 2) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left (hc_range N) (by positivity)
            · exact mul_le_mul_of_nonneg_left
                ((hγ2_sum.sum_le_tsum (Finset.range N) fun k _ ↦ pow_nonneg (sq_nonneg γ) k).trans
                  hγ2_tsum)
                (by positivity)
      _ = (2 * a ^ 2 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 + (2 * b ^ 2 / (1 - γ) ^ 2) := by ring
  have hz_sq : Summable (fun k ↦ z k ^ 2) :=
    summable_of_sum_range_le (fun k ↦ sq_nonneg (z k)) hz_range
  have hz_tsum :
      ∑' k, z k ^ 2 ≤
        (2 * a ^ 2 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 + (2 * b ^ 2 / (1 - γ) ^ 2) :=
    le_of_tendsto hz_sq.tendsto_sum_tsum_nat (Eventually.of_forall hz_range)
  exact ⟨⟨hz_sq, hc_sq⟩, hc_tsum, hz_tsum⟩

/-- Sharp square-summability and `ℓ²` energy estimates for sequences bounded by an
exponential-kernel discrete convolution for `k ≥ 1`. -/
theorem summable_sq_and_tsum_le_of_exp_conv_bound {z α : ℕ → ℝ} {a b γ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : ∀ k, 0 ≤ z k) (hα : ∀ k, 0 ≤ α k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbound : ∀ k ≥ 1, z k ≤ a * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l + b * γ ^ k)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    (Summable (fun k ↦ z k ^ 2) ∧
      Summable (fun k ↦ (∑ l ∈ Finset.range k, γ ^ (k - l) * α l) ^ 2)) ∧
    ∑' k, (∑ l ∈ Finset.range k, γ ^ (k - l) * α l) ^ 2 ≤
      (1 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 ∧
    ∑' k, z k ^ 2 ≤
      (2 * a ^ 2 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 + (2 * b ^ 2 / (1 - γ) ^ 2) + z 0 ^ 2 := by
  let z' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else z k
  have hz' : ∀ k, 0 ≤ z' k := fun k ↦ by
    dsimp [z']
    split_ifs
    · exact le_rfl
    · exact hz k
  have hbound' : ∀ k : ℕ, z' k ≤ a * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l + b * γ ^ k := by
    intro k
    cases k with
    | zero =>
        simp only [z', ↓reduceIte, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero,
          mul_one, zero_add]
        exact hb
    | succ m =>
        simpa [z'] using hbound (m + 1) (by omega)
  obtain ⟨⟨hz'_sq, hc_sq⟩, hc_tsum, hz'_tsum⟩ :=
    summable_sq_and_tsum_le_of_exp_conv_bound_of_forall ha hb hz' hα hγ0 hγ1 hbound' hα_sq
  have hshift_eq : (fun k : ℕ ↦ z (k + 1) ^ 2) = (fun k : ℕ ↦ z' (k + 1) ^ 2) := by
    ext k
    simp [z']
  have hz_shift_sq : Summable (fun k ↦ z (k + 1) ^ 2) := by
    rw [hshift_eq]
    exact (summable_nat_add_iff 1).mpr hz'_sq
  have hz_sq : Summable (fun k ↦ z k ^ 2) := (summable_nat_add_iff 1).mp hz_shift_sq
  have hz_tsum_eq : ∑' k, z k ^ 2 = z 0 ^ 2 + ∑' k, z' k ^ 2 := by
    rw [hz_sq.tsum_eq_zero_add, hz'_sq.tsum_eq_zero_add]
    simp [z', hshift_eq]
  refine ⟨⟨hz_sq, hc_sq⟩, hc_tsum, ?_⟩
  linarith

/-- Sharp `ℓ²` energy bound when `z k ≤ a * ∑_{l < k} γ^{k - l} α_l + b * γ^k` for `k ≥ 1` and
`z 0 ≤ b`, absorbing `z 0` into `max b (z 0) = b`. -/
theorem tsum_sq_le_of_exp_conv_bound_of_le {z α : ℕ → ℝ} {a b γ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : ∀ k, 0 ≤ z k) (hα : ∀ k, 0 ≤ α k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hz_init : z 0 ≤ b)
    (hbound : ∀ k ≥ 1, z k ≤ a * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l + b * γ ^ k)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    ∑' k, z k ^ 2 ≤
      (2 * a ^ 2 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 + (2 * b ^ 2 / (1 - γ) ^ 2) := by
  refine (summable_sq_and_tsum_le_of_exp_conv_bound_of_forall ha hb hz hα hγ0 hγ1 ?_ hα_sq).2.2
  intro k
  cases k with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, mul_one, zero_add]
      exact hz_init
  | succ m =>
      exact hbound (m + 1) (by omega)

/-- Sharp `ℓ²` energy bound when `z k ≤ a * ∑_{l < k} γ^{k - l} α_l + b * γ^k` holds for all
`k : ℕ`. -/
theorem tsum_sq_le_of_exp_conv_bound_of_forall {z α : ℕ → ℝ} {a b γ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : ∀ k, 0 ≤ z k) (hα : ∀ k, 0 ≤ α k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbound : ∀ k : ℕ, z k ≤ a * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l + b * γ ^ k)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    ∑' k, z k ^ 2 ≤
      (2 * a ^ 2 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 + (2 * b ^ 2 / (1 - γ) ^ 2) :=
  (summable_sq_and_tsum_le_of_exp_conv_bound_of_forall ha hb hz hα hγ0 hγ1 hbound hα_sq).2.2

/-- Minkowski `ℓ²` square-root bound when `z k ≤ a * ∑_{l < k} γ^{k - l} α_l + b * γ^k` holds
for all `k : ℕ`:
`√(∑' k, z k ^ 2) ≤ (a / (1 - γ)) * √(∑' k, α k ^ 2) + b / √(1 - γ ^ 2)`. -/
theorem sqrt_tsum_sq_le_of_exp_conv_bound_of_forall {z α : ℕ → ℝ} {a b γ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : ∀ k, 0 ≤ z k) (hα : ∀ k, 0 ≤ α k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbound : ∀ k : ℕ, z k ≤ a * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l + b * γ ^ k)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    Real.sqrt (∑' k, z k ^ 2) ≤
      (a / (1 - γ)) * Real.sqrt (∑' k, α k ^ 2) + b / Real.sqrt (1 - γ ^ 2) := by
  let c : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.range k, γ ^ (k - l) * α l
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith
  have hres := summable_sq_and_tsum_le_of_exp_conv_bound_of_forall ha hb hz hα hγ0 hγ1 hbound hα_sq
  have hz_sq : Summable (fun k ↦ z k ^ 2) := hres.1.1
  have hc_sq : Summable (fun k ↦ c k ^ 2) := hres.1.2
  have hc_tsum : ∑' k, c k ^ 2 ≤ (1 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 := hres.2.1
  obtain ⟨hγ2_sum, hγ2_tsum, _⟩ := tsum_sq_pow_eq hγ0 hγ1
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (pow_nonneg hγ0 _) (hα l)
  let u : ℕ → ℝ := fun k ↦ a * c k
  let v : ℕ → ℝ := fun k ↦ b * γ ^ k
  have hu_sq : Summable (fun k ↦ u k ^ 2) := by
    simpa [u, mul_pow] using hc_sq.mul_left (a ^ 2)
  have hv_sq : Summable (fun k ↦ v k ^ 2) := by
    have heq : (fun k : ℕ ↦ v k ^ 2) = fun k ↦ b ^ 2 * (γ ^ 2) ^ k := by
      ext k; dsimp [v]; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    rw [heq]
    exact hγ2_sum.mul_left (b ^ 2)
  have huv_sum : Summable (fun k ↦ u k * v k) := by
    have hle : ∀ k, ‖u k * v k‖ ≤ u k ^ 2 + v k ^ 2 := fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg ha (hc_nn k))
        (mul_nonneg hb (pow_nonneg hγ0 k)))]
      nlinarith [sq_nonneg (u k - v k)]
    exact Summable.of_norm_bounded (hu_sq.add hv_sq) hle
  have hfin_cs : ∀ N,
      ∑ k ∈ Finset.range N, u k * v k ≤
        Real.sqrt (∑ k ∈ Finset.range N, u k ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range N, v k ^ 2) := fun N ↦ by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) u v
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, u k * v k :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg ha (hc_nn k)) (mul_nonneg hb (pow_nonneg hγ0 k))
    have hsqrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsqrt
    exact hsqrt
  have htsum_uv_le : ∑' k, u k * v k ≤ Real.sqrt (∑' k, u k ^ 2) * Real.sqrt (∑' k, v k ^ 2) := by
    have hlim :
        Tendsto
          (fun N ↦ Real.sqrt (∑ k ∈ Finset.range N, u k ^ 2) *
            Real.sqrt (∑ k ∈ Finset.range N, v k ^ 2))
          atTop (𝓝 (Real.sqrt (∑' k, u k ^ 2) * Real.sqrt (∑' k, v k ^ 2))) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp hu_sq.tendsto_sum_tsum_nat).mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp hv_sq.tendsto_sum_tsum_nat)
    exact le_of_tendsto_of_tendsto huv_sum.tendsto_sum_tsum_nat hlim
      (Eventually.of_forall hfin_cs)
  have hz_le_sq : ∑' k, z k ^ 2 ≤ (Real.sqrt (∑' k, u k ^ 2) + Real.sqrt (∑' k, v k ^ 2)) ^ 2 := by
    have hpt : ∀ k, z k ^ 2 ≤ u k ^ 2 + 2 * (u k * v k) + v k ^ 2 := fun k ↦ by
      have hzk : z k ^ 2 ≤ (u k + v k) ^ 2 :=
        sq_le_sq' (by linarith [hz k, mul_nonneg ha (hc_nn k), mul_nonneg hb (pow_nonneg hγ0 k)])
          (hbound k)
      linarith
    have hrhs_sum : Summable (fun k ↦ u k ^ 2 + 2 * (u k * v k) + v k ^ 2) :=
      (hu_sq.add (huv_sum.mul_left 2)).add hv_sq
    have htsum_pt := hz_sq.tsum_le_tsum hpt hrhs_sum
    have htsum_eq : ∑' k, (u k ^ 2 + 2 * (u k * v k) + v k ^ 2) =
        ∑' k, u k ^ 2 + 2 * ∑' k, u k * v k + ∑' k, v k ^ 2 := by
      rw [Summable.tsum_add (hu_sq.add (huv_sum.mul_left 2)) hv_sq,
        Summable.tsum_add hu_sq (huv_sum.mul_left 2), tsum_mul_left]
    have h2 : ∑' k, u k ^ 2 + 2 * ∑' k, u k * v k + ∑' k, v k ^ 2 ≤
        Real.sqrt (∑' k, u k ^ 2) ^ 2 +
          2 * (Real.sqrt (∑' k, u k ^ 2) * Real.sqrt (∑' k, v k ^ 2)) +
          Real.sqrt (∑' k, v k ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
      linarith [htsum_uv_le]
    nlinarith [htsum_pt.trans_eq htsum_eq, h2]
  have hz_root_le :
      Real.sqrt (∑' k, z k ^ 2) ≤ Real.sqrt (∑' k, u k ^ 2) + Real.sqrt (∑' k, v k ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hz_le_sq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
  have hu_root : Real.sqrt (∑' k, u k ^ 2) ≤ (a / (1 - γ)) * Real.sqrt (∑' k, α k ^ 2) := by
    have hu_eq : ∑' k, u k ^ 2 = a ^ 2 * ∑' k, c k ^ 2 := by
      simp only [u, mul_pow, tsum_mul_left]
    have hu_le : ∑' k, u k ^ 2 ≤ (a / (1 - γ)) ^ 2 * ∑' k, α k ^ 2 := by
      rw [hu_eq]
      exact (mul_le_mul_of_nonneg_left hc_tsum (sq_nonneg a)).trans_eq (by
        field_simp [h1γ.ne'])
    have h1 := Real.sqrt_le_sqrt hu_le
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg ha h1γ.le)] at h1
    exact h1
  have hv_root : Real.sqrt (∑' k, v k ^ 2) = b / Real.sqrt (1 - γ ^ 2) := by
    have hv_eq : ∑' k, v k ^ 2 = b ^ 2 / (1 - γ ^ 2) := by
      have heq : (fun k : ℕ ↦ v k ^ 2) = fun k ↦ b ^ 2 * (γ ^ 2) ^ k := by
        ext k; dsimp [v]; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      rw [heq, tsum_mul_left, hγ2_tsum, mul_one_div]
    rw [hv_eq, Real.sqrt_div (sq_nonneg b), Real.sqrt_sq hb]
  linarith [hz_root_le, hu_root, hv_root]

/-- Minkowski `ℓ²` square-root bound when `z k ≤ a * ∑_{l < k} γ^{k - l} α_l + b * γ^k` holds
for `k ≥ 1`:
`√(∑' k, z k ^ 2) ≤ (a / (1 - γ)) * √(∑' k, α k ^ 2) + b / √(1 - γ ^ 2) + z 0`. -/
theorem sqrt_tsum_sq_le_of_exp_conv_bound {z α : ℕ → ℝ} {a b γ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : ∀ k, 0 ≤ z k) (hα : ∀ k, 0 ≤ α k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbound : ∀ k ≥ 1, z k ≤ a * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l + b * γ ^ k)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    Real.sqrt (∑' k, z k ^ 2) ≤
      (a / (1 - γ)) * Real.sqrt (∑' k, α k ^ 2) + b / Real.sqrt (1 - γ ^ 2) + z 0 := by
  let z' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else z k
  have hz' : ∀ k, 0 ≤ z' k := fun k ↦ by dsimp [z']; split_ifs; exacts [le_rfl, hz k]
  have hbound' : ∀ k : ℕ, z' k ≤ a * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l + b * γ ^ k := by
    intro k; cases k with
    | zero => simp [z', hb]
    | succ m => simpa [z'] using hbound (m + 1) (by omega)
  have hroot' := sqrt_tsum_sq_le_of_exp_conv_bound_of_forall ha hb hz' hα hγ0 hγ1 hbound' hα_sq
  have hz_sq := (summable_sq_and_tsum_le_of_exp_conv_bound ha hb hz hα hγ0 hγ1 hbound hα_sq).1.1
  have hz'_sq :=
    (summable_sq_and_tsum_le_of_exp_conv_bound_of_forall ha hb hz' hα hγ0 hγ1 hbound' hα_sq).1.1
  have hshift_eq : (fun k : ℕ ↦ z (k + 1) ^ 2) = (fun k : ℕ ↦ z' (k + 1) ^ 2) := by
    ext k; simp [z']
  have hz_tsum_eq : ∑' k, z k ^ 2 = z 0 ^ 2 + ∑' k, z' k ^ 2 := by
    rw [hz_sq.tsum_eq_zero_add, hz'_sq.tsum_eq_zero_add]
    simp [z', hshift_eq]
  have hsqrt_add :
      Real.sqrt (z 0 ^ 2 + ∑' k, z' k ^ 2) ≤ Real.sqrt (∑' k, z' k ^ 2) + z 0 := by
    have hnn : 0 ≤ ∑' k, z' k ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    have hsq : z 0 ^ 2 + ∑' k, z' k ^ 2 ≤ (Real.sqrt (∑' k, z' k ^ 2) + z 0) ^ 2 := by
      have hprod : 0 ≤ 2 * Real.sqrt (∑' k, z' k ^ 2) * z 0 :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (hz 0)
      nlinarith [Real.sq_sqrt hnn, hprod]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (hz 0))] at h1
  rw [hz_tsum_eq]
  linarith [hsqrt_add, hroot']

/-- Sharpness witness: when `z k ≤ a * ∑_{l < k} γ^{k - l} α_l + b * γ^k` holds only for `k ≥ 1`
and `b < z 0` (here `a = 0`, `b = 0`, `z 0 = 1`), the `z 0 ^ 2` term cannot be omitted. -/
theorem exists_exp_conv_tsum_sq_counterexample :
    ∃ (z α : ℕ → ℝ) (a b γ : ℝ),
      0 ≤ a ∧ 0 ≤ b ∧ (∀ k, 0 ≤ z k) ∧ (∀ k, 0 ≤ α k) ∧ 0 ≤ γ ∧ γ < 1 ∧
      (∀ k ≥ 1, z k ≤ a * ∑ l ∈ Finset.range k, γ ^ (k - l) * α l + b * γ ^ k) ∧
      Summable (fun k ↦ α k ^ 2) ∧
      ¬ (∑' k, z k ^ 2 ≤
        (2 * a ^ 2 / (1 - γ) ^ 2) * ∑' k, α k ^ 2 + (2 * b ^ 2 / (1 - γ) ^ 2)) := by
  refine ⟨fun k ↦ if k = 0 then 1 else 0, fun _ ↦ 0, 0, 0, 0,
    by norm_num, by norm_num, fun k ↦ by dsimp only; split_ifs <;> norm_num,
    fun _ ↦ le_rfl, by norm_num, by norm_num, fun k hk ↦ by simp [show k ≠ 0 by omega],
    by simp [summable_zero], ?_⟩
  have hsum : ∑' k : ℕ, (if k = 0 then (1 : ℝ) else 0) ^ 2 = 1 := by
    have hite : (fun k : ℕ ↦ (if k = 0 then (1 : ℝ) else 0) ^ 2) =
        fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by ext k; split_ifs <;> norm_num
    rw [hite, tsum_ite_eq]
  rw [hsum]; norm_num

/-! ### 2. Polynomial Step-Size Convolution Dominance -/

private lemma add_one_mul_pow_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (n : ℕ) :
    ((n : ℝ) + 1) * η ^ n ≤ 2 / (1 - η) := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  by_cases hηz : η = 0
  · subst hηz; cases n with
    | zero => norm_num
    | succ m => rw [zero_pow (Nat.succ_ne_zero m), mul_zero]; norm_num
  · have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hηz)
    set r : ℝ := η⁻¹ - 1
    have hr_ge : 1 - η ≤ r := by
      have : r - (1 - η) = (1 - η) ^ 2 / η := by dsimp [r]; field_simp [hη_pos.ne']
      linarith [div_nonneg (sq_nonneg (1 - η)) hη_pos.le]
    have hbern : 1 + (n : ℝ) * r ≤ η⁻¹ ^ n := by
      simpa [r] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r) n
    rw [inv_pow] at hbern
    have hn_eta : (n : ℝ) * (1 - η) * η ^ n ≤ 1 := by
      have h1 : (n : ℝ) * (1 - η) ≤ (η ^ n)⁻¹ :=
        (mul_le_mul_of_nonneg_left hr_ge (Nat.cast_nonneg n)).trans
          ((by linarith : (n : ℝ) * r ≤ 1 + (n : ℝ) * r).trans hbern)
      exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hη0 n)).trans_eq
        (inv_mul_cancel₀ (pow_ne_zero n hη_pos.ne'))
    have hn_le : (n : ℝ) * η ^ n ≤ 1 / (1 - η) := (le_div_iff₀ h1η).mpr (by linarith)
    have h1_le : η ^ n ≤ 1 / (1 - η) :=
      (le_div_iff₀ h1η).mpr (by nlinarith [pow_le_one₀ hη0 hη1.le (n := n)])
    rw [add_one_mul]
    have h2 : 1 / (1 - η) + 1 / (1 - η) = 2 / (1 - η) := by ring
    linarith

/-- Polynomial dominance for exponential-kernel discrete convolutions against polynomial schedules
`(k + r₀) ^ (-θ)` (`0 < r₀`, `1 / 2 < θ ≤ 1`). -/
theorem exists_const_exp_conv_le_rpow {z : ℕ → ℝ} {a b γ r₀ θ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr₀ : 0 < r₀) (_hθ_half : 1 / 2 < θ) (hθ_one : θ ≤ 1)
    (hbound : ∀ k ≥ 1,
      z k ≤ a * ∑ l ∈ Finset.range k, γ ^ (k - l) * ((l : ℝ) + r₀) ^ (-θ) + b * γ ^ k) :
    ∃ C > 0, ∀ k : ℕ, z k ≤ C * ((k : ℝ) + r₀) ^ (-θ) := by
  have hθ_pos : 0 < θ := by linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set η : ℝ := Real.sqrt γ
  have hη0 : 0 ≤ η := Real.sqrt_nonneg γ
  have hη1 : η < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hγ0 hγ1
  have hrpow_pos : ∀ k : ℕ, 0 < ((k : ℝ) + r₀) ^ (-θ) := fun k ↦
    Real.rpow_pos_of_pos (by positivity) (-θ)
  set c₀ : ℝ := min 1 r₀
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one hr₀
  have hc₀_le1 : c₀ ≤ 1 := min_le_left 1 r₀
  have hc₀_ler₀ : c₀ ≤ r₀ := min_le_right 1 r₀
  have hc₀_rpow : ∀ l : ℕ, ((l : ℝ) + r₀) ^ (-θ) ≤ c₀ ^ (-θ) := fun l ↦
    Real.rpow_le_rpow_of_nonpos hc₀_pos (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith)
  set r₁ : ℝ := max 1 r₀
  have hr₁_ge1 : 1 ≤ r₁ := le_max_left 1 r₀
  have hr₁_ger₀ : r₀ ≤ r₁ := le_max_right 1 r₀
  set K₁ : ℝ := c₀ ^ (-θ) * (2 + r₁) * (2 / (1 - η)) ^ 2
  set K₂ : ℝ := (2 / c₀) / (1 - γ)
  set K₃ : ℝ := 2 * r₁ / (1 - γ)
  have hconv_bound : ∀ k ≥ 1,
      ∑ l ∈ Finset.range k, γ ^ (k - l) * ((l : ℝ) + r₀) ^ (-θ) ≤
        (K₁ + K₂) * ((k : ℝ) + r₀) ^ (-θ) := by
    intro k hk
    set m : ℕ := k / 2
    set n : ℕ := k - m
    have hm_le_k : m ≤ k := Nat.div_le_self k 2
    have hn_pos : 1 ≤ n := by omega
    have hk_le_2n : k ≤ 2 * n := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hm_le_k]
    have hkr_pos : 0 < (k : ℝ) + r₀ := by positivity
    have hS₁ : ∑ l ∈ Finset.range m, γ ^ (k - l) * ((l : ℝ) + r₀) ^ (-θ) ≤
        K₁ * ((k : ℝ) + r₀) ^ (-θ) := by
      have hterm : ∀ l ∈ Finset.range m,
          γ ^ (k - l) * ((l : ℝ) + r₀) ^ (-θ) ≤ c₀ ^ (-θ) * γ ^ n := by
        intro l hl
        have hlm : l < m := Finset.mem_range.mp hl
        have hpow : γ ^ (k - l) ≤ γ ^ n :=
          pow_le_pow_of_le_one hγ0 hγ1.le (by omega : n ≤ k - l)
        exact (mul_le_mul hpow (hc₀_rpow l) (hrpow_pos l).le (pow_nonneg hγ0 n)).trans_eq
          (mul_comm _ _)
      have hsum_m : ∑ l ∈ Finset.range m, γ ^ (k - l) * ((l : ℝ) + r₀) ^ (-θ) ≤
          c₀ ^ (-θ) * ((n : ℝ) * γ ^ n) := by
        calc
          ∑ l ∈ Finset.range m, γ ^ (k - l) * ((l : ℝ) + r₀) ^ (-θ)
            ≤ ∑ _ ∈ Finset.range m, c₀ ^ (-θ) * γ ^ n := Finset.sum_le_sum hterm
          _ = c₀ ^ (-θ) * ((m : ℝ) * γ ^ n) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ c₀ ^ (-θ) * ((n : ℝ) * γ ^ n) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (by omega : m ≤ n)) (pow_nonneg hγ0 n))
                  (Real.rpow_pos_of_pos hc₀_pos (-θ)).le
      have hka_rpow : ((k : ℝ) + r₀) ^ θ ≤ (2 + r₁) * (n : ℝ) := by
        have h1 : ((k : ℝ) + r₀) ^ θ ≤ ((k : ℝ) + r₁) ^ θ :=
          Real.rpow_le_rpow hkr_pos.le (by linarith) hθ_pos.le
        have hkr1_ge1 : 1 ≤ (k : ℝ) + r₁ := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have h2 : ((k : ℝ) + r₁) ^ θ ≤ (k : ℝ) + r₁ := by
          simpa using Real.rpow_le_rpow_of_exponent_le hkr1_ge1 hθ_one
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
        have hk_real : (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk_le_2n
        nlinarith [h1.trans h2]
      have hn_eta : (n : ℝ) ^ 2 * γ ^ n ≤ (2 / (1 - η)) ^ 2 := by
        have hγ_eq : γ ^ n = (η ^ n) ^ 2 := by
          rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hγ0]
        rw [hγ_eq, ← mul_pow]
        have hle : (n : ℝ) * η ^ n ≤ 2 / (1 - η) :=
          (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hη0 n)).trans
            (add_one_mul_pow_le hη0 hη1 n)
        exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hη0 n)) hle 2
      have hprod : c₀ ^ (-θ) * ((n : ℝ) * γ ^ n) * ((k : ℝ) + r₀) ^ θ ≤ K₁ := by
        calc
          c₀ ^ (-θ) * ((n : ℝ) * γ ^ n) * ((k : ℝ) + r₀) ^ θ
            ≤ c₀ ^ (-θ) * ((n : ℝ) * γ ^ n) * ((2 + r₁) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hka_rpow (by positivity)
          _ = c₀ ^ (-θ) * (2 + r₁) * ((n : ℝ) ^ 2 * γ ^ n) := by ring
          _ ≤ c₀ ^ (-θ) * (2 + r₁) * (2 / (1 - η)) ^ 2 :=
                mul_le_mul_of_nonneg_left hn_eta (by positivity)
      have hdiv : c₀ ^ (-θ) * ((n : ℝ) * γ ^ n) ≤ K₁ * ((k : ℝ) + r₀) ^ (-θ) := by
        rw [Real.rpow_neg hkr_pos.le θ, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hkr_pos θ)]
        exact hprod
      exact hsum_m.trans hdiv
    have hS₂ : ∑ l ∈ Finset.Ico m k, γ ^ (k - l) * ((l : ℝ) + r₀) ^ (-θ) ≤
        K₂ * ((k : ℝ) + r₀) ^ (-θ) := by
      have hterm : ∀ l ∈ Finset.Ico m k,
          ((l : ℝ) + r₀) ^ (-θ) ≤ (2 / c₀) * ((k : ℝ) + r₀) ^ (-θ) := by
        intro l hl
        have hml : m ≤ l := (Finset.mem_Ico.mp hl).1
        have hk_real : (k : ℝ) ≤ 2 * (l : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * l + 1)
        have hscaled_le : (c₀ / 2) * ((k : ℝ) + r₀) ≤ (l : ℝ) + r₀ := by
          have hl_nn : (0 : ℝ) ≤ l := Nat.cast_nonneg l
          nlinarith [mul_le_mul_of_nonneg_right hc₀_le1 hl_nn]
        have hrpow : ((l : ℝ) + r₀) ^ (-θ) ≤ ((c₀ / 2) * ((k : ℝ) + r₀)) ^ (-θ) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hc₀_pos) hkr_pos) hscaled_le
            (by linarith)
        have hmul_rpow : ((c₀ / 2) * ((k : ℝ) + r₀)) ^ (-θ) =
            (2 / c₀) ^ θ * ((k : ℝ) + r₀) ^ (-θ) := by
          rw [Real.mul_rpow (half_pos hc₀_pos).le hkr_pos.le,
            Real.rpow_neg (half_pos hc₀_pos).le, ← Real.inv_rpow (half_pos hc₀_pos).le, inv_div]
        have h2c0_ge1 : 1 ≤ 2 / c₀ := (one_le_div hc₀_pos).mpr (by linarith)
        have h2theta : (2 / c₀) ^ θ ≤ 2 / c₀ := by
          simpa using Real.rpow_le_rpow_of_exponent_le h2c0_ge1 hθ_one
        rw [hmul_rpow] at hrpow
        exact hrpow.trans (mul_le_mul_of_nonneg_right h2theta (hrpow_pos k).le)
      calc
        ∑ l ∈ Finset.Ico m k, γ ^ (k - l) * ((l : ℝ) + r₀) ^ (-θ)
          ≤ ∑ l ∈ Finset.Ico m k, γ ^ (k - l) * ((2 / c₀) * ((k : ℝ) + r₀) ^ (-θ)) :=
              Finset.sum_le_sum fun l hl ↦
                mul_le_mul_of_nonneg_left (hterm l hl) (pow_nonneg hγ0 _)
        _ = (∑ l ∈ Finset.Ico m k, γ ^ (k - l)) * ((2 / c₀) * ((k : ℝ) + r₀) ^ (-θ)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ l ∈ Finset.range k, γ ^ (k - l)) * ((2 / c₀) * ((k : ℝ) + r₀) ^ (-θ)) :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
              (fun l hl ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2)
              fun l _ _ ↦ pow_nonneg hγ0 _) (by positivity)
        _ ≤ (1 / (1 - γ)) * ((2 / c₀) * ((k : ℝ) + r₀) ^ (-θ)) :=
            mul_le_mul_of_nonneg_right (sum_range_pow_sub_le hγ0 hγ1 k) (by positivity)
        _ = K₂ * ((k : ℝ) + r₀) ^ (-θ) := by dsimp [K₂]; ring
    linarith
  have hgeom_bound : ∀ k : ℕ, γ ^ k ≤ K₃ * ((k : ℝ) + r₀) ^ (-θ) := by
    intro k
    have hkr_pos : 0 < (k : ℝ) + r₀ := by positivity
    have hka_theta : ((k : ℝ) + r₀) ^ θ ≤ r₁ * ((k : ℝ) + 1) := by
      have h1 : ((k : ℝ) + r₀) ^ θ ≤ ((k : ℝ) + r₁) ^ θ :=
        Real.rpow_le_rpow hkr_pos.le (by linarith) hθ_pos.le
      have hkr1_ge1 : 1 ≤ (k : ℝ) + r₁ := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : ((k : ℝ) + r₁) ^ θ ≤ (k : ℝ) + r₁ := by
        simpa using Real.rpow_le_rpow_of_exponent_le hkr1_ge1 hθ_one
      nlinarith [h1.trans h2, Nat.cast_nonneg (α := ℝ) k]
    have hprod : γ ^ k * ((k : ℝ) + r₀) ^ θ ≤ K₃ := by
      calc
        γ ^ k * ((k : ℝ) + r₀) ^ θ ≤ γ ^ k * (r₁ * ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hka_theta (pow_nonneg hγ0 k)
        _ = r₁ * (((k : ℝ) + 1) * γ ^ k) := by ring
        _ ≤ r₁ * (2 / (1 - γ)) :=
            mul_le_mul_of_nonneg_left (add_one_mul_pow_le hγ0 hγ1 k) (by linarith)
        _ = K₃ := by dsimp [K₃]; ring
    rw [Real.rpow_neg hkr_pos.le θ, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hkr_pos θ)]
    exact hprod
  set C : ℝ := max 1 (max (z 0 * r₀ ^ θ) (a * (K₁ + K₂) + b * K₃))
  refine ⟨C, by positivity, fun k ↦ ?_⟩
  cases k with
  | zero =>
      have hr₀_theta_pos : 0 < r₀ ^ θ := Real.rpow_pos_of_pos hr₀ θ
      have hz0_le : z 0 * r₀ ^ θ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      calc
        z 0 = (z 0 * r₀ ^ θ) * (r₀ ^ θ)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hr₀_theta_pos.ne', mul_one]
        _ ≤ C * (r₀ ^ θ)⁻¹ := mul_le_mul_of_nonneg_right hz0_le (inv_nonneg.mpr hr₀_theta_pos.le)
        _ = C * (((0 : ℕ) : ℝ) + r₀) ^ (-θ) := by
            rw [Nat.cast_zero, zero_add, Real.rpow_neg hr₀.le θ]
  | succ m =>
      have h1 := (hbound (m + 1) (by omega)).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hconv_bound (m + 1) (by omega)) ha)
        (mul_le_mul_of_nonneg_left (hgeom_bound (m + 1)) hb))
      have h2 : a * ((K₁ + K₂) * (((m + 1 : ℕ) : ℝ) + r₀) ^ (-θ)) +
            b * (K₃ * (((m + 1 : ℕ) : ℝ) + r₀) ^ (-θ)) =
          (a * (K₁ + K₂) + b * K₃) * (((m + 1 : ℕ) : ℝ) + r₀) ^ (-θ) := by ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (hrpow_pos (m + 1)).le)

/-- Polynomial dominance corollary formulated directly on `ProbabilityTheory.polyStepSize c r₀ θ`
(`c > 0`, `r₀ > 0`, `1 / 2 < θ ≤ 1`). -/
theorem exists_const_exp_conv_polyStepSize {z : ℕ → ℝ} {a b γ c r₀ θ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hc : 0 < c) (hr₀ : 0 < r₀) (hθ_half : 1 / 2 < θ) (hθ_one : θ ≤ 1)
    (hbound : ∀ k ≥ 1,
      z k ≤ a * ∑ l ∈ Finset.range k,
        γ ^ (k - l) * ProbabilityTheory.polyStepSize c r₀ θ l + b * γ ^ k) :
    ∃ C > 0, ∀ k : ℕ, z k ≤ C * ProbabilityTheory.polyStepSize c r₀ θ k := by
  have hbound' : ∀ k ≥ 1,
      z k ≤ (a * c) * ∑ l ∈ Finset.range k, γ ^ (k - l) * ((l : ℝ) + r₀) ^ (-θ) + b * γ ^ k := by
    intro k hk
    have hk_le := hbound k hk
    have hsum_eq :
        ∑ l ∈ Finset.range k, γ ^ (k - l) * ProbabilityTheory.polyStepSize c r₀ θ l =
          c * ∑ l ∈ Finset.range k, γ ^ (k - l) * ((l : ℝ) + r₀) ^ (-θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hl_nn : 0 ≤ (l : ℝ) + r₀ := by positivity
      rw [ProbabilityTheory.polyStepSize_apply, div_eq_mul_inv, ← Real.rpow_neg hl_nn]
      ring
    rw [hsum_eq] at hk_le
    linarith
  obtain ⟨C₀, hC₀_pos, hpoly⟩ :=
    exists_const_exp_conv_le_rpow (mul_nonneg ha hc.le) hb hγ0 hγ1 hr₀ hθ_half hθ_one hbound'
  refine ⟨C₀ / c, div_pos hC₀_pos hc, fun k ↦ ?_⟩
  have hk_nn : 0 ≤ (k : ℝ) + r₀ := by positivity
  have heq : (C₀ / c) * ProbabilityTheory.polyStepSize c r₀ θ k = C₀ * ((k : ℝ) + r₀) ^ (-θ) := by
    rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_neg hk_nn]
    field_simp [hc.ne']
  rw [heq]
  exact hpoly k

/-! ### 3. General Inexact Gradient Descent on Real Inner Product Spaces -/

private lemma inexact_gd_one_step_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x d g : ℕ → E} {α δ : ℕ → ℝ} {xStar : E} {w M L : ℝ} {k : ℕ}
    (hx : x (k + 1) = x k - α k • d k) (hα : 0 ≤ α k)
    (hd : ‖d k‖ ≤ M) (herr : ‖d k - w • g k‖ ≤ L * δ k) (hL : 0 ≤ L) :
    ‖x (k + 1) - xStar‖ ^ 2 ≤
      (1 + α k ^ 2) * ‖x k - xStar‖ ^ 2 - 2 * α k * w * inner ℝ (g k) (x k - xStar) +
        M ^ 2 * α k ^ 2 + L ^ 2 * δ k ^ 2 := by
  have hsub : x (k + 1) - xStar = (x k - xStar) - α k • d k := by
    rw [hx]
    abel
  rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα, real_inner_smul_right]
  have hsplit : inner ℝ (x k - xStar) (d k) =
      w * inner ℝ (g k) (x k - xStar) + inner ℝ (d k - w • g k) (x k - xStar) := by
    have hd_eq : d k = w • g k + (d k - w • g k) := by abel
    conv_lhs => rw [hd_eq]
    rw [inner_add_right, real_inner_smul_right, real_inner_comm (x k - xStar) (g k),
      real_inner_comm (x k - xStar) (d k - w • g k)]
  have herr_term :
      -2 * (α k * inner ℝ (d k - w • g k) (x k - xStar)) ≤
        α k ^ 2 * ‖x k - xStar‖ ^ 2 + L ^ 2 * δ k ^ 2 := by
    have hcs : |inner ℝ (d k - w • g k) (x k - xStar)| ≤ ‖d k - w • g k‖ * ‖x k - xStar‖ :=
      abs_real_inner_le_norm (d k - w • g k) (x k - xStar)
    have herr_abs : ‖d k - w • g k‖ ≤ L * |δ k| :=
      herr.trans (mul_le_mul_of_nonneg_left (le_abs_self (δ k)) hL)
    have hle : -inner ℝ (d k - w • g k) (x k - xStar) ≤ (L * |δ k|) * ‖x k - xStar‖ :=
      (neg_le_abs _).trans (hcs.trans (mul_le_mul_of_nonneg_right herr_abs (norm_nonneg _)))
    have hmul : 2 * α k * (-inner ℝ (d k - w • g k) (x k - xStar)) ≤
        2 * (α k * ‖x k - xStar‖) * (L * |δ k|) :=
      (mul_le_mul_of_nonneg_left hle (by linarith)).trans_eq (by ring)
    have hamgm : 2 * (α k * ‖x k - xStar‖) * (L * |δ k|) ≤
        (α k * ‖x k - xStar‖) ^ 2 + (L * |δ k|) ^ 2 := by
      nlinarith [sq_nonneg (α k * ‖x k - xStar‖ - L * |δ k|)]
    have hid2 : (α k * ‖x k - xStar‖) ^ 2 + (L * |δ k|) ^ 2 =
        α k ^ 2 * ‖x k - xStar‖ ^ 2 + L ^ 2 * δ k ^ 2 := by
      rw [mul_pow L |δ k|, sq_abs]; ring
    linarith
  have hd_term : (α k * ‖d k‖) ^ 2 ≤ M ^ 2 * α k ^ 2 := by
    have hsq : ‖d k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg (d k)) hd 2
    exact ((by ring : (α k * ‖d k‖) ^ 2 = α k ^ 2 * ‖d k‖ ^ 2).symm ▸
      mul_le_mul_of_nonneg_left hsq (sq_nonneg (α k))).trans_eq (by ring)
  rw [hsplit]; linarith

/-- One-step squared-distance recurrence for inexact gradient descent under a convex inner-product
angle condition `0 ≤ ⟪g k, x k - xStar⟫`. -/
theorem inexact_gd_one_step_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x d g : ℕ → E} {α δ : ℕ → ℝ} {xStar : E} {w M L : ℝ} {k : ℕ}
    (hx : x (k + 1) = x k - α k • d k) (hα : 0 ≤ α k) (hw : 0 ≤ w)
    (hd : ‖d k‖ ≤ M) (herr : ‖d k - w • g k‖ ≤ L * δ k) (hL : 0 ≤ L)
    (hconv : 0 ≤ inner ℝ (g k) (x k - xStar)) :
    ‖x (k + 1) - xStar‖ ^ 2 ≤
      (1 + α k ^ 2) * ‖x k - xStar‖ ^ 2 + M ^ 2 * α k ^ 2 + L ^ 2 * δ k ^ 2 := by
  have haux := inexact_gd_one_step_aux (xStar := xStar) hx hα hd herr hL
  have hconv_nonneg : 0 ≤ α k * w * inner ℝ (g k) (x k - xStar) :=
    mul_nonneg (mul_nonneg hα hw) hconv
  linarith

/-- One-step squared-distance contraction inequality for inexact gradient descent under a strong
convexity / secant growth condition `A * ‖x k - xStar‖ ^ 2 ≤ ⟪g k, x k - xStar⟫` with
`α k ≤ w * A`. -/
theorem inexact_gd_one_step_strongConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x d g : ℕ → E} {α δ : ℕ → ℝ} {xStar : E} {w A M L : ℝ} {k : ℕ}
    (hx : x (k + 1) = x k - α k • d k) (hw : 0 ≤ w) (hα0 : 0 ≤ α k)
    (hα_le : α k ≤ w * A) (hd : ‖d k‖ ≤ M) (herr : ‖d k - w • g k‖ ≤ L * δ k) (hL : 0 ≤ L)
    (hsc : A * ‖x k - xStar‖ ^ 2 ≤ inner ℝ (g k) (x k - xStar)) :
    ‖x (k + 1) - xStar‖ ^ 2 ≤
      (1 - w * A * α k) * ‖x k - xStar‖ ^ 2 + M ^ 2 * α k ^ 2 + L ^ 2 * δ k ^ 2 := by
  have haux := inexact_gd_one_step_aux (xStar := xStar) hx hα0 hd herr hL
  have hsc_mul : w * A * α k * ‖x k - xStar‖ ^ 2 ≤ α k * w * inner ℝ (g k) (x k - xStar) :=
    (mul_le_mul_of_nonneg_left hsc (by positivity)).trans_eq' (by ring)
  have hα_sq : α k ^ 2 * ‖x k - xStar‖ ^ 2 ≤ w * A * α k * ‖x k - xStar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith

/-- Global iterate boundedness for inexact gradient descent in the convex regime when
`∑ α_k^2 < ∞` and `∑ (M^2 α_k^2 + L^2 δ_k^2) < ∞`. -/
theorem inexact_gd_bounded_of_convex {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α δ : ℕ → ℝ} {xStar : E} {L M : ℝ}
    (hα : ∀ k, 0 ≤ α k) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hα_sq : Summable (fun k ↦ α k ^ 2))
    (hsum_err : Summable (fun k ↦ M ^ 2 * α k ^ 2 + L ^ 2 * δ k ^ 2))
    (hrec : ∀ k,
      ‖x (k + 1) - xStar‖ ^ 2 ≤
        (1 + α k ^ 2) * ‖x k - xStar‖ ^ 2 + (M ^ 2 * α k ^ 2 + L ^ 2 * δ k ^ 2)) :
    ∀ k : ℕ,
      ‖x k - xStar‖ ^ 2 ≤
        Real.exp (∑' j, α j ^ 2) *
          (‖x 0 - xStar‖ ^ 2 + ∑' j, (M ^ 2 * α j ^ 2 + L ^ 2 * δ j ^ 2)) := by
  let a : ℕ → ℝ := fun k ↦ ‖x k - xStar‖ ^ 2
  let c : ℕ → ℝ := fun k ↦ α k ^ 2
  let b : ℕ → ℝ := fun k ↦ M ^ 2 * α k ^ 2 + L ^ 2 * δ k ^ 2
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ sq_nonneg _
  have hc_nonneg : ∀ k, 0 ≤ c k := fun k ↦ pow_nonneg (hα k) 2
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k ↦
    add_nonneg (mul_nonneg (pow_nonneg hM 2) (pow_nonneg (hα k) 2))
      (mul_nonneg (pow_nonneg hL 2) (sq_nonneg (δ k)))
  have hfin : ∀ k : ℕ,
      a k ≤ Real.exp (∑ j ∈ Finset.range k, c j) * (a 0 + ∑ j ∈ Finset.range k, b j) := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
        have h1 : (1 + c m) * a m ≤ Real.exp (c m) * a m :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (c m)]) (ha_nonneg m)
        have h2 : Real.exp (c m) * a m ≤ Real.exp (c m) *
            (Real.exp (∑ j ∈ Finset.range m, c j) * (a 0 + ∑ j ∈ Finset.range m, b j)) :=
          mul_le_mul_of_nonneg_left ihm (Real.exp_pos (c m)).le
        have hexp_succ : Real.exp (c m) * Real.exp (∑ j ∈ Finset.range m, c j) =
            Real.exp (∑ j ∈ Finset.range (m + 1), c j) := by
          rw [← Real.exp_add, Finset.sum_range_succ, add_comm]
        have h3 : b m ≤ Real.exp (∑ j ∈ Finset.range (m + 1), c j) * b m :=
          (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right
            (Real.one_le_exp (Finset.sum_nonneg fun j _ ↦ hc_nonneg j)) (hb_nonneg m))
        calc
          a (m + 1) ≤ (1 + c m) * a m + b m := hrec m
          _ ≤ Real.exp (c m) *
                (Real.exp (∑ j ∈ Finset.range m, c j) * (a 0 + ∑ j ∈ Finset.range m, b j)) +
                b m := by linarith
          _ = Real.exp (∑ j ∈ Finset.range (m + 1), c j) *
                (a 0 + ∑ j ∈ Finset.range m, b j) + b m := by rw [← mul_assoc, hexp_succ]
          _ ≤ Real.exp (∑ j ∈ Finset.range (m + 1), c j) *
                (a 0 + ∑ j ∈ Finset.range m, b j) +
                Real.exp (∑ j ∈ Finset.range (m + 1), c j) * b m := add_le_add le_rfl h3
          _ = Real.exp (∑ j ∈ Finset.range (m + 1), c j) *
                (a 0 + ∑ j ∈ Finset.range (m + 1), b j) := by
              rw [Finset.sum_range_succ (fun j ↦ b j) m]; ring
  intro k
  calc
    a k ≤ Real.exp (∑ j ∈ Finset.range k, c j) * (a 0 + ∑ j ∈ Finset.range k, b j) := hfin k
    _ ≤ Real.exp (∑' j, c j) * (a 0 + ∑' j, b j) := mul_le_mul
        (Real.exp_le_exp.mpr (hα_sq.sum_le_tsum (Finset.range k) fun j _ ↦ hc_nonneg j))
        (add_le_add le_rfl (hsum_err.sum_le_tsum (Finset.range k) fun j _ ↦ hb_nonneg j))
        (add_nonneg (ha_nonneg 0) (Finset.sum_nonneg fun j _ ↦ hb_nonneg j)) (Real.exp_pos _).le

/-- Trajectory-level convex boundedness combining `Optimization.inexact_gd_one_step_convex` and
`Optimization.inexact_gd_bounded_of_convex`. -/
theorem inexact_gd_bounded_of_convex_trajectory {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x d g : ℕ → E} {α δ : ℕ → ℝ} {xStar : E} {w M L : ℝ}
    (hx : ∀ k, x (k + 1) = x k - α k • d k) (hα : ∀ k, 0 ≤ α k) (hw : 0 ≤ w)
    (hd : ∀ k, ‖d k‖ ≤ M) (herr : ∀ k, ‖d k - w • g k‖ ≤ L * δ k) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hconv : ∀ k, 0 ≤ inner ℝ (g k) (x k - xStar))
    (hα_sq : Summable (fun k ↦ α k ^ 2))
    (hsum_err : Summable (fun k ↦ M ^ 2 * α k ^ 2 + L ^ 2 * δ k ^ 2)) :
    ∀ k : ℕ,
      ‖x k - xStar‖ ^ 2 ≤
        Real.exp (∑' j, α j ^ 2) *
          (‖x 0 - xStar‖ ^ 2 + ∑' j, (M ^ 2 * α j ^ 2 + L ^ 2 * δ j ^ 2)) :=
  inexact_gd_bounded_of_convex hα hL hM hα_sq hsum_err fun k ↦
    (inexact_gd_one_step_convex (hx k) (hα k) hw (hd k) (herr k) hL (hconv k)).trans_eq
      (add_assoc _ _ _)

private lemma exp_product_tail_bound {u α β : ℕ → ℝ} {μ : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hβ : ∀ k, 0 ≤ β k)
    (hα_lim : Tendsto α atTop (𝓝 0)) {K₀ : ℕ}
    (hrec : ∀ k ≥ K₀, u (k + 1) ≤ (1 - μ * α k) * u k + β k) :
    ∃ K₁ ≥ K₀, ∀ k ≥ K₁,
      u k ≤ Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
        (Real.exp (μ * ∑ j ∈ Finset.range K₁, α j) * u K₁ +
          ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j) := by
  have hmul_lim : Tendsto (fun k ↦ μ * α k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hα_lim
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hmul_lim.eventually_lt_const zero_lt_one)
  refine ⟨max K₀ M₀, le_max_left K₀ M₀, fun k hk ↦ ?_⟩
  set K₁ : ℕ := max K₀ M₀
  have hind : ∀ m : ℕ,
      u (K₁ + m) ≤
        Real.exp (-μ * ∑ j ∈ Finset.Ico K₁ (K₁ + m), α j) * u K₁ +
          ∑ j ∈ Finset.Ico K₁ (K₁ + m),
            Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) (K₁ + m), α l) * β j := by
    intro m
    induction m with
    | zero =>
        simp only [add_zero, Finset.Ico_self, Finset.sum_empty, mul_zero, Real.exp_zero, one_mul,
          le_refl]
    | succ r ihr =>
        set n : ℕ := K₁ + r
        have hstep : u (n + 1) ≤ (1 - μ * α n) * u n + β n := hrec n (by omega)
        have hmul_u : (1 - μ * α n) * u n ≤ Real.exp (-μ * α n) * u n :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-μ * α n)]) (hu n)
        have hmul_ih :
            Real.exp (-μ * α n) * u n ≤
              Real.exp (-μ * α n) *
                (Real.exp (-μ * ∑ j ∈ Finset.Ico K₁ n, α j) * u K₁ +
                  ∑ j ∈ Finset.Ico K₁ n,
                    Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) n, α l) * β j) :=
          mul_le_mul_of_nonneg_left ihr (Real.exp_pos _).le
        have hhead :
            Real.exp (-μ * α n) * (Real.exp (-μ * ∑ j ∈ Finset.Ico K₁ n, α j) * u K₁) =
              Real.exp (-μ * ∑ j ∈ Finset.Ico K₁ (n + 1), α j) * u K₁ := by
          rw [← mul_assoc, ← Real.exp_add, Finset.sum_Ico_succ_top (by omega : K₁ ≤ n)]
          congr 2; ring
        have htail :
            Real.exp (-μ * α n) *
                ∑ j ∈ Finset.Ico K₁ n,
                  Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) n, α l) * β j =
              ∑ j ∈ Finset.Ico K₁ n,
                Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) (n + 1), α l) * β j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j < n := (Finset.mem_Ico.mp hj).2
          rw [← mul_assoc, ← Real.exp_add, Finset.sum_Ico_succ_top (by omega : j + 1 ≤ n)]
          congr 2; ring
        have hlast : β n = Real.exp (-μ * ∑ l ∈ Finset.Ico (n + 1) (n + 1), α l) * β n := by
          simp
        have hsum_succ :
            (∑ j ∈ Finset.Ico K₁ n,
              Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) (n + 1), α l) * β j) +
              Real.exp (-μ * ∑ l ∈ Finset.Ico (n + 1) (n + 1), α l) * β n =
              ∑ j ∈ Finset.Ico K₁ (n + 1),
                Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) (n + 1), α l) * β j :=
          (Finset.sum_Ico_succ_top (by omega : K₁ ≤ n)
            (fun j ↦ Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) (n + 1), α l) * β j)).symm
        rw [show K₁ + (r + 1) = n + 1 from by omega]
        calc
          u (n + 1) ≤ Real.exp (-μ * α n) * u n + β n :=
            hstep.trans (add_le_add hmul_u le_rfl)
          _ ≤ Real.exp (-μ * α n) *
                (Real.exp (-μ * ∑ j ∈ Finset.Ico K₁ n, α j) * u K₁ +
                  ∑ j ∈ Finset.Ico K₁ n,
                    Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) n, α l) * β j) + β n :=
              add_le_add hmul_ih le_rfl
          _ = Real.exp (-μ * ∑ j ∈ Finset.Ico K₁ (n + 1), α j) * u K₁ +
                ((∑ j ∈ Finset.Ico K₁ n,
                  Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) (n + 1), α l) * β j) +
                  Real.exp (-μ * ∑ l ∈ Finset.Ico (n + 1) (n + 1), α l) * β n) := by
              rw [mul_add, hhead, htail]; (conv_lhs => rhs; rw [hlast]); ring
          _ = Real.exp (-μ * ∑ j ∈ Finset.Ico K₁ (n + 1), α j) * u K₁ +
                ∑ j ∈ Finset.Ico K₁ (n + 1),
                  Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) (n + 1), α l) * β j := by
              rw [hsum_succ]
  have hbound_k := hind (k - K₁)
  rw [show K₁ + (k - K₁) = k from by omega] at hbound_k
  have hsplit_head :
      Real.exp (-μ * ∑ j ∈ Finset.Ico K₁ k, α j) =
        Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
          Real.exp (μ * ∑ j ∈ Finset.range K₁, α j) := by
    rw [← Real.exp_add]; congr 1; rw [← Finset.sum_range_add_sum_Ico α hk]; ring
  have hsplit_tail : ∀ j ∈ Finset.Ico K₁ k,
      Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) k, α l) =
        Real.exp (-μ * ∑ l ∈ Finset.range k, α l) *
          Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) := by
    intro j hj
    have hjk : j + 1 ≤ k := (Finset.mem_Ico.mp hj).2
    rw [← Real.exp_add]; congr 1; rw [← Finset.sum_range_add_sum_Ico α hjk]; ring
  have htail_le :
      ∑ j ∈ Finset.Ico K₁ k,
        Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) k, α l) * β j ≤
        Real.exp (-μ * ∑ l ∈ Finset.range k, α l) *
          ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j := by
    calc
      ∑ j ∈ Finset.Ico K₁ k, Real.exp (-μ * ∑ l ∈ Finset.Ico (j + 1) k, α l) * β j
        = Real.exp (-μ * ∑ l ∈ Finset.range k, α l) *
            ∑ j ∈ Finset.Ico K₁ k,
              Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hsplit_tail j hj, mul_assoc]
      _ ≤ Real.exp (-μ * ∑ l ∈ Finset.range k, α l) *
            ∑ j ∈ Finset.range k,
              Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            fun j _ _ ↦ mul_nonneg (Real.exp_pos _).le (hβ j)) (Real.exp_pos _).le
  rw [hsplit_head] at hbound_k
  calc
    u k ≤ Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
          Real.exp (μ * ∑ j ∈ Finset.range K₁, α j) * u K₁ +
          Real.exp (-μ * ∑ l ∈ Finset.range k, α l) *
            ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j :=
        hbound_k.trans (add_le_add le_rfl htail_le)
    _ = Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
          (Real.exp (μ * ∑ j ∈ Finset.range K₁, α j) * u K₁ +
            ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j) := by ring

private lemma tendsto_zero_of_exp_product_tail {u α β : ℕ → ℝ} {μ C₁ : ℝ} (hμ : 0 < μ)
    (hC₁ : 0 < C₁) (hu : ∀ k, 0 ≤ u k) (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hα_nsum : ¬ Summable α) (hβ_sum : Summable β) {K₁ : ℕ}
    (hbound : ∀ k ≥ K₁,
      u k ≤ C₁ * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
        (u K₁ + ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j)) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hβ_sum.tendsto_sum_tsum_nat (ε / (4 * C₁))
    (by positivity)
  set H : ℝ :=
    u K₁ + ∑ j ∈ Finset.range J, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j
  have hH_nonneg : 0 ≤ H :=
    add_nonneg (hu K₁) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_pos _).le (hβ j))
  have hsum_atTop : Tendsto (fun k ↦ ∑ l ∈ Finset.range k, α l) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hα).mp hα_nsum
  have hexp_zero :
      Tendsto (fun k ↦ C₁ * Real.exp (-μ * ∑ l ∈ Finset.range k, α l) * (H + 1))
        atTop (𝓝 0) := by
    have hneg : Tendsto (fun k ↦ -μ * ∑ l ∈ Finset.range k, α l) atTop atBot := by
      rw [tendsto_atTop_atBot]
      intro b
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hsum_atTop (-b / μ)
      refine ⟨N, fun k hk ↦ ?_⟩
      have h2 : -b ≤ μ * ∑ l ∈ Finset.range k, α l := (div_le_iff₀' hμ).mp (hN k hk)
      linarith
    have h0 :
        Tendsto (fun k ↦ C₁ * Real.exp (-μ * ∑ l ∈ Finset.range k, α l) * (H + 1))
          atTop (𝓝 (C₁ * 0 * (H + 1))) :=
      (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)).mul_const (H + 1)
    simpa only [mul_zero, zero_mul] using h0
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hexp_zero (ε / 2) (half_pos hε)
  refine ⟨max (max K₁ J) M₁, fun k hk ↦ ?_⟩
  have hkK₁ : K₁ ≤ k := le_trans (le_trans (le_max_left K₁ J) (le_max_left _ M₁)) hk
  have hkJ : J ≤ k := le_trans (le_trans (le_max_right K₁ J) (le_max_left _ M₁)) hk
  have hkM₁ : M₁ ≤ k := le_trans (le_max_right _ M₁) hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu k)]
  have hk_bound := hbound k hkK₁
  rw [← Finset.sum_range_add_sum_Ico
    (fun j ↦ Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j) hkJ] at hk_bound
  have hhead : C₁ * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) * H < ε / 2 := by
    have hle :
        C₁ * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) * H ≤
          C₁ * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) * (H + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₁.le (Real.exp_pos _).le)
    have hlt := hM₁ k hkM₁
    have hnonneg : 0 ≤ C₁ * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) * (H + 1) :=
      mul_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hlt
    linarith
  have htail :
      C₁ * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
        ∑ j ∈ Finset.Ico J k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j < ε / 2 := by
    have hsum_le :
        Real.exp (-μ * ∑ l ∈ Finset.range k, α l) *
          ∑ j ∈ Finset.Ico J k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j ≤
          ∑ j ∈ Finset.Ico J k, β j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : j + 1 ≤ k := (Finset.mem_Ico.mp hj).2
      have hsub : ∑ l ∈ Finset.range (j + 1), α l ≤ ∑ l ∈ Finset.range k, α l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) fun l _ _ ↦ hα l
      have hexp_le :
          Real.exp (-μ * ∑ l ∈ Finset.range k, α l) *
            Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hexp_le (hβ j)).trans_eq (one_mul _)
    have hIco_lt : ∑ j ∈ Finset.Ico J k, β j < ε / (2 * C₁) := by
      have hsub_eq :
          ∑ j ∈ Finset.Ico J k, β j =
            (∑ j ∈ Finset.range k, β j) - (∑ j ∈ Finset.range J, β j) := by
        linarith [Finset.sum_range_add_sum_Ico β hkJ]
      have hk_dist := hJ k hkJ
      have hJ_dist := hJ J le_rfl
      rw [Real.dist_eq] at hk_dist hJ_dist
      have h1 : (∑ j ∈ Finset.range k, β j) - (∑' j, β j) < ε / (4 * C₁) :=
        (le_abs_self _).trans_lt hk_dist
      have h2 : (∑' j, β j) - (∑ j ∈ Finset.range J, β j) < ε / (4 * C₁) := by
        rw [← neg_sub]; exact (neg_le_abs _).trans_lt hJ_dist
      have hhalf : ε / (4 * C₁) + ε / (4 * C₁) = ε / (2 * C₁) := by ring
      rw [hsub_eq]; linarith
    have hmul_lt : C₁ * ∑ j ∈ Finset.Ico J k, β j < ε / 2 :=
      (mul_lt_mul_of_pos_left hIco_lt hC₁).trans_eq (by field_simp [hC₁.ne'])
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsum_le hC₁.le).trans_lt hmul_lt
  have hcomb :
      C₁ * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
        (u K₁ + (∑ j ∈ Finset.range J, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j +
          ∑ j ∈ Finset.Ico J k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j)) < ε := by
    have hsplit_eq :
        C₁ * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
          (u K₁ + (∑ j ∈ Finset.range J, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j +
            ∑ j ∈ Finset.Ico J k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j)) =
          C₁ * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) * H +
            C₁ * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
              ∑ j ∈ Finset.Ico J k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j := by
      dsimp [H]; ring
    linarith
  exact hk_bound.trans_lt hcomb

/-- Exponential-product upper bound and asymptotic convergence to zero for an eventual
contraction recurrence `u (k + 1) ≤ (1 - μ * α k) * u k + β k` (`k ≥ K₀`), with initial-window
aggregate `∑ j ∈ Finset.range (K₀ + 1), u j`. -/
theorem inexact_gd_exp_product_and_tendsto_of_K₀ {u α β : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hu : ∀ k, 0 ≤ u k) (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hα_lim : Tendsto α atTop (𝓝 0)) (hα_nsum : ¬ Summable α) (hβ_sum : Summable β)
    (K₀ : ℕ) (hrec : ∀ k ≥ K₀, u (k + 1) ≤ (1 - μ * α k) * u k + β k) :
    (∃ C > 0, ∀ k : ℕ,
      u k ≤ C * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
        ((∑ j ∈ Finset.range (K₀ + 1), u j) +
          ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j)) ∧
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨K₁, hK₁_K₀, htail⟩ := exp_product_tail_bound hu hβ hα_lim hrec
  set U₀ : ℝ := ∑ j ∈ Finset.range (K₀ + 1), u j
  have hU₀_nonneg : 0 ≤ U₀ := Finset.sum_nonneg fun j _ ↦ hu j
  have hK₀_le_U₀ : u K₀ ≤ U₀ :=
    Finset.single_le_sum (fun j _ ↦ hu j) (Finset.mem_range.mpr (Nat.lt_succ_self K₀))
  have hK₁_le :
      u K₁ ≤ U₀ + ∑ j ∈ Finset.range K₁, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j := by
    have hstep_le : ∀ k ≥ K₀, u (k + 1) ≤ u k + β k := fun k hk ↦ by
      have h1 : (1 - μ * α k) * u k ≤ u k := by
        nlinarith [mul_nonneg hμ.le (mul_nonneg (hα k) (hu k))]
      linarith [hrec k hk]
    have hind_u : ∀ m : ℕ, u (K₀ + m) ≤ u K₀ + ∑ j ∈ Finset.Ico K₀ (K₀ + m), β j := by
      intro m
      induction m with
      | zero => simp
      | succ r ihr =>
          have h1 := hstep_le (K₀ + r) (by omega)
          rw [show K₀ + (r + 1) = (K₀ + r) + 1 from by omega,
            Finset.sum_Ico_succ_top (by omega : K₀ ≤ K₀ + r)]
          linarith
    have hIco_le := hind_u (K₁ - K₀)
    rw [show K₀ + (K₁ - K₀) = K₁ from by omega] at hIco_le
    have hβ_exp :
        ∑ j ∈ Finset.Ico K₀ K₁, β j ≤
          ∑ j ∈ Finset.range K₁, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j := by
      calc
        ∑ j ∈ Finset.Ico K₀ K₁, β j
          ≤ ∑ j ∈ Finset.Ico K₀ K₁,
              Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hexp1 : 1 ≤ Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) :=
                Real.one_le_exp (mul_nonneg hμ.le (Finset.sum_nonneg fun l _ ↦ hα l))
              exact (one_mul (β j)).symm.le.trans (mul_le_mul_of_nonneg_right hexp1 (hβ j))
        _ ≤ ∑ j ∈ Finset.range K₁,
              Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
              fun j _ _ ↦ mul_nonneg (Real.exp_pos _).le (hβ j)
    linarith
  set C₁ : ℝ := Real.exp (μ * ∑ j ∈ Finset.range K₁, α j)
  have hC₁_pos : 0 < C₁ := Real.exp_pos _
  have hC₁_ge1 : 1 ≤ C₁ :=
    Real.one_le_exp (mul_nonneg hμ.le (Finset.sum_nonneg fun j _ ↦ hα j))
  let S_fn : ℕ → ℝ :=
    fun k ↦ U₀ + ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j
  have hS_nonneg : ∀ k, 0 ≤ S_fn k := fun k ↦
    add_nonneg hU₀_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_pos _).le (hβ j))
  have htail_U₀ : ∀ k ≥ K₁,
      u k ≤ (2 * C₁) * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) * S_fn k := by
    intro k hk
    have hS_le : S_fn K₁ ≤ S_fn k :=
      add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
        fun j _ _ ↦ mul_nonneg (Real.exp_pos _).le (hβ j))
    have hinner :
        C₁ * u K₁ + ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j ≤
          (2 * C₁) * S_fn k := by
      have h1 : C₁ * u K₁ ≤ C₁ * S_fn K₁ := mul_le_mul_of_nonneg_left hK₁_le hC₁_pos.le
      have h2 :
          ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j ≤
            C₁ * S_fn k :=
        (le_add_of_nonneg_left hU₀_nonneg).trans
          ((one_mul (S_fn k)).symm.le.trans (mul_le_mul_of_nonneg_right hC₁_ge1 (hS_nonneg k)))
      have h3 : C₁ * S_fn K₁ ≤ C₁ * S_fn k := mul_le_mul_of_nonneg_left hS_le hC₁_pos.le
      linarith
    calc
      u k ≤ Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
            (C₁ * u K₁ +
              ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j) :=
          htail k hk
      _ ≤ Real.exp (-μ * ∑ j ∈ Finset.range k, α j) * ((2 * C₁) * S_fn k) :=
          mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
      _ = (2 * C₁) * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) * S_fn k := by ring
  let D : ℕ → ℝ := fun k ↦ Real.exp (-μ * ∑ j ∈ Finset.range k, α j) * S_fn k
  have hD_nonneg : ∀ k, 0 ≤ D k := fun k ↦ mul_nonneg (Real.exp_pos _).le (hS_nonneg k)
  have hzero_imp : ∀ k < K₁, D k = 0 → u k = 0 := by
    intro k hk hDk
    have hsum0 : S_fn k = 0 := (mul_eq_zero.mp hDk).resolve_left (Real.exp_pos _).ne'
    have hsum_nonneg :
        0 ≤ ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_pos _).le (hβ j)
    have hU₀_zero : U₀ = 0 := by dsimp [S_fn] at hsum0; linarith
    have hβ_sum_zero :
        ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j = 0 := by
      dsimp [S_fn] at hsum0; linarith
    have hβ_zero : ∀ j ∈ Finset.range k, β j = 0 := fun j hj ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ mul_nonneg (Real.exp_pos _).le (hβ i))).mp hβ_sum_zero j hj)).resolve_left
        (Real.exp_pos _).ne'
    by_cases hkK₀ : k ≤ K₀
    · have huk_le : u k ≤ U₀ :=
        Finset.single_le_sum (fun j _ ↦ hu j) (Finset.mem_range.mpr (by omega))
      linarith [hu k]
    · have huK₀_zero : u K₀ = 0 := by linarith [hu K₀]
      have hind_zero : ∀ m : ℕ, K₀ + m ≤ k → u (K₀ + m) = 0 := by
        intro m
        induction m with
        | zero => intro _; simpa using huK₀_zero
        | succ r ihr =>
            intro hrm
            have hβr : β (K₀ + r) = 0 := hβ_zero (K₀ + r) (Finset.mem_range.mpr (by omega))
            have hstep := hrec (K₀ + r) (by omega)
            rw [ihr (by omega), hβr, mul_zero, add_zero] at hstep
            rw [show K₀ + (r + 1) = (K₀ + r) + 1 from by omega]
            linarith [hu ((K₀ + r) + 1)]
      rw [show k = K₀ + (k - K₀) from by omega]
      exact hind_zero (k - K₀) (by omega)
  set C : ℝ := max (2 * C₁) (1 + ∑ k ∈ Finset.range K₁, u k / D k)
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range K₁, u k / D k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (hu k) (hD_nonneg k)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_right (2 * C₁) _)
  refine ⟨⟨C, hC_pos, fun k ↦ ?_⟩, ?_⟩
  · change u k ≤ C * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) * S_fn k
    by_cases hk : K₁ ≤ k
    · exact (htail_U₀ k hk).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left (2 * C₁) _) (Real.exp_pos _).le) (hS_nonneg k))
    · have hk_lt : k < K₁ := not_le.mp hk
      by_cases hDk : D k = 0
      · rw [hzero_imp k hk_lt hDk]
        exact mul_nonneg (mul_nonneg hC_pos.le (Real.exp_pos _).le) (hS_nonneg k)
      · have hDk_pos : 0 < D k := lt_of_le_of_ne (hD_nonneg k) (Ne.symm hDk)
        have hle_sum : u k / D k ≤ ∑ j ∈ Finset.range K₁, u j / D j :=
          Finset.single_le_sum (fun j _ ↦ div_nonneg (hu j) (hD_nonneg j))
            (Finset.mem_range.mpr hk_lt)
        have hratio_le : u k / D k ≤ C :=
          (by linarith : u k / D k ≤ 1 + ∑ j ∈ Finset.range K₁, u j / D j).trans
            (le_max_right (2 * C₁) _)
        rw [mul_assoc]
        exact (div_mul_cancel₀ (u k) hDk_pos.ne').symm.le.trans
          (mul_le_mul_of_nonneg_right hratio_le hDk_pos.le)
  · have htail_K₁ : ∀ k ≥ K₁,
        u k ≤ C₁ * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
          (u K₁ + ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j) := by
      intro k hk
      have hs : 0 ≤ ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_pos _).le (hβ j)
      have hinner_K₁ :
          C₁ * u K₁ + ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j ≤
            C₁ * (u K₁ +
              ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j) := by
        linarith [(one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hC₁_ge1 hs)]
      calc
        u k ≤ Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
              (C₁ * u K₁ +
                ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j) :=
            htail k hk
        _ ≤ Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
              (C₁ * (u K₁ +
                ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j)) :=
            mul_le_mul_of_nonneg_left hinner_K₁ (Real.exp_pos _).le
        _ = C₁ * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
              (u K₁ +
                ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j) := by
            ring
    exact tendsto_zero_of_exp_product_tail hμ hC₁_pos hu hα hβ hα_nsum hβ_sum htail_K₁

/-- Exponential-product upper bound and convergence to zero under an existential tail
contraction hypothesis `∃ K₀ : ℕ, ∀ k ≥ K₀, u (k + 1) ≤ (1 - μ * α k) * u k + β k`. -/
theorem inexact_gd_exp_product_and_tendsto {u α β : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hu : ∀ k, 0 ≤ u k) (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hα_lim : Tendsto α atTop (𝓝 0)) (hα_nsum : ¬ Summable α) (hβ_sum : Summable β)
    (hrec : ∃ K₀ : ℕ, ∀ k ≥ K₀, u (k + 1) ≤ (1 - μ * α k) * u k + β k) :
    (∃ C > 0, ∃ K₀ : ℕ, ∀ k : ℕ,
      u k ≤ C * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
        ((∑ j ∈ Finset.range (K₀ + 1), u j) +
          ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j)) ∧
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨K₀, hK₀⟩ := hrec
  obtain ⟨⟨C, hC, hbound⟩, hlim⟩ :=
    inexact_gd_exp_product_and_tendsto_of_K₀ hμ hu hα hβ hα_lim hα_nsum hβ_sum K₀ hK₀
  exact ⟨⟨C, hC, K₀, hbound⟩, hlim⟩

/-- When the contraction recurrence `u (k + 1) ≤ (1 - μ * α k) * u k + β k` holds for all
`k : ℕ` (`K₀ = 0`), the initial-window aggregate reduces directly to `u 0`. -/
theorem inexact_gd_exp_product_and_tendsto_of_forall {u α β : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hu : ∀ k, 0 ≤ u k) (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hα_lim : Tendsto α atTop (𝓝 0)) (hα_nsum : ¬ Summable α) (hβ_sum : Summable β)
    (hrec : ∀ k : ℕ, u (k + 1) ≤ (1 - μ * α k) * u k + β k) :
    (∃ C > 0, ∀ k : ℕ,
      u k ≤ C * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
        (u 0 + ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j)) ∧
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨⟨C, hC, hbound⟩, hlim⟩ :=
    inexact_gd_exp_product_and_tendsto_of_K₀ hμ hu hα hβ hα_lim hα_nsum hβ_sum 0
      (fun k _ ↦ hrec k)
  simp only [zero_add, Finset.range_one, Finset.sum_singleton] at hbound
  exact ⟨⟨C, hC, hbound⟩, hlim⟩

/-- End-to-end convergence of inexact gradient descent in a real inner product space under a
strong convexity / secant growth condition, diminishing non-summable step sizes, and
square-summable step sizes and gradient errors. -/
theorem inexact_gd_tendsto_of_strongConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x d g : ℕ → E} {α δ : ℕ → ℝ} {xStar : E} {w A M L : ℝ}
    (hx : ∀ k, x (k + 1) = x k - α k • d k) (hw : 0 < w) (hA : 0 < A)
    (hα0 : ∀ k, 0 ≤ α k) (hα_lim : Tendsto α atTop (𝓝 0)) (hα_nsum : ¬ Summable α)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) (hδ_sq : Summable (fun k ↦ δ k ^ 2))
    (hd : ∀ k, ‖d k‖ ≤ M) (herr : ∀ k, ‖d k - w • g k‖ ≤ L * δ k) (hL : 0 ≤ L)
    (hsc : ∀ k, A * ‖x k - xStar‖ ^ 2 ≤ inner ℝ (g k) (x k - xStar)) :
    Tendsto (fun k ↦ ‖x k - xStar‖ ^ 2) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 xStar) := by
  have hwA : 0 < w * A := mul_pos hw hA
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hα_lim.eventually_lt_const hwA)
  have hrec : ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ‖x (k + 1) - xStar‖ ^ 2 ≤
        (1 - (w * A) * α k) * ‖x k - xStar‖ ^ 2 + (M ^ 2 * α k ^ 2 + L ^ 2 * δ k ^ 2) :=
    ⟨K₀, fun k hk ↦
      (inexact_gd_one_step_strongConvex (hx k) hw.le (hα0 k) (hK₀ k hk).le
        (hd k) (herr k) hL (hsc k)).trans_eq (add_assoc _ _ _)⟩
  have hβ_sum : Summable (fun k ↦ M ^ 2 * α k ^ 2 + L ^ 2 * δ k ^ 2) :=
    (hα_sq.mul_left (M ^ 2)).add (hδ_sq.mul_left (L ^ 2))
  have hsq_lim : Tendsto (fun k ↦ ‖x k - xStar‖ ^ 2) atTop (𝓝 0) :=
    (inexact_gd_exp_product_and_tendsto hwA (fun k ↦ sq_nonneg _) hα0
      (fun k ↦ by positivity) hα_lim hα_nsum hβ_sum hrec).2
  have hnorm_lim : Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖x k - xStar‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg (x k - xStar))
  exact ⟨hsq_lim, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim⟩

/-- Sharpness witness: when the contraction recurrence only starts at `K₀ > 0` (`K₀ = 2`),
pre-contraction steps (`k < K₀`) are unconstrained so `u 0` alone cannot bound `u k` even when
`β = 0`. -/
theorem exists_exp_product_init_counterexample :
    ∃ (u α β : ℕ → ℝ) (μ : ℝ),
      0 < μ ∧ (∀ k, 0 ≤ u k) ∧ (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ β k) ∧
      Tendsto α atTop (𝓝 0) ∧ ¬ Summable α ∧ Summable β ∧
      (∃ K₀ : ℕ, ∀ k ≥ K₀, u (k + 1) ≤ (1 - μ * α k) * u k + β k) ∧
      ¬ (∃ C : ℝ, ∀ k : ℕ,
        u k ≤ C * Real.exp (-μ * ∑ j ∈ Finset.range k, α j) *
          (u 0 + ∑ j ∈ Finset.range k, Real.exp (μ * ∑ l ∈ Finset.range (j + 1), α l) * β j)) := by
  let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let u : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
  have hu0 : ∀ k, 0 ≤ u k := fun k ↦ by dsimp [u]; split_ifs <;> norm_num
  refine ⟨u, α, fun _ ↦ 0, 1, by norm_num, hu0, ?_, fun _ ↦ le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; dsimp [α]; positivity
  · have hshift : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 2)
    exact hshift.congr fun k ↦ by simp [α]
  · intro hsum
    have hsum2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) :=
      hsum.congr fun k ↦ by simp [α]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp hsum2)
  · simp [summable_zero]
  · refine ⟨2, fun k hk ↦ ?_⟩
    have hk1 : k + 1 ≠ 1 := by omega
    have hu_succ : u (k + 1) = 0 := by dsimp [u]; exact ite_eq_right (fun h ↦ hk1 h)
    have hα_le : α k ≤ 1 := by
      dsimp [α]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    rw [hu_succ, add_zero]
    exact mul_nonneg (by linarith) (hu0 k)
  · rintro ⟨C, hC⟩
    have h1 := hC 1
    dsimp [u] at h1
    norm_num at h1

end Optimization
