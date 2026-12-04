module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Monotone Tail-Sum Tauberian Theorem, Power-Law Abelian Converse, and Cauchy-Product Tails

This module proves the discrete monotone tail-sum Tauberian theorem (Bingham–Goldie–Teugels
Corollary 1.7.3), its power-law Abelian converse with explicit two-sided tail-sum bounds, and the
tail-sum asymptotic decomposition for Cauchy products of power-law dominated sequences, together
with concrete positive and sharpness witnesses.

## Main declarations

- `Asymptotics.rpow_tail_tsum_bounds`, `Asymptotics.tsum_add_one_rpow_tail_le`,
  `Asymptotics.tendsto_rpow_mul_tsum_tail_rpow`: elementary mean-value bounds and exact limit
  $n^\rho \sum_{m=0}^\infty (n + m)^{-\rho - 1} \to 1 / \rho$ for $\rho > 0$.
- `Asymptotics.summable_norm_of_tendsto_rpow_mul`, `Asymptotics.summable_of_tendsto_rpow_mul`,
  `Asymptotics.tendsto_rpow_mul_tsum_tail_of_tendsto_rpow_mul`,
  `Asymptotics.isEquivalent_tsum_tail_of_isEquivalent_rpow`: power-law Abelian converse from
  $n^{\rho + 1} a_n \to l$ ($\rho > 0$) to absolute summability and
  $n^\rho \sum_{m=0}^\infty a_{n+m} \to l / \rho$.
- `Asymptotics.tendsto_rpow_mul_of_tendsto_tsum_tail_of_antitone`,
  `Asymptotics.isEquivalent_of_isEquivalent_tsum_tail_of_antitone`: Bingham–Goldie–Teugels
  monotone tail-sum Tauberian theorem inferring $n^{\rho + 1} a_n \to c \rho$ (and
  $a_n \sim c \rho n^{-\rho - 1}$) from $n^\rho \sum_{m=0}^\infty a_{n+m} \to c$ for an
  ultimately non-increasing summable sequence.
- `Asymptotics.summable_of_abs_le_const_mul_add_one_rpow`,
  `Asymptotics.summable_cauchyProduct_of_abs_le_const_mul_add_one_rpow`,
  `Asymptotics.cauchyProduct_tsum_tail_sub_eq`,
  `Asymptotics.tendsto_cauchyProduct_tsum_tail_sub`: exact algebraic identity and $o(n^{-\rho})$
  tail-sum decomposition for the Cauchy product of power-law dominated sequences.
- `Asymptotics.exists_antitone_tendsto_rpow_mul_tsum_tail`,
  `Asymptotics.exists_nonneg_summable_tendsto_tsum_tail_not_tendsto_rpow_mul`: positive witness
  and oscillating sharpness witness showing that ultimate monotonicity cannot be dropped.
-/

public section

open Filter Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Power-Law Tail-Sum Bounds and Abelian Converse -/

private lemma rpow_succ_le_diff_div_le {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    (x + 1) ^ (-ρ - 1) ≤ (x ^ (-ρ) - (x + 1) ^ (-ρ)) / ρ ∧
      (x ^ (-ρ) - (x + 1) ^ (-ρ)) / ρ ≤ x ^ (-ρ - 1) := by
  have hlt : x < x + 1 := lt_add_one x
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-ρ)) (Icc x (x + 1)) :=
    fun t ht ↦ (Real.continuousAt_rpow_const t (-ρ)
      (Or.inl (hx.trans_le ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo x (x + 1),
      HasDerivAt (fun s : ℝ ↦ s ^ (-ρ)) ((-ρ) * t ^ (-ρ - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hx.trans ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-ρ))
    (fun t : ℝ ↦ (-ρ) * t ^ (-ρ - 1)) hlt hcont hderiv
  have hdiff : (x ^ (-ρ) - (x + 1) ^ (-ρ)) / ρ = c ^ (-ρ - 1) := by
    have h1 : (-ρ) * c ^ (-ρ - 1) = (x + 1) ^ (-ρ) - x ^ (-ρ) := by
      simpa [add_sub_cancel_left, div_one] using hslope
    field_simp [hρ.ne']
    linarith
  rw [hdiff]
  have hc_pos : 0 < c := hx.trans hc.1
  have hexp : -ρ - 1 ≤ 0 := by linarith
  exact ⟨Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le hexp,
    Real.rpow_le_rpow_of_nonpos hx hc.1.le hexp⟩

private lemma summable_nat_add_rpow_neg_sub_one {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    Summable (fun m : ℕ ↦ ((n + m : ℕ) : ℝ) ^ (-ρ - 1)) := by
  have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-ρ - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  simpa only [add_comm n] using (summable_nat_add_iff n).mpr hs

private lemma summable_nat_add_one_rpow_neg_sub_one {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    Summable (fun m : ℕ ↦ ((n + m + 1 : ℕ) : ℝ) ^ (-ρ - 1)) := by
  simpa only [Nat.add_right_comm] using summable_nat_add_rpow_neg_sub_one hρ (n + 1)

private lemma sum_range_rpow_neg_sub (ρ : ℝ) (n N : ℕ) :
    (∑ m ∈ Finset.range N, (((n + m : ℕ) : ℝ) ^ (-ρ) - ((n + m + 1 : ℕ) : ℝ) ^ (-ρ))) =
      (n : ℝ) ^ (-ρ) - ((n + N : ℕ) : ℝ) ^ (-ρ) := by
  simpa only [Nat.add_assoc, Nat.add_zero] using
    Finset.sum_range_sub' (fun m ↦ ((n + m : ℕ) : ℝ) ^ (-ρ)) N

/-- Upper bound for the shifted power-law tail sum: for $\rho > 0$ and $n \ge 1$,
$\sum_{m=0}^\infty (n + m + 1)^{-\rho - 1} \le n^{-\rho} / \rho$. -/
theorem tsum_add_one_rpow_tail_le {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n) :
    ∑' m : ℕ, ((n + m + 1 : ℕ) : ℝ) ^ (-ρ - 1) ≤ (n : ℝ) ^ (-ρ) / ρ := by
  have hs := summable_nat_add_one_rpow_neg_sub_one hρ n
  refine le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  have hstep : ∀ m ∈ Finset.range N,
      ((n + m + 1 : ℕ) : ℝ) ^ (-ρ - 1) ≤
        (((n + m : ℕ) : ℝ) ^ (-ρ) - ((n + m + 1 : ℕ) : ℝ) ^ (-ρ)) / ρ := fun m _ ↦ by
    have hnm_pos : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
    have hcast : ((n + m + 1 : ℕ) : ℝ) = ((n + m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact (rpow_succ_le_diff_div_le hρ hnm_pos).1
  calc ∑ m ∈ Finset.range N, ((n + m + 1 : ℕ) : ℝ) ^ (-ρ - 1)
      ≤ ∑ m ∈ Finset.range N,
          (((n + m : ℕ) : ℝ) ^ (-ρ) - ((n + m + 1 : ℕ) : ℝ) ^ (-ρ)) / ρ :=
        Finset.sum_le_sum hstep
    _ = ((n : ℝ) ^ (-ρ) - ((n + N : ℕ) : ℝ) ^ (-ρ)) / ρ := by
        rw [← Finset.sum_div, sum_range_rpow_neg_sub]
    _ ≤ (n : ℝ) ^ (-ρ) / ρ := by
        refine div_le_div_of_nonneg_right ?_ hρ.le
        linarith [Real.rpow_nonneg (Nat.cast_nonneg (n + N)) (-ρ)]

/-- Explicit two-sided mean-value bounds for the power-law tail sum: for $\rho > 0$ and $n \ge 1$,
$n^{-\rho} / \rho \le \sum_{m=0}^\infty (n + m)^{-\rho - 1}
  \le n^{-\rho - 1} + n^{-\rho} / \rho$. -/
theorem rpow_tail_tsum_bounds {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-ρ) / ρ ≤ ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1) ∧
      ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1) ≤ (n : ℝ) ^ (-ρ - 1) + (n : ℝ) ^ (-ρ) / ρ := by
  have hs := summable_nat_add_rpow_neg_sub_one hρ n
  refine ⟨?_, ?_⟩
  · have htend_rhs : Tendsto (fun N : ℕ ↦ ((n : ℝ) ^ (-ρ) - ((n + N : ℕ) : ℝ) ^ (-ρ)) / ρ)
        atTop (𝓝 ((n : ℝ) ^ (-ρ) / ρ)) := by
      have hshift : Tendsto (fun N : ℕ ↦ n + N) atTop atTop :=
        tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun N hN ↦ by omega⟩
      have h0 : Tendsto (fun N : ℕ ↦ ((n + N : ℕ) : ℝ) ^ (-ρ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hρ).comp (tendsto_natCast_atTop_atTop.comp hshift)
      simpa only [sub_zero] using (tendsto_const_nhds.sub h0).div_const ρ
    refine le_of_tendsto_of_tendsto htend_rhs hs.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ ?_)
    have hstep : ∀ m ∈ Finset.range N,
        (((n + m : ℕ) : ℝ) ^ (-ρ) - ((n + m + 1 : ℕ) : ℝ) ^ (-ρ)) / ρ ≤
          ((n + m : ℕ) : ℝ) ^ (-ρ - 1) := fun m _ ↦ by
      have hnm_pos : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
      have hcast : ((n + m + 1 : ℕ) : ℝ) = ((n + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      exact (rpow_succ_le_diff_div_le hρ hnm_pos).2
    calc ((n : ℝ) ^ (-ρ) - ((n + N : ℕ) : ℝ) ^ (-ρ)) / ρ
        = ∑ m ∈ Finset.range N,
            (((n + m : ℕ) : ℝ) ^ (-ρ) - ((n + m + 1 : ℕ) : ℝ) ^ (-ρ)) / ρ := by
          rw [← Finset.sum_div, sum_range_rpow_neg_sub]
      _ ≤ ∑ m ∈ Finset.range N, ((n + m : ℕ) : ℝ) ^ (-ρ - 1) := Finset.sum_le_sum hstep
  · rw [hs.tsum_eq_zero_add, Nat.add_zero]
    have hshift : (∑' m : ℕ, ((n + (m + 1) : ℕ) : ℝ) ^ (-ρ - 1)) =
        ∑' m : ℕ, ((n + m + 1 : ℕ) : ℝ) ^ (-ρ - 1) :=
      tsum_congr fun m ↦ by rw [Nat.add_assoc]
    rw [hshift]
    linarith [tsum_add_one_rpow_tail_le hρ hn]

/-- Exact power-law tail-sum limit: for every $\rho > 0$,
$n^\rho \sum_{m=0}^\infty (n + m)^{-\rho - 1} \to 1 / \rho$ as $n \to \infty$. -/
theorem tendsto_rpow_mul_tsum_tail_rpow {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ρ * ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1))
      atTop (𝓝 (1 / ρ)) := by
  have hupper : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ + 1 / ρ) atTop (𝓝 (1 / ρ)) := by
    simpa only [Function.comp_apply, zero_add] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds (x := 1 / ρ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := 1 / ρ)) hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hcancel : (n : ℝ) ^ ρ * ((n : ℝ) ^ (-ρ) / ρ) = 1 / ρ := by
      rw [← mul_div_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    rw [← hcancel]
    exact mul_le_mul_of_nonneg_left (rpow_tail_tsum_bounds hρ hn).1
      (Real.rpow_nonneg hn_pos.le ρ)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hrhs : (n : ℝ) ^ ρ * ((n : ℝ) ^ (-ρ - 1) + (n : ℝ) ^ (-ρ) / ρ) = (n : ℝ)⁻¹ + 1 / ρ := by
      rw [mul_add, ← Real.rpow_add hn_pos, show ρ + (-ρ - 1) = -1 by ring, Real.rpow_neg_one,
        ← mul_div_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    rw [← hrhs]
    exact mul_le_mul_of_nonneg_left (rpow_tail_tsum_bounds hρ hn).2
      (Real.rpow_nonneg hn_pos.le ρ)

/-- Power-law absolute-summability criterion: if $\rho > 0$ and $n^{\rho + 1} a_n \to l$ as
$n \to \infty$, then $\sum_{n=0}^\infty \|a_n\| < \infty$. -/
theorem summable_norm_of_tendsto_rpow_mul {a : ℕ → ℝ} {ρ l : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ρ + 1) * a n) atTop (𝓝 l)) :
    Summable (fun n : ℕ ↦ ‖a n‖) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  have hdom : Summable (fun k : ℕ ↦ (|l| + 1) * ((max N 1 + k : ℕ) : ℝ) ^ (-ρ - 1)) :=
    (summable_nat_add_rpow_neg_sub_one hρ (max N 1)).mul_left (|l| + 1)
  have hshift : Summable (fun k : ℕ ↦ ‖a (k + max N 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
    have hk_ge : N ≤ k + max N 1 := by omega
    have hk_pos : (0 : ℝ) < (k + max N 1 : ℕ) := by exact_mod_cast (by omega : 0 < k + max N 1)
    have hd : |((k + max N 1 : ℕ) : ℝ) ^ (ρ + 1) * a (k + max N 1) - l| < 1 := by
      simpa only [Real.dist_eq] using hN (k + max N 1) hk_ge
    have hbound : |((k + max N 1 : ℕ) : ℝ) ^ (ρ + 1) * a (k + max N 1)| ≤ |l| + 1 := by
      linarith [abs_sub_abs_le_abs_sub
        (((k + max N 1 : ℕ) : ℝ) ^ (ρ + 1) * a (k + max N 1)) l]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk_pos (ρ + 1))] at hbound
    rw [Real.norm_eq_abs, add_comm (max N 1) k,
      show -ρ - 1 = -(ρ + 1) by ring, Real.rpow_neg hk_pos.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hk_pos (ρ + 1))).mpr (by rwa [mul_comm])
  exact (summable_nat_add_iff (max N 1)).mp hshift

/-- Power-law summability criterion: if $\rho > 0$ and $n^{\rho + 1} a_n \to l$ as $n \to \infty$,
then $a$ is summable. -/
theorem summable_of_tendsto_rpow_mul {a : ℕ → ℝ} {ρ l : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ρ + 1) * a n) atTop (𝓝 l)) :
    Summable a :=
  (summable_norm_of_tendsto_rpow_mul hρ hlim).of_norm

/-- Power-law Abelian tail-sum theorem: if $\rho > 0$ and $n^{\rho + 1} a_n \to l$ as
$n \to \infty$, then $n^\rho \sum_{m=0}^\infty a_{n+m} \to l / \rho$ as $n \to \infty$. -/
theorem tendsto_rpow_mul_tsum_tail_of_tendsto_rpow_mul {a : ℕ → ℝ} {ρ l : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ρ + 1) * a n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ρ * ∑' m : ℕ, a (n + m)) atTop (𝓝 (l / ρ)) := by
  have hs : Summable a := summable_of_tendsto_rpow_mul hρ hlim
  have hmain : Tendsto (fun n : ℕ ↦ l * ((n : ℝ) ^ ρ * ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1)))
      atTop (𝓝 (l / ρ)) := by
    simpa only [mul_one_div] using (tendsto_rpow_mul_tsum_tail_rpow hρ).const_mul l
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim (ε * ρ / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hmain (ε / 2) (half_pos hε)
  refine ⟨max (max N₁ N₂) (max 1 ⌈ρ⌉₊), fun n hn ↦ ?_⟩
  have hn_N₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_N₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_one : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ceil : ⌈ρ⌉₊ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_ρ : ρ ≤ (n : ℝ) := (Nat.le_ceil ρ).trans (by exact_mod_cast hn_ceil)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_one
  have hs_a : Summable (fun m : ℕ ↦ a (n + m)) := by
    simpa only [add_comm n] using (summable_nat_add_iff n).mpr hs
  have hs_p : Summable (fun m : ℕ ↦ ((n + m : ℕ) : ℝ) ^ (-ρ - 1)) :=
    summable_nat_add_rpow_neg_sub_one hρ n
  have hdiff_le : |∑' m : ℕ, (a (n + m) - l * ((n + m : ℕ) : ℝ) ^ (-ρ - 1))| ≤
      (ε * ρ / 4) * ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1) := by
    have hpt : ∀ m : ℕ, ‖a (n + m) - l * ((n + m : ℕ) : ℝ) ^ (-ρ - 1)‖ ≤
        (ε * ρ / 4) * ((n + m : ℕ) : ℝ) ^ (-ρ - 1) := fun m ↦ by
      have hnm_pos : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
      have hpow_pos : 0 < ((n + m : ℕ) : ℝ) ^ (ρ + 1) := Real.rpow_pos_of_pos hnm_pos (ρ + 1)
      have hd : |((n + m : ℕ) : ℝ) ^ (ρ + 1) * a (n + m) - l| < ε * ρ / 4 := by
        simpa only [Real.dist_eq] using hN₁ (n + m) (by omega)
      have hfac : ((n + m : ℕ) : ℝ) ^ (ρ + 1) * (a (n + m) - l * ((n + m : ℕ) : ℝ) ^ (-ρ - 1)) =
          ((n + m : ℕ) : ℝ) ^ (ρ + 1) * a (n + m) - l := by
        rw [mul_sub, ← mul_assoc, mul_comm (((n + m : ℕ) : ℝ) ^ (ρ + 1)) l, mul_assoc,
          ← Real.rpow_add hnm_pos, show (ρ + 1) + (-ρ - 1) = 0 by ring, Real.rpow_zero, mul_one]
      have hrhs : (ε * ρ / 4) * ((n + m : ℕ) : ℝ) ^ (-ρ - 1) =
          (ε * ρ / 4) / ((n + m : ℕ) : ℝ) ^ (ρ + 1) := by
        rw [show -ρ - 1 = -(ρ + 1) by ring, Real.rpow_neg hnm_pos.le, ← div_eq_mul_inv]
      rw [Real.norm_eq_abs, hrhs, le_div_iff₀ hpow_pos, mul_comm, ← abs_of_pos hpow_pos,
        ← abs_mul, hfac]
      exact hd.le
    have hnorm_sum : Summable (fun m : ℕ ↦ ‖a (n + m) - l * ((n + m : ℕ) : ℝ) ^ (-ρ - 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hs_p.mul_left _)
    calc |∑' m : ℕ, (a (n + m) - l * ((n + m : ℕ) : ℝ) ^ (-ρ - 1))|
        = ‖∑' m : ℕ, (a (n + m) - l * ((n + m : ℕ) : ℝ) ^ (-ρ - 1))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖a (n + m) - l * ((n + m : ℕ) : ℝ) ^ (-ρ - 1)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' m : ℕ, (ε * ρ / 4) * ((n + m : ℕ) : ℝ) ^ (-ρ - 1) :=
          hnorm_sum.tsum_le_tsum hpt (hs_p.mul_left _)
      _ = (ε * ρ / 4) * ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1) := tsum_mul_left
  have htail_bound : (n : ℝ) ^ ρ * ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1) ≤ 2 / ρ := by
    have h1 : (n : ℝ) ^ ρ * ((n : ℝ) ^ (-ρ - 1) + (n : ℝ) ^ (-ρ) / ρ) = (n : ℝ)⁻¹ + 1 / ρ := by
      rw [mul_add, ← Real.rpow_add hn_pos, show ρ + (-ρ - 1) = -1 by ring, Real.rpow_neg_one,
        ← mul_div_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    have h2 : (n : ℝ)⁻¹ ≤ 1 / ρ := by
      rw [one_div]
      exact inv_anti₀ hρ hn_ρ
    calc (n : ℝ) ^ ρ * ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1)
        ≤ (n : ℝ) ^ ρ * ((n : ℝ) ^ (-ρ - 1) + (n : ℝ) ^ (-ρ) / ρ) :=
          mul_le_mul_of_nonneg_left (rpow_tail_tsum_bounds hρ hn_one).2
            (Real.rpow_nonneg hn_pos.le ρ)
      _ = (n : ℝ)⁻¹ + 1 / ρ := h1
      _ ≤ 1 / ρ + 1 / ρ := by linarith
      _ = 2 / ρ := by ring
  have hsub_eq : (n : ℝ) ^ ρ * ∑' m : ℕ, a (n + m) -
      l * ((n : ℝ) ^ ρ * ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1)) =
      (n : ℝ) ^ ρ * ∑' m : ℕ, (a (n + m) - l * ((n + m : ℕ) : ℝ) ^ (-ρ - 1)) := by
    rw [hs_a.tsum_sub (hs_p.mul_left l), tsum_mul_left]
    ring
  have hterm1 : |(n : ℝ) ^ ρ * ∑' m : ℕ, a (n + m) -
      l * ((n : ℝ) ^ ρ * ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1))| ≤ ε / 2 := by
    rw [hsub_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos ρ)]
    calc (n : ℝ) ^ ρ * |∑' m : ℕ, (a (n + m) - l * ((n + m : ℕ) : ℝ) ^ (-ρ - 1))|
        ≤ (n : ℝ) ^ ρ * ((ε * ρ / 4) * ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1)) :=
          mul_le_mul_of_nonneg_left hdiff_le (Real.rpow_nonneg hn_pos.le ρ)
      _ = (ε * ρ / 4) * ((n : ℝ) ^ ρ * ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1)) := by ring
      _ ≤ (ε * ρ / 4) * (2 / ρ) := mul_le_mul_of_nonneg_left htail_bound (by positivity)
      _ = ε / 2 := by field_simp [hρ.ne']; ring
  have hterm2 : |l * ((n : ℝ) ^ ρ * ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1)) - l / ρ| < ε / 2 := by
    simpa only [Real.dist_eq] using hN₂ n hn_N₂
  rw [Real.dist_eq]
  linarith [abs_sub_le ((n : ℝ) ^ ρ * ∑' m : ℕ, a (n + m))
    (l * ((n : ℝ) ^ ρ * ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-ρ - 1))) (l / ρ)]

/-- Asymptotic-equivalence form of the power-law Abelian tail-sum theorem: if $\rho > 0$,
$l \ne 0$, and $a_n \sim l n^{-\rho - 1}$ as $n \to \infty$, then
$\sum_{m=0}^\infty a_{n+m} \sim (l / \rho) n^{-\rho}$ as $n \to \infty$. -/
theorem isEquivalent_tsum_tail_of_isEquivalent_rpow {a : ℕ → ℝ} {ρ l : ℝ} (hρ : 0 < ρ)
    (hl : l ≠ 0) (heq : a ~[atTop] fun n : ℕ ↦ l * (n : ℝ) ^ (-ρ - 1)) :
    (fun n : ℕ ↦ ∑' m : ℕ, a (n + m)) ~[atTop] fun n : ℕ ↦ (l / ρ) * (n : ℝ) ^ (-ρ) := by
  have hg_ne : ∀ᶠ n : ℕ in atTop, l * (n : ℝ) ^ (-ρ - 1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_ne_zero hl (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  have hlim_a : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ρ + 1) * a n) atTop (𝓝 l) := by
    have h1 := ((isEquivalent_iff_tendsto_one hg_ne).mp heq).const_mul l
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only [Pi.div_apply]
    rw [show -ρ - 1 = -(ρ + 1) by ring, Real.rpow_neg hn_pos.le]
    field_simp [hl, (Real.rpow_pos_of_pos hn_pos (ρ + 1)).ne']
  have htail := tendsto_rpow_mul_tsum_tail_of_tendsto_rpow_mul hρ hlim_a
  refine isEquivalent_of_tendsto_one ?_
  have hdiv := htail.div_const (l / ρ)
  rw [div_self (div_ne_zero hl hρ.ne')] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Pi.div_apply]
  rw [Real.rpow_neg hn_pos.le]
  field_simp [hl, hρ.ne', (Real.rpow_pos_of_pos hn_pos ρ).ne']

/-! ### 2. Monotone Tail-Sum Tauberian Theorem -/

private lemma tsum_tail_sub_tsum_tail {a : ℕ → ℝ} (hs : Summable a) {m n : ℕ} (hmn : m ≤ n) :
    (∑' k : ℕ, a (m + k)) - ∑' k : ℕ, a (n + k) = ∑ k ∈ Finset.Ico m n, a k := by
  have hsm : Summable (fun k : ℕ ↦ a (m + k)) := by
    simpa only [add_comm m] using (summable_nat_add_iff m).mpr hs
  have hsplit := hsm.sum_add_tsum_nat_add (n - m)
  have htail : (∑' k : ℕ, a (m + (k + (n - m)))) = ∑' k : ℕ, a (n + k) :=
    tsum_congr fun k ↦ by congr 1; omega
  have hfin : (∑ k ∈ Finset.range (n - m), a (m + k)) = ∑ k ∈ Finset.Ico m n, a k := by
    rw [Finset.sum_Ico_eq_sum_range]
  rw [htail, hfin] at hsplit
  linarith

private lemma tendsto_floor_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ ⌊r * (n : ℝ)⌋₊) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨⌈(M : ℝ) / r⌉₊, fun n hn ↦ Nat.le_floor ?_⟩
  have h1 : (⌈(M : ℝ) / r⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (M : ℝ) / r ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
  have h3 := (div_le_iff₀ hr).mp h2
  linarith

private lemma tendsto_floor_mul_div_self {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (⌊r * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 r) := by
  have hlo : Tendsto (fun n : ℕ ↦ r - (n : ℝ)⁻¹) atTop (𝓝 r) := by
    simpa only [Function.comp_apply, sub_zero] using
      (tendsto_const_nhds (x := r)).sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (tendsto_const_nhds (x := r)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt : r * (n : ℝ) - 1 < (⌊r * (n : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (r * (n : ℝ))]
    rw [show r - (n : ℝ)⁻¹ = (r * (n : ℝ) - 1) / (n : ℝ) by field_simp [hn_pos.ne']]
    exact (div_le_div_iff_of_pos_right hn_pos).mpr hlt.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ hn_pos).mpr (Nat.floor_le (by positivity))

private lemma tendsto_rpow_neg_sub_one_div_one_sub (ρ : ℝ) :
    Tendsto (fun t : ℝ ↦ (t ^ (-ρ) - 1) / (1 - t)) (𝓝[≠] 1) (𝓝 ρ) := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ (-ρ)) (-ρ) 1 := by
    simpa only [Real.one_rpow, mul_one] using
      (Real.hasDerivAt_rpow_const (p := -ρ) (x := (1 : ℝ)) (Or.inl one_ne_zero))
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).neg
  rw [neg_neg] at hslope
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  have hne' : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  rw [slope_def_field, Real.one_rpow]
  field_simp [hne, hne']
  ring

private lemma tendsto_div_floor_mul_rpow {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / (⌊r * (n : ℝ)⌋₊ : ℝ)) ^ ρ) atTop (𝓝 (r ^ (-ρ))) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (⌊r * (n : ℝ)⌋₊ : ℝ)) atTop (𝓝 r⁻¹) := by
    simpa only [inv_div] using (tendsto_floor_mul_div_self hr).inv₀ hr.ne'
  have hp := hinv.rpow_const (p := ρ) (Or.inl (inv_ne_zero hr.ne'))
  rwa [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at hp

private lemma eventually_rpow_mul_lt_of_antitone {a : ℕ → ℝ} {ρ c ε : ℝ} {N₀ : ℕ}
    (hs : Summable a) (hN₀ : ∀ m n, N₀ ≤ m → m ≤ n → a n ≤ a m)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ρ * ∑' m : ℕ, a (n + m)) atTop (𝓝 c))
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (ρ + 1) * a n < c * ρ + ε := by
  have hquot_lt : Tendsto (fun t : ℝ ↦ c * ((t ^ (-ρ) - 1) / (1 - t))) (𝓝[<] 1) (𝓝 (c * ρ)) :=
    ((tendsto_rpow_neg_sub_one_div_one_sub ρ).const_mul c).mono_left
      (nhdsWithin_mono 1 fun _ ht ↦ ne_of_lt ht)
  obtain ⟨lam, hlam0, hlam1, hlam_lt⟩ : ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      c * ((lam ^ (-ρ) - 1) / (1 - lam)) < c * ρ + ε / 2 := by
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        0 < t ∧ t < 1 ∧ c * ((t ^ (-ρ) - 1) / (1 - t)) < c * ρ + ε / 2 := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin,
        hquot_lt.eventually (gt_mem_nhds (by linarith : c * ρ < c * ρ + ε / 2))] with t h0 h1 h2
      exact ⟨h0, h1, h2⟩
    exact hev.exists
  have hfloor_top := tendsto_floor_mul_atTop hlam0
  have hfloor_div := tendsto_floor_mul_div_self hlam0
  have hstep_lim : Tendsto (fun n : ℕ ↦
      (((n : ℝ) / (⌊lam * (n : ℝ)⌋₊ : ℝ)) ^ ρ *
          ((⌊lam * (n : ℝ)⌋₊ : ℝ) ^ ρ * ∑' k : ℕ, a (⌊lam * (n : ℝ)⌋₊ + k)) -
        (n : ℝ) ^ ρ * ∑' k : ℕ, a (n + k)) /
      (1 - (⌊lam * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)))
      atTop (𝓝 (c * ((lam ^ (-ρ) - 1) / (1 - lam)))) := by
    have hnum := ((tendsto_div_floor_mul_rpow hlam0 ρ).mul (hlim.comp hfloor_top)).sub hlim
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub hfloor_div
    have hdiv := hnum.div hden (sub_ne_zero.mpr hlam1.ne')
    refine hdiv.congr (fun _ ↦ rfl) |>.trans ?_
    rw [show (lam ^ (-ρ) * c - c) / (1 - lam) = c * ((lam ^ (-ρ) - 1) / (1 - lam)) by ring]
  filter_upwards [eventually_ge_atTop 1,
    hfloor_top.eventually (eventually_ge_atTop (max N₀ 1)),
    hfloor_div.eventually (gt_mem_nhds hlam1),
    hstep_lim.eventually (gt_mem_nhds (by linarith :
      c * ((lam ^ (-ρ) - 1) / (1 - lam)) < c * ρ + ε))] with n hn hm_ge hm_div hstep_lt
  set m : ℕ := ⌊lam * (n : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (le_max_right N₀ 1).trans hm_ge
  have hm_N₀ : N₀ ≤ m := (le_max_left N₀ 1).trans hm_ge
  have hm_lt_n : m < n := by
    have h1 : (m : ℝ) < (n : ℝ) := by
      simpa only [one_mul] using (div_lt_iff₀ hn_pos).mp hm_div
    exact_mod_cast h1
  have hsum_ge : ((n - m : ℕ) : ℝ) * a n ≤ (∑' k : ℕ, a (m + k)) - ∑' k : ℕ, a (n + k) := by
    rw [tsum_tail_sub_tsum_tail hs hm_lt_n.le]
    calc ((n - m : ℕ) : ℝ) * a n
        = ∑ _k ∈ Finset.Ico m n, a n := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico m n, a k :=
          Finset.sum_le_sum fun k hk ↦
            hN₀ k n (hm_N₀.trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le
  have hden_eq : 1 - (m : ℝ) / (n : ℝ) = ((n - m : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hm_lt_n.le]; field_simp [hn_pos.ne']
  have hle_step : (n : ℝ) ^ (ρ + 1) * a n ≤
      (((n : ℝ) / (m : ℝ)) ^ ρ * ((m : ℝ) ^ ρ * ∑' k : ℕ, a (m + k)) -
        (n : ℝ) ^ ρ * ∑' k : ℕ, a (n + k)) /
      (1 - (m : ℝ) / (n : ℝ)) := by
    rw [le_div_iff₀ (sub_pos.mpr hm_div), hden_eq]
    have hlhs : (n : ℝ) ^ (ρ + 1) * a n * (((n - m : ℕ) : ℝ) / (n : ℝ)) =
        (n : ℝ) ^ ρ * (((n - m : ℕ) : ℝ) * a n) := by
      rw [Real.rpow_add_one hn_pos.ne']; field_simp [hn_pos.ne']
    have hrhs : ((n : ℝ) / (m : ℝ)) ^ ρ * ((m : ℝ) ^ ρ * ∑' k : ℕ, a (m + k)) -
        (n : ℝ) ^ ρ * ∑' k : ℕ, a (n + k) =
        (n : ℝ) ^ ρ * ((∑' k : ℕ, a (m + k)) - ∑' k : ℕ, a (n + k)) := by
      rw [Real.div_rpow hn_pos.le hm_pos.le]
      field_simp [(Real.rpow_pos_of_pos hm_pos ρ).ne']
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hsum_ge (Real.rpow_nonneg hn_pos.le ρ)
  exact lt_of_le_of_lt hle_step hstep_lt

private lemma eventually_lt_rpow_mul_of_antitone {a : ℕ → ℝ} {ρ c ε : ℝ} {N₀ : ℕ}
    (hs : Summable a) (hN₀ : ∀ m n, N₀ ≤ m → m ≤ n → a n ≤ a m)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ρ * ∑' m : ℕ, a (n + m)) atTop (𝓝 c))
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * ρ - ε < (n : ℝ) ^ (ρ + 1) * a n := by
  have hquot_gt : Tendsto (fun t : ℝ ↦ c * ((t ^ (-ρ) - 1) / (1 - t))) (𝓝[>] 1) (𝓝 (c * ρ)) :=
    ((tendsto_rpow_neg_sub_one_div_one_sub ρ).const_mul c).mono_left
      (nhdsWithin_mono 1 fun _ ht ↦ ne_of_gt ht)
  obtain ⟨mu, hmu1, hmu_gt⟩ : ∃ mu : ℝ, 1 < mu ∧
      c * ρ - ε / 2 < c * ((1 - mu ^ (-ρ)) / (mu - 1)) := by
    have hev : ∀ᶠ t in 𝓝[>] (1 : ℝ),
        1 < t ∧ c * ρ - ε / 2 < c * ((1 - t ^ (-ρ)) / (t - 1)) := by
      filter_upwards [self_mem_nhdsWithin,
        hquot_gt.eventually (lt_mem_nhds (by linarith : c * ρ - ε / 2 < c * ρ))] with t h1 h2
      refine ⟨h1, ?_⟩
      have hrewrite : (t ^ (-ρ) - 1) / (1 - t) = (1 - t ^ (-ρ)) / (t - 1) := by
        field_simp [(sub_ne_zero.mpr (ne_of_gt h1)), (sub_ne_zero.mpr (ne_of_lt h1))]
        ring
      rwa [← hrewrite]
    exact hev.exists
  have hmu0 : 0 < mu := zero_lt_one.trans hmu1
  have hfloor_top := tendsto_floor_mul_atTop hmu0
  have hfloor_div := tendsto_floor_mul_div_self hmu0
  have hstep_lim : Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ ρ * ∑' k : ℕ, a (n + k) -
        ((n : ℝ) / (⌊mu * (n : ℝ)⌋₊ : ℝ)) ^ ρ *
          ((⌊mu * (n : ℝ)⌋₊ : ℝ) ^ ρ * ∑' k : ℕ, a (⌊mu * (n : ℝ)⌋₊ + k))) /
      ((⌊mu * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - 1))
      atTop (𝓝 (c * ((1 - mu ^ (-ρ)) / (mu - 1)))) := by
    have hnum := hlim.sub ((tendsto_div_floor_mul_rpow hmu0 ρ).mul (hlim.comp hfloor_top))
    have hden := hfloor_div.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hdiv := hnum.div hden (sub_ne_zero.mpr hmu1.ne')
    refine hdiv.congr (fun _ ↦ rfl) |>.trans ?_
    rw [show (c - mu ^ (-ρ) * c) / (mu - 1) = c * ((1 - mu ^ (-ρ)) / (mu - 1)) by ring]
  filter_upwards [eventually_ge_atTop (max N₀ 1),
    hfloor_div.eventually (lt_mem_nhds hmu1),
    hstep_lim.eventually (lt_mem_nhds (by linarith :
      c * ρ - ε < c * ((1 - mu ^ (-ρ)) / (mu - 1))))] with n hn hm_div hstep_gt
  set m : ℕ := ⌊mu * (n : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_right N₀ 1).trans hn
  have hn_N₀ : N₀ ≤ n := (le_max_left N₀ 1).trans hn
  have hn_lt_m : n < m := by
    have h1 : (n : ℝ) < (m : ℝ) := by
      simpa only [one_mul] using (lt_div_iff₀ hn_pos).mp hm_div
    exact_mod_cast h1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_trans (by omega : 0 < n) hn_lt_m)
  have hsum_le : (∑' k : ℕ, a (n + k)) - ∑' k : ℕ, a (m + k) ≤ ((m - n : ℕ) : ℝ) * a n := by
    rw [tsum_tail_sub_tsum_tail hs hn_lt_m.le]
    calc ∑ k ∈ Finset.Ico n m, a k
        ≤ ∑ _k ∈ Finset.Ico n m, a n :=
          Finset.sum_le_sum fun k hk ↦ hN₀ n k hn_N₀ (Finset.mem_Ico.mp hk).1
      _ = ((m - n : ℕ) : ℝ) * a n := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hden_eq : (m : ℝ) / (n : ℝ) - 1 = ((m - n : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hn_lt_m.le]; field_simp [hn_pos.ne']
  have hstep_le : ((n : ℝ) ^ ρ * ∑' k : ℕ, a (n + k) -
        ((n : ℝ) / (m : ℝ)) ^ ρ * ((m : ℝ) ^ ρ * ∑' k : ℕ, a (m + k))) /
      ((m : ℝ) / (n : ℝ) - 1) ≤ (n : ℝ) ^ (ρ + 1) * a n := by
    rw [div_le_iff₀ (sub_pos.mpr hm_div), hden_eq]
    have hrhs : (n : ℝ) ^ (ρ + 1) * a n * (((m - n : ℕ) : ℝ) / (n : ℝ)) =
        (n : ℝ) ^ ρ * (((m - n : ℕ) : ℝ) * a n) := by
      rw [Real.rpow_add_one hn_pos.ne']; field_simp [hn_pos.ne']
    have hlhs : (n : ℝ) ^ ρ * ∑' k : ℕ, a (n + k) -
        ((n : ℝ) / (m : ℝ)) ^ ρ * ((m : ℝ) ^ ρ * ∑' k : ℕ, a (m + k)) =
        (n : ℝ) ^ ρ * ((∑' k : ℕ, a (n + k)) - ∑' k : ℕ, a (m + k)) := by
      rw [Real.div_rpow hn_pos.le hm_pos.le]
      field_simp [(Real.rpow_pos_of_pos hm_pos ρ).ne']
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hn_pos.le ρ)
  exact lt_of_lt_of_le hstep_gt hstep_le

/-- Monotone Tail-Sum Tauberian Theorem (Bingham–Goldie–Teugels Corollary 1.7.3):
if $a : \mathbb{N} \to \mathbb{R}$ is summable and ultimately non-increasing, and
$n^\rho \sum_{m=0}^\infty a_{n+m} \to c$ as $n \to \infty$, then
$n^{\rho + 1} a_n \to c \rho$ as $n \to \infty$. -/
theorem tendsto_rpow_mul_of_tendsto_tsum_tail_of_antitone {a : ℕ → ℝ} {ρ c : ℝ}
    (hs : Summable a)
    (hant : ∃ N₀ : ℕ, ∀ m n, N₀ ≤ m → m ≤ n → a n ≤ a m)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ρ * ∑' m : ℕ, a (n + m)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ρ + 1) * a n) atTop (𝓝 (c * ρ)) := by
  obtain ⟨N₀, hN₀⟩ := hant
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlo := eventually_lt_rpow_mul_of_antitone hs hN₀ hlim hε
  have hup := eventually_rpow_mul_lt_of_antitone hs hN₀ hlim hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo.and hup)
  exact ⟨N, fun n hn ↦ by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hN n hn).1], by linarith [(hN n hn).2]⟩⟩

/-- Asymptotic-equivalence form of the Monotone Tail-Sum Tauberian Theorem
(Bingham–Goldie–Teugels Corollary 1.7.3): if $a : \mathbb{N} \to \mathbb{R}$ is summable and
ultimately non-increasing, $\rho \ne 0$, $c \ne 0$, and
$\sum_{m=0}^\infty a_{n+m} \sim c n^{-\rho}$ as $n \to \infty$, then
$a_n \sim c \rho n^{-\rho - 1}$ as $n \to \infty$. -/
theorem isEquivalent_of_isEquivalent_tsum_tail_of_antitone {a : ℕ → ℝ} {ρ c : ℝ}
    (hρ : ρ ≠ 0) (hc : c ≠ 0) (hs : Summable a)
    (hant : ∃ N₀ : ℕ, ∀ m n, N₀ ≤ m → m ≤ n → a n ≤ a m)
    (heq : (fun n : ℕ ↦ ∑' m : ℕ, a (n + m)) ~[atTop] fun n : ℕ ↦ c * (n : ℝ) ^ (-ρ)) :
    a ~[atTop] fun n : ℕ ↦ (c * ρ) * (n : ℝ) ^ (-ρ - 1) := by
  have hg_ne : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-ρ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_ne_zero hc (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  have hlim_tail : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ρ * ∑' m : ℕ, a (n + m)) atTop (𝓝 c) := by
    have h1 := ((isEquivalent_iff_tendsto_one hg_ne).mp heq).const_mul c
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only [Pi.div_apply]
    rw [Real.rpow_neg hn_pos.le]
    field_simp [hc, (Real.rpow_pos_of_pos hn_pos ρ).ne']
  have hlim_a := tendsto_rpow_mul_of_tendsto_tsum_tail_of_antitone hs hant hlim_tail
  refine isEquivalent_of_tendsto_one ?_
  have hdiv := hlim_a.div_const (c * ρ)
  rw [div_self (mul_ne_zero hc hρ)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Pi.div_apply]
  rw [show -ρ - 1 = -(ρ + 1) by ring, Real.rpow_neg hn_pos.le]
  field_simp [hc, hρ, (Real.rpow_pos_of_pos hn_pos (ρ + 1)).ne']

/-! ### 3. Cauchy-Product Tail Decomposition -/

private lemma summable_norm_of_abs_le_const_mul_add_one_rpow {u : ℕ → ℝ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hu : ∀ n : ℕ, |u n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1)) :
    Summable (fun n : ℕ ↦ ‖u n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa only [Real.norm_eq_abs] using hu n)
    ((summable_nat_add_one_rpow_neg_sub_one hρ 0).mul_left C |>.congr fun n ↦ by
      simp only [zero_add])

/-- Summability of a real sequence dominated by $C (n + 1)^{-\rho - 1}$ with $\rho > 0$. -/
theorem summable_of_abs_le_const_mul_add_one_rpow {u : ℕ → ℝ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hu : ∀ n : ℕ, |u n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1)) :
    Summable u :=
  (summable_norm_of_abs_le_const_mul_add_one_rpow hρ hu).of_norm

/-- Summability of the Cauchy product of two real sequences dominated by
$C (n + 1)^{-\rho - 1}$ with $\rho > 0$. -/
theorem summable_cauchyProduct_of_abs_le_const_mul_add_one_rpow {u v : ℕ → ℝ} {ρ C : ℝ}
    (hρ : 0 < ρ)
    (hu : ∀ n : ℕ, |u n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1))
    (hv : ∀ n : ℕ, |v n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1)) :
    Summable (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), u k * v (n - k)) :=
  (summable_norm_sum_mul_range_of_summable_norm
    (summable_norm_of_abs_le_const_mul_add_one_rpow hρ hu)
    (summable_norm_of_abs_le_const_mul_add_one_rpow hρ hv)).of_norm

private lemma sum_range_cauchyProduct_eq (u v : ℕ → ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), u k * v (m - k)) =
      ∑ k ∈ Finset.range n, u k * ∑ t ∈ Finset.range (n - k), v t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun k ↦ u k * v (n - k)),
      Nat.sub_self, Finset.sum_range_succ (f := fun k ↦ u k * ∑ t ∈ Finset.range (n + 1 - k), v t),
      show n + 1 - n = 1 by omega, Finset.sum_range_one]
    have hsplit : (∑ k ∈ Finset.range n, u k * ∑ t ∈ Finset.range (n + 1 - k), v t) =
        (∑ k ∈ Finset.range n, u k * ∑ t ∈ Finset.range (n - k), v t) +
          ∑ k ∈ Finset.range n, u k * v (n - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [show n + 1 - k = (n - k) + 1 by omega, Finset.sum_range_succ, mul_add]
    rw [hsplit]
    ring

/-- Exact algebraic identity for the tail of a Cauchy product: for absolutely summable
$u, v : \mathbb{N} \to \mathbb{R}$ and every $n \in \mathbb{N}$,
$$
  \sum_{m=0}^\infty (u * v)_{n+m} - \Bigl(\sum_{k=0}^\infty v_k\Bigr)\sum_{m=0}^\infty u_{n+m}
    - \Bigl(\sum_{k=0}^\infty u_k\Bigr)\sum_{m=0}^\infty v_{n+m}
  = \sum_{k=0}^{n-1} u_k \sum_{t=n-k}^{n-1} v_t
    - \Bigl(\sum_{m=0}^\infty u_{n+m}\Bigr)\Bigl(\sum_{m=0}^\infty v_{n+m}\Bigr).
$$ -/
theorem cauchyProduct_tsum_tail_sub_eq {u v : ℕ → ℝ}
    (hu : Summable (fun n : ℕ ↦ ‖u n‖)) (hv : Summable (fun n : ℕ ↦ ‖v n‖)) (n : ℕ) :
    (∑' m : ℕ, ∑ k ∈ Finset.range (n + m + 1), u k * v (n + m - k)) -
        (∑' k : ℕ, v k) * (∑' m : ℕ, u (n + m)) -
        (∑' k : ℕ, u k) * (∑' m : ℕ, v (n + m)) =
      (∑ k ∈ Finset.range n, u k * ∑ t ∈ Finset.Ico (n - k) n, v t) -
        (∑' m : ℕ, u (n + m)) * (∑' m : ℕ, v (n + m)) := by
  let w : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1), u k * v (m - k)
  have hw : Summable w := (summable_norm_sum_mul_range_of_summable_norm hu hv).of_norm
  have hprod : (∑' k : ℕ, u k) * (∑' k : ℕ, v k) = ∑' m : ℕ, w m :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hu hv
  have hu_split : (∑ k ∈ Finset.range n, u k) + ∑' m : ℕ, u (n + m) = ∑' k : ℕ, u k := by
    simpa only [add_comm _ n] using hu.of_norm.sum_add_tsum_nat_add n
  have hv_split : (∑ k ∈ Finset.range n, v k) + ∑' m : ℕ, v (n + m) = ∑' k : ℕ, v k := by
    simpa only [add_comm _ n] using hv.of_norm.sum_add_tsum_nat_add n
  have hw_split : (∑ m ∈ Finset.range n, w m) + ∑' m : ℕ, w (n + m) = ∑' m : ℕ, w m := by
    simpa only [add_comm _ n] using hw.sum_add_tsum_nat_add n
  have hfin_diff : (∑ k ∈ Finset.range n, u k) * (∑ t ∈ Finset.range n, v t) -
      ∑ m ∈ Finset.range n, w m =
      ∑ k ∈ Finset.range n, u k * ∑ t ∈ Finset.Ico (n - k) n, v t := by
    rw [Finset.sum_mul, sum_range_cauchyProduct_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [← mul_sub]
    congr 1
    have hsplit_v := Finset.sum_range_add_sum_Ico v (show n - k ≤ n by omega)
    linarith
  have htail_w : ∑' m : ℕ, w (n + m) =
      (∑' k : ℕ, u k) * (∑' k : ℕ, v k) - ∑ m ∈ Finset.range n, w m := by
    linarith [hprod, hw_split]
  change (∑' m : ℕ, w (n + m)) - (∑' k : ℕ, v k) * (∑' m : ℕ, u (n + m)) -
      (∑' k : ℕ, u k) * (∑' m : ℕ, v (n + m)) =
    (∑ k ∈ Finset.range n, u k * ∑ t ∈ Finset.Ico (n - k) n, v t) -
      (∑' m : ℕ, u (n + m)) * (∑' m : ℕ, v (n + m))
  rw [htail_w, ← hfin_diff, ← hu_split, ← hv_split]
  ring

private lemma tendsto_cesaro_rpow_neg {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ)) / (n : ℝ)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-ρ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hρ).comp tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hzero (ε / 2) (half_pos hε)
  let K₁ : ℕ := max K 1
  let S : ℝ := ∑ k ∈ Finset.Ico 1 K₁, (k : ℝ) ^ (-ρ)
  refine ⟨max K₁ (⌈2 * S / ε⌉₊ + 1), fun n hn ↦ ?_⟩
  have hn_K₁ : K₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsplit : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ) =
      S + ∑ k ∈ Finset.Ico K₁ (n + 1), (k : ℝ) ^ (-ρ) := by
    rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by ext; simp,
      ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ K₁) (by omega : K₁ ≤ n + 1)]
  have htail_le : ∑ k ∈ Finset.Ico K₁ (n + 1), (k : ℝ) ^ (-ρ) ≤ (n : ℝ) * (ε / 2) := by
    calc ∑ k ∈ Finset.Ico K₁ (n + 1), (k : ℝ) ^ (-ρ)
        ≤ ∑ _k ∈ Finset.Ico K₁ (n + 1), (ε / 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_K : K ≤ k := le_trans (le_max_left K 1) (Finset.mem_Ico.mp hk).1
          have hd : |(k : ℝ) ^ (-ρ)| < ε / 2 := by
            simpa only [Real.dist_eq, sub_zero] using hK k hk_K
          exact (le_abs_self _).trans hd.le
      _ = ((n + 1 - K₁ : ℕ) : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (half_pos hε).le
          exact_mod_cast (by omega : n + 1 - K₁ ≤ n)
  have hS_div : S / (n : ℝ) < ε / 2 := by
    have h1 : 2 * S / ε < (n : ℝ) := by
      have hceil : 2 * S / ε ≤ (⌈2 * S / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hlt : (⌈2 * S / ε⌉₊ : ℝ) < (n : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn))
      linarith
    rw [div_lt_iff₀ hn_pos]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have hnonneg : 0 ≤ (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ)) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _) hn_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hsplit, add_div]
  have h2 : (∑ k ∈ Finset.Ico K₁ (n + 1), (k : ℝ) ^ (-ρ)) / (n : ℝ) ≤ ε / 2 :=
    (div_le_iff₀ hn_pos).mpr (by linarith)
  linarith

private lemma abs_tsum_tail_le_of_abs_le_rpow {u : ℕ → ℝ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hu : ∀ n : ℕ, |u n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1)) {n : ℕ} (hn : 1 ≤ n) :
    |∑' m : ℕ, u (n + m)| ≤ C / ρ * (n : ℝ) ^ (-ρ) := by
  have hC : 0 ≤ C := by
    have h0 := hu 0
    simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, mul_one] at h0
    exact (abs_nonneg (u 0)).trans h0
  have hu_norm := summable_norm_of_abs_le_const_mul_add_one_rpow hρ hu
  have hsu_norm : Summable (fun m : ℕ ↦ ‖u (n + m)‖) := by
    simpa only [add_comm n] using (summable_nat_add_iff n).mpr hu_norm
  have hdom := (summable_nat_add_one_rpow_neg_sub_one hρ n).mul_left C
  calc |∑' m : ℕ, u (n + m)|
      = ‖∑' m : ℕ, u (n + m)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' m : ℕ, ‖u (n + m)‖ := norm_tsum_le_tsum_norm hsu_norm
    _ ≤ ∑' m : ℕ, C * ((n + m + 1 : ℕ) : ℝ) ^ (-ρ - 1) :=
        hsu_norm.tsum_le_tsum (fun m ↦ by simpa only [Real.norm_eq_abs] using hu (n + m)) hdom
    _ = C * ∑' m : ℕ, ((n + m + 1 : ℕ) : ℝ) ^ (-ρ - 1) := tsum_mul_left
    _ ≤ C * ((n : ℝ) ^ (-ρ) / ρ) := mul_le_mul_of_nonneg_left (tsum_add_one_rpow_tail_le hρ hn) hC
    _ = C / ρ * (n : ℝ) ^ (-ρ) := by ring

private lemma abs_sum_cauchy_tail_low {u v : ℕ → ℝ} {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hu : ∀ n : ℕ, |u n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1))
    (hv : ∀ n : ℕ, |v n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1)) {n : ℕ} (hn : 2 ≤ n) :
    |∑ k ∈ Finset.Ico 1 (n / 2 + 1), u k * ∑ t ∈ Finset.Ico (n - k) n, v t| ≤
      C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1) *
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := half_pos hn_pos
  have hexp_neg : -ρ - 1 ≤ 0 := by linarith
  have hhalf_rpow : ((n : ℝ) / 2) ^ (-ρ - 1) = (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1) := by
    rw [Real.div_rpow hn_pos.le (by positivity : (0 : ℝ) ≤ 2),
      show -ρ - 1 = -(ρ + 1) by ring, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  calc |∑ k ∈ Finset.Ico 1 (n / 2 + 1), u k * ∑ t ∈ Finset.Ico (n - k) n, v t|
      ≤ ∑ k ∈ Finset.Ico 1 (n / 2 + 1), |u k * ∑ t ∈ Finset.Ico (n - k) n, v t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ico 1 (n / 2 + 1),
          C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1) * (k : ℝ) ^ (-ρ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkh : k ≤ n / 2 := by have := (Finset.mem_Ico.mp hk).2; omega
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
        have hu_k : |u k| ≤ C * (k : ℝ) ^ (-ρ - 1) :=
          (hu k).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast Nat.le_succ k) hexp_neg) hC)
        have hv_sum : |∑ t ∈ Finset.Ico (n - k) n, v t| ≤
            (k : ℝ) * (C * (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1)) := by
          calc |∑ t ∈ Finset.Ico (n - k) n, v t|
              ≤ ∑ t ∈ Finset.Ico (n - k) n, |v t| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _t ∈ Finset.Ico (n - k) n, C * (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1) := by
                refine Finset.sum_le_sum fun t ht ↦ ?_
                have ht_ge : (n : ℝ) / 2 ≤ ((t + 1 : ℕ) : ℝ) := by
                  have h1 : n - k ≤ t := (Finset.mem_Ico.mp ht).1
                  have h2 : n ≤ 2 * (t + 1) := by omega
                  have h3 : (n : ℝ) ≤ 2 * ((t + 1 : ℕ) : ℝ) := by exact_mod_cast h2
                  linarith
                have hv_t := (hv t).trans (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos hhalf_pos ht_ge hexp_neg) hC)
                rwa [hhalf_rpow, ← mul_assoc] at hv_t
            _ = (k : ℝ) * (C * (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1)) := by
                rw [Finset.sum_const, Nat.card_Ico, show n - (n - k) = k by omega, nsmul_eq_mul]
        rw [abs_mul]
        calc |u k| * |∑ t ∈ Finset.Ico (n - k) n, v t|
            ≤ (C * (k : ℝ) ^ (-ρ - 1)) *
                ((k : ℝ) * (C * (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1))) :=
              mul_le_mul hu_k hv_sum (abs_nonneg _) (by positivity)
          _ = C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1) *
                ((k : ℝ) ^ (-ρ - 1) * (k : ℝ)) := by ring
          _ = C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1) * (k : ℝ) ^ (-ρ) := by
              rw [← Real.rpow_add_one hk_pos.ne', show -ρ - 1 + 1 = -ρ by ring]
    _ = C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1) *
          ∑ k ∈ Finset.Ico 1 (n / 2 + 1), (k : ℝ) ^ (-ρ) := by rw [← Finset.mul_sum]
    _ ≤ C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1) *
          ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun k _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _) (by positivity)
        intro k hk
        have hk' := Finset.mem_Ico.mp hk
        exact Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩

private lemma abs_sum_cauchy_tail_high {u v : ℕ → ℝ} {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hu : ∀ n : ℕ, |u n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1))
    (hv : ∀ n : ℕ, |v n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1)) {n : ℕ} (hn : 2 ≤ n) :
    |∑ k ∈ Finset.Ico (n / 2 + 1) n, u k * ∑ t ∈ Finset.Ico (n - k) n, v t| ≤
      C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (1 / ρ) * (n : ℝ) ^ (-ρ - 1) *
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := half_pos hn_pos
  have hexp_neg : -ρ - 1 ≤ 0 := by linarith
  have hhalf_rpow : ((n : ℝ) / 2) ^ (-ρ - 1) = (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1) := by
    rw [Real.div_rpow hn_pos.le (by positivity : (0 : ℝ) ≤ 2),
      show -ρ - 1 = -(ρ + 1) by ring, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  calc |∑ k ∈ Finset.Ico (n / 2 + 1) n, u k * ∑ t ∈ Finset.Ico (n - k) n, v t|
      ≤ ∑ k ∈ Finset.Ico (n / 2 + 1) n, |u k * ∑ t ∈ Finset.Ico (n - k) n, v t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ico (n / 2 + 1) n,
          C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (1 / ρ) * (n : ℝ) ^ (-ρ - 1) *
            ((n - k : ℕ) : ℝ) ^ (-ρ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_gt : n / 2 + 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
        have hk_ge : (n : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) := by
          have h2 : n ≤ 2 * (k + 1) := by omega
          have h3 : (n : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast h2
          linarith
        have hu_k : |u k| ≤ C * (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1) := by
          have h1 := (hu k).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hhalf_pos hk_ge hexp_neg) hC)
          rwa [hhalf_rpow, ← mul_assoc] at h1
        have hv_sum : |∑ t ∈ Finset.Ico (n - k) n, v t| ≤
            C * (1 / ρ) * ((n - k : ℕ) : ℝ) ^ (-ρ) := by
          have hnk1 : 1 ≤ n - k := by omega
          calc |∑ t ∈ Finset.Ico (n - k) n, v t|
              ≤ ∑ t ∈ Finset.Ico (n - k) n, |v t| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ t ∈ Finset.Ico (n - k) n, C * ((t + 1 : ℕ) : ℝ) ^ (-ρ - 1) :=
                Finset.sum_le_sum fun t _ ↦ hv t
            _ = C * ∑ m ∈ Finset.range k, ((n - k + m + 1 : ℕ) : ℝ) ^ (-ρ - 1) := by
                rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range,
                  show n - (n - k) = k by omega]
            _ ≤ C * ∑' m : ℕ, ((n - k + m + 1 : ℕ) : ℝ) ^ (-ρ - 1) :=
                mul_le_mul_of_nonneg_left
                  ((summable_nat_add_one_rpow_neg_sub_one hρ (n - k)).sum_le_tsum
                    (Finset.range k) fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hC
            _ ≤ C * (((n - k : ℕ) : ℝ) ^ (-ρ) / ρ) :=
                mul_le_mul_of_nonneg_left (tsum_add_one_rpow_tail_le hρ hnk1) hC
            _ = C * (1 / ρ) * ((n - k : ℕ) : ℝ) ^ (-ρ) := by ring
        rw [abs_mul]
        calc |u k| * |∑ t ∈ Finset.Ico (n - k) n, v t|
            ≤ (C * (2 : ℝ) ^ (ρ + 1) * (n : ℝ) ^ (-ρ - 1)) *
                (C * (1 / ρ) * ((n - k : ℕ) : ℝ) ^ (-ρ)) :=
              mul_le_mul hu_k hv_sum (abs_nonneg _) (by positivity)
          _ = C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (1 / ρ) * (n : ℝ) ^ (-ρ - 1) *
                ((n - k : ℕ) : ℝ) ^ (-ρ) := by ring
    _ = C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (1 / ρ) * (n : ℝ) ^ (-ρ - 1) *
          ∑ k ∈ Finset.Ico (n / 2 + 1) n, ((n - k : ℕ) : ℝ) ^ (-ρ) := by rw [← Finset.mul_sum]
    _ ≤ C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (1 / ρ) * (n : ℝ) ^ (-ρ - 1) *
          ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-ρ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hbij : (∑ k ∈ Finset.Ico (n / 2 + 1) n, ((n - k : ℕ) : ℝ) ^ (-ρ)) =
            ∑ j ∈ Finset.Icc 1 (n - (n / 2 + 1)), (j : ℝ) ^ (-ρ) := by
          refine Finset.sum_nbij (fun k ↦ n - k) ?_ ?_ ?_ fun _ _ ↦ rfl
          · intro k hk
            have hk' := Finset.mem_Ico.mp hk
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro k₁ hk₁ k₂ hk₂ heq
            have h1 := Finset.mem_Ico.mp hk₁
            have h2 := Finset.mem_Ico.mp hk₂
            dsimp only at heq
            omega
          · intro j hj
            have hj' := Finset.mem_Icc.mp hj
            refine ⟨n - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
        rw [hbij]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun j _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩

private lemma abs_sum_range_cauchy_tail_le {u v : ℕ → ℝ} {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hu : ∀ n : ℕ, |u n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1))
    (hv : ∀ n : ℕ, |v n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1)) {n : ℕ} (hn : 2 ≤ n) :
    |∑ k ∈ Finset.range n, u k * ∑ t ∈ Finset.Ico (n - k) n, v t| ≤
      (C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (1 + 1 / ρ)) * (n : ℝ) ^ (-ρ - 1) *
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ) := by
  have hdrop0 : (∑ k ∈ Finset.range n, u k * ∑ t ∈ Finset.Ico (n - k) n, v t) =
      ∑ k ∈ Finset.Ico 1 n, u k * ∑ t ∈ Finset.Ico (n - k) n, v t := by
    have h1 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_insert (by simp), Nat.sub_zero, Finset.Ico_self, Finset.sum_empty,
      mul_zero, zero_add]
  rw [hdrop0, ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ n / 2 + 1)
    (by omega : n / 2 + 1 ≤ n)]
  have h1 := abs_sum_cauchy_tail_low hρ hC hu hv hn
  have h2 := abs_sum_cauchy_tail_high hρ hC hu hv hn
  calc |(∑ k ∈ Finset.Ico 1 (n / 2 + 1), u k * ∑ t ∈ Finset.Ico (n - k) n, v t) +
          ∑ k ∈ Finset.Ico (n / 2 + 1) n, u k * ∑ t ∈ Finset.Ico (n - k) n, v t|
      ≤ |∑ k ∈ Finset.Ico 1 (n / 2 + 1), u k * ∑ t ∈ Finset.Ico (n - k) n, v t| +
          |∑ k ∈ Finset.Ico (n / 2 + 1) n, u k * ∑ t ∈ Finset.Ico (n - k) n, v t| :=
        abs_add_le _ _
    _ ≤ (C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (1 + 1 / ρ)) * (n : ℝ) ^ (-ρ - 1) *
          ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ) := by linarith

/-- Cauchy-product tail-sum decomposition: if $\rho > 0$ and
$|u_n|, |v_n| \le C (n + 1)^{-\rho - 1}$ for all $n \in \mathbb{N}$, then letting
$w_n = \sum_{k=0}^n u_k v_{n-k}$,
$$
  n^\rho \left(\sum_{m=0}^\infty w_{n+m}
    - \Bigl(\sum_{k=0}^\infty v_k\Bigr)\sum_{m=0}^\infty u_{n+m}
    - \Bigl(\sum_{k=0}^\infty u_k\Bigr)\sum_{m=0}^\infty v_{n+m}\right) \to 0
$$
as $n \to \infty$. -/
theorem tendsto_cauchyProduct_tsum_tail_sub {u v : ℕ → ℝ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hu : ∀ n : ℕ, |u n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1))
    (hv : ∀ n : ℕ, |v n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ρ *
      ((∑' m : ℕ, ∑ k ∈ Finset.range (n + m + 1), u k * v (n + m - k)) -
        (∑' k : ℕ, v k) * (∑' m : ℕ, u (n + m)) -
        (∑' k : ℕ, u k) * (∑' m : ℕ, v (n + m)))) atTop (𝓝 0) := by
  have hC : 0 ≤ C := by
    have h0 := hu 0
    simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, mul_one] at h0
    exact (abs_nonneg (u 0)).trans h0
  have hu_norm := summable_norm_of_abs_le_const_mul_add_one_rpow hρ hu
  have hv_norm := summable_norm_of_abs_le_const_mul_add_one_rpow hρ hv
  let M : ℝ := C ^ 2 * (2 : ℝ) ^ (ρ + 1) * (1 + 1 / ρ)
  have hupper_lim : Tendsto (fun n : ℕ ↦
      M * ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ)) / (n : ℝ)) +
        (C / ρ) ^ 2 * (n : ℝ) ^ (-ρ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ M * ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ)) / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_cesaro_rpow_neg hρ).const_mul M
    have h2 : Tendsto (fun n : ℕ ↦ (C / ρ) ^ 2 * (n : ℝ) ^ (-ρ)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop hρ).comp tendsto_natCast_atTop_atTop).const_mul ((C / ρ) ^ 2)
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero_norm' ?_ hupper_lim
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.norm_eq_abs, cauchyProduct_tsum_tail_sub_eq hu_norm hv_norm n,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos ρ)]
  have hfin_bound := abs_sum_range_cauchy_tail_le hρ hC hu hv hn
  have htail_prod : |(∑' m : ℕ, u (n + m)) * ∑' m : ℕ, v (n + m)| ≤
      (C / ρ) ^ 2 * ((n : ℝ) ^ (-ρ) * (n : ℝ) ^ (-ρ)) := by
    rw [abs_mul]
    calc |∑' m : ℕ, u (n + m)| * |∑' m : ℕ, v (n + m)|
        ≤ (C / ρ * (n : ℝ) ^ (-ρ)) * (C / ρ * (n : ℝ) ^ (-ρ)) :=
          mul_le_mul (abs_tsum_tail_le_of_abs_le_rpow hρ hu (by omega))
            (abs_tsum_tail_le_of_abs_le_rpow hρ hv (by omega)) (abs_nonneg _) (by positivity)
      _ = (C / ρ) ^ 2 * ((n : ℝ) ^ (-ρ) * (n : ℝ) ^ (-ρ)) := by ring
  have htri := abs_sub (∑ k ∈ Finset.range n, u k * ∑ t ∈ Finset.Ico (n - k) n, v t)
    ((∑' m : ℕ, u (n + m)) * ∑' m : ℕ, v (n + m))
  calc (n : ℝ) ^ ρ * |(∑ k ∈ Finset.range n, u k * ∑ t ∈ Finset.Ico (n - k) n, v t) -
          (∑' m : ℕ, u (n + m)) * ∑' m : ℕ, v (n + m)|
      ≤ (n : ℝ) ^ ρ * (M * (n : ℝ) ^ (-ρ - 1) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ)) +
          (C / ρ) ^ 2 * ((n : ℝ) ^ (-ρ) * (n : ℝ) ^ (-ρ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hn_pos.le ρ)
    _ = M * ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ)) / (n : ℝ)) +
          (C / ρ) ^ 2 * (n : ℝ) ^ (-ρ) := by
        have h1 : (n : ℝ) ^ ρ * (n : ℝ) ^ (-ρ - 1) = (n : ℝ)⁻¹ := by
          rw [← Real.rpow_add hn_pos, show ρ + (-ρ - 1) = -1 by ring, Real.rpow_neg_one]
        have h2 : (n : ℝ) ^ ρ * (n : ℝ) ^ (-ρ) = 1 := by
          rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
        rw [mul_add,
          show (n : ℝ) ^ ρ * (M * (n : ℝ) ^ (-ρ - 1) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ)) =
            M * (((n : ℝ) ^ ρ * (n : ℝ) ^ (-ρ - 1)) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-ρ)) by
            ring,
          h1, inv_mul_eq_div,
          show (n : ℝ) ^ ρ * ((C / ρ) ^ 2 * ((n : ℝ) ^ (-ρ) * (n : ℝ) ^ (-ρ))) =
            (C / ρ) ^ 2 * (((n : ℝ) ^ ρ * (n : ℝ) ^ (-ρ)) * (n : ℝ) ^ (-ρ)) by ring,
          h2, one_mul]

/-! ### 4. Positive and Sharpness Witnesses -/

/-- Positive witness for the monotone tail-sum Tauberian theorem: for every $\rho > 0$,
the sequence $a_n = (n + 1)^{-\rho - 1}$ is nonnegative, antitone, summable, satisfies
$n^\rho \sum_{m=0}^\infty a_{n+m} \to 1 / \rho$, and satisfies $n^{\rho + 1} a_n \to 1$. -/
theorem exists_antitone_tendsto_rpow_mul_tsum_tail {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Antitone a ∧ Summable a ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ρ * ∑' m : ℕ, a (n + m)) atTop (𝓝 (1 / ρ)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ρ + 1) * a n) atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-ρ - 1)
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha_anti : Antitone a := fun m n hmn ↦
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.succ_pos m)
      (by exact_mod_cast Nat.succ_le_succ hmn) (by linarith)
  have hlim_a : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ρ + 1) * a n) atTop (𝓝 1) := by
    have h1n : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_apply, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hrpow : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + (n : ℝ)⁻¹) ^ (-ρ - 1)) atTop (𝓝 1) := by
      simpa only [Real.one_rpow] using h1n.rpow_const (p := -ρ - 1) (Or.inl one_ne_zero)
    refine hrpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 : (1 : ℝ) + (n : ℝ)⁻¹ = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']
    dsimp only [a]
    rw [h1, Real.div_rpow (by positivity) hn_pos.le, show -ρ - 1 = -(ρ + 1) by ring,
      Real.rpow_neg hn_pos.le, div_inv_eq_mul, mul_comm]
  exact ⟨a, ha_nonneg, ha_anti, summable_of_tendsto_rpow_mul hρ hlim_a,
    tendsto_rpow_mul_tsum_tail_of_tendsto_rpow_mul hρ hlim_a, hlim_a⟩

/-- Sharpness witness for the monotonicity hypothesis in the monotone tail-sum Tauberian theorem:
the oscillating nonnegative summable sequence $a_{2k} = 2 (2k + 1)^{-2}$, $a_{2k+1} = 0$ satisfies
$n \sum_{m=0}^\infty a_{n+m} \to 1$ as $n \to \infty$, yet $n^2 a_n$ fails to converge to any real
limit. -/
theorem exists_nonneg_summable_tendsto_tsum_tail_not_tendsto_rpow_mul :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Summable a ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) * ∑' m : ℕ, a (n + m)) atTop (𝓝 1) ∧
      ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 : ℝ) * a n) atTop (𝓝 L) := by
  classical
  let a : ℕ → ℝ := fun n ↦ if Even n then 2 * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) else 0
  let b : ℕ → ℝ := fun j ↦ 2 * ((2 * j + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦ by
    dsimp only [a]; split_ifs <;> positivity
  have ha_summ : Summable a := by
    have hdom : Summable (fun n : ℕ ↦ 2 * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
      have h := (summable_nat_add_one_rpow_neg_sub_one zero_lt_one 0).mul_left 2
      exact h.congr fun n ↦ by simp only [zero_add, show (-1 - 1 : ℝ) = -2 by norm_num]
    refine Summable.of_nonneg_of_le ha_nonneg (fun n ↦ ?_) hdom
    dsimp only [a]
    split_ifs
    · exact le_rfl
    · positivity
  have hb_lim : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ ((1 : ℝ) + 1) * b j) atTop (𝓝 (1 / 2)) := by
    have hden : Tendsto (fun j : ℕ ↦ (2 : ℝ) + (j : ℝ)⁻¹) atTop (𝓝 2) := by
      simpa only [Function.comp_apply, add_zero] using
        (tendsto_const_nhds (x := (2 : ℝ))).add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hlim2 : Tendsto (fun j : ℕ ↦ 2 * ((2 : ℝ) + (j : ℝ)⁻¹) ^ (-2 : ℝ)) atTop (𝓝 (1 / 2)) := by
      have h := (hden.rpow_const (p := (-2 : ℝ)) (Or.inl two_ne_zero)).const_mul 2
      have hval : (2 : ℝ) * (2 : ℝ) ^ (-2 : ℝ) = 1 / 2 := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; norm_num
      rwa [hval] at h
    refine hlim2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have h1 : (2 : ℝ) + (j : ℝ)⁻¹ = ((2 * j + 1 : ℕ) : ℝ) / (j : ℝ) := by
      push_cast; field_simp [hj_pos.ne']
    dsimp only [b]
    rw [h1, Real.div_rpow (by positivity) hj_pos.le, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.rpow_neg hj_pos.le, div_inv_eq_mul]
    ring
  have hb_tail : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ (1 : ℝ) * ∑' j : ℕ, b (r + j))
      atTop (𝓝 (1 / 2)) := by
    simpa only [div_one] using tendsto_rpow_mul_tsum_tail_of_tendsto_rpow_mul zero_lt_one hb_lim
  have htail_eq : ∀ n : ℕ, (∑' m : ℕ, a (n + m)) = ∑' j : ℕ, b ((n + 1) / 2 + j) := fun n ↦ by
    let f : ℕ → ℕ := fun j ↦ 2 * ((n + 1) / 2 + j) - n
    have hf_add : ∀ j : ℕ, n + f j = 2 * ((n + 1) / 2 + j) := fun j ↦ by dsimp only [f]; omega
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by dsimp only [f] at h; omega
    have hf_supp : ∀ m : ℕ, a (n + m) ≠ 0 → ∃ j : ℕ, f j = m := fun m hm ↦ by
      have hev : Even (n + m) := by
        by_contra hne
        exact hm (by dsimp only [a]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne])
      obtain ⟨k, hk⟩ := hev
      refine ⟨k - (n + 1) / 2, ?_⟩
      dsimp only [f]
      omega
    have h1 := Function.Injective.tsum_eq hf_inj (f := fun m ↦ a (n + m))
      fun m hm ↦ by
        obtain ⟨j, hj⟩ := hf_supp m hm
        exact ⟨j, hj⟩
    rw [← h1]
    refine tsum_congr fun j ↦ ?_
    rw [hf_add j]
    dsimp only [a, b]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨(n + 1) / 2 + j, by omega⟩ h]
  refine ⟨a, ha_nonneg, ha_summ, ?_, ?_⟩
  · have hhalf_top : Tendsto (fun n : ℕ ↦ (n + 1) / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨2 * M, fun n hn ↦ by omega⟩
    have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / (((n + 1) / 2 : ℕ) : ℝ)) atTop (𝓝 2) := by
      have hlo : Tendsto (fun n : ℕ ↦ (2 : ℝ) - 2 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
        have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub h0
      have hhi : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 2 / (n : ℝ)) atTop (𝓝 2) := by
        have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hq_pos : (0 : ℝ) < ((n + 1) / 2 : ℕ) := by exact_mod_cast (by omega : 0 < (n + 1) / 2)
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle : 2 * ((n + 1) / 2 : ℕ) ≤ n + 1 := by omega
        have hle' : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hle
        rw [le_div_iff₀ hq_pos]
        have h2 : (2 - 2 / ((n : ℝ) + 1)) * (((n + 1) / 2 : ℕ) : ℝ) ≤
            (2 - 2 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / 2) := by
          refine mul_le_mul_of_nonneg_left (by linarith) ?_
          rw [sub_nonneg, div_le_iff₀ hn1_pos]
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have h3 : (2 - 2 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / 2) = (n : ℝ) := by
          field_simp [hn1_pos.ne']; ring
        linarith
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hq_pos : (0 : ℝ) < ((n + 1) / 2 : ℕ) := by exact_mod_cast (by omega : 0 < (n + 1) / 2)
        have hge : n ≤ 2 * ((n + 1) / 2 : ℕ) := by omega
        have hge' : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hge
        rw [div_le_iff₀ hq_pos]
        have : 0 ≤ 2 / (n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) := by positivity
        linarith
    have hprod := hratio.mul (hb_tail.comp hhalf_top)
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hq_pos : (0 : ℝ) < ((n + 1) / 2 : ℕ) := by exact_mod_cast (by omega : 0 < (n + 1) / 2)
    dsimp only [Function.comp_apply]
    rw [htail_eq n, Real.rpow_one, Real.rpow_one, ← mul_assoc, div_mul_cancel₀ _ hq_pos.ne']
  · rintro ⟨L, hL⟩
    have hodd : Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) ^ (2 : ℝ) * a (2 * k + 1))
        atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun k hk ↦ by omega⟩)
    have hodd0 : Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) ^ (2 : ℝ) * a (2 * k + 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ by
        dsimp only [a]
        have hnot : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
    have hL0 : L = 0 := tendsto_nhds_unique hodd hodd0
    have heven : Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ) ^ (2 : ℝ) * a (2 * k)) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun k hk ↦ by omega⟩)
    have heven2 : Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ) ^ (2 : ℝ) * a (2 * k)) atTop (𝓝 2) := by
      have h4 := hb_lim.const_mul 4
      rw [show (4 : ℝ) * (1 / 2) = 2 by norm_num] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k _
      dsimp only [a, b]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, by omega⟩ h, show (1 : ℝ) + 1 = 2 by norm_num,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      push_cast
      ring
    have hL2 : L = 2 := tendsto_nhds_unique heven heven2
    linarith

end Asymptotics
