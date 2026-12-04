/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.MeromorphicDecomposition
public import PaperLib.NumericalAnalysis.Approximation.PadeDeterminant
public import PaperLib.NumericalAnalysis.Approximation.PadeRational
public import Mathlib.Analysis.Meromorphic.Divisor

import PaperLib.Analysis.Polynomial.ExteriorCoercivity
import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Polynomial.Order
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Desnanot–Jacobi Ratio Stability and Lower Bounds for Padé Toeplitz Determinants

This module proves the Desnanot–Jacobi ratio-stability lemma and the resulting asymptotic lower
bound for adjacent pairs of Padé Toeplitz determinants `(det A_m^{(n)}, det A_m^{(n+1)})` of a
complex power series `g` with `0 < g.radius` and no `n`-pole meromorphic witness beyond the unit
disc under standard Lean axioms:

1. **Desnanot–Jacobi ratio stability**
   (`PaperLib.PowerSeries.ratio_stability_eventually_ge_of_desnanot`): if a nonnegative sequence
   `d m` grows at most subexponentially, satisfies the approximate Desnanot–Jacobi inequality
   `|d m ^ 2 - d (m - 1) * d (m + 1)| ≤ C₀ * θ ^ m` (`0 < θ < 1`) whenever
   `d m ≥ θ ^ (7 * m / 16)`, and hits `d m ≥ η ^ m` infinitely often for every `η ∈ (0, 1)`, then
   `d m ≥ η ^ m` holds eventually for every `η ∈ (0, 1)`.
2. **Simultaneous adjacent-column determinant lower bound**
   (`PaperLib.PowerSeries.exists_norm_det_padeAMatrix_pair_ge`,
   `PaperLib.PowerSeries.exists_strictMono_norm_det_padeAMatrix_pair_ge`): for a
   meromorphic-plus-analytic decomposition `g = A * B⁻¹ + h` on `Metric.ball 0 1` with
   `0 < g.radius`, no meromorphic witness with at most `n` poles on `Metric.ball 0 R` for any
   `R > 1`, `((B : ℂ⟦X⟧) * h).radius = 1`, and poles `lam` (`1 < ‖lam i‖`), every `η ∈ (0, 1)`
   admits arbitrarily large `m` (and a strictly increasing sequence `m l`) where both
   `‖det A_m^{(n)}(g)‖` and `‖det A_m^{(n+1)}(g)‖` are at least `(η * ∏ i, ‖lam i‖) ^ m`.

## Main results

* `PaperLib.PowerSeries.ratio_stability_eventually_ge_of_desnanot`
* `PaperLib.PowerSeries.exists_norm_det_padeAMatrix_pair_ge`
* `PaperLib.PowerSeries.exists_strictMono_norm_det_padeAMatrix_pair_ge`

## References

* A. Edrei, *Angular distribution of the zeros of Padé polynomials*, J. Approx. Theory **24**
  (1978), no. 3, 251–265.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Polynomial PowerSeries
open PaperLib PowerSeries

namespace PaperLib.PowerSeries

/-! ### 1. Desnanot–Jacobi ratio stability -/

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : 0 < 1 + 2 * x := by linarith
  have hinv : (1 + 2 * x)⁻¹ ≤ 1 - x := (inv_le_iff_one_le_mul₀ h1x).mpr (by nlinarith)
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  rw [show (-2 : ℝ) * x = -(2 * x) by ring, Real.exp_neg]
  exact (inv_anti₀ h1x hexp).trans hinv

private lemma exp_neg_two_mul_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    (he0 : ∀ i ∈ s, 0 ≤ e i) (he1 : ∀ i ∈ s, e i ≤ 1 / 2) :
    Real.exp (-2 * ∑ i ∈ s, e i) ≤ ∏ i ∈ s, (1 - e i) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i hi ↦
    exp_neg_two_mul_le_one_sub (he0 i hi) (he1 i hi)

private lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    (he0 : ∀ i ∈ s, 0 ≤ e i) : ∏ i ∈ s, (1 + e i) ≤ Real.exp (∑ i ∈ s, e i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi ↦ by linarith [he0 i hi]) fun i _ ↦ by
    linarith [Real.add_one_le_exp (e i)]

private lemma geom_range_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ t ∈ Finset.range N, r ^ t ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
    rw [← neg_div_neg_eq]; ring, ← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 N)) (sub_pos.mpr hr1).le

private lemma geom_Ico_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m N : ℕ) :
    ∑ t ∈ Finset.Ico m N, r ^ t ≤ r ^ m / (1 - r) := by
  by_cases hmN : m ≤ N
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmN; clear hmN
    have hsplit : ∑ t ∈ Finset.Ico m (m + d), r ^ t = r ^ m * ∑ t ∈ Finset.range d, r ^ t := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m d), Finset.sum_range_succ,
          ih, pow_add]; ring
    rw [hsplit, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (geom_range_sum_le hr0 hr1 d) (pow_nonneg hr0 m)
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 m) (sub_nonneg.mpr hr1.le)

private lemma geom_Ioc_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {M a b : ℕ} (hMa : M ≤ a) :
    ∑ s ∈ Finset.Ioc a b, r ^ s ≤ r ^ M / (1 - r) := by
  have hsub : Finset.Ioc a b ⊆ Finset.Ico M (max M (b + 1)) := fun s hs ↦ by
    rw [Finset.mem_Ioc] at hs; rw [Finset.mem_Ico]
    exact ⟨(hMa.trans_lt hs.1).le, lt_max_of_lt_right (Nat.lt_succ_of_le hs.2)⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _).trans
    (geom_Ico_sum_le hr0 hr1 M (max M (b + 1)))

private lemma pow_mul_le_of_div_ge {d : ℕ → ℝ} {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hpos : ∀ k : ℕ, 0 < d (N + k)) (hrat : ∀ k : ℕ, μ ≤ d (N + k + 1) / d (N + k)) :
    ∀ k : ℕ, μ ^ k * d N ≤ d (N + k) := fun k ↦ by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrd : μ * d (N + k) ≤ d (N + k + 1) := (le_div_iff₀ (hpos k)).mp (hrat k)
    calc μ ^ (k + 1) * d N = μ * (μ ^ k * d N) := by rw [pow_succ']; ring
      _ ≤ μ * d (N + k) := mul_le_mul_of_nonneg_left ih hμ
      _ ≤ d (N + (k + 1)) := by simpa [add_assoc] using hrd

private lemma le_pow_mul_of_div_le {d : ℕ → ℝ} {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hpos : ∀ k : ℕ, 0 < d (N + k)) (hrat : ∀ k : ℕ, d (N + k + 1) / d (N + k) ≤ μ) :
    ∀ k : ℕ, d (N + k) ≤ μ ^ k * d N := fun k ↦ by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrd : d (N + k + 1) ≤ μ * d (N + k) := (div_le_iff₀ (hpos k)).mp (hrat k)
    calc d (N + (k + 1)) = d (N + k + 1) := by ring_nf
      _ ≤ μ * d (N + k) := hrd
      _ ≤ μ * (μ ^ k * d N) := mul_le_mul_of_nonneg_left ih hμ
      _ = μ ^ (k + 1) * d N := by rw [pow_succ']; ring

private lemma ratio_stability_step_ge_pow_six
    {d : ℕ → ℝ} (hd_nn : ∀ m, 0 ≤ d m) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (M₁ : ℕ)
    (h_dj : ∀ m : ℕ, M₁ ≤ m → (θ ^ (1 / 16 : ℝ)) ^ (7 * m) ≤ d m →
      |d m ^ 2 - d (m - 1) * d (m + 1)| ≤ C₀ * θ ^ m) :
    let α := θ ^ (1 / 16 : ℝ); let η₁ := (1 + α) / 2
    ∃ M₃ : ℕ, M₁ + 1 ≤ M₃ ∧ ∀ m₀ ≥ M₃, η₁ ^ m₀ ≤ d m₀ → α ^ 6 * d m₀ ≤ d (m₀ + 1) := by
  intro α η₁
  have hα0 : 0 < α := Real.rpow_pos_of_pos hθ0 _
  have hα1 : α < 1 := Real.rpow_lt_one hθ0.le hθ1 (by norm_num)
  have hα16 : α ^ 16 = θ := by
    dsimp [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]; norm_num
  have hη₁_gt : α < η₁ := by dsimp [η₁]; linarith
  have hη₁_pos : 0 < η₁ := hα0.trans hη₁_gt
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα0
  have hα2_lt : α ^ 2 < 1 := pow_lt_one₀ hα0.le hα1 (by norm_num)
  have htend_tail : Tendsto (fun m ↦ 2 * C₀ * (α ^ 2) ^ m / (1 - α ^ 2)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hα2_pos.le
      hα2_lt).const_mul (2 * C₀)).div_const (1 - α ^ 2)
  have htend_half : Tendsto (fun m ↦ C₀ * (α ^ 2) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα2_pos.le hα2_lt).const_mul C₀
  obtain ⟨N₁, hN₁⟩ := (htend_tail.eventually
    (ge_mem_nhds (neg_pos.mpr (Real.log_neg hα2_pos hα2_lt)))).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ :=
    (htend_half.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  let M₂ := max (M₁ + 1) (max N₁ N₂)
  have hM₂_M₁ : M₁ + 1 ≤ M₂ := le_max_left _ _
  have hM₂_tail : 2 * C₀ * (α ^ 2) ^ M₂ / (1 - α ^ 2) ≤ -Real.log (α ^ 2) :=
    hN₁ M₂ ((le_max_left _ _).trans (le_max_right _ _))
  have hM₂_half : C₀ * (α ^ 2) ^ M₂ ≤ 1 / 2 :=
    hN₂ M₂ ((le_max_right _ _).trans (le_max_right _ _))
  have hs_half : ∀ s, M₂ ≤ s → C₀ * α ^ (2 * s) ≤ 1 / 2 := fun s hs ↦ by
    rw [pow_mul]; exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hα2_pos.le hα2_lt.le hs) hC₀).trans hM₂_half
  have hprod_ge : ∀ i m₀ : ℕ, M₂ ≤ i →
      α ^ 2 ≤ ∏ s ∈ Finset.Ioc i m₀, (1 - C₀ * α ^ (2 * s)) := fun i m₀ hi ↦ by
    have hsum_bd : 2 * ∑ s ∈ Finset.Ioc i m₀, C₀ * α ^ (2 * s) ≤ -Real.log (α ^ 2) := by
      rw [show 2 * ∑ s ∈ Finset.Ioc i m₀, C₀ * α ^ (2 * s) =
        2 * C₀ * ∑ s ∈ Finset.Ioc i m₀, (α ^ 2) ^ s by simp_rw [pow_mul, ← Finset.mul_sum]; ring]
      exact (mul_le_mul_of_nonneg_left (geom_Ioc_sum_le hα2_pos.le hα2_lt hi)
        (by positivity)).trans (by simpa [mul_div_assoc] using hM₂_tail)
    calc α ^ 2 = Real.exp (Real.log (α ^ 2)) := (Real.exp_log hα2_pos).symm
      _ ≤ Real.exp (-2 * ∑ s ∈ Finset.Ioc i m₀, C₀ * α ^ (2 * s)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ ∏ s ∈ Finset.Ioc i m₀, (1 - C₀ * α ^ (2 * s)) := exp_neg_two_mul_sum_le_prod_one_sub _ _
          (fun _ _ ↦ mul_nonneg hC₀ (pow_nonneg hα0.le _))
          (fun s hs ↦ hs_half s (hi.trans_lt (Finset.mem_Ioc.mp hs).1).le)
  have hα4_lt : α ^ 4 < η₁ := (pow_le_of_le_one hα0.le hα1.le (by norm_num : 4 ≠ 0)).trans_lt hη₁_gt
  obtain ⟨N₃, hN₃⟩ := (((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (pow_pos hα0 4)).mpr
    hα4_lt)).const_mul_atTop (pow_pos hα0 (4 * M₂))).eventually
      (eventually_gt_atTop (d M₂))).exists_forall_of_atTop
  refine ⟨max M₂ N₃, hM₂_M₁.trans (le_max_left M₂ N₃), fun m₀ hm₀ hd_m₀ ↦ ?_⟩
  have hm₀_M₂ : M₂ ≤ m₀ := (le_max_left _ _).trans hm₀
  have hm₀_N₃ : N₃ ≤ m₀ := (le_max_right _ _).trans hm₀
  by_contra! hlt
  have hdm₀_pos : 0 < d m₀ := lt_of_lt_of_le (pow_pos hη₁_pos m₀) hd_m₀
  have hd_pow7 : α ^ (7 * m₀) ≤ d m₀ := (pow_le_pow_of_le_one hα0.le hα1.le (by omega)).trans
    ((pow_le_pow_left₀ hα0.le hη₁_gt.le m₀).trans hd_m₀)
  have hdm₀1_pos : 0 < d (m₀ + 1) := by
    by_contra! hle
    have hdj0 := h_dj m₀ (by omega) hd_pow7
    rw [le_antisymm hle (hd_nn (m₀ + 1)), mul_zero, sub_zero, abs_of_nonneg (sq_nonneg _),
      ← hα16, ← pow_mul] at hdj0
    have hsq : α ^ (14 * m₀) ≤ d m₀ ^ 2 := by
      rw [show 14 * m₀ = 7 * m₀ * 2 by omega, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hα0.le _) hd_pow7 2
    have hcontra : α ^ (14 * m₀) ≤ (1 / 2) * α ^ (14 * m₀) := by
      calc α ^ (14 * m₀) ≤ d m₀ ^ 2 := hsq
        _ ≤ C₀ * α ^ (16 * m₀) := hdj0
        _ = (C₀ * α ^ (2 * m₀)) * α ^ (14 * m₀) := by
            rw [show 16 * m₀ = 2 * m₀ + 14 * m₀ by omega, pow_add]; ring
        _ ≤ (1 / 2) * α ^ (14 * m₀) :=
            mul_le_mul_of_nonneg_right (hs_half m₀ hm₀_M₂) (pow_nonneg hα0.le _)
    linarith [pow_pos hα0 (14 * m₀)]
  have hinv6 : (α ^ 6)⁻¹ < d m₀ / d (m₀ + 1) := by
    rw [inv_eq_one_div, div_lt_div_iff₀ (pow_pos hα0 6) hdm₀1_pos]; simpa [mul_comm] using hlt
  have hdown : ∀ k : ℕ, k ≤ m₀ - M₂ → let i := m₀ - k
      0 < d i ∧ 0 < d (i + 1) ∧
        (∏ t ∈ Finset.Ioc i m₀, (1 - C₀ * α ^ (2 * t))) * (d m₀ / d (m₀ + 1)) ≤ d i / d (i + 1) ∧
        ((α ^ 4)⁻¹) ^ k * d m₀ ≤ d i := fun k ↦ by
    induction k with
    | zero => intro _; refine ⟨hdm₀_pos, hdm₀1_pos, ?_, ?_⟩ <;> simp
    | succ k ih =>
      intro hk
      obtain ⟨hds_pos, hds1_pos, hrat_s, hds_low⟩ := ih (Nat.le_of_succ_le hk)
      set s := m₀ - k; set i := m₀ - (k + 1)
      have hs_eq : s = i + 1 := by dsimp [s, i]; omega
      have hi_ge : M₂ ≤ i := by dsimp [i]; omega
      have hs_pow : α ^ (7 * s) ≤ d s := by
        have hms : m₀ = k + s := by dsimp [s]; omega
        have h3_ge : (1 : ℝ) ≤ (α ^ 3)⁻¹ :=
          (one_le_inv₀ (pow_pos hα0 3)).mpr (pow_le_one₀ hα0.le hα1.le)
        have h4_mul : (α ^ 4)⁻¹ * α = (α ^ 3)⁻¹ := by field_simp [hα0.ne']
        calc α ^ (7 * s) ≤ α ^ s := pow_le_pow_of_le_one hα0.le hα1.le (by omega)
          _ = (1 : ℝ) ^ k * α ^ s := by simp
          _ ≤ ((α ^ 3)⁻¹) ^ k * α ^ s :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one h3_ge k)
                (pow_nonneg hα0.le _)
          _ = ((α ^ 4)⁻¹) ^ k * α ^ m₀ := by rw [← h4_mul, mul_pow, mul_assoc, ← pow_add, ← hms]
          _ ≤ ((α ^ 4)⁻¹) ^ k * d m₀ := mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ hα0.le hη₁_gt.le m₀).trans hd_m₀)
              (pow_nonneg (inv_nonneg.mpr (pow_nonneg hα0.le 4)) k)
          _ ≤ d s := hds_low
      have hdj_s := h_dj s (by omega) hs_pow; rw [show s - 1 = i by omega] at hdj_s
      have hdiv_s : 1 - (d i * d (s + 1)) / d s ^ 2 ≤ C₀ * α ^ (2 * s) := by
        have h1 : d s ^ 2 - d i * d (s + 1) ≤ C₀ * α ^ (16 * s) :=
          (le_abs_self _).trans (hdj_s.trans_eq (by rw [← hα16, ← pow_mul]))
        have h2 := (div_le_div_of_nonneg_right h1 (sq_pos_of_pos hds_pos).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hC₀ (pow_nonneg hα0.le _))
            (sq_pos_of_pos (pow_pos hα0 _)) (pow_le_pow_left₀ (pow_nonneg hα0.le _) hs_pow 2))
        rw [show (d s ^ 2 - d i * d (s + 1)) / d s ^ 2 = 1 - (d i * d (s + 1)) / d s ^ 2 by
          field_simp [hds_pos.ne'], show C₀ * α ^ (16 * s) / (α ^ (7 * s)) ^ 2 = C₀ * α ^ (2 * s)
          by rw [← pow_mul, show 7 * s * 2 = 14 * s by omega, show 16 * s = 2 * s + 14 * s by
            omega, pow_add]; field_simp [(pow_pos hα0 (14 * s)).ne']] at h2
        exact h2
      have hratio_step : (1 - C₀ * α ^ (2 * s)) * (d s / d (s + 1)) ≤ d i / d (i + 1) := by
        have hpos_rat : 0 < d s / d (s + 1) := div_pos hds_pos hds1_pos
        have h_le : 1 - C₀ * α ^ (2 * s) ≤ (d i * d (s + 1)) / d s ^ 2 := by linarith
        calc (1 - C₀ * α ^ (2 * s)) * (d s / d (s + 1))
            ≤ ((d i * d (s + 1)) / d s ^ 2) * (d s / d (s + 1)) :=
              mul_le_mul_of_nonneg_right h_le hpos_rat.le
          _ = d i / d (i + 1) := by rw [← hs_eq]; field_simp [hds_pos.ne', hds1_pos.ne']
      have hIoc_eq : Finset.Ioc i m₀ = insert s (Finset.Ioc s m₀) := by
        ext t; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hrat_i : (∏ t ∈ Finset.Ioc i m₀, (1 - C₀ * α ^ (2 * t))) * (d m₀ / d (m₀ + 1)) ≤
          d i / d (i + 1) := by
        rw [hIoc_eq, Finset.prod_insert (by simp), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hrat_s (by linarith [hs_half s (by omega)])).trans
          hratio_step
      have hrat_i_gt : (α ^ 4)⁻¹ < d i / d (i + 1) :=
        (show (α ^ 4)⁻¹ = α ^ 2 * (α ^ 6)⁻¹ by field_simp [hα0.ne']) ▸
          ((mul_lt_mul_of_pos_left hinv6 hα2_pos).trans_le (mul_le_mul_of_nonneg_right
            (hprod_ge i m₀ hi_ge) (div_nonneg hdm₀_pos.le hdm₀1_pos.le))).trans_le hrat_i
      have hdi_gt : (α ^ 4)⁻¹ * d (i + 1) < d i := (lt_div_iff₀ (hs_eq ▸ hds_pos)).mp hrat_i_gt
      have hdi_pos : 0 < d i :=
        lt_trans (mul_pos (inv_pos.mpr (pow_pos hα0 4)) (hs_eq ▸ hds_pos)) hdi_gt
      have hdi_low : ((α ^ 4)⁻¹) ^ (k + 1) * d m₀ ≤ d i := by
        calc ((α ^ 4)⁻¹) ^ (k + 1) * d m₀ = (α ^ 4)⁻¹ * (((α ^ 4)⁻¹) ^ k * d m₀) := by
              rw [pow_succ']; ring
          _ ≤ (α ^ 4)⁻¹ * d (i + 1) :=
              mul_le_mul_of_nonneg_left (hs_eq ▸ hds_low) (inv_nonneg.mpr (pow_nonneg hα0.le 4))
          _ ≤ d i := hdi_gt.le
      exact ⟨hdi_pos, hs_eq ▸ hds_pos, hrat_i, hdi_low⟩
  have hM₂_low := (hdown (m₀ - M₂) le_rfl).2.2.2
  rw [show m₀ - (m₀ - M₂) = M₂ by omega] at hM₂_low
  have hpow_eq : ((α ^ 4)⁻¹) ^ (m₀ - M₂) = α ^ (4 * M₂) * ((α ^ 4)⁻¹) ^ m₀ := by
    nth_rw 2 [show m₀ = M₂ + (m₀ - M₂) by omega]
    rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 4 hα0.ne'),
      one_pow, one_mul]
  have hcontra_pow : α ^ (4 * M₂) * (η₁ / α ^ 4) ^ m₀ ≤ d M₂ := by
    rw [div_eq_mul_inv, mul_pow, mul_comm (η₁ ^ m₀), ← mul_assoc, ← hpow_eq]
    have hinv_nn : 0 ≤ ((α ^ 4)⁻¹) ^ (m₀ - M₂) :=
      pow_nonneg (inv_nonneg.mpr (pow_nonneg hα0.le 4)) _
    exact (mul_le_mul_of_nonneg_left hd_m₀ hinv_nn).trans hM₂_low
  linarith [hN₃ m₀ hm₀_N₃]

/-- **Desnanot–Jacobi ratio stability**: a subexponential nonnegative sequence `d m` satisfying the
approximate Desnanot–Jacobi inequality `|d m ^ 2 - d (m - 1) * d (m + 1)| ≤ C₀ * θ ^ m`
whenever `d m ≥ θ ^ (7 * m / 16)` and attaining `d m ≥ η ^ m` infinitely often for every
`η ∈ (0, 1)` satisfies `d m ≥ η ^ m` eventually for every `η ∈ (0, 1)`. -/
theorem ratio_stability_eventually_ge_of_desnanot
    {d : ℕ → ℝ} (hd_nn : ∀ m, 0 ≤ d m) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (M₁ : ℕ)
    (h_upper : ∀ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, d m ≤ C * (1 + δ) ^ m)
    (h_dj : ∀ m : ℕ, M₁ ≤ m → (θ ^ (1 / 16 : ℝ)) ^ (7 * m) ≤ d m →
      |d m ^ 2 - d (m - 1) * d (m + 1)| ≤ C₀ * θ ^ m)
    (h_inf : ∀ η : ℝ, 0 < η → η < 1 → ∀ M : ℕ, ∃ m ≥ M, η ^ m ≤ d m) :
    ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ m in Filter.atTop, η ^ m ≤ d m := by
  set α := θ ^ (1 / 16 : ℝ); set η₁ := (1 + α) / 2
  have hα0 : 0 < α := Real.rpow_pos_of_pos hθ0 _
  have hα1 : α < 1 := Real.rpow_lt_one hθ0.le hθ1 (by norm_num)
  have hα16 : α ^ 16 = θ := by
    dsimp [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]; norm_num
  have hη₁_bds : α < η₁ ∧ η₁ < 1 := by dsimp [η₁]; constructor <;> linarith
  have hη₁_gt := hη₁_bds.1; have hη₁_lt := hη₁_bds.2; have hη₁_pos : 0 < η₁ := hα0.trans hη₁_gt
  obtain ⟨M₃, hM₃_M₁, hstep6⟩ := ratio_stability_step_ge_pow_six hd_nn hθ0 hθ1 hC₀ M₁ h_dj
  let q_err : ℝ := α ^ 16 / η₁ ^ 2
  have hqerr0 : 0 < q_err := div_pos (pow_pos hα0 16) (sq_pos_of_pos hη₁_pos)
  have hqerr1 : q_err < 1 := (div_lt_one (sq_pos_of_pos hη₁_pos)).mpr
    ((pow_le_pow_of_le_one hα0.le hα1.le (by norm_num)).trans_lt (sq_lt_sq' (by linarith) hη₁_gt))
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα0
  have hα2_lt : α ^ 2 < 1 := pow_lt_one₀ hα0.le hα1 (by norm_num)
  have htend_e1 : Tendsto (fun m ↦ C₀ * q_err ^ m * α ^ 2) atTop (𝓝 0) := by simpa using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hqerr0.le hqerr1).const_mul C₀).mul_const (α ^ 2)
  have htend_e2 : Tendsto (fun m ↦ 2 * C₀ * q_err ^ m * α ^ 2 / (1 - α ^ 2)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (((tendsto_pow_atTop_nhds_zero_of_lt_one hqerr0.le
      hqerr1).const_mul (2 * C₀)).mul_const (α ^ 2)).div_const (1 - α ^ 2)
  obtain ⟨N₁, hN₁⟩ :=
    (htend_e1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ :=
    (htend_e2.eventually (ge_mem_nhds (neg_pos.mpr (Real.log_neg hα0 hα1)))).exists_forall_of_atTop
  obtain ⟨m₀, hm₀_ge, hm₀_d⟩ := h_inf η₁ hη₁_pos hη₁_lt (max M₃ (max N₁ N₂))
  have hm₀_M₃ : M₃ ≤ m₀ := (le_max_left _ _).trans hm₀_ge
  have hm₀_half : C₀ * q_err ^ m₀ * α ^ 2 ≤ 1 / 2 :=
    hN₁ m₀ ((le_max_left _ _).trans ((le_max_right _ _).trans hm₀_ge))
  have hm₀_log : 2 * C₀ * q_err ^ m₀ * α ^ 2 / (1 - α ^ 2) ≤ -Real.log α :=
    hN₂ m₀ ((le_max_right _ _).trans ((le_max_right _ _).trans hm₀_ge))
  have hdm₀_pos : 0 < d m₀ := lt_of_lt_of_le (pow_pos hη₁_pos m₀) hm₀_d
  have hstep_m₀ : α ^ 6 * d m₀ ≤ d (m₀ + 1) := hstep6 m₀ hm₀_M₃ hm₀_d
  let r : ℕ → ℝ := fun j ↦ d (j + 1) / d j
  have hrm₀_ge : α ^ 6 ≤ r m₀ := (le_div_iff₀ hdm₀_pos).mpr hstep_m₀
  have hrm₀_pos : 0 < r m₀ := (pow_pos hα0 6).trans_le hrm₀_ge
  let e : ℕ → ℝ := fun t ↦ C₀ * q_err ^ m₀ * α ^ (2 * (t + 1))
  have he_nn : ∀ t, 0 ≤ e t := fun t ↦ by dsimp [e]; positivity
  have he_half : ∀ t, e t ≤ 1 / 2 := fun t ↦ by
    calc e t = C₀ * q_err ^ m₀ * (α ^ 2) ^ (t + 1) := by dsimp [e]; rw [pow_mul]
      _ ≤ C₀ * q_err ^ m₀ * (α ^ 2) ^ 1 := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hα2_pos.le hα2_lt.le (Nat.le_add_left 1 t))
          (mul_nonneg hC₀ (pow_nonneg hqerr0.le m₀))
      _ ≤ 1 / 2 := by simpa [mul_assoc, pow_one] using hm₀_half
  have he_sum_le : ∀ N : ℕ, 2 * ∑ s ∈ Finset.range N, e s ≤ -Real.log α := fun N ↦ by
    rw [show 2 * ∑ s ∈ Finset.range N, e s = (2 * C₀ * q_err ^ m₀ * α ^ 2) *
      ∑ s ∈ Finset.range N, (α ^ 2) ^ s by
      simp only [e, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show 2 * (s + 1) = 2 + 2 * s by omega, pow_add, pow_mul]; ring]
    exact (mul_le_mul_of_nonneg_left (geom_range_sum_le hα2_pos.le hα2_lt N)
      (by positivity)).trans (by simpa [div_eq_mul_inv] using hm₀_log)
  have hprod_sub_ge : ∀ N : ℕ, α ≤ ∏ s ∈ Finset.range N, (1 - e s) := fun N ↦
    calc α = Real.exp (Real.log α) := (Real.exp_log hα0).symm
      _ ≤ Real.exp (-2 * ∑ s ∈ Finset.range N, e s) :=
          Real.exp_le_exp.mpr (by linarith [he_sum_le N])
      _ ≤ ∏ s ∈ Finset.range N, (1 - e s) :=
          exp_neg_two_mul_sum_le_prod_one_sub _ _ (fun s _ ↦ he_nn s) (fun s _ ↦ he_half s)
  have hprod_add_le : ∀ N : ℕ, ∏ s ∈ Finset.range N, (1 + e s) ≤ α⁻¹ := fun N ↦
    (prod_one_add_le_exp_sum _ _ fun s _ ↦ he_nn s).trans ((Real.exp_le_exp.mpr (by
      linarith [he_sum_le N, Finset.sum_nonneg (s := Finset.range N) fun s _ ↦ he_nn s] :
      ∑ s ∈ Finset.range N, e s ≤ -Real.log α)).trans_eq (by rw [Real.exp_neg, Real.exp_log hα0]))
  have h_dj_ratio : ∀ t : ℕ, 0 < d (m₀ + t) → 0 < d (m₀ + t + 1) →
      η₁ ^ m₀ * α ^ (7 * (t + 1)) ≤ d (m₀ + t + 1) →
      |1 - r (m₀ + t + 1) / r (m₀ + t)| ≤ e t := fun t hdt_pos hdt1_pos hdt1_low ↦ by
    have hpow7_t1 : α ^ (7 * (m₀ + t + 1)) ≤ d (m₀ + t + 1) := by
      have h1 : α ^ (7 * m₀) ≤ η₁ ^ m₀ :=
        (pow_le_pow_of_le_one hα0.le hα1.le (by omega)).trans
          (pow_le_pow_left₀ hα0.le hη₁_gt.le m₀)
      rw [show 7 * (m₀ + t + 1) = 7 * m₀ + 7 * (t + 1) by omega, pow_add]
      exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hα0.le _)).trans hdt1_low
    have hdj_t := h_dj (m₀ + t + 1) (by omega) hpow7_t1; rw [Nat.add_sub_cancel] at hdj_t
    have heq_quot : 1 - r (m₀ + t + 1) / r (m₀ + t) =
        (d (m₀ + t + 1) ^ 2 - d (m₀ + t) * d (m₀ + t + 2)) / d (m₀ + t + 1) ^ 2 := by
      dsimp [r]; field_simp [hdt_pos.ne', hdt1_pos.ne']
    have hnum_bd : |d (m₀ + t + 1) ^ 2 - d (m₀ + t) * d (m₀ + t + 2)| ≤
        C₀ * α ^ (16 * (m₀ + t + 1)) := by simpa [← hα16, ← pow_mul] using hdj_t
    rw [heq_quot, abs_div, abs_of_pos (sq_pos_of_pos hdt1_pos)]
    calc |d (m₀ + t + 1) ^ 2 - d (m₀ + t) * d (m₀ + t + 2)| / d (m₀ + t + 1) ^ 2
        ≤ C₀ * α ^ (16 * (m₀ + t + 1)) / (η₁ ^ m₀ * α ^ (7 * (t + 1))) ^ 2 :=
          div_le_div₀ (mul_nonneg hC₀ (pow_nonneg hα0.le _)) hnum_bd
            (sq_pos_of_pos (mul_pos (pow_pos hη₁_pos m₀) (pow_pos hα0 _)))
            (pow_le_pow_left₀ (by positivity) hdt1_low 2)
      _ = e t := by
          have h_alg (y : ℝ) (hy : y ≠ 0) :
              C₀ * α ^ (16 * (m₀ + t + 1)) / (y ^ m₀ * α ^ (7 * (t + 1))) ^ 2 =
                C₀ * (α ^ 16 / y ^ 2) ^ m₀ * α ^ (2 * (t + 1)) := by
            rw [show 16 * (m₀ + t + 1) = 16 * m₀ + (14 * (t + 1) + 2 * (t + 1)) by omega,
              pow_add, pow_add, mul_pow, div_pow, ← pow_mul α 16, ← pow_mul α,
              ← pow_mul y, ← pow_mul y, show m₀ * 2 = 2 * m₀ by omega,
              show 7 * (t + 1) * 2 = 14 * (t + 1) by omega]
            field_simp [hy, hα0.ne']
          exact h_alg η₁ hη₁_pos.ne'
  have hfwd : ∀ t : ℕ, 0 < d (m₀ + t) ∧ 0 < d (m₀ + t + 1) ∧ η₁ ^ m₀ * α ^ (7 * t) ≤ d (m₀ + t) ∧
        r m₀ * ∏ s ∈ Finset.range t, (1 - e s) ≤ r (m₀ + t) ∧
        r (m₀ + t) ≤ r m₀ * ∏ s ∈ Finset.range t, (1 + e s) := fun t ↦ by
    induction t with
    | zero => exact ⟨hdm₀_pos, lt_of_lt_of_le (mul_pos (pow_pos hα0 6) hdm₀_pos) hstep_m₀,
        by simpa using hm₀_d, by simp, by simp⟩
    | succ t ih =>
      obtain ⟨hdt_pos, hdt1_pos, hdt_low, hrt_low, hrt_upp⟩ := ih
      have hrt_ge7 : α ^ 7 ≤ r (m₀ + t) := (calc α ^ 7 = α ^ 6 * α := by ring
        _ ≤ r m₀ * ∏ s ∈ Finset.range t, (1 - e s) :=
            mul_le_mul hrm₀_ge (hprod_sub_ge t) hα0.le hrm₀_pos.le).trans hrt_low
      have hrt_pos : 0 < r (m₀ + t) := (pow_pos hα0 7).trans_le hrt_ge7
      have hdt1_low : η₁ ^ m₀ * α ^ (7 * (t + 1)) ≤ d (m₀ + t + 1) := by
        rw [mul_add, mul_one, pow_add, show η₁ ^ m₀ * (α ^ (7 * t) * α ^ 7) =
          α ^ 7 * (η₁ ^ m₀ * α ^ (7 * t)) by ring]
        exact (mul_le_mul hrt_ge7 hdt_low (by positivity) hrt_pos.le).trans_eq
          (div_mul_cancel₀ _ hdt_pos.ne')
      obtain ⟨hlow_q, hupp_q⟩ := abs_sub_le_iff.mp (h_dj_ratio t hdt_pos hdt1_pos hdt1_low)
      have hstep_low : r (m₀ + t) * (1 - e t) ≤ r (m₀ + t + 1) := by
        have h1 := mul_le_mul_of_nonneg_left (by linarith : 1 - e t ≤ r (m₀ + t + 1) / r (m₀ + t))
          hrt_pos.le
        rwa [mul_div_cancel₀ _ hrt_pos.ne'] at h1
      have hstep_upp : r (m₀ + t + 1) ≤ r (m₀ + t) * (1 + e t) := by
        have h1 := mul_le_mul_of_nonneg_left (by linarith : r (m₀ + t + 1) / r (m₀ + t) ≤ 1 + e t)
          hrt_pos.le
        rwa [mul_div_cancel₀ _ hrt_pos.ne'] at h1
      have hdt2_pos : 0 < d (m₀ + t + 2) := by
        have heq_mul : r (m₀ + t + 1) * d (m₀ + t + 1) = d (m₀ + t + 2) :=
          div_mul_cancel₀ _ hdt1_pos.ne'
        exact heq_mul ▸ mul_pos ((mul_pos hrt_pos (by linarith [he_half t] :
          0 < 1 - e t)).trans_le hstep_low) hdt1_pos
      have hprod_low : r m₀ * ∏ s ∈ Finset.range (t + 1), (1 - e s) ≤ r (m₀ + (t + 1)) := by
        rw [Finset.prod_range_succ, ← mul_assoc, show m₀ + (t + 1) = m₀ + t + 1 by omega]
        exact (mul_le_mul_of_nonneg_right hrt_low (by linarith [he_half t])).trans hstep_low
      have hprod_upp : r (m₀ + (t + 1)) ≤ r m₀ * ∏ s ∈ Finset.range (t + 1), (1 + e s) := by
        rw [Finset.prod_range_succ, ← mul_assoc, show m₀ + (t + 1) = m₀ + t + 1 by omega]
        exact hstep_upp.trans (mul_le_mul_of_nonneg_right hrt_upp (by linarith [he_nn t]))
      exact ⟨hdt1_pos, hdt2_pos, hdt1_low, hprod_low, hprod_upp⟩
  have hr_bd_upp : ∀ t : ℕ, r (m₀ + t) ≤ r m₀ * α⁻¹ := fun t ↦
    (hfwd t).2.2.2.2.trans (mul_le_mul_of_nonneg_left (hprod_add_le t) hrm₀_pos.le)
  have hr_bd_low : ∀ t : ℕ, α ^ 7 ≤ r (m₀ + t) := fun t ↦
    (calc α ^ 7 = α ^ 6 * α := by ring
      _ ≤ r m₀ * ∏ s ∈ Finset.range t, (1 - e s) :=
          mul_le_mul hrm₀_ge (hprod_sub_ge t) hα0.le hrm₀_pos.le).trans (hfwd t).2.2.2.1
  have hstep_dist : ∀ t : ℕ, dist (r (m₀ + t)) (r (m₀ + (t + 1))) ≤ (r m₀ * α⁻¹) * e t := fun t ↦ by
    have hrt_pos : 0 < r (m₀ + t) := (pow_pos hα0 7).trans_le (hr_bd_low t)
    have heq_d : dist (r (m₀ + t)) (r (m₀ + (t + 1))) =
        r (m₀ + t) * |1 - r (m₀ + t + 1) / r (m₀ + t)| := by
      rw [Real.dist_eq, show m₀ + (t + 1) = m₀ + t + 1 by omega,
        ← abs_of_pos hrt_pos, ← abs_mul, abs_of_pos hrt_pos]
      congr 1; field_simp [hrt_pos.ne']
    rw [heq_d]
    exact mul_le_mul (hr_bd_upp t) (h_dj_ratio t (hfwd t).1 (hfwd t).2.1 (hfwd (t + 1)).2.2.1)
      (abs_nonneg _) (mul_nonneg hrm₀_pos.le (inv_pos.mpr hα0).le)
  have hsum_e : Summable fun t ↦ (r m₀ * α⁻¹) * e t := by
    have hfun : (fun t ↦ (r m₀ * α⁻¹) * e t) =
        fun t ↦ (r m₀ * α⁻¹ * (C₀ * q_err ^ m₀ * α ^ 2)) * (α ^ 2) ^ t := by
      ext t; dsimp [e]; rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add, pow_mul]; ring
    rw [hfun]
    exact (summable_geometric_of_lt_one hα2_pos.le hα2_lt).mul_left _
  obtain ⟨L, hL_shift⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hstep_dist hsum_e))
  have hL : Tendsto r atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat m₀).mp (by simpa [Nat.add_comm] using hL_shift)
  have hL_pos : 0 < L :=
    (pow_pos hα0 7).trans_le (ge_of_tendsto hL_shift (Eventually.of_forall hr_bd_low))
  have hdm₀_add : ∀ N : ℕ, m₀ ≤ N → ∀ k : ℕ, 0 < d (N + k) := fun N hN k ↦ by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hN; rw [ht, add_assoc]; exact (hfwd (t + k)).1
  have hL_eq : L = 1 := by
    rcases lt_trichotomy L 1 with hlt | rfl | hgt
    · let μ : ℝ := (1 + L) / 2; let η₂ : ℝ := (1 + μ) / 2
      have hμ_gt : L < μ := by dsimp [μ]; linarith
      have hμ_pos : 0 < μ := hL_pos.trans hμ_gt
      have hη₂_gt : μ < η₂ := by dsimp [η₂, μ]; linarith
      have hη₂_lt : η₂ < 1 := by dsimp [η₂, μ]; linarith
      have hη₂_pos : 0 < η₂ := hμ_pos.trans hη₂_gt
      obtain ⟨N, hN⟩ := (hL.eventually (ge_mem_nhds hμ_gt)).exists_forall_of_atTop
      let N' := max N m₀
      have hle_pow := le_pow_mul_of_div_le hμ_pos.le (hdm₀_add N' (le_max_right _ _))
        fun k ↦ hN (N' + k) ((le_max_left N m₀).trans (Nat.le_add_right N' k))
      have htend0 : Tendsto (fun k ↦ (d N' / η₂ ^ N') * (μ / η₂) ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hμ_pos.le hη₂_pos.le)
          ((div_lt_one hη₂_pos).mpr hη₂_gt)).const_mul (d N' / η₂ ^ N')
      obtain ⟨K, hK⟩ := (htend0.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
      obtain ⟨m, hm_ge, hm_d⟩ := h_inf η₂ hη₂_pos hη₂_lt (N' + K)
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N' K) hm_ge)
      have h1 : d N' * (μ / η₂) ^ k < η₂ ^ N' := by
        have := mul_lt_mul_of_pos_right (hK k (by omega)) (pow_pos hη₂_pos N')
        rwa [one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_pos hη₂_pos N').ne'] at this
      have hbd1 : μ ^ k * d N' < η₂ ^ (N' + k) := by
        rw [pow_add, show μ ^ k * d N' = (d N' * (μ / η₂) ^ k) * η₂ ^ k by
          rw [mul_assoc (d N'), ← mul_pow, div_mul_cancel₀ _ hη₂_pos.ne', mul_comm]]
        exact mul_lt_mul_of_pos_right h1 (pow_pos hη₂_pos k)
      have hbd2 : d m ≤ μ ^ k * d N' := hk_eq ▸ hle_pow k
      rw [← hk_eq] at hbd1; linarith
    · rfl
    · let δ : ℝ := (L - 1) / 4; let μ : ℝ := (1 + L) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hμ_gt : 1 + δ < μ := by dsimp [δ, μ]; linarith
      have hμ_lt : μ < L := by dsimp [μ]; linarith
      obtain ⟨C, _, hC_bd⟩ := h_upper δ hδ
      obtain ⟨N, hN⟩ := (hL.eventually (le_mem_nhds hμ_lt)).exists_forall_of_atTop
      let N' := max N m₀
      have hN'_pos : 0 < d N' := by simpa using hdm₀_add N' (le_max_right _ _) 0
      have hge_pow := pow_mul_le_of_div_ge (by linarith : 0 ≤ μ) (hdm₀_add N' (le_max_right _ _))
        fun k ↦ hN (N' + k) ((le_max_left N m₀).trans (Nat.le_add_right N' k))
      have h1δ_pos : 0 < 1 + δ := by linarith
      obtain ⟨K, hK⟩ := (((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div h1δ_pos).mpr
        hμ_gt)).const_mul_atTop hN'_pos).eventually
        (eventually_gt_atTop (C * (1 + δ) ^ N'))).exists_forall_of_atTop
      have h1 : d N' * (μ / (1 + δ)) ^ K ≤ C * (1 + δ) ^ N' := by
        have hle := (hge_pow K).trans (hC_bd (N' + K)); rw [pow_add] at hle
        rw [show d N' * (μ / (1 + δ)) ^ K = (μ ^ K * d N') / (1 + δ) ^ K by rw [div_pow]; ring,
          div_le_iff₀ (pow_pos h1δ_pos K)]
        linarith
      linarith [hK K le_rfl]
  rw [hL_eq] at hL
  intro η hη0 hη1
  let η' : ℝ := (1 + η) / 2
  have hη'_bds : η < η' ∧ η' < 1 := by dsimp [η']; constructor <;> linarith
  have hη'_gt := hη'_bds.1; have hη'_lt := hη'_bds.2; have hη'_pos : 0 < η' := hη0.trans hη'_gt
  obtain ⟨N, hN⟩ := (hL.eventually (le_mem_nhds hη'_lt)).exists_forall_of_atTop
  let N' := max N m₀
  have hN'_pos : 0 < d N' := by simpa using hdm₀_add N' (le_max_right _ _) 0
  have hge_pow := pow_mul_le_of_div_ge hη'_pos.le (hdm₀_add N' (le_max_right _ _))
    fun k ↦ hN (N' + k) ((le_max_left N m₀).trans (Nat.le_add_right N' k))
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hη0.le hη'_pos.le)
    ((div_lt_one hη'_pos).mpr hη'_gt)).eventually
    (ge_mem_nhds (div_pos hN'_pos (pow_pos hη0 N')))).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨N' + K, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N' K) hm)
  have hle_k := hK k (by omega)
  rw [div_pow, div_le_div_iff₀ (pow_pos hη'_pos k) (pow_pos hη0 N')] at hle_k
  exact (pow_add η N' k).trans_le ((by linarith : η ^ N' * η ^ k ≤ η' ^ k * d N').trans (hge_pow k))

/-! ### 2. Pole-clearing bounds and simultaneous determinant lower bounds -/

private lemma prod_min_norm_le_prod {q : ℕ} (lam : Fin q → ℂ)
    (hlam_gt1 : ∀ i : Fin q, 1 < ‖lam i‖) (k : ℕ) :
    ∏ t : Fin (min k q), ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖ ≤
      ∏ i : Fin q, ‖lam i‖ := by
  by_cases hkq : k ≤ q
  · have hmin : min k q = k := min_eq_left hkq
    have hsplit : (∏ i : Fin q, ‖lam i‖) =
        (∏ t : Fin k, ‖lam ⟨t, lt_of_lt_of_le t.isLt hkq⟩‖) *
        ∏ t : Fin (q - k), ‖lam ⟨k + (t : ℕ), by omega⟩‖ := by
      rw [← Equiv.prod_comp (finCongr (Nat.add_sub_of_le hkq)), Fin.prod_univ_add]; rfl
    have hhead : (∏ t : Fin (min k q), ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖) =
        ∏ t : Fin k, ‖lam ⟨t, lt_of_lt_of_le t.isLt hkq⟩‖ := by
      rw [← Equiv.prod_comp (finCongr hmin).symm]; rfl
    have htail : 1 ≤ ∏ t : Fin (q - k), ‖lam ⟨k + (t : ℕ), by omega⟩‖ := by
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin (q - k) ↦ (1 : ℝ))
        (fun _ _ ↦ zero_le_one) fun t _ ↦ (hlam_gt1 _).le
    rw [hsplit, hhead]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) htail
  · exact (Equiv.prod_comp (finCongr (min_eq_right (le_of_not_ge hkq)))
      (fun i : Fin q ↦ ‖lam i‖)).le

private lemma norm_coeff_poly_mul_le_pow {R : Type*} [NormedCommRing R] (P : R[X]) {f : R⟦X⟧}
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 1 ≤ β) (hf : ∀ n, ‖f.coeff n‖ ≤ C * β ^ n) (n : ℕ) :
    ‖((P : R⟦X⟧) * f).coeff n‖ ≤ (P.l1Norm * C) * β ^ n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [Polynomial.coeff_coe]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖P.coeff k * f.coeff (n - k)‖ ≤ ‖P.coeff k‖ * (C * β ^ n) := fun k _ ↦
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((hf (n - k)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ (Nat.sub_le n k)) hC))
      (norm_nonneg _))
  refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.sum_mul]
  have hsum : (∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖) ≤ P.l1Norm := by
    rw [Polynomial.l1Norm_eq_sum_support, ← Finset.sum_filter_of_ne (p := (· ∈ P.support))
      fun k _ hk ↦ Polynomial.mem_support_iff.mpr (norm_ne_zero_iff.mp hk)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk ↦ (Finset.mem_filter.mp hk).2)
      fun _ _ _ ↦ norm_nonneg _
  exact (mul_le_mul_of_nonneg_right hsum
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hβ) n))).trans_eq (by ring)

private lemma pole_clearing_coeff_bound {g h : ℂ⟦X⟧} {A B : ℂ[X]}
    (hBh_eq : (B : ℂ⟦X⟧) * h = (B : ℂ⟦X⟧) * g - (A : ℂ⟦X⟧))
    (hBh_rad : 1 ≤ ((B : ℂ⟦X⟧) * h).radius) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖((B : ℂ⟦X⟧) * g).coeff n‖ ≤ C * (1 + ε) ^ n := by
  obtain ⟨C₁, hC₁, hbd⟩ := norm_coeff_le_of_radius_ge_one hBh_rad (by linarith : 1 < 1 + ε)
  refine ⟨C₁ + A.l1Norm, add_nonneg hC₁ A.l1Norm_nonneg, fun n ↦ ?_⟩
  have hBg : (B : ℂ⟦X⟧) * g = (B : ℂ⟦X⟧) * h + (A : ℂ⟦X⟧) := by rw [hBh_eq]; ring
  have hA_bd : ‖(A : ℂ⟦X⟧).coeff n‖ ≤ A.l1Norm * (1 + ε) ^ n := by
    rw [Polynomial.coeff_coe]
    exact (A.norm_coeff_le_l1Norm n).trans
      (le_mul_of_one_le_right A.l1Norm_nonneg (one_le_pow₀ (by linarith)))
  rw [hBg, map_add]
  exact (norm_add_le _ _).trans ((add_le_add (hbd n) hA_bd).trans_eq (by ring))

private lemma pole_clearing_det_le {g h : ℂ⟦X⟧} {q : ℕ} {lam : Fin q → ℂ}
    (hlam_anti : ∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖)
    (hlam_gt1 : ∀ i : Fin q, 1 < ‖lam i‖) {A B : ℂ[X]}
    (hB : B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X))
    (hBh_eq : (B : ℂ⟦X⟧) * h = (B : ℂ⟦X⟧) * g - (A : ℂ⟦X⟧))
    (hBh_rad : 1 ≤ ((B : ℂ⟦X⟧) * h).radius) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖(padeAMatrix (fun s ↦ g.coeff s) m k).det‖ ≤
      C * ((1 + ε) ^ k * ∏ i : Fin q, ‖lam i‖) ^ m := by
  obtain ⟨C₀, hC₀, hbd⟩ := pole_clearing_coeff_bound hBh_eq hBh_rad hε
  have hmk : mk (fun s ↦ g.coeff s) = g := PowerSeries.ext fun s ↦ PowerSeries.coeff_mk s _
  obtain ⟨C, hC, hdet⟩ := norm_det_padeAMatrix_le_of_pole_clearing (fun s ↦ g.coeff s) lam
    hlam_anti hlam_gt1 hC₀ hε (by simpa [hB, hmk] using hbd) (k := k)
  exact ⟨C, hC, fun m ↦ (hdet m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (prod_min_norm_le_prod lam hlam_gt1 k) (pow_nonneg (by linarith) k))
    m) hC)⟩

private lemma pole_clearing_l1Norm_le {g h : ℂ⟦X⟧} {q : ℕ} {lam : Fin q → ℂ}
    (hlam_anti : ∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖)
    (hlam_gt1 : ∀ i : Fin q, 1 < ‖lam i‖) {A B : ℂ[X]}
    (hB : B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X))
    (hBh_eq : (B : ℂ⟦X⟧) * h = (B : ℂ⟦X⟧) * g - (A : ℂ⟦X⟧))
    (hBh_rad : 1 ≤ ((B : ℂ⟦X⟧) * h).radius) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, (padeDenNum (fun s ↦ g.coeff s) m k).l1Norm ≤
      C * ((1 + ε) ^ k * ∏ i : Fin q, ‖lam i‖) ^ m := by
  obtain ⟨C₀, hC₀, hbd⟩ := pole_clearing_coeff_bound hBh_eq hBh_rad hε
  have hmk : mk (fun s ↦ g.coeff s) = g := PowerSeries.ext fun s ↦ PowerSeries.coeff_mk s _
  obtain ⟨C, hC, hnorm⟩ := l1Norm_padeDenNum_le_of_pole_clearing (fun s ↦ g.coeff s) lam
    hlam_anti hlam_gt1 hC₀ hε (by simpa [hB, hmk] using hbd) (k := k)
  exact ⟨C, hC, fun m ↦ (hnorm m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (prod_min_norm_le_prod lam hlam_gt1 k) (pow_nonneg (by linarith) k))
    m) hC)⟩

private lemma ofReal_le_radius_of_coeff_le_pow {f : ℂ⟦X⟧} {ρ C : ℝ} (hρ0 : 0 ≤ ρ)
    {M : ℕ} (hf : ∀ m ≥ M, ‖f.coeff m‖ ≤ C * ρ ^ m)
    {R : ℝ} (hR0 : 0 < R) (hRρ : R * ρ < 1) : ENNReal.ofReal R ≤ f.radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
  have hsR : (s : ℝ) < R := (ENNReal.ofReal_lt_ofReal_iff hR0).mp (by simpa using hs)
  have hlim : Tendsto (fun m ↦ ‖coeff m f‖ * (s : ℝ) ^ m) atTop (𝓝 0) := by
    have hsρ_lt : (s : ℝ) * ρ < 1 := by
      rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
      · simp
      · exact (mul_lt_mul_of_pos_right hsR hρ_pos).trans hRρ
    have hdom : Tendsto (fun m ↦ C * ((s : ℝ) * ρ) ^ m) atTop (𝓝 0) := by simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg s.2 hρ0) hsρ_lt).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg s.2 _))
      (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
    calc ‖coeff m f‖ * (s : ℝ) ^ m ≤ (C * ρ ^ m) * (s : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (hf m hm) (pow_nonneg s.2 m)
      _ = C * ((s : ℝ) * ρ) ^ m := by rw [mul_pow]; ring
  have hres : f.IsRestricted (s : ℝ) := (PowerSeries.isRestricted_iff' (s : ℝ) f).mpr
    (by simpa [Real.norm_eq_abs, abs_of_nonneg s.2] using hlim)
  simpa using le_radius_of_isRestricted hres

private lemma onOpenDisc_of_ennreal_le_radius_lower {f : ℂ⟦X⟧} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hf : ENNReal.ofReal R₀ ≤ f.radius) : f.OnOpenDisc R₀ := by
  rw [onOpenDisc_iff]; intro s hs hsR
  refine isRestricted_of_lt_radius (lt_of_lt_of_le ?_ hf)
  rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs,
    abs_of_nonneg hs.le]
  exact (ENNReal.ofReal_lt_ofReal_iff hR₀).mpr hsR

private lemma evalSeries_mul_of_onOpenDisc {f₁ f₂ : ℂ⟦X⟧} {r : ℝ} (h₁ : f₁.OnOpenDisc r)
    (h₂ : f₂.OnOpenDisc r) {z : ℂ} (hz : ‖z‖ < r) :
    (f₁ * f₂).evalSeries z = f₁.evalSeries z * f₂.evalSeries z := by
  rw [evalSeries_eq_evalAt, h₁.evalAt_mul h₂ hz, ← evalSeries_eq_evalAt, ← evalSeries_eq_evalAt]

private lemma norm_evalSeries_sub_partial_sum_le {f : ℂ⟦X⟧} (hf : f.OnOpenDisc 1)
    {C β r : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hβr : β * r < 1)
    (hf_bd : ∀ j : ℕ, ‖f.coeff j‖ ≤ C * β ^ j) {z : ℂ} (hzr : ‖z‖ ≤ r) (hz1 : ‖z‖ < 1)
    (N : ℕ) :
    ‖f.evalSeries z - ∑ j ∈ Finset.range N, f.coeff j * z ^ j‖ ≤
      (C * (1 - β * r)⁻¹) * (β * r) ^ N := by
  have hsum : Summable fun j : ℕ ↦ f.coeff j * z ^ j := by
    simpa [smul_eq_mul] using (hf.hasSum_evalAt hz1).summable
  rw [evalSeries_def, ← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hterm : ∀ j : ℕ, ‖f.coeff (j + N) * z ^ (j + N)‖ ≤ C * (β * r) ^ (j + N) := fun j ↦ by
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul (hf_bd (j + N)) (pow_le_pow_left₀ (norm_nonneg z) hzr (j + N))
      (pow_nonneg (norm_nonneg z) (j + N)) (mul_nonneg hC (pow_nonneg hβ (j + N)))
  have hsum_dom : Summable fun j : ℕ ↦ C * (β * r) ^ (j + N) :=
    (summable_nat_add_iff N).mpr ((summable_geometric_of_lt_one (mul_nonneg hβ hr) hβr).mul_left C)
  have hsum_norm : Summable fun j : ℕ ↦ ‖f.coeff (j + N) * z ^ (j + N)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_dom
  refine (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm hsum_dom).trans_eq ?_)
  rw [show (fun j : ℕ ↦ C * (β * r) ^ (j + N)) = fun j : ℕ ↦ (C * (β * r) ^ N) * (β * r) ^ j by
    ext j; rw [pow_add]; ring, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hβ hr) hβr]
  ring

private lemma poleOrderSum_le_natDegree_of_witness {R : ℝ} (hR : 0 < R)
    {P : ℂ[X]} (hP : P ≠ 0) {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball 0 R)) (hH0 : H 0 ≠ 0) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) R,
      (-min (MeromorphicOn.divisor (fun w ↦ H w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ≤
        P.natDegree := by
  classical
  have hH_ntop : ∀ z ∈ Metric.ball (0 : ℂ) R, analyticOrderAt H z ≠ ⊤ := fun z hz ↦
    hH.analyticOrderAt_ne_top_of_isPreconnected (convex_ball 0 R).isPreconnected
      (Metric.mem_ball_self hR) hz
      (by simp [(hH 0 (Metric.mem_ball_self hR)).analyticOrderAt_eq_zero.2 hH0])
  have hP_an : ∀ z : ℂ, AnalyticAt ℂ P.eval z := fun z ↦
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P) z (Set.mem_univ _)
  have hmero : MeromorphicOn (fun w ↦ H w / P.eval w) (Metric.ball 0 R) := hH.meromorphicOn.div
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).meromorphicOn
  have hpole_bd : ∀ z ∈ Metric.ball (0 : ℂ) R,
      (-min (MeromorphicOn.divisor (fun w ↦ H w / P.eval w) (Metric.ball 0 R) z) 0).toNat ≤
        analyticOrderNatAt (fun w ↦ P.eval w) z := fun z hz ↦ by
    rw [hmero.divisor_apply hz, show (fun w ↦ H w / P.eval w) = H / P.eval from rfl,
      meromorphicOrderAt_div (hH z hz).meromorphicAt (hP_an z).meromorphicAt,
      (hH z hz).meromorphicOrderAt_eq, (hP_an z).meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt (hH_ntop z hz),
      ← Nat.cast_analyticOrderNatAt (by
        rw [Polynomial.analyticOrderAt_eval hP z]; exact ENat.natCast_ne_top _)]
    have hsub_untop (a b : ℕ) : ((ENat.map Nat.cast (a : ℕ∞) : WithTop ℤ) -
        (ENat.map Nat.cast (b : ℕ∞) : WithTop ℤ)).untop₀ = (a : ℤ) - (b : ℤ) := rfl
    rw [hsub_untop]; omega
  let T : Finset ℂ := P.roots.toFinset.filter (· ∈ Metric.ball (0 : ℂ) R)
  have hsupp : Metric.ball (0 : ℂ) R ∩ Function.support (fun z ↦
      (-min (MeromorphicOn.divisor (fun w ↦ H w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ⊆
      (T : Set ℂ) := fun z ⟨hzb, hznz⟩ ↦ by
    have hpos_P : 0 < analyticOrderNatAt (fun w ↦ P.eval w) z := lt_of_lt_of_le
      (Nat.pos_of_ne_zero (by simpa [Function.mem_support] using hznz)) (hpole_bd z hzb)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP).mpr (apply_eq_zero_of_analyticOrderNatAt_ne_zero
        (f := fun w ↦ P.eval w) hpos_P.ne')), hzb⟩)
  calc (∑ᶠ z ∈ Metric.ball (0 : ℂ) R, (-min (MeromorphicOn.divisor
          (fun w ↦ H w / P.eval w) (Metric.ball 0 R) z) 0).toNat)
      = ∑ z ∈ T, (-min (MeromorphicOn.divisor (fun w ↦ H w / P.eval w)
          (Metric.ball 0 R) z) 0).toNat :=
        finsum_mem_eq_sum_of_subset _ hsupp fun _ hz ↦ (Finset.mem_filter.mp hz).2
    _ ≤ ∑ z ∈ T, analyticOrderNatAt (fun w ↦ P.eval w) z :=
        Finset.sum_le_sum fun z hz ↦ hpole_bd z (Finset.mem_filter.mp hz).2
    _ ≤ ∑ᶠ z ∈ Metric.ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ P.eval w) z := by
        have hsupp_P : Metric.ball (0 : ℂ) R ∩
            Function.support (fun z ↦ analyticOrderNatAt (fun w ↦ P.eval w) z) ⊆ (T : Set ℂ) :=
          fun z ⟨hzb, hznz⟩ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr
              (apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := fun w ↦ P.eval w) hznz)), hzb⟩)
        rw [finsum_mem_eq_sum_of_subset _ hsupp_P fun _ hz ↦ (Finset.mem_filter.mp hz).2]
    _ = (P.roots.filter fun z ↦ dist z 0 < R).card :=
        Polynomial.finsum_analyticOrderNatAt_eval_ball hP 0 R
    _ ≤ P.roots.card := Multiset.card_le_card (Multiset.filter_le _ _)
    _ ≤ P.natDegree := Polynomial.card_roots' P

private lemma exists_poly_limit_of_l1Norm_sub_le {Q : ℕ → ℂ[X]} {k : ℕ}
    (hdeg : ∀ m, (Q m).natDegree ≤ k) {C₁ θ₁ : ℝ} (hC₁ : 0 ≤ C₁) (hθ₁0 : 0 ≤ θ₁)
    (hθ₁1 : θ₁ < 1) {M : ℕ} (hstep : ∀ m ≥ M, (Q (m + 1) - Q m).l1Norm ≤ C₁ * θ₁ ^ m) :
    ∃ Qstar : ℂ[X], Qstar.natDegree ≤ k ∧
      (∀ j : ℕ, Tendsto (fun m ↦ (Q m).coeff j) atTop (𝓝 (Qstar.coeff j))) ∧
      ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ m ≥ M, (Q m - Qstar).l1Norm ≤ C₂ * θ₁ ^ m := by
  have hcoeff_step : ∀ j : ℕ, ∀ m ≥ M,
      dist ((Q m).coeff j) ((Q (m + 1)).coeff j) ≤ C₁ * θ₁ ^ m := fun j m hm ↦ by
    rw [Complex.dist_eq, norm_sub_rev, ← Polynomial.coeff_sub]
    exact ((Q (m + 1) - Q m).norm_coeff_le_l1Norm j).trans (hstep m hm)
  have hex_lim : ∀ j : ℕ, ∃ c : ℂ, Tendsto (fun m ↦ (Q m).coeff j) atTop (𝓝 c) := fun j ↦ by
    obtain ⟨c, hc_shift⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
      (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
        (fun t ↦ by simpa [Nat.add_assoc, Nat.add_comm] using hcoeff_step j (t + M) (by omega))
        ((summable_nat_add_iff M).mpr ((summable_geometric_of_lt_one hθ₁0 hθ₁1).mul_left C₁))))
    exact ⟨c, (tendsto_add_atTop_iff_nat M).mp (by simpa [Nat.add_comm] using hc_shift)⟩
  choose c hc using hex_lim
  let Qstar : ℂ[X] := ∑ j ∈ Finset.range (k + 1), Polynomial.monomial j (c j)
  have hQstar_coeff : ∀ j : ℕ, Qstar.coeff j = if j < k + 1 then c j else 0 := fun j ↦ by
    dsimp [Qstar]; rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
    by_cases hj : j < k + 1
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; exact ite_eq_right hij
      · intro hmem; exact absurd (Finset.mem_range.mpr hj) hmem
    · rw [ite_eq_right hj]
      exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by rw [Finset.mem_range] at hi; omega)
  have hQstar_deg : Qstar.natDegree ≤ k := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun j hj ↦ by rw [hQstar_coeff, ite_eq_right (by omega)]
  have hQstar_lim : ∀ j : ℕ, Tendsto (fun m ↦ (Q m).coeff j) atTop (𝓝 (Qstar.coeff j)) := fun j ↦ by
    rw [hQstar_coeff]; split_ifs with hj
    · exact hc j
    · exact tendsto_const_nhds.congr fun m ↦ (Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hdeg m) (by omega))).symm
  have hcoeff_bd : ∀ j m : ℕ, m ≥ M →
      ‖(Q m).coeff j - Qstar.coeff j‖ ≤ (C₁ / (1 - θ₁)) * θ₁ ^ m := fun j m hm ↦ by
    have hfin : ∀ N : ℕ, m ≤ N → ‖(Q N).coeff j - (Q m).coeff j‖ ≤ (C₁ / (1 - θ₁)) * θ₁ ^ m := by
      intro N hNm
      have htri : ‖(Q N).coeff j - (Q m).coeff j‖ ≤
          ∑ t ∈ Finset.Ico m N, ‖(Q (t + 1)).coeff j - (Q t).coeff j‖ := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hNm
        induction u with
        | zero => simp
        | succ u ih =>
          have hIco : Finset.Ico m (m + (u + 1)) = insert (m + u) (Finset.Ico m (m + u)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp)]
          calc ‖(Q (m + (u + 1))).coeff j - (Q m).coeff j‖
              = ‖((Q (m + u + 1)).coeff j - (Q (m + u)).coeff j) +
                  ((Q (m + u)).coeff j - (Q m).coeff j)‖ := by ring_nf
            _ ≤ ‖(Q (m + u + 1)).coeff j - (Q (m + u)).coeff j‖ +
                  ‖(Q (m + u)).coeff j - (Q m).coeff j‖ := norm_add_le _ _
            _ ≤ _ := add_le_add le_rfl (ih (by omega))
      calc ‖(Q N).coeff j - (Q m).coeff j‖ ≤ ∑ t ∈ Finset.Ico m N, C₁ * θ₁ ^ t :=
            htri.trans (Finset.sum_le_sum fun t ht ↦ by
              have hdt := hcoeff_step j t (hm.trans (Finset.mem_Ico.mp ht).1)
              rwa [Complex.dist_eq, norm_sub_rev] at hdt)
        _ = C₁ * ∑ t ∈ Finset.Ico m N, θ₁ ^ t := (Finset.mul_sum _ _ _).symm
        _ ≤ C₁ * (θ₁ ^ m / (1 - θ₁)) :=
          mul_le_mul_of_nonneg_left (geom_Ico_sum_le hθ₁0 hθ₁1 m N) hC₁
        _ = (C₁ / (1 - θ₁)) * θ₁ ^ m := by ring
    rw [norm_sub_rev]
    exact le_of_tendsto (((hQstar_lim j).sub_const _).norm) (eventually_atTop.mpr ⟨m, hfin⟩)
  refine ⟨Qstar, hQstar_deg, hQstar_lim, (k + 1 : ℕ) * (C₁ / (1 - θ₁)),
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hC₁ (sub_nonneg.mpr hθ₁1.le)), fun m hm ↦ ?_⟩
  have hsupp : (Q m - Qstar).support ⊆ Finset.range (k + 1) := fun j hj ↦ by
    rw [Finset.mem_range]; by_contra! hk
    exact (Polynomial.mem_support_iff.mp hj) (by
      rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hdeg m) (by omega)), Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt hQstar_deg (by omega)), sub_zero])
  calc (Q m - Qstar).l1Norm
      = ∑ j ∈ Finset.range (k + 1), ‖(Q m).coeff j - Qstar.coeff j‖ := by
          rw [Polynomial.l1Norm_eq_sum_of_support_subset _ hsupp]
          simp only [Polynomial.coeff_sub]
    _ ≤ ∑ _j ∈ Finset.range (k + 1), (C₁ / (1 - θ₁)) * θ₁ ^ m :=
          Finset.sum_le_sum fun j _ ↦ hcoeff_bd j m hm
    _ = (k + 1 : ℕ) * (C₁ / (1 - θ₁)) * θ₁ ^ m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

private lemma hk_eventually_ge_of_min_le
    {g h : ℂ⟦X⟧} {q k : ℕ} (hk1 : 1 ≤ k) {lam : Fin q → ℂ}
    (hlam_anti : ∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖)
    (hlam_gt1 : ∀ i : Fin q, 1 < ‖lam i‖) {A B : ℂ[X]}
    (hB : B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X))
    (hBh_eq : (B : ℂ⟦X⟧) * h = (B : ℂ⟦X⟧) * g - (A : ℂ⟦X⟧))
    (hBh_rad : ((B : ℂ⟦X⟧) * h).radius = 1)
    {η₀ : ℝ} (hη₀0 : 0 < η₀) (hη₀1 : η₀ < 1)
    (hk_inf : ∀ η : ℝ, 0 < η → η < 1 → ∀ M : ℕ, ∃ m ≥ M,
      (η * ∏ i : Fin q, ‖lam i‖) ^ m ≤ ‖(padeAMatrix (fun j ↦ g.coeff j) m k).det‖)
    (hmin : ∀ᶠ m in atTop, min ‖(padeAMatrix (fun j ↦ g.coeff j) m k).det‖
        ‖(padeAMatrix (fun j ↦ g.coeff j) m (k + 1)).det‖ ≤ (η₀ * ∏ i : Fin q, ‖lam i‖) ^ m) :
    ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ m in atTop,
      (η * ∏ i : Fin q, ‖lam i‖) ^ m ≤ ‖(padeAMatrix (fun j ↦ g.coeff j) m k).det‖ := by
  let a : ℕ → ℂ := fun j ↦ g.coeff j; let Pi_q : ℝ := ∏ i : Fin q, ‖lam i‖
  have hPi_pos : 0 < Pi_q := Finset.prod_pos fun i _ ↦ zero_lt_one.trans (hlam_gt1 i)
  let d : ℕ → ℝ := fun m ↦ ‖(padeAMatrix a m k).det‖ / Pi_q ^ m
  have hd_nn : ∀ m, 0 ≤ d m := fun m ↦ div_nonneg (norm_nonneg _) (pow_nonneg hPi_pos.le m)
  have htend_pow : Tendsto (fun x : ℝ ↦ (1 + x) ^ (k - 1)) (𝓝 0) (𝓝 1) := by
    simpa using (by fun_prop : Continuous fun x : ℝ ↦ (1 + x) ^ (k - 1)).tendsto 0
  obtain ⟨δ₀, hδ₀, hδ₀_lt⟩ := Metric.tendsto_nhds_nhds.mp htend_pow
    (η₀⁻¹ - 1) (sub_pos.mpr ((one_lt_inv₀ hη₀0).mpr hη₀1))
  let ε₀ : ℝ := δ₀ / 2
  have hε₀ : 0 < ε₀ := half_pos hδ₀
  have hε₀_lt : (1 + ε₀) ^ (k - 1) < η₀⁻¹ := by
    have hd := hδ₀_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hε₀]; exact half_lt_self hδ₀)
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
  let θ : ℝ := (1 + ε₀) ^ (k - 1) * η₀
  have hθ0 : 0 < θ := mul_pos (pow_pos (by linarith) _) hη₀0
  have hθ1 : θ < 1 := (mul_lt_mul_of_pos_right hε₀_lt hη₀0).trans_eq (inv_mul_cancel₀ hη₀0.ne')
  obtain ⟨C_prev, hC_prev_nn, hC_prev_bd⟩ :=
    pole_clearing_det_le hlam_anti hlam_gt1 hB hBh_eq hBh_rad.ge (k - 1) hε₀
  obtain ⟨M₁, hM₁_bd⟩ := eventually_atTop.mp hmin
  have h_upper : ∀ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, d m ≤ C * (1 + δ) ^ m := fun δ hδ ↦ by
    have htend_k : Tendsto (fun x : ℝ ↦ (1 + x) ^ k) (𝓝 0) (𝓝 1) := by
      simpa using (by fun_prop : Continuous fun x : ℝ ↦ (1 + x) ^ k).tendsto 0
    obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.tendsto_nhds_nhds.mp htend_k δ hδ
    let ε₁ : ℝ := δ₁ / 2; have hε₁ : 0 < ε₁ := half_pos hδ₁
    have hε₁_le : (1 + ε₁) ^ k ≤ 1 + δ := by
      have hd := hδ₁_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hε₁]; exact half_lt_self hδ₁)
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    obtain ⟨C_k, hC_k_nn, hC_k_bd⟩ :=
      pole_clearing_det_le hlam_anti hlam_gt1 hB hBh_eq hBh_rad.ge k hε₁
    refine ⟨C_k, hC_k_nn, fun m ↦ (div_le_iff₀ (pow_pos hPi_pos m)).mpr ?_⟩
    calc ‖(padeAMatrix a m k).det‖ ≤ C_k * ((1 + ε₁) ^ k * Pi_q) ^ m := hC_k_bd m
      _ = (C_k * ((1 + ε₁) ^ k) ^ m) * Pi_q ^ m := by rw [mul_pow]; ring
      _ ≤ (C_k * (1 + δ) ^ m) * Pi_q ^ m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hε₁_le m) hC_k_nn)
          (pow_nonneg hPi_pos.le m)
  have h_dj : ∀ m : ℕ, max M₁ 1 ≤ m → (θ ^ (1 / 16 : ℝ)) ^ (7 * m) ≤ d m →
      |d m ^ 2 - d (m - 1) * d (m + 1)| ≤ C_prev * θ ^ m := fun m hm hm_low ↦ by
    have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
    have hmM₁ : M₁ ≤ m := (le_max_left _ _).trans hm
    let α := θ ^ (1 / 16 : ℝ)
    have hα0 : 0 < α := Real.rpow_pos_of_pos hθ0 _
    have hα16 : α ^ 16 = θ := by
      dsimp [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]; norm_num
    have hθ_lt_α7 : θ < α ^ 7 := hα16 ▸ pow_lt_pow_right_of_lt_one₀ hα0
      (Real.rpow_lt_one hθ0.le hθ1 (by norm_num)) (by norm_num)
    have hk_gt_η₀ : (η₀ * Pi_q) ^ m < ‖(padeAMatrix a m k).det‖ := by
      have hpow_lt : η₀ ^ m < α ^ (7 * m) := by
        rw [pow_mul]
        exact pow_lt_pow_left₀ ((le_mul_of_one_le_left hη₀0.le (one_le_pow₀
          (by linarith))).trans_lt hθ_lt_α7) hη₀0.le (by omega)
      rw [mul_pow]; exact (lt_div_iff₀ (pow_pos hPi_pos m)).mp (hpow_lt.trans_le hm_low)
    have hk1_le : ‖(padeAMatrix a m (k + 1)).det‖ ≤ (η₀ * Pi_q) ^ m := by
      have hmin_m := hM₁_bd m hmM₁
      rcases le_total ‖(padeAMatrix a m k).det‖ ‖(padeAMatrix a m (k + 1)).det‖ with hle | hle
      · rw [min_eq_left hle] at hmin_m; linarith
      · rwa [min_eq_right hle] at hmin_m
    have hdj_eq : (padeAMatrix a m (k - 1)).det * (padeAMatrix a m (k + 1)).det =
        (padeAMatrix a m k).det ^ 2 -
          (padeAMatrix a (m - 1) k).det * (padeAMatrix a (m + 1) k).det := by
      have h0 := det_padeAMatrix_sq_sub a (m - 1) (k - 1)
      rwa [Nat.sub_add_cancel hm1, Nat.sub_add_cancel hk1,
        show m - 1 + 2 = m + 1 by omega, show k - 1 + 2 = k + 1 by omega] at h0
    have hPi_sq : (Pi_q ^ m) ^ 2 = Pi_q ^ (m - 1) * Pi_q ^ (m + 1) := by
      rw [← pow_add, show m - 1 + (m + 1) = 2 * m by omega, two_mul, pow_add, sq]
    rw [show d m ^ 2 - d (m - 1) * d (m + 1) = (‖(padeAMatrix a m k).det ^ 2‖ -
        ‖(padeAMatrix a (m - 1) k).det * (padeAMatrix a (m + 1) k).det‖) / (Pi_q ^ m) ^ 2 by
        dsimp [d]; rw [norm_pow, norm_mul, div_pow, div_mul_div_comm, ← hPi_sq, sub_div],
      abs_div, abs_of_pos (sq_pos_of_pos (pow_pos hPi_pos m)),
      div_le_iff₀ (sq_pos_of_pos (pow_pos hPi_pos m))]
    calc |‖(padeAMatrix a m k).det ^ 2‖ -
          ‖(padeAMatrix a (m - 1) k).det * (padeAMatrix a (m + 1) k).det‖|
        ≤ ‖(padeAMatrix a m k).det ^ 2 -
            (padeAMatrix a (m - 1) k).det * (padeAMatrix a (m + 1) k).det‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖(padeAMatrix a m (k - 1)).det‖ * ‖(padeAMatrix a m (k + 1)).det‖ := by
          rw [← hdj_eq, norm_mul]
      _ ≤ (C_prev * ((1 + ε₀) ^ (k - 1) * Pi_q) ^ m) * (η₀ * Pi_q) ^ m := mul_le_mul
          (hC_prev_bd m) hk1_le (norm_nonneg _)
            (mul_nonneg hC_prev_nn (pow_nonneg (by positivity) m))
      _ = (C_prev * θ ^ m) * (Pi_q ^ m) ^ 2 := by dsimp [θ]; rw [mul_pow, mul_pow]; ring
  have hd_inf : ∀ η : ℝ, 0 < η → η < 1 → ∀ M : ℕ, ∃ m ≥ M, η ^ m ≤ d m := fun η hη0 hη1 M ↦ by
    obtain ⟨m, hmM, hm_bd⟩ := hk_inf η hη0 hη1 M
    exact ⟨m, hmM, (le_div_iff₀ (pow_pos hPi_pos m)).mpr (mul_pow η Pi_q m ▸ hm_bd)⟩
  have hstab := ratio_stability_eventually_ge_of_desnanot hd_nn hθ0 hθ1 hC_prev_nn (max M₁ 1)
    h_upper h_dj hd_inf
  exact fun η hη0 hη1 ↦ (hstab η hη0 hη1).mono fun m hm ↦
    mul_pow η Pi_q m ▸ (le_div_iff₀ (pow_pos hPi_pos m)).mp hm

private lemma tendstoLocallyUniformlyOn_pade_split
    {g h : ℂ⟦X⟧} {k M₅ : ℕ} {A B Qstar : ℂ[X]} {P Q : ℕ → ℂ[X]}
    (hh_rad : 1 ≤ h.radius) (hBh_rad : ((B : ℂ⟦X⟧) * h).radius = 1)
    {C₂ θ₁ : ℝ} (hθ₁0 : 0 ≤ θ₁) (hθ₁1 : θ₁ < 1)
    (hQ_dist : ∀ m ≥ M₅, (Q m - Qstar).l1Norm ≤ C₂ * θ₁ ^ m)
    (hdeg_BPQA : ∀ m ≥ M₅, (B * P m - Q m * A).natDegree ≤ m + k)
    (hsplit_ser : ∀ m : ℕ, (Q m : ℂ⟦X⟧) * ((B : ℂ⟦X⟧) * h) =
      (B : ℂ⟦X⟧) * ((Q m : ℂ⟦X⟧) * g - (P m : ℂ⟦X⟧)) + ((B * P m - Q m * A : ℂ[X]) : ℂ⟦X⟧))
    (hvan_D : ∀ m ≥ M₅, ∀ j < m + k + 1,
      ((B : ℂ⟦X⟧) * ((Q m : ℂ⟦X⟧) * g - (P m : ℂ⟦X⟧))).coeff j = 0) :
    TendstoLocallyUniformlyOn (fun m z ↦ (B * P m - Q m * A).eval z)
      (fun z ↦ Qstar.eval z * B.eval z * h.evalSeries z) atTop (Metric.ball 0 1) := by
  let u : ℂ⟦X⟧ := (B : ℂ⟦X⟧) * h
  have hu_rad1 : ENNReal.ofReal 1 ≤ u.radius := ENNReal.ofReal_one ▸ hBh_rad.ge
  have hu_disc : u.OnOpenDisc 1 := onOpenDisc_of_ennreal_le_radius_lower zero_lt_one hu_rad1
  have hh_disc := onOpenDisc_of_ennreal_le_radius_lower zero_lt_one (ENNReal.ofReal_one ▸ hh_rad)
  have hB_disc : (B : ℂ⟦X⟧).OnOpenDisc 1 := onOpenDisc_coe B
  have hQ_lim_l1 : Tendsto (fun m ↦ (Q m - Qstar).l1Norm) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₁0 hθ₁1).const_mul C₂)
      (Eventually.of_forall fun _ ↦ Polynomial.l1Norm_nonneg _) (eventually_atTop.mpr ⟨M₅, hQ_dist⟩)
  let M_Q : ℝ := Qstar.l1Norm + 1
  have hev_Q_bd : ∀ᶠ m in atTop, (Q m).l1Norm ≤ M_Q := by
    filter_upwards [hQ_lim_l1.eventually (ge_mem_nhds zero_lt_one)] with m hm
    have htri : (Q m).l1Norm ≤ Qstar.l1Norm + (Q m - Qstar).l1Norm := by
      simpa using Polynomial.l1Norm_add_le Qstar (Q m - Qstar)
    linarith
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun z₀ hz₀ ↦ ?_
  have hz₀_lt1 : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
  let r : ℝ := (‖z₀‖ + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hz₀_r : z₀ ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, r] using (by linarith : ‖z₀‖ < (‖z₀‖ + 1) / 2)
  refine ⟨Metric.ball 0 r, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz₀_r), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε'' hε''
  let β : ℝ := (1 + r⁻¹) / 2
  have hβ1 : 1 < β := by have : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1; dsimp [β]; linarith
  have hβr : β * r < 1 := by
    have heq : β * r = (r + 1) / 2 := by dsimp [β]; field_simp [hr0.ne']
    linarith
  have hβr0 : 0 ≤ β * r := mul_nonneg (zero_le_one.trans hβ1.le) hr0.le
  obtain ⟨C_u', hC_u'_nn, hC_u'_bd⟩ := norm_coeff_le_of_radius_ge_one hBh_rad.ge hβ1
  let C_tail : ℝ := M_Q * C_u' * (1 - β * r)⁻¹
  let C_lin : ℝ := C_u' * (1 - β * r)⁻¹ + 1
  have hClin_pos : 0 < C_lin := by positivity
  have htend_tail : Tendsto (fun m ↦ C_tail * (β * r) ^ (m + k + 1)) atTop (𝓝 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβr0 hβr).comp
      (tendsto_add_atTop_nat (k + 1))).const_mul C_tail
    simpa [Function.comp_def, show ∀ m : ℕ, m + (k + 1) = m + k + 1 by intro; omega] using h0
  obtain ⟨N_a, hNa⟩ := (htend_tail.eventually (gt_mem_nhds (half_pos hε''))).exists_forall_of_atTop
  obtain ⟨N_b, hNb⟩ :=
    (hQ_lim_l1.eventually (gt_mem_nhds (div_pos (half_pos hε'') hClin_pos))).exists_forall_of_atTop
  obtain ⟨N_c, hNc⟩ := eventually_atTop.mp hev_Q_bd
  refine eventually_atTop.mpr ⟨max M₅ (max N_a (max N_b N_c)), fun m hm z hz ↦ ?_⟩
  have hmM₅ : M₅ ≤ m := (le_max_left _ _).trans hm
  have hmNa : N_a ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmNb : N_b ≤ m := by omega
  have hmNc : N_c ≤ m := by omega
  have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hz1 : ‖z‖ < 1 := hzr.trans hr1
  have hQmu_disc : ((Q m : ℂ[X]) * u).OnOpenDisc 1 := by
    refine onOpenDisc_of_ennreal_le_radius_lower zero_lt_one ?_
    refine le_trans ?_ (min_radius_le_radius_mul (Q m : ℂ⟦X⟧) u)
    rw [radius_coe, min_top_left]; exact hu_rad1
  have hu_eval : u.evalSeries z = B.eval z * h.evalSeries z := by
    simpa [evalSeries_coe] using evalSeries_mul_of_onOpenDisc hB_disc hh_disc hz1
  have hQmu_eval : ((Q m : ℂ⟦X⟧) * u).evalSeries z = (Q m).eval z * u.evalSeries z := by
    simpa [evalSeries_coe] using evalSeries_mul_of_onOpenDisc (onOpenDisc_coe (Q m)) hu_disc hz1
  have hBPQA_eq_sum : (B * P m - Q m * A).eval z =
      ∑ j ∈ Finset.range (m + k + 1), ((Q m : ℂ⟦X⟧) * u).coeff j * z ^ j := by
    have hpoly_sum : (B * P m - Q m * A).eval z =
        ∑ j ∈ Finset.range (m + k + 1), (B * P m - Q m * A).coeff j * z ^ j := by
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hdeg_BPQA m hmM₅)))
        fun j _ hj_not ↦ ?_
      rw [Finset.mem_range] at hj_not
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.not_lt.mp hj_not), zero_mul]
    rw [hpoly_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hsplit_ser m, map_add, hvan_D m hmM₅ j (Finset.mem_range.mp hj), zero_add,
        Polynomial.coeff_coe]
  have htail_bd : ‖(Q m).eval z * u.evalSeries z - (B * P m - Q m * A).eval z‖ ≤
      C_tail * (β * r) ^ (m + k + 1) := by
    rw [← hQmu_eval, hBPQA_eq_sum]
    exact norm_evalSeries_sub_partial_sum_le hQmu_disc
      (mul_nonneg (add_nonneg Qstar.l1Norm_nonneg zero_le_one) hC_u'_nn) (zero_le_one.trans hβ1.le)
      hr0.le hβr (fun j ↦ (norm_coeff_poly_mul_le_pow (Q m) hC_u'_nn hβ1.le hC_u'_bd j).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hNc m hmNc) hC_u'_nn)
          (pow_nonneg (zero_le_one.trans hβ1.le) j))) hzr.le hz1 (m + k + 1)
  have hu_norm_bd : ‖u.evalSeries z‖ ≤ C_lin := by
    have h0 := norm_evalSeries_sub_partial_sum_le hu_disc hC_u'_nn (zero_le_one.trans hβ1.le) hr0.le
      hβr hC_u'_bd hzr.le hz1 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at h0
    dsimp [C_lin]; linarith
  have hdiff_2 : ‖(Q m).eval z * u.evalSeries z - Qstar.eval z * B.eval z * h.evalSeries z‖ <
      ε'' / 2 := by
    rw [show Qstar.eval z * B.eval z * h.evalSeries z = Qstar.eval z * u.evalSeries z by
      rw [hu_eval]; ring, ← sub_mul, ← Polynomial.eval_sub, norm_mul]
    calc ‖(Q m - Qstar).eval z‖ * ‖u.evalSeries z‖
        ≤ (Q m - Qstar).l1Norm * C_lin := mul_le_mul (by
          simpa [max_eq_left hz1.le] using (Q m - Qstar).norm_eval_le_l1Norm_mul z) hu_norm_bd
          (norm_nonneg _) (Polynomial.l1Norm_nonneg _)
      _ < (ε'' / 2 / C_lin) * C_lin := mul_lt_mul_of_pos_right (hNb m hmNb) hClin_pos
      _ = ε'' / 2 := div_mul_cancel₀ _ hClin_pos.ne'
  rw [dist_comm, Complex.dist_eq]
  calc ‖(B * P m - Q m * A).eval z - Qstar.eval z * B.eval z * h.evalSeries z‖
      = ‖((Q m).eval z * u.evalSeries z - Qstar.eval z * B.eval z * h.evalSeries z) -
          ((Q m).eval z * u.evalSeries z - (B * P m - Q m * A).eval z)‖ := by ring_nf
    _ ≤ ‖(Q m).eval z * u.evalSeries z - Qstar.eval z * B.eval z * h.evalSeries z‖ +
          ‖(Q m).eval z * u.evalSeries z - (B * P m - Q m * A).eval z‖ := norm_sub_le _ _
    _ < ε'' / 2 + ε'' / 2 := add_lt_add hdiff_2 (htail_bd.trans_lt (hNa m hmNa))
    _ = ε'' := add_halves ε''

private lemma not_eventually_min_norm_det_le
    {g : ℂ⟦X⟧} (hg0 : g.coeff 0 ≠ 0) {n q k : ℕ} (hqk : q ≤ k) (hkn : k ≤ n)
    (hg_rad : 0 < g.radius)
    (hm_gt : ∀ R : ℝ, 1 < R →
      ¬ ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧
        (∃ r₀ > 0, r₀ ≤ R ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) R, (-min (MeromorphicOn.divisor
          (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ≤ n)
    {lam : Fin q → ℂ} (hlam_anti : ∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖)
    (hlam_gt1 : ∀ i : Fin q, 1 < ‖lam i‖) {A B : ℂ[X]}
    (hB : B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X))
    (hB_eval0 : B.eval 0 = 1)
    (hA_deg : (q = 0 ∧ A = 0) ∨ (1 ≤ q ∧ A.natDegree < q)) (hcop : IsCoprime A B)
    {h : ℂ⟦X⟧} (hh_rad : 1 ≤ h.radius)
    (hBh_eq : (B : ℂ⟦X⟧) * h = (B : ℂ⟦X⟧) * g - (A : ℂ⟦X⟧))
    (hBh_rad : ((B : ℂ⟦X⟧) * h).radius = 1)
    (hh_an : AnalyticOnNhd ℂ h.evalSeries (Metric.ball 0 1))
    (hk_inf : ∀ η : ℝ, 0 < η → η < 1 → ∀ M : ℕ, ∃ m ≥ M,
      (η * ∏ i : Fin q, ‖lam i‖) ^ m ≤ ‖(padeAMatrix (fun j ↦ g.coeff j) m k).det‖) :
    ¬ ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ ∀ᶠ m in atTop,
      min ‖(padeAMatrix (fun j ↦ g.coeff j) m k).det‖
          ‖(padeAMatrix (fun j ↦ g.coeff j) m (k + 1)).det‖ ≤
        (η₀ * ∏ i : Fin q, ‖lam i‖) ^ m := by
  rintro ⟨η₀, hη₀0, hη₀1, hmin⟩
  let a : ℕ → ℂ := fun j ↦ g.coeff j; have ha_mk : mk a = g := PowerSeries.ext fun j ↦ coeff_mk j _
  let Pi_q : ℝ := ∏ i : Fin q, ‖lam i‖
  have hPi_pos : 0 < Pi_q := Finset.prod_pos fun i _ ↦ zero_lt_one.trans (hlam_gt1 i)
  have hB_ne : B ≠ 0 := fun h0 ↦ by simp [h0] at hB_eval0
  have hB_roots : ∀ z : ℂ, B.eval z = 0 → z ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [hB, Polynomial.eval_prod] at hz; obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hi
    have hnorm : ‖lam i‖ * ‖z‖ = 1 := by rw [← norm_mul, (sub_eq_zero.mp hi).symm, norm_one]
    have hz_lt : ‖z‖ < 1 :=
      (eq_inv_of_mul_eq_one_right hnorm).symm ▸ inv_lt_one_of_one_lt₀ (hlam_gt1 i)
    simpa [Metric.mem_ball, dist_zero_right] using hz_lt
  by_cases hk0 : k = 0
  · subst hk0; have hq0 : q = 0 := Nat.eq_zero_of_le_zero hqk; subst hq0
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hmin
    have hg_bd : ∀ m ≥ max M₀ 1, ‖g.coeff m‖ ≤ 1 * η₀ ^ m := fun m hm ↦ by
      have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
      have hdet0 : ‖(padeAMatrix a m 0).det‖ = 1 := by simp
      have hdet1 : ‖(padeAMatrix a m 1).det‖ = ‖g.coeff m‖ := by
        have hmat : padeAMatrix a m 1 = Matrix.of (fun _ _ : Fin 1 ↦ g.coeff m) := by
          ext i j; simp [padeAMatrix_apply, a]
        rw [hmat, Matrix.det_fin_one]; rfl
      have hle := hM₀ m ((le_max_left _ _).trans hm)
      rw [show ∏ i : Fin 0, ‖lam i‖ = 1 by simp, mul_one] at hle
      change min ‖(padeAMatrix a m 0).det‖ ‖(padeAMatrix a m 1).det‖ ≤ η₀ ^ m at hle
      rw [hdet0, hdet1] at hle
      have hpow_lt : η₀ ^ m < 1 := pow_lt_one₀ hη₀0.le hη₀1 (by omega)
      rcases le_total 1 ‖g.coeff m‖ with h1g | hg1
      · rw [min_eq_left h1g] at hle; linarith
      · rw [min_eq_right hg1] at hle; simpa using hle
    let R : ℝ := (1 + η₀⁻¹) / 2
    have h1R : 1 < R := by have : 1 < η₀⁻¹ := (one_lt_inv₀ hη₀0).mpr hη₀1; dsimp [R]; linarith
    have hR0 : 0 < R := zero_lt_one.trans h1R
    have hRη : R * η₀ < 1 := by
      have heq : R * η₀ = (η₀ + 1) / 2 := by dsimp [R]; field_simp [hη₀0.ne']
      linarith
    have hg_rad_R : ENNReal.ofReal R ≤ g.radius :=
      ofReal_le_radius_of_coeff_le_pow hη₀0.le hg_bd hR0 hRη
    have hg_an_R : AnalyticOnNhd ℂ g.evalSeries (Metric.ball 0 R) :=
      analyticOnNhd_evalSeries_of_le_radius hR0 hg_rad_R
    have hdiv_zero : ∀ z ∈ Metric.ball (0 : ℂ) R, (-min (MeromorphicOn.divisor
        (fun w ↦ g.evalSeries w / (1 : ℂ[X]).eval w) (Metric.ball 0 R) z) 0).toNat = 0 := by
      have hq_an : AnalyticOnNhd ℂ (fun w ↦ g.evalSeries w / (1 : ℂ[X]).eval w)
          (Metric.ball 0 R) := by simpa using hg_an_R
      intro z hz
      have hnn := hq_an.meromorphicOn.divisor_apply hz ▸
        WithTop.untop₀_nonneg.mpr (hq_an z hz).meromorphicOrderAt_nonneg
      omega
    exact hm_gt R h1R ⟨(1 : ℂ[X]), one_ne_zero, g.evalSeries, hg_an_R,
      ⟨R, hR0, le_rfl, hg_rad_R, fun _ _ ↦ by simp⟩,
      by rw [finsum_mem_congr rfl hdiv_zero]; simp⟩
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hk_ev_inf := hk_eventually_ge_of_min_le hk1 hlam_anti hlam_gt1 hB hBh_eq hBh_rad
      hη₀0 hη₀1 hk_inf hmin
    let η : ℝ := (max (Real.sqrt η₀) (1 / 2) + 1) / 2
    have hsqrt_lt1 : Real.sqrt η₀ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    have hη_bds : max (Real.sqrt η₀) (1 / 2) < η ∧ η < 1 := by
      dsimp [η]; constructor <;> linarith [max_lt hsqrt_lt1 (by norm_num : (1 : ℝ) / 2 < 1)]
    have hη_gt_max := hη_bds.1; have hη_lt1 := hη_bds.2
    have hη_pos : 0 < η := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hη_gt_max.le)
    have hη0_lt_ηsq : η₀ < η ^ 2 := by
      have hpow := sq_lt_sq' (by linarith [Real.sqrt_nonneg η₀])
        ((le_max_left _ _).trans_lt hη_gt_max)
      rwa [Real.sq_sqrt hη₀0.le] at hpow
    have hη0_lt_η : η₀ < η := hη0_lt_ηsq.trans (by nlinarith)
    have htend_k : Tendsto (fun x : ℝ ↦ (1 + x) ^ k) (𝓝 0) (𝓝 1) := by
      simpa using (by fun_prop : Continuous fun x : ℝ ↦ (1 + x) ^ k).tendsto 0
    obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := Metric.tendsto_nhds_nhds.mp htend_k
      ((η ^ 2 / η₀) - 1) (sub_pos.mpr ((one_lt_div hη₀0).mpr hη0_lt_ηsq))
    let ε : ℝ := δ₂ / 2; have hε : 0 < ε := half_pos hδ₂
    have hε_lt : (1 + ε) ^ k < η ^ 2 / η₀ := by
      have hd := hδ₂_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact half_lt_self hδ₂)
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    let θ₁ : ℝ := η₀ * (1 + ε) ^ (k - 1) / η ^ 2; let θ₂ : ℝ := θ₁ * (1 + ε)
    have hθ₁0 : 0 < θ₁ := by dsimp [θ₁]; positivity
    have hθ₂_eq : θ₂ = η₀ * (1 + ε) ^ k / η ^ 2 := by
      dsimp [θ₂, θ₁]; rw [div_mul_eq_mul_div, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
    have hθ₂1 : θ₂ < 1 := by
      rw [hθ₂_eq, div_lt_one (sq_pos_of_pos hη_pos)]; exact (lt_div_iff₀' hη₀0).mp hε_lt
    have hθ₁1 : θ₁ < 1 := (le_mul_of_one_le_right hθ₁0.le (by linarith)).trans_lt hθ₂1
    obtain ⟨C_num, hC_num_nn, hC_num_bd⟩ :=
      pole_clearing_l1Norm_le hlam_anti hlam_gt1 hB hBh_eq hBh_rad.ge (k - 1) hε
    obtain ⟨M_ev, hM_ev⟩ := eventually_atTop.mp (hk_ev_inf η hη_pos hη_lt1)
    obtain ⟨M_min, hM_min⟩ := eventually_atTop.mp hmin
    let M₅ : ℕ := max (max M_ev M_min) (max q 1)
    have hdet_ge : ∀ m ≥ M₅, (η * Pi_q) ^ m ≤ ‖(padeAMatrix a m k).det‖ := fun m hm ↦
      hM_ev m ((le_max_left _ _).trans ((le_max_left _ _).trans hm))
    have hdet_ne : ∀ m ≥ M₅, (padeAMatrix a m k).det ≠ 0 := fun m hm h0 ↦ by
      have h1 := hdet_ge m hm; rw [h0, norm_zero] at h1
      linarith [pow_pos (mul_pos hη_pos hPi_pos) m]
    have hdet_k1_le : ∀ m ≥ M₅, ‖(padeAMatrix a m (k + 1)).det‖ ≤ (η₀ * Pi_q) ^ m := fun m hm ↦ by
      have hm1 : 1 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
      have hgt : (η₀ * Pi_q) ^ m < ‖(padeAMatrix a m k).det‖ := (pow_lt_pow_left₀
        (mul_lt_mul_of_pos_right hη0_lt_η hPi_pos) (by positivity)
          (by omega)).trans_le (hdet_ge m hm)
      have hmin_m := hM_min m ((le_max_right _ _).trans ((le_max_left _ _).trans hm))
      rcases le_total ‖(padeAMatrix a m k).det‖ ‖(padeAMatrix a m (k + 1)).det‖ with hle | hle
      · rw [min_eq_left hle] at hmin_m; linarith
      · rwa [min_eq_right hle] at hmin_m
    let Q : ℕ → ℂ[X] := fun m ↦ padeDenPoly a m k
    let P : ℕ → ℂ[X] := fun m ↦ padeNumPoly a m k
    let C₁ : ℝ := (η₀ / η) * C_num
    have hQ_step : ∀ m ≥ M₅, (Q (m + 1) - Q m).l1Norm ≤ C₁ * θ₁ ^ m := fun m hm ↦ by
      dsimp [Q]
      have hd0 : (padeAMatrix a m (k - 1 + 1)).det ≠ 0 := by
        rw [Nat.sub_add_cancel hk1]; exact hdet_ne m hm
      have hd1 : (padeAMatrix a (m + 1) (k - 1 + 1)).det ≠ 0 := by
        rw [Nat.sub_add_cancel hk1]; exact hdet_ne (m + 1) (by omega)
      have hsub := l1Norm_padeDenPoly_sub (a := a) (m := m) (k := k - 1) hd0 hd1
      rw [Nat.sub_add_cancel hk1, show k - 1 + 2 = k + 1 by omega] at hsub; rw [hsub]
      calc ‖(padeAMatrix a (m + 1) (k + 1)).det‖ * (padeDenNum a m (k - 1)).l1Norm /
            (‖(padeAMatrix a m k).det‖ * ‖(padeAMatrix a (m + 1) k).det‖)
          ≤ ((η₀ * Pi_q) ^ (m + 1) * (C_num * ((1 + ε) ^ (k - 1) * Pi_q) ^ m)) /
              ((η * Pi_q) ^ m * (η * Pi_q) ^ (m + 1)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (hdet_k1_le (m + 1) (by omega)) (hC_num_bd m)
                (Polynomial.l1Norm_nonneg _) (by positivity))
              (by positivity)
              (mul_le_mul (hdet_ge m hm) (hdet_ge (m + 1) (by omega)) (by positivity)
                (norm_nonneg _))
        _ = C₁ * θ₁ ^ m := by
            have h_alg (x : ℝ) (hx : x ≠ 0) :
                ((η₀ * Pi_q) ^ (m + 1) * (C_num * ((1 + ε) ^ (k - 1) * Pi_q) ^ m)) /
                  ((x * Pi_q) ^ m * (x * Pi_q) ^ (m + 1)) =
                  (η₀ / x * C_num) * (η₀ * (1 + ε) ^ (k - 1) / x ^ 2) ^ m := by
              rw [pow_succ (η₀ * Pi_q), pow_succ (x * Pi_q), mul_pow, mul_pow, mul_pow, div_pow]
              field_simp [hx, hPi_pos.ne']; ring
            exact h_alg η hη_pos.ne'
    obtain ⟨Qstar, hQstar_deg, hQstar_lim, C₂, hC₂, hQ_dist⟩ :=
      exists_poly_limit_of_l1Norm_sub_le (fun m ↦ natDegree_padeDenPoly_le a m k)
        (mul_nonneg (div_nonneg hη₀0.le hη_pos.le) hC_num_nn) hθ₁0.le hθ₁1 hQ_step
    have hQstar_eval0 : Qstar.eval 0 = 1 := by
      have htend1 : Tendsto (fun m ↦ (Q m).coeff 0) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₅, fun m hm ↦
          ((Polynomial.coeff_zero_eq_eval_zero _).trans
            (eval_zero_padeDenPoly (hdet_ne m hm))).symm⟩)
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact tendsto_nhds_unique (hQstar_lim 0) htend1
    let u : ℂ⟦X⟧ := (B : ℂ⟦X⟧) * h; let H : ℂ⟦X⟧ := (Qstar : ℂ⟦X⟧) * u
    obtain ⟨C_u, hC_u_nn, hC_u_bd⟩ :=
      norm_coeff_le_of_radius_ge_one hBh_rad.ge (by linarith : 1 < 1 + ε)
    have hB_deg : B.natDegree ≤ q := by
      rw [hB]; exact (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))).trans (by simp))
    have hdeg_BPQA : ∀ m ≥ M₅, (B * P m - Q m * A).natDegree ≤ m + k := fun m hm ↦ by
      have hmq : q ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
      have hPm : (P m).natDegree ≤ m := natDegree_padeNumPoly_le a m k
      have hQm : (Q m).natDegree ≤ k := natDegree_padeDenPoly_le a m k
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by omega)) ?_)
      rcases hA_deg with ⟨_, rfl⟩ | ⟨_, hA⟩
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by omega)
    have hsplit_ser : ∀ m : ℕ, (Q m : ℂ⟦X⟧) * u = (B : ℂ⟦X⟧) * ((Q m : ℂ⟦X⟧) * g - (P m : ℂ⟦X⟧)) +
        ((B * P m - Q m * A : ℂ[X]) : ℂ⟦X⟧) := fun m ↦ by
      dsimp [u]; rw [hBh_eq, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul]; ring
    have hvan_D : ∀ m ≥ M₅, ∀ j < m + k + 1,
        ((B : ℂ⟦X⟧) * ((Q m : ℂ⟦X⟧) * g - (P m : ℂ⟦X⟧))).coeff j = 0 := fun m hm j hj ↦ by
      have hbak := isBakerPadeApprox_padeNumPoly_padeDenPoly (hdet_ne m hm)
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have h0 := hbak.coeff_sub_eq_zero
        (show j - i < m + k + 1 by rw [Finset.mem_range] at hi; omega)
      rw [ha_mk] at h0; rw [h0, mul_zero]
    let ρ : ℝ := max (η₀ / η) θ₂
    have hρ0 : 0 < ρ := lt_of_lt_of_le (div_pos hη₀0 hη_pos) (le_max_left _ _)
    have hρ1 : ρ < 1 := max_lt ((div_lt_one hη_pos).mpr hη0_lt_η) hθ₂1
    have hH_coeff : ∀ m ≥ M₅, ‖H.coeff (m + k + 1)‖ ≤
        (C₂ * C_u * (1 + ε) ^ (k + 1) + η₀ * Pi_q) * ρ ^ m := fun m hm ↦ by
      have hH_split : H.coeff (m + k + 1) = (((Qstar - Q m : ℂ[X]) : ℂ⟦X⟧) * u).coeff (m + k + 1) +
          ((Q m : ℂ⟦X⟧) * u).coeff (m + k + 1) := by
        have hsum : (Qstar : ℂ⟦X⟧) * u = ((Qstar - Q m : ℂ[X]) : ℂ⟦X⟧) * u +
            (Q m : ℂ⟦X⟧) * u := by rw [Polynomial.coe_sub]; ring
        dsimp [H]; rw [hsum, map_add]
      have hterm1 : ‖(((Qstar - Q m : ℂ[X]) : ℂ⟦X⟧) * u).coeff (m + k + 1)‖ ≤
          (C₂ * C_u * (1 + ε) ^ (k + 1)) * θ₂ ^ m := by
        have h1 := norm_coeff_poly_mul_le_pow (Qstar - Q m) hC_u_nn (by linarith) hC_u_bd
          (m + k + 1)
        have hl1 : (Qstar - Q m).l1Norm ≤ C₂ * θ₁ ^ m := by
          rw [← Polynomial.l1Norm_neg, neg_sub]; exact hQ_dist m hm
        refine h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl1 hC_u_nn)
          (pow_nonneg (by linarith) _)).trans_eq ?_)
        rw [show θ₂ = θ₁ * (1 + ε) from rfl,
          show m + k + 1 = (k + 1) + m by omega, pow_add, mul_pow]; ring
      have hterm2 : ‖((Q m : ℂ⟦X⟧) * u).coeff (m + k + 1)‖ ≤ (η₀ * Pi_q) * (η₀ / η) ^ m := by
        have hpoly0 : ((B * P m - Q m * A : ℂ[X]) : ℂ⟦X⟧).coeff (m + k + 1) = 0 := by
          rw [Polynomial.coeff_coe]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (hdeg_BPQA m hm) (Nat.lt_succ_self _))
        have hbak := isBakerPadeApprox_padeNumPoly_padeDenPoly (hdet_ne m hm)
        have hBD_eq : ((B : ℂ⟦X⟧) * ((Q m : ℂ⟦X⟧) * g - (P m : ℂ⟦X⟧))).coeff (m + k + 1) =
            ((Q m : ℂ⟦X⟧) * g - (P m : ℂ⟦X⟧)).coeff (m + k + 1) := by
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have hsum_0 : ∑ j ∈ Finset.range (m + k + 2),
              ((B : ℂ⟦X⟧).coeff j) * ((Q m : ℂ⟦X⟧) * g - (P m : ℂ⟦X⟧)).coeff (m + k + 1 - j) =
              ((B : ℂ⟦X⟧).coeff 0) * ((Q m : ℂ⟦X⟧) * g - (P m : ℂ⟦X⟧)).coeff (m + k + 1) := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro j hj hj0
              have hz := hbak.coeff_sub_eq_zero
                (show m + k + 1 - j < m + k + 1 by rw [Finset.mem_range] at hj; omega)
              rw [ha_mk] at hz; rw [hz, mul_zero]
            · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hmem
          rw [hsum_0, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, hB_eval0, one_mul]
        have hP_0 : ((P m : ℂ⟦X⟧)).coeff (m + k + 1) = 0 := by
          rw [Polynomial.coeff_coe]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_padeNumPoly_le a m k) (by omega))
        have hQg_eq : ((Q m : ℂ⟦X⟧) * g).coeff (m + k + 1) =
            (padeAMatrix a m k).det⁻¹ * ((-1 : ℂ) ^ k * (padeAMatrix a (m + 1) (k + 1)).det) := by
          dsimp [Q]
          rw [padeDenPoly_eq_inv_det_smul_padeDenNum (hdet_ne m hm), Polynomial.coe_smul,
            smul_mul_assoc, map_smul, smul_eq_mul, ← ha_mk, coeff_mul_padeDenNum_eq_det]
        rw [hsplit_ser m, map_add, hpoly0, add_zero, hBD_eq, map_sub, hP_0, sub_zero, hQg_eq]
        simp only [inv_mul_eq_div, Complex.norm_div, Complex.norm_mul, norm_pow, norm_neg,
          norm_one, one_pow, one_mul]
        calc ‖(padeAMatrix a (m + 1) (k + 1)).det‖ / ‖(padeAMatrix a m k).det‖
            ≤ (η₀ * Pi_q) ^ (m + 1) / (η * Pi_q) ^ m := div_le_div₀ (by positivity)
              (hdet_k1_le (m + 1) (by omega)) (pow_pos (mul_pos hη_pos hPi_pos) m) (hdet_ge m hm)
          _ = (η₀ * Pi_q) * (η₀ / η) ^ m := by
              generalize η = x at hη_pos ⊢
              rw [pow_succ (η₀ * Pi_q), mul_pow, mul_pow, div_pow]
              field_simp [hη_pos.ne', hPi_pos.ne']
      rw [hH_split]
      refine (norm_add_le _ _).trans ((add_le_add
        (hterm1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (mul_nonneg hθ₁0.le (by linarith)) (le_max_right _ _) m) (by positivity)))
        (hterm2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (div_nonneg hη₀0.le hη_pos.le) (le_max_left _ _) m) (by positivity)))).trans_eq (by ring))
    let C₃ : ℝ := (C₂ * C_u * (1 + ε) ^ (k + 1) + η₀ * Pi_q) / ρ ^ (k + 1)
    have hH_bd : ∀ j ≥ M₅ + k + 1, ‖H.coeff j‖ ≤ C₃ * ρ ^ j := fun j hj ↦ by
      obtain ⟨m, _⟩ := Nat.exists_eq_add_of_le hj; rw [show j = (m + M₅) + k + 1 by omega]
      exact (hH_coeff (m + M₅) (by omega)).trans_eq (by
        dsimp [C₃]; rw [show (m + M₅) + k + 1 = (m + M₅) + (k + 1) by omega,
          pow_add ρ (m + M₅) (k + 1), mul_left_comm _ (ρ ^ (m + M₅)),
          div_mul_cancel₀ _ (pow_pos hρ0 (k + 1)).ne', mul_comm (ρ ^ (m + M₅))])
    let R : ℝ := (1 + ρ⁻¹) / 2
    have h1R : 1 < R := by have : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1; dsimp [R]; linarith
    have hR0 : 0 < R := zero_lt_one.trans h1R
    have hRρ : R * ρ < 1 := by
      have heq : R * ρ = (ρ + 1) / 2 := by dsimp [R]; field_simp [hρ0.ne']
      linarith
    have hH_rad : ENNReal.ofReal R ≤ H.radius :=
      ofReal_le_radius_of_coeff_le_pow hρ0.le hH_bd hR0 hRρ
    have hconv := tendstoLocallyUniformlyOn_pade_split hh_rad hBh_rad hθ₁0.le hθ₁1 hQ_dist
      hdeg_BPQA hsplit_ser hvan_D
    have hQ_lim_l1 : Tendsto (fun m ↦ (Q m - Qstar).l1Norm) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₁0.le hθ₁1).const_mul C₂)
        (Eventually.of_forall fun _ ↦ Polynomial.l1Norm_nonneg _)
        (eventually_atTop.mpr ⟨M₅, hQ_dist⟩)
    obtain ⟨Q₀, hQ₀⟩ := dvd_of_tendstoLocallyUniformlyOn_poly_mul Metric.isOpen_ball hB_ne hcop
      hB_roots (F := fun z ↦ -(Qstar.eval z * B.eval z * h.evalSeries z)) (fun u hBu ↦ by
        have hpa (P : ℂ[X]) : AnalyticAt ℂ P.eval u :=
          (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P) u (Set.mem_univ _)
        have han : AnalyticAt ℂ (fun z ↦ -(Qstar.eval z * B.eval z * h.evalSeries z)) u :=
          (((hpa Qstar).mul (hpa B)).mul (hh_an u (hB_roots u hBu))).neg
        obtain ⟨B₁, hB₁⟩ := Polynomial.pow_rootMultiplicity_dvd B u
        refine ⟨han, (natCast_le_analyticOrderAt han).mpr
          ⟨fun z ↦ -(B₁.eval z * Qstar.eval z * h.evalSeries z),
            (((hpa B₁).mul (hpa Qstar)).mul (hh_an u (hB_roots u hBu))).neg,
            Eventually.of_forall fun z ↦ ?_⟩⟩
        conv_lhs => rw [hB₁]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]; ring)
      (R := fun m ↦ Q m * A - B * P m) (fun m ↦ ⟨P m, by ring⟩)
      (PaperLib.Polynomial.tendstoLocallyUniformlyOn_eval_ball_one_of_l1Norm_tendsto hQ_lim_l1)
      (by convert hconv.neg using 1; ext m z; simp [Polynomial.eval_sub, Q])
    have hH_eqOn : Set.EqOn H.evalSeries (fun z ↦ (B ^ 2).eval z * (Q₀.eval z * h.evalSeries z))
        (Metric.ball 0 1) := fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hh_disc :=
        onOpenDisc_of_ennreal_le_radius_lower zero_lt_one (ENNReal.ofReal_one ▸ hh_rad)
      have hu_disc :=
        onOpenDisc_of_ennreal_le_radius_lower zero_lt_one (ENNReal.ofReal_one ▸ hBh_rad.ge)
      dsimp [H]; rw [evalSeries_mul_of_onOpenDisc (onOpenDisc_coe Qstar) hu_disc hz1,
        evalSeries_coe, hQ₀, Polynomial.eval_mul, Polynomial.eval_pow,
        evalSeries_mul_of_onOpenDisc (onOpenDisc_coe B) hh_disc hz1, evalSeries_coe]; ring
    obtain ⟨hF_an, hF_eq⟩ := analyticOnNhd_toMeromorphicNFOn_div_of_eqOn Metric.isOpen_ball
      (Metric.ball_subset_ball h1R.le) (pow_ne_zero 2 hB_ne)
      (fun z hz ↦ hB_roots z (sq_eq_zero_iff.mp (by simpa [Polynomial.eval_pow] using hz)))
      (((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q₀).mono (Set.subset_univ _)).mul hh_an)
      (analyticOnNhd_evalSeries_of_le_radius hR0 hH_rad) hH_eqOn
    simp only [Polynomial.eval_pow] at hF_an hF_eq
    let F := toMeromorphicNFOn (fun z ↦ H.evalSeries z / B.eval z ^ 2) (Metric.ball 0 R)
    let H_g : ℂ → ℂ := fun z ↦ Q₀.eval z * A.eval z + B.eval z * F z
    have hHg_an : AnalyticOnNhd ℂ H_g (Metric.ball 0 R) :=
      (((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q₀).mono (Set.subset_univ _)).mul
        ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) A).mono (Set.subset_univ _))).add
        (((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) B).mono (Set.subset_univ _)).mul hF_an)
    obtain ⟨r_sm, hr_sm_pos, hr_sm_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
      (lt_min (ENNReal.ofReal_pos.mpr zero_lt_one) hg_rad)
    have hr_sm_pos' : 0 < (r_sm : ℝ) := NNReal.coe_pos.mpr (by simpa using hr_sm_pos)
    have hr_sm_lt1 : (r_sm : ℝ) < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
      (by simpa using hr_sm_lt.trans_le (min_le_left _ _))
    have hr_sm_rad : ENNReal.ofReal (r_sm : ℝ) ≤ g.radius :=
      ENNReal.ofReal_coe_nnreal ▸ (hr_sm_lt.trans_le (min_le_right _ _)).le
    have hg_disc_sm := onOpenDisc_of_ennreal_le_radius_lower hr_sm_pos' hr_sm_rad
    have hh_disc_sm := onOpenDisc_of_ennreal_le_radius_lower hr_sm_pos'
      ((ENNReal.ofReal_le_ofReal hr_sm_lt1.le).trans (ENNReal.ofReal_one ▸ hh_rad))
    have heq_Hg : ∀ z ∈ Metric.ball (0 : ℂ) (r_sm : ℝ),
        Qstar.eval z * g.evalSeries z = H_g z := fun z hz ↦ by
      have hz_norm : ‖z‖ < (r_sm : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hBg : (B : ℂ⟦X⟧) * g = (A : ℂ⟦X⟧) + (B : ℂ⟦X⟧) * h := by rw [hBh_eq]; ring
      have hBg_eval : B.eval z * g.evalSeries z = A.eval z + B.eval z * h.evalSeries z := by
        have h1 : ((B : ℂ⟦X⟧) * g).evalSeries z = B.eval z * g.evalSeries z := by
          simpa [evalSeries_coe] using
            evalSeries_mul_of_onOpenDisc (onOpenDisc_coe B) hg_disc_sm hz_norm
        have hBh_disc := onOpenDisc_of_ennreal_le_radius_lower hr_sm_pos'
          ((ENNReal.ofReal_le_ofReal hr_sm_lt1.le).trans (ENNReal.ofReal_one ▸ hBh_rad.ge))
        have h2 : ((A : ℂ⟦X⟧) + (B : ℂ⟦X⟧) * h).evalSeries z =
            A.eval z + B.eval z * h.evalSeries z := by
          rw [evalSeries_eq_evalAt, (onOpenDisc_coe A).evalAt_add hBh_disc hz_norm,
            ← evalSeries_eq_evalAt, evalSeries_coe, ← evalSeries_eq_evalAt,
            evalSeries_mul_of_onOpenDisc (onOpenDisc_coe B) hh_disc_sm hz_norm, evalSeries_coe]
        rw [← h1, hBg, h2]
      dsimp [H_g, F]; rw [hF_eq (Metric.ball_subset_ball hr_sm_lt1.le hz), hQ₀,
        Polynomial.eval_mul, mul_comm (B.eval z), mul_assoc, hBg_eval]; ring
    have hQstar_ne : Qstar ≠ 0 := fun h0 ↦ by simp [h0] at hQstar_eval0
    have hHg0 : H_g 0 ≠ 0 := by
      rw [← heq_Hg 0 (Metric.mem_ball_self hr_sm_pos'), hQstar_eval0, one_mul,
        evalSeries_at_zero, ← coeff_zero_eq_constantCoeff]; exact hg0
    exact hm_gt R h1R ⟨Qstar, hQstar_ne, H_g, hHg_an,
      ⟨(r_sm : ℝ), hr_sm_pos', hr_sm_lt1.le.trans h1R.le, hr_sm_rad, heq_Hg⟩,
      (poleOrderSum_le_natDegree_of_witness hR0 hQstar_ne hHg_an hHg0).trans
        (hQstar_deg.trans hkn)⟩

/-- **Simultaneous adjacent-column determinant lower bound**: for any meromorphic splitting
`g = A * B⁻¹ + h` of a series `g` with `g.coeff 0 ≠ 0`, `0 < g.radius`, and no `n`-pole
meromorphic witness on `Metric.ball 0 R` for any `R > 1` (where
`B = ∏ i : Fin q, (1 - lam i * X)` with `q ≤ n`, `1 < ‖lam i‖`, and `‖lam i‖` antitone), for
every `η ∈ (0, 1)` and `M : ℕ` there exists `m ≥ M` such that both `‖det A_m^{(n)}(g)‖` and
`‖det A_m^{(n+1)}(g)‖` are at least `(η * ∏ i, ‖lam i‖) ^ m`. -/
theorem exists_norm_det_padeAMatrix_pair_ge
    {g : ℂ⟦X⟧} (hg0 : g.coeff 0 ≠ 0) {n q : ℕ} (hqn : q ≤ n)
    (hg_rad : 0 < g.radius)
    (hm_gt : ∀ R : ℝ, 1 < R →
      ¬ ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧
        (∃ r₀ > 0, r₀ ≤ R ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) R, (-min (MeromorphicOn.divisor
          (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ≤ n)
    {lam : Fin q → ℂ} (hlam_anti : ∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖)
    (hlam_gt1 : ∀ i : Fin q, 1 < ‖lam i‖) {A B : ℂ[X]}
    (hB : B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X))
    (hB_eval0 : B.eval 0 = 1)
    (hA_deg : (q = 0 ∧ A = 0) ∨ (1 ≤ q ∧ A.natDegree < q)) (hcop : IsCoprime A B)
    {h : ℂ⟦X⟧} (hg_eq : g = (A : ℂ⟦X⟧) * (B : ℂ⟦X⟧)⁻¹ + h) (hh_rad : 1 ≤ h.radius)
    (hBh_eq : (B : ℂ⟦X⟧) * h = (B : ℂ⟦X⟧) * g - (A : ℂ⟦X⟧))
    (hBh_rad : ((B : ℂ⟦X⟧) * h).radius = 1)
    (hh_an : AnalyticOnNhd ℂ h.evalSeries (Metric.ball 0 1)) :
    ∀ η : ℝ, 0 < η → η < 1 → ∀ M : ℕ, ∃ m ≥ M,
      (η * ∏ i : Fin q, ‖lam i‖) ^ m ≤ ‖(padeAMatrix (fun j ↦ g.coeff j) m n).det‖ ∧
      (η * ∏ i : Fin q, ‖lam i‖) ^ m ≤ ‖(padeAMatrix (fun j ↦ g.coeff j) m (n + 1)).det‖ := by
  have hcol_inf : ∀ k : ℕ, q ≤ k → k ≤ n →
      ∀ η : ℝ, 0 < η → η < 1 → ∀ M : ℕ, ∃ m ≥ M,
        (η * ∏ i : Fin q, ‖lam i‖) ^ m ≤ ‖(padeAMatrix (fun j ↦ g.coeff j) m k).det‖ := by
    intro k hqk hkn; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hqk; subst hd
    induction d with
    | zero =>
      intro η hη0 hη1 M
      obtain ⟨c, hc0, M₀, hM₀⟩ := norm_det_padeAMatrix_q_lower hlam_anti hlam_gt1 hB hA_deg hcop
        hg_eq (fun ε hε ↦ norm_coeff_le_of_radius_ge_one hh_rad (by linarith))
      have hPi_pos : 0 < ∏ i : Fin q, ‖lam i‖ :=
        Finset.prod_pos fun i _ ↦ zero_lt_one.trans (hlam_gt1 i)
      obtain ⟨M₁, hM₁⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hη0.le hη1).eventually
        (ge_mem_nhds hc0)).exists_forall_of_atTop
      refine ⟨max M (max M₀ M₁), le_max_left _ _, ?_⟩
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (hM₁ _ ((le_max_right _ _).trans (le_max_right _ _)))
        (pow_nonneg hPi_pos.le _)).trans
        (by simpa using hM₀ _ ((le_max_left _ _).trans (le_max_right _ _)))
    | succ d ih =>
      have hnot := not_eventually_min_norm_det_le hg0 (k := q + d) (by omega) (by omega) hg_rad
        hm_gt hlam_anti hlam_gt1 hB hB_eval0 hA_deg hcop hh_rad hBh_eq hBh_rad hh_an
        (ih (by omega) (by omega))
      intro η hη0 hη1 M; by_contra! hno; apply hnot
      exact ⟨η, hη0, hη1, eventually_atTop.mpr ⟨M,
        fun m hm ↦ (min_le_right _ _).trans (hno m hm).le⟩⟩
  have hnot_n := not_eventually_min_norm_det_le hg0 hqn le_rfl hg_rad hm_gt hlam_anti hlam_gt1 hB
    hB_eval0 hA_deg hcop hh_rad hBh_eq hBh_rad hh_an (hcol_inf n hqn le_rfl)
  intro η hη0 hη1 M; by_contra! hno; apply hnot_n
  refine ⟨η, hη0, hη1, eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩⟩
  by_cases hm_n : (η * ∏ i : Fin q, ‖lam i‖) ^ m ≤ ‖(padeAMatrix (fun j ↦ g.coeff j) m n).det‖
  · exact (min_le_right _ _).trans (hno m hm hm_n).le
  · exact (min_le_left _ _).trans (not_le.mp hm_n).le

/-- **Strict-monotone sequence version of `exists_norm_det_padeAMatrix_pair_ge`**: produces a
strictly increasing sequence `m : ℕ → ℕ` with `q + n + 1 ≤ m l` along which both
`‖det A_{m l}^{(n)}(g)‖` and `‖det A_{m l}^{(n+1)}(g)‖` are at least
`((1 - 1 / (l + 2)) * ∏ i, ‖lam i‖) ^ (m l)`. -/
theorem exists_strictMono_norm_det_padeAMatrix_pair_ge
    {g : ℂ⟦X⟧} (hg0 : g.coeff 0 ≠ 0) {n q : ℕ} (hqn : q ≤ n)
    (hg_rad : 0 < g.radius)
    (hm_gt : ∀ R : ℝ, 1 < R →
      ¬ ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧
        (∃ r₀ > 0, r₀ ≤ R ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) R, (-min (MeromorphicOn.divisor
          (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ≤ n)
    {lam : Fin q → ℂ} (hlam_anti : ∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖)
    (hlam_gt1 : ∀ i : Fin q, 1 < ‖lam i‖) {A B : ℂ[X]}
    (hB : B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X))
    (hB_eval0 : B.eval 0 = 1)
    (hA_deg : (q = 0 ∧ A = 0) ∨ (1 ≤ q ∧ A.natDegree < q)) (hcop : IsCoprime A B)
    {h : ℂ⟦X⟧} (hg_eq : g = (A : ℂ⟦X⟧) * (B : ℂ⟦X⟧)⁻¹ + h) (hh_rad : 1 ≤ h.radius)
    (hBh_eq : (B : ℂ⟦X⟧) * h = (B : ℂ⟦X⟧) * g - (A : ℂ⟦X⟧))
    (hBh_rad : ((B : ℂ⟦X⟧) * h).radius = 1)
    (hh_an : AnalyticOnNhd ℂ h.evalSeries (Metric.ball 0 1)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ l, q + n + 1 ≤ m l) ∧
      ∀ l : ℕ,
        ((((1 : ℝ) - 1 / ((l : ℝ) + 2)) * ∏ i : Fin q, ‖lam i‖) ^ m l ≤
          ‖(padeAMatrix (fun j ↦ g.coeff j) (m l) n).det‖) ∧
        ((((1 : ℝ) - 1 / ((l : ℝ) + 2)) * ∏ i : Fin q, ‖lam i‖) ^ m l ≤
          ‖(padeAMatrix (fun j ↦ g.coeff j) (m l) (n + 1)).det‖) := by
  have hex := exists_norm_det_padeAMatrix_pair_ge hg0 hqn hg_rad hm_gt hlam_anti hlam_gt1 hB
    hB_eval0 hA_deg hcop hg_eq hh_rad hBh_eq hBh_rad hh_an
  have hη_bds (l : ℕ) : 0 < (1 : ℝ) - 1 / ((l : ℝ) + 2) ∧ (1 : ℝ) - 1 / ((l : ℝ) + 2) < 1 :=
    ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (by linarith [show (0 : ℝ) ≤ l by positivity])), sub_lt_self _ (by positivity)⟩
  let step (l M : ℕ) : ℕ :=
    Classical.choose (hex ((1 : ℝ) - 1 / ((l : ℝ) + 2)) (hη_bds l).1 (hη_bds l).2 M)
  have hstep (l M : ℕ) :=
    Classical.choose_spec (hex ((1 : ℝ) - 1 / ((l : ℝ) + 2)) (hη_bds l).1 (hη_bds l).2 M)
  let m : ℕ → ℕ := fun l ↦ Nat.rec (step 0 (q + n + 1))
    (fun l' prev ↦ step (l' + 1) (max (q + n + 1) (prev + 1))) l
  refine ⟨m, strictMono_nat_of_lt_succ (fun l ↦ lt_of_lt_of_le (Nat.lt_succ_of_le le_rfl)
      ((le_max_right (q + n + 1) (m l + 1)).trans (hstep (l + 1) _).1)),
    (fun | 0 => (hstep 0 (q + n + 1)).1
         | l' + 1 => (le_max_left _ _).trans (hstep (l' + 1) _).1),
    fun | 0 => (hstep 0 (q + n + 1)).2 | l' + 1 => (hstep (l' + 1) _).2⟩

end PaperLib.PowerSeries
