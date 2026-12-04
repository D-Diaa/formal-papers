/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolydiscDirichletSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Explicit Product-Form Reproducing Kernels on Polydisc Dirichlet Spaces

This module proves the factorized product formula for the reproducing kernel
`Complex.PolydiscDirichletSpace.reproducingKernel α w z` on `unitPolydisc n`, together with its
classical specializations at $\alpha = 0$ (Szegő kernel), $\alpha = -1$ (Bergman kernel), and
$\alpha = 1$ (logarithmic unweighted Dirichlet kernel).

## Main declarations

* `Complex.PolydiscDirichletSpace.reproducingKernel_eq_prod_tsum`
* `Complex.PolydiscDirichletSpace.reproducingKernel_zero_eq_szego`
* `Complex.PolydiscDirichletSpace.reproducingKernel_neg_one_eq_bergman`
* `Complex.PolydiscDirichletSpace.reproducingKernel_one_eq_log`
-/

public section

noncomputable section

open Filter Topology

namespace Complex.PolydiscDirichletSpace

open Complex

private lemma norm_mul_star_lt_one_of_mem {n : ℕ} {z w : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) (hw : w ∈ unitPolydisc n) (i : Fin n) :
    ‖z i * star (w i)‖ < 1 := by
  rw [norm_mul, norm_star]
  calc ‖z i‖ * ‖w i‖ ≤ ‖z i‖ * 1 :=
        mul_le_mul_of_nonneg_left (mem_unitPolydisc_iff.mp hw i).le (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact mem_unitPolydisc_iff.mp hz i

/-- Factorized product formula for the reproducing kernel `reproducingKernel α w z`
on `unitPolydisc n`. -/
theorem reproducingKernel_eq_prod_tsum {n : ℕ} (α : Fin n → ℝ) {z w : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) (hw : w ∈ unitPolydisc n) :
    reproducingKernel α w z =
      ∏ i : Fin n, ∑' m : ℕ, (z i * star (w i)) ^ m / ((((m : ℝ) + 1) ^ (α i) : ℝ) : ℂ) := by
  rw [reproducingKernel_apply_of_mem α hz hw]
  have hsumm : ∀ i : Fin n,
      Summable fun m : ℕ ↦ ‖(z i * star (w i)) ^ m / ((((m : ℝ) + 1) ^ (α i) : ℝ) : ℂ)‖ :=
    fun i ↦ by
      let q : ℝ := ‖z i * star (w i)‖
      have hq0 : 0 ≤ q := norm_nonneg _
      have hq1 : q < 1 := norm_mul_star_lt_one_of_mem hz hw i
      let ρ : ℝ := (q + 1) / 2
      have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
      have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
      let r : ℝ := q / ρ
      have hr0 : 0 ≤ r := div_nonneg hq0 hρ0.le
      have hr1 : r < 1 := (div_lt_one hρ0).mpr (by dsimp [ρ]; linarith)
      have hlim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-α i) * r ^ m) atTop (𝓝 0) := by
        rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
        · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun m hm ↦ ?_
          have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
          rw [← hr_eq, zero_pow hm0, mul_zero]
        · have hneg_log : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr_pos hr1)
          have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-α i) *
              Real.exp (-(-Real.log r) * ((m : ℝ) + 1))) atTop (𝓝 0) :=
            (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-α i) (-Real.log r)
              hneg_log).comp (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
          have h1_scaled : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) ^ (-α i) *
              Real.exp (-(-Real.log r) * ((m : ℝ) + 1))) * r⁻¹) atTop (𝓝 0) := by
            simpa only [zero_mul] using h1.mul_const r⁻¹
          refine h1_scaled.congr' ?_
          filter_upwards with m
          have hpow : Real.exp (-(-Real.log r) * ((m : ℝ) + 1)) = r ^ (m + 1) := by
            rw [neg_neg, show Real.log r * ((m : ℝ) + 1) = (m : ℝ) * Real.log r + Real.log r by
              ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log hr_pos, pow_succ]
          rw [hpow, pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one]
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
      let f_b : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ (-α i) * r ^ m
      let B : ℝ := max 1 ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one f_b)
      have hB : ∀ m : ℕ, ((m : ℝ) + 1) ^ (-α i) * r ^ m ≤ B := fun m ↦ by
        by_cases hm : m ≤ N
        · exact (Finset.le_sup' f_b (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans
            (le_max_right _ _)
        · have h1 := hN m (not_le.mp hm).le
          rw [Real.dist_eq, sub_zero, abs_lt] at h1
          exact h1.2.le.trans (le_max_left _ _)
      refine ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left B).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [norm_div, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        div_eq_mul_inv, ← Real.rpow_neg (by positivity), mul_comm]
      have hq_eq : q = r * ρ := by dsimp [r]; field_simp [hρ0.ne']
      change ((m : ℝ) + 1) ^ (-α i) * q ^ m ≤ B * ρ ^ m
      rw [hq_eq, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB m) (pow_nonneg hρ0.le _)
  have hprod := TauCeti.prod_tsum_of_summable_norm hsumm
  rw [hprod]
  refine tsum_congr fun k ↦ ?_
  rw [Finset.prod_div_distrib]
  congr 1
  simp [polydiscDirichletWeight_def]

private lemma reproducingKernel_coord_eq_prod {n : ℕ} (α : Fin n → ℝ) {z w : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) (hw : w ∈ unitPolydisc n) (g : ℂ → ℂ)
    (hg : ∀ i : Fin n,
      (∑' m : ℕ, (z i * star (w i)) ^ m / ((((m : ℝ) + 1) ^ (α i) : ℝ) : ℂ)) =
        g (z i * star (w i))) :
    reproducingKernel α w z = ∏ i : Fin n, g (z i * star (w i)) := by
  rw [reproducingKernel_eq_prod_tsum α hz hw]
  exact Finset.prod_congr rfl fun i _ ↦ hg i

/-- At parameter `α = 0` (`PolydiscHardy 2 n`), `reproducingKernel 0 w z` equals the
Szegő kernel `∏ i, (1 - z i * star (w i))⁻¹`. -/
theorem reproducingKernel_zero_eq_szego {n : ℕ} {z w : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) (hw : w ∈ unitPolydisc n) :
    reproducingKernel (0 : Fin n → ℝ) w z = ∏ i : Fin n, (1 - z i * star (w i))⁻¹ :=
  reproducingKernel_coord_eq_prod 0 hz hw (fun q ↦ (1 - q)⁻¹) fun i ↦ by
    simp only [Pi.zero_apply, Real.rpow_zero, Complex.ofReal_one, div_one]
    exact tsum_geometric_of_norm_lt_one (norm_mul_star_lt_one_of_mem hz hw i)

/-- At parameter `α = -1` (unweighted Bergman space), `reproducingKernel (-1) w z` equals the
Bergman kernel `∏ i, (1 - z i * star (w i))⁻¹ ^ 2`. -/
theorem reproducingKernel_neg_one_eq_bergman {n : ℕ} {z w : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) (hw : w ∈ unitPolydisc n) :
    reproducingKernel (-1 : Fin n → ℝ) w z = ∏ i : Fin n, (1 - z i * star (w i))⁻¹ ^ 2 :=
  reproducingKernel_coord_eq_prod (-1) hz hw (fun q ↦ (1 - q)⁻¹ ^ 2) fun i ↦ by
    have hnorm := norm_mul_star_lt_one_of_mem hz hw i
    have hterm : (fun m : ℕ ↦
        (z i * star (w i)) ^ m / ((((m : ℝ) + 1) ^ ((-1 : Fin n → ℝ) i) : ℝ) : ℂ)) =
        fun m : ℕ ↦ (((m + 1).choose 1 : ℕ) : ℂ) * (z i * star (w i)) ^ m := funext fun m ↦ by
      simp only [Pi.neg_apply, Pi.one_apply, Real.rpow_neg_one, Complex.ofReal_inv,
        div_inv_eq_mul, mul_comm, Nat.choose_one_right]
      push_cast; rfl
    rw [hterm, (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℂ) 1 hnorm).tsum_eq,
      one_div, ← inv_pow]

/-- At parameter `α = 1` (classical unweighted Dirichlet space), `reproducingKernel 1 w z` equals
`∏ i, if z i * star (w i) = 0 then 1
  else -Complex.log (1 - z i * star (w i)) / (z i * star (w i))`. -/
theorem reproducingKernel_one_eq_log {n : ℕ} {z w : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) (hw : w ∈ unitPolydisc n) :
    reproducingKernel (1 : Fin n → ℝ) w z =
      ∏ i : Fin n, if z i * star (w i) = 0 then 1
        else -Complex.log (1 - z i * star (w i)) / (z i * star (w i)) :=
  reproducingKernel_coord_eq_prod 1 hz hw
    (fun q ↦ if q = 0 then 1 else -Complex.log (1 - q) / q) fun i ↦ by
    have hnorm := norm_mul_star_lt_one_of_mem hz hw i
    set q : ℂ := z i * star (w i)
    have hterm : (fun m : ℕ ↦ q ^ m / ((((m : ℝ) + 1) ^ ((1 : Fin n → ℝ) i) : ℝ) : ℂ)) =
        fun m : ℕ ↦ q ^ m / ((m + 1 : ℕ) : ℂ) := funext fun m ↦ by
      simp [Real.rpow_one]
    rw [hterm]
    by_cases hq0 : q = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq0 h, hq0]
      have h0 : (∑' m : ℕ, (0 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) =
          (0 : ℂ) ^ 0 / ((0 + 1 : ℕ) : ℂ) +
            ∑' m : ℕ, (0 : ℂ) ^ (m + 1) / (((m + 1) + 1 : ℕ) : ℂ) := by
        refine Summable.tsum_eq_zero_add ?_
        exact (summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
          simp only [Finset.mem_singleton] at hm; simp [zero_pow hm])
      rw [h0]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq0]
      have hlog := (Complex.hasSum_taylorSeries_neg_log' hnorm).div_const q
      have heq_fn : (fun m : ℕ ↦ q ^ (m + 1) / ((m : ℂ) + 1) / q) =
          fun m : ℕ ↦ q ^ m / ((m + 1 : ℕ) : ℂ) := funext fun m ↦ by
        rw [pow_succ]; push_cast; field_simp [hq0]
      rw [heq_fn] at hlog
      exact hlog.tsum_eq

end Complex.PolydiscDirichletSpace
