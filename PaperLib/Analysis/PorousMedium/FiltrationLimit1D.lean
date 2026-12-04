/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PorousMedium.FiltrationCell1D
public import PaperLib.Analysis.PorousMedium.FiltrationDistributional1D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.PorousMedium.FiltrationGrid1D
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Distributional Limit of the Coupled Cell Density Scheme

Completes the Kolmogorov–Riesz diagonal compactness extraction, `Lp ℝ 1` Cauchy completeness
argument on `[0, T]`, and discrete summation-by-parts passage to the distributional limit
`IsDistributionalFiltrationSol1D Ψ u₀ u_bar T` for `uScheme`.

## Main declarations

- `PorousMedium.exists_distributional_sol_of_uScheme`: constructs a distributional solution
  `u_bar` of `u_t - (Ψ(u))_{xx} = 0` on `ℝ × (0, T]` whose spatial antiderivative agrees with
  the Barles–Souganidis scheme limit `vLim` on `ℝ × [0, T]`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Discrete Summation-by-Parts Convergence for Smooth Test Functions -/

section DiscretePDE

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
      have h1 : Continuous (f i) := hf i (Finset.mem_insert_self i s)
      have h2 : Continuous (fun t ↦ ∑ j ∈ s, f j t) :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simp_rw [Finset.sum_insert hi]
      exact h1.add h2

private lemma continuous_intervalIntegral_of_continuous {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ → ℝ} (hg : Continuous (fun q : ℝ × ℝ ↦ g q.1 q.2)) :
    Continuous (fun t : ℝ ↦ ∫ x in a..b, g x t) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc (t₀ - 1) (t₀ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ max C 0) ?_ ?_
    intervalIntegrable_const ?_
  · exact Eventually.of_forall fun t ↦
      (hg.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.restrict
  · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    refine Eventually.of_forall fun x hx ↦ ?_
    have hx' : x ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at hx; exact ⟨hx.1.le, hx.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht' : t ∈ Set.Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
    exact (hC (x, t) ⟨hx', ht'⟩).trans (le_max_left _ _)
  · exact Eventually.of_forall fun x _ ↦
      (hg.comp (continuous_const.prodMk continuous_id)).continuousAt

private lemma uScheme_integral_eq_G_piece (modΨ : ℝ → ℝ) {L Rφ : ℝ} (hL_pos : 0 < L)
    (v₀ : ℝ → ℝ) {φ_t φ_xx : ℝ → ℝ → ℝ}
    (hφt_cont : Continuous (fun q : ℝ × ℝ ↦ φ_t q.1 q.2))
    (hφxx_cont : Continuous (fun q : ℝ × ℝ ↦ φ_xx q.1 q.2))
    (hφ_sp_t : ∀ x t, Rφ < |x| → φ_t x t = 0)
    (hφ_sp_xx : ∀ x t, Rφ < |x| → φ_xx x t = 0)
    (N : ℕ) {B K_T : ℕ}
    (hB_ge : Rφ + 2 ≤ ((B : ℝ) - 1) * schemeDx N) :
    let dx := schemeDx N
    let dt := schemeDt L N
    let Gn : ℕ → ℝ → ℝ := fun n t ↦ ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
      (uGrid modΨ dt dx v₀ n k * (∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) +
        modΨ (uGrid modΨ dt dx v₀ n k) *
          ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t)
    ∀ t ∈ Set.Ico (0 : ℝ) ((K_T : ℝ) * dt),
      (∫ x : ℝ, (uScheme modΨ L v₀ N x t * φ_t x t +
        modΨ (uScheme modΨ L v₀ N x t) * φ_xx x t)) =
      ∑ n ∈ Finset.range K_T,
        Set.indicator (Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)) (Gn n) t := by
  intro dx dt Gn t ht
  have hdx : 0 < dx := schemeDx_pos N
  have hdt : 0 < dt := schemeDt_pos hL_pos N
  have hB_bd_hi : Rφ + 2 ≤ ((B : ℝ) + 1) * dx :=
    hB_ge.trans (mul_le_mul_of_nonneg_right (by linarith) hdx.le)
  set n := ⌊t / dt⌋₊
  have hn_lt : n < K_T := by
    have h1 : (n : ℝ) * dt ≤ t := (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht.1 hdt.le))
    have h2 : (n : ℝ) * dt < (K_T : ℝ) * dt := h1.trans_lt ht.2
    exact_mod_cast (lt_of_mul_lt_mul_right h2 hdt.le)
  have ht_mem : t ∈ Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) := by
    refine ⟨(le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht.1 hdt.le)), ?_⟩
    push_cast; exact (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t / dt))
  have hGp_val : (∑ m ∈ Finset.range K_T,
      Set.indicator (Set.Ico ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt)) (Gn m) t) = Gn n t := by
    rw [Finset.sum_eq_single n (fun m _ hm ↦ Set.indicator_of_notMem (fun hmem ↦ by
        have hm1 : ⌊t / dt⌋₊ = m := Nat.floor_eq_iff (div_nonneg (le_trans
          (mul_nonneg (Nat.cast_nonneg m) hdt.le) hmem.1) hdt.le) |>.mpr
          ⟨(le_div_iff₀ hdt).mpr hmem.1, (div_lt_iff₀ hdt).mpr (by push_cast at hmem; exact hmem.2)⟩
        exact hm hm1.symm) _)
      (fun habs ↦ (habs (Finset.mem_range.mpr hn_lt)).elim),
      Set.indicator_of_mem ht_mem]
  rw [hGp_val]
  have heq_fn : (fun x : ℝ ↦ uScheme modΨ L v₀ N x t * φ_t x t +
        modΨ (uScheme modΨ L v₀ N x t) * φ_xx x t) =
      fun x ↦ ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
        Set.indicator (Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx))
          (fun y ↦ uGrid modΨ dt dx v₀ n k * φ_t y t +
            modΨ (uGrid modΨ dt dx v₀ n k) * φ_xx y t) x := by
    ext x
    by_cases hxB : ⌊x / dx⌋ ∈ Finset.Icc (-(B : ℤ)) B
    · have hx_mem : x ∈ Set.Ico ((⌊x / dx⌋ : ℝ) * dx) (((⌊x / dx⌋ : ℝ) + 1) * dx) :=
        ⟨(le_div_iff₀ hdx).mp (Int.floor_le _), (div_lt_iff₀ hdx).mp (Int.lt_floor_add_one _)⟩
      rw [Finset.sum_eq_single ⌊x / dx⌋
          (fun k _ hne ↦ Set.indicator_of_notMem (fun h ↦ hne (by
            exact (Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hdx).mpr h.1,
              (div_lt_iff₀ hdx).mpr h.2⟩).symm)) _)
          (fun habs ↦ (habs hxB).elim),
        Set.indicator_of_mem hx_mem]
      simp only [uScheme_apply, stepCell1D_apply]
      rfl
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hxB
      have hR : Rφ < |x| := by
        rcases hxB with h1 | h2
        · have hx_lt : x < (-(B : ℝ) + 1) * dx := by
            have hfl := (div_lt_iff₀ hdx).mp (Int.lt_floor_add_one (x / dx))
            have hle : ((⌊x / dx⌋ : ℝ) + 1) * dx ≤ (-(B : ℝ) + 1) * dx :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast (by omega : ⌊x / dx⌋ + 1 ≤ -(B : ℤ) + 1)) hdx.le
            linarith
          have hneg : Rφ < -x := by linarith [hB_ge]
          exact hneg.trans_le (neg_le_abs x)
        · have hx_ge : ((B : ℝ) + 1) * dx ≤ x := by
            have hfl := (le_div_iff₀ hdx).mp (Int.floor_le (x / dx))
            have hle : ((B : ℝ) + 1) * dx ≤ (⌊x / dx⌋ : ℝ) * dx :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast (by omega : (B : ℤ) + 1 ≤ ⌊x / dx⌋)) hdx.le
            linarith
          exact (by linarith [hB_bd_hi] : Rφ < x).trans_le (le_abs_self x)
      rw [hφ_sp_t x t hR, hφ_sp_xx x t hR, mul_zero, mul_zero, add_zero]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (fun hx ↦ ?_) _
      have hfl_k : ⌊x / dx⌋ = k :=
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hdx).mpr hx.1, (div_lt_iff₀ hdx).mpr hx.2⟩
      rw [Finset.mem_Icc] at hk
      rcases hxB with h1 | h2 <;> omega
  have hint_cell : ∀ k : ℤ,
      Integrable (Set.indicator (Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx))
        (fun y ↦ uGrid modΨ dt dx v₀ n k * φ_t y t +
          modΨ (uGrid modΨ dt dx v₀ n k) * φ_xx y t)) := fun k ↦ by
    have hc : Continuous (fun y ↦ uGrid modΨ dt dx v₀ n k * φ_t y t +
        modΨ (uGrid modΨ dt dx v₀ n k) * φ_xx y t) :=
      (continuous_const.mul (hφt_cont.comp (continuous_id.prodMk continuous_const))).add
        (continuous_const.mul (hφxx_cont.comp (continuous_id.prodMk continuous_const)))
    exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator
      measurableSet_Ico
  rw [heq_fn, MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_cell k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ico,
    ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ico,
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (k : ℝ) * dx ≤ ((k : ℝ) + 1) * dx)]
  have hi1 : IntervalIntegrable (fun y ↦ φ_t y t) volume ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) :=
    (hφt_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y ↦ φ_xx y t) volume ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) :=
    (hφxx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma discrete_pde_approx_tendsto {modΨ u₀ : ℝ → ℝ} (hmod0 : modΨ 0 = 0)
    {L M R₀ T : ℝ} (hL : 1 ≤ L) (hT : 0 < T)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    (hu₀_cd : ContDiff ℝ ∞ u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ M)
    (hu₀_supp : ∀ x, R₀ ≤ |x| → u₀ x = 0) {φ : ℝ → ℝ → ℝ}
    (hφ : IsSmoothCompactInitTest1D φ T) :
    let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
    let uN : ℕ → ℝ → ℝ → ℝ := uScheme modΨ L v₀
    Tendsto (fun N ↦
        (∫ t in (0 : ℝ)..T, ∫ x : ℝ, (uN N x t * deriv (fun s ↦ φ x s) t +
          modΨ (uN N x t) * deriv (deriv (fun y ↦ φ y t)) x)) +
        ∫ x : ℝ, u₀ x * φ x 0)
      atTop (𝓝 0) := by
  intro v₀ uN
  rcases hφ with ⟨hφ_cd, ⟨Rφ, hRφ, hφ_sp⟩, ⟨δφ, hδφ, hφ_tm⟩⟩
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hM0 : 0 ≤ M := (hu₀_nn 0).trans (hu₀_le 0)
  have hu₀_int : Integrable u₀ := integrable_of_bounded_supp hu₀_cd.continuous hu₀_supp
  have hMtot_nn : 0 ≤ ∫ y, u₀ y := integral_nonneg hu₀_nn
  let φ_t : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ φ x s) t
  let φ_xx : ℝ → ℝ → ℝ := fun x t ↦ deriv (deriv (fun y ↦ φ y t)) x
  obtain ⟨hφt_cont, hφxx_cont⟩ := testFun_partials_cont hφ_cd
  have hφ_sp_t : ∀ x t, Rφ < |x| → φ_t x t = 0 := fun x t hx ↦ by
    have h0 : (fun s ↦ φ x s) = 0 := funext fun s ↦ hφ_sp x s hx.le
    simp [φ_t, h0]
  have hφ_sp_xx : ∀ x t, Rφ < |x| → φ_xx x t = 0 := fun x t hx ↦ by
    have h1 : deriv (fun y ↦ φ y t) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      have hy' : (fun z ↦ φ z t) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
        exact hφ_sp z t hz.le
      simpa [deriv_const] using hy'.deriv_eq
    simpa [φ_xx, deriv_const] using h1.deriv_eq
  have hφ_tm_t : ∀ x t, T - δφ < t → φ_t x t = 0 := fun x t ht ↦ by
    have hnhds : (fun s ↦ φ x s) =ᶠ[𝓝 t] 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; exact hφ_tm x s hs.le
    simpa [φ_t, deriv_const] using hnhds.deriv_eq
  have hφ_tm_xx : ∀ x t, T - δφ < t → φ_xx x t = 0 := fun x t ht ↦ by
    have h0 : (fun y ↦ φ y t) = 0 := funext fun y ↦ hφ_tm y t ht.le
    simp [φ_xx, h0]
  have hφ0_cd : ContDiff ℝ 1 (fun x ↦ φ x 0) :=
    (hφ_cd.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨C_φx, hC_φx⟩ :=
    (isCompact_Icc (a := -(Rφ + 4)) (b := Rφ + 4)).exists_bound_of_continuousOn
      (hφ0_cd.continuous_deriv (by norm_num)).continuousOn
  have hCφx0 : 0 ≤ C_φx := (abs_nonneg _).trans (by
    simpa [Real.norm_eq_abs] using hC_φx 0 ⟨by linarith, by linarith⟩)
  have hφ0_lip : ∀ x y, |x| ≤ Rφ + 3 → |y| ≤ Rφ + 3 → |φ x 0 - φ y 0| ≤ C_φx * |x - y| := by
    intro x y hx hy
    have hx4 : x ∈ Set.Icc (-(Rφ + 4)) (Rφ + 4) := abs_le.mp (by linarith)
    have hy4 : y ∈ Set.Icc (-(Rφ + 4)) (Rφ + 4) := abs_le.mp (by linarith)
    have hm := (convex_Icc (-(Rφ + 4)) (Rφ + 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hφ0_cd.differentiable one_ne_zero z).hasDerivAt.hasDerivWithinAt)
      (fun z hz ↦ hC_φx z hz) hy4 hx4
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
    exact hm
  let Kset : Set (ℝ × ℝ) := Set.Icc (-(Rφ + 3)) (Rφ + 3) ×ˢ Set.Icc 0 (T + 1)
  have hK_cpt : IsCompact Kset := isCompact_Icc.prod isCompact_Icc
  have hφt_uc := hK_cpt.uniformContinuousOn_of_continuous hφt_cont.continuousOn
  have hφxx_uc := hK_cpt.uniformContinuousOn_of_continuous hφxx_cont.continuousOn
  have hmod_bd : ∀ y, 0 ≤ y → y ≤ M → |modΨ y| ≤ L * M := fun y hy0 hyM ↦ by
    have h1 := hmod 0 y hy0
    have h2 : modΨ y - modΨ 0 ≤ L * (y - 0) := h1.2
    rw [hmod0, sub_zero, sub_zero] at h1 h2
    rw [abs_of_nonneg h1.1]
    exact h2.trans (mul_le_mul_of_nonneg_left hyM hL_pos.le)
  have hprop : ∀ N n k, 0 ≤ uGrid modΨ (schemeDt L N) (schemeDx N) v₀ n k ∧
      uGrid modΨ (schemeDt L N) (schemeDx N) v₀ n k ≤ M := fun N n k ↦ by
    have hz := uGrid_zero_bounds modΨ (schemeDt L N) (schemeDx_pos N) hu₀_int hu₀_nn hu₀_le
      hu₀_supp
    have hcfl : 2 * L * schemeDt L N ≤ (schemeDx N) ^ 2 := by
      rw [schemeDt_def]; field_simp [hL_pos.ne']; rfl
    exact (uGrid_prop_ind modΨ hmod0 (schemeDx_pos N) (schemeDt_pos hL_pos N).le hcfl hmod
      hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 n).1 k
  rw [Metric.tendsto_nhds]
  intro ε hε
  let A_const : ℝ := (T + 1) * (2 * Rφ + 8) * (M + L * M + 1) + C_φx * (∫ y, u₀ y) + 1
  have hA : 0 < A_const := by positivity
  let η : ℝ := ε / (2 * A_const)
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_t⟩ := Metric.uniformContinuousOn_iff.mp hφt_uc η hη
  obtain ⟨δ₂, hδ₂, hδ₂_xx⟩ := Metric.uniformContinuousOn_iff.mp hφxx_uc (η / 2) (half_pos hη)
  let δ : ℝ := min (1 / 2) (min (δφ / 2) (min (δ₁ / 3) (min (δ₂ / 3) η)))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hδφ)
    (lt_min (by positivity) (lt_min (by positivity) hη)))
  have hev_dx : ∀ᶠ N in atTop, schemeDx N < δ :=
    tendsto_schemeDx.eventually (Iio_mem_nhds hδ)
  filter_upwards [hev_dx] with N hdx_lt
  let dx := schemeDx N
  let dt := schemeDt L N
  have hdx : 0 < dx := schemeDx_pos N
  have hdt : 0 < dt := schemeDt_pos hL_pos N
  have hdx_half : dx ≤ 1 / 2 := hdx_lt.le.trans (min_le_left _ _)
  have hdt_le_dx : dt ≤ dx := by
    have h1 : dx ^ 2 ≤ dx := by nlinarith [hdx.le, hdx_half]
    calc dt = dx ^ 2 / (2 * L) := rfl
      _ ≤ dx ^ 2 / 2 := div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two (by linarith)
      _ ≤ dx ^ 2 := by linarith [sq_nonneg dx]
      _ ≤ dx := h1
  have hdt_lt : dt < δ := hdt_le_dx.trans_lt hdx_lt
  let K_T : ℕ := ⌊T / dt⌋₊ + 1
  let B : ℕ := ⌈(Rφ + 2) / dx⌉₊ + 2
  have hKT_gt : T < (K_T : ℝ) * dt := by
    have := (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (T / dt))
    dsimp only [K_T]; push_cast; exact this
  have hKT_le : (K_T : ℝ) * dt ≤ T + 1 := by
    have hfl : (⌊T / dt⌋₊ : ℝ) * dt ≤ T :=
      (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg hT.le hdt.le))
    have hdt1 : dt ≤ 1 := hdt_lt.le.trans ((min_le_left _ _).trans (by norm_num))
    dsimp only [K_T]; push_cast; linarith
  have hB_ge : Rφ + 2 ≤ ((B : ℝ) - 1) * dx := by
    have hceil : Rφ + 2 ≤ (⌈(Rφ + 2) / dx⌉₊ : ℝ) * dx := by
      calc Rφ + 2 = ((Rφ + 2) / dx) * dx := by field_simp [hdx.ne']
        _ ≤ (⌈(Rφ + 2) / dx⌉₊ : ℝ) * dx := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hdx.le
    have h1 : (⌈(Rφ + 2) / dx⌉₊ : ℝ) ≤ (B : ℝ) - 1 := by dsimp [B]; push_cast; linarith
    exact hceil.trans (mul_le_mul_of_nonneg_right h1 hdx.le)
  have hB_len : ((2 * B + 1 : ℕ) : ℝ) * dx ≤ 2 * Rφ + 8 := by
    have hceil : (⌈(Rφ + 2) / dx⌉₊ : ℝ) < (Rφ + 2) / dx + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) hdx.le)
    have hB_lt : (B : ℝ) < (Rφ + 2) / dx + 3 := by dsimp [B]; push_cast; linarith
    calc ((2 * B + 1 : ℕ) : ℝ) * dx = (2 * (B : ℝ) + 1) * dx := by push_cast; ring
      _ ≤ (2 * ((Rφ + 2) / dx + 3) + 1) * dx := mul_le_mul_of_nonneg_right (by linarith) hdx.le
      _ = 2 * Rφ + 4 + 7 * dx := by field_simp [hdx.ne']; ring
      _ ≤ 2 * Rφ + 8 := by linarith
  have hB_bd_lo : -(B : ℝ) * dx ≤ -(Rφ + 2) := by
    have : Rφ + 2 ≤ (B : ℝ) * dx := hB_ge.trans (by nlinarith [hdx.le])
    linarith
  have hB_bd_hi : Rφ + 2 ≤ ((B : ℝ) + 1) * dx :=
    hB_ge.trans (mul_le_mul_of_nonneg_right (by linarith) hdx.le)
  have hφ_top : ∀ k : ℤ, φ ((k : ℝ) * dx) ((K_T : ℝ) * dt) = 0 := fun k ↦
    hφ_tm _ _ (by linarith [hKT_gt])
  have hφ_bdry : ∀ n : ℕ, ∀ k : ℤ, (B : ℤ) - 1 ≤ |k| →
      φ ((k : ℝ) * dx) ((n : ℝ) * dt) = 0 := fun n k hk ↦ by
    refine hφ_sp _ _ ?_
    rw [abs_mul, abs_of_pos hdx]
    have hk' : ((B : ℝ) - 1) * dx ≤ |(k : ℝ)| * dx :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hdx.le
    linarith [hB_ge]
  have hibp := discrete_ibp_uGrid modΨ hdx hdt v₀ φ K_T B hφ_top hφ_bdry
  let Gn : ℕ → ℝ → ℝ := fun n t ↦ ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
    (uGrid modΨ dt dx v₀ n k * (∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) +
      modΨ (uGrid modΨ dt dx v₀ n k) *
        ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t)
  have hGn_cont : ∀ n, Continuous (Gn n) := fun n ↦
    continuous_finset_sum' _ fun k _ ↦
      (continuous_const.mul (continuous_intervalIntegral_of_continuous (by linarith)
        hφt_cont)).add (continuous_const.mul
        (continuous_intervalIntegral_of_continuous (by linarith) hφxx_cont))
  let G_piece : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.range K_T,
    Set.indicator (Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)) (Gn n) t
  have hGp_int : Integrable G_piece := integrable_finsetSum _ fun n _ ↦
    ((hGn_cont n).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have hFt_eq : ∀ t ∈ Set.Ico (0 : ℝ) ((K_T : ℝ) * dt),
      (∫ x : ℝ, (uN N x t * φ_t x t + modΨ (uN N x t) * φ_xx x t)) = G_piece t :=
    uScheme_integral_eq_G_piece modΨ hL_pos v₀ hφt_cont hφxx_cont hφ_sp_t hφ_sp_xx N hB_ge
  have htime_eq :
      ∫ t in (0 : ℝ)..T, ∫ x : ℝ, (uN N x t * φ_t x t + modΨ (uN N x t) * φ_xx x t) =
      ∑ n ∈ Finset.range K_T, ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), Gn n t := by
    have h1 : ∫ t in (0 : ℝ)..T, ∫ x : ℝ, (uN N x t * φ_t x t + modΨ (uN N x t) * φ_xx x t) =
        ∫ t in (0 : ℝ)..T, G_piece t := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        hFt_eq t ⟨ht.1.le, ht.2.trans_lt hKT_gt⟩
    have h2 : ∫ t in T..((K_T : ℝ) * dt), G_piece t = 0 := by
      rw [intervalIntegral.integral_of_le hKT_gt.le,
        ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [← hFt_eq t ⟨hT.le.trans ht.1.le, ht.2⟩]
      have hgt : T - δφ < t := by linarith [ht.1]
      simp [hφ_tm_t _ t hgt, hφ_tm_xx _ t hgt]
    have h3 : ∫ t in (0 : ℝ)..((K_T : ℝ) * dt), G_piece t =
        ∑ n ∈ Finset.range K_T, ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), G_piece t :=
      intervalIntegral_sum_range_mul G_piece (fun _ _ ↦ hGp_int.intervalIntegrable) dt K_T
    have h4 : ∀ n ∈ Finset.range K_T,
        ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), G_piece t =
        ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), Gn n t := fun n hn ↦ by
      have hle : (n : ℝ) * dt ≤ ((n + 1 : ℕ) : ℝ) * dt := by push_cast; linarith
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht_mem : t ∈ Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) := ⟨ht.1.le, ht.2⟩
      dsimp only [G_piece]
      rw [Finset.sum_eq_single n (fun m _ hm ↦ Set.indicator_of_notMem (fun hmem ↦ by
          have hm1 : ⌊t / dt⌋₊ = m := Nat.floor_eq_iff (div_nonneg (le_trans
            (mul_nonneg (Nat.cast_nonneg m) hdt.le) hmem.1) hdt.le) |>.mpr
            ⟨(le_div_iff₀ hdt).mpr hmem.1,
             (div_lt_iff₀ hdt).mpr (by push_cast at hmem; exact hmem.2)⟩
          have hn1 : ⌊t / dt⌋₊ = n := Nat.floor_eq_iff (div_nonneg (le_trans
            (mul_nonneg (Nat.cast_nonneg n) hdt.le) ht_mem.1) hdt.le) |>.mpr
            ⟨(le_div_iff₀ hdt).mpr ht_mem.1,
             (div_lt_iff₀ hdt).mpr (by push_cast at ht_mem; exact ht_mem.2)⟩
          exact hm (hm1.symm.trans hn1)) _)
        (fun habs ↦ (habs hn).elim),
        Set.indicator_of_mem ht_mem]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := T)
      (c := (K_T : ℝ) * dt) hGp_int.intervalIntegrable hGp_int.intervalIntegrable
    rw [← h1, h2, add_zero, h3] at hadj
    exact hadj.trans (Finset.sum_congr rfl h4)
  have hcell_err : ∀ n ∈ Finset.range K_T, ∀ k ∈ Finset.Icc (-(B : ℤ)) B,
      |(∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
        (uGrid modΨ dt dx v₀ n k * (∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) +
          modΨ (uGrid modΨ dt dx v₀ n k) *
            ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t)) -
        dt * dx * (uGrid modΨ dt dx v₀ n k *
          ((φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) - φ ((k : ℝ) * dx) ((n : ℝ) * dt)) / dt) +
          modΨ (uGrid modΨ dt dx v₀ n k) *
            ((φ (((k + 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
                2 * φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) +
                φ (((k - 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt)) / dx ^ 2))| ≤
      dt * dx * (M + L * M) * η := by
    intro n hn k _
    have hn_le : ((n + 1 : ℕ) : ℝ) * dt ≤ T + 1 := by
      have h1 : n + 1 ≤ K_T := Finset.mem_range.mp hn
      have h2 : ((n + 1 : ℕ) : ℝ) * dt ≤ (K_T : ℝ) * dt :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hdt.le
      exact h2.trans hKT_le
    have hdt_le : (n : ℝ) * dt ≤ ((n + 1 : ℕ) : ℝ) * dt := by push_cast; linarith
    have hdx_le : (k : ℝ) * dx ≤ ((k : ℝ) + 1) * dx := by linarith
    by_cases hkR : Rφ + 2 ≤ |(k : ℝ) * dx|
    · have hk_m1 : Rφ < |((k - 1 : ℤ) : ℝ) * dx| := by
        have h1 : |(k : ℝ) * dx| - dx ≤ |((k - 1 : ℤ) : ℝ) * dx| := by
          have := abs_sub_abs_le_abs_sub ((k : ℝ) * dx) (((k - 1 : ℤ) : ℝ) * dx)
          have heq : (k : ℝ) * dx - ((k - 1 : ℤ) : ℝ) * dx = dx := by push_cast; ring
          rw [heq, abs_of_pos hdx] at this; linarith
        linarith [hdx_half]
      have hk_0 : Rφ < |(k : ℝ) * dx| := by linarith
      have hk_p1 : Rφ < |((k + 1 : ℤ) : ℝ) * dx| := by
        have h1 : |(k : ℝ) * dx| - dx ≤ |((k + 1 : ℤ) : ℝ) * dx| := by
          have := abs_sub_abs_le_abs_sub ((k : ℝ) * dx) (((k + 1 : ℤ) : ℝ) * dx)
          have heq : (k : ℝ) * dx - ((k + 1 : ℤ) : ℝ) * dx = -dx := by push_cast; ring
          rw [heq, abs_neg, abs_of_pos hdx] at this; linarith
        linarith [hdx_half]
      have hφ00 : φ ((k : ℝ) * dx) ((n : ℝ) * dt) = 0 := hφ_sp _ _ hk_0.le
      have hφ01 : φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) = 0 := hφ_sp _ _ hk_0.le
      have hφp1 : φ (((k + 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) = 0 := hφ_sp _ _ hk_p1.le
      have hφm1 : φ (((k - 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) = 0 := hφ_sp _ _ hk_m1.le
      have hint0 : ∀ t, ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t = 0 := fun t ↦ by
        rw [intervalIntegral.integral_of_le hdx_le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hφ_sp_t x t ?_
        have h1 : |(k : ℝ) * dx| - dx ≤ |x| := by
          have := abs_sub_abs_le_abs_sub ((k : ℝ) * dx) x
          have h2 : |(k : ℝ) * dx - x| ≤ dx := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
          linarith
        linarith [hdx_half]
      have hint1 : ∀ t, ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t = 0 := fun t ↦ by
        rw [intervalIntegral.integral_of_le hdx_le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hφ_sp_xx x t ?_
        have h1 : |(k : ℝ) * dx| - dx ≤ |x| := by
          have := abs_sub_abs_le_abs_sub ((k : ℝ) * dx) x
          have h2 : |(k : ℝ) * dx - x| ≤ dx := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
          linarith
        linarith [hdx_half]
      simp only [hφ00, hφ01, hφp1, hφm1, hint0, hint1, mul_zero, add_zero, sub_zero, zero_div,
        intervalIntegral.integral_zero, abs_zero]
      positivity
    · push Not at hkR
      set Dt_φ := (φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) - φ ((k : ℝ) * dx) ((n : ℝ) * dt)) / dt
      set Dxx_φ := (φ (((k + 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
        2 * φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) +
        φ (((k - 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt)) / dx ^ 2
      have hmem_k : ∀ t ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
          ∀ x ∈ Set.Icc ((k : ℝ) * dx) (((k : ℝ) + 1) * dx),
          ((k : ℝ) * dx, t) ∈ Kset ∧ (x, t) ∈ Kset := fun t ht x hx ↦ by
        have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg n) hdt.le).trans ht.1
        have ht1 : t ≤ T + 1 := ht.2.trans hn_le
        have hx1 : |x| ≤ Rφ + 3 := by
          have h1 : |x - (k : ℝ) * dx| ≤ dx := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          calc |x| ≤ |x - (k : ℝ) * dx| + |(k : ℝ) * dx| := by
                simpa [sub_add_cancel] using abs_add_le (x - (k : ℝ) * dx) ((k : ℝ) * dx)
            _ ≤ dx + (Rφ + 2) := add_le_add h1 hkR.le
            _ ≤ Rφ + 3 := by linarith [hdx_half]
        exact ⟨⟨abs_le.mp (by linarith), ht0, ht1⟩, ⟨abs_le.mp hx1, ht0, ht1⟩⟩
      have hDt_err : ∀ t ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
          ∀ x ∈ Set.Icc ((k : ℝ) * dx) (((k : ℝ) + 1) * dx),
            |φ_t x t - Dt_φ| ≤ η := fun t ht x hx ↦ by
        have hmvt_bd : ∀ s ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
            ‖φ_t ((k : ℝ) * dx) s - φ_t x t‖ ≤ η := fun s hs ↦ by
          have hmem_s : ((k : ℝ) * dx, s) ∈ Kset := (hmem_k s hs x hx).1
          have hmem_xt : (x, t) ∈ Kset := (hmem_k t ht x hx).2
          have hdist : dist ((k : ℝ) * dx, s) (x, t) < δ₁ := by
            rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
            have h1 : |(k : ℝ) * dx - x| ≤ dx := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
            push_cast at hs ht
            have h2 : |s - t| ≤ dt := abs_le.mpr
              ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
            have hdx1 : dx < δ₁ / 3 := hdx_lt.trans_le ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _)))
            have hdt1 : dt < δ₁ / 3 := hdt_lt.trans_le ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _)))
            exact ⟨by linarith, by linarith⟩
          simpa [Real.norm_eq_abs, Real.dist_eq] using (hδ₁_t _ hmem_s _ hmem_xt hdist).le
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s ↦ φ ((k : ℝ) * dx) s - φ_t x t * s)
          (f' := fun s ↦ φ_t ((k : ℝ) * dx) s - φ_t x t)
          (fun s _ ↦ ((hφ_cd.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
            |>.differentiable one_ne_zero s).hasDerivAt.sub
              ((hasDerivAt_id' s).const_mul (φ_t x t) |>.congr_deriv (by ring)) |>.hasDerivWithinAt)
          hmvt_bd (convex_Icc _ _) (Set.left_mem_Icc.mpr hdt_le) (Set.right_mem_Icc.mpr hdt_le)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hdt_le)] at hmvt
        have hlen : (((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt) = dt := by push_cast; ring
        have hdiff_eq : (φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
              φ_t x t * (((n + 1 : ℕ) : ℝ) * dt)) -
            (φ ((k : ℝ) * dx) ((n : ℝ) * dt) - φ_t x t * ((n : ℝ) * dt)) =
            (Dt_φ - φ_t x t) * dt := by
          dsimp only [Dt_φ]
          rw [sub_mul, div_mul_cancel₀ _ hdt.ne',
            show φ_t x t * (((n + 1 : ℕ) : ℝ) * dt) =
              φ_t x t * ((n : ℝ) * dt) + φ_t x t * dt by linear_combination φ_t x t * hlen]
          ring
        rw [hlen, hdiff_eq, abs_mul, abs_of_pos hdt, mul_comm η dt] at hmvt
        rw [abs_sub_comm]
        exact (mul_le_mul_iff_of_pos_right hdt).mp (hmvt.trans_eq (mul_comm _ _))
      have hDxx_err : ∀ t ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
          ∀ x ∈ Set.Icc ((k : ℝ) * dx) (((k : ℝ) + 1) * dx),
            |φ_xx x t - Dxx_φ| ≤ η := fun t ht x hx ↦ by
        have hcd_sp : ContDiff ℝ 2 (fun y ↦ φ y (((n + 1 : ℕ) : ℝ) * dt)) :=
          (hφ_cd.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
        have hbd_z : ∀ z ∈ Set.Icc ((k : ℝ) * dx - dx) ((k : ℝ) * dx + dx),
            |deriv (deriv (fun y ↦ φ y (((n + 1 : ℕ) : ℝ) * dt))) z - φ_xx x t| ≤ η / 2 := by
          intro z hz
          have hz_abs : |z| ≤ Rφ + 3 := by
            have h1 : |z - (k : ℝ) * dx| ≤ dx := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
            calc |z| ≤ |z - (k : ℝ) * dx| + |(k : ℝ) * dx| := by
                  simpa [sub_add_cancel] using abs_add_le (z - (k : ℝ) * dx) ((k : ℝ) * dx)
              _ ≤ dx + (Rφ + 2) := add_le_add h1 hkR.le
              _ ≤ Rφ + 3 := by linarith [hdx_half]
          have hmem_z : (z, (((n + 1 : ℕ) : ℝ) * dt)) ∈ Kset :=
            ⟨abs_le.mp hz_abs, mul_nonneg (Nat.cast_nonneg _) hdt.le, hn_le⟩
          have hmem_xt : (x, t) ∈ Kset := (hmem_k t ht x hx).2
          have hdist : dist (z, (((n + 1 : ℕ) : ℝ) * dt)) (x, t) < δ₂ := by
            rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
            have h1 : |z - x| ≤ 2 * dx := abs_le.mpr
              ⟨by linarith [hz.1, hx.2], by linarith [hz.2, hx.1]⟩
            push_cast at ht ⊢
            have h2 : |(((n : ℝ) + 1) * dt) - t| ≤ dt := abs_le.mpr
              ⟨by linarith [ht.2], by linarith [ht.1]⟩
            have hdx2 : dx < δ₂ / 3 := hdx_lt.trans_le ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
            have hdt2 : dt < δ₂ / 3 := hdt_lt.trans_le ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
            exact ⟨by linarith, by linarith⟩
          simpa [φ_xx, Real.dist_eq] using (hδ₂_xx _ hmem_z _ hmem_xt hdist).le
        have hsd := second_diff_approx_c2 hcd_sp hdx (half_pos hη).le hbd_z
        have hxp : ((k : ℝ) * dx + dx) = ((k + 1 : ℤ) : ℝ) * dx := by push_cast; ring
        have hxm : ((k : ℝ) * dx - dx) = ((k - 1 : ℤ) : ℝ) * dx := by push_cast; ring
        rw [hxp, hxm] at hsd
        rw [abs_sub_comm]
        exact hsd.trans_eq (by ring)
      have hit1 : |∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
            ((∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) - dx * Dt_φ)| ≤
          dt * dx * η := by
        have hc1 : Continuous (fun t ↦
            (∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) - dx * Dt_φ) :=
          (continuous_intervalIntegral_of_continuous hdx_le hφt_cont).sub continuous_const
        refine (intervalIntegral.abs_integral_le_integral_abs hdt_le).trans ?_
        have hle : ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
              |(∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) - dx * Dt_φ| ≤
            ∫ _ in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), dx * η := by
          refine intervalIntegral.integral_mono_on hdt_le (hc1.abs.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht ↦ ?_
          have hdx_int : ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), (φ_t x t - Dt_φ) =
              (∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) - dx * Dt_φ := by
            have hi : IntervalIntegrable (fun x ↦ φ_t x t) volume
                ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) :=
              (hφt_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
            rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
              intervalIntegral.integral_const, smul_eq_mul,
              show ((k : ℝ) + 1) * dx - (k : ℝ) * dx = dx by ring]
          rw [← hdx_int]
          refine (intervalIntegral.abs_integral_le_integral_abs hdx_le).trans ?_
          have hmono := intervalIntegral.integral_mono_on hdx_le
            (((hφt_cont.comp (continuous_id.prodMk continuous_const)).sub
              continuous_const).abs.intervalIntegrable (μ := volume) _ _)
            (intervalIntegrable_const (μ := volume)) (fun x hx ↦ hDt_err t ht x hx)
          exact hmono.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
        refine hle.trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show (((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt) = dt by push_cast; ring]
        ring
      have hit2 : |∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
            ((∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t) - dx * Dxx_φ)| ≤
          dt * dx * η := by
        have hc2 : Continuous (fun t ↦
            (∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t) - dx * Dxx_φ) :=
          (continuous_intervalIntegral_of_continuous hdx_le hφxx_cont).sub continuous_const
        refine (intervalIntegral.abs_integral_le_integral_abs hdt_le).trans ?_
        have hle : ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
              |(∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t) - dx * Dxx_φ| ≤
            ∫ _ in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), dx * η := by
          refine intervalIntegral.integral_mono_on hdt_le (hc2.abs.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht ↦ ?_
          have hdx_int : ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), (φ_xx x t - Dxx_φ) =
              (∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t) - dx * Dxx_φ := by
            have hi : IntervalIntegrable (fun x ↦ φ_xx x t) volume
                ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) :=
              (hφxx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
            rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
              intervalIntegral.integral_const, smul_eq_mul,
              show ((k : ℝ) + 1) * dx - (k : ℝ) * dx = dx by ring]
          rw [← hdx_int]
          refine (intervalIntegral.abs_integral_le_integral_abs hdx_le).trans ?_
          have hmono := intervalIntegral.integral_mono_on hdx_le
            (((hφxx_cont.comp (continuous_id.prodMk continuous_const)).sub
              continuous_const).abs.intervalIntegrable (μ := volume) _ _)
            (intervalIntegrable_const (μ := volume)) (fun x hx ↦ hDxx_err t ht x hx)
          exact hmono.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
        refine hle.trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show (((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt) = dt by push_cast; ring]
        ring
      have hrew_cell :
          (∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
            (uGrid modΨ dt dx v₀ n k * (∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) +
              modΨ (uGrid modΨ dt dx v₀ n k) *
                ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t)) -
            dt * dx * (uGrid modΨ dt dx v₀ n k * Dt_φ + modΨ (uGrid modΨ dt dx v₀ n k) * Dxx_φ) =
          uGrid modΨ dt dx v₀ n k * (∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
            ((∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) - dx * Dt_φ)) +
          modΨ (uGrid modΨ dt dx v₀ n k) * ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
            ((∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t) - dx * Dxx_φ) := by
        have hi1 : IntervalIntegrable
            (fun t ↦ ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t)
            volume ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) :=
          (continuous_intervalIntegral_of_continuous hdx_le hφt_cont).intervalIntegrable _ _
        have hi2 : IntervalIntegrable
            (fun t ↦ ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t)
            volume ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) :=
          (continuous_intervalIntegral_of_continuous hdx_le hφxx_cont).intervalIntegrable _ _
        rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub hi1 intervalIntegrable_const,
          intervalIntegral.integral_sub hi2 intervalIntegrable_const,
          intervalIntegral.integral_const, intervalIntegral.integral_const,
          smul_eq_mul, smul_eq_mul,
          show (((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt) = dt by push_cast; ring]
        ring
      rw [hrew_cell]
      have hu := hprop N n k
      have hm := hmod_bd _ hu.1 hu.2
      calc |uGrid modΨ dt dx v₀ n k * (∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
              ((∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) - dx * Dt_φ)) +
            modΨ (uGrid modΨ dt dx v₀ n k) * ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
              ((∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t) - dx * Dxx_φ)|
          ≤ |uGrid modΨ dt dx v₀ n k * ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
              ((∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) - dx * Dt_φ)| +
            |modΨ (uGrid modΨ dt dx v₀ n k) * ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
              ((∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t) - dx * Dxx_φ)| :=
            abs_add_le _ _
        _ = |uGrid modΨ dt dx v₀ n k| * |∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
              ((∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) - dx * Dt_φ)| +
            |modΨ (uGrid modΨ dt dx v₀ n k)| * |∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
              ((∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t) - dx * Dxx_φ)| := by
            simp only [abs_mul]
        _ ≤ M * (dt * dx * η) + (L * M) * (dt * dx * η) := by
            have hu_abs : |uGrid modΨ dt dx v₀ n k| ≤ M := by
              rw [abs_of_nonneg hu.1]; exact hu.2
            gcongr
        _ = dt * dx * (M + L * M) * η := by ring
  have hst_err : |(∫ t in (0 : ℝ)..T, ∫ x : ℝ, (uN N x t * φ_t x t + modΨ (uN N x t) * φ_xx x t)) -
      ∑ n ∈ Finset.range K_T, dt * dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
        (uGrid modΨ dt dx v₀ n k *
            ((φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) - φ ((k : ℝ) * dx) ((n : ℝ) * dt)) / dt) +
          modΨ (uGrid modΨ dt dx v₀ n k) *
            ((φ (((k + 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
                2 * φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) +
                φ (((k - 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt)) / dx ^ 2))| ≤
      (T + 1) * (2 * Rφ + 8) * (M + L * M) * η := by
    rw [htime_eq]
    have hsplit_sum : ∀ n : ℕ,
        ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), Gn n t =
        ∑ k ∈ Finset.Icc (-(B : ℤ)) B, ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
          (uGrid modΨ dt dx v₀ n k * (∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_t x t) +
            modΨ (uGrid modΨ dt dx v₀ n k) *
              ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), φ_xx x t) := by
      intro n
      dsimp only [Gn]
      exact intervalIntegral.integral_finsetSum fun k _ ↦
        ((continuous_const.mul (continuous_intervalIntegral_of_continuous (by linarith)
          hφt_cont)).add (continuous_const.mul
          (continuous_intervalIntegral_of_continuous (by linarith)
            hφxx_cont))).intervalIntegrable _ _
    simp_rw [hsplit_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ hcell_err n hn k hk))
    have hcard_B : ((Finset.Icc (-(B : ℤ)) B).card : ℝ) = (2 * B + 1 : ℕ) := by
      rw [Int.card_Icc]; norm_cast; omega
    have hconst_sum : ∑ _ ∈ Finset.range K_T, ∑ _ ∈ Finset.Icc (-(B : ℤ)) B,
        dt * dx * (M + L * M) * η =
        ((K_T : ℝ) * dt) * (((2 * B + 1 : ℕ) : ℝ) * dx) * (M + L * M) * η := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_B,
        Finset.card_range]; ring
    have hnn : 0 ≤ (M + L * M) * η := mul_nonneg (by positivity) hη.le
    refine h1.trans (hconst_sum ▸ ?_)
    calc ((K_T : ℝ) * dt) * (((2 * B + 1 : ℕ) : ℝ) * dx) * (M + L * M) * η
        = ((K_T : ℝ) * dt) * (((2 * B + 1 : ℕ) : ℝ) * dx) * ((M + L * M) * η) := by ring
      _ ≤ (T + 1) * (2 * Rφ + 8) * ((M + L * M) * η) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hKT_le hB_len (by positivity) (by linarith)) hnn
      _ = (T + 1) * (2 * Rφ + 8) * (M + L * M) * η := by ring
  have hinit_err :
      |(∫ x : ℝ, u₀ x * φ x 0) -
        dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, uGrid modΨ dt dx v₀ 0 k * φ ((k : ℝ) * dx) 0| ≤
      C_φx * (∫ y, u₀ y) * η := by
    have hφ0_cont : Continuous (fun x ↦ u₀ x * φ x 0) :=
      hu₀_cd.continuous.mul ((hφ_cd.continuous.comp (continuous_id.prodMk continuous_const)))
    have hint_u0 : Integrable (fun x ↦ u₀ x * φ x 0) :=
      integrable_of_bounded_supp hφ0_cont (R₀ := R₀) fun x hx ↦ by
        simp [hu₀_supp x hx]
    have hsp_eq : ∫ x : ℝ, u₀ x * φ x 0 =
        ∫ x in (-(B : ℝ) * dx)..(((B : ℝ) + 1) * dx), u₀ x * φ x 0 := by
      rw [intervalIntegral.integral_of_le (by linarith [hB_bd_lo, hB_bd_hi]),
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Set.Ioc (-(B : ℝ) * dx) (((B : ℝ) + 1) * dx)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        have hxR : Rφ ≤ |x| := by
          rcases hx with h1 | h2
          · exact (by linarith [hB_bd_lo] : Rφ ≤ -x).trans (neg_le_abs x)
          · exact (by linarith [hB_bd_hi] : Rφ ≤ x).trans (le_abs_self x)
        dsimp only; rw [hφ_sp x 0 hxR, mul_zero]
    have hu0_grid : ∀ k : ℤ,
        dx * (uGrid modΨ dt dx v₀ 0 k * φ ((k : ℝ) * dx) 0) =
        ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ x * φ ((k : ℝ) * dx) 0 := fun k ↦ by
      have hk_fl1 : ⌊(((k : ℝ) + 1) * dx) / dx⌋ = k + 1 := by
        rw [mul_div_cancel_right₀ _ hdx.ne', ← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
      have hk_fl0 : ⌊((k : ℝ) * dx) / dx⌋ = k := by
        rw [mul_div_cancel_right₀ _ hdx.ne', Int.floor_intCast]
      have hg : uGrid modΨ dt dx v₀ 0 k =
          dx⁻¹ * ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ x := by
        simp only [uGrid_def, vGrid_def, TauCeti.PDE.fdGrid1D_zero, hk_fl1, hk_fl0, Int.cast_add,
          Int.cast_one, v₀]
        rw [div_eq_inv_mul, integral_Iic_sub_Iic hu₀_int (by linarith)]
      rw [hg, intervalIntegral.integral_mul_const]
      field_simp [hdx.ne']
    rw [hsp_eq, intervalIntegral_sum_Icc_mul _ (fun a b ↦ hφ0_cont.intervalIntegrable a b) dx B,
      Finset.mul_sum]
    simp_rw [hu0_grid, ← Finset.sum_sub_distrib]
    have hcell_0 : ∀ k ∈ Finset.Icc (-(B : ℤ)) B,
        |(∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ x * φ x 0) -
          ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ x * φ ((k : ℝ) * dx) 0| ≤
        C_φx * dx * ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ x := by
      intro k _
      have hdx_le : (k : ℝ) * dx ≤ ((k : ℝ) + 1) * dx := by linarith
      have hφk_cont : Continuous fun x ↦ u₀ x * φ ((k : ℝ) * dx) 0 :=
        hu₀_cd.continuous.mul continuous_const
      rw [← intervalIntegral.integral_sub (hφ0_cont.intervalIntegrable _ _)
          (hφk_cont.intervalIntegrable _ _)]
      refine (intervalIntegral.abs_integral_le_integral_abs hdx_le).trans ?_
      rw [← intervalIntegral.integral_const_mul (C_φx * dx)]
      refine intervalIntegral.integral_mono_on hdx_le
        ((hφ0_cont.sub hφk_cont).abs.intervalIntegrable _ _)
        (hu₀_cd.continuous.intervalIntegrable _ _ |>.const_mul _) fun x hx ↦ ?_
      have heq : u₀ x * φ x 0 - u₀ x * φ ((k : ℝ) * dx) 0 =
          u₀ x * (φ x 0 - φ ((k : ℝ) * dx) 0) := by ring
      rw [heq, abs_mul, abs_of_nonneg (hu₀_nn x)]
      by_cases hkR : Rφ + 2 ≤ |(k : ℝ) * dx|
      · have hxR : Rφ ≤ |x| := by
          have h1 : |(k : ℝ) * dx| - dx ≤ |x| := by
            have := abs_sub_abs_le_abs_sub ((k : ℝ) * dx) x
            have h2 : |(k : ℝ) * dx - x| ≤ dx := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
            linarith
          linarith [hdx_half]
        rw [hφ_sp x 0 hxR, hφ_sp _ 0 (by linarith), sub_self, abs_zero, mul_zero]
        exact mul_nonneg (mul_nonneg hCφx0 hdx.le) (hu₀_nn x)
      · push Not at hkR
        have hk3 : |(k : ℝ) * dx| ≤ Rφ + 3 := by linarith
        have hx3 : |x| ≤ Rφ + 3 := by
          have h1 : |x - (k : ℝ) * dx| ≤ dx := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          calc |x| ≤ |x - (k : ℝ) * dx| + |(k : ℝ) * dx| := by
                simpa [sub_add_cancel] using abs_add_le (x - (k : ℝ) * dx) ((k : ℝ) * dx)
            _ ≤ dx + (Rφ + 2) := add_le_add h1 hkR.le
            _ ≤ Rφ + 3 := by linarith [hdx_half]
        have hdiff := (hφ0_lip x ((k : ℝ) * dx) hx3 hk3).trans
          (mul_le_mul_of_nonneg_left
            (show |x - (k : ℝ) * dx| ≤ dx from abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
            hCφx0)
        exact (mul_le_mul_of_nonneg_left hdiff (hu₀_nn x)).trans_eq (by ring)
    have hsum_0 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell_0)
    rw [← Finset.mul_sum, ← intervalIntegral_sum_Icc_mul u₀
      (fun a b ↦ hu₀_cd.continuous.intervalIntegrable a b) dx B] at hsum_0
    have hint_le : ∫ x in (-(B : ℝ) * dx)..(((B : ℝ) + 1) * dx), u₀ x ≤ ∫ x, u₀ x := by
      rw [intervalIntegral.integral_of_le (by linarith [hB_bd_lo, hB_bd_hi])]
      exact setIntegral_le_integral hu₀_int (Eventually.of_forall hu₀_nn)
    have hdx_eta : dx ≤ η := hdx_lt.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    calc abs (∑ k ∈ Finset.Icc (-(B : ℤ)) B,
            ((∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ x * φ x 0) -
              ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), u₀ x * φ ((k : ℝ) * dx) 0))
        ≤ C_φx * dx * ∫ x in (-(B : ℝ) * dx)..(((B : ℝ) + 1) * dx), u₀ x := hsum_0
      _ ≤ C_φx * dx * ∫ y, u₀ y := mul_le_mul_of_nonneg_left hint_le (mul_nonneg hCφx0 hdx.le)
      _ ≤ C_φx * η * ∫ y, u₀ y := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdx_eta hCφx0) hMtot_nn
      _ = C_φx * (∫ y, u₀ y) * η := by ring
  rw [Real.dist_eq, sub_zero]
  have htot_eq :
      (∫ t in (0 : ℝ)..T, ∫ x : ℝ, (uN N x t * φ_t x t + modΨ (uN N x t) * φ_xx x t)) +
        ∫ x : ℝ, u₀ x * φ x 0 =
      ((∫ t in (0 : ℝ)..T, ∫ x : ℝ, (uN N x t * φ_t x t + modΨ (uN N x t) * φ_xx x t)) -
        ∑ n ∈ Finset.range K_T, dt * dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
          (uGrid modΨ dt dx v₀ n k *
              ((φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) - φ ((k : ℝ) * dx) ((n : ℝ) * dt)) / dt) +
            modΨ (uGrid modΨ dt dx v₀ n k) *
              ((φ (((k + 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
                  2 * φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) +
                  φ (((k - 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt)) / dx ^ 2))) +
      ((∫ x : ℝ, u₀ x * φ x 0) -
        dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, uGrid modΨ dt dx v₀ 0 k * φ ((k : ℝ) * dx) 0) := by
    linarith [hibp]
  rw [htot_eq]
  have hbound :
      |((∫ t in (0 : ℝ)..T, ∫ x : ℝ, (uN N x t * φ_t x t + modΨ (uN N x t) * φ_xx x t)) -
          ∑ n ∈ Finset.range K_T, dt * dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
            (uGrid modΨ dt dx v₀ n k *
                ((φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
                  φ ((k : ℝ) * dx) ((n : ℝ) * dt)) / dt) +
              modΨ (uGrid modΨ dt dx v₀ n k) *
                ((φ (((k + 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
                    2 * φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) +
                    φ (((k - 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt)) / dx ^ 2))) +
        ((∫ x : ℝ, u₀ x * φ x 0) -
          dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, uGrid modΨ dt dx v₀ 0 k * φ ((k : ℝ) * dx) 0)| ≤
      (T + 1) * (2 * Rφ + 8) * (M + L * M) * η + C_φx * (∫ y, u₀ y) * η :=
    (abs_add_le _ _).trans (add_le_add hst_err hinit_err)
  calc abs _ ≤ (T + 1) * (2 * Rφ + 8) * (M + L * M) * η + C_φx * (∫ y, u₀ y) * η := hbound
    _ < A_const * η := by
        have hpos : 0 < ((T + 1) * (2 * Rφ + 8) + 1) * η := mul_pos (by positivity) hη
        have hexp : ((T + 1) * (2 * Rφ + 8) * (M + L * M + 1) + C_φx * (∫ y, u₀ y) + 1) * η =
            (T + 1) * (2 * Rφ + 8) * (M + L * M) * η + C_φx * (∫ y, u₀ y) * η +
              ((T + 1) * (2 * Rφ + 8) + 1) * η := by ring
        dsimp only [A_const]; linarith
    _ = ε / 2 := by dsimp only [η]; field_simp [hA.ne']
    _ < ε := half_lt_self hε

end DiscretePDE

/-! ### 2. Diagonal Compactness and Existence of the Distributional Limit `u_bar` -/

section DistributionalLimit

private lemma uScheme_test_integral_aestronglyMeasurable (modΨ : ℝ → ℝ)
    {L T Rψ : ℝ} (hL : 1 ≤ L) (hT : 0 < T) (v₀ : ℝ → ℝ)
    {ψ_t ψ_xx : ℝ → ℝ → ℝ} (hψt_cont : Continuous (fun q : ℝ × ℝ ↦ ψ_t q.1 q.2))
    (hψxx_cont : Continuous (fun q : ℝ × ℝ ↦ ψ_xx q.1 q.2))
    (hψ_sp_t : ∀ x t, Rψ < |x| → ψ_t x t = 0) (hψ_sp_xx : ∀ x t, Rψ < |x| → ψ_xx x t = 0)
    (N : ℕ) :
    AEStronglyMeasurable
      (fun t ↦ ∫ x : ℝ, (uScheme modΨ L v₀ N x t * ψ_t x t +
        modΨ (uScheme modΨ L v₀ N x t) * ψ_xx x t))
      (volume.restrict (Set.uIoc 0 T)) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let dx := schemeDx N
  let dt := schemeDt L N
  have hdx : 0 < dx := schemeDx_pos N
  have hdt : 0 < dt := schemeDt_pos hL_pos N
  let K_T : ℕ := ⌊T / dt⌋₊ + 1
  let B : ℕ := ⌈(Rψ + 2) / dx⌉₊ + 2
  have hKT_gt : T < (K_T : ℝ) * dt := by
    have := (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (T / dt))
    dsimp only [K_T]; push_cast; exact this
  have hB_ge : Rψ + 2 ≤ ((B : ℝ) - 1) * dx := by
    have hceil : Rψ + 2 ≤ (⌈(Rψ + 2) / dx⌉₊ : ℝ) * dx :=
      (div_mul_cancel₀ (Rψ + 2) hdx.ne').symm.trans_le
        (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hdx.le)
    have h1 : (⌈(Rψ + 2) / dx⌉₊ : ℝ) ≤ (B : ℝ) - 1 := by dsimp [B]; push_cast; linarith
    exact hceil.trans (mul_le_mul_of_nonneg_right h1 hdx.le)
  let Gn : ℕ → ℝ → ℝ := fun n t ↦ ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
    (uGrid modΨ dt dx v₀ n k * (∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), ψ_t x t) +
      modΨ (uGrid modΨ dt dx v₀ n k) *
        ∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), ψ_xx x t)
  have hGn_cont : ∀ n, Continuous (Gn n) := fun n ↦
    continuous_finset_sum' _ fun k _ ↦
      (continuous_const.mul (continuous_intervalIntegral_of_continuous (by linarith)
        hψt_cont)).add (continuous_const.mul
        (continuous_intervalIntegral_of_continuous (by linarith) hψxx_cont))
  let G_piece : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.range K_T,
    Set.indicator (Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)) (Gn n) t
  have hGp_int : Integrable G_piece := integrable_finsetSum _ fun n _ ↦
    ((hGn_cont n).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have hFt_eq := uScheme_integral_eq_G_piece modΨ hL_pos v₀ hψt_cont hψxx_cont
    hψ_sp_t hψ_sp_xx N (K_T := K_T) hB_ge
  refine hGp_int.aestronglyMeasurable.restrict.congr (ae_restrict_of_forall_mem
    measurableSet_uIoc fun t ht ↦ ?_)
  rw [Set.uIoc_of_le hT.le] at ht
  exact (hFt_eq t ⟨ht.1.le, ht.2.trans_lt hKT_gt⟩).symm

/-- Constructs a distributional solution `u_bar` of `u_t - (Ψ(u))_{xx} = 0` on `ℝ × (0, T]` from
a subsequence of the coupled cell scheme `uScheme`, and proves that its spatial antiderivative
agrees with the scheme limit `vLim` on `ℝ × [0, T]`. -/
theorem exists_distributional_sol_of_uScheme {Ψ modΨ u₀ : ℝ → ℝ}
    (hmod0 : modΨ 0 = 0) (hmod_cd : ContDiff ℝ 2 modΨ)
    {L M R₀ T : ℝ} (hL : 1 ≤ L) (hR₀ : 0 < R₀) (hT : 0 < T)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    (hmod_eq : ∀ r ∈ Set.Icc 0 M, modΨ r = Ψ r)
    (hu₀_cd : ContDiff ℝ ∞ u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ M)
    (hu₀_supp : ∀ x, R₀ ≤ |x| → u₀ x = 0)
    {vLim : ℝ → ℝ → ℝ}
    (hv_pt : ∀ x, ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun N ↦ TauCeti.PDE.fdScheme1D (schemeDt L N) (schemeDx N)
        (schemeGN modΨ (schemeDx N)) (fun z ↦ ∫ y in Set.Iic z, u₀ y) x t)
        atTop (𝓝 (vLim x t))) :
    ∃ u_bar : ℝ → ℝ → ℝ,
      IsDistributionalFiltrationSol1D Ψ u₀ u_bar T ∧
      (∀ x, ∀ t ∈ Set.Icc 0 T, vLim x t = ∫ y in Set.Iic x, u_bar y t) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
  let uN : ℕ → ℝ → ℝ → ℝ := uScheme modΨ L v₀
  obtain ⟨C_TV, C_t, C_m2, hCTV0, hCt0, hCm20, hu_bd, hu_int, hu_tr, hu_tm, hu_tg, huv_close⟩ :=
    uScheme_uniform_bounds hmod0 hmod_cd hL hR₀ hT hmod hu₀_cd hu₀_nn hu₀_le hu₀_supp
  let q : ℕ → ℝ := fun m ↦
    (min ((Nat.unpair m).2 : ℝ) ((Nat.unpair m).1 + 1 : ℝ) / ((Nat.unpair m).1 + 1 : ℝ)) * T
  have hq_mem : ∀ m, q m ∈ Set.Icc 0 T := fun m ↦ by
    dsimp only [q]
    have h1 : 0 ≤ min ((Nat.unpair m).2 : ℝ) ((Nat.unpair m).1 + 1 : ℝ) /
        ((Nat.unpair m).1 + 1 : ℝ) := by positivity
    have h2 : min ((Nat.unpair m).2 : ℝ) ((Nat.unpair m).1 + 1 : ℝ) /
        ((Nat.unpair m).1 + 1 : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (min_le_right _ _)
    exact ⟨mul_nonneg h1 hT.le, by nlinarith [hT.le]⟩
  have hq_dense : ∀ t ∈ Set.Icc 0 T, ∀ ε > 0, ∃ m : ℕ, |q m - t| < ε := fun t ht ε hε ↦ by
    obtain ⟨a, ha⟩ := exists_nat_gt (T / ε)
    have ha' : T / ((a : ℝ) + 1) < ε := by
      have h1 : T / ε < (a : ℝ) + 1 := ha.trans (by linarith)
      exact (div_lt_comm₀ hε (by positivity)).mp h1
    let b : ℕ := min ⌊(t / T) * ((a : ℝ) + 1)⌋₊ (a + 1)
    refine ⟨Nat.pair a b, ?_⟩
    have hq_eq : q (Nat.pair a b) = ((b : ℝ) / ((a : ℝ) + 1)) * T := by
      dsimp only [q]; rw [Nat.unpair_pair]
      have hb_le : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast Nat.min_le_right _ _
      rw [min_eq_left hb_le]
    rw [hq_eq]
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have hb_eq : b = a + 1 := by
        dsimp only [b]; rw [div_self hT.ne', one_mul, Nat.floor_add_one (Nat.cast_nonneg a),
          Nat.floor_natCast, min_self]
      rw [hb_eq]; push_cast; rw [div_self (by positivity), one_mul, sub_self, abs_zero]; exact hε
    · have ht_nn : 0 ≤ (t / T) * ((a : ℝ) + 1) :=
        mul_nonneg (div_nonneg ht.1 hT.le) (by positivity)
      have ht_le_a : ⌊(t / T) * ((a : ℝ) + 1)⌋₊ ≤ a + 1 := by
        have h1 : (t / T) * ((a : ℝ) + 1) < (a : ℝ) + 1 := by
          nlinarith [div_lt_one hT |>.mpr ht_lt]
        exact le_of_lt (Nat.floor_lt ht_nn |>.mpr (by push_cast; exact h1))
      have hb_eq : b = ⌊(t / T) * ((a : ℝ) + 1)⌋₊ := min_eq_left ht_le_a
      rw [hb_eq]
      have hfl1 : (⌊(t / T) * ((a : ℝ) + 1)⌋₊ : ℝ) ≤ (t / T) * ((a : ℝ) + 1) := Nat.floor_le ht_nn
      have hfl2 : (t / T) * ((a : ℝ) + 1) < (⌊(t / T) * ((a : ℝ) + 1)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hsub : |((⌊(t / T) * ((a : ℝ) + 1)⌋₊ : ℝ) / ((a : ℝ) + 1)) * T - t| ≤
          T / ((a : ℝ) + 1) := by
        rw [abs_le]
        have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
        constructor
        · have : t - T / ((a : ℝ) + 1) <
              ((⌊(t / T) * ((a : ℝ) + 1)⌋₊ : ℝ) / ((a : ℝ) + 1)) * T := by
            have := div_lt_div_of_pos_right hfl2 ha1
            have := mul_lt_mul_of_pos_right this hT
            have heq1 : ((t / T) * ((a : ℝ) + 1) / ((a : ℝ) + 1)) * T = t := by
              field_simp [hT.ne', ha1.ne']
            rw [add_div, add_mul, heq1, one_div_mul_eq_div] at this
            linarith
          linarith
        · have : ((⌊(t / T) * ((a : ℝ) + 1)⌋₊ : ℝ) / ((a : ℝ) + 1)) * T ≤ t := by
            have := div_le_div_of_nonneg_right hfl1 ha1.le
            have := mul_le_mul_of_nonneg_right this hT.le
            have heq1 : ((t / T) * ((a : ℝ) + 1) / ((a : ℝ) + 1)) * T = t := by
              field_simp [hT.ne', ha1.ne']
            rwa [heq1] at this
          linarith [div_nonneg hT.le ha1.le]
      exact hsub.trans_lt ha'
  obtain ⟨φ, hφ, G, hG_int, hG_tend⟩ := exists_diag_subseq_L1_of_kolmogorovRiesz
    (fun m N x ↦ uN N x (q m))
    (fun m N ↦ (hu_int N (q m) (hq_mem m)).1)
    ⟨∫ y, u₀ y, fun m N ↦ (hu_int N (q m) (hq_mem m)).2⟩
    (fun ε hε ↦ by
      refine ⟨ε / (C_TV + 1), by positivity, fun m N h hh ↦ ?_⟩
      calc ∫ x, |uN N (x + h) (q m) - uN N x (q m)| ≤ C_TV * |h| := hu_tr N (q m) (hq_mem m) h
        _ ≤ C_TV * (ε / (C_TV + 1)) := mul_le_mul_of_nonneg_left hh.le hCTV0
        _ < (C_TV + 1) * (ε / (C_TV + 1)) := by nlinarith [show 0 < ε / (C_TV + 1) by positivity]
        _ = ε := by field_simp [show C_TV + 1 ≠ 0 by positivity])
    (fun ε hε ↦ by
      refine ⟨1 + Real.sqrt (C_m2 / ε + 1), by positivity, fun m N ↦ ?_⟩
      let R := 1 + Real.sqrt (C_m2 / ε + 1)
      have hR : 1 < R := by linarith [Real.sqrt_pos.mpr (by positivity : 0 < C_m2 / ε + 1)]
      have hsq : C_m2 / ε + 1 ≤ (R - 1) ^ 2 := by
        dsimp only [R]; rw [add_sub_cancel_left, Real.sq_sqrt (by positivity)]
      calc ∫ x in {x : ℝ | R < |x|}, |uN N x (q m)| ≤ ((R - 1) ^ 2)⁻¹ * C_m2 :=
            hu_tg N (q m) (hq_mem m) R hR
        _ ≤ (C_m2 / ε + 1)⁻¹ * C_m2 := by gcongr
        _ < ε := by
            by_cases hC0 : C_m2 = 0
            · simp [hC0, hε]
            · have hCp : 0 < C_m2 := lt_of_le_of_ne hCm20 (Ne.symm hC0)
              rw [inv_mul_lt_iff₀ (by positivity)]
              calc C_m2 < C_m2 + ε := by linarith
                _ = (C_m2 / ε + 1) * ε := by field_simp [hε.ne'])
  have hL1_conv : ∀ t (ht : t ∈ Set.Icc 0 T), ∃ U : Lp ℝ 1 (volume : Measure ℝ),
      Tendsto (fun n ↦ (hu_int (φ n) t ht).1.toL1 (fun x ↦ uN (φ n) x t))
        atTop (𝓝 U) := fun t ht ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨m, hm⟩ := hq_dense t ht (ε / (6 * (C_t + 1))) (by positivity)
    have hdt_lim : Tendsto (fun n ↦ C_t * schemeDt L (φ n)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_schemeDt L).comp hφ.tendsto_atTop)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdt_lim.eventually (Iio_mem_nhds (by positivity :
      0 < ε / 6)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (hG_tend m)) (ε / 6)
      (by positivity))
    refine ⟨max N₁ N₂, fun i hi j hj ↦ ?_⟩
    have hi_int := (hu_int (φ i) t ht).1
    have hj_int := (hu_int (φ j) t ht).1
    have him_int := (hu_int (φ i) (q m) (hq_mem m)).1
    have hjm_int := (hu_int (φ j) (q m) (hq_mem m)).1
    rw [dist_toL1_eq_integral_abs hi_int hj_int]
    have htri : ∀ x, |uN (φ i) x t - uN (φ j) x t| ≤
        |uN (φ i) x t - uN (φ i) x (q m)| +
        (|uN (φ i) x (q m) - G m x| + |uN (φ j) x (q m) - G m x|) +
        |uN (φ j) x (q m) - uN (φ j) x t| := fun x ↦ by
      have h1 := abs_sub_le (uN (φ i) x t) (uN (φ i) x (q m)) (uN (φ j) x t)
      have h2 := abs_sub_le (uN (φ i) x (q m)) (uN (φ j) x (q m)) (uN (φ j) x t)
      have h3 := abs_sub_le (uN (φ i) x (q m)) (G m x) (uN (φ j) x (q m))
      rw [abs_sub_comm (G m x) (uN (φ j) x (q m))] at h3
      linarith
    have hint1 : Integrable (fun x ↦ |uN (φ i) x t - uN (φ i) x (q m)|) :=
      (hi_int.sub him_int).abs
    have hint2 : Integrable (fun x ↦ |uN (φ i) x (q m) - G m x|) := (him_int.sub (hG_int m)).abs
    have hint3 : Integrable (fun x ↦ |uN (φ j) x (q m) - G m x|) := (hjm_int.sub (hG_int m)).abs
    have hint4 : Integrable (fun x ↦ |uN (φ j) x (q m) - uN (φ j) x t|) :=
      (hjm_int.sub hj_int).abs
    have h23 : Integrable (fun x ↦
        |uN (φ i) x (q m) - G m x| + |uN (φ j) x (q m) - G m x|) := hint2.add hint3
    have h123 : Integrable (fun x ↦ |uN (φ i) x t - uN (φ i) x (q m)| +
        (|uN (φ i) x (q m) - G m x| + |uN (φ j) x (q m) - G m x|)) := hint1.add h23
    have hmono := integral_mono (hi_int.sub hj_int).abs (h123.add hint4) htri
    dsimp only [Pi.add_apply, Pi.sub_apply] at hmono
    rw [integral_add h123 hint4, integral_add hint1 h23, integral_add hint2 hint3] at hmono
    have htm_i : ∫ x, |uN (φ i) x t - uN (φ i) x (q m)| ≤ C_t * |t - q m| + ε / 6 := by
      have := hu_tm (φ i) t ht (q m) (hq_mem m)
      have hdt_i := hN₁ i ((le_max_left N₁ N₂).trans hi)
      linarith
    have htm_j : ∫ x, |uN (φ j) x (q m) - uN (φ j) x t| ≤ C_t * |q m - t| + ε / 6 := by
      have := hu_tm (φ j) (q m) (hq_mem m) t ht
      have hdt_j := hN₁ j ((le_max_left N₁ N₂).trans hj)
      linarith
    have hCt_q : C_t * |t - q m| < ε / 6 := by
      rw [abs_sub_comm]
      calc C_t * |q m - t| ≤ C_t * (ε / (6 * (C_t + 1))) := mul_le_mul_of_nonneg_left hm.le hCt0
        _ < (C_t + 1) * (ε / (6 * (C_t + 1))) := by
            nlinarith [show 0 < ε / (6 * (C_t + 1)) by positivity]
        _ = ε / 6 := by field_simp [show C_t + 1 ≠ 0 by positivity]
    have hGm_i : ∫ x, |uN (φ i) x (q m) - G m x| < ε / 6 := by
      have hi2 := hN₂ i ((le_max_right N₁ N₂).trans hi)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hi2
    have hGm_j : ∫ x, |uN (φ j) x (q m) - G m x| < ε / 6 := by
      have hj2 := hN₂ j ((le_max_right N₁ N₂).trans hj)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hj2
    have hCt_q' : C_t * |q m - t| < ε / 6 := by rwa [abs_sub_comm] at hCt_q
    linarith
  let u_bar : ℝ → ℝ → ℝ := fun x t ↦
    if h : t ∈ Set.Icc 0 T then ((hL1_conv t h).choose : ℝ → ℝ) x else 0
  have hu_bar_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ u_bar x t) := fun t ht ↦ by
    have heq : (fun x ↦ u_bar x t) = ((hL1_conv t ht).choose : ℝ → ℝ) := by
      ext x; dsimp only [u_bar]; split_ifs; rfl
    rw [heq]
    exact L1.integrable_coeFn _
  have hu_bar_tend : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun n ↦ ∫ x, |uN (φ n) x t - u_bar x t|) atTop (𝓝 0) := fun t ht ↦ by
    let U := (hL1_conv t ht).choose
    have hU_tend := (hL1_conv t ht).choose_spec
    have hdist : ∀ n, ∫ x, |uN (φ n) x t - u_bar x t| =
        dist ((hu_int (φ n) t ht).1.toL1 (fun x ↦ uN (φ n) x t)) U := fun n ↦ by
      rw [dist_eq_norm, Lp.norm_def]
      have heq_u : ∀ x, u_bar x t = (U : ℝ → ℝ) x := fun x ↦ by
        dsimp only [u_bar]; split_ifs; rfl
      have hae : (((hu_int (φ n) t ht).1.toL1 (fun x ↦ uN (φ n) x t) - U : Lp ℝ 1 volume) :
          ℝ → ℝ) =ᵐ[volume] fun x ↦ uN (φ n) x t - u_bar x t := by
        simp_rw [heq_u]
        exact (Lp.coeFn_sub _ U).trans ((hu_int (φ n) t ht).1.coeFn_toL1.sub (ae_eq_refl _))
      have hsub : Integrable (fun x ↦ uN (φ n) x t - u_bar x t) volume :=
        (hu_int (φ n) t ht).1.sub (hu_bar_int t ht)
      rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hsub]
      simp only [Real.norm_eq_abs]
      exact (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)).symm
    simp_rw [hdist]
    exact tendsto_iff_dist_tendsto_zero.mp hU_tend
  have hM0 : 0 ≤ M := (hu₀_nn 0).trans (hu₀_le 0)
  have hu_bar_bd : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x, 0 ≤ u_bar x t ∧ u_bar x t ≤ M := fun t ht ↦ by
    have hlo : ∀ᵐ x, 0 ≤ u_bar x t := by
      let f_neg : ℝ → ℝ := fun x ↦ max (-u_bar x t) 0
      have hf_int : Integrable f_neg := (hu_bar_int t ht).neg.sup (integrable_zero _ _ _)
      have hf_le : ∀ n, ∫ x, f_neg x ≤ ∫ x, |uN (φ n) x t - u_bar x t| := fun n ↦ by
        refine integral_mono hf_int ((hu_int (φ n) t ht).1.sub (hu_bar_int t ht)).abs fun x ↦ ?_
        have hnn := (hu_bd (φ n) x t ht).1
        exact max_le ((show -u_bar x t ≤ uN (φ n) x t - u_bar x t by linarith).trans
          (le_abs_self _)) (abs_nonneg _)
      have hint0 : ∫ x, f_neg x = 0 := le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
        (hu_bar_tend t ht) (Eventually.of_forall hf_le)) (integral_nonneg fun _ ↦ le_max_right _ _)
      have hae0 : f_neg =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ le_max_right _ _) hf_int).mp hint0
      exact hae0.mono fun x hx ↦ by
        have h1 : max (-u_bar x t) 0 = 0 := hx
        linarith [le_max_left (-u_bar x t) 0]
    have hhi : ∀ᵐ x, u_bar x t ≤ M := by
      let f_pos : ℝ → ℝ := fun x ↦ max (u_bar x t - M) 0
      have hf_int : Integrable f_pos := by
        refine (hu_bar_int t ht).abs.mono'
          ((hu_bar_int t ht).aestronglyMeasurable.sub aestronglyMeasurable_const |>.sup
            aestronglyMeasurable_const) (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (u_bar x t), hM0]) (abs_nonneg _)
      have hf_le : ∀ n, ∫ x, f_pos x ≤ ∫ x, |uN (φ n) x t - u_bar x t| := fun n ↦ by
        refine integral_mono hf_int ((hu_int (φ n) t ht).1.sub (hu_bar_int t ht)).abs fun x ↦ ?_
        have hle := (hu_bd (φ n) x t ht).2
        have h_est : u_bar x t - M ≤ |uN (φ n) x t - u_bar x t| := by
          rw [abs_sub_comm]
          exact (show u_bar x t - M ≤ u_bar x t - uN (φ n) x t by linarith).trans (le_abs_self _)
        exact max_le h_est (abs_nonneg _)
      have hint0 : ∫ x, f_pos x = 0 := le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
        (hu_bar_tend t ht) (Eventually.of_forall hf_le)) (integral_nonneg fun _ ↦ le_max_right _ _)
      have hae0 : f_pos =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ le_max_right _ _) hf_int).mp hint0
      exact hae0.mono fun x hx ↦ by
        have h1 : max (u_bar x t - M) 0 = 0 := hx
        linarith [le_max_left (u_bar x t - M) 0]
    exact hlo.and hhi
  have hu_bar_tm : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ∫ x, |u_bar x t₁ - u_bar x t₂| ≤ C_t * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦ by
    have hrhs : Tendsto (fun n ↦
        (∫ x, |uN (φ n) x t₁ - u_bar x t₁|) +
        (C_t * (|t₁ - t₂| + schemeDt L (φ n))) +
        ∫ x, |uN (φ n) x t₂ - u_bar x t₂|) atTop (𝓝 (0 + C_t * (|t₁ - t₂| + 0) + 0)) :=
      ((hu_bar_tend t₁ ht₁).add (tendsto_const_nhds.mul (tendsto_const_nhds.add
        ((tendsto_schemeDt L).comp hφ.tendsto_atTop)))).add (hu_bar_tend t₂ ht₂)
    rw [zero_add, add_zero, add_zero] at hrhs
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hrhs (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have htri : ∀ x, |u_bar x t₁ - u_bar x t₂| ≤
        |uN (φ n) x t₁ - u_bar x t₁| + |uN (φ n) x t₁ - uN (φ n) x t₂| +
        |uN (φ n) x t₂ - u_bar x t₂| := fun x ↦ by
      have h1 := abs_sub_le (u_bar x t₁) (uN (φ n) x t₁) (u_bar x t₂)
      have h2 := abs_sub_le (uN (φ n) x t₁) (uN (φ n) x t₂) (u_bar x t₂)
      rw [abs_sub_comm (u_bar x t₁) (uN (φ n) x t₁)] at h1
      linarith
    have i1 : Integrable (fun x ↦ |uN (φ n) x t₁ - u_bar x t₁|) :=
      ((hu_int (φ n) t₁ ht₁).1.sub (hu_bar_int t₁ ht₁)).abs
    have i2 : Integrable (fun x ↦ |uN (φ n) x t₁ - uN (φ n) x t₂|) :=
      ((hu_int (φ n) t₁ ht₁).1.sub (hu_int (φ n) t₂ ht₂).1).abs
    have i3 : Integrable (fun x ↦ |uN (φ n) x t₂ - u_bar x t₂|) :=
      ((hu_int (φ n) t₂ ht₂).1.sub (hu_bar_int t₂ ht₂)).abs
    have i12 : Integrable (fun x ↦
        |uN (φ n) x t₁ - u_bar x t₁| + |uN (φ n) x t₁ - uN (φ n) x t₂|) := i1.add i2
    have hmono := integral_mono ((hu_bar_int t₁ ht₁).sub (hu_bar_int t₂ ht₂)).abs
      (i12.add i3) htri
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add i12 i3, integral_add i1 i2] at hmono
    exact hmono.trans (add_le_add (add_le_add le_rfl (hu_tm (φ n) t₁ ht₁ t₂ ht₂)) le_rfl)
  have hu_bar_cont : ∀ t₀ ∈ Set.Icc 0 T,
      Tendsto (fun t ↦ ∫ x, |u_bar x t - u_bar x t₀|) (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
    intro t₀ ht₀
    have h1 : Continuous (fun t : ℝ ↦ C_t * |t - t₀|) := by fun_prop
    have h0 : Tendsto (fun t ↦ C_t * |t - t₀|) (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
      simpa using (h1.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Set.Icc 0 T))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (eventually_nhdsWithin_of_forall fun t ht ↦ hu_bar_tm t ht t₀ ht₀) h0
  have hv_bar_eq : ∀ x, ∀ t ∈ Set.Icc 0 T, vLim x t = ∫ y in Set.Iic x, u_bar y t := fun x t ht ↦ by
    have hv_sub := (hv_pt x t ht).comp hφ.tendsto_atTop
    have heq_int : Tendsto (fun n ↦ ∫ y in Set.Iic x, uN (φ n) y t) atTop
        (𝓝 (∫ y in Set.Iic x, u_bar y t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun n ↦ ?_) (hu_bar_tend t ht)
      rw [Real.norm_eq_abs, ← integral_sub (hu_int (φ n) t ht).1.integrableOn
        (hu_bar_int t ht).integrableOn, ← Real.norm_eq_abs]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans
        (MeasureTheory.setIntegral_le_integral
          ((hu_int (φ n) t ht).1.sub (hu_bar_int t ht)).abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _))
    have hclose : Tendsto (fun n ↦
        TauCeti.PDE.fdScheme1D (schemeDt L (φ n)) (schemeDx (φ n))
          (schemeGN modΨ (schemeDx (φ n))) v₀ x t -
        ∫ y in Set.Iic x, uN (φ n) y t) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hMdx : Tendsto (fun n ↦ M * schemeDx (φ n)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_schemeDx.comp hφ.tendsto_atTop)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun n ↦ ?_) hMdx
      rw [sub_zero, Real.norm_eq_abs, TauCeti.PDE.fdScheme1D_apply, ← vGrid_def]
      exact huv_close (φ n) x t ht
    have heq0 := tendsto_nhds_unique (hv_sub.sub heq_int) hclose
    exact sub_eq_zero.mp heq0
  have hpde : ∀ ψ : ℝ → ℝ → ℝ, IsSmoothCompactInitTest1D ψ T →
      (∫ t in (0 : ℝ)..T, ∫ x : ℝ, (u_bar x t * deriv (fun s ↦ ψ x s) t +
        Ψ (u_bar x t) * deriv (deriv (fun y ↦ ψ y t)) x)) +
      ∫ x : ℝ, u₀ x * ψ x 0 = 0 := by
    intro ψ hψ
    rcases hψ with ⟨hψ_cd, ⟨Rψ, hRψ, hψ_sp⟩, hψ_tm⟩
    have hψ_orig : IsSmoothCompactInitTest1D ψ T := ⟨hψ_cd, ⟨Rψ, hRψ, hψ_sp⟩, hψ_tm⟩
    let ψ_t : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ ψ x s) t
    let ψ_xx : ℝ → ℝ → ℝ := fun x t ↦ deriv (deriv (fun y ↦ ψ y t)) x
    obtain ⟨hψt_cont, hψxx_cont⟩ := testFun_partials_cont hψ_cd
    have hψ_sp_t : ∀ x t, Rψ < |x| → ψ_t x t = 0 := fun x t hx ↦ by
      have h0 : (fun s ↦ ψ x s) = 0 := funext fun s ↦ hψ_sp x s hx.le
      simp [ψ_t, h0]
    have hψ_sp_xx : ∀ x t, Rψ < |x| → ψ_xx x t = 0 := fun x t hx ↦ by
      have h1 : deriv (fun y ↦ ψ y t) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
        have hy' : (fun z ↦ ψ z t) =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
          exact hψ_sp z t hz.le
        simpa [deriv_const] using hy'.deriv_eq
      simpa [ψ_xx, deriv_const] using h1.deriv_eq
    have hnot_Icc_gt : ∀ x, x ∉ Set.Icc (-(Rψ + 1)) (Rψ + 1) → Rψ < |x| := fun x hx ↦ by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · exact (by linarith : Rψ < -x).trans_le (neg_le_abs x)
      · exact (by linarith : Rψ < x).trans_le (le_abs_self x)
    let Kψ : Set (ℝ × ℝ) := Set.Icc (-(Rψ + 1)) (Rψ + 1) ×ˢ Set.Icc 0 T
    have hKψ_cpt : IsCompact Kψ := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Ct, hCt⟩ := hKψ_cpt.exists_bound_of_continuousOn hψt_cont.continuousOn
    obtain ⟨Cxx, hCxx⟩ := hKψ_cpt.exists_bound_of_continuousOn hψxx_cont.continuousOn
    have hCt0 : 0 ≤ Ct := (abs_nonneg _).trans (by
      simpa [Real.norm_eq_abs] using hCt (0, 0) ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hT.le⟩⟩)
    have hCxx0 : 0 ≤ Cxx := (abs_nonneg _).trans (by
      simpa [Real.norm_eq_abs] using hCxx (0, 0) ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hT.le⟩⟩)
    have hmod_bd : ∀ y, 0 ≤ y → y ≤ M → |modΨ y| ≤ L * M := fun y hy0 hyM ↦ by
      have h1 := hmod 0 y hy0
      have h2 : modΨ y - modΨ 0 ≤ L * (y - 0) := h1.2
      rw [hmod0, sub_zero, sub_zero] at h1 h2
      rw [abs_of_nonneg h1.1]
      exact h2.trans (mul_le_mul_of_nonneg_left hyM hL_pos.le)
    have hint_p : ∀ t ∈ Set.Icc 0 T, ∀ (w : ℝ → ℝ), Integrable w → (∀ᵐ x, |w x| ≤ M) →
        Integrable (fun x ↦ w x * ψ_t x t + modΨ (w x) * ψ_xx x t) := fun t ht w hw hw_bd ↦ by
      have h1 : IntegrableOn (fun x ↦ w x * ψ_t x t + modΨ (w x) * ψ_xx x t)
          (Set.Icc (-(Rψ + 1)) (Rψ + 1)) := by
        refine (integrableOn_const (C := M * Ct + (|modΨ (-M)| + |modΨ M|) * Cxx)
            (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
        · exact ((hw.aestronglyMeasurable.mul (hψt_cont.comp
            (continuous_id.prodMk continuous_const)).aestronglyMeasurable).add
            ((hmod_cd.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable).mul
              (hψxx_cont.comp
                (continuous_id.prodMk continuous_const)).aestronglyMeasurable)).restrict
        · filter_upwards [ae_restrict_of_ae hw_bd] with x hx
          by_cases hxr : x ∈ Set.Icc (-(Rψ + 1)) (Rψ + 1)
          · have ht1 : |ψ_t x t| ≤ Ct := by simpa [Real.norm_eq_abs] using hCt (x, t) ⟨hxr, ht⟩
            have hx1 : |ψ_xx x t| ≤ Cxx := by simpa [Real.norm_eq_abs] using hCxx (x, t) ⟨hxr, ht⟩
            have hm1 : |modΨ (w x)| ≤ |modΨ (-M)| + |modΨ M| := by
              have hm_mono : Monotone modΨ := fun a b hab ↦ sub_nonneg.mp (hmod a b hab).1
              have hlo : modΨ (-M) ≤ modΨ (w x) := hm_mono (abs_le.mp hx).1
              have hhi : modΨ (w x) ≤ modΨ M := hm_mono (abs_le.mp hx).2
              rw [abs_le]
              constructor <;> linarith [neg_abs_le (modΨ (-M)), le_abs_self (modΨ M),
                abs_nonneg (modΨ (-M)), abs_nonneg (modΨ M)]
            rw [Real.norm_eq_abs]
            calc |w x * ψ_t x t + modΨ (w x) * ψ_xx x t|
                ≤ |w x| * |ψ_t x t| + |modΨ (w x)| * |ψ_xx x t| :=
                  (abs_add_le _ _).trans_eq (by simp [abs_mul])
              _ ≤ M * Ct + (|modΨ (-M)| + |modΨ M|) * Cxx := by gcongr
          · have hxr' := hnot_Icc_gt x hxr
            rw [Real.norm_eq_abs, hψ_sp_t x t hxr', hψ_sp_xx x t hxr', mul_zero, mul_zero,
              add_zero, abs_zero]
            positivity
      have h2 : IntegrableOn (fun x ↦ w x * ψ_t x t + modΨ (w x) * ψ_xx x t)
          (Set.Icc (-(Rψ + 1)) (Rψ + 1))ᶜ :=
        (integrableOn_zero (μ := volume) (s := (Set.Icc (-(Rψ + 1)) (Rψ + 1))ᶜ)).congr_fun
          (fun x hx ↦ by
            have hxr := hnot_Icc_gt x (by simpa using hx)
            simp [hψ_sp_t x t hxr, hψ_sp_xx x t hxr])
          measurableSet_Icc.compl
      rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-(Rψ + 1)) (Rψ + 1))]
      exact h1.union h2
    have hpt_t : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ ∫ x : ℝ,
        (uN (φ n) x t * ψ_t x t + modΨ (uN (φ n) x t) * ψ_xx x t)) atTop
        (𝓝 (∫ x : ℝ, (u_bar x t * ψ_t x t + modΨ (u_bar x t) * ψ_xx x t))) := fun t ht ↦ by
      have hint_sub : Tendsto (fun n ↦ ∫ x in Set.Icc (-(Rψ + 1)) (Rψ + 1),
          |uN (φ n) x t - u_bar x t|) atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc
            fun _ _ ↦ abs_nonneg _)
          (Eventually.of_forall fun n ↦ setIntegral_le_integral
            ((hu_int (φ n) t ht).1.sub (hu_bar_int t ht)).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _))
          (hu_bar_tend t ht)
      have hmod_tend := tendsto_setIntegral_abs_comp_sub hmod_cd.continuous
        (by positivity : 0 < Rψ + 1)
        (Eventually.of_forall fun n ↦ (hu_int (φ n) t ht).1.aestronglyMeasurable)
        (hu_bar_int t ht).aestronglyMeasurable
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
          rw [abs_of_nonneg (hu_bd (φ n) x t ht).1]; exact (hu_bd (φ n) x t ht).2)
        ((hu_bar_bd t ht).mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
        hint_sub
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hcomb : Tendsto (fun n ↦ Ct * (∫ x in Set.Icc (-(Rψ + 1)) (Rψ + 1),
            |uN (φ n) x t - u_bar x t|) +
          Cxx * (∫ x in Set.Icc (-(Rψ + 1)) (Rψ + 1),
            |modΨ (uN (φ n) x t) - modΨ (u_bar x t)|)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ Ct * ∫ x in Set.Icc (-(Rψ + 1)) (Rψ + 1),
            |uN (φ n) x t - u_bar x t|) atTop (𝓝 (Ct * 0)) :=
          tendsto_const_nhds.mul hint_sub
        have h2 : Tendsto (fun n ↦ Cxx * ∫ x in Set.Icc (-(Rψ + 1)) (Rψ + 1),
            |modΨ (uN (φ n) x t) - modΨ (u_bar x t)|) atTop (𝓝 (Cxx * 0)) :=
          tendsto_const_nhds.mul hmod_tend
        simpa only [mul_zero, add_zero] using h1.add h2
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun n ↦ ?_) hcomb
      have hI1 := hint_p t ht (fun x ↦ uN (φ n) x t) (hu_int (φ n) t ht).1
        (Eventually.of_forall fun x ↦ by
          rw [abs_of_nonneg (hu_bd (φ n) x t ht).1]; exact (hu_bd (φ n) x t ht).2)
      have hI2 := hint_p t ht (fun x ↦ u_bar x t) (hu_bar_int t ht)
        ((hu_bar_bd t ht).mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
      rw [Real.norm_eq_abs, ← integral_sub hI1 hI2]
      have hind_eq : ∫ x : ℝ, ((uN (φ n) x t * ψ_t x t + modΨ (uN (φ n) x t) * ψ_xx x t) -
            (u_bar x t * ψ_t x t + modΨ (u_bar x t) * ψ_xx x t)) =
          ∫ x in Set.Icc (-(Rψ + 1)) (Rψ + 1),
            ((uN (φ n) x t * ψ_t x t + modΨ (uN (φ n) x t) * ψ_xx x t) -
              (u_bar x t * ψ_t x t + modΨ (u_bar x t) * ψ_xx x t)) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Icc]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Set.Icc (-(Rψ + 1)) (Rψ + 1)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hxr := hnot_Icc_gt x hx
          simp [hψ_sp_t x t hxr, hψ_sp_xx x t hxr]
      rw [hind_eq, ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hi_a : IntegrableOn (fun x ↦ Ct * |uN (φ n) x t - u_bar x t|)
          (Set.Icc (-(Rψ + 1)) (Rψ + 1)) :=
        ((hu_int (φ n) t ht).1.sub (hu_bar_int t ht)).abs.integrableOn.const_mul Ct
      have hmod_lip : ∀ a b : ℝ, |modΨ a - modΨ b| ≤ L * |a - b| := fun a b ↦ by
        rcases le_total a b with hab | hba
        · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (hmod a b hab).1,
            abs_of_nonneg (sub_nonneg.mpr hab)]
          exact (hmod a b hab).2
        · rw [abs_of_nonneg (hmod b a hba).1, abs_of_nonneg (sub_nonneg.mpr hba)]
          exact (hmod b a hba).2
      have hi_b : IntegrableOn (fun x ↦ Cxx * |modΨ (uN (φ n) x t) - modΨ (u_bar x t)|)
          (Set.Icc (-(Rψ + 1)) (Rψ + 1)) := by
        have hae : AEStronglyMeasurable
            (fun x ↦ Cxx * |modΨ (uN (φ n) x t) - modΨ (u_bar x t)|)
            (volume.restrict (Set.Icc (-(Rψ + 1)) (Rψ + 1))) :=
          ((continuous_const.mul continuous_abs).comp_aestronglyMeasurable
            ((hmod_cd.continuous.comp_aestronglyMeasurable
              (hu_int (φ n) t ht).1.aestronglyMeasurable).sub
              (hmod_cd.continuous.comp_aestronglyMeasurable
                (hu_bar_int t ht).aestronglyMeasurable))).restrict
        refine (((hu_int (φ n) t ht).1.sub (hu_bar_int t ht)).abs.integrableOn.const_mul
          (Cxx * L)).mono' hae (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCxx0 (abs_nonneg _)), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hmod_lip _ _) hCxx0
      refine (setIntegral_mono_on ?_ (hi_a.add hi_b) measurableSet_Icc fun x hx ↦ ?_).trans ?_
      · exact ((hI1.sub hI2).norm).integrableOn
      · have ht1 : |ψ_t x t| ≤ Ct := by simpa [Real.norm_eq_abs] using hCt (x, t) ⟨hx, ht⟩
        have hx1 : |ψ_xx x t| ≤ Cxx := by simpa [Real.norm_eq_abs] using hCxx (x, t) ⟨hx, ht⟩
        rw [Real.norm_eq_abs]
        have hsplit : (uN (φ n) x t * ψ_t x t + modΨ (uN (φ n) x t) * ψ_xx x t) -
            (u_bar x t * ψ_t x t + modΨ (u_bar x t) * ψ_xx x t) =
            (uN (φ n) x t - u_bar x t) * ψ_t x t +
            (modΨ (uN (φ n) x t) - modΨ (u_bar x t)) * ψ_xx x t := by ring
        rw [hsplit]
        calc |(uN (φ n) x t - u_bar x t) * ψ_t x t +
              (modΨ (uN (φ n) x t) - modΨ (u_bar x t)) * ψ_xx x t|
            ≤ |(uN (φ n) x t - u_bar x t) * ψ_t x t| +
              |(modΨ (uN (φ n) x t) - modΨ (u_bar x t)) * ψ_xx x t| := abs_add_le _ _
          _ = |uN (φ n) x t - u_bar x t| * |ψ_t x t| +
              |modΨ (uN (φ n) x t) - modΨ (u_bar x t)| * |ψ_xx x t| := by simp [abs_mul]
          _ ≤ |uN (φ n) x t - u_bar x t| * Ct +
              |modΨ (uN (φ n) x t) - modΨ (u_bar x t)| * Cxx := by gcongr
          _ = Ct * |uN (φ n) x t - u_bar x t| +
              Cxx * |modΨ (uN (φ n) x t) - modΨ (u_bar x t)| := by ring
      · dsimp only [Pi.add_apply]
        rw [integral_add hi_a hi_b, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]
    have htend_int : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x : ℝ,
          (uN (φ n) x t * ψ_t x t + modΨ (uN (φ n) x t) * ψ_xx x t)) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, ∫ x : ℝ,
          (u_bar x t * ψ_t x t + modΨ (u_bar x t) * ψ_xx x t))) := by
      rw [intervalIntegral.integral_of_le hT.le]
      simp_rw [intervalIntegral.integral_of_le hT.le]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ ↦ (2 * Rψ + 2) * (M * Ct + L * M * Cxx)) ?_
        ((continuous_const :
          Continuous fun _ : ℝ ↦
            (2 * Rψ + 2) * (M * Ct + L * M * Cxx)).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) ?_ ?_
      · intro n
        dsimp only [uN]
        rw [← Set.uIoc_of_le hT.le]
        exact uScheme_test_integral_aestronglyMeasurable modΨ hL hT v₀ hψt_cont
          hψxx_cont hψ_sp_t hψ_sp_xx (φ n)
      · intro n
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
        have ht' : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
        have hI1 := hint_p t ht' (fun x ↦ uN (φ n) x t) (hu_int (φ n) t ht').1
          (Eventually.of_forall fun x ↦ by
            rw [abs_of_nonneg (hu_bd (φ n) x t ht').1]; exact (hu_bd (φ n) x t ht').2)
        have hind_eq : ∫ x : ℝ, (uN (φ n) x t * ψ_t x t + modΨ (uN (φ n) x t) * ψ_xx x t) =
            ∫ x in Set.Icc (-(Rψ + 1)) (Rψ + 1),
              (uN (φ n) x t * ψ_t x t + modΨ (uN (φ n) x t) * ψ_xx x t) := by
          rw [← MeasureTheory.integral_indicator measurableSet_Icc]
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ Set.Icc (-(Rψ + 1)) (Rψ + 1)
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx]
            have hxr := hnot_Icc_gt x hx
            simp [hψ_sp_t x t hxr, hψ_sp_xx x t hxr]
        rw [hind_eq]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        have hconst_le : ∫ x in Set.Icc (-(Rψ + 1)) (Rψ + 1),
              ‖uN (φ n) x t * ψ_t x t + modΨ (uN (φ n) x t) * ψ_xx x t‖ ≤
            ∫ _ in Set.Icc (-(Rψ + 1)) (Rψ + 1), (M * Ct + L * M * Cxx) := by
          refine setIntegral_mono_on (hI1.norm.integrableOn)
            (integrableOn_const (C := M * Ct + L * M * Cxx)
              (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x hx ↦ ?_
          have ht1 : |ψ_t x t| ≤ Ct := by simpa [Real.norm_eq_abs] using hCt (x, t) ⟨hx, ht'⟩
          have hx1 : |ψ_xx x t| ≤ Cxx := by simpa [Real.norm_eq_abs] using hCxx (x, t) ⟨hx, ht'⟩
          have hbd_u := hu_bd (φ n) x t ht'
          have hbm := hmod_bd _ hbd_u.1 hbd_u.2
          rw [Real.norm_eq_abs]
          calc |uN (φ n) x t * ψ_t x t + modΨ (uN (φ n) x t) * ψ_xx x t|
              ≤ |uN (φ n) x t| * |ψ_t x t| + |modΨ (uN (φ n) x t)| * |ψ_xx x t| :=
                (abs_add_le _ _).trans_eq (by simp [abs_mul])
            _ ≤ M * Ct + L * M * Cxx := by
                rw [abs_of_nonneg hbd_u.1]
                exact add_le_add (mul_le_mul hbd_u.2 ht1 (abs_nonneg _) hM0)
                  (mul_le_mul hbm hx1 (abs_nonneg _) (mul_nonneg hL_pos.le hM0))
        refine hconst_le.trans_eq ?_
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        ring
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
        exact hpt_t t ⟨ht.1.le, ht.2⟩
    have h0_lim : Tendsto (fun n ↦ (∫ t in (0 : ℝ)..T, ∫ x : ℝ,
          (uN (φ n) x t * ψ_t x t + modΨ (uN (φ n) x t) * ψ_xx x t)) +
        ∫ x : ℝ, u₀ x * ψ x 0) atTop (𝓝 0) :=
      (discrete_pde_approx_tendsto hmod0 hL hT hmod hu₀_cd hu₀_nn hu₀_le
        hu₀_supp hψ_orig).comp hφ.tendsto_atTop
    have hbar_mod_eq : (∫ t in (0 : ℝ)..T, ∫ x : ℝ,
          (u_bar x t * ψ_t x t + modΨ (u_bar x t) * ψ_xx x t)) +
        ∫ x : ℝ, u₀ x * ψ x 0 = 0 :=
      tendsto_nhds_unique (htend_int.add tendsto_const_nhds) h0_lim
    have hswap : ∫ t in (0 : ℝ)..T, ∫ x : ℝ,
          (u_bar x t * ψ_t x t + modΨ (u_bar x t) * ψ_xx x t) =
        ∫ t in (0 : ℝ)..T, ∫ x : ℝ, (u_bar x t * ψ_t x t + Ψ (u_bar x t) * ψ_xx x t) := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hu_bar_bd t ⟨ht.1.le, ht.2⟩] with x hx
      rw [hmod_eq (u_bar x t) hx]
    rw [← hswap]
    exact hbar_mod_eq
  refine ⟨u_bar, ⟨hu_bar_int, hu_bar_cont, ⟨M, fun t ht ↦ (hu_bar_bd t ht).mono fun x hx ↦
    abs_le.mpr ⟨by linarith [hx.1], hx.2⟩⟩, hpde⟩, hv_bar_eq⟩

end DistributionalLimit

end PorousMedium
