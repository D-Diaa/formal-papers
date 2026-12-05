/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaZeroCorrelation.MontgomeryContour

/-!
# Conditional `L^2([0, T])` Comparison for Montgomery's Explicit Formula

This module defines the arithmetic main term `montgomeryExplicitMain` (`M_x(t)`) in Montgomery's
explicit formula, establishes exact primitives and interval integrability for `(Real.log t) ^ 2`
and the squared explicit-formula error on `[0, T]`, bounds the exterior `L^2` tail of
`montgomeryZeroSum` on `ℝ \ (0, T]` unconditionally via unit-shell zero-count estimates, and proves
Montgomery's conditional `L^2([0, T])` explicit-formula comparison under `RiemannHypothesis`.

## Main declarations

* `RiemannZeta.PairCorrelation.montgomeryExplicitMain`,
  `RiemannZeta.PairCorrelation.montgomeryExplicitMain_def`,
  `RiemannZeta.PairCorrelation.montgomeryExplicitMain_zero_left`
* `RiemannZeta.PairCorrelation.intervalIntegrable_log_sq_zero`,
  `RiemannZeta.PairCorrelation.integral_log_sq_zero`,
  `RiemannZeta.PairCorrelation.intervalIntegrable_norm_montgomeryExplicitMain_sq`,
  `RiemannZeta.PairCorrelation.intervalIntegrable_montgomeryExplicitError_sq`
* `RiemannZeta.PairCorrelation.integrable_norm_montgomeryZeroSum_sq`,
`RiemannZeta.PairCorrelation.exists_abs_integral_norm_montgomeryZeroSum_sq_sub_intervalIntegral_le`
* `RiemannZeta.PairCorrelation.exists_montgomery_explicit_l2_bound`,
  `RiemannZeta.PairCorrelation.exists_montgomery_explicit_l2_div_bound`,
  `RiemannZeta.PairCorrelation.tendsto_sup_montgomery_explicit_l2_div`
-/

public section

open Complex Real Filter Finset MeasureTheory
open scoped Topology ArithmeticFunction

namespace RiemannZeta.PairCorrelation

/-! ## Section 1: Arithmetic Main Term and `(Real.log t) ^ 2` Integrals -/

/-- Arithmetic main term `M_x(t) = 2π x⁻¹ L(t) - D_x(t)` in Montgomery's `L^2([0, T])`
explicit-formula comparison. -/
noncomputable def montgomeryExplicitMain (x t : ℝ) : ℂ :=
  ((2 * Real.pi * x⁻¹ * logScale t : ℝ) : ℂ) - montgomeryDirichletSum x t

/-- Definitional unfolding of `montgomeryExplicitMain`. -/
theorem montgomeryExplicitMain_def (x t : ℝ) :
    montgomeryExplicitMain x t =
      ((2 * Real.pi * x⁻¹ * logScale t : ℝ) : ℂ) - montgomeryDirichletSum x t := by rfl

/-- `montgomeryExplicitMain 0 t` vanishes by totalized inversion and division. -/
@[simp, grind =]
theorem montgomeryExplicitMain_zero_left (t : ℝ) : montgomeryExplicitMain 0 t = 0 := by
  simp [montgomeryExplicitMain_def]

private lemma hasDerivAt_mul_log_sq_prim {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ u * ((Real.log u) ^ 2 - 2 * Real.log u + 2))
      ((Real.log t) ^ 2) t := by
  have hd_log : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have hd_in : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ 2 - 2 * Real.log u + 2)
      (2 * Real.log t * t⁻¹ - 2 * t⁻¹) t := by
    simpa using (((hd_log.pow 2).sub (hd_log.const_mul 2)).add_const (2 : ℝ))
  refine ((hasDerivAt_id' t).mul hd_in).congr_deriv ?_
  field_simp [ht.ne']; ring

private lemma tendsto_mul_log_sq_prim_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ t * ((Real.log t) ^ 2 - 2 * Real.log t + 2)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t * (Real.log t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hsq := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).pow 2
    rw [zero_pow two_ne_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ht.le]; norm_num; ring
  have h2 := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).const_mul 2
  have h3 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ 2 * t) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := (h1.sub h2).add h3
  simp only [mul_zero, sub_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _; simp only [Real.rpow_one]; ring

/-- Interval integrability of `(Real.log t) ^ 2` on `0..b` for `0 ≤ b`. -/
theorem intervalIntegrable_log_sq_zero (b : ℝ) (hb : 0 ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ 2) volume 0 b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else t * ((Real.log t) ^ 2 - 2 * Real.log t + 2)
  have hg_lim0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_mul_log_sq_prim_nhdsGT_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [g, not_le.mpr ht]
  have hcont : ContinuousOn g (Set.uIcc 0 b) := by
    rw [Set.uIcc_of_le hb]; intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hnhds : 𝓝[Set.Icc 0 b] (0 : ℝ) ≤ 𝓝[{0}] 0 ⊔ 𝓝[>] 0 := fun s hs ↦ by
        obtain ⟨h_eq, h_gt⟩ := Filter.mem_sup.mp hs
        rw [mem_nhdsWithin_iff_eventually] at h_eq h_gt ⊢
        filter_upwards [h_eq, h_gt] with u hu_eq hu_gt hu_Icc
        exact (eq_or_lt_of_le hu_Icc.1).elim (fun h ↦ hu_eq h.symm) hu_gt
      rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
      refine (tendsto_sup.mpr ⟨?_, hg_lim0⟩).mono_left hnhds
      rw [nhdsWithin_singleton]; simpa [g] using tendsto_pure_nhds g 0
    · exact ((hasDerivAt_mul_log_sq_prim ht_pos).continuousAt.congr_of_eventuallyEq
        ((eventually_gt_nhds ht_pos).mono fun u hu ↦ by simp [g, not_le.mpr hu])).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (min 0 b) (max 0 b), HasDerivAt g ((Real.log t) ^ 2) t := by
    rw [min_eq_left hb, max_eq_right hb]; intro t ht
    exact (hasDerivAt_mul_log_sq_prim ht.1).congr_of_eventuallyEq
      ((eventually_gt_nhds ht.1).mono fun u hu ↦ by simp [g, not_le.mpr hu])
  exact intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont hderiv fun _ _ ↦ sq_nonneg _

/-- Exact evaluation `∫_0^T (log t)^2 dt = T * ((log T)^2 - 2 log T + 2)` for `0 < T`. -/
theorem integral_log_sq_zero {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, (Real.log t) ^ 2 = T * ((Real.log T) ^ 2 - 2 * Real.log T + 2) := by
  let f : ℝ → ℝ := fun t ↦ t * ((Real.log t) ^ 2 - 2 * Real.log t + 2)
  have hlimT : Tendsto f (𝓝[<] T) (𝓝 (T * ((Real.log T) ^ 2 - 2 * Real.log T + 2))) :=
    (hasDerivAt_mul_log_sq_prim hT).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT
    (fun _ ht ↦ hasDerivAt_mul_log_sq_prim ht.1) (intervalIntegrable_log_sq_zero T hT.le)
    tendsto_mul_log_sq_prim_nhdsGT_zero hlimT, sub_zero]

private lemma two_pi_mul_inv_mul_logScale (x t : ℝ) :
    2 * Real.pi * x⁻¹ * logScale t = x⁻¹ * Real.log t := by
  rw [logScale_def]; have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  field_simp [h2pi]

/-- Interval integrability of `‖montgomeryExplicitMain x t‖ ^ 2` on `0..T` for `0 ≤ T` and `0 < x`.
-/
theorem intervalIntegrable_norm_montgomeryExplicitMain_sq {T x : ℝ} (hT : 0 ≤ T) (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ ↦ ‖montgomeryExplicitMain x t‖ ^ 2) volume 0 T := by
  have hint_d : IntervalIntegrable
      (fun t : ℝ ↦ 2 * ‖montgomeryDirichletSum x t‖ ^ 2) volume 0 T :=
    (continuous_const.mul ((continuous_montgomeryDirichletSum hx).norm.pow 2)).intervalIntegrable
      0 T
  have hint_maj := hint_d.add ((intervalIntegrable_log_sq_zero T hT).const_mul (2 * (x⁻¹) ^ 2))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hint_maj ⊢
  have hmeas : Measurable fun t : ℝ ↦ ‖montgomeryExplicitMain x t‖ ^ 2 := by
    have hm1 : Measurable fun t : ℝ ↦ ((2 * Real.pi * x⁻¹ * logScale t : ℝ) : ℂ) := by
      simp_rw [two_pi_mul_inv_mul_logScale]
      exact Complex.continuous_ofReal.measurable.comp (measurable_const.mul Real.measurable_log)
    exact ((hm1.sub (continuous_montgomeryDirichletSum hx).measurable).norm).pow_const 2
  refine hint_maj.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), montgomeryExplicitMain_def, two_pi_mul_inv_mul_logScale]
  have htri : ‖((x⁻¹ * Real.log t : ℝ) : ℂ) - montgomeryDirichletSum x t‖ ≤
      |x⁻¹ * Real.log t| + ‖montgomeryDirichletSum x t‖ :=
    (norm_sub_le _ _).trans_eq (by rw [Complex.norm_real, Real.norm_eq_abs])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have habs : |x⁻¹ * Real.log t| ^ 2 = (x⁻¹) ^ 2 * (Real.log t) ^ 2 := by rw [sq_abs, mul_pow]
  nlinarith [sq_nonneg (‖montgomeryDirichletSum x t‖ - |x⁻¹ * Real.log t|)]

/-- Interval integrability on `0..T` of the squared explicit-formula error
`‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2` for `0 ≤ T` and `0 < x`. -/
theorem intervalIntegrable_montgomeryExplicitError_sq {T x : ℝ} (hT : 0 ≤ T) (hx : 0 < x) :
    IntervalIntegrable
      (fun t : ℝ ↦ ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2) volume 0 T := by
  have hint_z : IntervalIntegrable (fun t : ℝ ↦ 2 * ‖montgomeryZeroSum T x t‖ ^ 2) volume 0 T :=
    (continuous_const.mul ((continuous_montgomeryZeroSum T hx).norm.pow 2)).intervalIntegrable 0 T
  have hint_maj :=
    hint_z.add ((intervalIntegrable_norm_montgomeryExplicitMain_sq hT hx).const_mul 2)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hint_maj ⊢
  have hmeas : Measurable fun t : ℝ ↦
      ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2 := by
    have hm_main : Measurable (montgomeryExplicitMain x) := by
      unfold montgomeryExplicitMain; simp_rw [two_pi_mul_inv_mul_logScale]
      exact (Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul Real.measurable_log)).sub
          (continuous_montgomeryDirichletSum hx).measurable
    exact (((continuous_montgomeryZeroSum T hx).measurable.sub hm_main).norm).pow_const 2
  refine hint_maj.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le (montgomeryZeroSum T x t) (montgomeryExplicitMain x t)) 2
  nlinarith [sq_nonneg (‖montgomeryZeroSum T x t‖ - ‖montgomeryExplicitMain x t‖)]

/-! ## Section 2: Unit-Shell Zero-Count Bounds and Exterior `L^2` Tail of `montgomeryZeroSum` -/

private lemma integrable_one_add_sq_rpow_neg_three_fourths :
    Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) volume := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2)
    (by simp [Module.finrank_self]; norm_num)
  exact h.congr (Eventually.of_forall fun u ↦ by
    simp only [Real.norm_eq_abs, sq_abs]; congr 1; norm_num)

private lemma norm_zeroSum_term {x : ℝ} (hx : 0 < x) (a b : ℝ) (m : ℕ) :
    ‖(m : ℂ) * (x : ℂ) ^ ((a : ℂ) * I) * (2 / (1 + (b : ℂ) ^ 2))‖ =
      2 * (m : ℝ) * (1 + b ^ 2)⁻¹ := by
  have hpow : ‖(x : ℂ) ^ ((a : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
  have hden : ‖(1 : ℂ) + (b : ℂ) ^ 2‖ = 1 + b ^ 2 := by
    rw [show (1 : ℂ) + (b : ℂ) ^ 2 = ((1 + b ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, norm_mul, Complex.norm_natCast, hpow, mul_one, norm_div, Complex.norm_ofNat, hden]
  ring

/-- Global `L^2(ℝ)` integrability of `t ↦ ‖montgomeryZeroSum T x t‖ ^ 2` for `0 < x`. -/
theorem integrable_norm_montgomeryZeroSum_sq (T : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ ‖montgomeryZeroSum T x t‖ ^ 2) volume := by
  set S : Finset ℂ := zetaZerosIoc T
  set B : ℝ := ∑ ρ ∈ S, 2 * (zeroMultiplicity ρ : ℝ)
  have hpoint : ∀ t : ℝ, ‖montgomeryZeroSum T x t‖ ≤
      ∑ ρ ∈ S, 2 * (zeroMultiplicity ρ : ℝ) * (1 + (t - ρ.im) ^ 2)⁻¹ := fun t ↦ by
    rw [montgomeryZeroSum_def]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun ρ _ ↦
      norm_zeroSum_term hx (ρ.im - t) (t - ρ.im) (zeroMultiplicity ρ))
  have hB : ∀ t : ℝ, ‖montgomeryZeroSum T x t‖ ≤ B := fun t ↦
    (hpoint t).trans (sum_le_sum fun ρ _ ↦ mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (t - ρ.im)])))
  have hsum_int : Integrable
      (fun t : ℝ ↦ ∑ ρ ∈ S, 2 * (zeroMultiplicity ρ : ℝ) * (1 + (t - ρ.im) ^ 2)⁻¹) volume := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons ρ s hρ ih =>
      simp_rw [sum_cons]
      exact ((integrable_inv_one_add_sq.comp_sub_right ρ.im).const_mul _).add ih
  refine (hsum_int.const_mul B).mono'
    ((continuous_montgomeryZeroSum T hx).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul (hB t) (hpoint t) (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma exists_zeroCount_unit_shell_le :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a → zeroCount (a + 1) - zeroCount a ≤ C * Real.log (a + 2) := by
  obtain ⟨C₀, hC₀_pos, hO⟩ := zeroCount_unit_diff_isBigO_logScale.exists_pos
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hO
  obtain ⟨B₀, hB₀⟩ := hO
  set B : ℝ := max B₀ 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := max (C₀ / (2 * Real.pi)) (zeroCount (B + 1) / Real.log 2) + 1
  refine ⟨C, by positivity, fun a ha ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log (a + 2) := Real.log_le_log zero_lt_two (by linarith)
  have hlog_pos : 0 < Real.log (a + 2) := hlog2.trans_le hlog_ge
  by_cases haB : a ≤ B
  · calc zeroCount (a + 1) - zeroCount a
        ≤ zeroCount (B + 1) := (sub_le_self _ (zeroCount_nonneg a)).trans
            (zeroCount_mono (by linarith))
      _ ≤ (zeroCount (B + 1) / Real.log 2) * Real.log (a + 2) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
            exact mul_le_mul_of_nonneg_left hlog_ge (zeroCount_nonneg _)
      _ ≤ C * Real.log (a + 2) :=
            mul_le_mul_of_nonneg_right
              ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) hlog_pos.le
  · push Not at haB
    have h1 := hB₀ a ((le_max_left B₀ 2).trans haB.le)
    have ha2 : 2 ≤ a := (le_max_right B₀ 2).trans haB.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (logScale_nonneg (by linarith)),
      logScale_def] at h1
    calc zeroCount (a + 1) - zeroCount a
        ≤ C₀ * (Real.log a / (2 * Real.pi)) := (le_abs_self _).trans h1
      _ ≤ (C₀ / (2 * Real.pi)) * Real.log (a + 2) := by
            rw [mul_div_assoc', mul_div_right_comm]
            exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
              (by positivity)
      _ ≤ C * Real.log (a + 2) :=
            mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) hlog_pos.le

private lemma log_add_two_div_one_add_sq_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    Real.log ((k : ℝ) + 2) * (1 + (u + (k : ℝ)) ^ 2)⁻¹ ≤
      64 * (1 + u ^ 2) ^ (-(3 / 8 : ℝ)) * ((k : ℝ) + 1) ^ (-(9 / 8 : ℝ)) := by
  set v : ℝ := u + (k : ℝ) + 2
  have hv_pos : 0 < v := by positivity
  have h1 : Real.log ((k : ℝ) + 2) ≤ 8 * v ^ (1 / 8 : ℝ) := by
    have hv8_pos : 0 < v ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hv_pos _
    have hlog_v : Real.log v = 8 * Real.log (v ^ (1 / 8 : ℝ)) := by
      rw [Real.log_rpow hv_pos]; ring
    exact (Real.log_le_log (by positivity) (by dsimp [v]; linarith)).trans
      (hlog_v.trans_le (by linarith [Real.log_le_sub_one_of_pos hv8_pos]))
  have h2 : (1 + u ^ 2) ^ (3 / 8 : ℝ) ≤ v ^ (3 / 4 : ℝ) := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hle : 1 + u ^ 2 ≤ v ^ 2 := by
      have : (u + 2) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by positivity) (by dsimp [v]; linarith) 2
      nlinarith
    calc (1 + u ^ 2) ^ (3 / 8 : ℝ) ≤ (v ^ 2) ^ (3 / 8 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = v ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv_pos.le]; congr 1; norm_num
  have h3 : ((k : ℝ) + 1) ^ (9 / 8 : ℝ) ≤ v ^ (9 / 8 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by dsimp [v]; linarith) (by positivity)
  have hprod : Real.log ((k : ℝ) + 2) *
      ((1 + u ^ 2) ^ (3 / 8 : ℝ) * ((k : ℝ) + 1) ^ (9 / 8 : ℝ)) ≤
      64 * (1 + (u + (k : ℝ)) ^ 2) := by
    have hv_sum : v ^ (1 / 8 : ℝ) * (v ^ (3 / 4 : ℝ) * v ^ (9 / 8 : ℝ)) = v ^ 2 := by
      rw [← Real.rpow_add hv_pos, ← Real.rpow_add hv_pos,
        show (1 / 8 : ℝ) + (3 / 4 + 9 / 8) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hv_sq : v ^ 2 ≤ 8 * (1 + (u + (k : ℝ)) ^ 2) := by
      dsimp only [v]; nlinarith [sq_nonneg (u + (k : ℝ)), sq_nonneg (u + (k : ℝ) - 2)]
    calc Real.log ((k : ℝ) + 2) * ((1 + u ^ 2) ^ (3 / 8 : ℝ) * ((k : ℝ) + 1) ^ (9 / 8 : ℝ))
        ≤ (8 * v ^ (1 / 8 : ℝ)) * (v ^ (3 / 4 : ℝ) * v ^ (9 / 8 : ℝ)) :=
            mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
              (by positivity) (by positivity)
      _ = 8 * v ^ 2 := by rw [mul_assoc, hv_sum]
      _ ≤ 64 * (1 + (u + (k : ℝ)) ^ 2) := by linarith
  have hp_pos : 0 < (1 + u ^ 2) ^ (3 / 8 : ℝ) * ((k : ℝ) + 1) ^ (9 / 8 : ℝ) := by positivity
  have hq_pos : 0 < 1 + (u + (k : ℝ)) ^ 2 := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), mul_assoc (64 : ℝ),
    ← mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hq_pos hp_pos]
  linarith

private lemma summable_add_one_rpow_neg_nine_eighths :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(9 / 8 : ℝ)) := by
  have hs := (Real.summable_nat_rpow_inv (p := 9 / 8)).mpr (by norm_num)
  refine (hs.comp_injective Nat.succ_injective).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]; rw [Nat.cast_succ, Real.rpow_neg (by positivity)]

private noncomputable def seriesNineEighths : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(9 / 8 : ℝ))

private lemma seriesNineEighths_nonneg : 0 ≤ seriesNineEighths :=
  tsum_nonneg fun _ ↦ by positivity

private lemma sum_zetaZerosIoc_filter_gt_le {C_sh : ℝ} (hC_sh : 0 < C_sh)
    (hsh : ∀ a : ℝ, 0 ≤ a → zeroCount (a + 1) - zeroCount a ≤ C_sh * Real.log (a + 2))
    (A B u M : ℝ) (hA : 0 ≤ A) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hlog : ∀ k : ℕ, Real.log (A + (k : ℝ) + 2) ≤ M * Real.log ((k : ℝ) + 2))
    {w : ℂ → ℝ} (hw_nn : ∀ ρ, 0 ≤ w ρ)
    (hw_le : ∀ k : ℕ, ∀ ρ ∈ (zetaZerosIoc (A + (k : ℝ) + 1)).filter (fun ρ ↦ A + (k : ℝ) < ρ.im),
      w ρ ≤ 2 * (zeroMultiplicity ρ : ℝ) * (1 + (u + (k : ℝ)) ^ 2)⁻¹) :
    (∑ ρ ∈ (zetaZerosIoc B).filter (fun ρ ↦ A < ρ.im), w ρ) ≤
      128 * C_sh * seriesNineEighths * M * (1 + u ^ 2) ^ (-(3 / 8 : ℝ)) := by
  by_cases hAB : B ≤ A
  · have hemp : (zetaZerosIoc B).filter (fun ρ ↦ A < ρ.im) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ρ hρ hgt ↦ by linarith [(mem_zetaZerosIoc.mp hρ).2.2]
    rw [hemp, sum_empty]; have := seriesNineEighths_nonneg; positivity
  push Not at hAB
  set N : ℕ := ⌈B - A⌉₊
  let shell : ℕ → Finset ℂ := fun k ↦
    (zetaZerosIoc (A + (k : ℝ) + 1)).filter (fun ρ ↦ A + (k : ℝ) < ρ.im)
  have hsub : (zetaZerosIoc B).filter (fun ρ ↦ A < ρ.im) ⊆ (Finset.range N).biUnion shell := by
    intro ρ hρ; rw [Finset.mem_filter] at hρ; obtain ⟨hζ, _, hleB⟩ := mem_zetaZerosIoc.mp hρ.1
    have hd_pos : 0 < ρ.im - A := sub_pos.mpr hρ.2
    have hceil_pos : 1 ≤ ⌈ρ.im - A⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hd_pos).ne'
    have hceil_le : ⌈ρ.im - A⌉₊ ≤ N := Nat.ceil_mono (by linarith)
    let k : ℕ := ⌈ρ.im - A⌉₊ - 1
    have hk_cast : (k : ℝ) + 1 = (⌈ρ.im - A⌉₊ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hceil_pos
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_filter.mpr ⟨mem_zetaZerosIoc.mpr ⟨hζ, by linarith,
      by linarith [Nat.le_ceil (ρ.im - A)]⟩, by linarith [Nat.ceil_lt_add_one hd_pos.le]⟩
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint shell := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun ρ h₁ h₂ ↦ by
      rw [Finset.mem_filter] at h₁ h₂
      have hi₁ := (mem_zetaZerosIoc.mp h₁.1).2.2; have hi₂ := (mem_zetaZerosIoc.mp h₂.1).2.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [h₂.2]
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [h₁.2]
  have hshell_bd : ∀ k : ℕ, (∑ ρ ∈ shell k, w ρ) ≤
      (128 * C_sh * M * (1 + u ^ 2) ^ (-(3 / 8 : ℝ))) * ((k : ℝ) + 1) ^ (-(9 / 8 : ℝ)) := fun k ↦ by
    have hcnt := (zeroCount_sub_eq_sum_Ioc (T₁ := A + k) (T₂ := A + k + 1) (by linarith)).symm
    calc ∑ ρ ∈ shell k, w ρ
        ≤ ∑ ρ ∈ shell k, (2 * (1 + (u + (k : ℝ)) ^ 2)⁻¹) * (zeroMultiplicity ρ : ℝ) :=
            sum_le_sum fun ρ hρ ↦ by linarith [hw_le k ρ hρ]
      _ = 2 * (1 + (u + (k : ℝ)) ^ 2)⁻¹ *
            (zeroCount (A + (k : ℝ) + 1) - zeroCount (A + (k : ℝ))) := by rw [← mul_sum, hcnt]
      _ ≤ 2 * (1 + (u + (k : ℝ)) ^ 2)⁻¹ * (C_sh * (M * Real.log ((k : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left
              ((hsh (A + k) (by positivity)).trans
                (mul_le_mul_of_nonneg_left (hlog k) hC_sh.le)) (by positivity)
      _ = 2 * C_sh * M * (Real.log ((k : ℝ) + 2) * (1 + (u + (k : ℝ)) ^ 2)⁻¹) := by ring
      _ ≤ 2 * C_sh * M * (64 * (1 + u ^ 2) ^ (-(3 / 8 : ℝ)) * ((k : ℝ) + 1) ^ (-(9 / 8 : ℝ))) :=
            mul_le_mul_of_nonneg_left (log_add_two_div_one_add_sq_le hu k) (by positivity)
      _ = (128 * C_sh * M * (1 + u ^ 2) ^ (-(3 / 8 : ℝ))) * ((k : ℝ) + 1) ^ (-(9 / 8 : ℝ)) := by
            ring
  calc ∑ ρ ∈ (zetaZerosIoc B).filter (fun ρ ↦ A < ρ.im), w ρ
      ≤ ∑ ρ ∈ (Finset.range N).biUnion shell, w ρ :=
          sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ ↦ hw_nn ρ
    _ = ∑ k ∈ Finset.range N, ∑ ρ ∈ shell k, w ρ := Finset.sum_biUnion hdisj
    _ ≤ (128 * C_sh * M * (1 + u ^ 2) ^ (-(3 / 8 : ℝ))) *
          ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-(9 / 8 : ℝ)) := by
          rw [mul_sum]; exact sum_le_sum fun k _ ↦ hshell_bd k
    _ ≤ (128 * C_sh * M * (1 + u ^ 2) ^ (-(3 / 8 : ℝ))) * seriesNineEighths :=
          mul_le_mul_of_nonneg_left
            (summable_add_one_rpow_neg_nine_eighths.sum_le_tsum _ fun _ _ ↦ by positivity)
            (by positivity)
    _ = 128 * C_sh * seriesNineEighths * M * (1 + u ^ 2) ^ (-(3 / 8 : ℝ)) := by ring

private noncomputable def conjZeroSum (Y x t : ℝ) : ℂ :=
  ∑ ρ ∈ zetaZerosIoc Y, (zeroMultiplicity ρ : ℂ) *
    (x : ℂ) ^ (((-ρ.im - t : ℝ) : ℂ) * I) * (2 / (1 + ((t + ρ.im : ℝ) : ℂ) ^ 2))

private lemma exists_zeroSum_shell_bounds :
    ∃ C : ℝ, 0 < C ∧
      (∀ B x : ℝ, 0 < x → ∀ t : ℝ, t ≤ 0 →
        ‖montgomeryZeroSum B x t‖ ≤ C * (1 + t ^ 2) ^ (-(3 / 8 : ℝ))) ∧
      (∀ B x : ℝ, 0 < x → ∀ t : ℝ, 0 ≤ t →
        ‖conjZeroSum B x t‖ ≤ C * (1 + t ^ 2) ^ (-(3 / 8 : ℝ))) ∧
      (∀ B x : ℝ, 0 < x → ∀ t ∈ Set.Icc (0 : ℝ) 2, ‖montgomeryZeroSum B x t‖ ≤ C) ∧
      (∀ T : ℝ, 10 ≤ T → ∀ B : ℝ, T ≤ B → ∀ x : ℝ, 0 < x → ∀ t : ℝ, t ≤ T →
        ‖montgomeryZeroSum B x t - montgomeryZeroSum T x t‖ ≤
          C * Real.log T * (1 + (T - t) ^ 2) ^ (-(3 / 8 : ℝ))) := by
  obtain ⟨C_sh, hC_sh, hsh⟩ := exists_zeroCount_unit_shell_le
  have hS₉ := seriesNineEighths_nonneg
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set M₃ : ℝ := Real.log 5 / Real.log 2 + 1
  set M_T : ℝ := 2 / Real.log 2 + 1
  set C₀ : ℝ := 128 * C_sh * seriesNineEighths
  set C : ℝ := max (max (C₀ + 1) (2 * zeroCount 3 + C₀ * M₃)) (C₀ * M_T)
  refine ⟨C, by positivity, ?_, ?_, ?_, ?_⟩
  · intro B x hx t ht
    have hfilt : (zetaZerosIoc B).filter (fun ρ ↦ (0 : ℝ) < ρ.im) = zetaZerosIoc B :=
      Finset.filter_eq_self.mpr fun ρ hρ ↦ (mem_zetaZerosIoc.mp hρ).2.1
    have hbd := sum_zetaZerosIoc_filter_gt_le hC_sh hsh 0 B (-t) 1 le_rfl (neg_nonneg.mpr ht)
      zero_le_one (fun k ↦ by simp)
      (w := fun ρ ↦ 2 * (zeroMultiplicity ρ : ℝ) * (1 + (t - ρ.im) ^ 2)⁻¹)
      (fun _ ↦ by positivity) (fun k ρ hρ ↦ by
        have hsq : (-t + (k : ℝ)) ^ 2 ≤ (t - ρ.im) ^ 2 := by nlinarith [(Finset.mem_filter.mp hρ).2]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by positivity))
    rw [hfilt, neg_sq, mul_one] at hbd; rw [montgomeryZeroSum_def]
    refine ((norm_sum_le _ _).trans_eq (sum_congr rfl fun ρ _ ↦
      norm_zeroSum_term hx (ρ.im - t) (t - ρ.im) _)).trans (hbd.trans ?_)
    exact mul_le_mul_of_nonneg_right
      ((by linarith : C₀ ≤ C₀ + 1).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (by positivity)
  · intro B x hx t ht
    have hfilt : (zetaZerosIoc B).filter (fun ρ ↦ (0 : ℝ) < ρ.im) = zetaZerosIoc B :=
      Finset.filter_eq_self.mpr fun ρ hρ ↦ (mem_zetaZerosIoc.mp hρ).2.1
    have hbd := sum_zetaZerosIoc_filter_gt_le hC_sh hsh 0 B t 1 le_rfl ht zero_le_one
      (fun k ↦ by simp) (w := fun ρ ↦ 2 * (zeroMultiplicity ρ : ℝ) * (1 + (t + ρ.im) ^ 2)⁻¹)
      (fun _ ↦ by positivity) (fun k ρ hρ ↦ by
        have hsq : (t + (k : ℝ)) ^ 2 ≤ (t + ρ.im) ^ 2 := by nlinarith [(Finset.mem_filter.mp hρ).2]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by positivity))
    rw [hfilt, mul_one] at hbd; unfold conjZeroSum
    refine ((norm_sum_le _ _).trans_eq (sum_congr rfl fun ρ _ ↦
      norm_zeroSum_term hx (-ρ.im - t) (t + ρ.im) _)).trans (hbd.trans ?_)
    exact mul_le_mul_of_nonneg_right
      ((by linarith : C₀ ≤ C₀ + 1).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (by positivity)
  · intro B x hx t ht
    let w : ℂ → ℝ := fun ρ ↦ 2 * (zeroMultiplicity ρ : ℝ) * (1 + (t - ρ.im) ^ 2)⁻¹
    have hsplit : (∑ ρ ∈ zetaZerosIoc B, w ρ) =
        (∑ ρ ∈ (zetaZerosIoc B).filter (fun ρ ↦ ¬ (3 : ℝ) < ρ.im), w ρ) +
          ∑ ρ ∈ (zetaZerosIoc B).filter (fun ρ ↦ (3 : ℝ) < ρ.im), w ρ :=
      (Finset.sum_filter_add_sum_filter_not _ (fun ρ ↦ (3 : ℝ) < ρ.im) _).symm.trans (add_comm _ _)
    have hlow : (∑ ρ ∈ (zetaZerosIoc B).filter (fun ρ ↦ ¬ (3 : ℝ) < ρ.im), w ρ) ≤
        2 * zeroCount 3 := by
      have hsub : (zetaZerosIoc B).filter (fun ρ ↦ ¬ (3 : ℝ) < ρ.im) ⊆ zetaZerosIoc 3 :=
        fun ρ hρ ↦ by
          obtain ⟨hζ, hp, _⟩ := mem_zetaZerosIoc.mp (Finset.mem_filter.mp hρ).1
          exact mem_zetaZerosIoc.mpr ⟨hζ, hp, not_lt.mp (Finset.mem_filter.mp hρ).2⟩
      calc ∑ ρ ∈ (zetaZerosIoc B).filter (fun ρ ↦ ¬ (3 : ℝ) < ρ.im), w ρ
          ≤ ∑ ρ ∈ zetaZerosIoc 3, 2 * (zeroMultiplicity ρ : ℝ) :=
              (sum_le_sum fun ρ _ ↦ mul_le_of_le_one_right (by positivity)
                (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (t - ρ.im)]))).trans
                  (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
        _ = 2 * zeroCount 3 := by rw [← mul_sum, zeroCount_def]
    have hlog3 : ∀ k : ℕ, Real.log (3 + (k : ℝ) + 2) ≤ M₃ * Real.log ((k : ℝ) + 2) := fun k ↦ by
      have hk2 : 1 ≤ Real.log ((k : ℝ) + 2) / Real.log 2 :=
        (one_le_div hlog2).mpr (Real.log_le_log zero_lt_two (by linarith))
      have h5 : Real.log 5 ≤ (Real.log 5 / Real.log 2) * Real.log ((k : ℝ) + 2) := by
        calc Real.log 5 = Real.log 5 * 1 := (mul_one _).symm
          _ ≤ Real.log 5 * (Real.log ((k : ℝ) + 2) / Real.log 2) :=
              mul_le_mul_of_nonneg_left hk2 (Real.log_nonneg (by norm_num))
          _ = (Real.log 5 / Real.log 2) * Real.log ((k : ℝ) + 2) := by ring
      calc Real.log (3 + (k : ℝ) + 2) ≤ Real.log (5 * ((k : ℝ) + 2)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 5 + Real.log ((k : ℝ) + 2) := Real.log_mul (by positivity) (by positivity)
        _ ≤ M₃ * Real.log ((k : ℝ) + 2) := by dsimp [M₃]; linarith
    have hhi := sum_zetaZerosIoc_filter_gt_le hC_sh hsh 3 B 1 M₃ (by norm_num) zero_le_one
      (by positivity) hlog3 (w := w) (fun _ ↦ by positivity) (fun k ρ hρ ↦ by
        have hsq : (1 + (k : ℝ)) ^ 2 ≤ (t - ρ.im) ^ 2 :=
          by nlinarith [(Finset.mem_filter.mp hρ).2, ht.2]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by positivity))
    have hhi' : C₀ * M₃ * (1 + (1 : ℝ) ^ 2) ^ (-(3 / 8 : ℝ)) ≤ C₀ * M₃ :=
      mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    rw [montgomeryZeroSum_def]
    refine ((norm_sum_le _ _).trans_eq (sum_congr rfl fun ρ _ ↦
      norm_zeroSum_term hx (ρ.im - t) (t - ρ.im) _)).trans ?_
    rw [hsplit]
    linarith [hlow, hhi.trans hhi',
      (le_max_right (C₀ + 1) (2 * zeroCount 3 + C₀ * M₃)).trans (le_max_left _ (C₀ * M_T))]
  · intro T hT B hTB x hx t ht
    have hsdiff : montgomeryZeroSum B x t - montgomeryZeroSum T x t =
        ∑ ρ ∈ (zetaZerosIoc B).filter (fun ρ ↦ T < ρ.im), (zeroMultiplicity ρ : ℂ) *
          (x : ℂ) ^ (((ρ.im - t : ℝ) : ℂ) * I) * (2 / (1 + ((t - ρ.im : ℝ) : ℂ) ^ 2)) := by
      have heq : zetaZerosIoc B \ zetaZerosIoc T = (zetaZerosIoc B).filter (fun ρ ↦ T < ρ.im) := by
        ext ρ; simp only [Finset.mem_sdiff, Finset.mem_filter, mem_zetaZerosIoc]
        exact ⟨fun ⟨⟨h1, h2, h3⟩, hn⟩ ↦ ⟨⟨h1, h2, h3⟩,
            by by_contra hle; exact hn ⟨h1, h2, not_lt.mp hle⟩⟩,
          fun ⟨hB, hgt⟩ ↦ ⟨hB, fun ⟨_, _, hle⟩ ↦ not_lt_of_ge hle hgt⟩⟩
      rw [montgomeryZeroSum_def, montgomeryZeroSum_def,
        ← sum_sdiff (zetaZerosIoc_mono hTB), add_sub_cancel_right, heq]
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have hlogT : ∀ k : ℕ,
        Real.log (T + (k : ℝ) + 2) ≤ (M_T * Real.log T) * Real.log ((k : ℝ) + 2) := fun k ↦ by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk2_ge : Real.log 2 ≤ Real.log ((k : ℝ) + 2) :=
        Real.log_le_log zero_lt_two (by linarith)
      have h1_le_logT : (1 : ℝ) ≤ Real.log T := by
        have := Real.log_le_log (by positivity)
          (show Real.exp 1 ≤ T by linarith [Real.exp_one_lt_d9])
        rwa [Real.log_exp] at this
      have h1 : Real.log T ≤ (2 / Real.log 2) * Real.log T * Real.log ((k : ℝ) + 2) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlog2]; nlinarith
      have hTk : T + (k : ℝ) + 2 ≤ T * ((k : ℝ) + 2) := by
        have : 0 ≤ (T - 1) * (k : ℝ) := mul_nonneg (by linarith) hk0
        linarith
      calc Real.log (T + (k : ℝ) + 2) ≤ Real.log (T * ((k : ℝ) + 2)) :=
            Real.log_le_log (by positivity) hTk
        _ = Real.log T + Real.log ((k : ℝ) + 2) := Real.log_mul (by positivity) (by positivity)
        _ ≤ (M_T * Real.log T) * Real.log ((k : ℝ) + 2) := by
            dsimp [M_T]; nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (k : ℝ) + 2)]
    have hbd := sum_zetaZerosIoc_filter_gt_le hC_sh hsh T B (T - t) (M_T * Real.log T)
      (by linarith) (sub_nonneg.mpr ht) (by positivity) hlogT
      (w := fun ρ ↦ 2 * (zeroMultiplicity ρ : ℝ) * (1 + (t - ρ.im) ^ 2)⁻¹)
      (fun _ ↦ by positivity) (fun k ρ hρ ↦ by
        have hsq : ((T - t) + (k : ℝ)) ^ 2 ≤ (t - ρ.im) ^ 2 :=
          by nlinarith [(Finset.mem_filter.mp hρ).2]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by positivity))
    rw [hsdiff]
    refine ((norm_sum_le _ _).trans_eq (sum_congr rfl fun ρ _ ↦
      norm_zeroSum_term hx (ρ.im - t) (t - ρ.im) _)).trans (hbd.trans ?_)
    rw [show 128 * C_sh * seriesNineEighths * (M_T * Real.log T) *
      (1 + (T - t) ^ 2) ^ (-(3 / 8 : ℝ)) =
      (C₀ * M_T) * Real.log T * (1 + (T - t) ^ 2) ^ (-(3 / 8 : ℝ)) by dsimp [C₀]; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogT_pos.le) (by positivity)

private lemma exists_norm_montgomeryZeroSum_le_of_gt :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ∀ x : ℝ, 0 < x → ∀ t : ℝ, T < t →
      ‖montgomeryZeroSum T x t‖ ≤ C * Real.log T * (1 + (t - T) ^ 2) ^ (-(3 / 8 : ℝ)) := by
  obtain ⟨C_sh, hC_sh, hsh⟩ := exists_zeroCount_unit_shell_le
  have hS₉ := seriesNineEighths_nonneg
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := 256 * C_sh * (Real.log 2)⁻¹ * seriesNineEighths + 1
  refine ⟨C, by positivity, fun T hT x hx t ht ↦ ?_⟩
  set N : ℕ := ⌈T⌉₊
  let dshell : ℕ → Finset ℂ := fun k ↦
    (zetaZerosIoc (T - (k : ℝ))).filter (fun ρ ↦ max 0 (T - (k : ℝ) - 1) < ρ.im)
  have hsub : zetaZerosIoc T ⊆ (Finset.range N).biUnion dshell := fun ρ hρ ↦ by
    obtain ⟨hζ, hpos, hle⟩ := mem_zetaZerosIoc.mp hρ
    let k : ℕ := ⌊T - ρ.im⌋₊
    have hk_lt : k < N := (Nat.floor_lt (sub_nonneg.mpr hle)).mpr (by linarith [Nat.le_ceil T])
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr
      ⟨mem_zetaZerosIoc.mpr ⟨hζ, hpos, by linarith [Nat.floor_le (sub_nonneg.mpr hle)]⟩,
        max_lt hpos (by linarith [Nat.lt_floor_add_one (T - ρ.im)])⟩⟩
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint dshell := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun ρ h₁ h₂ ↦ by
      rw [Finset.mem_filter] at h₁ h₂
      have hi₁ := (mem_zetaZerosIoc.mp h₁.1).2.2; have hi₂ := (mem_zetaZerosIoc.mp h₂.1).2.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [le_max_right 0 (T - (k₁ : ℝ) - 1), h₁.2]
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [le_max_right 0 (T - (k₂ : ℝ) - 1), h₂.2]
  let w : ℂ → ℝ := fun ρ ↦ 2 * (zeroMultiplicity ρ : ℝ) * (1 + (t - ρ.im) ^ 2)⁻¹
  have hlogT2 : Real.log (T + 2) ≤ 2 * Real.log T :=
    (Real.log_le_log (by linarith) (by nlinarith : T + 2 ≤ T ^ 2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hshell : ∀ k ∈ Finset.range N, (∑ ρ ∈ dshell k, w ρ) ≤
      (256 * C_sh * (Real.log 2)⁻¹ * Real.log T * (1 + (t - T) ^ 2) ^ (-(3 / 8 : ℝ))) *
        ((k : ℝ) + 1) ^ (-(9 / 8 : ℝ)) := fun k hk ↦ by
    have hkT : (k : ℝ) < T := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
    set a_k : ℝ := max 0 (T - (k : ℝ) - 1)
    have hTk : a_k ≤ T - (k : ℝ) := max_le (by linarith) (by linarith)
    have hle1 : T - (k : ℝ) ≤ a_k + 1 := by
      dsimp [a_k]; linarith [le_max_right (0 : ℝ) (T - (k : ℝ) - 1)]
    have hak_le : a_k + 2 ≤ T + 2 := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hm : a_k ≤ T := max_le (by linarith) (by linarith)
      linarith
    have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log ((k : ℝ) + 2) := by
      rw [inv_mul_eq_div, one_le_div hlog2]; exact Real.log_le_log zero_lt_two (by linarith)
    have hcnt : (∑ ρ ∈ dshell k, (zeroMultiplicity ρ : ℝ)) ≤
        2 * C_sh * (Real.log 2)⁻¹ * Real.log T * Real.log ((k : ℝ) + 2) := by
      rw [← zeroCount_sub_eq_sum_Ioc hTk]
      calc zeroCount (T - (k : ℝ)) - zeroCount a_k
          ≤ C_sh * Real.log (a_k + 2) :=
              (sub_le_sub_right (zeroCount_mono hle1) _).trans (hsh a_k (le_max_left _ _))
        _ ≤ C_sh * (2 * Real.log T) := mul_le_mul_of_nonneg_left
              ((Real.log_le_log (by positivity) hak_le).trans hlogT2) hC_sh.le
        _ ≤ C_sh * (2 * Real.log T) * ((Real.log 2)⁻¹ * Real.log ((k : ℝ) + 2)) :=
              le_mul_of_one_le_right (mul_nonneg hC_sh.le
                (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)])) h1_le
        _ = 2 * C_sh * (Real.log 2)⁻¹ * Real.log T * Real.log ((k : ℝ) + 2) := by ring
    calc ∑ ρ ∈ dshell k, w ρ
        ≤ 2 * (1 + ((t - T) + (k : ℝ)) ^ 2)⁻¹ * ∑ ρ ∈ dshell k, (zeroMultiplicity ρ : ℝ) := by
            rw [mul_sum]; refine sum_le_sum fun ρ hρ ↦ ?_
            have hi := (mem_zetaZerosIoc.mp (Finset.mem_filter.mp hρ).1).2.2
            have hsq : ((t - T) + (k : ℝ)) ^ 2 ≤ (t - ρ.im) ^ 2 := by nlinarith
            have hinv := inv_anti₀ (by positivity)
              (by linarith : 1 + ((t - T) + (k : ℝ)) ^ 2 ≤ 1 + (t - ρ.im) ^ 2)
            have hm_nn : (0 : ℝ) ≤ 2 * (zeroMultiplicity ρ : ℝ) := by positivity
            dsimp [w]; linarith [mul_le_mul_of_nonneg_left hinv hm_nn]
      _ ≤ 4 * C_sh * (Real.log 2)⁻¹ * Real.log T *
            (Real.log ((k : ℝ) + 2) * (1 + ((t - T) + (k : ℝ)) ^ 2)⁻¹) :=
            (mul_le_mul_of_nonneg_left hcnt (by positivity)).trans_eq (by ring)
      _ ≤ (256 * C_sh * (Real.log 2)⁻¹ * Real.log T * (1 + (t - T) ^ 2) ^ (-(3 / 8 : ℝ))) *
            ((k : ℝ) + 1) ^ (-(9 / 8 : ℝ)) :=
            (mul_le_mul_of_nonneg_left (log_add_two_div_one_add_sq_le (by linarith) k)
              (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))).trans_eq (by ring)
  rw [montgomeryZeroSum_def]
  refine ((norm_sum_le _ _).trans_eq (sum_congr rfl fun ρ _ ↦
    norm_zeroSum_term hx (ρ.im - t) (t - ρ.im) _)).trans ?_
  have hcoef_nn : 0 ≤ 256 * C_sh * (Real.log 2)⁻¹ * Real.log T *
      (1 + (t - T) ^ 2) ^ (-(3 / 8 : ℝ)) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) (by positivity)
  calc ∑ ρ ∈ zetaZerosIoc T, w ρ
      ≤ ∑ k ∈ Finset.range N, ∑ ρ ∈ dshell k, w ρ :=
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
            (Finset.sum_biUnion hdisj)
    _ ≤ (256 * C_sh * (Real.log 2)⁻¹ * Real.log T * (1 + (t - T) ^ 2) ^ (-(3 / 8 : ℝ))) *
          seriesNineEighths := by
          refine (sum_le_sum hshell).trans ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (summable_add_one_rpow_neg_nine_eighths.sum_le_tsum _ fun _ _ ↦ by positivity) hcoef_nn
    _ ≤ C * Real.log T * (1 + (t - T) ^ 2) ^ (-(3 / 8 : ℝ)) := by
          have : 0 ≤ Real.log T * (1 + (t - T) ^ 2) ^ (-(3 / 8 : ℝ)) :=
            mul_nonneg (Real.log_nonneg (by linarith)) (by positivity)
          dsimp only [C]; nlinarith

private noncomputable def intThreeFourths : ℝ := ∫ u : ℝ, (1 + u ^ 2) ^ (-(3 / 4 : ℝ))

private noncomputable def intInvOneAddSq : ℝ := ∫ u : ℝ, (1 + u ^ 2)⁻¹

private lemma intThreeFourths_nonneg : 0 ≤ intThreeFourths :=
  integral_nonneg fun _ ↦ by positivity

private lemma intInvOneAddSq_nonneg : 0 ≤ intInvOneAddSq :=
  integral_nonneg fun _ ↦ by positivity

private lemma compl_Ioc_eq_Iic_union_Ioi {a b : ℝ} :
    (Set.Ioc a b)ᶜ = Set.Iic a ∪ Set.Ioi b := by
  ext y; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
  exact ⟨fun h ↦ by
    by_cases hy : y ≤ a
    · exact Or.inl hy
    · exact Or.inr (not_le.mp fun hb ↦ h ⟨not_le.mp hy, hb⟩),
    by rintro (hy | hy) ⟨h1, h2⟩ <;> linarith⟩

/-- Uniform `O((log T)^2)` bound on the exterior `L^2` tail
`|(∫ t : ℝ, ‖montgomeryZeroSum T x t‖^2) - (∫ t in 0..T, ‖montgomeryZeroSum T x t‖^2)|`
for `10 ≤ T` and `0 < x`. -/
theorem exists_abs_integral_norm_montgomeryZeroSum_sq_sub_intervalIntegral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ∀ x : ℝ, 0 < x →
      |(∫ t : ℝ, ‖montgomeryZeroSum T x t‖ ^ 2) -
        (∫ t in (0 : ℝ)..T, ‖montgomeryZeroSum T x t‖ ^ 2)| ≤ C * (Real.log T) ^ 2 := by
  obtain ⟨C₁, hC₁, hle0, _, _, _⟩ := exists_zeroSum_shell_bounds
  obtain ⟨C₂, hC₂, hgtT⟩ := exists_norm_montgomeryZeroSum_le_of_gt
  have hI₀ := intThreeFourths_nonneg
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := C₁ ^ 2 * intThreeFourths / (Real.log 2) ^ 2 + C₂ ^ 2 * intThreeFourths + 1
  refine ⟨C, by positivity, fun T hT x hx ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ ‖montgomeryZeroSum T x t‖ ^ 2
  have hf_int : Integrable f volume := integrable_norm_montgomeryZeroSum_sq T hx
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [Set.mem_Iic.mp ht1, Set.mem_Ioi.mp ht2]
  have hsplit : (∫ t : ℝ, f t) - (∫ t in (0 : ℝ)..T, f t) =
      (∫ t in Set.Iic 0, f t) + (∫ t in Set.Ioi T, f t) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← integral_add_compl measurableSet_Ioc hf_int, add_sub_cancel_left,
      compl_Ioc_eq_Iic_union_Ioi,
      setIntegral_union hdisj measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn]
  have hnn_sum : 0 ≤ (∫ t in Set.Iic 0, f t) + (∫ t in Set.Ioi T, f t) :=
    add_nonneg (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ sq_nonneg _)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _)
  have hrpow_sq : ∀ u : ℝ, ((1 + u ^ 2) ^ (-(3 / 8 : ℝ))) ^ 2 = (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) :=
    fun u ↦ by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
  have hIic : (∫ t in Set.Iic 0, f t) ≤ C₁ ^ 2 * intThreeFourths := by
    have hmaj := integrable_one_add_sq_rpow_neg_three_fourths.const_mul (C₁ ^ 2)
    calc ∫ t in Set.Iic 0, f t
        ≤ ∫ t in Set.Iic 0, C₁ ^ 2 * (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) :=
            setIntegral_mono_on hf_int.integrableOn hmaj.integrableOn measurableSet_Iic fun t ht ↦
              (pow_le_pow_left₀ (norm_nonneg _) (hle0 T x hx t ht) 2).trans_eq
                (by rw [mul_pow, hrpow_sq])
      _ ≤ ∫ t : ℝ, C₁ ^ 2 * (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) :=
            setIntegral_le_integral hmaj (Eventually.of_forall fun _ ↦ by positivity)
      _ = C₁ ^ 2 * intThreeFourths := integral_const_mul _ _
  have hIoi : (∫ t in Set.Ioi T, f t) ≤ C₂ ^ 2 * intThreeFourths * (Real.log T) ^ 2 := by
    have hmaj := (integrable_one_add_sq_rpow_neg_three_fourths.comp_sub_right T).const_mul
      (C₂ ^ 2 * (Real.log T) ^ 2)
    calc ∫ t in Set.Ioi T, f t
        ≤ ∫ t in Set.Ioi T, C₂ ^ 2 * (Real.log T) ^ 2 * (1 + (t - T) ^ 2) ^ (-(3 / 4 : ℝ)) :=
            setIntegral_mono_on hf_int.integrableOn hmaj.integrableOn measurableSet_Ioi fun t ht ↦
              (pow_le_pow_left₀ (norm_nonneg _) (hgtT T hT x hx t ht) 2).trans_eq
                (by rw [mul_pow, mul_pow, hrpow_sq])
      _ ≤ ∫ t : ℝ, C₂ ^ 2 * (Real.log T) ^ 2 * (1 + (t - T) ^ 2) ^ (-(3 / 4 : ℝ)) :=
            setIntegral_le_integral hmaj (Eventually.of_forall fun _ ↦ by positivity)
      _ = C₂ ^ 2 * intThreeFourths * (Real.log T) ^ 2 := by
            rw [integral_const_mul,
              integral_sub_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) T]
            dsimp [intThreeFourths]; ring
  have h1_le : 1 ≤ (Real.log T) ^ 2 / (Real.log 2) ^ 2 :=
    (one_le_div (sq_pos_of_pos hlog2)).mpr
      (pow_le_pow_left₀ hlog2.le (Real.log_le_log zero_lt_two (by linarith)) 2)
  have hIic' : C₁ ^ 2 * intThreeFourths ≤
      (C₁ ^ 2 * intThreeFourths / (Real.log 2) ^ 2) * (Real.log T) ^ 2 := by
    calc C₁ ^ 2 * intThreeFourths = (C₁ ^ 2 * intThreeFourths) * 1 := (mul_one _).symm
      _ ≤ (C₁ ^ 2 * intThreeFourths) * ((Real.log T) ^ 2 / (Real.log 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (C₁ ^ 2 * intThreeFourths / (Real.log 2) ^ 2) * (Real.log T) ^ 2 := by ring
  rw [hsplit, abs_of_nonneg hnn_sum]
  have hlog_sq_nn : 0 ≤ (Real.log T) ^ 2 := sq_nonneg _
  dsimp only [C]; nlinarith

/-! ## Section 3: Contour Tail Bounds and Conditional `L^2([0, T])` Comparison -/

private noncomputable def rightTail (x Y t : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
    ((∫ y : ℝ, -logDeriv riemannZeta ((5 / 4 : ℂ) + (y : ℂ) * I) *
        montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I)) -
      (∫ y in (-Y)..Y, -logDeriv riemannZeta ((5 / 4 : ℂ) + (y : ℂ) * I) *
        montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I)))

private noncomputable def leftSeg (x Y t : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
    (∫ y in (-Y)..Y, -logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) *
      montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I))

private noncomputable def horizSegs (x Y t : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ *
    ((∫ σ in (-3 / 4 : ℝ)..(5 / 4 : ℝ),
        -logDeriv riemannZeta ((σ : ℂ) - (Y : ℂ) * I) *
          montgomeryKernel x t ((σ : ℂ) - (Y : ℂ) * I)) -
      (∫ σ in (-3 / 4 : ℝ)..(5 / 4 : ℝ),
        -logDeriv riemannZeta ((σ : ℂ) + (Y : ℂ) * I) *
          montgomeryKernel x t ((σ : ℂ) + (Y : ℂ) * I)))

private lemma contour_dirichlet_eq (hRH : RiemannHypothesis) {x T Y t : ℝ} (hx : 0 < x)
    (hT : 0 ≤ T) (ht : t ∈ Set.Icc (0 : ℝ) T) (hTY : T < Y)
    (hY : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ Y) :
    -montgomeryDirichletSum x t =
      rightTail x Y t + leftSeg x Y t - horizSegs x Y t + montgomeryZeroSum Y x t +
        conjZeroSum Y x t + montgomeryKernel x t 1 -
        (x⁻¹ : ℂ) * (-logDeriv riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hci := montgomery_contour_identity hRH hx hT ⟨by linarith [ht.1], ht.2⟩ hTY hY
  have hr := integral_right_line_montgomeryIntegrand hx t
  unfold rightTail leftSeg horizSegs conjZeroSum
  linear_combination -hr + hci

private lemma integral_sub_intervalIntegral_symm {h : ℝ → ℂ} (hh : Integrable h volume)
    {Y : ℝ} (hY : 0 ≤ Y) :
    (∫ y : ℝ, h y) - (∫ y in (-Y)..Y, h y) =
      (∫ y in Set.Iic (-Y), h y) + (∫ y in Set.Ioi Y, h y) := by
  have hdisj : Disjoint (Set.Iic (-Y)) (Set.Ioi Y) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [Set.mem_Iic.mp hy1, Set.mem_Ioi.mp hy2]
  rw [intervalIntegral.integral_of_le (by linarith),
    ← integral_add_compl measurableSet_Ioc hh, add_sub_cancel_left,
    compl_Ioc_eq_Iic_union_Ioi,
    setIntegral_union hdisj measurableSet_Ioi hh.integrableOn hh.integrableOn]

private lemma norm_setIntegral_Iic_add_Ioi_le {h : ℝ → ℂ} (hh : Integrable h volume)
    {B a Y : ℝ} (ha : a < -1) (hY : 0 < Y)
    (hbd : ∀ y : ℝ, Y ≤ |y| → ‖h y‖ ≤ B * |y| ^ a) :
    ‖(∫ y in Set.Iic (-Y), h y) + (∫ y in Set.Ioi Y, h y)‖ ≤
      (-2 / (a + 1)) * B * Y ^ (a + 1) := by
  have hint_pos : IntegrableOn (fun y : ℝ ↦ B * y ^ a) (Set.Ioi Y) volume :=
    (integrableOn_Ioi_rpow_of_lt ha hY).const_mul B
  have hIoi : ‖∫ y in Set.Ioi Y, h y‖ ≤ (-1 / (a + 1)) * B * Y ^ (a + 1) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ y in Set.Ioi Y, ‖h y‖
        ≤ ∫ y in Set.Ioi Y, B * y ^ a :=
            setIntegral_mono_on hh.norm.integrableOn hint_pos measurableSet_Ioi fun y hy ↦ by
              have hy_pos : 0 < y := hY.trans hy
              simpa [abs_of_pos hy_pos] using hbd y (by rw [abs_of_pos hy_pos]; exact hy.le)
      _ = (-1 / (a + 1)) * B * Y ^ (a + 1) := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hY]; ring
  have hIic : ‖∫ y in Set.Iic (-Y), h y‖ ≤ (-1 / (a + 1)) * B * Y ^ (a + 1) := by
    have heq : (∫ y in Set.Iic (-Y), h y) = ∫ u in Set.Ioi Y, h (-u) := by simp
    rw [heq]; refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ u in Set.Ioi Y, ‖h (-u)‖
        ≤ ∫ u in Set.Ioi Y, B * u ^ a :=
            setIntegral_mono_on (hh.comp_neg.norm).integrableOn hint_pos measurableSet_Ioi
              fun u hu ↦ by
                have hu_pos : 0 < u := hY.trans hu
                simpa [abs_neg, abs_of_pos hu_pos] using
                  hbd (-u) (by rw [abs_neg, abs_of_pos hu_pos]; exact hu.le)
      _ = (-1 / (a + 1)) * B * Y ^ (a + 1) := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hY]; ring
  exact (norm_add_le _ _).trans ((add_le_add hIic hIoi).trans_eq (by ring))

private lemma exists_contour_tail_and_pole_bounds :
    ∃ C : ℝ, 0 < C ∧
      (∀ x T Y : ℝ, 0 < x → 10 ≤ T → 2 * T ≤ Y → ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖rightTail x Y t‖ ≤ C * x ^ (3 / 4 : ℝ) * T⁻¹) ∧
      (∀ x T Y : ℝ, 1 ≤ x → 10 ≤ T → 2 * T ≤ Y → ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖leftSeg x Y t‖ ≤ C * x ^ (-(5 / 4 : ℝ))) ∧
      (∀ x : ℝ, 0 < x → ∀ t : ℝ,
        ‖montgomeryKernel x t 1‖ ≤ C * x ^ (1 / 2 : ℝ) * (1 + t ^ 2)⁻¹) := by
  obtain ⟨C_L, hC_L, hleft_full⟩ := exists_norm_integral_left_line_montgomeryIntegrand_le
  obtain ⟨C_fe, hC_fe, hfe⟩ := exists_norm_neg_logDeriv_riemannZeta_sub_log_le
  set M₅₄ : ℝ := ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)
  have hM₅₄_nn : 0 ≤ M₅₄ := tsum_nonneg fun _ ↦ by positivity
  set C : ℝ := max (max ((2 * Real.pi)⁻¹ * (16 * M₅₄) + 1)
    (C_L + (2 * Real.pi)⁻¹ * ((64 / 3) * (C_fe + 4)))) 8
  refine ⟨C, by positivity, ?_, ?_, ?_⟩
  · intro x T Y hx hT hTY t ht
    unfold rightTail
    let h : ℝ → ℂ := fun y ↦ -logDeriv riemannZeta ((5 / 4 : ℂ) + (y : ℂ) * I) *
      montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I)
    have hh_int : Integrable h volume := integrable_right_line_montgomeryIntegrand hx t
    have hY_pos : 0 < Y := by linarith
    have htail := norm_setIntegral_Iic_add_Ioi_le hh_int (B := 8 * M₅₄ * x ^ (3 / 4 : ℝ))
      (a := -2) (by norm_num) hY_pos fun y hy ↦ by
      have hy_pos : 0 < |y| := by linarith
      have hyt : |y| / 2 ≤ |y - t| := by
        have := abs_sub_abs_le_abs_sub y t
        have ht_abs : |t| ≤ T := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        linarith
      have hsq : (|y| / 2) ^ 2 ≤ (y - t) ^ 2 := by
        rw [← sq_abs (y - t)]; exact pow_le_pow_left₀ (by positivity) hyt 2
      have hk := norm_montgomeryKernel_le hx (5 / 4) t y (δ := (|y| / 2) ^ 2) (by positivity)
        (by linarith [sq_nonneg ((5 / 4 : ℝ) - 3 / 2)])
        (by linarith [sq_nonneg ((5 / 4 : ℝ) + 1 / 2)])
      have hk_eq : 2 * x ^ ((5 / 4 : ℝ) - 1 / 2) / (|y| / 2) ^ 2 =
          8 * x ^ (3 / 4 : ℝ) * |y| ^ (-2 : ℝ) := by
        rw [show (5 / 4 : ℝ) - 1 / 2 = 3 / 4 by norm_num, Real.rpow_neg hy_pos.le, Real.rpow_two]
        field_simp [hy_pos.ne']; ring
      have hk' : ‖montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
          8 * x ^ (3 / 4 : ℝ) * |y| ^ (-2 : ℝ) := by
        rwa [show ((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I = (5 / 4 : ℂ) + (y : ℂ) * I by push_cast; rfl,
          hk_eq] at hk
      have hld : ‖-logDeriv riemannZeta ((5 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ M₅₄ := by
        rw [norm_neg]; exact norm_logDeriv_riemannZeta_le_of_re_ge_five_fourths (by simp)
      change ‖-logDeriv riemannZeta ((5 / 4 : ℂ) + (y : ℂ) * I) *
        montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ _
      rw [norm_mul]; exact (mul_le_mul hld hk' (norm_nonneg _) hM₅₄_nn).trans_eq (by ring)
    have hY_inv : Y ^ ((-2 : ℝ) + 1) ≤ T⁻¹ := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      exact inv_anti₀ (by linarith) (by linarith)
    change ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((∫ y : ℝ, h y) - (∫ y in (-Y)..Y, h y))‖ ≤ _
    rw [integral_sub_intervalIntegral_symm hh_int hY_pos.le, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have htail' : ‖(∫ y in Set.Iic (-Y), h y) + (∫ y in Set.Ioi Y, h y)‖ ≤
        16 * M₅₄ * x ^ (3 / 4 : ℝ) * T⁻¹ :=
      (htail.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hY_inv (by positivity))
    calc (2 * Real.pi)⁻¹ * ‖(∫ y in Set.Iic (-Y), h y) + (∫ y in Set.Ioi Y, h y)‖
        ≤ ((2 * Real.pi)⁻¹ * (16 * M₅₄)) * x ^ (3 / 4 : ℝ) * T⁻¹ :=
            (mul_le_mul_of_nonneg_left htail' (by positivity)).trans_eq (by ring)
      _ ≤ C * x ^ (3 / 4 : ℝ) * T⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              ((by linarith : (2 * Real.pi)⁻¹ * (16 * M₅₄) ≤ _).trans
                ((le_max_left _ _).trans (le_max_left _ _))) (by positivity)) (by positivity)
  · intro x T Y hx hT hTY t ht
    unfold leftSeg
    have hx_pos : 0 < x := by linarith
    let h : ℝ → ℂ := fun y ↦ -logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) *
      montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)
    have hh_int : Integrable h volume := integrable_left_line_montgomeryIntegrand hx_pos t
    have hY_pos : 0 < Y := by linarith
    have htail := norm_setIntegral_Iic_add_Ioi_le hh_int
      (B := 8 * (C_fe + 4) * x ^ (-(5 / 4 : ℝ))) (a := -(7 / 4)) (by norm_num)
      hY_pos fun y hy ↦ by
      have hy_ge2 : 2 ≤ |y| := by linarith
      have hy_pos : 0 < |y| := by linarith
      have hyt : |y| / 2 ≤ |y - t| := by
        have := abs_sub_abs_le_abs_sub y t
        have ht_abs : |t| ≤ T := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        linarith
      have hsq : (|y| / 2) ^ 2 ≤ (y - t) ^ 2 := by
        rw [← sq_abs (y - t)]; exact pow_le_pow_left₀ (by positivity) hyt 2
      have hk := norm_montgomeryKernel_le hx_pos (-3 / 4) t y (δ := (|y| / 2) ^ 2) (by positivity)
        (by linarith [sq_nonneg ((-3 / 4 : ℝ) - 3 / 2)])
        (by linarith [sq_nonneg ((-3 / 4 : ℝ) + 1 / 2)])
      have heq_c : ((-3 / 4 : ℝ) : ℂ) + (y : ℂ) * I = (-3 / 4 : ℂ) + (y : ℂ) * I := by
        push_cast; ring
      rw [heq_c, show (-3 / 4 : ℝ) - 1 / 2 = -(5 / 4) by norm_num,
        show 2 * x ^ (-(5 / 4 : ℝ)) / (|y| / 2) ^ 2 = 8 * x ^ (-(5 / 4 : ℝ)) * |y| ^ (-2 : ℝ) by
          rw [Real.rpow_neg hy_pos.le, Real.rpow_two]; field_simp [hy_pos.ne']; ring] at hk
      have hfe_y := hfe (-3 / 4) (by constructor <;> norm_num) y
      rw [heq_c, max_eq_left hy_ge2] at hfe_y
      have hlog_y : Real.log |y| ≤ 4 * |y| ^ (1 / 4 : ℝ) := by
        have hr_pos : 0 < |y| ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hy_pos _
        have : Real.log |y| = 4 * Real.log (|y| ^ (1 / 4 : ℝ)) := by
          rw [Real.log_rpow hy_pos]; ring
        linarith [Real.log_le_sub_one_of_pos hr_pos]
      have hld : ‖-logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
          (C_fe + 4) * |y| ^ (1 / 4 : ℝ) := by
        have htri := norm_add_le
          (-logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) - (Real.log |y| : ℂ))
          (Real.log |y| : ℂ)
        rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg (by linarith))] at htri
        have h1_le : 1 ≤ |y| ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by positivity)
        nlinarith
      have hexp : |y| ^ (1 / 4 : ℝ) * |y| ^ (-2 : ℝ) = |y| ^ (-(7 / 4 : ℝ)) := by
        rw [← Real.rpow_add hy_pos]; congr 1; norm_num
      change ‖-logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) *
        montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ _
      rw [norm_mul]
      exact (mul_le_mul hld hk (norm_nonneg _) (by positivity)).trans_eq
        (by rw [show (C_fe + 4) * |y| ^ (1 / 4 : ℝ) * (8 * x ^ (-(5 / 4 : ℝ)) * |y| ^ (-2 : ℝ)) =
          8 * (C_fe + 4) * x ^ (-(5 / 4 : ℝ)) * (|y| ^ (1 / 4 : ℝ) * |y| ^ (-2 : ℝ)) by ring, hexp])
    have hY_pow : Y ^ (-(7 / 4 : ℝ) + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hsplit_eq : (∫ y in (-Y)..Y, h y) =
        (∫ y : ℝ, h y) - ((∫ y in Set.Iic (-Y), h y) + (∫ y in Set.Ioi Y, h y)) := by
      linear_combination -(integral_sub_intervalIntegral_symm hh_int hY_pos.le)
    change ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ y in (-Y)..Y, h y)‖ ≤ _
    rw [hsplit_eq, mul_sub]
    have h1 : ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ y : ℝ, h y‖ ≤ C_L * x ^ (-(5 / 4 : ℝ)) :=
      hleft_full x hx t
    have h2 : ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ((∫ y in Set.Iic (-Y), h y) + (∫ y in Set.Ioi Y, h y))‖ ≤
        (2 * Real.pi)⁻¹ * ((64 / 3) * (C_fe + 4)) * x ^ (-(5 / 4 : ℝ)) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have htail' : ‖(∫ y in Set.Iic (-Y), h y) + (∫ y in Set.Ioi Y, h y)‖ ≤
          (64 / 3) * (C_fe + 4) * x ^ (-(5 / 4 : ℝ)) :=
        (htail.trans_eq (by ring)).trans (mul_le_of_le_one_right (by positivity) hY_pow)
      exact (mul_le_mul_of_nonneg_left htail' (by positivity)).trans_eq (by ring)
    have hc_le : C_L + (2 * Real.pi)⁻¹ * ((64 / 3) * (C_fe + 4)) ≤ C :=
      (le_max_right _ _).trans (le_max_left _ _)
    refine (norm_sub_le _ _).trans ?_
    have hx_nn : 0 ≤ x ^ (-(5 / 4 : ℝ)) := by positivity
    nlinarith
  · intro x hx t
    have hk := norm_montgomeryKernel_le hx 1 t 0 (δ := 1 / 4 + t ^ 2) (by positivity)
      (by linarith) (by linarith)
    rw [show ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 1 by simp,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_eq_mul_inv] at hk
    have hinv : (1 / 4 + t ^ 2)⁻¹ ≤ 4 * (1 + t ^ 2)⁻¹ :=
      (inv_anti₀ (by positivity)
        (by linarith [sq_nonneg t] : (1 + t ^ 2) / 4 ≤ 1 / 4 + t ^ 2)).trans_eq (by field_simp)
    exact (hk.trans (mul_le_mul_of_nonneg_left hinv (by positivity))).trans
      (by rw [show 2 * x ^ (1 / 2 : ℝ) * (4 * (1 + t ^ 2)⁻¹) =
            8 * x ^ (1 / 2 : ℝ) * (1 + t ^ 2)⁻¹ by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ 8) (by positivity)) (by positivity))

private lemma log_T_sq_le_sixteen_rpow_half {T : ℝ} (hT : 1 ≤ T) :
    (Real.log T) ^ 2 ≤ 16 * T ^ (1 / 2 : ℝ) := by
  have hT_pos : 0 < T := by linarith
  have hr_pos : 0 < T ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hT_pos _
  have hlog : Real.log T ≤ 4 * T ^ (1 / 4 : ℝ) := by
    have : Real.log T = 4 * Real.log (T ^ (1 / 4 : ℝ)) := by rw [Real.log_rpow hT_pos]; ring
    linarith [Real.log_le_sub_one_of_pos hr_pos]
  calc (Real.log T) ^ 2 ≤ (4 * T ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg hT) hlog 2
    _ = 16 * T ^ (1 / 2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (T ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hT_pos.le]
        norm_num

private lemma norm_horizSegs_le {C_good x T Y : ℝ} (hC_good : 0 ≤ C_good)
    (hx1 : 1 ≤ x) (hxT : x ≤ T) (hT : 10 ≤ T) (hTY : 2 * T ≤ Y)
    (hbd : ∀ σ ∈ Set.Icc (-3 / 4 : ℝ) (5 / 4),
      ‖logDeriv riemannZeta ((σ : ℂ) + (Y : ℂ) * I)‖ ≤ C_good * (Real.log T) ^ 2 ∧
      ‖logDeriv riemannZeta ((σ : ℂ) - (Y : ℂ) * I)‖ ≤ C_good * (Real.log T) ^ 2)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖horizSegs x Y t‖ ≤ 64 * C_good * T ^ (-(3 / 4 : ℝ)) := by
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hseg : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ‖∫ σ in (-3 / 4 : ℝ)..(5 / 4 : ℝ),
        -logDeriv riemannZeta ((σ : ℂ) + ((sgn * Y : ℝ) : ℂ) * I) *
          montgomeryKernel x t ((σ : ℂ) + ((sgn * Y : ℝ) : ℂ) * I)‖ ≤
        4 * C_good * x ^ (3 / 4 : ℝ) * (Real.log T) ^ 2 / T ^ 2 := fun sgn hsgn ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * C_good * x ^ (3 / 4 : ℝ) * (Real.log T) ^ 2 / T ^ 2) fun σ hσ ↦ ?_).trans_eq
        (by rw [show |(5 / 4 : ℝ) - (-3 / 4)| = 2 by norm_num]; ring)
    rw [Set.uIoc_of_le (by norm_num)] at hσ
    have hT_sq : T ^ 2 ≤ (sgn * Y - t) ^ 2 := by
      rcases hsgn with rfl | rfl <;> nlinarith [ht.1, ht.2]
    have hpow : x ^ (σ - 1 / 2) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hσ.2])
    have hk := (norm_montgomeryKernel_le hx_pos σ t (sgn * Y) (δ := T ^ 2) (by positivity)
      (by linarith [sq_nonneg (σ - 3 / 2)]) (by linarith [sq_nonneg (σ + 1 / 2)])).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) (by positivity))
    have hld : ‖-logDeriv riemannZeta ((σ : ℂ) + ((sgn * Y : ℝ) : ℂ) * I)‖ ≤
        C_good * (Real.log T) ^ 2 := by
      rw [norm_neg]; rcases hsgn with rfl | rfl
      · simpa using (hbd σ ⟨hσ.1.le, hσ.2⟩).1
      · rw [show (σ : ℂ) + (((-1) * Y : ℝ) : ℂ) * I = (σ : ℂ) - (Y : ℂ) * I by push_cast; ring]
        exact (hbd σ ⟨hσ.1.le, hσ.2⟩).2
    rw [norm_mul]; exact (mul_le_mul hld hk (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hpos_seg := hseg 1 (Or.inl rfl); simp only [one_mul] at hpos_seg
  have hneg_seg := hseg (-1) (Or.inr rfl)
  have hneg_eq : (∫ σ in (-3 / 4 : ℝ)..(5 / 4 : ℝ),
      -logDeriv riemannZeta ((σ : ℂ) - (Y : ℂ) * I) *
        montgomeryKernel x t ((σ : ℂ) - (Y : ℂ) * I)) =
      ∫ σ in (-3 / 4 : ℝ)..(5 / 4 : ℝ),
        -logDeriv riemannZeta ((σ : ℂ) + (((-1) * Y : ℝ) : ℂ) * I) *
          montgomeryKernel x t ((σ : ℂ) + (((-1) * Y : ℝ) : ℂ) * I) :=
    intervalIntegral.integral_congr fun σ _ ↦ by push_cast; ring_nf
  unfold horizSegs
  rw [hneg_eq, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hinv_le : (2 * Real.pi)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ zero_lt_two (by linarith [Real.two_le_pi])
  have h1 : (2 * Real.pi)⁻¹ * ‖_‖ ≤ 4 * C_good * x ^ (3 / 4 : ℝ) * (Real.log T) ^ 2 / T ^ 2 :=
    (mul_le_mul hinv_le ((norm_sub_le _ _).trans (add_le_add hneg_seg hpos_seg))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine h1.trans ?_
  have hx34 : x ^ (3 / 4 : ℝ) ≤ T ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hx_pos.le hxT (by positivity)
  have hlog2_T := log_T_sq_le_sixteen_rpow_half (by linarith : (1 : ℝ) ≤ T)
  calc 4 * C_good * x ^ (3 / 4 : ℝ) * (Real.log T) ^ 2 / T ^ 2
      ≤ 4 * C_good * T ^ (3 / 4 : ℝ) * (16 * T ^ (1 / 2 : ℝ)) / T ^ 2 := by gcongr
    _ = 64 * C_good * (T ^ (3 / 4 : ℝ) * T ^ (1 / 2 : ℝ) * (T ^ (2 : ℕ))⁻¹) := by
        rw [div_eq_mul_inv]; ring
    _ = 64 * C_good * T ^ (-(3 / 4 : ℝ)) := by
        congr 1; rw [← Real.rpow_natCast T 2, ← Real.rpow_neg hT_pos.le, ← Real.rpow_add hT_pos,
          ← Real.rpow_add hT_pos]; congr 1; norm_num

private lemma exists_integral_zero_two_error_sq_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ∀ x : ℝ, 1 ≤ x → x ≤ T →
      (∫ t in (0 : ℝ)..2,
        ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2) ≤ C * x := by
  obtain ⟨C_good, hC_good, hgood⟩ := exists_good_height_and_logDeriv_strip_bound
  obtain ⟨C_Z, hC_Z, _, hconj, h02, _⟩ := exists_zeroSum_shell_bounds
  obtain ⟨C_tp, hC_tp, hrt, hleft, hpole⟩ := exists_contour_tail_and_pole_bounds
  obtain ⟨C_fe, hC_fe, hfe⟩ := exists_norm_neg_logDeriv_riemannZeta_sub_log_le
  set C_D : ℝ := 3 * C_tp + 64 * C_good + 2 * C_Z + C_fe + Real.log 2
  set C : ℝ := 4 * (C_Z + C_D) ^ 2 + 4 * ((Real.log 2) ^ 2 - 2 * Real.log 2 + 2) + 1
  refine ⟨C, by
    have : 0 ≤ (Real.log 2) ^ 2 - 2 * Real.log 2 + 2 := by nlinarith [sq_nonneg (Real.log 2 - 1)]
    positivity, fun T hT x hx1 hxT ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hx12_ge1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1 (by positivity)
  obtain ⟨Y, ⟨hY_lo, _⟩, hno_zero, hstrip⟩ := hgood T (by linarith)
  have hD_02 : ∀ t ∈ Set.Icc (0 : ℝ) 2, ‖montgomeryDirichletSum x t‖ ≤ C_D * x ^ (1 / 2 : ℝ) := by
    intro t ht
    have htT : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, by linarith [ht.2]⟩
    have hx34_div_T : x ^ (3 / 4 : ℝ) * T⁻¹ ≤ x ^ (1 / 2 : ℝ) := by
      have h14 : x ^ (1 / 4 : ℝ) ≤ T :=
        (Real.rpow_le_rpow hx_pos.le hxT (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one T))
      calc x ^ (3 / 4 : ℝ) * T⁻¹ = x ^ (1 / 2 : ℝ) * (x ^ (1 / 4 : ℝ) * T⁻¹) := by
            rw [← mul_assoc, ← Real.rpow_add hx_pos]; congr 2; norm_num
        _ ≤ x ^ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left
            ((mul_inv_le_iff₀ hT_pos).mpr (by linarith)) (by positivity)
        _ = x ^ (1 / 2 : ℝ) := mul_one _
    have h1 : ‖rightTail x Y t‖ ≤ C_tp * x ^ (1 / 2 : ℝ) :=
      (hrt x T Y hx_pos hT (by linarith) t htT).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx34_div_T hC_tp.le)
    have h2 : ‖leftSeg x Y t‖ ≤ C_tp * x ^ (1 / 2 : ℝ) :=
      (hleft x T Y hx1 hT (by linarith) t htT).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) hC_tp.le)
    have h3 : ‖horizSegs x Y t‖ ≤ 64 * C_good * x ^ (1 / 2 : ℝ) :=
      (norm_horizSegs_le hC_good.le hx1 hxT hT (by linarith) hstrip htT).trans
        ((mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))).trans
            (le_mul_of_one_le_right (by positivity) hx12_ge1))
    have h4 : ‖montgomeryZeroSum Y x t‖ ≤ C_Z * x ^ (1 / 2 : ℝ) :=
      (h02 Y x hx_pos t ht).trans (le_mul_of_one_le_right hC_Z.le hx12_ge1)
    have h5 : ‖conjZeroSum Y x t‖ ≤ C_Z * x ^ (1 / 2 : ℝ) :=
      ((hconj Y x hx_pos t ht.1).trans (mul_le_of_le_one_right hC_Z.le
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg t]) (by norm_num)))).trans
          (le_mul_of_one_le_right hC_Z.le hx12_ge1)
    have h6 : ‖montgomeryKernel x t 1‖ ≤ C_tp * x ^ (1 / 2 : ℝ) :=
      (hpole x hx_pos t).trans (mul_le_of_le_one_right (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])))
    have h7 : ‖(x⁻¹ : ℂ) * (-logDeriv riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
        (C_fe + Real.log 2) * x ^ (1 / 2 : ℝ) := by
      have hfe_t := hfe (-1 / 2) (by constructor <;> norm_num) t
      rw [show ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I = (-1 / 2 : ℂ) + (t : ℂ) * I by push_cast; ring,
        max_eq_right (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)] at hfe_t
      have htri := norm_add_le
        (-logDeriv riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I) - (Real.log 2 : ℂ)) (Real.log 2 : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.log_pos one_lt_two)] at htri
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
      calc x⁻¹ * ‖-logDeriv riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * (C_fe + Real.log 2) := mul_le_mul (inv_le_one_of_one_le₀ hx1) (by linarith)
              (norm_nonneg _) zero_le_one
        _ ≤ (C_fe + Real.log 2) * x ^ (1 / 2 : ℝ) := by
              rw [one_mul]; exact le_mul_of_one_le_right (by positivity) hx12_ge1
    have hceq := congrArg Norm.norm
      (contour_dirichlet_eq hRH hx_pos hT_pos.le htT (by linarith) hno_zero)
    rw [norm_neg] at hceq; rw [hceq]
    set s5 := rightTail x Y t + leftSeg x Y t - horizSegs x Y t + montgomeryZeroSum Y x t +
      conjZeroSum Y x t
    have hs5 : ‖s5‖ ≤ (2 * C_tp + 64 * C_good + 2 * C_Z) * x ^ (1 / 2 : ℝ) := by
      dsimp only [s5]
      linarith [norm_add_le (rightTail x Y t + leftSeg x Y t - horizSegs x Y t +
        montgomeryZeroSum Y x t) (conjZeroSum Y x t),
        norm_add_le (rightTail x Y t + leftSeg x Y t - horizSegs x Y t) (montgomeryZeroSum Y x t),
        norm_sub_le (rightTail x Y t + leftSeg x Y t) (horizSegs x Y t),
        norm_add_le (rightTail x Y t) (leftSeg x Y t)]
    dsimp only [C_D]
    linarith [norm_sub_le (s5 + montgomeryKernel x t 1)
      ((x⁻¹ : ℂ) * (-logDeriv riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I))),
      norm_add_le s5 (montgomeryKernel x t 1)]
  have hint_err : IntervalIntegrable
      (fun t : ℝ ↦ ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2) volume 0 2 :=
    (intervalIntegrable_montgomeryExplicitError_sq hT_pos.le hx_pos).mono_set
      (by rw [Set.uIcc_of_le zero_le_two, Set.uIcc_of_le hT_pos.le]
          exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hint_maj : IntervalIntegrable
      (fun t : ℝ ↦ 2 * (C_Z + C_D) ^ 2 * x + 2 * (x⁻¹) ^ 2 * (Real.log t) ^ 2) volume 0 2 :=
    intervalIntegrable_const.add ((intervalIntegrable_log_sq_zero 2 zero_le_two).const_mul _)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 2,
      ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2 ≤
        2 * (C_Z + C_D) ^ 2 * x + 2 * (x⁻¹) ^ 2 * (Real.log t) ^ 2 := fun t ht ↦ by
    rw [montgomeryExplicitMain_def, two_pi_mul_inv_mul_logScale,
      show montgomeryZeroSum T x t - (((x⁻¹ * Real.log t : ℝ) : ℂ) - montgomeryDirichletSum x t) =
        (montgomeryZeroSum T x t + montgomeryDirichletSum x t) - ((x⁻¹ * Real.log t : ℝ) : ℂ) by
        ring]
    have hz_d : ‖montgomeryZeroSum T x t + montgomeryDirichletSum x t‖ ≤
        (C_Z + C_D) * x ^ (1 / 2 : ℝ) := by
      linarith [norm_add_le (montgomeryZeroSum T x t) (montgomeryDirichletSum x t),
        (h02 T x hx_pos t ht).trans (le_mul_of_one_le_right hC_Z.le hx12_ge1), hD_02 t ht]
    have htri : ‖(montgomeryZeroSum T x t + montgomeryDirichletSum x t) -
        ((x⁻¹ * Real.log t : ℝ) : ℂ)‖ ≤ (C_Z + C_D) * x ^ (1 / 2 : ℝ) + |x⁻¹ * Real.log t| := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hx_sq : ((C_Z + C_D) * x ^ (1 / 2 : ℝ)) ^ 2 = (C_Z + C_D) ^ 2 * x := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]; norm_num
    have habs_sq : |x⁻¹ * Real.log t| ^ 2 = (x⁻¹) ^ 2 * (Real.log t) ^ 2 := by rw [sq_abs, mul_pow]
    nlinarith [sq_nonneg ((C_Z + C_D) * x ^ (1 / 2 : ℝ) - |x⁻¹ * Real.log t|)]
  calc ∫ t in (0 : ℝ)..2, ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2
      ≤ ∫ t in (0 : ℝ)..2, (2 * (C_Z + C_D) ^ 2 * x + 2 * (x⁻¹) ^ 2 * (Real.log t) ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_two hint_err hint_maj hpt
    _ = 4 * (C_Z + C_D) ^ 2 * x +
          4 * ((Real.log 2) ^ 2 - 2 * Real.log 2 + 2) * (x⁻¹) ^ 2 := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            ((intervalIntegrable_log_sq_zero 2 zero_le_two).const_mul _),
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
            integral_log_sq_zero zero_lt_two]; ring
    _ ≤ C * x := by
          have hxinv2 : (x⁻¹) ^ 2 ≤ x :=
            (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx1)).trans hx1
          have : 0 ≤ (Real.log 2) ^ 2 - 2 * Real.log 2 + 2 := by
            nlinarith [sq_nonneg (Real.log 2 - 1)]
          dsimp only [C]; nlinarith

private lemma norm_decomp_seven_le (z₁ z₂ z₃ z₄ z₅ z₆ z₇ : ℂ) :
    ‖-z₁ - z₂ - z₃ + (z₄ - z₅ + z₆ - z₇)‖ ≤
      ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + (‖z₄‖ + ‖z₅‖ + ‖z₆‖ + ‖z₇‖) := by
  linarith [norm_add_le (-z₁ - z₂ - z₃) (z₄ - z₅ + z₆ - z₇), norm_sub_le (-z₁ - z₂) z₃,
    norm_sub_le (-z₁) z₂, norm_neg z₁, norm_sub_le (z₄ - z₅ + z₆) z₇,
    norm_add_le (z₄ - z₅) z₆, norm_sub_le z₄ z₅]

private lemma sq_sum_five_le {a₁ a₂ a₃ b₁ b₂ : ℝ} :
    (a₁ + a₂ + a₃ + (b₁ + b₂)) ^ 2 ≤
      4 * a₁ ^ 2 + 4 * a₂ ^ 2 + 4 * a₃ ^ 2 + 8 * b₁ ^ 2 + 8 * b₂ ^ 2 := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - (b₁ + b₂)),
    sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - (b₁ + b₂)), sq_nonneg (a₃ - (b₁ + b₂)),
    sq_nonneg (b₁ - b₂)]

private lemma exists_pointwise_two_T_error_sq_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ∀ x : ℝ, 1 ≤ x → x ≤ T → ∀ t ∈ Set.Icc (2 : ℝ) T,
      ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2 ≤
        C * ((1 + t ^ 2) ^ (-(3 / 4 : ℝ)) +
          (Real.log T) ^ 2 * (1 + (T - t) ^ 2) ^ (-(3 / 4 : ℝ)) +
          x * (1 + t ^ 2)⁻¹ + (x⁻¹) ^ 2 + T ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C_good, hC_good, hgood⟩ := exists_good_height_and_logDeriv_strip_bound
  obtain ⟨C_Z, hC_Z, _, hconj, _, hup⟩ := exists_zeroSum_shell_bounds
  obtain ⟨C_tp, hC_tp, hrt, hleft, hpole⟩ := exists_contour_tail_and_pole_bounds
  obtain ⟨C_dig, hC_dig, hdig⟩ :=
    exists_norm_neg_logDeriv_riemannZeta_neg_half_sub_two_pi_logScale_le
  refine ⟨4 * C_Z ^ 2 + 4 * C_tp ^ 2 +
      8 * ((C_dig + C_tp) ^ 2 + (64 * C_good + C_tp) ^ 2) + 1, by positivity,
    fun T hT x hx1 hxT t ht ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have ht0T : t ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨Y, ⟨hY_lo, _⟩, hno_zero, hstrip⟩ := hgood T (by linarith)
  have hdecomp : montgomeryZeroSum T x t - montgomeryExplicitMain x t =
      -conjZeroSum Y x t - (montgomeryZeroSum Y x t - montgomeryZeroSum T x t) -
        montgomeryKernel x t 1 +
        ((x⁻¹ : ℂ) * (-logDeriv riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I) -
            ((2 * Real.pi * logScale t : ℝ) : ℂ)) -
          leftSeg x Y t + horizSegs x Y t - rightTail x Y t) := by
    have hlog_split : ((2 * Real.pi * x⁻¹ * logScale t : ℝ) : ℂ) =
        (x⁻¹ : ℂ) * ((2 * Real.pi * logScale t : ℝ) : ℂ) := by push_cast; ring
    rw [montgomeryExplicitMain_def, hlog_split]
    linear_combination -(contour_dirichlet_eq hRH hx_pos hT_pos.le ht0T (by linarith) hno_zero)
  have hdig_t : ‖(x⁻¹ : ℂ) * (-logDeriv riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I) -
      ((2 * Real.pi * logScale t : ℝ) : ℂ))‖ ≤ C_dig * x⁻¹ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (hdig t ht.1) (by positivity)
  have hleft_t : ‖leftSeg x Y t‖ ≤ C_tp * x⁻¹ :=
    (hleft x T Y hx1 hT (by linarith) t ht0T).trans (by
      rw [← Real.rpow_neg_one x]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) hC_tp.le)
  have hhoriz_t : ‖horizSegs x Y t‖ ≤ 64 * C_good * T ^ (-(1 / 4 : ℝ)) :=
    (norm_horizSegs_le hC_good.le hx1 hxT hT (by linarith) hstrip ht0T).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity))
  have hrt_t : ‖rightTail x Y t‖ ≤ C_tp * T ^ (-(1 / 4 : ℝ)) := by
    refine (hrt x T Y hx_pos hT (by linarith) t ht0T).trans ?_
    have hx34 : x ^ (3 / 4 : ℝ) ≤ T ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hx_pos.le hxT (by positivity)
    have hmul_T : T ^ (3 / 4 : ℝ) * T⁻¹ = T ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one T, ← Real.rpow_add hT_pos]; congr 1; norm_num
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx34 hC_tp.le)
      (by positivity)).trans_eq (by rw [mul_assoc, hmul_T])
  have htot : ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ≤
      C_Z * (1 + t ^ 2) ^ (-(3 / 8 : ℝ)) +
        C_Z * Real.log T * (1 + (T - t) ^ 2) ^ (-(3 / 8 : ℝ)) +
        C_tp * x ^ (1 / 2 : ℝ) * (1 + t ^ 2)⁻¹ +
        ((C_dig + C_tp) * x⁻¹ + (64 * C_good + C_tp) * T ^ (-(1 / 4 : ℝ))) := by
    rw [hdecomp]
    refine (norm_decomp_seven_le _ _ _ _ _ _ _).trans ?_
    have h1 := hconj Y x hx_pos t ht0T.1
    have h2 := hup T hT Y (by linarith) x hx_pos t ht.2
    have h3 := hpole x hx_pos t
    linarith
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) htot 2).trans sq_sum_five_le
  have ha1 : (C_Z * (1 + t ^ 2) ^ (-(3 / 8 : ℝ))) ^ 2 =
      C_Z ^ 2 * (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((1 + t ^ 2) ^ (-(3 / 8 : ℝ))) 2,
      ← Real.rpow_mul (by positivity)]; congr 2; norm_num
  have ha2 : (C_Z * Real.log T * (1 + (T - t) ^ 2) ^ (-(3 / 8 : ℝ))) ^ 2 =
      C_Z ^ 2 * (Real.log T) ^ 2 * (1 + (T - t) ^ 2) ^ (-(3 / 4 : ℝ)) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 + (T - t) ^ 2) ^ (-(3 / 8 : ℝ))) 2,
      ← Real.rpow_mul (by positivity)]; congr 2; norm_num
  have ha3 : (C_tp * x ^ (1 / 2 : ℝ) * (1 + t ^ 2)⁻¹) ^ 2 ≤ C_tp ^ 2 * x * (1 + t ^ 2)⁻¹ := by
    have hx_sq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]; norm_num
    have hinv_sq : ((1 + t ^ 2)⁻¹) ^ 2 ≤ (1 + t ^ 2)⁻¹ := by
      rw [sq]; exact mul_le_of_le_one_right (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t]))
    rw [mul_pow, mul_pow, hx_sq]; exact mul_le_mul_of_nonneg_left hinv_sq (by positivity)
  have hb2 : ((64 * C_good + C_tp) * T ^ (-(1 / 4 : ℝ))) ^ 2 =
      (64 * C_good + C_tp) ^ 2 * T ^ (-(1 / 2 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hT_pos.le]
    congr 2; norm_num
  rw [ha1, ha2, mul_pow (C_dig + C_tp), hb2] at hsq
  refine hsq.trans ?_
  have hp_z : 0 ≤ C_Z ^ 2 := by positivity
  have hp_tp : 0 ≤ C_tp ^ 2 := by positivity
  have hp_d1 : 0 ≤ (C_dig + C_tp) ^ 2 := by positivity
  have hp_d2 : 0 ≤ (64 * C_good + C_tp) ^ 2 := by positivity
  set C₀ : ℝ := 4 * C_Z ^ 2 + 4 * C_tp ^ 2 +
    8 * ((C_dig + C_tp) ^ 2 + (64 * C_good + C_tp) ^ 2) + 1
  have u1 : 4 * (C_Z ^ 2 * (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) ≤
      C₀ * (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) (by positivity)
  have u2 : 4 * (C_Z ^ 2 * (Real.log T) ^ 2 * (1 + (T - t) ^ 2) ^ (-(3 / 4 : ℝ))) ≤
      C₀ * ((Real.log T) ^ 2 * (1 + (T - t) ^ 2) ^ (-(3 / 4 : ℝ))) := by
    rw [show 4 * (C_Z ^ 2 * (Real.log T) ^ 2 * (1 + (T - t) ^ 2) ^ (-(3 / 4 : ℝ))) =
      (4 * C_Z ^ 2) * ((Real.log T) ^ 2 * (1 + (T - t) ^ 2) ^ (-(3 / 4 : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) (by positivity)
  have u3 : 4 * (C_tp * x ^ (1 / 2 : ℝ) * (1 + t ^ 2)⁻¹) ^ 2 ≤ C₀ * (x * (1 + t ^ 2)⁻¹) :=
    (mul_le_mul_of_nonneg_left ha3 (by positivity)).trans
      (by rw [show 4 * (C_tp ^ 2 * x * (1 + t ^ 2)⁻¹) =
            (4 * C_tp ^ 2) * (x * (1 + t ^ 2)⁻¹) by ring]
          exact mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) (by positivity))
  have u4 : 8 * ((C_dig + C_tp) ^ 2 * (x⁻¹) ^ 2) ≤ C₀ * (x⁻¹) ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) (by positivity)
  have u5 : 8 * ((64 * C_good + C_tp) ^ 2 * T ^ (-(1 / 2 : ℝ))) ≤ C₀ * T ^ (-(1 / 2 : ℝ)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) (by positivity)
  linarith

private lemma exists_integral_two_T_error_sq_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ∀ x : ℝ, 1 ≤ x → x ≤ T →
      (∫ t in (2 : ℝ)..T,
        ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2) ≤
        C * (T * (x⁻¹) ^ 2 + x + T * T ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C₀, hC₀, hpt⟩ := exists_pointwise_two_T_error_sq_le hRH
  have hI₀ := intThreeFourths_nonneg; have hI₁ := intInvOneAddSq_nonneg
  set C : ℝ := C₀ * (17 * intThreeFourths + intInvOneAddSq + 1) + 1
  refine ⟨C, by positivity, fun T hT x hx1 hxT ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  let maj0 : ℝ → ℝ := fun t ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) +
    (Real.log T) ^ 2 * (1 + (T - t) ^ 2) ^ (-(3 / 4 : ℝ)) +
    x * (1 + t ^ 2)⁻¹ + ((x⁻¹) ^ 2 + T ^ (-(1 / 2 : ℝ)))
  have hc1_i : IntervalIntegrable (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) volume 2 T :=
    ((continuous_const.add (continuous_id.pow 2)).rpow_const fun t ↦
      Or.inl (by dsimp; positivity)).intervalIntegrable 2 T
  have hc2_i : IntervalIntegrable
      (fun t : ℝ ↦ (Real.log T) ^ 2 * (1 + (T - t) ^ 2) ^ (-(3 / 4 : ℝ))) volume 2 T :=
    (continuous_const.mul ((continuous_const.add
      ((continuous_const.sub continuous_id).pow 2)).rpow_const fun t ↦
        Or.inl (by dsimp; positivity))).intervalIntegrable 2 T
  have hc3_i : IntervalIntegrable (fun t : ℝ ↦ x * (1 + t ^ 2)⁻¹) volume 2 T :=
    (continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).inv₀ fun t ↦
      by dsimp; positivity)).intervalIntegrable 2 T
  have hmaj0_i : IntervalIntegrable maj0 volume 2 T :=
    ((hc1_i.add hc2_i).add hc3_i).add intervalIntegrable_const
  have hint_err : IntervalIntegrable
      (fun t : ℝ ↦ ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2) volume 2 T :=
    (intervalIntegrable_montgomeryExplicitError_sq hT_pos.le hx_pos).mono_set
      (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hT_pos.le]
          exact Set.Icc_subset_Icc zero_le_two le_rfl)
  have hint_mono : (∫ t in (2 : ℝ)..T,
      ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2) ≤
      C₀ * ∫ t in (2 : ℝ)..T, maj0 t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) hint_err (hmaj0_i.const_mul C₀)
      fun t ht ↦ (hpt T hT x hx1 hxT t ht).trans_eq (by dsimp [maj0]; ring)
  have hi1 : (∫ t in (2 : ℝ)..T, (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) ≤ intThreeFourths := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral integrable_one_add_sq_rpow_neg_three_fourths
      (Eventually.of_forall fun _ ↦ by positivity)
  have hi2 : (∫ t in (2 : ℝ)..T, (1 + (T - t) ^ 2) ^ (-(3 / 4 : ℝ))) ≤ intThreeFourths := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have heq : (fun t : ℝ ↦ (1 + (T - t) ^ 2) ^ (-(3 / 4 : ℝ))) =
        fun t : ℝ ↦ (1 + (t - T) ^ 2) ^ (-(3 / 4 : ℝ)) := funext fun t ↦ by congr 2; ring
    rw [heq]
    exact (setIntegral_le_integral
      (integrable_one_add_sq_rpow_neg_three_fourths.comp_sub_right T)
      (Eventually.of_forall fun _ ↦ by positivity)).trans_eq
        (integral_sub_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) T)
  have hi3 : (∫ t in (2 : ℝ)..T, (1 + t ^ 2)⁻¹) ≤ intInvOneAddSq := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral integrable_inv_one_add_sq
      (Eventually.of_forall fun _ ↦ by positivity)
  have hmaj_eval : (∫ t in (2 : ℝ)..T, maj0 t) =
      (∫ t in (2 : ℝ)..T, (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) +
        (Real.log T) ^ 2 * (∫ t in (2 : ℝ)..T, (1 + (T - t) ^ 2) ^ (-(3 / 4 : ℝ))) +
        x * (∫ t in (2 : ℝ)..T, (1 + t ^ 2)⁻¹) +
        (T - 2) * ((x⁻¹) ^ 2 + T ^ (-(1 / 2 : ℝ))) := by
    dsimp only [maj0]
    rw [intervalIntegral.integral_add ((hc1_i.add hc2_i).add hc3_i) intervalIntegrable_const,
      intervalIntegral.integral_add (hc1_i.add hc2_i) hc3_i,
      intervalIntegral.integral_add hc1_i hc2_i,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  have hThalf_eq : T * T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one T]; rw [← Real.rpow_add hT_pos]; congr 1; norm_num
  have h1_le_Thalf : 1 ≤ T * T ^ (-(1 / 2 : ℝ)) := by
    rw [hThalf_eq]; exact Real.one_le_rpow (by linarith) (by positivity)
  have hlog2_le : (Real.log T) ^ 2 ≤ 16 * (T * T ^ (-(1 / 2 : ℝ))) := by
    rw [hThalf_eq]; exact log_T_sq_le_sixteen_rpow_half (by linarith)
  have ht1 : (∫ t in (2 : ℝ)..T, (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) ≤
      intThreeFourths * (T * T ^ (-(1 / 2 : ℝ))) :=
    hi1.trans (le_mul_of_one_le_right hI₀ h1_le_Thalf)
  have ht2 : (Real.log T) ^ 2 * (∫ t in (2 : ℝ)..T, (1 + (T - t) ^ 2) ^ (-(3 / 4 : ℝ))) ≤
      16 * intThreeFourths * (T * T ^ (-(1 / 2 : ℝ))) :=
    (mul_le_mul_of_nonneg_left hi2 (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hlog2_le hI₀).trans_eq (by ring))
  have ht3 : x * (∫ t in (2 : ℝ)..T, (1 + t ^ 2)⁻¹) ≤ intInvOneAddSq * x :=
    (mul_le_mul_of_nonneg_left hi3 hx_pos.le).trans_eq (mul_comm _ _)
  have ht4 : (T - 2) * ((x⁻¹) ^ 2 + T ^ (-(1 / 2 : ℝ))) ≤
      T * (x⁻¹) ^ 2 + T * T ^ (-(1 / 2 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq (mul_add _ _ _)
  have hmaj_bd : (∫ t in (2 : ℝ)..T, maj0 t) ≤
      (17 * intThreeFourths + 1) * (T * T ^ (-(1 / 2 : ℝ))) + intInvOneAddSq * x +
        T * (x⁻¹) ^ 2 := by
    rw [hmaj_eval]; linarith
  refine hint_mono.trans ((mul_le_mul_of_nonneg_left hmaj_bd hC₀.le).trans ?_)
  have v1 : C₀ * (17 * intThreeFourths + 1) * (T * T ^ (-(1 / 2 : ℝ))) ≤
      C * (T * T ^ (-(1 / 2 : ℝ))) :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg hC₀.le hI₁]) (by positivity)
  have v2 : C₀ * intInvOneAddSq * x ≤ C * x :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg hC₀.le hI₀]) hx_pos.le
  have v3 : C₀ * (T * (x⁻¹) ^ 2) ≤ C * (T * (x⁻¹) ^ 2) :=
    mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [mul_nonneg hC₀.le hI₀, mul_nonneg hC₀.le hI₁]) (by positivity)
  linarith

/-- Conditional `L^2([0, T])` explicit-formula comparison under `RiemannHypothesis`: for every
`δ ∈ (0, 1)`, `10 ≤ T`, and `α ∈ [0, 1 - δ]` (`x = T ^ α`),
`∫_0^T ‖Z_{x, T}(t) - M_x(t)‖^2 dt ≪_δ T (T^{-2α} + T^{-δ} + T^{-1/2})`. -/
theorem exists_montgomery_explicit_l2_bound (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ∀ α ∈ Set.Icc (0 : ℝ) (1 - δ),
      (∫ t in (0 : ℝ)..T,
        ‖montgomeryZeroSum T (T ^ α) t - montgomeryExplicitMain (T ^ α) t‖ ^ 2) ≤
        C * T * (T ^ (-2 * α) + T ^ (-δ) + T ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C₁, hC₁, h02⟩ := exists_integral_zero_two_error_sq_le hRH
  obtain ⟨C₂, hC₂, h2T⟩ := exists_integral_two_T_error_sq_le hRH
  refine ⟨C₁ + C₂, by positivity, fun T hT α hα ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  set x : ℝ := T ^ α
  have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) hα.1
  have hx_pos : 0 < x := by linarith
  have hx_le_T : x ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hα.2])).trans_eq
      (Real.rpow_one T)
  have hx_le_Td : x ≤ T * T ^ (-δ) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hα.2).trans_eq
      (by rw [show (1 : ℝ) - δ = 1 + (-δ) by ring, Real.rpow_add hT_pos, Real.rpow_one])
  have hx_inv_sq : (x⁻¹) ^ 2 = T ^ (-2 * α) := by
    dsimp only [x]; rw [← Real.rpow_neg hT_pos.le, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hT_pos.le]; congr 1; ring
  have hint_02_i : IntervalIntegrable
      (fun t : ℝ ↦ ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2) volume 0 2 :=
    (intervalIntegrable_montgomeryExplicitError_sq hT_pos.le hx_pos).mono_set
      (by rw [Set.uIcc_of_le zero_le_two, Set.uIcc_of_le hT_pos.le]
          exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hint_2T_i : IntervalIntegrable
      (fun t : ℝ ↦ ‖montgomeryZeroSum T x t - montgomeryExplicitMain x t‖ ^ 2) volume 2 T :=
    (intervalIntegrable_montgomeryExplicitError_sq hT_pos.le hx_pos).mono_set
      (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hT_pos.le]
          exact Set.Icc_subset_Icc zero_le_two le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_02_i hint_2T_i]
  have hb1 := h02 T hT x hx1 hx_le_T
  have hb2 := h2T T hT x hx1 hx_le_T
  rw [hx_inv_sq] at hb2
  have hp1 : 0 ≤ T * T ^ (-2 * α) := by positivity
  have hp2 : 0 ≤ T * T ^ (-δ) := by positivity
  have hp3 : 0 ≤ T * T ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

/-- Normalized conditional `L^2([0, T])` explicit-formula bound divided by `T * logScale T`. -/
theorem exists_montgomery_explicit_l2_div_bound (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ∀ α ∈ Set.Icc (0 : ℝ) (1 - δ),
      (1 / (T * logScale T)) *
        (∫ t in (0 : ℝ)..T,
          ‖montgomeryZeroSum T (T ^ α) t - montgomeryExplicitMain (T ^ α) t‖ ^ 2) ≤
        C * ((T ^ (-2 * α) + T ^ (-min δ (1 / 2))) / Real.log T) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_montgomery_explicit_l2_bound hRH hδ0 hδ1
  refine ⟨4 * Real.pi * C₀, by positivity, fun T hT α hα ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have h1 : T ^ (-δ) ≤ T ^ (-min δ (1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_left _ _))
  have h2 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-min δ (1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_right _ _))
  have hsum_le : T ^ (-2 * α) + T ^ (-δ) + T ^ (-(1 / 2 : ℝ)) ≤
      2 * (T ^ (-2 * α) + T ^ (-min δ (1 / 2))) := by
    linarith [show (0 : ℝ) ≤ T ^ (-2 * α) by positivity]
  have hfac : 1 / (T * logScale T) = (2 * Real.pi) / (T * Real.log T) := by
    rw [logScale_def]; field_simp [hT_pos.ne', hlog_pos.ne', Real.pi_pos.ne']
  calc (1 / (T * logScale T)) *
        (∫ t in (0 : ℝ)..T,
          ‖montgomeryZeroSum T (T ^ α) t - montgomeryExplicitMain (T ^ α) t‖ ^ 2)
      ≤ ((2 * Real.pi) / (T * Real.log T)) *
          (C₀ * T * (T ^ (-2 * α) + T ^ (-δ) + T ^ (-(1 / 2 : ℝ)))) := by
          rw [hfac]; exact mul_le_mul_of_nonneg_left (hbd T hT α hα) (by positivity)
    _ = 2 * Real.pi * C₀ * ((T ^ (-2 * α) + T ^ (-δ) + T ^ (-(1 / 2 : ℝ))) / Real.log T) := by
          field_simp [hT_pos.ne', hlog_pos.ne']
    _ ≤ 4 * Real.pi * C₀ * ((T ^ (-2 * α) + T ^ (-min δ (1 / 2))) / Real.log T) := by
          rw [show 4 * Real.pi * C₀ * ((T ^ (-2 * α) + T ^ (-min δ (1 / 2))) / Real.log T) =
            2 * Real.pi * C₀ * (2 * (T ^ (-2 * α) + T ^ (-min δ (1 / 2))) / Real.log T) by ring]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_le hlog_pos.le)
            (by positivity)

/-- Uniform `o(1)` decay on `α ∈ [0, 1 - δ]` as `T → ∞` of the normalized `L^2([0, T])`
explicit-formula remainder under `RiemannHypothesis`. -/
theorem tendsto_sup_montgomery_explicit_l2_div (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun T : ℝ ↦ sSup ((fun α : ℝ ↦ (1 / (T * logScale T)) *
        ∫ t in (0 : ℝ)..T,
          ‖montgomeryZeroSum T (T ^ α) t - montgomeryExplicitMain (T ^ α) t‖ ^ 2) ''
      Set.Icc (0 : ℝ) (1 - δ))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_montgomery_explicit_l2_div_bound hRH hδ0 hδ1
  have hup_lim : Tendsto (fun T : ℝ ↦ 2 * C / Real.log T) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hub : ∀ T : ℝ, 10 ≤ T → ∀ y ∈ ((fun α : ℝ ↦ (1 / (T * logScale T)) *
      ∫ t in (0 : ℝ)..T,
        ‖montgomeryZeroSum T (T ^ α) t - montgomeryExplicitMain (T ^ α) t‖ ^ 2) ''
      Set.Icc (0 : ℝ) (1 - δ)), y ≤ 2 * C / Real.log T := by
    rintro T hT _ ⟨α, hα, rfl⟩
    have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have h1 : T ^ (-2 * α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hα.1])
    have h2 : T ^ (-min δ (1 / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (neg_nonpos.mpr (le_min hδ0.le (by norm_num)))
    exact (hbd T hT α hα).trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith : _ ≤ (2 : ℝ)) hlog_pos.le) hC.le).trans_eq
        (by ring))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 - δ) := ⟨le_rfl, by linarith⟩
    have hg0_nn : 0 ≤ (1 / (T * logScale T)) * ∫ t in (0 : ℝ)..T,
        ‖montgomeryZeroSum T (T ^ (0 : ℝ)) t - montgomeryExplicitMain (T ^ (0 : ℝ)) t‖ ^ 2 :=
      mul_nonneg
        (one_div_nonneg.mpr (mul_nonneg (by linarith) (logScale_nonneg (by linarith))))
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
    exact hg0_nn.trans (le_csSup ⟨2 * C / Real.log T, hub T hT⟩ (Set.mem_image_of_mem _ h0_mem))
  · filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
    exact csSup_le ⟨_, Set.mem_image_of_mem _ ⟨le_rfl, by linarith⟩⟩ (hub T hT)

end RiemannZeta.PairCorrelation
