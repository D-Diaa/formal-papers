module

public import PaperLib.Analysis.Complex.BlochCarleson.BlochMoebius
public import Mathlib.MeasureTheory.Integral.CircleAverage

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Radial Dyadic Boundary Averages of Bloch Functions

Constructs the radial dyadic boundary averages `Complex.blochDyadicAvg` of a holomorphic Bloch
function `b : Complex.DiskBlochSpace`, proves their convergence as `r → 1⁻`, proves that they form
a complex dyadic martingale starting at `b 0`, establishes the Carleson top-half approximation
bound `Complex.norm_blochDyadicAvg_sub_le` and adjacent jump bound
`Complex.norm_blochDyadicAvg_adj_sub_le`, and concludes the forward Makarov direction
`Complex.isBlochMartingale_re_blochDyadicAvg`.

## Main declarations

* `Complex.blochDyadicAvg`, `Complex.blochDyadicAvg_def`, `Complex.blochDyadicAvg_of_ge`:
  radial dyadic boundary averages on `[0, 1)`.
* `Complex.tendsto_blochDyadicAvg`, `Complex.blochDyadicAvg_zero`,
  `Complex.isDyadicMartingale_blochDyadicAvg`: existence of the radial limit, mean-value identity
  at generation `0`, and the dyadic martingale property.
* `Complex.norm_blochDyadicAvg_sub_le`, `Complex.norm_blochDyadicAvg_adj_sub_le`,
  `Complex.isBlochMartingale_re_blochDyadicAvg`: top-half Carleson box bound (`45 * b.seminorm`),
  circular adjacent jump bound (`90 * b.seminorm`), and forward Makarov correspondence.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

section ForwardMakarov

private noncomputable def unitCircleTurn (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * θ)

@[fun_prop] private lemma continuous_unitCircleTurn : Continuous unitCircleTurn := by
  unfold unitCircleTurn; fun_prop

private lemma norm_unitCircleTurn (θ : ℝ) : ‖unitCircleTurn θ‖ = 1 := by
  rw [unitCircleTurn, show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
    ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma unitCircleTurn_periodic (θ : ℝ) : unitCircleTurn (θ + 1) = unitCircleTurn θ := by
  rw [unitCircleTurn, unitCircleTurn, show 2 * (Real.pi : ℂ) * Complex.I * ((θ + 1 : ℝ) : ℂ) =
    2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma hasDerivAt_unitCircleTurn (θ : ℝ) :
    HasDerivAt unitCircleTurn (2 * Real.pi * Complex.I * unitCircleTurn θ) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
      (2 * Real.pi * Complex.I) θ := by
    simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (2 * Real.pi * Complex.I : ℂ)
  refine (hlin.cexp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · simp [unitCircleTurn]
  · simp [unitCircleTurn]; ring

private lemma r_mul_unitCircleTurn_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * unitCircleTurn θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, norm_unitCircleTurn, mul_one]
  exact hr1

private lemma hasDerivAt_radial_arc_integral (b : DiskBlochSpace) (u v : ℝ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun s : ℝ ↦ ∫ θ in u..v, b ((s : ℂ) * unitCircleTurn θ))
      ((b ((r : ℂ) * unitCircleTurn v) - b ((r : ℂ) * unitCircleTurn u)) /
        (2 * Real.pi * Complex.I * (r : ℂ))) r := by
  set δ : ℝ := min (r / 2) ((1 - r) / 2)
  have hδ : 0 < δ := lt_min (half_pos hr0) (half_pos (sub_pos.mpr hr1))
  set R₀ : ℝ := r + δ
  have hR₀_lt : R₀ < 1 := by dsimp [R₀, δ]; linarith [min_le_right (r / 2) ((1 - r) / 2)]
  have hs_ball : ∀ s ∈ ball r δ, ∀ θ : ℝ, (s : ℂ) * unitCircleTurn θ ∈ ball (0 : ℂ) R₀ := by
    intro s hs θ
    have hs_pos : 0 < s := by
      linarith [(abs_lt.mp (mem_ball.mp hs)).1, min_le_left (r / 2) ((1 - r) / 2)]
    have hs_lt : s < R₀ := by dsimp [R₀]; linarith [(abs_lt.mp (mem_ball.mp hs)).2]
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs_pos.le, norm_unitCircleTurn, mul_one]
    exact hs_lt
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    (b.analyticOnNhd.deriv.continuousOn.mono (closedBall_subset_ball hR₀_lt))
  have hnhds : ball r δ ∈ 𝓝 r := ball_mem_nhds r hδ
  have hderiv_r : HasDerivAt (fun s : ℝ ↦ ∫ θ in u..v, b ((s : ℂ) * unitCircleTurn θ))
      (∫ θ in u..v, deriv b ((r : ℂ) * unitCircleTurn θ) * unitCircleTurn θ) r := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (s : ℝ) (θ : ℝ) ↦ b ((s : ℂ) * unitCircleTurn θ))
      (F' := fun (s : ℝ) (θ : ℝ) ↦ deriv b ((s : ℂ) * unitCircleTurn θ) * unitCircleTurn θ)
      (bound := fun _ ↦ max M 0) hnhds ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hnhds] with s hs
      exact (b.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun θ ↦
        ball_subset_ball hR₀_lt.le (hs_ball s hs θ)).aestronglyMeasurable
    · exact (b.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun θ ↦
        r_mul_unitCircleTurn_mem_ball hr0.le hr1 θ).intervalIntegrable u v
    · exact ((b.analyticOnNhd.deriv.continuousOn.comp_continuous (by fun_prop) fun θ ↦
        r_mul_unitCircleTurn_mem_ball hr0.le hr1 θ).mul (by fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ s hs ↦ ?_
      rw [norm_mul, norm_unitCircleTurn, mul_one]
      exact (hM _ (ball_subset_closedBall (hs_ball s hs θ))).trans (le_max_left M 0)
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ s hs ↦ ?_
      have hb_at := (b.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hR₀_lt.le (hs_ball s hs θ)))).hasDerivAt
      have hs_at : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * unitCircleTurn θ) (unitCircleTurn θ) s := by
        simpa [one_mul] using Complex.ofRealCLM.hasDerivAt.mul_const (unitCircleTurn θ)
      simpa [Function.comp_def] using hb_at.comp s hs_at
  have hc_ne : (2 * Real.pi * Complex.I * (r : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hr0.ne']
  have hθ_deriv : ∀ θ ∈ uIcc u v,
      HasDerivAt (fun t : ℝ ↦ b ((r : ℂ) * unitCircleTurn t) / (2 * Real.pi * Complex.I * (r : ℂ)))
        (deriv b ((r : ℂ) * unitCircleTurn θ) * unitCircleTurn θ) θ := fun θ _ ↦ by
    have hb_at := (b.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (r_mul_unitCircleTurn_mem_ball hr0.le hr1 θ))).hasDerivAt
    have hcomp := (hb_at.comp θ ((hasDerivAt_unitCircleTurn θ).const_mul (r : ℂ))).div_const
      (2 * Real.pi * Complex.I * (r : ℂ))
    refine hcomp.congr_deriv ?_
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    field_simp [hc_ne, hr_ne]
  have hint : IntervalIntegrable
      (fun θ ↦ deriv b ((r : ℂ) * unitCircleTurn θ) * unitCircleTurn θ) volume u v :=
    ((b.analyticOnNhd.deriv.continuousOn.comp_continuous (by fun_prop) fun θ ↦
      r_mul_unitCircleTurn_mem_ball hr0.le hr1 θ).mul (by fun_prop)).intervalIntegrable u v
  rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt hθ_deriv hint, ← sub_div] at hderiv_r

private lemma norm_sub_of_radial_turn_dist (b : DiskBlochSpace) {r θ₁ θ₂ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖b ((r : ℂ) * unitCircleTurn θ₁) - b ((r : ℂ) * unitCircleTurn θ₂)‖ ≤
      (2 * Real.pi * |θ₁ - θ₂| / (1 - r ^ 2)) * b.seminorm := by
  let g' : ℝ → ℂ := fun t ↦
    deriv b ((r : ℂ) * unitCircleTurn t) * ((r : ℂ) * (2 * Real.pi * Complex.I * unitCircleTurn t))
  have hderiv : ∀ t ∈ uIcc θ₂ θ₁,
      HasDerivAt (fun θ : ℝ ↦ b ((r : ℂ) * unitCircleTurn θ)) (g' t) t := fun t _ ↦ by
    have hb_at := (b.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (r_mul_unitCircleTurn_mem_ball hr0 hr1 t))).hasDerivAt
    simpa [Function.comp_def, g'] using hb_at.comp t ((hasDerivAt_unitCircleTurn t).const_mul _)
  have hg'_cont : Continuous g' :=
    (b.analyticOnNhd.deriv.continuousOn.comp_continuous (by fun_prop) fun t ↦
      r_mul_unitCircleTurn_mem_ball hr0 hr1 t).mul (by fun_prop)
  have hg'_bd : ∀ t : ℝ, ‖g' t‖ ≤ (2 * Real.pi / (1 - r ^ 2)) * b.seminorm := fun t ↦ by
    dsimp [g']
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hr0,
      Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      norm_unitCircleTurn, mul_one]
    have hpt := b.one_sub_sq_mul_norm_deriv_le_seminorm (r_mul_unitCircleTurn_mem_ball hr0 hr1 t)
    rw [norm_mul, Complex.norm_of_nonneg hr0, norm_unitCircleTurn, mul_one] at hpt
    have h1r : 0 < 1 - r ^ 2 := by nlinarith
    have hd : ‖deriv b ((r : ℂ) * unitCircleTurn t)‖ ≤ b.seminorm / (1 - r ^ 2) := by
      rwa [le_div_iff₀' h1r]
    calc ‖deriv b ((r : ℂ) * unitCircleTurn t)‖ * (r * (2 * Real.pi))
        ≤ (b.seminorm / (1 - r ^ 2)) * (1 * (2 * Real.pi)) :=
            mul_le_mul hd (mul_le_mul_of_nonneg_right hr1.le (by positivity)) (by positivity)
              (div_nonneg b.seminorm_nonneg h1r.le)
      _ = (2 * Real.pi / (1 - r ^ 2)) * b.seminorm := by ring
  calc ‖b ((r : ℂ) * unitCircleTurn θ₁) - b ((r : ℂ) * unitCircleTurn θ₂)‖
      = ‖∫ t in θ₂..θ₁, g' t‖ := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hg'_cont.intervalIntegrable _ _)]
    _ ≤ ((2 * Real.pi / (1 - r ^ 2)) * b.seminorm) * |θ₁ - θ₂| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hg'_bd t
    _ = (2 * Real.pi * |θ₁ - θ₂| / (1 - r ^ 2)) * b.seminorm := by ring

private lemma norm_radial_sub_le_log (b : DiskBlochSpace) (θ : ℝ) {r₀ s : ℝ}
    (hr₀0 : 0 ≤ r₀) (hs_ge : r₀ ≤ s) (hs2 : s < 1) :
    ‖b ((s : ℂ) * unitCircleTurn θ) - b ((r₀ : ℂ) * unitCircleTurn θ)‖ ≤
      Real.log ((1 - r₀) / (1 - s)) * b.seminorm := by
  have h1s : 0 < 1 - s := by linarith
  have h1r₀ : 0 < 1 - r₀ := by linarith
  let g' : ℝ → ℂ := fun t ↦ deriv b ((t : ℂ) * unitCircleTurn θ) * unitCircleTurn θ
  have hderiv : ∀ t ∈ uIcc r₀ s,
      HasDerivAt (fun x : ℝ ↦ b ((x : ℂ) * unitCircleTurn θ)) (g' t) t := fun t ht ↦ by
    rw [uIcc_of_le hs_ge] at ht
    have hb_at := (b.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (r_mul_unitCircleTurn_mem_ball (hr₀0.trans ht.1)
        (ht.2.trans_lt hs2) θ))).hasDerivAt
    have ht_at : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * unitCircleTurn θ) (unitCircleTurn θ) t := by
      simpa [one_mul] using Complex.ofRealCLM.hasDerivAt.mul_const (unitCircleTurn θ)
    simpa [Function.comp_def, g'] using hb_at.comp t ht_at
  have hg'_cont : ContinuousOn g' (uIcc r₀ s) := by
    rw [uIcc_of_le hs_ge]
    exact (b.analyticOnNhd.deriv.continuousOn.comp ((Complex.continuous_ofReal.mul
      continuous_const).continuousOn) fun t (ht : t ∈ Icc r₀ s) ↦
      r_mul_unitCircleTurn_mem_ball (hr₀0.trans ht.1) (ht.2.trans_lt hs2) θ).mul continuousOn_const
  have hlog_int : ∫ t in r₀..s, (1 - t)⁻¹ = Real.log ((1 - r₀) / (1 - s)) := by
    have hd : ∀ t ∈ uIcc r₀ s, HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (1 - t)⁻¹ t := by
      intro t ht; rw [uIcc_of_le hs_ge] at ht
      have h1t : 1 - t ≠ 0 := by linarith [ht.2.trans_lt hs2]
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      refine (hd1.log h1t).neg.congr_deriv ?_
      field_simp [h1t]
    have hc : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹) (uIcc r₀ s) := by
      rw [uIcc_of_le hs_ge]
      exact ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
        fun t ht ↦ by linarith [ht.2.trans_lt hs2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
      Real.log_div h1r₀.ne' h1s.ne']; ring
  calc ‖b ((s : ℂ) * unitCircleTurn θ) - b ((r₀ : ℂ) * unitCircleTurn θ)‖
      = ‖∫ t in r₀..s, g' t‖ := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg'_cont.intervalIntegrable]
    _ ≤ ∫ t in r₀..s, ‖g' t‖ := intervalIntegral.norm_integral_le_integral_norm hs_ge
    _ ≤ ∫ t in r₀..s, b.seminorm * (1 - t)⁻¹ :=
          intervalIntegral.integral_mono_on hs_ge hg'_cont.norm.intervalIntegrable
            (ContinuousOn.intervalIntegrable (by
              rw [uIcc_of_le hs_ge]
              exact continuousOn_const.mul (ContinuousOn.inv₀
                (continuous_const.sub continuous_id).continuousOn
                fun t ht ↦ by linarith [ht.2.trans_lt hs2])))
            fun t ht ↦ by
              have ht0 : 0 ≤ t := hr₀0.trans ht.1
              have ht1 : t < 1 := ht.2.trans_lt hs2
              have hpt := b.one_sub_sq_mul_norm_deriv_le_seminorm
                (r_mul_unitCircleTurn_mem_ball ht0 ht1 θ)
              rw [norm_mul, Complex.norm_of_nonneg ht0, norm_unitCircleTurn, mul_one] at hpt
              have hnorm_g : ‖g' t‖ = ‖deriv b ((t : ℂ) * unitCircleTurn θ)‖ := by
                dsimp [g']; rw [norm_mul, norm_unitCircleTurn, mul_one]
              rw [hnorm_g, ← div_eq_mul_inv, le_div_iff₀' (by linarith)]
              exact (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)).trans hpt
    _ = Real.log ((1 - r₀) / (1 - s)) * b.seminorm := by
          rw [intervalIntegral.integral_const_mul, hlog_int, mul_comm]

private lemma norm_radial_arc_deriv_sub_anchor_le (b : DiskBlochSpace) {u v : ℝ} (hu : u ≤ v)
    {r₀ s : ℝ} (hr₀0 : 0 ≤ r₀) (hs1 : 1 / 2 ≤ s) (hs_ge : r₀ ≤ s) (hs2 : s < 1) :
    ‖(b ((s : ℂ) * unitCircleTurn v) - b ((s : ℂ) * unitCircleTurn u)) /
        (2 * Real.pi * Complex.I * (s : ℂ))‖ ≤
      (b.seminorm / Real.pi) *
        (2 * Real.pi * (v - u) / (1 - r₀) + 2 * Real.log ((1 - r₀) / (1 - s))) := by
  have hs0 : 0 < s := by linarith
  have h1s : 0 < 1 - s := by linarith
  have h1r₀ : 0 < 1 - r₀ := by linarith
  have hang_bd := norm_sub_of_radial_turn_dist b hr₀0 (hs_ge.trans_lt hs2) (θ₁ := v) (θ₂ := u)
  rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hang_bd
  have hang_bd' : ‖b ((r₀ : ℂ) * unitCircleTurn v) - b ((r₀ : ℂ) * unitCircleTurn u)‖ ≤
      (2 * Real.pi * (v - u) / (1 - r₀)) * b.seminorm := by
    refine hang_bd.trans (mul_le_mul_of_nonneg_right ?_ b.seminorm_nonneg)
    rw [div_le_div_iff₀ (by nlinarith) h1r₀]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hnum : ‖b ((s : ℂ) * unitCircleTurn v) - b ((s : ℂ) * unitCircleTurn u)‖ ≤
      (2 * Real.pi * (v - u) / (1 - r₀) + 2 * Real.log ((1 - r₀) / (1 - s))) * b.seminorm := by
    have htri1 := norm_add_le (b ((s : ℂ) * unitCircleTurn v) - b ((r₀ : ℂ) * unitCircleTurn v))
      (b ((r₀ : ℂ) * unitCircleTurn v) - b ((s : ℂ) * unitCircleTurn u))
    have htri2 := norm_add_le (b ((r₀ : ℂ) * unitCircleTurn v) - b ((r₀ : ℂ) * unitCircleTurn u))
      (b ((r₀ : ℂ) * unitCircleTurn u) - b ((s : ℂ) * unitCircleTurn u))
    rw [sub_add_sub_cancel] at htri1 htri2
    rw [norm_sub_rev (b ((r₀ : ℂ) * unitCircleTurn u))] at htri2
    linarith [norm_radial_sub_le_log b v hr₀0 hs_ge hs2, norm_radial_sub_le_log b u hr₀0 hs_ge hs2]
  have hden : Real.pi ≤ ‖(2 * Real.pi * Complex.I * (s : ℂ))‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_of_nonneg hs0.le]
    nlinarith [Real.pi_pos]
  have hden_pos : 0 < ‖(2 * Real.pi * Complex.I * (s : ℂ))‖ := by linarith [Real.pi_pos]
  have hfac_nn : 0 ≤ (b.seminorm / Real.pi) *
      (2 * Real.pi * (v - u) / (1 - r₀) + 2 * Real.log ((1 - r₀) / (1 - s))) :=
    mul_nonneg (div_nonneg b.seminorm_nonneg Real.pi_pos.le) (add_nonneg
      (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) h1r₀.le)
      (mul_nonneg zero_le_two (Real.log_nonneg (by rw [one_le_div h1s]; linarith))))
  rw [norm_div, div_le_iff₀ hden_pos]
  calc ‖b ((s : ℂ) * unitCircleTurn v) - b ((s : ℂ) * unitCircleTurn u)‖
      ≤ (b.seminorm / Real.pi) *
          (2 * Real.pi * (v - u) / (1 - r₀) + 2 * Real.log ((1 - r₀) / (1 - s))) * Real.pi := by
          have heq : (b.seminorm / Real.pi) *
              (2 * Real.pi * (v - u) / (1 - r₀) + 2 * Real.log ((1 - r₀) / (1 - s))) * Real.pi =
              (2 * Real.pi * (v - u) / (1 - r₀) + 2 * Real.log ((1 - r₀) / (1 - s))) *
                b.seminorm := by field_simp [Real.pi_ne_zero]
          rwa [heq]
    _ ≤ (b.seminorm / Real.pi) *
          (2 * Real.pi * (v - u) / (1 - r₀) + 2 * Real.log ((1 - r₀) / (1 - s))) *
          ‖(2 * Real.pi * Complex.I * (s : ℂ))‖ := mul_le_mul_of_nonneg_left hden hfac_nn

private lemma radial_arc_integral_sub_anchor_le (b : DiskBlochSpace) {u v : ℝ} (hu : u ≤ v)
    {r₀ r₁ r₂ : ℝ} (hr₀ : 1 / 2 ≤ r₀) (hr₁ : r₀ ≤ r₁) (hle : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    ‖(∫ θ in u..v, b ((r₂ : ℂ) * unitCircleTurn θ)) -
        (∫ θ in u..v, b ((r₁ : ℂ) * unitCircleTurn θ))‖ ≤
      (b.seminorm / Real.pi) *
        ((2 * Real.pi * (v - u) / (1 - r₀) + 2) * ((1 - r₁) - (1 - r₂)) +
          2 * (1 - r₁) * Real.log ((1 - r₀) / (1 - r₁)) -
          2 * (1 - r₂) * Real.log ((1 - r₀) / (1 - r₂))) := by
  set K : ℝ := 2 * Real.pi * (v - u) / (1 - r₀)
  let G' : ℝ → ℂ := fun s ↦
    (b ((s : ℂ) * unitCircleTurn v) - b ((s : ℂ) * unitCircleTurn u)) /
      (2 * Real.pi * Complex.I * (s : ℂ))
  have hG'_cont : ContinuousOn G' (uIcc r₁ r₂) := by
    rw [uIcc_of_le hle]
    have hc_pt : ∀ θ : ℝ, ContinuousOn (fun s : ℝ ↦ b ((s : ℂ) * unitCircleTurn θ))
        (Icc r₁ r₂) := fun θ ↦
      b.differentiableOn.continuousOn.comp ((Complex.continuous_ofReal.mul
        continuous_const).continuousOn) fun s hs ↦
        r_mul_unitCircleTurn_mem_ball (by linarith [hs.1]) (hs.2.trans_lt hr₂) θ
    refine ((hc_pt v).sub (hc_pt u)).div
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn) fun s hs ↦ ?_
    have hs0 : 0 < s := by linarith [hs.1]
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hs0.ne']
  have hftc : ∫ s in r₁..r₂, G' s =
      (∫ θ in u..v, b ((r₂ : ℂ) * unitCircleTurn θ)) -
        (∫ θ in u..v, b ((r₁ : ℂ) * unitCircleTurn θ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
      rw [uIcc_of_le hle] at hs
      exact hasDerivAt_radial_arc_integral b u v (by linarith [hs.1]) (hs.2.trans_lt hr₂))
      hG'_cont.intervalIntegrable
  let Ψ : ℝ → ℝ := fun s ↦ -((K + 2) * (1 - s) + 2 * (1 - s) * Real.log ((1 - r₀) / (1 - s)))
  have hΨ_deriv : ∀ s ∈ uIcc r₁ r₂,
      HasDerivAt Ψ (K + 2 * Real.log ((1 - r₀) / (1 - s))) s := by
    intro s hs; rw [uIcc_of_le hle] at hs
    have h1s : 0 < 1 - s := by linarith [hs.2.trans_lt hr₂]
    have h1r0 : 0 < 1 - r₀ := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have hd_inv : HasDerivAt (fun x : ℝ ↦ (1 - r₀) / (1 - x))
        ((0 * (1 - s) - (1 - r₀) * (-1)) / (1 - s) ^ 2) s :=
      (hasDerivAt_const s (1 - r₀)).div hd1 h1s.ne'
    have hd_log := hd_inv.log (div_pos h1r0 h1s).ne'
    refine ((hd1.const_mul (K + 2)).add ((hd1.const_mul 2).mul hd_log)).neg.congr_deriv ?_
    field_simp [h1s.ne', h1r0.ne']; ring
  have hΨ_cont : ContinuousOn (fun s : ℝ ↦ K + 2 * Real.log ((1 - r₀) / (1 - s))) (uIcc r₁ r₂) := by
    rw [uIcc_of_le hle]
    exact continuousOn_const.add (continuousOn_const.mul (ContinuousOn.log
      (continuousOn_const.div (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ by linarith [hs.2.trans_lt hr₂])
      fun s hs ↦ div_ne_zero (by linarith) (by linarith [hs.2.trans_lt hr₂])))
  have hΨ_int : ∫ s in r₁..r₂, (K + 2 * Real.log ((1 - r₀) / (1 - s))) =
      (K + 2) * ((1 - r₁) - (1 - r₂)) + 2 * (1 - r₁) * Real.log ((1 - r₀) / (1 - r₁)) -
        2 * (1 - r₂) * Real.log ((1 - r₀) / (1 - r₂)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ_deriv hΨ_cont.intervalIntegrable]
    dsimp [Ψ]; ring
  calc ‖(∫ θ in u..v, b ((r₂ : ℂ) * unitCircleTurn θ)) -
          (∫ θ in u..v, b ((r₁ : ℂ) * unitCircleTurn θ))‖
      = ‖∫ s in r₁..r₂, G' s‖ := by rw [hftc]
    _ ≤ ∫ s in r₁..r₂, ‖G' s‖ := intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ s in r₁..r₂, (b.seminorm / Real.pi) * (K + 2 * Real.log ((1 - r₀) / (1 - s))) :=
          intervalIntegral.integral_mono_on hle hG'_cont.norm.intervalIntegrable
            (hΨ_cont.const_mul _).intervalIntegrable fun s hs ↦
              norm_radial_arc_deriv_sub_anchor_le b hu (by linarith)
                (hr₀.trans (hr₁.trans hs.1)) (hr₁.trans hs.1) (hs.2.trans_lt hr₂)
    _ = _ := by rw [intervalIntegral.integral_const_mul, hΨ_int]

private lemma tendsto_one_sub_mul_log_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ (1 - r) * Real.log (c / (1 - r))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hc' : Continuous (fun r : ℝ ↦ 1 - r) := by fun_prop
          simpa using (hc'.tendsto 1).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.mpr hr)
  have ht0 : Tendsto (fun t : ℝ ↦ t * Real.log (c / t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ha : Tendsto (fun t : ℝ ↦ Real.log c * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc' : Continuous (fun t : ℝ ↦ Real.log c * t) := by fun_prop
      simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
    have hb : Tendsto (fun t : ℝ ↦ Real.log t * t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).congr' (by
        filter_upwards [self_mem_nhdsWithin] with t _; rw [Real.rpow_one])
    refine (by simpa using ha.sub hb : Tendsto _ _ (𝓝 (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht_pos : 0 < t)
    rw [Real.log_div hc.ne' ht_pos.ne']; ring
  exact ht0.comp hsub

private lemma exists_tendsto_radial_arc_integral (b : DiskBlochSpace) {u v : ℝ} (hu : u ≤ v) :
    ∃ L : ℂ, Tendsto (fun r : ℝ ↦ ∫ θ in u..v, b ((r : ℂ) * unitCircleTurn θ))
      (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  have _ : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε ↦ ?_⟩
  set K : ℝ := 2 * Real.pi * (v - u) / (1 - (1 / 2 : ℝ))
  set C : ℝ := (b.seminorm / Real.pi) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity [b.seminorm_nonneg]
  let φ : ℝ → ℝ := fun r ↦ (K + 2) * (1 - r) + 2 * ((1 - r) * Real.log ((1 / 2 : ℝ) / (1 - r)))
  have hφ_lim : Tendsto φ (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    dsimp [φ]
    have h1 : Tendsto (fun r : ℝ ↦ (K + 2) * (1 - r)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ (K + 2) * (1 - r)) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa using h1.add ((tendsto_one_sub_mul_log_div (by norm_num)).const_mul 2)
  have hφ_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), |φ r - 0| < ε / (2 * C) :=
    Metric.tendsto_nhds.mp hφ_lim (ε / (2 * C)) (by positivity)
  obtain ⟨S, hS_mem, hS_sub⟩ := Filter.Eventually.exists_mem
    (hφ_ev.and (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨(fun r : ℝ ↦ ∫ θ in u..v, b ((r : ℂ) * unitCircleTurn θ)) '' S,
    Filter.image_mem_map hS_mem, ?_⟩
  rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
  obtain ⟨hφ₁, h1_lo, h1_hi⟩ := hS_sub r₁ hr₁
  obtain ⟨hφ₂, h2_lo, h2_hi⟩ := hS_sub r₂ hr₂
  have hφ_nn : ∀ s : ℝ, 1 / 2 ≤ s → s < 1 → 0 ≤ φ s := fun s hs1 hs2 ↦ by
    dsimp [φ, K]
    have h1s : 0 < 1 - s := by linarith
    refine add_nonneg (mul_nonneg ?_ h1s.le) (mul_nonneg zero_le_two
      (mul_nonneg h1s.le (Real.log_nonneg (by rw [one_le_div h1s]; linarith))))
    exact add_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) (by norm_num))
      zero_le_two
  have hd_le : ∀ s₁ s₂ : ℝ, 1 / 2 ≤ s₁ → s₁ ≤ s₂ → s₂ < 1 → φ s₁ < ε / (2 * C) →
      ‖(∫ θ in u..v, b ((s₂ : ℂ) * unitCircleTurn θ)) -
        (∫ θ in u..v, b ((s₁ : ℂ) * unitCircleTurn θ))‖ < ε := by
    intro s₁ s₂ hs1 hle hs2 hub
    have hbd := radial_arc_integral_sub_anchor_le b hu (le_refl (1 / 2)) hs1 hle hs2
    have hlog2_nn : 0 ≤ 2 * (1 - s₂) * Real.log ((1 - (1 / 2 : ℝ)) / (1 - s₂)) :=
      mul_nonneg (mul_nonneg zero_le_two (by linarith))
        (Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith))
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    have hrhs_le : (K + 2) * ((1 - s₁) - (1 - s₂)) +
        2 * (1 - s₁) * Real.log ((1 - (1 / 2 : ℝ)) / (1 - s₁)) -
        2 * (1 - s₂) * Real.log ((1 - (1 / 2 : ℝ)) / (1 - s₂)) ≤ φ s₁ := by
      have hK_nn : 0 ≤ K + 2 := add_nonneg
        (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) (by norm_num)) zero_le_two
      dsimp [φ]; rw [← h12]
      nlinarith [mul_nonneg hK_nn (show 0 ≤ 1 - s₂ by linarith)]
    calc ‖(∫ θ in u..v, b ((s₂ : ℂ) * unitCircleTurn θ)) -
            (∫ θ in u..v, b ((s₁ : ℂ) * unitCircleTurn θ))‖
        ≤ (b.seminorm / Real.pi) * φ s₁ :=
            hbd.trans (mul_le_mul_of_nonneg_left hrhs_le
              (div_nonneg b.seminorm_nonneg Real.pi_pos.le))
      _ ≤ C * (ε / (2 * C)) :=
            mul_le_mul (by dsimp [C]; linarith) hub.le (hφ_nn s₁ hs1 (hle.trans_lt hs2)) hC_pos.le
      _ = ε / 2 := by field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε
  rw [dist_eq_norm]
  rcases le_total r₁ r₂ with hle | hle
  · rw [norm_sub_rev]
    have hφ₁' : φ r₁ < ε / (2 * C) := by
      simpa [sub_zero, abs_of_nonneg (hφ_nn r₁ h1_lo.le h1_hi)] using hφ₁
    exact hd_le r₁ r₂ h1_lo.le hle h2_hi hφ₁'
  · have hφ₂' : φ r₂ < ε / (2 * C) := by
      simpa [sub_zero, abs_of_nonneg (hφ_nn r₂ h2_lo.le h2_hi)] using hφ₂
    exact hd_le r₂ r₁ h2_lo.le hle h1_hi hφ₂'

/-- Radial boundary dyadic average `b_I = lim_{r → 1⁻} 2 ^ n ∫_{k/2^n}^{(k+1)/2^n} b(r e^{2πiθ}) dθ`
of `b : DiskBlochSpace` on `unitDyadicInterval n k` (normalized to `0` for `2 ^ n ≤ k`). -/
noncomputable def blochDyadicAvg (b : DiskBlochSpace) (n k : ℕ) : ℂ :=
  if k < 2 ^ n then
    limUnder (𝓝[<] (1 : ℝ)) fun r : ℝ ↦
      ((2 : ℝ) ^ n : ℂ) * ∫ θ in ((k : ℝ) / (2 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
        b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ))
  else 0

/-- Definitional unfolding of `Complex.blochDyadicAvg`. -/
lemma blochDyadicAvg_def (b : DiskBlochSpace) (n k : ℕ) :
    blochDyadicAvg b n k =
      if k < 2 ^ n then
        limUnder (𝓝[<] (1 : ℝ)) fun r : ℝ ↦
          ((2 : ℝ) ^ n : ℂ) * ∫ θ in ((k : ℝ) / (2 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
            b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ))
      else 0 := rfl

@[simp, grind =] lemma blochDyadicAvg_of_ge (b : DiskBlochSpace) {n k : ℕ} (hk : 2 ^ n ≤ k) :
    blochDyadicAvg b n k = 0 := by
  rw [blochDyadicAvg_def]; simp [not_lt.mpr hk]

/-- Radial convergence of the dyadic arc averages of `b : DiskBlochSpace` to `blochDyadicAvg b n k`
as `r → 1⁻`. -/
theorem tendsto_blochDyadicAvg (b : DiskBlochSpace) {n k : ℕ} (hk : k < 2 ^ n) :
    Tendsto (fun r : ℝ ↦
      ((2 : ℝ) ^ n : ℂ) * ∫ θ in ((k : ℝ) / (2 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
        b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (blochDyadicAvg b n k)) := by
  have hu : (k : ℝ) / (2 : ℝ) ^ n ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr; omega
  obtain ⟨L, hL⟩ := exists_tendsto_radial_arc_integral b hu
  have hmul : Tendsto (fun r : ℝ ↦
      ((2 : ℝ) ^ n : ℂ) * ∫ θ in ((k : ℝ) / (2 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
        b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (((2 : ℝ) ^ n : ℂ) * L)) := by
    simpa [unitCircleTurn] using hL.const_mul (((2 : ℝ) ^ n : ℂ))
  have _ : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  simp only [blochDyadicAvg_def, hk, ↓reduceIte, hmul.limUnder_eq]
  exact hmul

/-- At generation `0`, `blochDyadicAvg b 0 0` equals `b 0` by the mean-value property. -/
@[simp] theorem blochDyadicAvg_zero (b : DiskBlochSpace) :
    blochDyadicAvg b 0 0 = b 0 := by
  have _ : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  have ht := tendsto_blochDyadicAvg b (n := 0) (k := 0) (by norm_num)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  simp only [pow_zero, Nat.cast_zero, div_one, zero_add, Nat.cast_one, one_mul]
  have hdiff : DiffContOnCl ℂ b (ball (0 : ℂ) |r|) := by
    rw [abs_of_pos hr0]
    exact (b.differentiableOn.mono (closedBall_subset_ball hr1)).diffContOnCl_ball subset_rfl
  have hmv := hdiff.circleAverage
  rw [Real.circleAverage_def, Complex.real_smul] at hmv
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun φ : ℝ ↦ b (circleMap 0 r φ)) (a := (0 : ℝ)) (b := 1)
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  simp only [mul_zero, mul_one, Complex.real_smul] at hsub
  have hcongr : (∫ x in (0 : ℝ)..1, b (circleMap 0 r (2 * Real.pi * x))) =
      ∫ θ in (0 : ℝ)..1, b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [circleMap, zero_add]
      rw [show ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I * θ by
        push_cast; ring]
  rw [← hcongr, hsub, hmv]

/-- The radial boundary dyadic averages of any `b : DiskBlochSpace` form a dyadic martingale. -/
theorem isDyadicMartingale_blochDyadicAvg (b : DiskBlochSpace) :
    IsDyadicMartingale (blochDyadicAvg b) := fun n k hk ↦ by
  have _ : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  have hk0 : 2 * k < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have hk1 : 2 * k + 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
  refine tendsto_nhds_unique (tendsto_blochDyadicAvg b hk)
    (((tendsto_blochDyadicAvg b hk0).add (tendsto_blochDyadicAvg b hk1)).const_smul
      (1 / 2 : ℝ) |>.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hcont : Continuous fun θ : ℝ ↦
      b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ)) :=
    b.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun θ ↦ by
      simpa [unitCircleTurn] using r_mul_unitCircleTurn_mem_ball hr0.le hr1 θ
  have ha : ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / (2 : ℝ) ^ n := by
    push_cast; rw [pow_succ]; ring
  have hc : (((2 * k + 1 + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (n + 1) =
      (((k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n := by push_cast; rw [pow_succ]; ring
  rw [ha, hc]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) ((k : ℝ) / (2 : ℝ) ^ n)
      ((((2 * k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (n + 1)))
    (hcont.intervalIntegrable (μ := volume) ((((2 * k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (n + 1))
      ((((k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n))
  rw [Complex.real_smul, ← mul_add, hsplit, ← mul_assoc]
  congr 1
  push_cast; rw [pow_succ]; ring

private lemma norm_blochDyadicAvg_sub_radial_avg_le (b : DiskBlochSpace) {n k : ℕ}
    (hk : k < 2 ^ n) :
    ‖blochDyadicAvg b n k -
        ((2 : ℝ) ^ n : ℂ) * ∫ θ in ((k : ℝ) / (2 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
          b (((1 - (2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ))‖ ≤
      3 * b.seminorm := by
  set u := (k : ℝ) / (2 : ℝ) ^ n; set v := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
  have huv : v - u = (2 : ℝ)⁻¹ ^ n := by dsimp [u, v]; push_cast; rw [inv_pow]; ring
  have hu_le : u ≤ v := by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity]
  set r₀ : ℝ := 1 - (2 : ℝ)⁻¹ ^ (n + 1)
  have hr₀_half : 1 / 2 ≤ r₀ := by
    dsimp [r₀]
    linarith [pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      (show 1 ≤ n + 1 by omega)]
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) by positivity]
  have h1r₀ : 1 - r₀ = (2 : ℝ)⁻¹ ^ (n + 1) := by dsimp [r₀]; ring
  have _ : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  have ht := ((tendsto_blochDyadicAvg b hk).sub_const
    (((2 : ℝ) ^ n : ℂ) *
      ∫ θ in u..v, b ((r₀ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ)))).norm
  let ψ : ℝ → ℝ := fun r ↦
    (2 : ℝ) ^ n * (b.seminorm / Real.pi) *
      ((4 * Real.pi + 2) * ((1 - r₀) - (1 - r)) - 2 * ((1 - r) * Real.log ((1 - r₀) / (1 - r))))
  have hψ_lim : Tendsto ψ (𝓝[<] (1 : ℝ))
      (𝓝 ((2 : ℝ) ^ n * (b.seminorm / Real.pi) * ((4 * Real.pi + 2) * (1 - r₀)))) := by
    dsimp [ψ]
    have h1 : Tendsto (fun r : ℝ ↦ (4 * Real.pi + 2) * ((1 - r₀) - (1 - r)))
        (𝓝[<] (1 : ℝ)) (𝓝 ((4 * Real.pi + 2) * (1 - r₀))) := by
      have hc : Continuous (fun r : ℝ ↦ (4 * Real.pi + 2) * ((1 - r₀) - (1 - r))) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa [sub_zero] using
      (h1.sub ((tendsto_one_sub_mul_log_div (by linarith)).const_mul 2)).const_mul _
  have hlim_bd : ‖blochDyadicAvg b n k -
      ((2 : ℝ) ^ n : ℂ) * ∫ θ in u..v, b ((r₀ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ))‖ ≤
      (2 : ℝ) ^ n * (b.seminorm / Real.pi) * ((4 * Real.pi + 2) * (1 - r₀)) :=
    le_of_tendsto_of_tendsto ht hψ_lim <| by
      filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with r ⟨hr_gt, hr_lt⟩
      have hbd := radial_arc_integral_sub_anchor_le b hu_le hr₀_half le_rfl hr_gt.le hr_lt
      have hvu_eq : 2 * Real.pi * (v - u) / (1 - r₀) = 4 * Real.pi := by
        rw [huv, h1r₀, pow_succ]; field_simp; ring
      rw [hvu_eq, div_self (by linarith), Real.log_one, mul_zero, add_zero] at hbd
      have hbd' : ‖(∫ θ in u..v, b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ))) -
          (∫ θ in u..v, b ((r₀ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ)))‖ ≤
          (b.seminorm / Real.pi) *
            ((4 * Real.pi + 2) * ((1 - r₀) - (1 - r)) -
              2 * (1 - r) * Real.log ((1 - r₀) / (1 - r))) := hbd
      rw [← mul_sub, norm_mul, Complex.norm_pow, Complex.norm_of_nonneg zero_le_two]
      exact (mul_le_mul_of_nonneg_left hbd' (by positivity)).trans_eq (by dsimp [ψ]; ring)
  refine hlim_bd.trans ?_
  rw [show (2 : ℝ) ^ n * (b.seminorm / Real.pi) * ((4 * Real.pi + 2) * (1 - r₀)) =
      ((2 * Real.pi + 1) / Real.pi) * b.seminorm by
    rw [h1r₀, pow_succ, inv_pow]; field_simp [Real.pi_ne_zero]; ring]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])) b.seminorm_nonneg

/-- Dyadic top-half estimate: if `z = r e^{2πiφ} ∈ ball (0 : ℂ) 1` lies in the top half of the
Carleson box over `unitDyadicInterval n k` (`2⁻¹ ^ (n + 1) ≤ 1 - r ≤ 2⁻¹ ^ n` and
`|φ - k / 2 ^ n| ≤ 2 * 2⁻¹ ^ n`), then `‖blochDyadicAvg b n k - b z‖ ≤ 45 * b.seminorm`. -/
theorem norm_blochDyadicAvg_sub_le (b : DiskBlochSpace) {n k : ℕ} (hk : k < 2 ^ n)
    {r φ : ℝ} (hr0 : 0 ≤ r) (hr_lo : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 - r)
    (hr_hi : 1 - r ≤ (2 : ℝ)⁻¹ ^ n) (hφ : |φ - (k : ℝ) / (2 : ℝ) ^ n| ≤ 2 * (2 : ℝ)⁻¹ ^ n) :
    ‖blochDyadicAvg b n k - b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ))‖ ≤
      45 * b.seminorm := by
  have h1 := norm_blochDyadicAvg_sub_radial_avg_le b hk
  set u := (k : ℝ) / (2 : ℝ) ^ n; set v := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
  have huv : v - u = (2 : ℝ)⁻¹ ^ n := by dsimp [u, v]; push_cast; rw [inv_pow]; ring
  have hu_le : u ≤ v := by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity]
  set r₀ : ℝ := 1 - (2 : ℝ)⁻¹ ^ (n + 1)
  have hr₀0 : 0 ≤ r₀ := by
    dsimp [r₀]
    linarith [pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      (show 1 ≤ n + 1 by omega)]
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) by positivity]
  have hr_le_r₀ : r ≤ r₀ := by dsimp [r₀]; linarith
  have hconst_int : ((2 : ℝ) ^ n : ℂ) * (∫ _ in u..v, b ((r₀ : ℂ) * unitCircleTurn φ)) =
      b ((r₀ : ℂ) * unitCircleTurn φ) := by
    rw [intervalIntegral.integral_const, huv, real_smul, ← mul_assoc,
      show ((2 : ℝ) ^ n : ℂ) * (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) = 1 by push_cast; rw [← mul_pow]; norm_num,
      one_mul]
  have h2 : ‖((2 : ℝ) ^ n : ℂ) *
        (∫ θ in u..v, b ((r₀ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ))) -
      b ((r₀ : ℂ) * unitCircleTurn φ)‖ ≤ (12 * Real.pi) * b.seminorm := by
    rw [← hconst_int]
    have hcont : Continuous fun θ : ℝ ↦ b ((r₀ : ℂ) * unitCircleTurn θ) :=
      b.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun θ ↦
        r_mul_unitCircleTurn_mem_ball hr₀0 hr₀_lt θ
    have hsub_int : (∫ θ in u..v, b ((r₀ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ))) -
        (∫ _ in u..v, b ((r₀ : ℂ) * unitCircleTurn φ)) =
        ∫ θ in u..v, (b ((r₀ : ℂ) * unitCircleTurn θ) - b ((r₀ : ℂ) * unitCircleTurn φ)) := by
      simpa [unitCircleTurn] using (intervalIntegral.integral_sub
        (hcont.intervalIntegrable (μ := volume) u v) (intervalIntegrable_const (μ := volume))).symm
    rw [← mul_sub, hsub_int, norm_mul, Complex.norm_pow, Complex.norm_of_nonneg zero_le_two]
    have hpt_bd : ∀ θ ∈ uIoc u v,
        ‖b ((r₀ : ℂ) * unitCircleTurn θ) - b ((r₀ : ℂ) * unitCircleTurn φ)‖ ≤
          (12 * Real.pi) * b.seminorm := fun θ hθ ↦ by
      rw [uIoc_of_le hu_le] at hθ
      have hdist : |θ - φ| ≤ 3 * (2 : ℝ)⁻¹ ^ n := by
        have htu : |θ - u| ≤ (2 : ℝ)⁻¹ ^ n :=
          abs_le.mpr ⟨by linarith [hθ.1, hu_le], by linarith [hθ.2]⟩
        have ht := abs_add_le (θ - u) (u - φ)
        rw [sub_add_sub_cancel, abs_sub_comm u φ] at ht; linarith
      have hang := norm_sub_of_radial_turn_dist b hr₀0 hr₀_lt (θ₁ := θ) (θ₂ := φ)
      have h1r₀_sq : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 - r₀ ^ 2 := by
        have h_eq : (2 : ℝ)⁻¹ ^ (n + 1) = 1 - r₀ := by dsimp [r₀]; ring
        nlinarith [hr₀0, hr₀_lt.le]
      refine hang.trans (mul_le_mul_of_nonneg_right ?_ b.seminorm_nonneg)
      rw [div_le_iff₀ (by nlinarith)]
      calc 2 * Real.pi * |θ - φ| ≤ 2 * Real.pi * (3 * (2 : ℝ)⁻¹ ^ n) := by gcongr
        _ = 12 * Real.pi * (2 : ℝ)⁻¹ ^ (n + 1) := by rw [pow_succ]; ring
        _ ≤ 12 * Real.pi * (1 - r₀ ^ 2) := by gcongr
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
    rw [abs_of_nonneg (sub_nonneg.mpr hu_le), huv] at hint_bd
    calc (2 : ℝ) ^ n *
          ‖∫ θ in u..v, (b ((r₀ : ℂ) * unitCircleTurn θ) - b ((r₀ : ℂ) * unitCircleTurn φ))‖
        ≤ (2 : ℝ) ^ n * (((12 * Real.pi) * b.seminorm) * (2 : ℝ)⁻¹ ^ n) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = (12 * Real.pi) * b.seminorm := by
          rw [mul_comm ((12 * Real.pi) * b.seminorm), ← mul_assoc, ← mul_pow]; norm_num
  have h3 : ‖b ((r₀ : ℂ) * unitCircleTurn φ) - b ((r : ℂ) * unitCircleTurn φ)‖ ≤ b.seminorm := by
    refine (norm_radial_sub_le_log b φ hr0 hr_le_r₀ hr₀_lt).trans ?_
    have hlog_le : Real.log ((1 - r) / (1 - r₀)) ≤ 1 := by
      have hrat : (1 - r) / (1 - r₀) ≤ 2 := by
        have h1r₀ : 1 - r₀ = (2 : ℝ)⁻¹ ^ (n + 1) := by dsimp [r₀]; ring
        rw [h1r₀, div_le_iff₀ (by positivity)]
        linarith [hr_hi, show 2 * (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ n by rw [pow_succ]; ring]
      exact (Real.log_le_log (div_pos (by linarith) (by linarith)) hrat).trans
        (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2)])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hlog_le b.seminorm_nonneg
  have htri1 := norm_add_le
    (blochDyadicAvg b n k -
      ((2 : ℝ) ^ n : ℂ) * ∫ θ in u..v, b ((r₀ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ)))
    (((2 : ℝ) ^ n : ℂ) * (∫ θ in u..v, b ((r₀ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ))) -
      b ((r : ℂ) * unitCircleTurn φ))
  have htri2 := norm_add_le
    (((2 : ℝ) ^ n : ℂ) * (∫ θ in u..v, b ((r₀ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ))) -
      b ((r₀ : ℂ) * unitCircleTurn φ))
    (b ((r₀ : ℂ) * unitCircleTurn φ) - b ((r : ℂ) * unitCircleTurn φ))
  rw [sub_add_sub_cancel] at htri1 htri2
  have htot : ‖blochDyadicAvg b n k - b ((r : ℂ) * unitCircleTurn φ)‖ ≤
      (3 + 12 * Real.pi + 1) * b.seminorm := by linarith
  simpa [unitCircleTurn] using htot.trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) b.seminorm_nonneg)

/-- Circular adjacent increment bound for `blochDyadicAvg`: for all `n : ℕ` and `k < 2 ^ n`,
`‖blochDyadicAvg b n ((k + 1) % 2 ^ n) - blochDyadicAvg b n k‖ ≤ 90 * b.seminorm`. -/
theorem norm_blochDyadicAvg_adj_sub_le (b : DiskBlochSpace) {n k : ℕ} (hk : k < 2 ^ n) :
    ‖blochDyadicAvg b n ((k + 1) % 2 ^ n) - blochDyadicAvg b n k‖ ≤ 90 * b.seminorm := by
  set r : ℝ := 1 - (2 : ℝ)⁻¹ ^ (n + 1)
  have hr0 : 0 ≤ r := by
    dsimp [r]
    linarith [pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      (show 1 ≤ n + 1 by omega)]
  have hr_lo : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 - r := by dsimp [r]; linarith
  have hr_hi : 1 - r ≤ (2 : ℝ)⁻¹ ^ n := by
    dsimp [r]
    linarith [pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      (show n ≤ n + 1 by omega)]
  set φ : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
  have hφ_k : |φ - (k : ℝ) / (2 : ℝ) ^ n| ≤ 2 * (2 : ℝ)⁻¹ ^ n := by
    rw [show φ - (k : ℝ) / (2 : ℝ) ^ n = (2 : ℝ)⁻¹ ^ n by dsimp [φ]; push_cast; rw [inv_pow]; ring,
      abs_of_nonneg (by positivity)]
    linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity]
  have h1 := norm_blochDyadicAvg_sub_le b hk hr0 hr_lo hr_hi hφ_k
  by_cases hk1 : k + 1 < 2 ^ n
  · rw [Nat.mod_eq_of_lt hk1]
    have h2 := norm_blochDyadicAvg_sub_le b hk1 hr0 hr_lo hr_hi
      (by rw [sub_self, abs_zero]; positivity)
    have htri := norm_add_le
      (blochDyadicAvg b n (k + 1) - b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ)))
      (b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ)) - blochDyadicAvg b n k)
    rw [sub_add_sub_cancel, norm_sub_rev (b _)] at htri; linarith
  · have hkeq : k + 1 = 2 ^ n := by omega
    rw [hkeq, Nat.mod_self]
    have hφ_one : φ = 1 := by
      dsimp [φ]; rw [hkeq, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    have hturn_eq : Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) := by
      rw [hφ_one]; simpa only [unitCircleTurn, zero_add] using unitCircleTurn_periodic 0
    have h2 := norm_blochDyadicAvg_sub_le b (Nat.two_pow_pos n) hr0 hr_lo hr_hi
      (by rw [Nat.cast_zero, zero_div, sub_zero, abs_zero]; positivity)
    rw [← hturn_eq] at h2
    have htri := norm_add_le
      (blochDyadicAvg b n 0 - b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ)))
      (b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ)) - blochDyadicAvg b n k)
    rw [sub_add_sub_cancel, norm_sub_rev (b _)] at htri; linarith

/-- Forward direction of Makarov's correspondence: the real parts `(blochDyadicAvg b n k).re` of the
dyadic boundary averages of any `b : DiskBlochSpace` form a Bloch martingale. -/
theorem isBlochMartingale_re_blochDyadicAvg (b : DiskBlochSpace) :
    IsBlochMartingale (fun n k ↦ (blochDyadicAvg b n k).re) := by
  refine ⟨(isDyadicMartingale_blochDyadicAvg b).map_re, 90 * b.seminorm,
    mul_nonneg (by positivity) b.seminorm_nonneg, fun n k hk ↦ ?_⟩
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (norm_blochDyadicAvg_adj_sub_le b hk)

end ForwardMakarov

end Complex
