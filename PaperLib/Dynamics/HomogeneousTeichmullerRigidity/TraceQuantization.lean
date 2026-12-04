module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RationalTrace
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Trace Average Convergence and Quantization of Acceleration Bridge

This module proves the remaining two links reducing Avila's quantization of acceleration
(`TransferCocycle.acceleration`) to pointwise lower bounds for rational-frequency traces:

1. **Convergence to the Lyapunov Exponent**: combining the disk/square excess inequality
   (`square_integral_sub_log_norm_le`) with a uniform local Lipschitz estimate for convex
   functions, a pointwise trace lower bound at $y_0 \in (-\delta_0, \delta_0)$ with
   $L(\alpha, A_{y_0}) > 0$ implies $\Phi_{p_k, q_k}(y_0) \to L(\alpha, A_{y_0})$.
2. **Quantization Criterion**: right-continuity of `TransferCocycle.acceleration` and a
   three-point convexity trap show that `TransferCocycle.acceleration α A ε ∈ ℤ`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Real
open scoped Topology Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace Dynamics

/-! ### 1. Convergence of Rational Trace Averages to the Lyapunov Exponent -/

section TraceAvgConvergence

/-- Uniform local Lipschitz bound for a convex function on $[y_0 - \delta, y_0 + \delta]$
bounded above by $B$ everywhere and below by $A$ at a single point in
$[y_0 - \delta/4, y_0 + \delta/4]$. -/
private lemma convexOn_lipschitz_of_upper_and_point {f : ℝ → ℝ} {y₀ δ A B : ℝ}
    (hδ : 0 < δ) (hf : ConvexOn ℝ (Icc (y₀ - δ) (y₀ + δ)) f)
    (hB : ∀ y ∈ Icc (y₀ - δ) (y₀ + δ), f y ≤ B)
    (hA : ∃ y₁ ∈ Icc (y₀ - δ / 4) (y₀ + δ / 4), A ≤ f y₁) :
    ∀ u ∈ Icc (y₀ - δ / 4) (y₀ + δ / 4), ∀ v ∈ Icc (y₀ - δ / 4) (y₀ + δ / 4),
      |f v - f u| ≤ (8 * (B - A) / δ) * |v - u| := by
  obtain ⟨y₁, hy₁, hAy₁⟩ := hA
  have hAB : A ≤ B :=
    hAy₁.trans (hB y₁ ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩)
  have hlow : ∀ w ∈ Icc (y₀ - δ / 2) (y₀ + δ / 2), 2 * A - B ≤ f w := by
    intro w hw
    have href : 2 * y₁ - w ∈ Icc (y₀ - δ) (y₀ + δ) :=
      ⟨by linarith [hy₁.1, hw.2], by linarith [hy₁.2, hw.1]⟩
    have hw_mem : w ∈ Icc (y₀ - δ) (y₀ + δ) :=
      ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hmid := hf.2 hw_mem href (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • (2 * y₁ - w) = y₁ by
      simp only [smul_eq_mul]; ring] at hmid
    simp only [smul_eq_mul] at hmid
    linarith [hB (2 * y₁ - w) href]
  have hlt_case : ∀ u ∈ Icc (y₀ - δ / 4) (y₀ + δ / 4),
      ∀ v ∈ Icc (y₀ - δ / 4) (y₀ + δ / 4),
      u < v → |f v - f u| ≤ (8 * (B - A) / δ) * (v - u) := by
    intro u hu v hv huv
    set a : ℝ := y₀ - δ / 2
    set b : ℝ := y₀ + δ / 2
    have ha_mem : a ∈ Icc (y₀ - δ) (y₀ + δ) :=
      ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have hb_mem : b ∈ Icc (y₀ - δ) (y₀ + δ) :=
      ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
    have hu_mem : u ∈ Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv_mem : v ∈ Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hau : a < u := by dsimp [a]; linarith [hu.1]
    have hvb : v < b := by dsimp [b]; linarith [hv.2]
    have h1 := hf.slope_mono_adjacent ha_mem hv_mem hau huv
    have h2 := hf.slope_mono_adjacent hu_mem hb_mem huv hvb
    have hu_low : 2 * A - B ≤ f u := hlow u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv_low : 2 * A - B ≤ f v := hlow v ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have ha_hi : f a ≤ B := hB a ha_mem
    have hb_hi : f b ≤ B := hB b hb_mem
    have hua_ge : δ / 4 ≤ u - a := by dsimp [a]; linarith [hu.1]
    have hbv_ge : δ / 4 ≤ b - v := by dsimp [b]; linarith [hv.2]
    have hup : (f b - f v) / (b - v) ≤ 8 * (B - A) / δ := by
      have hnum : f b - f v ≤ 2 * (B - A) := by linarith
      calc (f b - f v) / (b - v) ≤ (2 * (B - A)) / (δ / 4) :=
            div_le_div₀ (by linarith) hnum (by positivity) hbv_ge
        _ = 8 * (B - A) / δ := by field_simp; ring
    have hlo : -(8 * (B - A) / δ) ≤ (f u - f a) / (u - a) := by
      have hnum : f a - f u ≤ 2 * (B - A) := by linarith
      have hdiv : (f a - f u) / (u - a) ≤ 8 * (B - A) / δ := by
        calc (f a - f u) / (u - a) ≤ (2 * (B - A)) / (δ / 4) :=
              div_le_div₀ (by linarith) hnum (by positivity) hua_ge
          _ = 8 * (B - A) / δ := by field_simp; ring
      have hneg : -((f a - f u) / (u - a)) = (f u - f a) / (u - a) := by ring
      linarith
    have hslope_abs : |(f v - f u) / (v - u)| ≤ 8 * (B - A) / δ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos (sub_pos.mpr huv), div_le_iff₀ (sub_pos.mpr huv)] at hslope_abs
    exact hslope_abs
  intro u hu v hv
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [abs_of_pos (sub_pos.mpr huv)]; exact hlt_case u hu v hv huv
  · simp
  · rw [abs_sub_comm (f v), abs_sub_comm v, abs_of_pos (sub_pos.mpr hvu)]
    exact hlt_case v hv u hu hvu

private lemma integral_periodic_inv_q_width {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {p : ℤ} {q N : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q)
    {y : ℝ} (hy : y ∈ Ioo (-δ₀) δ₀) (x₀ : ℝ) :
    let r : ℝ := (N : ℝ) / (q : ℝ)
    (∫ u in (-r)..r,
      Real.log ‖rationalTrace A p q (((x₀ : ℂ) + (y : ℂ) * I) + (u : ℂ))‖) =
      2 * r * (q : ℝ) * rationalTraceAvg A p q y := by
  intro r
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  let φ : ℝ → ℝ := fun t ↦ Real.log ‖rationalTrace A p q ((t : ℂ) + (y : ℂ) * I)‖
  have hφ_per : Function.Periodic φ (q : ℝ)⁻¹ := by
    intro t
    dsimp only [φ]
    rw [show ((t + (q : ℝ)⁻¹ : ℝ) : ℂ) + (y : ℂ) * I =
        ((t : ℂ) + (y : ℂ) * I) + (1 : ℂ) / (q : ℂ) by push_cast; ring,
      rationalTrace_periodic_inv_q hA hq hcop _
        (TransferCocycle.slice_mem_horizontalStrip hy t)]
  have hφ_int : IntervalIntegrable φ volume 0 (q : ℝ)⁻¹ :=
    rationalTrace_log_norm_intervalIntegrable hA hq hcop hy 0 (q : ℝ)⁻¹
  have hrew : (∫ u in (-r)..r,
      Real.log ‖rationalTrace A p q (((x₀ : ℂ) + (y : ℂ) * I) + (u : ℂ))‖) =
      ∫ u in (-r)..r, φ (x₀ + u) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [φ]; congr 3; push_cast; ring
  rw [hrew]
  have hcomp := intervalIntegral.integral_comp_add_left φ x₀ (a := -r) (b := r)
  rw [hcomp]
  have h2r_eq : 2 * r = ((2 * N : ℕ) : ℝ) * (q : ℝ)⁻¹ := by
    dsimp only [r]; push_cast; ring
  have hper_2N : Function.Periodic φ (2 * r) := by
    rw [h2r_eq]; exact hφ_per.nat_mul (2 * N)
  have hshift : (∫ t in (x₀ + -r)..(x₀ + r), φ t) = ∫ t in (0 : ℝ)..(2 * r), φ t := by
    rw [show x₀ + r = (x₀ + -r) + 2 * r by ring]
    simpa [zero_add] using hper_2N.intervalIntegral_add_eq (x₀ + -r) 0
  rw [hshift]
  have h2N : (∫ t in (0 : ℝ)..(2 * r), φ t) =
      ((2 * N : ℕ) : ℝ) * ∫ t in (0 : ℝ)..(q : ℝ)⁻¹, φ t := by
    rw [h2r_eq]
    exact integral_periodic_nat_mul (inv_pos.mpr hq_pos) hφ_per hφ_int (2 * N)
  have hq_full : (∫ t in (0 : ℝ)..1, φ t) =
      (q : ℝ) * ∫ t in (0 : ℝ)..(q : ℝ)⁻¹, φ t := by
    have h := integral_periodic_nat_mul (inv_pos.mpr hq_pos) hφ_per hφ_int q
    rwa [mul_inv_cancel₀ hq_ne] at h
  rw [h2N, rationalTraceAvg_def]
  dsimp only [r]
  change ((2 * N : ℕ) : ℝ) * (∫ t in (0 : ℝ)..(q : ℝ)⁻¹, φ t) =
    2 * ((N : ℝ) / (q : ℝ)) * (q : ℝ) * ((q : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, φ t)
  rw [hq_full]
  push_cast
  field_simp [hq_ne]

private lemma rationalTraceAvg_le_of_pointwise {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) {y C : ℝ} (hy : y ∈ Ioo (-δ₀) δ₀)
    (hpt : ∀ x : ℝ, (q : ℝ)⁻¹ * Real.log ‖rationalTrace A p q ((x : ℂ) + (y : ℂ) * I)‖ ≤ C) :
    rationalTraceAvg A p q y ≤ C := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hint := rationalTrace_log_norm_intervalIntegrable hA hq hcop hy 0 1
  have hint_le : (∫ x in (0 : ℝ)..1,
      Real.log ‖rationalTrace A p q ((x : ℂ) + (y : ℂ) * I)‖) ≤ (q : ℝ) * C := by
    have hconst : (∫ _ in (0 : ℝ)..1, ((q : ℝ) * C)) = (q : ℝ) * C := by simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
      fun x _ ↦ ?_
    have := mul_le_mul_of_nonneg_left (hpt x) hq_pos.le
    rwa [mul_inv_cancel_left₀ hq_pos.ne'] at this
  rw [rationalTraceAvg_def]
  have := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hq_pos.le)
  rwa [inv_mul_cancel_left₀ hq_pos.ne'] at this

/-- Single-step lower bound for `rationalTraceAvg A p q y₀` from a pointwise trace lower
bound at `x₀ + i y₀` and uniform upper bounds on the band and small strip. -/
private lemma rationalTraceAvg_lower_step {δ₀ y₀ δ r L₀ η B x₀ : ℝ} {A : ℂ → SL2ℂ}
    {p : ℤ} {q : ℕ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (hy₀ : y₀ ∈ Ioo (-δ₀) δ₀)
    (hδ_pos : 0 < δ) (hband_lo : -δ₀ < y₀ - δ) (hband_hi : y₀ + δ < δ₀)
    (hr_pos : 0 < r) (hr_δ : 4 * r ≤ δ / 4)
    (hη_pos : 0 < η) (hη_L : η ≤ L₀ / 2) (hη_small : η ≤ 1 / 20)
    (_hL₀_pos : 0 < L₀) (hLip_bound : (8 * (B - (L₀ - 1)) / δ) * (2 * r) ≤ η / 2)
    (hq_pos : 0 < q) (hcop : Nat.Coprime p.natAbs q) (hqr : ⌈1 / r⌉₊ + 1 ≤ q)
    (hupper_band : ∀ (x : ℝ), ∀ y ∈ Icc (y₀ - δ) (y₀ + δ),
      (q : ℝ)⁻¹ * Real.log ‖rationalTrace A p q ((x : ℂ) + (y : ℂ) * I)‖ ≤ B)
    (hupper_sm : ∀ (x : ℝ), ∀ y ∈ Icc (y₀ - 4 * r) (y₀ + 4 * r),
      (q : ℝ)⁻¹ * Real.log ‖rationalTrace A p q ((x : ℂ) + (y : ℂ) * I)‖ ≤ L₀ + 2 * η)
    (hx₀ : L₀ - η ≤
      (q : ℝ)⁻¹ * Real.log ‖rationalTrace A p q ((x₀ : ℂ) + (y₀ : ℂ) * I)‖) :
    L₀ - 11 * η ≤ rationalTraceAvg A p q y₀ := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hband_sub : Icc (y₀ - δ) (y₀ + δ) ⊆ Ioo (-δ₀) δ₀ :=
    Icc_subset_Ioo hband_lo hband_hi
  have hsm_lo : -δ₀ < y₀ - 4 * r := by linarith
  have hsm_hi : y₀ + 4 * r < δ₀ := by linarith
  set z₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * I
  have hlog_z₀_pos : 0 < Real.log ‖rationalTrace A p q z₀‖ := by
    have h1 : 0 < L₀ - η := by linarith
    have h2 := mul_pos hqR_pos (lt_of_lt_of_le h1 hx₀)
    rwa [mul_inv_cancel_left₀ hqR_pos.ne'] at h2
  have hfz₀_ne : rationalTrace A p q z₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero, Real.log_zero] at hlog_z₀_pos
    exact lt_irrefl 0 hlog_z₀_pos
  have hne_strip :
      ∃ z ∈ TransferCocycle.horizontalStrip δ₀, rationalTrace A p q z ≠ 0 :=
    ⟨z₀, TransferCocycle.slice_mem_horizontalStrip hy₀ x₀, hfz₀_ne⟩
  have hΦ_conv_all := rationalTraceAvg_convexOn hA hq_pos hcop hne_strip
  have hΦ_conv : ConvexOn ℝ (Icc (y₀ - δ) (y₀ + δ)) (rationalTraceAvg A p q) :=
    hΦ_conv_all.subset hband_sub (convex_Icc _ _)
  have hΦ_cont : ContinuousOn (rationalTraceAvg A p q) (Ioo (-δ₀) δ₀) :=
    hΦ_conv_all.continuousOn isOpen_Ioo
  have hΦ_upper_band : ∀ y ∈ Icc (y₀ - δ) (y₀ + δ), rationalTraceAvg A p q y ≤ B :=
    fun y hy ↦ rationalTraceAvg_le_of_pointwise hA hq_pos hcop (hband_sub hy)
      (fun x ↦ hupper_band x y hy)
  set N_k : ℕ := ⌈r * (q : ℝ)⌉₊
  have hNk_pos : 0 < N_k := Nat.ceil_pos.mpr (mul_pos hr_pos hqR_pos)
  set r_k : ℝ := (N_k : ℝ) / (q : ℝ)
  have hrk_pos : 0 < r_k := div_pos (Nat.cast_pos.mpr hNk_pos) hqR_pos
  have hrk_lt : r_k < 2 * r := by
    have h1 : (N_k : ℝ) < r * (q : ℝ) + 1 := Nat.ceil_lt_add_one (mul_pos hr_pos hqR_pos).le
    have h2 : (1 : ℝ) / r < (q : ℝ) := by
      have hle : (⌈1 / r⌉₊ : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : ⌈1 / r⌉₊ < q)
      exact (Nat.le_ceil _).trans_lt hle
    have h3 : (1 : ℝ) < r * (q : ℝ) := by
      have := (div_lt_iff₀ hr_pos).mp h2
      linarith
    exact (div_lt_iff₀ hqR_pos).mpr (by linarith)
  set M₀ : ℝ := L₀ + 2 * η
  have hball_sub : closedBall z₀ (2 * r_k) ⊆ TransferCocycle.horizontalStrip δ₀ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have him : |w.im - y₀| ≤ 2 * r_k := by
      have : (w - z₀).im = w.im - y₀ := by simp [z₀]
      rw [← this]
      exact (Complex.abs_im_le_norm (w - z₀)).trans hw
    rw [TransferCocycle.mem_horizontalStrip, abs_lt]
    constructor <;> linarith [(abs_le.mp him).1, (abs_le.mp him).2, hrk_lt, hsm_lo, hsm_hi]
  have hf_ana : AnalyticOnNhd ℂ (rationalTrace A p q) (closedBall z₀ (2 * r_k)) :=
    ((rationalTrace_differentiableOn hA p q).analyticOnNhd
      (TransferCocycle.isOpen_horizontalStrip δ₀)).mono hball_sub
  have hM_ball : ∀ w ∈ closedBall z₀ (2 * r_k),
      Real.log ‖rationalTrace A p q w‖ ≤ (q : ℝ) * M₀ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have him : |w.im - y₀| ≤ 2 * r_k := by
      have : (w - z₀).im = w.im - y₀ := by simp [z₀]
      rw [← this]
      exact (Complex.abs_im_le_norm (w - z₀)).trans hw
    have hwim_sm : w.im ∈ Icc (y₀ - 4 * r) (y₀ + 4 * r) :=
      ⟨by linarith [(abs_le.mp him).1, hrk_lt], by linarith [(abs_le.mp him).2, hrk_lt]⟩
    have hbd_w := hupper_sm w.re w.im hwim_sm
    rw [Complex.re_add_im w] at hbd_w
    have hmul := mul_le_mul_of_nonneg_left hbd_w hqR_pos.le
    rwa [mul_inv_cancel_left₀ hqR_pos.ne'] at hmul
  have hsq := square_integral_sub_log_norm_le (r := 2 * r_k) (M := (q : ℝ) * M₀)
    (by positivity) hf_ana hfz₀_ne hM_ball
  rw [show -(2 * r_k) / 2 = -r_k by ring, show (2 * r_k) / 2 = r_k by ring] at hsq
  have hinner_eq : ∀ v ∈ Icc (-r_k) r_k,
      (∫ u in (-r_k)..r_k, ((q : ℝ) * M₀ -
        Real.log ‖rationalTrace A p q (z₀ + (u : ℂ) + (v : ℂ) * I)‖)) =
      2 * r_k * (q : ℝ) * (M₀ - rationalTraceAvg A p q (y₀ + v)) := by
    intro v hv
    have hyv_Ioo : y₀ + v ∈ Ioo (-δ₀) δ₀ :=
      ⟨by linarith [hv.1, hrk_lt, hsm_lo], by linarith [hv.2, hrk_lt, hsm_hi]⟩
    have harg : ∀ u : ℝ, z₀ + (u : ℂ) + (v : ℂ) * I =
        ((x₀ : ℂ) + ((y₀ + v : ℝ) : ℂ) * I) + (u : ℂ) := fun u ↦ by
      dsimp only [z₀]; push_cast; ring
    simp_rw [harg]
    have hint_u : IntervalIntegrable (fun u : ℝ ↦
        Real.log ‖rationalTrace A p q
          (((x₀ : ℂ) + ((y₀ + v : ℝ) : ℂ) * I) + (u : ℂ))‖)
        volume (-r_k) r_k := by
      have h1 := rationalTrace_log_norm_intervalIntegrable hA hq_pos hcop hyv_Ioo
        (-r_k + x₀) (r_k + x₀)
      have h2 := h1.comp_add_right x₀
      rw [add_sub_cancel_right, add_sub_cancel_right] at h2
      refine h2.congr fun u _ ↦ ?_
      congr 3; push_cast; ring
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_u,
      intervalIntegral.integral_const, smul_eq_mul,
      integral_periodic_inv_q_width hA hq_pos hcop hyv_Ioo x₀]
    ring
  have houter_eq :
      (∫ v in (-r_k)..r_k, ∫ u in (-r_k)..r_k, ((q : ℝ) * M₀ -
        Real.log ‖rationalTrace A p q (z₀ + (u : ℂ) + (v : ℂ) * I)‖)) =
      2 * r_k * (q : ℝ) *
        ∫ v in (-r_k)..r_k, (M₀ - rationalTraceAvg A p q (y₀ + v)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le (by linarith : -r_k ≤ r_k)] at hv
    exact hinner_eq v hv
  rw [houter_eq] at hsq
  have hcont_v : ContinuousOn (fun v : ℝ ↦ M₀ - rationalTraceAvg A p q (y₀ + v))
      (Icc (-r_k) r_k) := by
    refine continuousOn_const.sub (hΦ_cont.comp (continuousOn_const.add continuousOn_id) ?_)
    intro v hv
    exact ⟨by linarith [hv.1, hrk_lt, hsm_lo], by linarith [hv.2, hrk_lt, hsm_hi]⟩
  obtain ⟨v_star, hv_star, hv_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, by linarith, by linarith⟩ hcont_v
  have hmin_le_avg : 2 * r_k * (M₀ - rationalTraceAvg A p q (y₀ + v_star)) ≤
      ∫ v in (-r_k)..r_k, (M₀ - rationalTraceAvg A p q (y₀ + v)) := by
    have hconst : (∫ _ in (-r_k)..r_k, (M₀ - rationalTraceAvg A p q (y₀ + v_star))) =
        2 * r_k * (M₀ - rationalTraceAvg A p q (y₀ + v_star)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont_v.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
      fun v hv ↦ isMinOn_iff.mp hv_min v hv
  have havg_bound : M₀ - rationalTraceAvg A p q (y₀ + v_star) ≤
      π * (M₀ - (q : ℝ)⁻¹ * Real.log ‖rationalTrace A p q z₀‖) := by
    have hprod_pos : 0 < 2 * r_k * (q : ℝ) := by positivity
    have h1 : 2 * r_k * (q : ℝ) *
        (2 * r_k * (M₀ - rationalTraceAvg A p q (y₀ + v_star))) ≤
        π * (2 * r_k) ^ 2 * ((q : ℝ) * M₀ - Real.log ‖rationalTrace A p q z₀‖) :=
      (mul_le_mul_of_nonneg_left hmin_le_avg hprod_pos.le).trans hsq
    have hden_pos : 0 < 4 * r_k ^ 2 * (q : ℝ) := by positivity
    have hlhs : 2 * r_k * (q : ℝ) *
        (2 * r_k * (M₀ - rationalTraceAvg A p q (y₀ + v_star))) =
        (4 * r_k ^ 2 * (q : ℝ)) *
          (M₀ - rationalTraceAvg A p q (y₀ + v_star)) := by ring
    have hrhs : π * (2 * r_k) ^ 2 *
        ((q : ℝ) * M₀ - Real.log ‖rationalTrace A p q z₀‖) =
        (4 * r_k ^ 2 * (q : ℝ)) *
          (π * (M₀ - (q : ℝ)⁻¹ * Real.log ‖rationalTrace A p q z₀‖)) := by
      field_simp [hqR_pos.ne']; ring
    rw [hlhs, hrhs] at h1
    exact le_of_mul_le_mul_left h1 hden_pos
  have hv_star_low : L₀ - 10 * η ≤ rationalTraceAvg A p q (y₀ + v_star) := by
    have hdiff_le :
        M₀ - (q : ℝ)⁻¹ * Real.log ‖rationalTrace A p q z₀‖ ≤ 3 * η := by
      dsimp only [M₀]; linarith
    have hdiff_nn :
        0 ≤ M₀ - (q : ℝ)⁻¹ * Real.log ‖rationalTrace A p q z₀‖ := by
      have h1 := hupper_sm x₀ y₀ ⟨by linarith, by linarith⟩
      dsimp only [M₀, z₀]; linarith
    have hpi4 : π ≤ 4 := Real.pi_le_four
    have hmul : π * (M₀ - (q : ℝ)⁻¹ * Real.log ‖rationalTrace A p q z₀‖) ≤ 12 * η := by
      nlinarith only [hdiff_le, hdiff_nn, hpi4, Real.pi_pos]
    dsimp only [M₀] at havg_bound
    linarith
  have hv_mem_q : y₀ + v_star ∈ Icc (y₀ - δ / 4) (y₀ + δ / 4) :=
    ⟨by linarith [hv_star.1, hrk_lt, hr_δ], by linarith [hv_star.2, hrk_lt, hr_δ]⟩
  have hy₀_mem_q : y₀ ∈ Icc (y₀ - δ / 4) (y₀ + δ / 4) :=
    ⟨by linarith, by linarith⟩
  have hlip := convexOn_lipschitz_of_upper_and_point (A := L₀ - 1) hδ_pos hΦ_conv hΦ_upper_band
    ⟨y₀ + v_star, hv_mem_q, by linarith⟩
    y₀ hy₀_mem_q (y₀ + v_star) hv_mem_q
  have hv_abs : |(y₀ + v_star) - y₀| ≤ 2 * r := by
    rw [add_sub_cancel_left, abs_le]
    exact ⟨by linarith [hv_star.1, hrk_lt], by linarith [hv_star.2, hrk_lt]⟩
  have hLip_nn : 0 ≤ 8 * (B - (L₀ - 1)) / δ := by
    have hB_ge : L₀ - 1 ≤ B := by
      have h1 := hΦ_upper_band (y₀ + v_star)
        ⟨by linarith [hv_mem_q.1], by linarith [hv_mem_q.2]⟩
      linarith
    positivity
  have hlip_bound :
      |rationalTraceAvg A p q (y₀ + v_star) - rationalTraceAvg A p q y₀| ≤ η / 2 :=
    hlip.trans ((mul_le_mul_of_nonneg_left hv_abs hLip_nn).trans hLip_bound)
  linarith [(abs_le.mp hlip_bound).2]

/-- Convergence $\Phi_{p_k, q_k}(y_0) \to L(\alpha, A_{y_0})$ from a pointwise trace lower
bound at a point $y_0 \in (-\delta_0, \delta_0)$ with $L(\alpha, A_{y_0}) > 0$. -/
theorem rationalTraceAvg_tendsto_lyapunov_of_pointwise_lower {δ₀ α y₀ : ℝ}
    {A : ℂ → SL2ℂ} (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    (hy₀ : y₀ ∈ Ioo (-δ₀) δ₀)
    (hLpos : 0 < TransferCocycle.complexifiedLyapunov α A y₀)
    {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq_pos : ∀ k, 0 < q k) (hcop : ∀ k, Nat.Coprime (p k).natAbs (q k))
    (hq_top : Tendsto q atTop atTop)
    (happrox : Tendsto (fun k ↦ (p k : ℝ) / (q k : ℝ)) atTop (𝓝 α))
    (hlower : ∀ η > 0, ∀ᶠ k in atTop, ∃ x : ℝ,
      TransferCocycle.complexifiedLyapunov α A y₀ - η ≤
        (q k : ℝ)⁻¹ * Real.log ‖rationalTrace A (p k) (q k)
          ((x : ℂ) + (y₀ : ℂ) * I)‖) :
    Tendsto (fun k ↦ rationalTraceAvg A (p k) (q k) y₀) atTop
      (𝓝 (TransferCocycle.complexifiedLyapunov α A y₀)) := by
  let L : ℝ → ℝ := TransferCocycle.complexifiedLyapunov α A
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min ((y₀ + δ₀) / 2) ((δ₀ - y₀) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith [hy₀.1]) (by linarith [hy₀.2])
  have hband_lo : -δ₀ < y₀ - δ := by
    have : δ ≤ (y₀ + δ₀) / 2 := min_le_left _ _
    linarith [hy₀.1]
  have hband_hi : y₀ + δ < δ₀ := by
    have : δ ≤ (δ₀ - y₀) / 2 := min_le_right _ _
    linarith [hy₀.2]
  have hband_sub : Icc (y₀ - δ) (y₀ + δ) ⊆ Ioo (-δ₀) δ₀ :=
    Icc_subset_Ioo hband_lo hband_hi
  obtain ⟨B_L, hB_L⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hA.continuousOn_complexifiedLyapunov α).mono hband_sub)
  set B : ℝ := max B_L (L y₀) + 1
  have hB_ge : ∀ y ∈ Icc (y₀ - δ) (y₀ + δ), L y + 1 ≤ B := fun y hy ↦ by
    have hle := (le_abs_self (L y)).trans (hB_L y hy)
    linarith [le_max_left B_L (L y₀)]
  set η : ℝ := min (min (ε / 15) (L y₀ / 2)) (1 / 20)
  have hη_pos : 0 < η :=
    lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hη_ε : 15 * η ≤ ε := by
    have : η ≤ ε / 15 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hη_L : η ≤ L y₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_small : η ≤ 1 / 20 := min_le_right _ _
  set Lip : ℝ := 8 * (B - (L y₀ - 1)) / δ
  have hLip_pos : 0 < Lip := by
    have hBA : 0 < B - (L y₀ - 1) := by
      have : L y₀ ≤ B - 1 := by linarith [le_max_right B_L (L y₀)]
      linarith
    positivity
  have hL_contAt : ContinuousAt L y₀ :=
    (hA.continuousOn_complexifiedLyapunov α).continuousAt (isOpen_Ioo.mem_nhds hy₀)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hL_contAt η hη_pos
  set r : ℝ := min (min (δ / 16) (r₁ / 5)) (η / (4 * Lip))
  have hr_pos : 0 < r :=
    lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hr_δ : 4 * r ≤ δ / 4 := by
    have : r ≤ δ / 16 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hr_r₁ : 4 * r < r₁ := by
    have : r ≤ r₁ / 5 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hr_Lip : Lip * (2 * r) ≤ η / 2 := by
    have : r ≤ η / (4 * Lip) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left this hLip_pos.le
    rw [show Lip * (η / (4 * Lip)) = η / 4 by field_simp [hLip_pos.ne']] at hmul
    linarith
  obtain ⟨Q₁, Δ₁, _, hΔ₁_pos, hbd₁⟩ := trace_norm_upper_bound (α := α) hA
    hband_lo (by linarith) hband_hi zero_lt_one
  have hsm_lo : -δ₀ < y₀ - 4 * r := by linarith
  have hsm_hi : y₀ + 4 * r < δ₀ := by linarith
  obtain ⟨Q₂, Δ₂, _, hΔ₂_pos, hbd₂⟩ := trace_norm_upper_bound (α := α) hA
    hsm_lo (by linarith) hsm_hi hη_pos
  have hev_q1 : ∀ᶠ k in atTop, Q₁ ≤ q k := hq_top.eventually_ge_atTop Q₁
  have hev_q2 : ∀ᶠ k in atTop, Q₂ ≤ q k := hq_top.eventually_ge_atTop Q₂
  have hev_qr : ∀ᶠ k in atTop, ⌈1 / r⌉₊ + 1 ≤ q k :=
    hq_top.eventually_ge_atTop (⌈1 / r⌉₊ + 1)
  have hev_Δ1 : ∀ᶠ k in atTop, |α - (p k : ℝ) / (q k : ℝ)| < Δ₁ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp happrox Δ₁ hΔ₁_pos
    filter_upwards [eventually_ge_atTop N] with k hk
    simpa [Real.dist_eq, abs_sub_comm] using hN k hk
  have hev_Δ2 : ∀ᶠ k in atTop, |α - (p k : ℝ) / (q k : ℝ)| < Δ₂ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp happrox Δ₂ hΔ₂_pos
    filter_upwards [eventually_ge_atTop N] with k hk
    simpa [Real.dist_eq, abs_sub_comm] using hN k hk
  have hev_all := hev_q1.and (hev_q2.and (hev_qr.and (hev_Δ1.and (hev_Δ2.and (hlower η hη_pos)))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  refine ⟨N₀, fun k hk ↦ ?_⟩
  obtain ⟨hq1, hq2, hqr, hΔ1, hΔ2, x_k, hxk⟩ := hN₀ k hk
  have hΦ_hi : rationalTraceAvg A (p k) (q k) y₀ ≤ L y₀ + η :=
    rationalTraceAvg_le_of_pointwise hA (hq_pos k) (hcop k) hy₀ fun x ↦
      hbd₂ (p k) (q k) hq2 (hcop k) hΔ2 x y₀ ⟨by linarith, by linarith⟩
  have hupper_band : ∀ (x : ℝ), ∀ y ∈ Icc (y₀ - δ) (y₀ + δ),
      (q k : ℝ)⁻¹ * Real.log ‖rationalTrace A (p k) (q k) ((x : ℂ) + (y : ℂ) * I)‖ ≤ B :=
    fun x y hy ↦ (hbd₁ (p k) (q k) hq1 (hcop k) hΔ1 x y hy).trans (hB_ge y hy)
  have hupper_sm : ∀ (x : ℝ), ∀ y ∈ Icc (y₀ - 4 * r) (y₀ + 4 * r),
      (q k : ℝ)⁻¹ * Real.log ‖rationalTrace A (p k) (q k) ((x : ℂ) + (y : ℂ) * I)‖ ≤
        L y₀ + 2 * η := by
    intro x y hy
    have hdist : dist y y₀ < r₁ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2, hr_r₁]
    have hL_close : L y ≤ L y₀ + η := by
      have := hr₁ hdist
      rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).2]
    have h1 := hbd₂ (p k) (q k) hq2 (hcop k) hΔ2 x y hy
    linarith
  have hΦ_lo := rationalTraceAvg_lower_step hA hy₀ hδ_pos hband_lo hband_hi hr_pos hr_δ
    hη_pos hη_L hη_small hLpos hr_Lip (hq_pos k) (hcop k) hqr hupper_band hupper_sm hxk
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end TraceAvgConvergence

/-! ### 2. Quantization of Acceleration from Pointwise Trace Lower Bounds -/

section QuantizationBridge

private lemma acceleration_mul_two_pi_le_slope {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    {a b : ℝ} (ha : a ∈ Ioo (-δ₀) δ₀) (hb : b ∈ Ioo (-δ₀) δ₀) (hab : a < b) :
    2 * π * TransferCocycle.acceleration α A a ≤
      (TransferCocycle.complexifiedLyapunov α A b -
        TransferCocycle.complexifiedLyapunov α A a) / (b - a) := by
  have hconv := hA.convexOn_complexifiedLyapunov α
  have htend := (hA.tendsto_acceleration α ha).const_mul (2 * π)
  have hrew : (fun h : ℝ ↦ 2 * π * ((TransferCocycle.complexifiedLyapunov α A (a + h) -
      TransferCocycle.complexifiedLyapunov α A a) / (2 * π * h))) =
      fun h : ℝ ↦ (TransferCocycle.complexifiedLyapunov α A (a + h) -
        TransferCocycle.complexifiedLyapunov α A a) / h := by
    ext h; field_simp [Real.pi_ne_zero]
  rw [hrew] at htend
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with h hh
  have hah : a + h ∈ Ioo (-δ₀) δ₀ :=
    ⟨by linarith [ha.1, hh.1], by linarith [hb.2, hh.2]⟩
  simpa using hconv.secant_mono ha hah hb (by linarith [hh.1]) (by linarith [hab])
    (by linarith [hh.2])

private lemma slope_le_acceleration_mul_two_pi {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    {a b : ℝ} (ha : a ∈ Ioo (-δ₀) δ₀) (hb : b ∈ Ioo (-δ₀) δ₀) (hab : a < b) :
    (TransferCocycle.complexifiedLyapunov α A b -
      TransferCocycle.complexifiedLyapunov α A a) / (b - a) ≤
      2 * π * TransferCocycle.acceleration α A b := by
  have hconv := hA.convexOn_complexifiedLyapunov α
  have htend := (hA.tendsto_acceleration α hb).const_mul (2 * π)
  have hrew : (fun h : ℝ ↦ 2 * π * ((TransferCocycle.complexifiedLyapunov α A (b + h) -
      TransferCocycle.complexifiedLyapunov α A b) / (2 * π * h))) =
      fun h : ℝ ↦ (TransferCocycle.complexifiedLyapunov α A (b + h) -
        TransferCocycle.complexifiedLyapunov α A b) / h := by
    ext h; field_simp [Real.pi_ne_zero]
  rw [hrew] at htend
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb.2)] with h hh
  have hbh : b + h ∈ Ioo (-δ₀) δ₀ := ⟨by linarith [hb.1, hh.1], by linarith [hh.2]⟩
  simpa using hconv.slope_mono_adjacent ha hbh hab (by linarith [hh.1])

private lemma exists_acceleration_lt_add {δ₀ α ε r₀ η : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (hε : ε ∈ Ioo (-δ₀) δ₀)
    (hr₀ : 0 < r₀) (hr₀_le : ε + r₀ ≤ δ₀) (hη : 0 < η) :
    ∃ b ∈ Ioo ε (ε + r₀),
      TransferCocycle.acceleration α A b < TransferCocycle.acceleration α A ε + η := by
  have hev := (hA.tendsto_acceleration α hε).eventually
    (gt_mem_nhds (show TransferCocycle.acceleration α A ε <
      TransferCocycle.acceleration α A ε + η / 2 by linarith))
  obtain ⟨h₀, hlt, hh₀⟩ := (hev.and (Ioo_mem_nhdsGT hr₀)).exists
  set b : ℝ := ε + h₀ / 2
  set c : ℝ := ε + h₀
  have hb_mem : b ∈ Ioo ε (ε + r₀) :=
    ⟨by dsimp [b]; linarith [hh₀.1], by dsimp [b]; linarith [hh₀.2]⟩
  have hb_Ioo : b ∈ Ioo (-δ₀) δ₀ :=
    ⟨by linarith [hε.1, hb_mem.1], by linarith [hb_mem.2, hr₀_le]⟩
  have hc_Ioo : c ∈ Ioo (-δ₀) δ₀ :=
    ⟨by dsimp [c]; linarith [hε.1, hh₀.1], by dsimp [c]; linarith [hh₀.2, hr₀_le]⟩
  have h1 := acceleration_mul_two_pi_le_slope (α := α) hA hε hb_Ioo hb_mem.1
  have h2 := acceleration_mul_two_pi_le_slope (α := α) hA hb_Ioo hc_Ioo
    (by dsimp [b, c]; linarith [hh₀.1])
  have hsum : (TransferCocycle.complexifiedLyapunov α A b -
        TransferCocycle.complexifiedLyapunov α A ε) / (b - ε) +
      (TransferCocycle.complexifiedLyapunov α A c -
        TransferCocycle.complexifiedLyapunov α A b) / (c - b) =
      2 * ((TransferCocycle.complexifiedLyapunov α A c -
        TransferCocycle.complexifiedLyapunov α A ε) / h₀) := by
    have hbe : b - ε = h₀ / 2 := by dsimp [b]; ring
    have hcb : c - b = h₀ / 2 := by dsimp [b, c]; ring
    rw [hbe, hcb]
    field_simp [hh₀.1.ne']
    ring
  have hlt2 : (TransferCocycle.complexifiedLyapunov α A c -
      TransferCocycle.complexifiedLyapunov α A ε) / h₀ <
      2 * π * (TransferCocycle.acceleration α A ε + η / 2) := by
    have hmul := mul_lt_mul_of_pos_left hlt Real.two_pi_pos
    have hrew : 2 * π * ((TransferCocycle.complexifiedLyapunov α A c -
        TransferCocycle.complexifiedLyapunov α A ε) / (2 * π * h₀)) =
        (TransferCocycle.complexifiedLyapunov α A c -
          TransferCocycle.complexifiedLyapunov α A ε) / h₀ := by
      field_simp [Real.pi_ne_zero]
    rwa [hrew] at hmul
  refine ⟨b, hb_mem, ?_⟩
  nlinarith [Real.two_pi_pos]

/-- **Quantization Criterion**: if a coprime approximating sequence `(p k, q k)` satisfies
a pointwise trace lower bound at every height $y \in (-\delta_0, \delta_0)$ with
$L(\alpha, A_y) > 0$, then `TransferCocycle.acceleration α A ε` is an integer for every
$\varepsilon \in (-\delta_0, \delta_0)$. -/
theorem quantizationOfAcceleration_of_trace_lower_bound {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) {ε : ℝ} (hε : ε ∈ Ioo (-δ₀) δ₀)
    {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq_pos : ∀ k, 0 < q k) (hcop : ∀ k, Nat.Coprime (p k).natAbs (q k))
    (hq_top : Tendsto q atTop atTop)
    (happrox : Tendsto (fun k ↦ (p k : ℝ) / (q k : ℝ)) atTop (𝓝 α))
    (hlower : ∀ y ∈ Ioo (-δ₀) δ₀, 0 < TransferCocycle.complexifiedLyapunov α A y →
      ∀ η > 0, ∀ᶠ k in atTop, ∃ x : ℝ,
        TransferCocycle.complexifiedLyapunov α A y - η ≤
          (q k : ℝ)⁻¹ * Real.log ‖rationalTrace A (p k) (q k)
            ((x : ℂ) + (y : ℂ) * I)‖) :
    ∃ m : ℤ, TransferCocycle.acceleration α A ε = (m : ℝ) := by
  let L : ℝ → ℝ := TransferCocycle.complexifiedLyapunov α A
  by_cases hflat : ∃ r > 0, ∀ y ∈ Ioo ε (ε + r), L y = 0
  · obtain ⟨r, hr_pos, hzero⟩ := hflat
    refine ⟨0, ?_⟩
    have hLε : L ε = 0 := by
      have hcont := (hA.continuousOn_complexifiedLyapunov α).continuousAt
        (isOpen_Ioo.mem_nhds hε)
      have hadd : Tendsto (fun h : ℝ ↦ ε + h) (𝓝[>] (0 : ℝ)) (𝓝 ε) := by
        have h1 : Continuous (fun h : ℝ ↦ ε + h) := continuous_const.add continuous_id
        simpa using (h1.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have htend : Tendsto (fun h : ℝ ↦ L (ε + h)) (𝓝[>] 0) (𝓝 (L ε)) :=
        hcont.tendsto.comp hadd
      have hev0 : (fun h : ℝ ↦ L (ε + h)) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhdsGT hr_pos] with h hh
        exact hzero (ε + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩
      exact tendsto_nhds_unique (htend.congr' hev0) tendsto_const_nhds
    have hev_slope :
        (fun h : ℝ ↦ (L (ε + h) - L ε) / (2 * π * h)) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with h hh
      rw [hzero (ε + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩, hLε, sub_self, zero_div]
    simpa using tendsto_nhds_unique ((hA.tendsto_acceleration α hε).congr' hev_slope)
      tendsto_const_nhds
  · have hpos_right :
        ∃ r₀ > 0, ε + r₀ ≤ δ₀ ∧ ∀ y ∈ Ioo ε (ε + r₀), 0 < L y := by
      rcases (TransferCocycle.qpLyapunov_nonneg α
          (TransferCocycle.complexifiedSlice A ε)).eq_or_lt with hL0 | hLpos
      · refine ⟨δ₀ - ε, sub_pos.mpr hε.2, by linarith, fun y hy ↦ ?_⟩
        rcases (TransferCocycle.qpLyapunov_nonneg α
            (TransferCocycle.complexifiedSlice A y)).eq_or_lt with hLy0 | hLypos
        · exfalso; apply hflat
          refine ⟨y - ε, sub_pos.mpr hy.1, fun w hw ↦ ?_⟩
          have hw_lt : w < y := by linarith [hw.2]
          set t : ℝ := (w - ε) / (y - ε)
          have ht0 : 0 ≤ t := div_nonneg (by linarith [hw.1]) (by linarith [hy.1])
          have ht1 : 0 ≤ 1 - t :=
            sub_nonneg.mpr ((div_le_one (sub_pos.mpr hy.1)).mpr (by linarith))
          have hy_Ioo : y ∈ Ioo (-δ₀) δ₀ :=
            ⟨by linarith [hε.1, hy.1], by linarith [hy.2]⟩
          have hconv := (hA.convexOn_complexifiedLyapunov α).2 hε hy_Ioo ht1 ht0 (by ring)
          rw [show (1 - t) • ε + t • y = w by
            simp only [smul_eq_mul, t]; field_simp [(sub_pos.mpr hy.1).ne']; ring] at hconv
          simp only [smul_eq_mul] at hconv
          have hLε0 : L ε = 0 := hL0.symm
          have hLy0' : L y = 0 := hLy0.symm
          have hLw_nn : 0 ≤ L w := TransferCocycle.qpLyapunov_nonneg α _
          dsimp only [L] at hLε0 hLy0' hLw_nn ⊢
          rw [hLε0, hLy0', mul_zero, mul_zero, add_zero] at hconv
          linarith
        · exact hLypos
      · have hLε_pos : 0 < L ε := hLpos
        have hcont := (hA.continuousOn_complexifiedLyapunov α).continuousAt
          (isOpen_Ioo.mem_nhds hε)
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
          Metric.continuousAt_iff.mp hcont (L ε / 2) (by linarith)
        set r₀ : ℝ := min δ₁ (δ₀ - ε)
        refine ⟨r₀, lt_min hδ₁_pos (sub_pos.mpr hε.2),
          by linarith [min_le_right δ₁ (δ₀ - ε)], fun y hy ↦ ?_⟩
        have hdist : dist y ε < δ₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
          linarith [hy.2, min_le_left δ₁ (δ₀ - ε)]
        have hclose := hδ₁ hdist
        rw [Real.dist_eq] at hclose
        dsimp only [L] at hLε_pos ⊢
        linarith [(abs_lt.mp hclose).1]
    obtain ⟨r₀, hr₀_pos, hr₀_le, hL_pos_on⟩ := hpos_right
    by_contra hnot_int
    set ω : ℝ := TransferCocycle.acceleration α A ε
    have hdist_int : ∃ d > 0, ∀ m : ℤ, d ≤ |ω - (m : ℝ)| := by
      set f : ℤ := ⌊ω⌋
      have h1 : (f : ℝ) < ω := lt_of_le_of_ne (Int.floor_le ω) fun heq ↦
        hnot_int ⟨f, heq.symm⟩
      have h2 : ω < (f : ℝ) + 1 := Int.lt_floor_add_one ω
      refine ⟨min (ω - (f : ℝ)) ((f : ℝ) + 1 - ω),
        lt_min (by linarith) (by linarith), fun m ↦ ?_⟩
      rcases le_or_gt m f with hmf | hfm
      · have hmfR : (m : ℝ) ≤ (f : ℝ) := Int.cast_le.mpr hmf
        rw [abs_of_pos (by linarith)]
        exact (min_le_left _ _).trans (by linarith)
      · have hfm1 : f + 1 ≤ m := hfm
        have hfmR : (f : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hfm1
        rw [abs_of_neg (by linarith)]
        exact (min_le_right _ _).trans (by linarith)
    obtain ⟨d, hd_pos, hd⟩ := hdist_int
    obtain ⟨b, hb_mem, hωb⟩ := exists_acceleration_lt_add (α := α) hA hε hr₀_pos hr₀_le
      (by linarith : 0 < d / 2)
    set a : ℝ := (ε + b) / 2
    set t : ℝ := (a + b) / 2
    have ha_mem : a ∈ Ioo ε (ε + r₀) :=
      ⟨by dsimp [a]; linarith [hb_mem.1], by dsimp [a]; linarith [hb_mem.2]⟩
    have ht_mem : t ∈ Ioo ε (ε + r₀) :=
      ⟨by dsimp [t, a]; linarith [hb_mem.1], by dsimp [t, a]; linarith [hb_mem.2]⟩
    have hat : a < t := by dsimp [t, a]; linarith [hb_mem.1]
    have htb : t < b := by dsimp [t, a]; linarith [hb_mem.1]
    have ha_Ioo : a ∈ Ioo (-δ₀) δ₀ :=
      ⟨by linarith [hε.1, ha_mem.1], by linarith [ha_mem.2, hr₀_le]⟩
    have ht_Ioo : t ∈ Ioo (-δ₀) δ₀ :=
      ⟨by linarith [hε.1, ht_mem.1], by linarith [ht_mem.2, hr₀_le]⟩
    have hb_Ioo : b ∈ Ioo (-δ₀) δ₀ :=
      ⟨by linarith [hε.1, hb_mem.1], by linarith [hb_mem.2, hr₀_le]⟩
    have hL_left : 2 * π * ω ≤ (L t - L a) / (t - a) :=
      (mul_le_mul_of_nonneg_left (hA.monotoneOn_acceleration α hε ha_Ioo ha_mem.1.le)
        Real.two_pi_pos.le).trans (acceleration_mul_two_pi_le_slope hA ha_Ioo ht_Ioo hat)
    have hL_right : (L b - L t) / (b - t) ≤ 2 * π * TransferCocycle.acceleration α A b :=
      slope_le_acceleration_mul_two_pi hA ht_Ioo hb_Ioo htb
    have htend_a := rationalTraceAvg_tendsto_lyapunov_of_pointwise_lower hA ha_Ioo
      (hL_pos_on a ha_mem) hq_pos hcop hq_top happrox (hlower a ha_Ioo (hL_pos_on a ha_mem))
    have htend_t := rationalTraceAvg_tendsto_lyapunov_of_pointwise_lower hA ht_Ioo
      (hL_pos_on t ht_mem) hq_pos hcop hq_top happrox (hlower t ht_Ioo (hL_pos_on t ht_mem))
    have htend_b := rationalTraceAvg_tendsto_lyapunov_of_pointwise_lower hA hb_Ioo
      (hL_pos_on b hb_mem) hq_pos hcop hq_top happrox (hlower b hb_Ioo (hL_pos_on b hb_mem))
    have htend_slL : Tendsto (fun k ↦ (rationalTraceAvg A (p k) (q k) t -
        rationalTraceAvg A (p k) (q k) a) / (t - a)) atTop (𝓝 ((L t - L a) / (t - a))) :=
      (htend_t.sub htend_a).div_const (t - a)
    have htend_slR : Tendsto (fun k ↦ (rationalTraceAvg A (p k) (q k) b -
        rationalTraceAvg A (p k) (q k) t) / (b - t)) atTop (𝓝 ((L b - L t) / (b - t))) :=
      (htend_b.sub htend_t).div_const (b - t)
    have hev_ne : ∀ᶠ k in atTop,
        ∃ z ∈ TransferCocycle.horizontalStrip δ₀, rationalTrace A (p k) (q k) z ≠ 0 := by
      filter_upwards [hlower t ht_Ioo (hL_pos_on t ht_mem) (L t / 2)
        (half_pos (hL_pos_on t ht_mem))] with k ⟨x, hx⟩
      refine ⟨(x : ℂ) + (t : ℂ) * I, TransferCocycle.slice_mem_horizontalStrip ht_Ioo x, ?_⟩
      intro h0
      rw [h0, norm_zero, Real.log_zero, mul_zero] at hx
      linarith [hL_pos_on t ht_mem]
    have hev_L := htend_slL.eventually (lt_mem_nhds
      (show 2 * π * (ω - d / 2) < (L t - L a) / (t - a) by
        nlinarith [Real.two_pi_pos, hL_left, hd_pos]))
    have hev_R := htend_slR.eventually (gt_mem_nhds
      (show (L b - L t) / (b - t) < 2 * π * (ω + d / 2) by
        nlinarith [Real.two_pi_pos, hL_right, hωb]))
    obtain ⟨k, hne_k, hlo_k, hhi_k⟩ := (hev_ne.and (hev_L.and hev_R)).exists
    have hconv_k := rationalTraceAvg_convexOn hA (hq_pos k) (hcop k) hne_k
    obtain ⟨m_k, h₀, hh₀_pos, hh₀_lt, hlin_k⟩ :=
      rationalTraceAvg_rightSlope_int hA (hq_pos k) (hcop k) hne_k ht_Ioo
    set h : ℝ := min h₀ ((b - t) / 2)
    have hh_pos : 0 < h := lt_min hh₀_pos (half_pos (sub_pos.mpr htb))
    have hh_h₀ : h ≤ h₀ := min_le_left _ _
    have hth_lt_b : t + h < b := by linarith [min_le_right h₀ ((b - t) / 2), htb]
    have hth_Ioo : t + h ∈ Ioo (-δ₀) δ₀ :=
      ⟨by linarith [ht_Ioo.1], by linarith [hb_Ioo.2]⟩
    have hsl_eq : (rationalTraceAvg A (p k) (q k) (t + h) -
        rationalTraceAvg A (p k) (q k) t) / h = 2 * π * (m_k : ℝ) := by
      rw [hlin_k h ⟨hh_pos.le, hh_h₀⟩]
      field_simp [hh_pos.ne']
    have hmono1 := hconv_k.slope_mono_adjacent ha_Ioo hth_Ioo hat (by linarith : t < t + h)
    have hmono2 := hconv_k.secant_mono ht_Ioo hth_Ioo hb_Ioo (by linarith) (by linarith)
      hth_lt_b.le
    simp only [add_sub_cancel_left] at hmono1 hmono2
    rw [hsl_eq] at hmono1 hmono2
    have hm_abs : |ω - (m_k : ℝ)| < d := by
      rw [abs_lt]
      constructor <;> nlinarith [Real.two_pi_pos, hlo_k, hhi_k, hmono1, hmono2]
    linarith [hd m_k]

end QuantizationBridge

end Dynamics
