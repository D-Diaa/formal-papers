/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.MoserWeakHarnack

/-!
# Macroscopic Weak Harnack Inequality and Measure Helpers

This module provides general `ℝ≥0∞` measure and average helpers and upgrades
`exists_smallBall_weakHarnack` to the macroscopic weak Harnack inequality by straight-line
chaining and a finite integer-grid cover.

## Main declarations

* `TauCeti.PDE.toENNReal_sub_coe_mono`: monotonicity of `s ↦ (s - (a : EReal)).toENNReal`.
* `TauCeti.PDE.setLIntegral_Ioc_inv_eq_log`: exact logarithmic evaluation of
  `∫⁻ r in Ioc a b, (ENNReal.ofReal r)⁻¹`.
* `TauCeti.PDE.setLAverage_rpow_le_of_le`: Jensen / Hölder monotonicity of `L^s`-averages on
  finite positive-measure sets.
* `TauCeti.PDE.ennreal_add_rpow_le_two_rpow_mul`: elementary `ℝ≥0∞` quasi-triangle inequality
  `(a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q)`.
* `TauCeti.PDE.exists_macro_weakHarnack`: macroscopic weak Harnack inequality upgrading the
  `L^{wolffExp N p}`-average ball to `B(x₀, (3 / 2) * r)` inside `B(x₀, 2 * r) ⊆ Ω`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE

/-! ### 1. General Measure and `ℝ≥0∞` Helpers -/

section WolffHelpers

/-- Monotonicity of `s ↦ (s - (a : EReal)).toENNReal` for any real shift `a : ℝ`. -/
theorem toENNReal_sub_coe_mono {s t : EReal} {a : ℝ} (h : s ≤ t) :
    (s - (a : EReal)).toENNReal ≤ (t - (a : EReal)).toENNReal := by
  cases s with
  | bot => simp
  | top =>
    have ht : t = ⊤ := top_unique h
    rw [ht]
  | coe x =>
    cases t with
    | bot => exact absurd h (not_le.mpr (EReal.bot_lt_coe x))
    | top => simp
    | coe y =>
      have hxy : x ≤ y := EReal.coe_le_coe_iff.mp h
      rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Exact logarithmic value of `∫⁻ r in Ioc a b, (ENNReal.ofReal r)⁻¹` for `0 < a ≤ b`. -/
theorem setLIntegral_Ioc_inv_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ r in Ioc a b, (ENNReal.ofReal r)⁻¹ ∂volume = ENNReal.ofReal (Real.log (b / a)) := by
  have hb : 0 < b := ha.trans_le hab
  have hcongr : ∫⁻ r in Ioc a b, (ENNReal.ofReal r)⁻¹ ∂volume =
      ∫⁻ r in Ioc a b, ENNReal.ofReal r⁻¹ ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦
      (ENNReal.ofReal_inv_of_pos (ha.trans hr.1)).symm
  have hint : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc a b) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact intervalIntegral.intervalIntegrable_inv
      (fun r hr ↦ (ha.trans_le ((uIcc_of_le hab ▸ hr).1)).ne') continuousOn_id
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun r : ℝ ↦ r⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      using inv_nonneg.mpr (ha.trans hr.1).le
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb]

/-- Jensen / Hölder monotonicity of `L^s`-averages on a finite-measure positive-measure set. -/
theorem setLAverage_rpow_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    (hS0 : μ S ≠ 0) (hStop : μ S ≠ ⊤) {f : α → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict S))
    {s q : ℝ} (hs : 0 < s) (hsq : s ≤ q) :
    (⨍⁻ x in S, f x ^ s ∂μ) ^ (1 / s) ≤ (⨍⁻ x in S, f x ^ q ∂μ) ^ (1 / q) := by
  rcases eq_or_lt_of_le hsq with rfl | hlt
  · exact le_rfl
  have hq : 0 < q := hs.trans hlt
  have hr_gt1 : 1 < q / s := (one_lt_div hs).mpr hlt
  have hconj : Real.HolderConjugate (q / s) (q / (q - s)) := by
    refine Real.holderConjugate_iff.mpr ⟨hr_gt1, ?_⟩
    have hqs : 0 < q - s := sub_pos.mpr hlt
    field_simp [hq.ne', hs.ne', hqs.ne']
    ring
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) hconj
    (f := fun x ↦ f x ^ s) (g := fun _ ↦ (1 : ℝ≥0∞))
    (hf.pow_const s) aemeasurable_const
  have hL : ∫⁻ x in S, f x ^ s ∂μ = ∫⁻ x in S, f x ^ s * (1 : ℝ≥0∞) ∂μ := by simp
  have hpow1 : (fun x ↦ (f x ^ s) ^ (q / s)) = fun x ↦ f x ^ q := by
    ext x; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs.ne']
  have h1int : (∫⁻ _ in S, (1 : ℝ≥0∞) ^ (q / (q - s)) ∂μ) ^ (1 / (q / (q - s))) =
      μ S ^ (1 - s / q) := by
    simp only [ENNReal.one_rpow, setLIntegral_one]
    congr 1
    have hqs : 0 < q - s := sub_pos.mpr hlt
    field_simp [hq.ne', hqs.ne']
  simp only [Pi.mul_apply, mul_one] at hhold
  rw [hpow1, h1int, one_div_div] at hhold
  have havg : ⨍⁻ x in S, f x ^ s ∂μ ≤ (⨍⁻ x in S, f x ^ q ∂μ) ^ (s / q) := by
    rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
    have hmul : (∫⁻ x in S, f x ^ s ∂μ) * μ S ^ (s / q) ≤
        (∫⁻ x in S, f x ^ q ∂μ) ^ (s / q) * μ S := by
      calc (∫⁻ x in S, f x ^ s ∂μ) * μ S ^ (s / q)
          ≤ ((∫⁻ x in S, f x ^ q ∂μ) ^ (s / q) * μ S ^ (1 - s / q)) * μ S ^ (s / q) :=
            mul_le_mul' hhold le_rfl
        _ = (∫⁻ x in S, f x ^ q ∂μ) ^ (s / q) * (μ S ^ (1 - s / q) * μ S ^ (s / q)) := by ring
        _ = (∫⁻ x in S, f x ^ q ∂μ) ^ (s / q) * μ S := by
            rw [← ENNReal.rpow_add _ _ hS0 hStop, sub_add_cancel, ENNReal.rpow_one]
    rw [ENNReal.div_le_iff hS0 hStop]
    rw [← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.rpow_pos
      (pos_iff_ne_zero.mpr hS0) hStop).ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg (by positivity) hStop))] at hmul
    have hrew : (∫⁻ x in S, f x ^ q ∂μ) ^ (s / q) * μ S / μ S ^ (s / q) =
        (∫⁻ x in S, f x ^ q ∂μ) ^ (s / q) / μ S ^ (s / q) * μ S := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    rwa [← hrew]
  have hrp := ENNReal.rpow_le_rpow havg (one_div_nonneg.mpr hs.le)
  rwa [← ENNReal.rpow_mul, div_mul_div_comm, mul_one, mul_comm q s,
    div_mul_eq_div_div, div_self hs.ne'] at hrp

/-- Elementary `ℝ≥0∞` quasi-triangle bound `(a + b)^q ≤ 2^q * (a^q + b^q)` for `0 < q`. -/
theorem ennreal_add_rpow_le_two_rpow_mul {q : ℝ} (hq : 0 < q) (a b : ℝ≥0∞) :
    (a + b) ^ q ≤ ENNReal.ofReal ((2 : ℝ) ^ q) * (a ^ q + b ^ q) := by
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ q) = (2 : ℝ≥0∞) ^ q := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [h2]
  rcases le_total a b with hab | hba
  · calc (a + b) ^ q ≤ (b + b) ^ q := ENNReal.rpow_le_rpow (add_le_add hab le_rfl) hq.le
      _ = (2 * b) ^ q := by rw [two_mul]
      _ = (2 : ℝ≥0∞) ^ q * b ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq.le
      _ ≤ (2 : ℝ≥0∞) ^ q * (a ^ q + b ^ q) := mul_le_mul' le_rfl le_add_self
  · calc (a + b) ^ q ≤ (a + a) ^ q := ENNReal.rpow_le_rpow (add_le_add le_rfl hba) hq.le
      _ = (2 * a) ^ q := by rw [two_mul]
      _ = (2 : ℝ≥0∞) ^ q * a ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq.le
      _ ≤ (2 : ℝ≥0∞) ^ q * (a ^ q + b ^ q) := mul_le_mul' le_rfl le_self_add

end WolffHelpers

/-! ### 2. Macroscopic Weak Harnack Inequality via Straight-Line Chaining and Grid Cover -/

section MacroWeakHarnack

variable {N : ℕ}

/-- **Macroscopic weak Harnack inequality**: from `exists_smallBall_weakHarnack`, straight-line
chaining and a finite integer-grid cover upgrade the `L^{q_*}`-average radius from `2 ρ` to
`(3/2) r` inside `B(x₀, 2 r) ⊆ Ω` at the cost of shrinking the essential-infimum ball to
`r / 2 ^ K_rad`. -/
theorem exists_macro_weakHarnack [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ K_rad : ℕ, ∃ C_MWH : ℝ, 0 < C_MWH ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
          {u : EuclideanSpace ℝ (Fin N) → EReal}
          {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
          CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r a : ℝ},
            0 < r → 0 ≤ a → Metric.ball x₀ (2 * r) ⊆ Ω →
            (∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (2 * r))), (a : EReal) ≤ u x) →
            (⨍⁻ x in Metric.ball x₀ ((3 / 2) * r),
                (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume) ^ (1 / wolffExp N p) ≤
              ENNReal.ofReal C_MWH *
                (ballEssInf u x₀ (r / (2 : ℝ) ^ K_rad) - (a : EReal)).toENNReal := by
  have hq_star : 0 < wolffExp N p := wolffExp_pos hp1 hpN
  obtain ⟨C_WH, hC_WH, hWH⟩ := exists_smallBall_weakHarnack (N := N) hp1 hpN
  set K_rad : ℕ := 64 * N
  set M_ch : ℕ := 128 * N
  set B_int : ℤ := 256 * (N : ℤ) ^ 2
  set C_step : ℝ := (2 : ℝ) ^ ((N : ℝ) / wolffExp N p) * C_WH
  have hC_step : 0 < C_step := by dsimp only [C_step]; positivity
  set N_grid : ℝ := ((2 * (256 * N ^ 2) + 1 : ℕ) : ℝ) ^ N
  have hN_grid : 0 < N_grid := by dsimp only [N_grid]; positivity
  set C_MWH : ℝ := N_grid ^ (1 / wolffExp N p) * (C_WH * C_step ^ M_ch)
  have hC_MWH : 0 < C_MWH := by dsimp only [C_MWH]; positivity
  refine ⟨K_rad, C_MWH, hC_MWH, ?_⟩
  intro Ω hΩ μ μ₀ μs u gradU gradTrunc lamPos hsol x₀ r a hr ha hB2Ω ha_2r
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le (n := N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsN_le_N : √(N : ℝ) ≤ (N : ℝ) := by
    calc √(N : ℝ) ≤ √((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq hN_pos.le
  set ρ : ℝ := r / (64 * (N : ℝ))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have h16ρ_le : 16 * √(N : ℝ) * ρ ≤ r / 4 := by
    dsimp only [ρ]
    rw [show 16 * √(N : ℝ) * (r / (64 * (N : ℝ))) = (√(N : ℝ) / (N : ℝ)) * (r / 4) by ring]
    have hdiv : √(N : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hsN_le_N
    nlinarith
  have hρ_le_r4 : ρ ≤ r / 64 := by
    dsimp only [ρ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- Every point `y ∈ ball x₀ ((7/4) r)` has `ball y (16 √N ρ) ⊆ ball x₀ (2 r) ⊆ Ω`.
  have hball_safe : ∀ y : EuclideanSpace ℝ (Fin N), dist y x₀ < (7 / 4) * r →
      Metric.ball y (16 * √(N : ℝ) * ρ) ⊆ Metric.ball x₀ (2 * r) := fun y hy x hx ↦ by
    rw [Metric.mem_ball] at hx ⊢
    calc dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
      _ < 16 * √(N : ℝ) * ρ + (7 / 4) * r := add_lt_add hx hy
      _ ≤ r / 4 + (7 / 4) * r := by linarith
      _ = 2 * r := by ring
  -- Single-step comparison: if `dist z y < ρ` and `dist y x₀ < (7/4) r`, then
  -- `(ballEssInf u z ρ - a) ≤ C_step * (ballEssInf u y ρ - a)`.
  have hstep : ∀ y z : EuclideanSpace ℝ (Fin N),
      dist y x₀ < (7 / 4) * r → dist z y < ρ →
      (ballEssInf u z ρ - (a : EReal)).toENNReal ≤
        ENNReal.ofReal C_step * (ballEssInf u y ρ - (a : EReal)).toENNReal := fun y z hy hzy ↦ by
    have hBy2r : Metric.ball y (16 * √(N : ℝ) * ρ) ⊆ Metric.ball x₀ (2 * r) := hball_safe y hy
    have hByΩ : Metric.ball y (16 * √(N : ℝ) * ρ) ⊆ Ω := hBy2r.trans hB2Ω
    have ha_y : ∀ᵐ x ∂(volume.restrict (Metric.ball y (16 * √(N : ℝ) * ρ))), (a : EReal) ≤ u x :=
      ae_mono (Measure.restrict_mono hBy2r le_rfl) ha_2r
    have hwh := hWH hΩ hsol hρ ha hByΩ ha_y
    have hsub : Metric.ball z ρ ⊆ Metric.ball y (2 * ρ) := fun x hx ↦ by
      rw [Metric.mem_ball] at hx ⊢
      linarith [dist_triangle x z y]
    have hvol_eq : volume (Metric.ball y (2 * ρ)) =
        ENNReal.ofReal ((2 : ℝ) ^ N) * volume (Metric.ball z ρ) := by
      rw [volume_ball_eq_ofReal_pow y (by positivity), volume_ball_eq_ofReal_pow z hρ,
        mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
    have hconst_le : (ballEssInf u z ρ - (a : EReal)).toENNReal ^ wolffExp N p ≤
        ⨍⁻ x in Metric.ball z ρ, (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume := by
      have h1 : (ballEssInf u z ρ - (a : EReal)).toENNReal ^ wolffExp N p =
          ⨍⁻ _ in Metric.ball z ρ,
            (ballEssInf u z ρ - (a : EReal)).toENNReal ^ wolffExp N p ∂volume := by
        rw [setLAverage_const (measure_ball_pos volume z hρ).ne' measure_ball_lt_top.ne]
      rw [h1, setLAverage_eq, setLAverage_eq]
      refine ENNReal.div_le_div_right (lintegral_mono_ae ?_) _
      filter_upwards [ballEssInf_ae_le u z ρ] with x hx
      exact ENNReal.rpow_le_rpow (toENNReal_sub_coe_mono hx) hq_star.le
    have havg_le : ⨍⁻ x in Metric.ball z ρ,
        (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ N) *
          ⨍⁻ x in Metric.ball y (2 * ρ),
            (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume := by
      rw [setLAverage_eq, setLAverage_eq, hvol_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
          (Or.inl ENNReal.ofReal_ne_top),
        ← mul_assoc, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
        one_mul]
      exact mul_le_mul' le_rfl (lintegral_mono_set hsub)
    have hpow := ENNReal.rpow_le_rpow (hconst_le.trans havg_le) (one_div_nonneg.mpr hq_star.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_star.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_star.le),
      ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_natCast (2 : ℝ) N,
      ← Real.rpow_mul zero_le_two, mul_one_div] at hpow
    calc (ballEssInf u z ρ - (a : EReal)).toENNReal
        ≤ ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) / wolffExp N p)) *
            (ENNReal.ofReal C_WH * (ballEssInf u y ρ - (a : EReal)).toENNReal) :=
          hpow.trans (mul_le_mul' le_rfl hwh)
      _ = ENNReal.ofReal C_step * (ballEssInf u y ρ - (a : EReal)).toENNReal := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  -- Straight-line chaining from `x₀` to any `y` with `dist y x₀ < (3/2) r + ρ`.
  have hchain : ∀ y : EuclideanSpace ℝ (Fin N), dist y x₀ < (3 / 2) * r + ρ →
      (ballEssInf u y ρ - (a : EReal)).toENNReal ≤
        ENNReal.ofReal (C_step ^ M_ch) * (ballEssInf u x₀ ρ - (a : EReal)).toENNReal :=
    fun y hy ↦ by
      let z : ℕ → EuclideanSpace ℝ (Fin N) := fun j ↦
        x₀ + ((j : ℝ) / (M_ch : ℝ)) • (y - x₀)
      have hM_pos : (0 : ℝ) < (M_ch : ℝ) := by dsimp only [M_ch]; push_cast; positivity
      have hind : ∀ j : ℕ, j ≤ M_ch →
          (ballEssInf u (z j) ρ - (a : EReal)).toENNReal ≤
            ENNReal.ofReal (C_step ^ j) * (ballEssInf u x₀ ρ - (a : EReal)).toENNReal := by
        intro j
        induction j with
        | zero =>
          intro _
          have hz0 : z 0 = x₀ := by simp [z]
          rw [hz0, pow_zero, ENNReal.ofReal_one, one_mul]
        | succ j ih =>
          intro hj
          have hj_le : j ≤ M_ch := Nat.le_of_succ_le hj
          have hzj_dist : dist (z j) x₀ < (7 / 4) * r := by
            have h1 : dist (z j) x₀ = ((j : ℝ) / (M_ch : ℝ)) * dist y x₀ := by
              rw [dist_eq_norm, show z j - x₀ = ((j : ℝ) / (M_ch : ℝ)) • (y - x₀) by simp [z],
                norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm]
            have hfrac : (j : ℝ) / (M_ch : ℝ) ≤ 1 :=
              (div_le_one hM_pos).mpr (by exact_mod_cast hj_le)
            rw [h1]
            have hmul : ((j : ℝ) / (M_ch : ℝ)) * dist y x₀ ≤ dist y x₀ :=
              mul_le_of_le_one_left dist_nonneg hfrac
            linarith
          have hstep_dist : dist (z (j + 1)) (z j) < ρ := by
            have h1 : z (j + 1) - z j = ((1 : ℝ) / (M_ch : ℝ)) • (y - x₀) := by
              dsimp only [z]
              rw [add_sub_add_left_eq_sub, ← sub_smul]
              congr 1; push_cast; ring
            rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
            have hlt2r : dist y x₀ < 2 * r := by linarith
            calc (1 / (M_ch : ℝ)) * dist y x₀ < (1 / (M_ch : ℝ)) * (2 * r) :=
                  mul_lt_mul_of_pos_left hlt2r (by positivity)
              _ = ρ := by dsimp only [M_ch, ρ]; push_cast; field_simp [hN_pos.ne']; ring
          calc (ballEssInf u (z (j + 1)) ρ - (a : EReal)).toENNReal
              ≤ ENNReal.ofReal C_step * (ballEssInf u (z j) ρ - (a : EReal)).toENNReal :=
                hstep (z j) (z (j + 1)) hzj_dist hstep_dist
            _ ≤ ENNReal.ofReal C_step *
                  (ENNReal.ofReal (C_step ^ j) * (ballEssInf u x₀ ρ - (a : EReal)).toENNReal) :=
                mul_le_mul' le_rfl (ih hj_le)
            _ = ENNReal.ofReal (C_step ^ (j + 1)) *
                  (ballEssInf u x₀ ρ - (a : EReal)).toENNReal := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hC_step.le, pow_succ']
      have hzM : z M_ch = y := by
        dsimp only [z]
        rw [div_self hM_pos.ne', one_smul, add_sub_cancel]
      simpa [hzM] using hind M_ch le_rfl
  -- Finite integer-grid cover of `ball x₀ ((3/2) r)`.
  set h : ℝ := ρ / √(N : ℝ)
  have hh_pos : 0 < h := div_pos hρ hsN_pos
  let I_grid : Finset (Fin N → ℤ) :=
    Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-B_int) B_int
  let gridPt : (Fin N → ℤ) → EuclideanSpace ℝ (Fin N) := fun g ↦
    x₀ + WithLp.toLp 2 (fun i : Fin N ↦ (g i : ℝ) * h)
  let S_grid : Finset (Fin N → ℤ) :=
    I_grid.filter fun g ↦ dist (gridPt g) x₀ < (3 / 2) * r + ρ
  have hcover : Metric.ball x₀ ((3 / 2) * r) ⊆
      ⋃ g ∈ S_grid, Metric.ball (gridPt g) (2 * ρ) := fun x hx ↦ by
    rw [Metric.mem_ball] at hx
    let g : Fin N → ℤ := fun i ↦ ⌊((x - x₀) i) / h⌋
    have hg_dist : dist x (gridPt g) < ρ := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum_lt : ∑ i : Fin N, ‖(x - gridPt g) i‖ ^ 2 < ρ ^ 2 := by
        have hterm : ∀ i : Fin N, ‖(x - gridPt g) i‖ ^ 2 < h ^ 2 := fun i ↦ by
          have hcoord : (x - gridPt g) i = (x - x₀) i - (g i : ℝ) * h := by
            simp [gridPt]; ring
          rw [hcoord, Real.norm_eq_abs]
          have hlo : (g i : ℝ) ≤ (x - x₀) i / h := Int.floor_le _
          have hhi : (x - x₀) i / h < (g i : ℝ) + 1 := Int.lt_floor_add_one _
          have hlo' : 0 ≤ (x - x₀) i - (g i : ℝ) * h := by
            have := (le_div_iff₀ hh_pos).mp hlo; linarith
          have hhi' : (x - x₀) i - (g i : ℝ) * h < h := by
            have := (div_lt_iff₀ hh_pos).mp hhi; linarith
          rw [abs_of_nonneg hlo']
          nlinarith
        calc ∑ i : Fin N, ‖(x - gridPt g) i‖ ^ 2
            < ∑ _ : Fin N, h ^ 2 :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
          _ = (N : ℝ) * h ^ 2 := by simp
          _ = ρ ^ 2 := by
              dsimp only [h]
              rw [div_pow, Real.sq_sqrt hN_pos.le]
              field_simp [hN_pos.ne']
      calc √(∑ i : Fin N, ‖(x - gridPt g) i‖ ^ 2) < √(ρ ^ 2) :=
            Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt
        _ = ρ := Real.sqrt_sq hρ.le
    have hg_center : dist (gridPt g) x₀ < (3 / 2) * r + ρ := by
      calc dist (gridPt g) x₀ ≤ dist (gridPt g) x + dist x x₀ := dist_triangle _ _ _
        _ = dist x (gridPt g) + dist x x₀ := by rw [dist_comm]
        _ < ρ + (3 / 2) * r := add_lt_add hg_dist hx
        _ = (3 / 2) * r + ρ := add_comm _ _
    have hg_mem_I : g ∈ I_grid := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hci : |(x - x₀) i| ≤ (3 / 2) * r := by
        have h1 : |(x - x₀) i| ≤ ‖x - x₀‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) i
        rw [← dist_eq_norm] at h1
        exact h1.trans hx.le
      have hdiv_le : |(x - x₀) i / h| ≤ 96 * (N : ℝ) ^ 2 := by
        rw [abs_div, abs_of_pos hh_pos]
        calc |(x - x₀) i| / h ≤ ((3 / 2) * r) / h :=
              div_le_div_of_nonneg_right hci hh_pos.le
          _ = 96 * (N : ℝ) * √(N : ℝ) := by
              dsimp only [h, ρ]; field_simp [hN_pos.ne', hsN_pos.ne']; ring
          _ ≤ 96 * (N : ℝ) * (N : ℝ) := by nlinarith
          _ = 96 * (N : ℝ) ^ 2 := by ring
      have hB_cast : (B_int : ℝ) = 256 * (N : ℝ) ^ 2 := by dsimp only [B_int]; push_cast; ring
      have hhi_real : (x - x₀) i / h ≤ (B_int : ℝ) := by
        have := (abs_le.mp hdiv_le).2
        rw [hB_cast]; nlinarith
      refine ⟨?_, ?_⟩
      · exact Int.le_floor.mpr (by
          have : (-(B_int : ℝ)) ≤ (x - x₀) i / h := by
            have := (abs_le.mp hdiv_le).1; rw [hB_cast]; nlinarith
          simpa using this)
      · exact Int.floor_le_iff.mpr (by
          have : (x - x₀) i / h < (B_int : ℝ) + 1 := by linarith
          simpa using this)
    refine mem_iUnion₂.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_mem_I, hg_center⟩, ?_⟩
    rw [Metric.mem_ball]; linarith
  -- Bound the cardinality of `S_grid` by `N_grid`.
  have hcard_le : (S_grid.card : ℝ≥0∞) ≤ ENNReal.ofReal N_grid := by
    have h1 : S_grid.card ≤ I_grid.card := Finset.card_filter_le _ _
    have h2 : I_grid.card = (2 * (256 * N ^ 2) + 1) ^ N := by
      rw [Fintype.card_piFinset]
      have hIcc : (Finset.Icc (-B_int) B_int).card = 2 * (256 * N ^ 2) + 1 := by
        rw [Int.card_Icc]
        have hsub : B_int + 1 - -B_int = ((2 * (256 * N ^ 2) + 1 : ℕ) : ℤ) := by
          dsimp only [B_int]; push_cast; ring
        rw [hsub, Int.toNat_natCast]
      simp [hIcc]
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (S_grid.card : ℝ) ≤ (I_grid.card : ℝ) := by exact_mod_cast h1
      _ = N_grid := by rw [h2]; dsimp only [N_grid]; push_cast; rfl
  -- Bound each grid ball integral by `volume (ball x₀ ((3/2) r)) * (C_WH * C_step^M_ch * ...)^q_*`.
  have hvol_small : ∀ g : Fin N → ℤ,
      volume (Metric.ball (gridPt g) (2 * ρ)) ≤ volume (Metric.ball x₀ ((3 / 2) * r)) := fun g ↦ by
    rw [volume_ball_eq_ofReal_pow (gridPt g) (by positivity),
      volume_ball_eq_ofReal_pow x₀ (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ N)) le_rfl
    linarith
  have hball_int : ∀ g ∈ S_grid,
      ∫⁻ x in Metric.ball (gridPt g) (2 * ρ),
        (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume ≤
        volume (Metric.ball x₀ ((3 / 2) * r)) *
          (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
            (ballEssInf u x₀ ρ - (a : EReal)).toENNReal) ^ wolffExp N p := fun g hg ↦ by
    have hg_dist : dist (gridPt g) x₀ < (3 / 2) * r + ρ := (Finset.mem_filter.mp hg).2
    have hsafe : Metric.ball (gridPt g) (16 * √(N : ℝ) * ρ) ⊆ Metric.ball x₀ (2 * r) :=
      hball_safe (gridPt g) (by linarith)
    have hwh := hWH hΩ hsol hρ ha (hsafe.trans hB2Ω)
      (ae_mono (Measure.restrict_mono hsafe le_rfl) ha_2r)
    have hch := hchain (gridPt g) hg_dist
    have hcomb : (⨍⁻ x in Metric.ball (gridPt g) (2 * ρ),
        (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume) ^ (1 / wolffExp N p) ≤
        ENNReal.ofReal (C_WH * C_step ^ M_ch) * (ballEssInf u x₀ ρ - (a : EReal)).toENNReal := by
      calc _ ≤ ENNReal.ofReal C_WH *
                (ENNReal.ofReal (C_step ^ M_ch) * (ballEssInf u x₀ ρ - (a : EReal)).toENNReal) :=
              hwh.trans (mul_le_mul' le_rfl hch)
        _ = ENNReal.ofReal (C_WH * C_step ^ M_ch) *
              (ballEssInf u x₀ ρ - (a : EReal)).toENNReal := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hC_WH.le]
    have havg := ENNReal.rpow_le_rpow hcomb hq_star.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_star.ne', ENNReal.rpow_one, setLAverage_eq,
      ENNReal.div_le_iff (measure_ball_pos volume (gridPt g) (by positivity)).ne'
        measure_ball_lt_top.ne] at havg
    calc ∫⁻ x in Metric.ball (gridPt g) (2 * ρ),
            (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume
        ≤ (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
            (ballEssInf u x₀ ρ - (a : EReal)).toENNReal) ^ wolffExp N p *
            volume (Metric.ball (gridPt g) (2 * ρ)) := havg
      _ ≤ (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
            (ballEssInf u x₀ ρ - (a : EReal)).toENNReal) ^ wolffExp N p *
            volume (Metric.ball x₀ ((3 / 2) * r)) := mul_le_mul' le_rfl (hvol_small g)
      _ = volume (Metric.ball x₀ ((3 / 2) * r)) *
            (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
              (ballEssInf u x₀ ρ - (a : EReal)).toENNReal) ^ wolffExp N p := mul_comm _ _
  -- Sum over `S_grid`, divide by `volume (ball x₀ ((3/2) r))`, and take `1 / q_*`-th power.
  have hsum_le : ∫⁻ x in Metric.ball x₀ ((3 / 2) * r),
      (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume ≤
      (ENNReal.ofReal N_grid *
        (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
          (ballEssInf u x₀ ρ - (a : EReal)).toENNReal) ^ wolffExp N p) *
        volume (Metric.ball x₀ ((3 / 2) * r)) := by
    calc ∫⁻ x in Metric.ball x₀ ((3 / 2) * r),
            (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume
        ≤ ∫⁻ x in ⋃ g ∈ S_grid, Metric.ball (gridPt g) (2 * ρ),
            (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume := lintegral_mono_set hcover
      _ ≤ ∑ g ∈ S_grid, ∫⁻ x in Metric.ball (gridPt g) (2 * ρ),
            (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume := by
          refine Finset.induction_on S_grid (by simp) fun g s hgs ih ↦ ?_
          rw [Finset.set_biUnion_insert, Finset.sum_insert hgs]
          exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
      _ ≤ ∑ _ ∈ S_grid, volume (Metric.ball x₀ ((3 / 2) * r)) *
            (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
              (ballEssInf u x₀ ρ - (a : EReal)).toENNReal) ^ wolffExp N p :=
          Finset.sum_le_sum hball_int
      _ = (S_grid.card : ℝ≥0∞) * (volume (Metric.ball x₀ ((3 / 2) * r)) *
            (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
              (ballEssInf u x₀ ρ - (a : EReal)).toENNReal) ^ wolffExp N p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal N_grid * (volume (Metric.ball x₀ ((3 / 2) * r)) *
            (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
              (ballEssInf u x₀ ρ - (a : EReal)).toENNReal) ^ wolffExp N p) :=
          mul_le_mul' hcard_le le_rfl
      _ = (ENNReal.ofReal N_grid *
            (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
              (ballEssInf u x₀ ρ - (a : EReal)).toENNReal) ^ wolffExp N p) *
            volume (Metric.ball x₀ ((3 / 2) * r)) := by ring
  have havg_big : ⨍⁻ x in Metric.ball x₀ ((3 / 2) * r),
      (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume ≤
      ENNReal.ofReal N_grid *
        (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
          (ballEssInf u x₀ ρ - (a : EReal)).toENNReal) ^ wolffExp N p := by
    rw [setLAverage_eq, ENNReal.div_le_iff (measure_ball_pos volume x₀ (by positivity)).ne'
      measure_ball_lt_top.ne]
    exact hsum_le
  have hrp := ENNReal.rpow_le_rpow havg_big (one_div_nonneg.mpr hq_star.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_star.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq_star.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hN_grid, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hrp
  have hrad_le : r / (2 : ℝ) ^ K_rad ≤ ρ := by
    dsimp only [ρ, K_rad]
    have hpow_ge : (64 * N : ℝ) ≤ (2 : ℝ) ^ (64 * N) := by
      exact_mod_cast Nat.lt_two_pow_self.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (64 * (N : ℝ)) ≤ (2 : ℝ) ^ (64 * N) := by simpa using hpow_ge
    nlinarith
  exact hrp.trans (mul_le_mul' le_rfl (toENNReal_sub_coe_mono (ballEssInf_mono_radius hrad_le)))

end MacroWeakHarnack

end TauCeti.PDE
