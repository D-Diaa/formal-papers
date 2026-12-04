/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import TauCeti.Analysis.GradientFlow.MaximalSlope.Basic

import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Convergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Łojasiewicz Convergence Rate Trichotomy and Separating Energy Witnesses

This module proves the Łojasiewicz power convergence rate trichotomy for quadratic curves of maximal
slope trapped in a Łojasiewicz ball (exponential decay for `θ = 1 / 2`, polynomial decay
`O(t ^ (-(1 - θ) / (2 * θ - 1)))` for `θ ∈ (1 / 2, 1)`, and finite-time extinction for
`θ ∈ [0, 1 / 2)`), together with domain-authentic positive and negative witnesses separating all
regimes on nontrivial Hilbert spaces, normed spaces, and `ℝ`.

## Main declarations

* `TauCeti.IsCurveOfMaximalSlope.exp_decay_of_satisfiesLojasiewiczOn_ball_one_half`: exponential
  energy and trajectory decay for Łojasiewicz exponent `θ = 1 / 2`.
* `TauCeti.IsCurveOfMaximalSlope.poly_decay_of_satisfiesLojasiewiczOn_ball_Ioo`: polynomial energy
  and trajectory decay for `θ ∈ (1 / 2, 1)`.
* `TauCeti.IsCurveOfMaximalSlope.eq_of_satisfiesLojasiewiczOn_ball_Ico`: finite-time extinction for
  `θ ∈ [0, 1 / 2)`.
* `TauCeti.descendingSlope_half_norm_sq`, `TauCeti.satisfiesLojasiewiczOn_half_norm_sq`,
  `TauCeti.hasLocalMetricKLAt_half_norm_sq_zero`: quadratic potential witness (`θ = 1 / 2`) on any
  real inner product space.
* `TauCeti.satisfiesLojasiewiczOn_quartic_three_quarters`,
  `TauCeti.not_satisfiesLojasiewiczOn_quartic_one_half`: quartic potential witness on `ℝ` satisfying
  `θ = 3 / 4` and failing `θ = 1 / 2` on every neighborhood of `0`.
* `TauCeti.satisfiesLojasiewiczOn_norm_zero`, `TauCeti.not_isDesingularizingOn_neg_id`,
  `TauCeti.not_satisfiesMetricKLOn_const_of_nontrivial`,
  `TauCeti.not_hasLocalMetricKLAt_const_of_not_isolated`: sharp `θ = 0` norm witness on nontrivial
  normed spaces and negative desingularizing / metric-`KL` / local-`KL` witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped ENNReal NNReal Interval

namespace TauCeti

/-! ### Łojasiewicz convergence rate trichotomy -/

section RateTrichotomy

private lemma lojasiewicz_ball_setup
    {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X}
    {x_star x_inf : X} {t₀ r c_star η c θ : ℝ}
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici t₀))
    (hφ : LowerSemicontinuous φ)
    (hg : ∀ z, φ z ≠ ⊤ → φ z ≠ ⊥ → descendingSlope φ z ≤ g z)
    (hloj : SatisfiesLojasiewiczOn φ (Metric.ball x_star r) c_star η c θ)
    (hge : ∀ t ≥ t₀, (c_star : EReal) ≤ φ (u t))
    (hlt₀ : (φ (u t₀)).toReal < c_star + η)
    (hrho : dist (u t₀) x_star +
      lojasiewiczProfile c θ (max ((φ (u t₀)).toReal - c_star) 0) < r)
    (hx_inf : Tendsto u atTop (𝓝 x_inf)) :
    (∀ t ≥ t₀, u t ∈ Metric.ball x_star r) ∧
      (∀ t ≥ t₀,
        dist (u t) x_inf ≤ (∫⁻ s in Ioi t, metricDerivative u s).toReal ∧
        ∫⁻ s in Ioi t, metricDerivative u s ≤
          ENNReal.ofReal (lojasiewiczProfile c θ (max ((φ (u t)).toReal - c_star) 0))) ∧
      (∀ s ≥ t₀, 0 ≤ (φ (u s)).toReal - c_star) ∧
      AntitoneOn (fun s ↦ (φ (u s)).toReal - c_star) (Ici t₀) := by
  obtain ⟨htrap, -, -, hconv⟩ :=
    hu.mem_ball_and_tendsto_of_satisfiesMetricKLOn_ball hφ hg hloj.satisfiesMetricKLOn
      hge hlt₀ hrho
  obtain ⟨-, -, htail⟩ := hconv x_inf hx_inf
  refine ⟨htrap, htail, fun s hs ↦ ?_, fun s hs t ht hst ↦
    sub_le_sub_right (EReal.toReal_le_toReal (hu.antitoneOn hs ht hst)
      (hu.apply_ne_bot ht) (hu.apply_ne_top hs)) c_star⟩
  have h1 := EReal.toReal_le_toReal (hge s hs) (EReal.coe_ne_bot c_star) (hu.apply_ne_top hs)
  rw [EReal.toReal_coe] at h1
  linarith

private lemma antitone_ae_deriv_le_rpow {E : ℝ → ℝ} {t₀ T κ θ : ℝ} (ht₀T : t₀ < T)
    (hE_anti : AntitoneOn E (Icc t₀ T)) (hE_pos : ∀ t ∈ Icc t₀ T, 0 < E t)
    (hstep : ∀ s ∈ Icc t₀ T, ∀ t ∈ Icc t₀ T, s ≤ t → κ * (t - s) * E t ^ (2 * θ) ≤ E s - E t) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ T), deriv E t ≤ -κ * E t ^ (2 * θ) := by
  obtain ⟨he_diff, -⟩ := antitoneOn_ae_diff_and_lintegral ht₀T.le hE_anti
  filter_upwards [he_diff, ae_restrict_mem measurableSet_Ioo] with t hdt ht
  have htI : t ∈ Icc t₀ T := Ioo_subset_Icc_self ht
  have hlim_lhs : Tendsto (fun s ↦ κ * E s ^ (2 * θ)) (𝓝[>] t) (𝓝 (κ * E t ^ (2 * θ))) := by
    have hc : ContinuousAt (fun x : ℝ ↦ κ * x ^ (2 * θ)) (E t) :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl (hE_pos t htI).ne'))
    exact (hc.tendsto.comp hdt.continuousAt).mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun s ↦ (E t - E s) / (s - t)) (𝓝[>] t) (𝓝 (-deriv E t)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hdt.hasDerivAt).mono_left (nhdsGT_le_nhdsNE t)
    refine h1.neg.congr' (Eventually.of_forall fun s ↦ ?_)
    rw [slope_def_field]; ring
  have hineq : κ * E t ^ (2 * θ) ≤ -deriv E t := by
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
    rw [le_div_iff₀ (sub_pos.2 hs.1)]
    linarith [hstep t htI s ⟨ht.1.le.trans hs.1.le, hs.2.le⟩ hs.1.le]
  linarith

private lemma energy_step_rpow_of_lojasiewicz_ball {X : Type*} [MetricSpace X]
    {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X} {x_star : X} {t₀ r c_star η c θ : ℝ}
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici t₀))
    (hg : ∀ z, φ z ≠ ⊤ → φ z ≠ ⊥ → descendingSlope φ z ≤ g z)
    (hloj : SatisfiesLojasiewiczOn φ (Metric.ball x_star r) c_star η c θ)
    (htrap : ∀ t ≥ t₀, u t ∈ Metric.ball x_star r)
    (hlt₀ : (φ (u t₀)).toReal < c_star + η)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t)
    (hEt_pos : 0 < (φ (u t)).toReal - c_star) :
    1 / (2 * c ^ 2) * (t - s) * ((φ (u t)).toReal - c_star) ^ (2 * θ) ≤
      ((φ (u s)).toReal - c_star) - ((φ (u t)).toReal - c_star) := by
  have hc : 0 < c := hloj.2.1
  have ht : t₀ ≤ t := hs.trans hst
  have hdiss_le := hu.apply_add_dissipation_le hs ht hst
  have hfin_d : dissipation 2 2 g u s t ≠ ∞ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hu.apply_ne_bot ht),
      top_le_iff] at hdiss_le
    exact hu.apply_ne_top hs hdiss_le
  have hdiss_real : (dissipation 2 2 g u s t).toReal ≤
      ((φ (u s)).toReal - c_star) - ((φ (u t)).toReal - c_star) := by
    have h1 := hu.apply_add_dissipation_le hs ht hst
    rw [← EReal.coe_toReal (hu.apply_ne_top hs) (hu.apply_ne_bot hs),
        ← EReal.coe_toReal (hu.apply_ne_top ht) (hu.apply_ne_bot ht),
        ← EReal.coe_ennreal_toReal hfin_d, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith
  have hpoint : ∀ τ ∈ Ioc s t,
      ENNReal.ofReal ((((φ (u t)).toReal - c_star) ^ (2 * θ)) / c ^ 2) ≤ g (u τ) ^ (2 : ℝ) := by
    intro τ hτ
    have hτ_ge : t₀ ≤ τ := hs.trans hτ.1.le
    have hEτ_ge : (φ (u t)).toReal - c_star ≤ (φ (u τ)).toReal - c_star :=
      sub_le_sub_right (EReal.toReal_le_toReal (hu.antitoneOn hτ_ge ht hτ.2)
        (hu.apply_ne_bot ht) (hu.apply_ne_top hτ_ge)) c_star
    have hEτ_pos : 0 < (φ (u τ)).toReal - c_star := hEt_pos.trans_le hEτ_ge
    have hφτ_lt : (φ (u τ)).toReal < c_star + η :=
      (EReal.toReal_le_toReal (hu.antitoneOn (le_rfl : t₀ ∈ Ici t₀) hτ_ge hτ_ge)
        (hu.apply_ne_bot hτ_ge) (hu.apply_ne_top (le_rfl : t₀ ∈ Ici t₀))).trans_lt hlt₀
    have hloj_τ := (hloj.2.2.2 (u τ) (htrap τ hτ_ge) (hu.apply_ne_top hτ_ge)
      (hu.apply_ne_bot hτ_ge) ⟨by linarith, hφτ_lt⟩).trans
        (mul_le_mul_of_nonneg_left (hg (u τ) (hu.apply_ne_top hτ_ge) (hu.apply_ne_bot hτ_ge))
          bot_le)
    have hdiv_le : ENNReal.ofReal ((((φ (u t)).toReal - c_star) ^ θ) / c) ≤ g (u τ) := by
      have hmono : ((φ (u t)).toReal - c_star) ^ θ ≤ ((φ (u τ)).toReal - c_star) ^ θ :=
        Real.rpow_le_rpow hEt_pos.le hEτ_ge hloj.2.2.1.1
      rw [ENNReal.ofReal_div_of_pos hc]
      exact ENNReal.div_le_of_le_mul' ((ENNReal.ofReal_le_ofReal hmono).trans hloj_τ)
    have hsq_le := ENNReal.rpow_le_rpow hdiv_le zero_le_two
    have hlhs_eq : ENNReal.ofReal ((((φ (u t)).toReal - c_star) ^ θ) / c) ^ (2 : ℝ) =
        ENNReal.ofReal ((((φ (u t)).toReal - c_star) ^ (2 * θ)) / c ^ 2) := by
      have hnn : 0 ≤ (((φ (u t)).toReal - c_star) ^ θ) / c :=
        div_nonneg (Real.rpow_pos_of_pos hEt_pos _).le hc.le
      have h1 : ENNReal.ofReal ((((φ (u t)).toReal - c_star) ^ θ) / c) ^ (2 : ℝ) =
          ENNReal.ofReal ((((φ (u t)).toReal - c_star) ^ θ) / c) ^ (2 : ℕ) := by
        exact_mod_cast
          ENNReal.rpow_natCast (ENNReal.ofReal ((((φ (u t)).toReal - c_star) ^ θ) / c)) 2
      have h2 : ((((φ (u t)).toReal - c_star) ^ θ) / c) ^ 2 =
          (((φ (u t)).toReal - c_star) ^ (2 * θ)) / c ^ 2 := by
        rw [div_pow, ← Real.rpow_natCast (_ ^ θ) 2, ← Real.rpow_mul hEt_pos.le]
        congr 1
        have hexp2 : θ * (2 : ℕ) = 2 * θ := by push_cast; ring
        rw [hexp2]
      rw [h1, ← ENNReal.ofReal_pow hnn 2, h2]
    rwa [hlhs_eq] at hsq_le
  have hconst_le : ENNReal.ofReal (1 / (2 * c ^ 2) * (t - s) *
      ((φ (u t)).toReal - c_star) ^ (2 * θ)) ≤ dissipation 2 2 g u s t := by
    have heq_const : 1 / (2 * c ^ 2) * (t - s) * ((φ (u t)).toReal - c_star) ^ (2 * θ) =
        ((((φ (u t)).toReal - c_star) ^ (2 * θ)) / c ^ 2) * (t - s) / 2 := by ring
    rw [heq_const, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul (div_nonneg (Real.rpow_pos_of_pos hEt_pos _).le (sq_nonneg c)),
      dissipation_def]
    refine le_trans ?_ le_add_self
    rw [uIoc_of_le hst, ENNReal.ofReal_ofNat]
    refine ENNReal.div_le_div_right ?_ 2
    calc ENNReal.ofReal ((((φ (u t)).toReal - c_star) ^ (2 * θ)) / c ^ 2) * ENNReal.ofReal (t - s)
        = ∫⁻ _ in Ioc s t,
            ENNReal.ofReal ((((φ (u t)).toReal - c_star) ^ (2 * θ)) / c ^ 2) := by
          rw [setLIntegral_const, Real.volume_Ioc]
      _ ≤ ∫⁻ τ in Ioc s t, g (u τ) ^ (2 : ℝ) := setLIntegral_mono' measurableSet_Ioc hpoint
  have hreal_le := ENNReal.toReal_mono hfin_d hconst_le
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hst))
    (Real.rpow_pos_of_pos hEt_pos _).le)] at hreal_le
  exact hreal_le.trans hdiss_real

/-- **Łojasiewicz convergence rate trichotomy (i): exponential decay for `θ = 1 / 2`.** -/
theorem IsCurveOfMaximalSlope.exp_decay_of_satisfiesLojasiewiczOn_ball_one_half
    {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X}
    {x_star x_inf : X} {t₀ r c_star η c : ℝ}
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici t₀))
    (hφ : LowerSemicontinuous φ)
    (hg : ∀ z, φ z ≠ ⊤ → φ z ≠ ⊥ → descendingSlope φ z ≤ g z)
    (hloj : SatisfiesLojasiewiczOn φ (Metric.ball x_star r) c_star η c (1 / 2))
    (hge : ∀ t ≥ t₀, (c_star : EReal) ≤ φ (u t))
    (hlt₀ : (φ (u t₀)).toReal < c_star + η)
    (hrho : dist (u t₀) x_star +
      lojasiewiczProfile c (1 / 2) (max ((φ (u t₀)).toReal - c_star) 0) < r)
    (hx_inf : Tendsto u atTop (𝓝 x_inf)) :
    ∀ t ≥ t₀,
      (φ (u t)).toReal - c_star ≤
        ((φ (u t₀)).toReal - c_star) * Real.exp (-(t - t₀) / (2 * c ^ 2)) ∧
      dist (u t) x_inf ≤
        2 * c * Real.sqrt ((φ (u t₀)).toReal - c_star) *
          Real.exp (-(t - t₀) / (4 * c ^ 2)) := by
  have hc : 0 < c := hloj.2.1
  set E : ℝ → ℝ := fun s ↦ (φ (u s)).toReal - c_star
  obtain ⟨htrap, htail, hE_nn, hE_anti⟩ :=
    lojasiewicz_ball_setup hu hφ hg hloj hge hlt₀ hrho hx_inf
  intro T hT
  set κ := 1 / (2 * c ^ 2)
  have hκ : 0 < κ := by positivity
  have hE_bound : E T ≤ E t₀ * Real.exp (-κ * (T - t₀)) := by
    rcases eq_or_lt_of_le hT with rfl | hlt
    · simp
    rcases eq_or_lt_of_le (hE_nn T hT) with hET0 | hET_pos
    · change (φ (u T)).toReal - c_star ≤ _; rw [← hET0]
      exact mul_nonneg (hE_nn t₀ le_rfl) (Real.exp_pos _).le
    have hE_pos : ∀ s ∈ Icc t₀ T, 0 < E s := fun s hs ↦
      hET_pos.trans_le (hE_anti hs.1 hT hs.2)
    have hae := antitone_ae_deriv_le_rpow hlt (hE_anti.mono fun _ hs ↦ hs.1) hE_pos
      fun s hs t ht hst ↦ energy_step_rpow_of_lojasiewicz_ball hu hg hloj htrap hlt₀
        hs.1 hst (hE_pos t ht)
    let L : ℝ → ℝ := fun s ↦ Real.log (E s)
    have hL_anti : AntitoneOn L (Icc t₀ T) := fun s hs t ht hst ↦
      Real.log_le_log (hE_pos t ht) (hE_anti hs.1 ht.1 hst)
    obtain ⟨he_diff, -⟩ := antitoneOn_ae_diff_and_lintegral hlt.le (hE_anti.mono fun _ hs ↦ hs.1)
    obtain ⟨_, hL_int⟩ := antitoneOn_ae_diff_and_lintegral hlt.le hL_anti
    have hae_L : ∀ᵐ s ∂volume.restrict (Ioo t₀ T),
        ENNReal.ofReal κ ≤ ENNReal.ofReal (-deriv L s) := by
      filter_upwards [hae, he_diff, ae_restrict_mem measurableSet_Ioo] with s hderiv hdt hs
      have hpos := hE_pos s (Ioo_subset_Icc_self hs)
      have hhd : HasDerivAt L (deriv E s / E s) s := hdt.hasDerivAt.log hpos.ne'
      rw [hhd.deriv]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrpow : E s ^ (2 * (1 / 2 : ℝ)) = E s := by norm_num
      rw [hrpow] at hderiv
      rw [← neg_div, le_div_iff₀ hpos]
      linarith
    have hlint : ENNReal.ofReal (κ * (T - t₀)) ≤ ENNReal.ofReal (L t₀ - L T) := by
      calc ENNReal.ofReal (κ * (T - t₀))
          = ∫⁻ _ in Ioc t₀ T, ENNReal.ofReal κ := by
            rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hκ.le]
        _ = ∫⁻ _ in Ioo t₀ T, ENNReal.ofReal κ := by rw [restrict_Ioo_eq_restrict_Ioc]
        _ ≤ ∫⁻ s in Ioo t₀ T, ENNReal.ofReal (-deriv L s) := lintegral_mono_ae hae_L
        _ = ∫⁻ s in Ioc t₀ T, ENNReal.ofReal (-deriv L s) := by rw [restrict_Ioo_eq_restrict_Ioc]
        _ ≤ ENNReal.ofReal (L t₀ - L T) := hL_int
    have hlog : κ * (T - t₀) ≤ Real.log (E t₀) - Real.log (E T) :=
      (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hL_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT))).1 hlint
    have hexp := Real.exp_le_exp.2
      (show Real.log (E T) ≤ Real.log (E t₀) + (-κ * (T - t₀)) by linarith)
    rwa [Real.exp_log hET_pos, Real.exp_add, Real.exp_log (hE_pos t₀ ⟨le_rfl, hT⟩)] at hexp
  have hexp_arg : -κ * (T - t₀) = -(T - t₀) / (2 * c ^ 2) := by dsimp [κ]; ring
  rw [hexp_arg] at hE_bound
  refine ⟨hE_bound, ?_⟩
  obtain ⟨hdist_T, hint_T⟩ := htail T hT
  have hprof_nn : 0 ≤ lojasiewiczProfile c (1 / 2) (max (E T) 0) := by
    rw [lojasiewiczProfile_eq_mul_rpow_of_nonneg (by norm_num) (le_max_right _ _)]
    positivity
  have htoReal_le : (∫⁻ s in Ioi T, metricDerivative u s).toReal ≤
      lojasiewiczProfile c (1 / 2) (max (E T) 0) := by
    rw [← ENNReal.toReal_ofReal hprof_nn]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_T
  have hprof_eq : lojasiewiczProfile c (1 / 2) (max (E T) 0) = 2 * c * Real.sqrt (E T) := by
    rw [max_eq_left (hE_nn T hT),
      lojasiewiczProfile_eq_mul_rpow_of_nonneg (by norm_num) (hE_nn T hT)]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, ← Real.sqrt_eq_rpow]
    ring
  have hsqrt_bound : Real.sqrt (E T) ≤
      Real.sqrt (E t₀) * Real.exp (-(T - t₀) / (4 * c ^ 2)) := by
    calc Real.sqrt (E T)
        ≤ Real.sqrt (E t₀ * Real.exp (-(T - t₀) / (2 * c ^ 2))) := Real.sqrt_le_sqrt hE_bound
      _ = Real.sqrt (E t₀) * Real.sqrt (Real.exp (-(T - t₀) / (2 * c ^ 2))) :=
          Real.sqrt_mul (hE_nn t₀ le_rfl) _
      _ = Real.sqrt (E t₀) * Real.exp (-(T - t₀) / (4 * c ^ 2)) := by
          congr 1
          have hexp_sq : Real.exp (-(T - t₀) / (2 * c ^ 2)) =
              Real.exp (-(T - t₀) / (4 * c ^ 2)) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [hexp_sq, Real.sqrt_sq (Real.exp_pos _).le]
  calc dist (u T) x_inf
      ≤ lojasiewiczProfile c (1 / 2) (max (E T) 0) := hdist_T.trans htoReal_le
    _ = 2 * c * Real.sqrt (E T) := hprof_eq
    _ ≤ 2 * c * (Real.sqrt (E t₀) * Real.exp (-(T - t₀) / (4 * c ^ 2))) :=
        mul_le_mul_of_nonneg_left hsqrt_bound (by positivity)
    _ = 2 * c * Real.sqrt (E t₀) * Real.exp (-(T - t₀) / (4 * c ^ 2)) := by ring

/-- **Łojasiewicz convergence rate trichotomy (ii): polynomial decay for `θ ∈ Set.Ioo (1 / 2) 1`.**
-/
theorem IsCurveOfMaximalSlope.poly_decay_of_satisfiesLojasiewiczOn_ball_Ioo
    {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X}
    {x_star x_inf : X} {t₀ r c_star η c θ : ℝ}
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici t₀))
    (hφ : LowerSemicontinuous φ)
    (hg : ∀ z, φ z ≠ ⊤ → φ z ≠ ⊥ → descendingSlope φ z ≤ g z)
    (hθ : θ ∈ Ioo (1 / 2) 1)
    (hloj : SatisfiesLojasiewiczOn φ (Metric.ball x_star r) c_star η c θ)
    (hge : ∀ t ≥ t₀, (c_star : EReal) ≤ φ (u t))
    (hlt₀ : (φ (u t₀)).toReal < c_star + η)
    (hE₀_pos : 0 < (φ (u t₀)).toReal - c_star)
    (hrho : dist (u t₀) x_star +
      lojasiewiczProfile c θ (max ((φ (u t₀)).toReal - c_star) 0) < r)
    (hx_inf : Tendsto u atTop (𝓝 x_inf)) :
    ∀ t ≥ t₀,
      (φ (u t)).toReal - c_star ≤
        (((φ (u t₀)).toReal - c_star) ^ (1 - 2 * θ) +
          (2 * θ - 1) / (2 * c ^ 2) * (t - t₀)) ^ (-(1 / (2 * θ - 1))) ∧
      dist (u t) x_inf ≤
        c / (1 - θ) *
          (((φ (u t₀)).toReal - c_star) ^ (1 - 2 * θ) +
            (2 * θ - 1) / (2 * c ^ 2) * (t - t₀)) ^ (-((1 - θ) / (2 * θ - 1))) := by
  have hc : 0 < c := hloj.2.1
  have hα : 0 < 2 * θ - 1 := by linarith [hθ.1]
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  set E : ℝ → ℝ := fun s ↦ (φ (u s)).toReal - c_star
  obtain ⟨htrap, htail, hE_nn, hE_anti⟩ :=
    lojasiewicz_ball_setup hu hφ hg hloj hge hlt₀ hrho hx_inf
  intro T hT
  set κ := 1 / (2 * c ^ 2)
  have hκ : 0 < κ := by positivity
  have hbase_pos : 0 < E t₀ ^ (1 - 2 * θ) + (2 * θ - 1) / (2 * c ^ 2) * (T - t₀) :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hE₀_pos _)
      (mul_nonneg (div_nonneg hα.le (by positivity)) (sub_nonneg.2 hT))
  have hE_bound : E T ≤
      (E t₀ ^ (1 - 2 * θ) + (2 * θ - 1) / (2 * c ^ 2) * (T - t₀)) ^ (-(1 / (2 * θ - 1))) := by
    have hcoeff_eq : (2 * θ - 1) / (2 * c ^ 2) = (2 * θ - 1) * κ := by dsimp [κ]; ring
    rw [hcoeff_eq] at hbase_pos ⊢
    rcases eq_or_lt_of_le hT with rfl | hlt
    · simp only [sub_self, mul_zero, add_zero]
      rw [← Real.rpow_mul hE₀_pos.le]
      have hexp_eq : (1 - 2 * θ) * -(1 / (2 * θ - 1)) = 1 := by
        have : 1 - 2 * θ = -(2 * θ - 1) := by ring
        rw [this]; field_simp [hα.ne']
      rw [hexp_eq, Real.rpow_one]
    rcases eq_or_lt_of_le (hE_nn T hT) with hET0 | hET_pos
    · change (φ (u T)).toReal - c_star ≤ _; rw [← hET0]
      exact (Real.rpow_pos_of_pos hbase_pos _).le
    have hE_pos : ∀ s ∈ Icc t₀ T, 0 < E s := fun s hs ↦
      hET_pos.trans_le (hE_anti hs.1 hT hs.2)
    have hae := antitone_ae_deriv_le_rpow hlt (hE_anti.mono fun _ hs ↦ hs.1) hE_pos
      fun s hs t ht hst ↦ energy_step_rpow_of_lojasiewicz_ball hu hg hloj htrap hlt₀
        hs.1 hst (hE_pos t ht)
    let negQ : ℝ → ℝ := fun s ↦ -(E s ^ (1 - 2 * θ))
    have hnegQ_anti : AntitoneOn negQ (Icc t₀ T) := by
      intro s hs t ht hst
      dsimp only [negQ]; rw [neg_le_neg_iff]
      have heq_neg : 1 - 2 * θ = -(2 * θ - 1) := by ring
      rw [heq_neg, Real.rpow_neg (hE_pos s hs).le, Real.rpow_neg (hE_pos t ht).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (hE_pos t ht) _)
        (Real.rpow_le_rpow (hE_pos t ht).le (hE_anti hs.1 ht.1 hst) hα.le)
    obtain ⟨he_diff, -⟩ := antitoneOn_ae_diff_and_lintegral hlt.le (hE_anti.mono fun _ hs ↦ hs.1)
    obtain ⟨_, hnegQ_int⟩ := antitoneOn_ae_diff_and_lintegral hlt.le hnegQ_anti
    have hae_Q : ∀ᵐ s ∂volume.restrict (Ioo t₀ T),
        ENNReal.ofReal ((2 * θ - 1) * κ) ≤ ENNReal.ofReal (-deriv negQ s) := by
      filter_upwards [hae, he_diff, ae_restrict_mem measurableSet_Ioo] with s hderiv hdt hs
      have hpos := hE_pos s (Ioo_subset_Icc_self hs)
      have hhd : HasDerivAt negQ (-((1 - 2 * θ) * E s ^ (1 - 2 * θ - 1) * deriv E s)) s := by
        have h1 : HasDerivAt (fun τ ↦ E τ ^ (1 - 2 * θ))
            (deriv E s * (1 - 2 * θ) * E s ^ (1 - 2 * θ - 1)) s :=
          hdt.hasDerivAt.rpow_const (Or.inl hpos.ne')
        convert h1.neg using 1
        ring
      rw [hhd.deriv, neg_neg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_sub : 1 - 2 * θ - 1 = -(2 * θ) := by ring
      rw [hexp_sub]
      have hprod_pos : 0 < E s ^ (-(2 * θ)) := Real.rpow_pos_of_pos hpos _
      have hmul := mul_le_mul_of_nonneg_left hderiv (mul_nonneg hα.le hprod_pos.le)
      have hcancel : E s ^ (-(2 * θ)) * E s ^ (2 * θ) = 1 := by
        rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
      have hrhs : (2 * θ - 1) * E s ^ (-(2 * θ)) * (-κ * E s ^ (2 * θ)) = -((2 * θ - 1) * κ) := by
        calc (2 * θ - 1) * E s ^ (-(2 * θ)) * (-κ * E s ^ (2 * θ))
            = -((2 * θ - 1) * κ * (E s ^ (-(2 * θ)) * E s ^ (2 * θ))) := by ring
          _ = -((2 * θ - 1) * κ) := by rw [hcancel, mul_one]
      linarith [hmul, hrhs]
    have hlint : ENNReal.ofReal ((2 * θ - 1) * κ * (T - t₀)) ≤
        ENNReal.ofReal (negQ t₀ - negQ T) := by
      calc ENNReal.ofReal ((2 * θ - 1) * κ * (T - t₀))
          = ∫⁻ _ in Ioc t₀ T, ENNReal.ofReal ((2 * θ - 1) * κ) := by
            rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (mul_nonneg hα.le hκ.le)]
        _ = ∫⁻ _ in Ioo t₀ T, ENNReal.ofReal ((2 * θ - 1) * κ) := by
          rw [restrict_Ioo_eq_restrict_Ioc]
        _ ≤ ∫⁻ s in Ioo t₀ T, ENNReal.ofReal (-deriv negQ s) := lintegral_mono_ae hae_Q
        _ = ∫⁻ s in Ioc t₀ T, ENNReal.ofReal (-deriv negQ s) := by rw [restrict_Ioo_eq_restrict_Ioc]
        _ ≤ ENNReal.ofReal (negQ t₀ - negQ T) := hnegQ_int
    have hQ_ge : E t₀ ^ (1 - 2 * θ) + (2 * θ - 1) * κ * (T - t₀) ≤ E T ^ (1 - 2 * θ) := by
      have h1 := (ENNReal.ofReal_le_ofReal_iff
        (sub_nonneg.2 (hnegQ_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT))).1 hlint
      dsimp only [negQ] at h1; linarith
    have hinv_le : (E T ^ (1 - 2 * θ)) ^ (-(1 / (2 * θ - 1))) ≤
        (E t₀ ^ (1 - 2 * θ) + (2 * θ - 1) * κ * (T - t₀)) ^ (-(1 / (2 * θ - 1))) := by
      rw [Real.rpow_neg (Real.rpow_pos_of_pos hET_pos _).le, Real.rpow_neg hbase_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos _)
        (Real.rpow_le_rpow hbase_pos.le hQ_ge (div_nonneg zero_le_one hα.le))
    have hlhs_eq : (E T ^ (1 - 2 * θ)) ^ (-(1 / (2 * θ - 1))) = E T := by
      rw [← Real.rpow_mul hET_pos.le]
      have hexp_eq : (1 - 2 * θ) * -(1 / (2 * θ - 1)) = 1 := by
        have : 1 - 2 * θ = -(2 * θ - 1) := by ring
        rw [this]; field_simp [hα.ne']
      rw [hexp_eq, Real.rpow_one]
    rwa [hlhs_eq] at hinv_le
  refine ⟨hE_bound, ?_⟩
  obtain ⟨hdist_T, hint_T⟩ := htail T hT
  have hprof_nn : 0 ≤ lojasiewiczProfile c θ (max (E T) 0) := by
    rw [lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ.2 (le_max_right _ _)]
    exact mul_nonneg (div_nonneg hc.le h1θ.le) (Real.rpow_nonneg (le_max_right _ _) _)
  have htoReal_le : (∫⁻ s in Ioi T, metricDerivative u s).toReal ≤
      lojasiewiczProfile c θ (max (E T) 0) := by
    rw [← ENNReal.toReal_ofReal hprof_nn]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_T
  calc dist (u T) x_inf
      ≤ lojasiewiczProfile c θ (max (E T) 0) := hdist_T.trans htoReal_le
    _ = c / (1 - θ) * E T ^ (1 - θ) := by
        rw [max_eq_left (hE_nn T hT), lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ.2 (hE_nn T hT)]
    _ ≤ c / (1 - θ) * (((E t₀ ^ (1 - 2 * θ) + (2 * θ - 1) / (2 * c ^ 2) * (T - t₀)) ^
          (-(1 / (2 * θ - 1)))) ^ (1 - θ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hE_nn T hT) hE_bound h1θ.le)
          (div_nonneg hc.le h1θ.le)
    _ = c / (1 - θ) * (E t₀ ^ (1 - 2 * θ) + (2 * θ - 1) / (2 * c ^ 2) * (T - t₀)) ^
          (-((1 - θ) / (2 * θ - 1))) := by
        rw [← Real.rpow_mul hbase_pos.le]
        congr 2; ring

/-- **Łojasiewicz convergence rate trichotomy (iii): finite-time extinction for
`θ ∈ Set.Ico 0 (1 / 2)`.** -/
theorem IsCurveOfMaximalSlope.eq_of_satisfiesLojasiewiczOn_ball_Ico
    {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X}
    {x_star x_inf : X} {t₀ r c_star η c θ : ℝ}
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici t₀))
    (hφ : LowerSemicontinuous φ)
    (hg : ∀ z, φ z ≠ ⊤ → φ z ≠ ⊥ → descendingSlope φ z ≤ g z)
    (hθ : θ ∈ Ico 0 (1 / 2))
    (hloj : SatisfiesLojasiewiczOn φ (Metric.ball x_star r) c_star η c θ)
    (hge : ∀ t ≥ t₀, (c_star : EReal) ≤ φ (u t))
    (hlt₀ : (φ (u t₀)).toReal < c_star + η)
    (hrho : dist (u t₀) x_star +
      lojasiewiczProfile c θ (max ((φ (u t₀)).toReal - c_star) 0) < r)
    (hx_inf : Tendsto u atTop (𝓝 x_inf)) :
    ∀ t ≥ t₀ + 2 * c ^ 2 / (1 - 2 * θ) * ((φ (u t₀)).toReal - c_star) ^ (1 - 2 * θ),
      (φ (u t)).toReal - c_star = 0 ∧ u t = x_inf := by
  have hc : 0 < c := hloj.2.1
  have hβ : 0 < 1 - 2 * θ := by linarith [hθ.2]
  set E : ℝ → ℝ := fun s ↦ (φ (u s)).toReal - c_star
  obtain ⟨htrap, htail, hE_nn, hE_anti⟩ :=
    lojasiewicz_ball_setup hu hφ hg hloj hge hlt₀ hrho hx_inf
  intro T hT_ext
  have hterm_nn : 0 ≤ 2 * c ^ 2 / (1 - 2 * θ) * E t₀ ^ (1 - 2 * θ) :=
    mul_nonneg (div_nonneg (by positivity) hβ.le) (Real.rpow_nonneg (hE_nn t₀ le_rfl) _)
  have hT : t₀ ≤ T := by linarith
  set κ := 1 / (2 * c ^ 2)
  have hκ : 0 < κ := by positivity
  have hET_zero : E T = 0 := by
    by_contra hne
    have hET_pos : 0 < E T := lt_of_le_of_ne (hE_nn T hT) (Ne.symm hne)
    have hE_pos : ∀ s ∈ Icc t₀ T, 0 < E s := fun s hs ↦
      hET_pos.trans_le (hE_anti hs.1 hT hs.2)
    have hlt : t₀ < T := by
      have hpos_term : 0 < 2 * c ^ 2 / (1 - 2 * θ) * E t₀ ^ (1 - 2 * θ) :=
        mul_pos (div_pos (by positivity) hβ) (Real.rpow_pos_of_pos (hE_pos t₀ ⟨le_rfl, hT⟩) _)
      linarith
    have hae := antitone_ae_deriv_le_rpow hlt (hE_anti.mono fun _ hs ↦ hs.1) hE_pos
      fun s hs t ht hst ↦ energy_step_rpow_of_lojasiewicz_ball hu hg hloj htrap hlt₀
        hs.1 hst (hE_pos t ht)
    let R : ℝ → ℝ := fun s ↦ E s ^ (1 - 2 * θ)
    have hR_anti : AntitoneOn R (Icc t₀ T) := fun s hs t ht hst ↦
      Real.rpow_le_rpow (hE_pos t ht).le (hE_anti hs.1 ht.1 hst) hβ.le
    obtain ⟨he_diff, -⟩ := antitoneOn_ae_diff_and_lintegral hlt.le (hE_anti.mono fun _ hs ↦ hs.1)
    obtain ⟨_, hR_int⟩ := antitoneOn_ae_diff_and_lintegral hlt.le hR_anti
    have hae_R : ∀ᵐ s ∂volume.restrict (Ioo t₀ T),
        ENNReal.ofReal ((1 - 2 * θ) * κ) ≤ ENNReal.ofReal (-deriv R s) := by
      filter_upwards [hae, he_diff, ae_restrict_mem measurableSet_Ioo] with s hderiv hdt hs
      have hpos := hE_pos s (Ioo_subset_Icc_self hs)
      have hhd : HasDerivAt R ((1 - 2 * θ) * E s ^ (1 - 2 * θ - 1) * deriv E s) s := by
        have h1 : HasDerivAt R (deriv E s * (1 - 2 * θ) * E s ^ (1 - 2 * θ - 1)) s :=
          hdt.hasDerivAt.rpow_const (Or.inl hpos.ne')
        convert h1 using 1
        ring
      rw [hhd.deriv]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_sub : 1 - 2 * θ - 1 = -(2 * θ) := by ring
      rw [hexp_sub]
      have hprod_pos : 0 < E s ^ (-(2 * θ)) := Real.rpow_pos_of_pos hpos _
      have hmul := mul_le_mul_of_nonneg_left hderiv (mul_nonneg hβ.le hprod_pos.le)
      have hcancel : E s ^ (-(2 * θ)) * E s ^ (2 * θ) = 1 := by
        rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
      have hrhs : (1 - 2 * θ) * E s ^ (-(2 * θ)) * (-κ * E s ^ (2 * θ)) = -((1 - 2 * θ) * κ) := by
        calc (1 - 2 * θ) * E s ^ (-(2 * θ)) * (-κ * E s ^ (2 * θ))
            = -((1 - 2 * θ) * κ * (E s ^ (-(2 * θ)) * E s ^ (2 * θ))) := by ring
          _ = -((1 - 2 * θ) * κ) := by rw [hcancel, mul_one]
      linarith [hmul, hrhs]
    have hlint : ENNReal.ofReal ((1 - 2 * θ) * κ * (T - t₀)) ≤
        ENNReal.ofReal (R t₀ - R T) := by
      calc ENNReal.ofReal ((1 - 2 * θ) * κ * (T - t₀))
          = ∫⁻ _ in Ioc t₀ T, ENNReal.ofReal ((1 - 2 * θ) * κ) := by
            rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (mul_nonneg hβ.le hκ.le)]
        _ = ∫⁻ _ in Ioo t₀ T, ENNReal.ofReal ((1 - 2 * θ) * κ) := by
          rw [restrict_Ioo_eq_restrict_Ioc]
        _ ≤ ∫⁻ s in Ioo t₀ T, ENNReal.ofReal (-deriv R s) := lintegral_mono_ae hae_R
        _ = ∫⁻ s in Ioc t₀ T, ENNReal.ofReal (-deriv R s) := by rw [restrict_Ioo_eq_restrict_Ioc]
        _ ≤ ENNReal.ofReal (R t₀ - R T) := hR_int
    have hR_le : (1 - 2 * θ) * κ * (T - t₀) ≤ E t₀ ^ (1 - 2 * θ) - E T ^ (1 - 2 * θ) :=
      (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hR_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT))).1 hlint
    have hRT_pos : 0 < E T ^ (1 - 2 * θ) := Real.rpow_pos_of_pos hET_pos _
    have hge_E0 : E t₀ ^ (1 - 2 * θ) ≤ (1 - 2 * θ) * κ * (T - t₀) := by
      have hdiff_ge : 2 * c ^ 2 / (1 - 2 * θ) * E t₀ ^ (1 - 2 * θ) ≤ T - t₀ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff_ge (mul_nonneg hβ.le hκ.le)
      have hc2_ne : 2 * c ^ 2 ≠ 0 := by positivity
      have hlhs : (1 - 2 * θ) * κ * (2 * c ^ 2 / (1 - 2 * θ) * E t₀ ^ (1 - 2 * θ)) =
          E t₀ ^ (1 - 2 * θ) := by
        dsimp [κ]
        field_simp [hβ.ne', hc2_ne]
      rwa [hlhs] at hmul
    linarith
  refine ⟨hET_zero, ?_⟩
  obtain ⟨hdist_T, hint_T⟩ := htail T hT
  have hzero_int : ∫⁻ s in Ioi T, metricDerivative u s = 0 := by
    have hET0' : (φ (u T)).toReal - c_star = 0 := hET_zero
    rw [hET0', max_self, lojasiewiczProfile_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
      at hint_T
    exact hint_T
  rw [hzero_int, ENNReal.toReal_zero] at hdist_T
  exact dist_le_zero.1 hdist_T

end RateTrichotomy

/-! ### Non-degenerate positive and negative witnesses separating Łojasiewicz regimes -/

section Witnesses

/-- On any real inner product space `H`, the descending slope of `x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)`
is `ENNReal.ofReal ‖x‖`. -/
theorem descendingSlope_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) :
    descendingSlope (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) x = ENNReal.ofReal ‖x‖ := by
  have hf : HasFDerivAt (fun y : H ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (2⁻¹ : ℝ) using 1
    · ext y; simp [div_eq_mul_inv]
    · ext v; simp [mul_comm]
  rw [hf.descendingSlope_eq, ← ofReal_norm, innerSL_apply_norm]

/-- **Positive quadratic Hilbert witness (`θ = 1 / 2`).** On any nontrivial real inner product
space `H`, `x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)` satisfies `SatisfiesLojasiewiczOn` globally with
exponent `θ = 1 / 2` and sharp constant `c = 1 / Real.sqrt 2` at critical level `0` for every
`η > 0`, and admits an active nonzero point inside `(0, η)`. -/
theorem satisfiesLojasiewiczOn_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {η : ℝ} (hη : 0 < η) :
    SatisfiesLojasiewiczOn (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) univ 0 η
      (1 / Real.sqrt 2) (1 / 2) ∧
      ∃ x : H, (((‖x‖ ^ 2 / 2 : ℝ) : EReal)).toReal ∈ Ioo 0 η := by
  refine ⟨⟨hη, by positivity, ⟨by norm_num, by norm_num⟩, fun x _ _ _ _ ↦ ?_⟩, ?_⟩
  · rw [EReal.toReal_coe, sub_zero, descendingSlope_half_norm_sq,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg ‖x‖), Real.sqrt_sq (norm_nonneg x)]
    ring_nf; exact le_rfl
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    let x := (Real.sqrt η / ‖v‖) • v
    have hx_norm : ‖x‖ = Real.sqrt η := by
      dsimp [x]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg η) hv_pos.le),
        div_mul_cancel₀ _ hv_pos.ne']
    refine ⟨x, ?_⟩
    rw [EReal.toReal_coe, hx_norm, Real.sq_sqrt hη.le]
    exact ⟨half_pos hη, half_lt_self hη⟩

/-- On any nontrivial real inner product space `H`, `x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)` satisfies
`HasLocalMetricKLAt` at `0`. -/
theorem hasLocalMetricKLAt_half_norm_sq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    HasLocalMetricKLAt (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) (0 : H) := by
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, univ, univ_mem, 1,
    lojasiewiczProfile (1 / Real.sqrt 2) (1 / 2), ?_⟩
  have h0 : (((‖(0 : H)‖ ^ 2 / 2 : ℝ) : EReal)).toReal = 0 := by simp
  rw [h0]
  exact (satisfiesLojasiewiczOn_half_norm_sq (H := H) one_pos).1.satisfiesMetricKLOn

/-- **Positive quartic witness (`θ = 3 / 4`).** On `ℝ`, `x ↦ ((x ^ 4 / 4 : ℝ) : EReal)` satisfies
`SatisfiesLojasiewiczOn` globally with exponent `θ = 3 / 4` and constant `4 ^ (-(3 / 4 : ℝ))` at
level `0` for every `η > 0`. -/
theorem satisfiesLojasiewiczOn_quartic_three_quarters {η : ℝ} (hη : 0 < η) :
    SatisfiesLojasiewiczOn (fun x : ℝ ↦ ((x ^ 4 / 4 : ℝ) : EReal)) univ 0 η
      ((4 : ℝ) ^ (-(3 / 4 : ℝ))) (3 / 4) := by
  refine ⟨hη, Real.rpow_pos_of_pos (by norm_num) _, ⟨by norm_num, by norm_num⟩,
    fun x _ _ _ _ ↦ ?_⟩
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4) (x ^ 3) x := by
    convert (hasDerivAt_pow 4 x).div_const 4 using 1; ring
  rw [EReal.toReal_coe, sub_zero, hd.descendingSlope_eq, ← ofReal_norm, Real.norm_eq_abs, abs_pow,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (by norm_num) _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx4 : x ^ 4 = |x| ^ (4 : ℝ) := by
    have h1 : |x| ^ (4 : ℝ) = |x| ^ (4 : ℕ) := Real.rpow_natCast |x| 4
    rw [h1, ← abs_pow, abs_of_nonneg (by positivity)]
  rw [hx4, Real.div_rpow (Real.rpow_nonneg (abs_nonneg x) _) (by norm_num) _,
    ← Real.rpow_mul (abs_nonneg x), show (4 : ℝ) * (3 / 4) = (3 : ℕ) by norm_num,
    Real.rpow_natCast, div_eq_mul_inv, Real.rpow_neg (by norm_num), mul_comm]

/-- **Negative quartic separation witness (`θ = 1 / 2` fails locally).** For every radius `r > 0`,
horizon `η > 0`, and constant `c > 0`, `x : ℝ ↦ ((x ^ 4 / 4 : ℝ) : EReal)` fails
`SatisfiesLojasiewiczOn` with exponent `θ = 1 / 2` on `Metric.ball (0 : ℝ) r` at level `0`. -/
theorem not_satisfiesLojasiewiczOn_quartic_one_half {r η c : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hc : 0 < c) :
    ¬ SatisfiesLojasiewiczOn (fun x : ℝ ↦ ((x ^ 4 / 4 : ℝ) : EReal)) (Metric.ball 0 r)
      0 η c (1 / 2) := by
  intro hloj
  let x := min (r / 2) (min ((η : ℝ) ^ (1 / 4 : ℝ)) (1 / (4 * c)))
  have hx_pos : 0 < x :=
    lt_min (half_pos hr) (lt_min (Real.rpow_pos_of_pos hη _) (by positivity))
  have hx_lt_r : x < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hx_le_η : x ≤ η ^ (1 / 4 : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hx_le_c : x ≤ 1 / (4 * c) := (min_le_right _ _).trans (min_le_right _ _)
  have hx_ball : x ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hx_lt_r
  have hx4_lt : x ^ 4 / 4 < η := by
    have hpow : x ^ 4 ≤ η := by
      have h1 : x ^ (4 : ℝ) ≤ (η ^ (1 / 4 : ℝ)) ^ (4 : ℝ) :=
        Real.rpow_le_rpow hx_pos.le hx_le_η (by norm_num)
      have hx_pow4 : x ^ (4 : ℝ) = x ^ 4 := by norm_num
      rw [← Real.rpow_mul hη.le, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one,
        hx_pow4] at h1
      exact h1
    linarith
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4) (x ^ 3) x := by
    convert (hasDerivAt_pow 4 x).div_const 4 using 1; ring
  have hineq := hloj.2.2.2 x hx_ball (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
    ⟨by rw [EReal.toReal_coe]; positivity, by rwa [EReal.toReal_coe, zero_add]⟩
  rw [EReal.toReal_coe, sub_zero, hd.descendingSlope_eq, ← ofReal_norm, Real.norm_eq_abs,
    abs_of_pos (pow_pos hx_pos 3), ← ENNReal.ofReal_mul hc.le] at hineq
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le (pow_pos hx_pos 3).le)).1 hineq
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
    show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg x), hsqrt4] at hreal
  have hcx : c * x ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hx_le_c hc.le
    have hc_ne : c ≠ 0 := hc.ne'
    have hrhs : c * (1 / (4 * c)) = 1 / 4 := by field_simp [hc_ne]
    rwa [hrhs] at h1
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  nlinarith

/-- **Positive norm witness (`θ = 0`, finite-time extinction regime).** On any nontrivial real
normed space `E`, `x ↦ ((‖x‖ : ℝ) : EReal)` satisfies `SatisfiesLojasiewiczOn` globally with
exponent `θ = 0` and constant `c = 1` at level `0` for every `η > 0`, and admits an active nonzero
point inside `(0, η)`. -/
theorem satisfiesLojasiewiczOn_norm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {η : ℝ} (hη : 0 < η) :
    SatisfiesLojasiewiczOn (fun x : E ↦ ((‖x‖ : ℝ) : EReal)) univ 0 η 1 0 ∧
      ∃ x : E, (((‖x‖ : ℝ) : EReal)).toReal ∈ Ioo 0 η := by
  refine ⟨⟨hη, zero_lt_one, ⟨le_rfl, zero_lt_one⟩, fun x _ _ _ hmem ↦ ?_⟩, ?_⟩
  · rw [EReal.toReal_coe] at hmem ⊢
    have hx_ne : x ≠ 0 := norm_pos_iff.1 (by linarith [hmem.1])
    have hslope_ge : (1 : ℝ≥0∞) ≤ descendingSlope (fun y : E ↦ ((‖y‖ : ℝ) : EReal)) x := by
      have hmap : Tendsto (fun t : ℝ ↦ (1 - t) • x) (𝓝[>] 0) (𝓝[≠] x) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun t : ℝ ↦ (1 - t) • x) :=
            (continuous_const.sub continuous_id).smul continuous_const
          exact (hc.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) heq
          have hsub : t • x = 0 := by
            calc t • x = x - (1 - t) • x := by rw [sub_smul, one_smul, sub_sub_cancel]
              _ = 0 := sub_eq_zero.2 heq.symm
          exact (smul_ne_zero ht.ne' hx_ne) hsub
      refine le_descendingSlope_of_tendsto hmap (tendsto_const_nhds (x := (1 : ℝ≥0∞))) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      have hnum : ((((‖x‖ : ℝ) : EReal) - ((‖(1 - t) • x‖ : ℝ) : EReal))).toENNReal =
          ENNReal.ofReal (t * ‖x‖) := by
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal, norm_smul, Real.norm_of_nonneg h1t]
        congr 1; ring
      have hden : edist x ((1 - t) • x) = ENNReal.ofReal (t * ‖x‖) := by
        have hdiff : x - (1 - t) • x = t • x := by rw [sub_smul, one_smul, sub_sub_cancel]
        rw [edist_dist, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht.1.le]
      have hpos : 0 < t * ‖x‖ := mul_pos ht.1 (norm_pos_iff.2 hx_ne)
      rw [hnum, hden, ENNReal.div_self (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top]
    simpa using hslope_ge
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    let x := ((η / 2) / ‖v‖) • v
    refine ⟨x, ?_⟩
    rw [EReal.toReal_coe]
    have hx_norm : ‖x‖ = η / 2 := by
      dsimp [x]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (half_pos hη).le hv_pos.le),
        div_mul_cancel₀ _ hv_pos.ne']
    rw [hx_norm]
    exact ⟨half_pos hη, half_lt_self hη⟩

/-- **Negative desingularizing witness.** The decreasing linear map `r ↦ -r` fails
`IsDesingularizingOn η` for every `η : ℝ`. -/
theorem not_isDesingularizingOn_neg_id (η : ℝ) :
    ¬ IsDesingularizingOn η (fun r : ℝ ↦ -r) := by
  intro h
  have hmid : η / 2 ∈ Ioo 0 η := ⟨half_pos h.eta_pos, half_lt_self h.eta_pos⟩
  have hpos := h.deriv_pos hmid
  have hd : deriv (fun r : ℝ ↦ -r) (η / 2) = -1 := (hasDerivAt_id (η / 2)).neg.deriv
  linarith

/-- **Negative metric-$\mathrm{KL}$ witness on nontrivial carriers.** A constant finite energy
`fun _ ↦ (c : EReal)` on a nontrivial metric space `X` fails `SatisfiesMetricKLOn` at every
strictly lower level `c_star < c` with `c < c_star + η`. -/
theorem not_satisfiesMetricKLOn_const_of_nontrivial {X : Type*} [MetricSpace X] [Nontrivial X]
    {c c_star η : ℝ} {ψ : ℝ → ℝ} (hgt : c_star < c) (hlt : c < c_star + η) :
    ¬ SatisfiesMetricKLOn (fun _ : X ↦ (c : EReal)) univ c_star η ψ := by
  intro hkl
  obtain ⟨x, -⟩ := exists_ne (Classical.arbitrary X)
  have h1 := hkl.2 x (mem_univ x) (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
    ⟨by simpa using hgt, by simpa using hlt⟩
  rw [descendingSlope_const, mul_zero] at h1
  exact not_le_of_gt zero_lt_one h1

/-- **Negative local metric-$\mathrm{KL}$ witness.** On `ℝ`, the staircase energy
`x ↦ if x = 0 then 0 else ((Nat.floor (1 / |x|) + 1)⁻¹ : EReal)` vanishes continuously at `0` yet
fails `HasLocalMetricKLAt` at `0` because its descending slope vanishes on every open step
`(1 / (k + 1), 1 / k)`. -/
theorem not_hasLocalMetricKLAt_const_of_not_isolated :
    ¬ HasLocalMetricKLAt
      (fun x : ℝ ↦
        if x = 0 then (0 : EReal) else (((((Nat.floor (1 / |x|) : ℝ) + 1)⁻¹ : ℝ) : EReal)))
      (0 : ℝ) := by
  set φ : ℝ → EReal := fun y ↦
    if y = 0 then 0 else (((((Nat.floor (1 / |y|) : ℝ) + 1)⁻¹ : ℝ) : EReal))
  intro hkl
  obtain ⟨-, -, U, hU_nhds, η, ψ, hU_kl⟩ := hkl
  have h0 : (φ 0).toReal = 0 := by simp [φ]
  rw [h0] at hU_kl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hU_nhds
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (2 / r) (1 / η))
  let k : ℕ := N + 1
  have hk_cast : (k : ℝ) = (N : ℝ) + 1 := by simp [k]
  have hk_pos : (0 : ℝ) < k := by positivity
  let x : ℝ := 1 / ((k : ℝ) + 1 / 2)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hinv_x : 1 / |x| = (k : ℝ) + 1 / 2 := by
    rw [abs_of_pos hx_pos]; dsimp [x]; field_simp
  have hx_lt_r : x < r := by
    have hNr : 2 / r < (k : ℝ) + 1 / 2 :=
      (le_max_left (2 / r) (1 / η)).trans_lt (by linarith [hN_gt, hk_cast])
    have h1 : 1 / ((k : ℝ) + 1 / 2) < r / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have h2 := (div_lt_iff₀ hr_pos).1 hNr
      linarith
    exact h1.trans (half_lt_self hr_pos)
  have hx_U : x ∈ U :=
    hr_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hx_lt_r)
  have hφx : φ x = (((((k : ℝ) + 1)⁻¹ : ℝ) : EReal)) := by
    dsimp [φ]
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hx_ne, hinv_x]
    have hfl : Nat.floor ((k : ℝ) + 1 / 2) = k := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨by linarith, by linarith⟩
    rw [hfl]
  have hφx_lt_η : ((k : ℝ) + 1)⁻¹ < η := by
    have hNη : 1 / η < (k : ℝ) + 1 :=
      (le_max_right (2 / r) (1 / η)).trans_lt (by linarith [hN_gt, hk_cast])
    rw [one_div] at hNη
    exact (inv_lt_comm₀ hU_kl.1.eta_pos (by positivity)).1 hNη
  have hloc_const : φ =ᶠ[𝓝 x] fun _ ↦ (((((k : ℝ) + 1)⁻¹ : ℝ) : EReal)) := by
    have hmem_oo : x ∈ Ioo (1 / ((k : ℝ) + 1)) (1 / (k : ℝ)) := by
      dsimp [x]
      exact ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith),
        one_div_lt_one_div_of_lt hk_pos (by linarith)⟩
    filter_upwards [Ioo_mem_nhds hmem_oo.1 hmem_oo.2] with y hy
    have hy_pos : 0 < y := (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).trans hy.1
    have hinv_oo : 1 / |y| ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := by
      rw [abs_of_pos hy_pos]
      exact ⟨by simpa using one_div_lt_one_div_of_lt hy_pos hy.2,
        by simpa using one_div_lt_one_div_of_lt (by positivity) hy.1⟩
    have hfl : Nat.floor (1 / |y|) = k := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨hinv_oo.1.le, hinv_oo.2⟩
    dsimp [φ]
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hy_pos.ne', hfl]
  have hloc_min : IsLocalMin φ x := hloc_const.mono fun _ hy ↦ by rw [hy, hφx]
  have hslope0 : descendingSlope φ x = 0 := hloc_min.descendingSlope_eq_zero
  have hineq := hU_kl.2 x hx_U (by rw [hφx]; exact EReal.coe_ne_top _)
    (by rw [hφx]; exact EReal.coe_ne_bot _)
    ⟨by rw [hφx, EReal.toReal_coe]; positivity,
      by rw [hφx, EReal.toReal_coe, zero_add]; exact hφx_lt_η⟩
  rw [hslope0, mul_zero] at hineq
  exact not_le_of_gt zero_lt_one hineq

end Witnesses

end TauCeti

end

end
