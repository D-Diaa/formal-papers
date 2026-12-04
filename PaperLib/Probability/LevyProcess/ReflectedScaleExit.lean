module

public import PaperLib.Probability.LevyProcess.ScaleFunctionExistence

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Unconditional Reflected Exit Formulas, Scale-Function Renewal, and Expected Exit Times

This module completes the unconditional fluctuation-theory API for reflected spectrally one-sided
Lévy processes on top of `ScaleFunctionExistence.lean` and `TwoSidedExit.lean`:

1. **Unconditional Pistorius reflected exit Laplace transforms**: combining
   `hasTwoSidedExitFormulas_canonicalScaleFunction` / `hasTwoSidedExitFormulas_of_isScaleFunction`
   with `pistorius_inventory_exit_laplace` and `pistorius_storage_exit_laplace` for both
   `canonicalScaleFunction` (`r > 0`) and arbitrary `IsScaleFunction ψ r W` (`r ≥ 0`).
2. **Scale-function renewal equation**: for any $0$-scale function $W_0$ and $r > 0$,
   $$W^{(r)}(x) = W_0(x) + r \int_0^x W_0(y)\, W^{(r)}(x - y)\, \mathrm{d}y
     = W_0(x) + r \int_0^x W^{(r)}(y)\, W_0(x - y)\, \mathrm{d}y \qquad (x \ge 0),$$
   proved via Tonelli's theorem for Laplace transforms and Lerch uniqueness.
3. **Automatic $r \downarrow 0$ convergence and regularity of $W_0$**: uniform convergence
   $W^{(r)} \to W_0$ on compact intervals $[0, M]$ as $r \downarrow 0$, monotonicity, strict
   positivity on $(0, \infty)$, log-concavity, right-differentiability of $W_0$, and convergence
   of both $\bar{W}^{(r)}(x) \to \bar{W}_0(x)$ and right derivatives
   $W^{(r)\prime}_+(u) \to W_0'(u+)$ via an elementary renewal-equation squeeze.
4. **Unconditional expected reflected exit times**: finite almost sure overflow, integrability,
   and exact expectation formulas for both inventory and storage reflections as $r \downarrow 0$.
5. **Sharp boundary counterexample**: deterministic unit positive drift $L(t) = t$ (zero inflow
   $X \equiv 0$, $Y(t) = -t$) showing that $W_0(y) = \mathbf{1}_{[0,\infty)}(y)$ has $W_0'(u+) = 0$
   and infinite storage overflow time $\tau^{\mathrm{stor}}(u) = \infty$.

## Main declarations

- `ProbabilityTheory.ae_firstUpCrossing_skorokhodReflect_zero_eq_zero`: almost sure instantaneous
  upcrossing of level `0` for the reflected spectrally negative process starting at `0`.
- `ProbabilityTheory.pistorius_inventory_exit_laplace_canonical`,
  `ProbabilityTheory.pistorius_inventory_exit_laplace_of_isScaleFunction`,
  `ProbabilityTheory.pistorius_storage_exit_laplace_canonical`,
  `ProbabilityTheory.pistorius_storage_exit_laplace_of_isScaleFunction`: unconditional Pistorius
  reflected exit Laplace transforms.
- `ProbabilityTheory.scaleFunction_renewal_eq`, `ProbabilityTheory.scaleFunction_renewal_eq_comm`:
  Volterra renewal equation connecting `canonicalScaleFunction P L ψ r` (`r > 0`) and any
  $0$-scale function $W_0$.
- `ProbabilityTheory.le_canonicalScaleFunction_of_isScaleFunction_zero`,
  `ProbabilityTheory.tendsto_canonicalScaleFunction_nhdsGT`,
  `ProbabilityTheory.monotoneOn_of_isScaleFunction_zero`,
  `ProbabilityTheory.pos_of_pos_of_isScaleFunction_zero`,
  `ProbabilityTheory.logConcaveOn_of_isScaleFunction_zero`,
  `ProbabilityTheory.hasDerivWithinAt_rightDeriv_of_isScaleFunction_zero`,
  `ProbabilityTheory.tendsto_scaleFunctionBar_canonicalScaleFunction_nhdsGT`,
  `ProbabilityTheory.tendsto_rightDeriv_canonicalScaleFunction_nhdsGT`: automatic $r \downarrow 0$
  convergence and regularity of $0$-scale functions.
- `ProbabilityTheory.expected_inventory_exit_time_of_isScaleFunction_zero`,
  `ProbabilityTheory.expected_storage_exit_time_of_isScaleFunction_zero`: unconditional expected
  reflected exit times for inventory and storage models.
- `ProbabilityTheory.isScaleFunction_zero_unitDrift`,
  `ProbabilityTheory.rightDeriv_unitDrift_zero_eq_zero`,
  `ProbabilityTheory.firstUpCrossing_skorokhodReflect_neg_id_eq_top`,
  `ProbabilityTheory.storage_exit_time_zero_inflow_eq_top`: sharp boundary counterexample for
  $W_0'(u+) = 0$.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Section 1: Unconditional Pistorius Reflected Exit Laplace Transforms -/

section PistoriusUnconditional

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-- Almost sure instantaneous upcrossing of level `0` for the Skorokhod-reflected spectrally
negative process starting at `0` whenever `ψ(w) → +∞` as `w → +∞`. -/
theorem ae_firstUpCrossing_skorokhodReflect_zero_eq_zero (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) :
    ∀ᵐ ω ∂P, firstUpCrossing (skorokhodReflect 0 (L · ω)) 0 = 0 := by
  have hP := h.isProbabilityMeasure
  let τ (ω : Ω) : ℝ≥0∞ := firstUpCrossing (skorokhodReflect 0 (L · ω)) 0
  have hτ_m : Measurable τ := h.isLevyProcess.measurable_firstUpCrossing_skorokhodReflect 0 0
  let Φ : ℝ := laplaceRightInverse ψ 1
  have hΦ_pos : 0 < Φ :=
    laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop zero_lt_one
  have hψΦ : ψ Φ = 1 :=
    psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop zero_le_one
  have hτ_int : Integrable (fun ω ↦ ((ENNReal.expNeg (ENNReal.ofReal 1 * τ ω) : ℝ≥0) : ℝ)) P :=
    Integrable.of_bound
      (NNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp (measurable_const.mul hτ_m))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast ENNReal.expNeg_le_one _)
  have hge_exp (a : ℝ) (ha : 0 < a) :
      Real.exp (-Φ * a) ≤
        ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal 1 * τ ω) : ℝ≥0) : ℝ) ∂P := by
    have hTa_m : Measurable (fun ω ↦ firstUpCrossing (L · ω) a) :=
      h.isLevyProcess.measurable_firstUpCrossing a
    have hTa_int : Integrable
        (fun ω ↦ ((ENNReal.expNeg (ENNReal.ofReal 1 * firstUpCrossing (L · ω) a) : ℝ≥0) : ℝ)) P :=
      Integrable.of_bound
        (NNReal.continuous_coe.measurable.comp
          (ENNReal.measurable_expNeg.comp (measurable_const.mul hTa_m))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact_mod_cast ENNReal.expNeg_le_one _)
    rw [← h.integral_exp_neg_firstUpCrossing_eq zero_lt_one hΦ_pos hψΦ ha]
    refine integral_mono hTa_int hτ_int fun ω ↦ ?_
    have hle_path : ∀ t ≥ (0 : ℝ), L t ω ≤ skorokhodReflect 0 (L · ω) t := fun t _ ↦ by
      rw [skorokhodReflect_apply, zero_add]
      exact le_add_of_nonneg_right (le_max_left 0 _)
    have hτ_le : τ ω ≤ firstUpCrossing (L · ω) a :=
      (firstUpCrossing_anti_path hle_path 0).trans (firstUpCrossing_mono_level (L · ω) ha.le)
    exact NNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg (mul_le_mul_right hτ_le _))
  have hge_one : 1 ≤ ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal 1 * τ ω) : ℝ≥0) : ℝ) ∂P := by
    have hlim : Tendsto (fun a : ℝ ↦ Real.exp (-Φ * a)) (𝓝[>] 0) (𝓝 1) := by
      have hid : Tendsto (fun a : ℝ ↦ -Φ * a) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).const_mul (-Φ)
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hid
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hge_exp)
  have hsub_nn : 0 ≤ᵐ[P] fun ω ↦
      (1 : ℝ) - ((ENNReal.expNeg (ENNReal.ofReal 1 * τ ω) : ℝ≥0) : ℝ) :=
    ae_of_all _ fun ω ↦ sub_nonneg.mpr (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
  have hsub_int : Integrable
      (fun ω ↦ (1 : ℝ) - ((ENNReal.expNeg (ENNReal.ofReal 1 * τ ω) : ℝ≥0) : ℝ)) P :=
    (integrable_const (1 : ℝ)).sub hτ_int
  have hsub_zero : ∫ ω, ((1 : ℝ) -
      ((ENNReal.expNeg (ENNReal.ofReal 1 * τ ω) : ℝ≥0) : ℝ)) ∂P = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hsub_nn)
    rw [integral_sub (integrable_const (1 : ℝ)) hτ_int, integral_const, probReal_univ, one_smul]
    linarith
  have hae_one : ∀ᵐ ω ∂P,
      (1 : ℝ) - ((ENNReal.expNeg (ENNReal.ofReal 1 * τ ω) : ℝ≥0) : ℝ) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsub_nn hsub_int).mp hsub_zero
  filter_upwards [hae_one] with ω hω
  have hexp : ((ENNReal.expNeg (τ ω) : ℝ≥0) : ℝ) = 1 := by
    simpa [ENNReal.ofReal_one, one_mul] using (sub_eq_zero.mp hω).symm
  change τ ω = 0
  cases hτ : τ ω with
  | top =>
    rw [hτ, ENNReal.expNeg_top, NNReal.coe_zero] at hexp
    exact absurd hexp zero_ne_one
  | coe t =>
    rw [hτ, ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _), Real.exp_eq_one_iff,
      neg_eq_zero] at hexp
    exact ENNReal.coe_eq_zero.mpr (NNReal.coe_eq_zero.mp hexp)

/-- Unconditional inventory reflected exit Laplace transform for `canonicalScaleFunction` (`r > 0`)
and any $0 \le z \le u$:
$\mathbb{E}[e^{-r \tau^{\mathrm{inv}}(u)}] = K^{(r)}(z) / K^{(r)}(u)$. -/
theorem pistorius_inventory_exit_laplace_canonical (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r z u : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (hzu : z ≤ u) :
    ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (skorokhodReflect z (L · ω)) u) : ℝ≥0) : ℝ) ∂P =
      scaleFunctionK r (canonicalScaleFunction P L ψ r) z /
        scaleFunctionK r (canonicalScaleFunction P L ψ r) u := by
  have hP := h.isProbabilityMeasure
  rcases eq_or_lt_of_le (hz.trans hzu) with rfl | hu
  · have hz0 : z = 0 := le_antisymm hzu hz
    subst hz0
    have hae : ∀ᵐ ω ∂P, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (skorokhodReflect 0 (L · ω)) 0) : ℝ≥0) : ℝ) = 1 := by
      filter_upwards [ae_firstUpCrossing_skorokhodReflect_zero_eq_zero h htop] with ω hω
      rw [hω]
      simp
    rw [integral_congr_ae hae]
    simp [scaleFunctionK_zero]
  · exact pistorius_inventory_exit_laplace h.isLevyProcess
      (hasTwoSidedExitFormulas_canonicalScaleFunction h htop hr) hr hz hzu hu

/-- Unconditional storage reflected exit Laplace transform for `canonicalScaleFunction` (`r > 0`):
$\mathbb{E}[e^{-r \tau^{\mathrm{stor}}(u)}]
= K^{(r)}(u - z) - r W^{(r)}(u - z) W^{(r)}(u) / W^{(r)\prime}_+(u)$. -/
theorem pistorius_storage_exit_laplace_canonical (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r z u : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (hzu : z ≤ u)
    (hu : 0 < u) :
    ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (skorokhodReflect z (fun t ↦ -L t ω)) u) : ℝ≥0) : ℝ) ∂P =
      scaleFunctionK r (canonicalScaleFunction P L ψ r) (u - z) -
        r * canonicalScaleFunction P L ψ r (u - z) * canonicalScaleFunction P L ψ r u /
          rightDeriv (canonicalScaleFunction P L ψ r) u :=
  pistorius_storage_exit_laplace h.isLevyProcess
    (hasTwoSidedExitFormulas_canonicalScaleFunction h htop hr) hr hz hzu hu

end PistoriusUnconditional

/-! ### Section 2: Scale-Function Renewal Equation (`r > 0`) -/

section RenewalEquation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

private lemma measurable_of_continuousOn_Ici_of_eq_zero {f : ℝ → ℝ}
    (hf_zero : ∀ x < 0, f x = 0) (hf_cont : ContinuousOn f (Ici 0)) :
    Measurable f := by
  have hEq : f = (Ici (0 : ℝ)).indicator (fun x ↦ f (max x 0)) := by
    ext x
    by_cases hx : (0 : ℝ) ≤ x
    · simp [Set.indicator_of_mem (mem_Ici.mpr hx), max_eq_left hx]
    · simp [Set.indicator_of_notMem (mt mem_Ici.mp hx), hf_zero x (not_le.mp hx)]
  rw [hEq]
  exact (hf_cont.comp_continuous (continuous_id.max continuous_const)
    (fun x ↦ le_max_right x 0)).measurable.indicator measurableSet_Ici

private lemma intervalIntegrable_mul_comp_sub {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbx : b ≤ x) :
    IntervalIntegrable (fun y ↦ f y * g (x - y)) volume a b := by
  refine ((hf.mono ?_).mul
    (hg.comp (continuous_const.sub continuous_id).continuousOn ?_)).intervalIntegrable
  · intro y hy; rw [uIcc_of_le hab] at hy; exact ha.trans hy.1
  · intro y hy; rw [uIcc_of_le hab] at hy; exact sub_nonneg.mpr (hy.2.trans hbx)

private lemma continuousOn_conv_Ici {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, f y * g (x - y)) (Ici 0) := by
  intro x₀ hx₀
  set M : ℝ := x₀ + 1
  have hM_pos : 0 < M := by linarith [mem_Ici.mp hx₀]
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (fun _ hy ↦ hy.1) : ContinuousOn f (Icc 0 M))
  obtain ⟨Bg, hBg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono (fun _ hy ↦ hy.1) : ContinuousOn g (Icc 0 M))
  set B : ℝ := max (max Bf Bg) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfb : ∀ y ∈ Icc 0 M, ‖f y‖ ≤ B := fun y hy ↦
    (hBf y hy).trans ((le_max_left Bf Bg).trans (le_max_left _ _))
  have hgb : ∀ y ∈ Icc 0 M, ‖g y‖ ≤ B := fun y hy ↦
    (hBg y hy).trans ((le_max_right Bf Bg).trans (le_max_left _ _))
  have huc : UniformContinuousOn g (Icc 0 M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hg.mono fun _ hy ↦ hy.1)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp huc
    (ε / (2 * (M + 1) * B)) (by positivity)
  set δ : ℝ := min (min δ₁ 1) (ε / (2 * B * B))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ zero_lt_one) (by positivity)
  have hdiff : ∀ ⦃a b : ℝ⦄, a ∈ Icc 0 M → b ∈ Icc 0 M → a ≤ b → b - a < δ →
      ‖(∫ y in (0 : ℝ)..b, f y * g (b - y)) - ∫ y in (0 : ℝ)..a, f y * g (a - y)‖ < ε := by
    intro a b ha hb hab hba
    have hi_ab := intervalIntegrable_mul_comp_sub hf hg ha.1 hab le_rfl
    have hi_0a_b := intervalIntegrable_mul_comp_sub hf hg le_rfl ha.1 hab
    have hi_0a_a := intervalIntegrable_mul_comp_sub hf hg le_rfl ha.1 le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_0a_b hi_ab,
      add_sub_right_comm, ← intervalIntegral.integral_sub hi_0a_b hi_0a_a]
    have hnorm1 : ‖∫ y in (0 : ℝ)..a, (f y * g (b - y) - f y * g (a - y))‖ ≤
        (ε / (2 * (M + 1))) * |a - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le ha.1] at hy
      have hyM : y ∈ Icc 0 M := ⟨hy.1.le, hy.2.trans ha.2⟩
      have hbyM : b - y ∈ Icc 0 M := ⟨by linarith [hy.2], by linarith [hb.2, hy.1]⟩
      have hayM : a - y ∈ Icc 0 M := ⟨by linarith [hy.2], by linarith [ha.2, hy.1]⟩
      have hdist : dist (b - y) (a - y) < δ₁ := by
        rw [Real.dist_eq, show (b - y) - (a - y) = b - a by ring,
          abs_of_nonneg (sub_nonneg.mpr hab)]
        exact hba.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hg_diff : ‖g (b - y) - g (a - y)‖ ≤ ε / (2 * (M + 1) * B) := by
        rw [← dist_eq_norm]; exact (hδ₁_spec _ hbyM _ hayM hdist).le
      calc ‖f y * g (b - y) - f y * g (a - y)‖
          = ‖f y‖ * ‖g (b - y) - g (a - y)‖ := by rw [← mul_sub, norm_mul]
        _ ≤ B * (ε / (2 * (M + 1) * B)) :=
            mul_le_mul (hfb y hyM) hg_diff (norm_nonneg _) hB_pos.le
        _ = ε / (2 * (M + 1)) := by field_simp [hB_pos.ne']
    have hnorm2 : ‖∫ y in a..b, f y * g (b - y)‖ ≤ (B * B) * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le hab] at hy
      have hyM : y ∈ Icc 0 M := ⟨ha.1.trans hy.1.le, hy.2.trans hb.2⟩
      have hbyM : b - y ∈ Icc 0 M := ⟨by linarith [hy.2], by linarith [hb.2, ha.1, hy.1]⟩
      rw [norm_mul]
      exact mul_le_mul (hfb y hyM) (hgb _ hbyM) (norm_nonneg _) hB_pos.le
    have h1_lt : (ε / (2 * (M + 1))) * |a - 0| < ε / 2 := by
      rw [sub_zero, abs_of_nonneg ha.1]
      have ha_lt : a < M + 1 := lt_of_le_of_lt ha.2 (lt_add_one M)
      calc (ε / (2 * (M + 1))) * a < (ε / (2 * (M + 1))) * (M + 1) :=
            mul_lt_mul_of_pos_left ha_lt (by positivity)
        _ = ε / 2 := by field_simp [(by linarith : M + 1 ≠ 0)]
    have h2_lt : (B * B) * |b - a| < ε / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      calc (B * B) * (b - a) < (B * B) * (ε / (2 * B * B)) :=
            mul_lt_mul_of_pos_left (hba.trans_le (min_le_right _ _)) (by positivity)
        _ = ε / 2 := by field_simp [hB_pos.ne']
    exact (norm_add_le _ _).trans_lt (by linarith)
  refine ⟨δ, hδ_pos, fun x hx hxd ↦ ?_⟩
  rw [Real.dist_eq] at hxd ⊢
  have hxM : x ∈ Icc 0 M := ⟨hx, by
    have h1 : x - x₀ < 1 := (abs_lt.mp (hxd.trans_le
      ((min_le_left _ _).trans (min_le_right _ _)))).2
    linarith⟩
  have hx₀M : x₀ ∈ Icc 0 M := ⟨hx₀, by linarith⟩
  rcases le_total x₀ x with hle | hle
  · rw [← Real.norm_eq_abs]
    exact hdiff hx₀M hxM hle (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hxd)
  · rw [abs_sub_comm, ← Real.norm_eq_abs]
    exact hdiff hxM hx₀M hle (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxd)

private lemma laplace_conv_eq {f g : ℝ → ℝ} (hf_zero : ∀ x < 0, f x = 0)
    (hg_zero : ∀ x < 0, g x = 0) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0)) {w : ℝ}
    (hf_int : IntegrableOn (fun y ↦ Real.exp (-w * y) * f y) (Ioi 0) volume)
    (hg_int : IntegrableOn (fun y ↦ Real.exp (-w * y) * g y) (Ioi 0) volume) :
    let C : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, f y * g (x - y)
    IntegrableOn (fun x ↦ Real.exp (-w * x) * C x) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * C x =
        (∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * f y) *
          (∫ z in Ioi (0 : ℝ), Real.exp (-w * z) * g z) := by
  intro C
  have hf_m : Measurable f := measurable_of_continuousOn_Ici_of_eq_zero hf_zero hf_cont
  have hg_m : Measurable g := measurable_of_continuousOn_Ici_of_eq_zero hg_zero hg_cont
  let H (x y : ℝ) : ℝ≥0∞ :=
    if y < x then ENNReal.ofReal (Real.exp (-w * x) * (f y * g (x - y))) else 0
  have hH_m : Measurable (Function.uncurry H) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (ENNReal.measurable_ofReal.comp
        ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.exp (-w * p.1)).mul
          ((hf_m.comp measurable_snd).mul (hg_m.comp (measurable_fst.sub measurable_snd)))))
      measurable_const
  have hlhs_x (x : ℝ) (hx : 0 < x) :
      ∫⁻ y in Ioi (0 : ℝ), H x y = ENNReal.ofReal (Real.exp (-w * x) * C x) := by
    have hind : (fun y ↦ H x y) = (Iio x).indicator
        (fun y ↦ ENNReal.ofReal (Real.exp (-w * x) * (f y * g (x - y)))) := by
      ext y; by_cases hy : y < x <;> simp [H, hy]
    have hIoo : Iio x ∩ Ioi (0 : ℝ) = Ioo 0 x := by ext y; simp [and_comm]
    have hi_Ioc : IntegrableOn (fun y ↦ Real.exp (-w * x) * (f y * g (x - y)))
        (Ioc 0 x) volume :=
      (intervalIntegrable_mul_comp_sub hf_cont hg_cont le_rfl hx.le le_rfl).1.const_mul _
    rw [hind, setLIntegral_indicator measurableSet_Iio, hIoo,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hi_Ioc
        (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hf_nn y) (hg_nn _))),
      integral_const_mul, ← intervalIntegral.integral_of_le hx.le]
  have hIf : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-w * y) * f y) =
      ENNReal.ofReal (∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * f y) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_nonneg _) (hf_nn y))).symm
  have hIg : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-w * z) * g z) =
      ENNReal.ofReal (∫ z in Ioi (0 : ℝ), Real.exp (-w * z) * g z) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_of_all _ fun z ↦ mul_nonneg (Real.exp_nonneg _) (hg_nn z))).symm
  have hrhs_y (y : ℝ) (hy : 0 < y) :
      ∫⁻ x in Ioi (0 : ℝ), H x y = ENNReal.ofReal (Real.exp (-w * y) * f y) *
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-w * z) * g z) := by
    have hind : (fun x ↦ H x y) = (Ioi y).indicator
        (fun x ↦ ENNReal.ofReal (Real.exp (-w * x) * (f y * g (x - y)))) := by
      ext x; by_cases hx : y < x <;> simp [H, hx]
    have hIoi : Ioi y ∩ Ioi (0 : ℝ) = Ioi y := inter_eq_left.mpr fun _ hx ↦ hy.trans hx
    rw [hind, setLIntegral_indicator measurableSet_Ioi, hIoi,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self _ y,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : 0 < z
    · have hyz : y < y + z := lt_add_of_pos_right y hz
      simp only [Set.indicator_apply, mem_Ioi, hyz, hz, ↓reduceIte, add_sub_cancel_left]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (hf_nn y))]
      congr 1
      rw [show -w * (y + z) = -w * y + -w * z by ring, Real.exp_add]; ring
    · have hyz : ¬ y < y + z := by linarith
      simp [hyz, hz]
  have hlin_eq : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-w * x) * C x) =
      ENNReal.ofReal ((∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * f y) *
        (∫ z in Ioi (0 : ℝ), Real.exp (-w * z) * g z)) := by
    rw [← setLIntegral_congr_fun measurableSet_Ioi hlhs_x,
      lintegral_lintegral_swap hH_m.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ioi hrhs_y,
      lintegral_mul_const' _ _ (hIg ▸ ENNReal.ofReal_ne_top), hIf, hIg,
      ← ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_nonneg _) (hf_nn _))]
  have hC_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-w * x) * C x := fun x hx ↦
    mul_nonneg (Real.exp_nonneg _)
      (intervalIntegral.integral_nonneg hx.out.le fun y _ ↦ mul_nonneg (hf_nn y) (hg_nn _))
  have hC_meas : AEStronglyMeasurable (fun x ↦ Real.exp (-w * x) * C x)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_conv_Ici hf_cont hg_cont).mono Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioi
  have hC_int : IntegrableOn (fun x ↦ Real.exp (-w * x) * C x) (Ioi 0) volume := by
    refine ⟨hC_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hC_nn x hx), hlin_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hC_int, (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi hC_nn)
    (mul_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_nonneg _) (hf_nn _))
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_nonneg _) (hg_nn _)))).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hC_int (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hC_nn x hx), hlin_eq]

/-- **Scale-function renewal equation** (`r > 0`): for any $0$-scale function $W_0$ and $x \ge 0$,
$$W^{(r)}(x) = W_0(x) + r \int_0^x W_0(y)\, W^{(r)}(x - y)\, \mathrm{d}y.$$ -/
theorem scaleFunction_renewal_eq (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀)
    {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    canonicalScaleFunction P L ψ r x =
      W₀ x + r * ∫ y in (0 : ℝ)..x, W₀ y * canonicalScaleFunction P L ψ r (x - y) := by
  set W := canonicalScaleFunction P L ψ r
  have hWr : IsScaleFunction ψ r W := isScaleFunction_canonicalScaleFunction h htop hr
  let C (t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, W₀ y * W (t - y)
  let R (t : ℝ) : ℝ := W₀ t + r * C t
  have hR_cont : ContinuousOn R (Ici 0) :=
    hW0.continuousOn.add
      (continuousOn_const.mul (continuousOn_conv_Ici hW0.continuousOn hWr.continuousOn))
  have hΦ_lt : laplaceRightInverse ψ 0 < laplaceRightInverse ψ r :=
    laplaceRightInverse_strictMono h.continuousOn_psi h.psi_zero htop le_rfl hr.le hr
  have hlap_R : ∀ w > laplaceRightInverse ψ r,
      IntegrableOn (fun t ↦ Real.exp (-w * t) * R t) (Ioi 0) volume ∧
        ∫ t in Ioi (0 : ℝ), Real.exp (-w * t) * R t = (ψ w - r)⁻¹ := by
    intro w hw
    have hw0 : laplaceRightInverse ψ 0 < w := hΦ_lt.trans hw
    have hψ_gt : r < ψ w := psi_gt_of_gt_laplaceRightInverse h.psi_zero htop hr.le hw
    have hconv := laplace_conv_eq (fun _ ht ↦ hW0.eq_zero_of_neg ht)
      (fun _ ht ↦ hWr.eq_zero_of_neg ht) hW0.nonneg hWr.nonneg hW0.continuousOn hWr.continuousOn
      (hW0.integrableOn_exp_mul hw0) (hWr.integrableOn_exp_mul hw)
    have hsplit : (fun t ↦ Real.exp (-w * t) * R t) =
        fun t ↦ Real.exp (-w * t) * W₀ t + r * (Real.exp (-w * t) * C t) := by
      ext t; dsimp only [R]; ring
    have hint_R : IntegrableOn (fun t ↦ Real.exp (-w * t) * R t) (Ioi 0) volume := by
      rw [hsplit]
      exact (hW0.integrableOn_exp_mul hw0).add (hconv.1.const_mul r)
    refine ⟨hint_R, ?_⟩
    rw [hsplit, integral_add (hW0.integrableOn_exp_mul hw0) (hconv.1.const_mul r),
      integral_const_mul, hconv.2, hW0.integral_exp_mul hw0, hWr.integral_exp_mul hw, sub_zero]
    have hψ_ne : ψ w ≠ 0 := (hr.trans hψ_gt).ne'
    have hψr_ne : ψ w - r ≠ 0 := (sub_pos.mpr hψ_gt).ne'
    field_simp [hψ_ne, hψr_ne]
    ring
  set s₀ : ℝ := laplaceRightInverse ψ r + 1
  have hs₀ : laplaceRightInverse ψ r < s₀ := lt_add_one _
  have hneg : ∀ (f : ℝ → ℝ) (s : ℝ),
      (fun t : ℝ ↦ Real.exp (-(s * t)) * f t) = fun t ↦ Real.exp (-s * t) * f t := fun _ _ ↦ by
    ext t; simp [neg_mul]
  have hEqOn : EqOn W R (Ioi 0) :=
    eq_of_laplace_eq_of_continuousOn
      (hWr.continuousOn.mono Ioi_subset_Ici_self)
      (hR_cont.mono Ioi_subset_Ici_self)
      (by simpa only [hneg] using hWr.integrableOn_exp_mul hs₀)
      (by simpa only [hneg] using (hlap_R s₀ hs₀).1)
      fun s hs ↦ by
        have hlt : laplaceRightInverse ψ r < s := hs₀.trans_le hs
        simpa only [hneg] using (hWr.integral_exp_mul hlt).trans (hlap_R s hlt).2.symm
  rcases eq_or_lt_of_le hx with rfl | hpos
  · have htW : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 (W 0)) :=
      (hWr.continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have htR : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 (R 0)) :=
      (hR_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact tendsto_nhds_unique htW (htR.congr' (eventually_nhdsWithin_of_forall fun _ hy ↦
      (hEqOn hy).symm))
  · exact hEqOn hpos

/-- Symmetric form of the scale-function renewal equation (`r > 0`): for any $0$-scale function
$W_0$ and $x \ge 0$,
$$W^{(r)}(x) = W_0(x) + r \int_0^x W^{(r)}(y)\, W_0(x - y)\, \mathrm{d}y.$$ -/
theorem scaleFunction_renewal_eq_comm (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀)
    {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    canonicalScaleFunction P L ψ r x =
      W₀ x + r * ∫ y in (0 : ℝ)..x, canonicalScaleFunction P L ψ r y * W₀ (x - y) := by
  rw [scaleFunction_renewal_eq h htop hW0 hr hx]
  congr 2
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun y ↦ W₀ y * canonicalScaleFunction P L ψ r (x - y)) x (a := 0) (b := x)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
  rw [← hsub]
  exact intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _

end RenewalEquation

/-! ### Section 3: Automatic `r ↓ 0` Convergence and Regularity of `W₀` -/

section ZeroRateLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-- Monotonicity comparison at rate $0$: for any $0$-scale function $W_0$, $r > 0$, and $x \ge 0$,
$W_0(x) \le W^{(r)}(x)$. -/
theorem le_canonicalScaleFunction_of_isScaleFunction_zero (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀)
    {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    W₀ x ≤ canonicalScaleFunction P L ψ r x := by
  rw [scaleFunction_renewal_eq h htop hW0 hr hx]
  refine le_add_of_nonneg_right
    (mul_nonneg hr.le (intervalIntegral.integral_nonneg hx fun y _ ↦ ?_))
  exact mul_nonneg (hW0.nonneg y) (canonicalScaleFunction_nonneg h htop hr _)

private lemma exists_uniform_bound_canonicalScaleFunction_sub (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc 0 M,
      0 ≤ canonicalScaleFunction P L ψ r x - W₀ x ∧
        canonicalScaleFunction P L ψ r x - W₀ x ≤ 2 * r * M * C ^ 2 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hW0.continuousOn.mono (fun _ hy ↦ hy.1) : ContinuousOn W₀ (Icc 0 M))
  set C : ℝ := max B 0
  have hC_nn : 0 ≤ C := le_max_right B 0
  have hW0_le : ∀ y ∈ Icc 0 M, W₀ y ≤ C := fun y hy ↦ by
    have h1 := hB y hy
    rw [Real.norm_of_nonneg (hW0.nonneg y)] at h1
    exact h1.trans (le_max_left B 0)
  refine ⟨C, hC_nn, Filter.eventually_of_mem
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * (M * C + 1)) by positivity)) fun r hr ↦ ?_⟩
  set W := canonicalScaleFunction P L ψ r
  have hWr : IsScaleFunction ψ r W := isScaleFunction_canonicalScaleFunction h htop hr.1
  have hmono : MonotoneOn W (Ici 0) := monotoneOn_canonicalScaleFunction h htop hr.1
  have hstep : ∀ x ∈ Icc 0 M, W x - W₀ x ≤ r * M * C * W M := fun x hx ↦ by
    have hren := scaleFunction_renewal_eq h htop hW0 hr.1 hx.1
    have hi_lhs :=
      intervalIntegrable_mul_comp_sub hW0.continuousOn hWr.continuousOn le_rfl hx.1 le_rfl
    have hint_le : ∫ y in (0 : ℝ)..x, W₀ y * W (x - y) ≤ x * (C * W M) := by
      refine (intervalIntegral.integral_mono_on hx.1 hi_lhs
        (intervalIntegrable_const (c := C * W M)) fun y hy ↦ ?_).trans_eq (by simp; ring)
      exact mul_le_mul (hW0_le y ⟨hy.1, hy.2.trans hx.2⟩)
        (hmono (sub_nonneg.mpr hy.2) hM (by linarith [hy.1, hx.2]))
        (canonicalScaleFunction_nonneg h htop hr.1 _) hC_nn
    have hle_M : x * (C * W M) ≤ M * (C * W M) :=
      mul_le_mul_of_nonneg_right hx.2
        (mul_nonneg hC_nn (canonicalScaleFunction_nonneg h htop hr.1 M))
    nlinarith [hr.1]
  have hrMC : r * M * C ≤ 1 / 2 := by
    have h1 : r * (M * C + 1) < 1 / 2 := by
      have h2 := hr.2
      rw [lt_div_iff₀ (by positivity)] at h2
      linarith
    nlinarith [hr.1]
  have hWM_le : W M ≤ 2 * C := by
    have hM_step := hstep M ⟨hM, le_rfl⟩
    have hW0_M := hW0_le M ⟨hM, le_rfl⟩
    have hWM_nn : 0 ≤ W M := canonicalScaleFunction_nonneg h htop hr.1 M
    nlinarith
  intro x hx
  refine ⟨sub_nonneg.mpr
    (le_canonicalScaleFunction_of_isScaleFunction_zero h htop hW0 hr.1 hx.1), ?_⟩
  calc W x - W₀ x ≤ r * M * C * W M := hstep x hx
    _ ≤ r * M * C * (2 * C) := mul_le_mul_of_nonneg_left hWM_le (by positivity [hr.1.le])
    _ = 2 * r * M * C ^ 2 := by ring

/-- Pointwise convergence $W^{(r)}(x) \to W_0(x)$ as $r \downarrow 0$ for any $0$-scale function
$W_0$ and every $x \in \mathbb{R}$. -/
theorem tendsto_canonicalScaleFunction_nhdsGT (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀) (x : ℝ) :
    Tendsto (fun r ↦ canonicalScaleFunction P L ψ r x) (𝓝[>] 0) (𝓝 (W₀ x)) := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [hW0.eq_zero_of_neg hx]
    exact tendsto_const_nhds.congr fun r ↦ (canonicalScaleFunction_of_neg P L ψ r hx).symm
  · obtain ⟨C, _, hbound⟩ := exists_uniform_bound_canonicalScaleFunction_sub h htop hW0 hx
    have hsub : Tendsto (fun r ↦ canonicalScaleFunction P L ψ r x - W₀ x) (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero'
        (hbound.mono fun r hr ↦ (hr x ⟨hx, le_rfl⟩).1)
        (hbound.mono fun r hr ↦ (hr x ⟨hx, le_rfl⟩).2)
        (by
          have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          simpa using ((hid.const_mul 2).mul_const x).mul_const (C ^ 2))
    simpa using hsub.add_const (W₀ x)

/-- Any $0$-scale function $W_0$ is nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_of_isScaleFunction_zero (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀) :
    MonotoneOn W₀ (Ici 0) := by
  intro x hx y hy hxy
  exact le_of_tendsto_of_tendsto
    (tendsto_canonicalScaleFunction_nhdsGT h htop hW0 x)
    (tendsto_canonicalScaleFunction_nhdsGT h htop hW0 y)
    (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦
      monotoneOn_canonicalScaleFunction h htop hr hx hy hxy)

/-- Any $0$-scale function $W_0$ is strictly positive on $(0, \infty)$. -/
theorem pos_of_pos_of_isScaleFunction_zero (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀)
    {x : ℝ} (hx : 0 < x) : 0 < W₀ x := by
  refine lt_of_le_of_ne (hW0.nonneg_of_nonneg hx.le) fun h0 ↦ ?_
  have hzero : ∀ y ∈ uIcc (0 : ℝ) x, W₀ y = 0 := fun y hy ↦ by
    rw [uIcc_of_le hx.le] at hy
    exact le_antisymm
      ((monotoneOn_of_isScaleFunction_zero h htop hW0 hy.1 hx.le hy.2).trans_eq h0.symm)
      (hW0.nonneg_of_nonneg hy.1)
  have hren := scaleFunction_renewal_eq h htop hW0 zero_lt_one hx.le
  rw [← h0, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun y hy ↦ by
    rw [hzero y hy, zero_mul]), intervalIntegral.integral_zero, mul_zero, add_zero] at hren
  exact (canonicalScaleFunction_pos_of_pos h htop zero_lt_one hx).ne' hren

/-- Any $0$-scale function $W_0$ is log-concave on $(0, \infty)$. -/
theorem logConcaveOn_of_isScaleFunction_zero (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀) :
    ConcaveOn ℝ (Ioi 0) (Real.log ∘ W₀) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : 0 < a * x + b * y := convex_Ioi 0 hx hy ha hb hab
  have ht (z : ℝ) (hz : 0 < z) :
      Tendsto (fun r ↦ Real.log (canonicalScaleFunction P L ψ r z))
        (𝓝[>] 0) (𝓝 (Real.log (W₀ z))) :=
    (Real.continuousAt_log (pos_of_pos_of_isScaleFunction_zero h htop hW0 hz).ne').tendsto.comp
      (tendsto_canonicalScaleFunction_nhdsGT h htop hW0 z)
  exact le_of_tendsto_of_tendsto
    (((ht x hx).const_mul a).add ((ht y hy).const_mul b)) (ht _ hcomb)
    (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦
      (logConcaveOn_canonicalScaleFunction h htop hr).2 hx hy ha hb hab)

/-- Any $0$-scale function $W_0$ is right-differentiable at every $u > 0$, with right derivative
`rightDeriv W₀ u`. -/
theorem hasDerivWithinAt_rightDeriv_of_isScaleFunction_zero (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀)
    {u : ℝ} (hu : 0 < u) :
    HasDerivWithinAt W₀ (rightDeriv W₀ u) (Ici u) u :=
  hasDerivWithinAt_rightDeriv_of_logConcave
    (fun _ hx ↦ pos_of_pos_of_isScaleFunction_zero h htop hW0 hx)
    (logConcaveOn_of_isScaleFunction_zero h htop hW0) hu

/-- Convergence of integrated scale functions $\bar{W}^{(r)}(x) \to \bar{W}_0(x)$ as
$r \downarrow 0$ for any $0$-scale function $W_0$ and every $x \in \mathbb{R}$. -/
theorem tendsto_scaleFunctionBar_canonicalScaleFunction_nhdsGT (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀) (x : ℝ) :
    Tendsto (fun r ↦ scaleFunctionBar (canonicalScaleFunction P L ψ r) x)
      (𝓝[>] 0) (𝓝 (scaleFunctionBar W₀ x)) := by
  rcases lt_or_ge x 0 with hx | hx
  · have hbar_zero (W : ℝ → ℝ) (hzero : ∀ y < 0, W y = 0) : scaleFunctionBar W x = 0 := by
      rw [scaleFunctionBar_def, intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le hx.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        setIntegral_congr_fun measurableSet_Ioo (fun y hy ↦ hzero y hy.2), integral_zero, neg_zero]
    rw [hbar_zero W₀ (fun _ hy ↦ hW0.eq_zero_of_neg hy)]
    exact tendsto_const_nhds.congr fun r ↦
      (hbar_zero _ (fun _ hy ↦ canonicalScaleFunction_of_neg P L ψ r hy)).symm
  · obtain ⟨C, _, hbound⟩ := exists_uniform_bound_canonicalScaleFunction_sub h htop hW0 hx
    have hsub : Tendsto
        (fun r ↦ scaleFunctionBar (canonicalScaleFunction P L ψ r) x - scaleFunctionBar W₀ x)
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by
        have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa using (((hid.const_mul 2).mul_const x).mul_const (C ^ 2)).mul_const x)
      · filter_upwards [self_mem_nhdsWithin, hbound] with r (hr : 0 < r) hb
        have hWr := isScaleFunction_canonicalScaleFunction h htop hr
        rw [scaleFunctionBar_def, scaleFunctionBar_def, ← intervalIntegral.integral_sub
          ((hWr.continuousOn.mono fun y hy ↦ (uIcc_of_le hx ▸ hy).1).intervalIntegrable)
          ((hW0.continuousOn.mono fun y hy ↦ (uIcc_of_le hx ▸ hy).1).intervalIntegrable)]
        exact intervalIntegral.integral_nonneg hx fun y hy ↦ (hb y hy).1
      · filter_upwards [self_mem_nhdsWithin, hbound] with r (hr : 0 < r) hb
        have hWr := isScaleFunction_canonicalScaleFunction h htop hr
        rw [scaleFunctionBar_def, scaleFunctionBar_def, ← intervalIntegral.integral_sub
          ((hWr.continuousOn.mono fun y hy ↦ (uIcc_of_le hx ▸ hy).1).intervalIntegrable)
          ((hW0.continuousOn.mono fun y hy ↦ (uIcc_of_le hx ▸ hy).1).intervalIntegrable)]
        exact (intervalIntegral.integral_mono_on hx
          (((hWr.continuousOn.mono fun y hy ↦ (uIcc_of_le hx ▸ hy).1).intervalIntegrable).sub
            ((hW0.continuousOn.mono fun y hy ↦ (uIcc_of_le hx ▸ hy).1).intervalIntegrable))
          (intervalIntegrable_const (c := 2 * r * x * C ^ 2))
          fun y hy ↦ (hb y hy).2).trans_eq (by simp; ring)
    simpa using hsub.add_const (scaleFunctionBar W₀ x)

private lemma tendsto_slope_add_nhdsGT {f : ℝ → ℝ} {u f' : ℝ}
    (hf : HasDerivWithinAt f f' (Ici u) u) :
    Tendsto (fun δ : ℝ ↦ (f (u + δ) - f u) / δ) (𝓝[>] 0) (𝓝 f') := by
  have hadd : Tendsto (fun δ : ℝ ↦ u + δ) (𝓝[>] 0) (𝓝[>] u) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ show u < u + δ by linarith⟩
    simpa using tendsto_const_nhds.add
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
  exact (((hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left (nhdsWithin_mono u
      (show Ioi u ⊆ Ici u \ {u} from fun _ hx ↦ ⟨hx.le, hx.ne'⟩))).comp hadd).congr'
    (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp [slope_def_field])

/-- Convergence of right derivatives $W^{(r)\prime}_+(u) \to W_0'(u+)$ as $r \downarrow 0$ for
any $0$-scale function $W_0$ and every $u > 0$. -/
theorem tendsto_rightDeriv_canonicalScaleFunction_nhdsGT (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun r ↦ rightDeriv (canonicalScaleFunction P L ψ r) u)
      (𝓝[>] 0) (𝓝 (rightDeriv W₀ u)) := by
  have hW0_mono : MonotoneOn W₀ (Ici 0) := monotoneOn_of_isScaleFunction_zero h htop hW0
  have hW0_deriv : HasDerivWithinAt W₀ (rightDeriv W₀ u) (Ici u) u :=
    hasDerivWithinAt_rightDeriv_of_isScaleFunction_zero h htop hW0 hu
  have hbound (r : ℝ) (hr : 0 < r) :
      0 ≤ rightDeriv (canonicalScaleFunction P L ψ r) u - rightDeriv W₀ u ∧
        rightDeriv (canonicalScaleFunction P L ψ r) u - rightDeriv W₀ u ≤
          2 * r * canonicalScaleFunction P L ψ r u * W₀ u := by
    set W := canonicalScaleFunction P L ψ r
    have hWr : IsScaleFunction ψ r W := isScaleFunction_canonicalScaleFunction h htop hr
    have hW_mono : MonotoneOn W (Ici 0) := monotoneOn_canonicalScaleFunction h htop hr
    have hW_deriv : HasDerivWithinAt W (rightDeriv W u) (Ici u) u :=
      hasDerivWithinAt_rightDeriv_of_logConcave
        (fun _ hx ↦ canonicalScaleFunction_pos_of_pos h htop hr hx)
        (logConcaveOn_canonicalScaleFunction h htop hr) hu
    have hslope_diff :
        Tendsto (fun δ : ℝ ↦ (W (u + δ) - W u) / δ - (W₀ (u + δ) - W₀ u) / δ)
          (𝓝[>] 0) (𝓝 (rightDeriv W u - rightDeriv W₀ u)) :=
      (tendsto_slope_add_nhdsGT hW_deriv).sub (tendsto_slope_add_nhdsGT hW0_deriv)
    have hadd_Ici : Tendsto (fun δ : ℝ ↦ u + δ) (𝓝[>] 0) (𝓝[Ici 0] u) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,
        eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ show 0 ≤ u + δ by linarith⟩
      simpa using tendsto_const_nhds.add
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
    have hupper_lim :
        Tendsto (fun δ : ℝ ↦ 2 * r * W (u + δ) * W₀ (u + δ))
          (𝓝[>] 0) (𝓝 (2 * r * W u * W₀ u)) :=
      (((hWr.continuousOn u hu.le).tendsto.comp hadd_Ici).const_mul (2 * r)).mul
        ((hW0.continuousOn u hu.le).tendsto.comp hadd_Ici)
    have hδ_bounds (δ : ℝ) (hδ : 0 < δ) :
        0 ≤ (W (u + δ) - W u) / δ - (W₀ (u + δ) - W₀ u) / δ ∧
          (W (u + δ) - W u) / δ - (W₀ (u + δ) - W₀ u) / δ ≤
            2 * r * W (u + δ) * W₀ (u + δ) := by
      have huδ : 0 ≤ u + δ := by linarith
      have hi1 := intervalIntegrable_mul_comp_sub hWr.continuousOn hW0.continuousOn
        le_rfl hu.le (by linarith : u ≤ u + δ)
      have hi2 := intervalIntegrable_mul_comp_sub hWr.continuousOn hW0.continuousOn
        hu.le (by linarith : u ≤ u + δ) le_rfl
      have hi3 := intervalIntegrable_mul_comp_sub hWr.continuousOn hW0.continuousOn
        le_rfl hu.le le_rfl
      have hdecomp : (W (u + δ) - W₀ (u + δ)) - (W u - W₀ u) =
          r * (∫ y in u..(u + δ), W y * W₀ (u + δ - y)) +
            r * (∫ y in (0 : ℝ)..u, W y * (W₀ (u + δ - y) - W₀ (u - y))) := by
        have hren1 := scaleFunction_renewal_eq_comm h htop hW0 hr huδ
        have hren2 := scaleFunction_renewal_eq_comm h htop hW0 hr hu.le
        have hsplit : (∫ y in (0 : ℝ)..(u + δ), W y * W₀ (u + δ - y)) -
            (∫ y in (0 : ℝ)..u, W y * W₀ (u - y)) =
            (∫ y in u..(u + δ), W y * W₀ (u + δ - y)) +
              (∫ y in (0 : ℝ)..u, W y * (W₀ (u + δ - y) - W₀ (u - y))) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            add_sub_right_comm, ← intervalIntegral.integral_sub hi1 hi3, add_comm]
          congr 1
          exact intervalIntegral.integral_congr fun y _ ↦ by ring
        have hsub_eq : (W (u + δ) - W₀ (u + δ)) - (W u - W₀ u) =
            r * ((∫ y in (0 : ℝ)..(u + δ), W y * W₀ (u + δ - y)) -
              (∫ y in (0 : ℝ)..u, W y * W₀ (u - y))) := by
          dsimp only [W] at hren1 hren2 ⊢; linarith
        rw [hsub_eq, hsplit, mul_add]
      have hterm1_nn : 0 ≤ ∫ y in u..(u + δ), W y * W₀ (u + δ - y) :=
        intervalIntegral.integral_nonneg (by linarith) fun y _ ↦
          mul_nonneg (hWr.nonneg y) (hW0.nonneg _)
      have hterm2_nn : 0 ≤ ∫ y in (0 : ℝ)..u, W y * (W₀ (u + δ - y) - W₀ (u - y)) :=
        intervalIntegral.integral_nonneg hu.le fun y hy ↦ mul_nonneg (hWr.nonneg y)
          (sub_nonneg.mpr (hW0_mono (mem_Ici.mpr (sub_nonneg.mpr hy.2))
            (mem_Ici.mpr (by linarith [hy.2])) (by linarith)))
      have hterm1_le : ∫ y in u..(u + δ), W y * W₀ (u + δ - y) ≤ δ * (W (u + δ) * W₀ (u + δ)) := by
        refine (intervalIntegral.integral_mono_on (by linarith) hi2
          (intervalIntegrable_const (c := W (u + δ) * W₀ (u + δ))) fun y hy ↦ ?_).trans_eq
          (by simp; ring)
        exact mul_le_mul (hW_mono (hu.le.trans hy.1) huδ hy.2)
          (hW0_mono (sub_nonneg.mpr hy.2) huδ (by linarith [hy.1]))
          (hW0.nonneg _) (hWr.nonneg _)
      have hterm2_le : ∫ y in (0 : ℝ)..u, W y * (W₀ (u + δ - y) - W₀ (u - y)) ≤
          δ * (W (u + δ) * W₀ (u + δ)) := by
        have hi_sub : IntervalIntegrable (fun y ↦ W y * (W₀ (u + δ - y) - W₀ (u - y)))
            volume 0 u := by
          convert hi1.sub hi3 using 1; ext y; ring
        have hi_w1 : IntervalIntegrable (fun y ↦ W₀ (u + δ - y)) volume 0 u :=
          (hW0.continuousOn.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ by
            rw [uIcc_of_le hu.le] at hy
            exact mem_Ici.mpr (by dsimp only [Pi.sub_apply, id_eq]; linarith [hy.2]))
          |>.intervalIntegrable
        have hi_w2 : IntervalIntegrable (fun y ↦ W₀ (u - y)) volume 0 u :=
          (hW0.continuousOn.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ by
            rw [uIcc_of_le hu.le] at hy; exact mem_Ici.mpr (sub_nonneg.mpr hy.2)).intervalIntegrable
        have hstep1 : ∫ y in (0 : ℝ)..u, W y * (W₀ (u + δ - y) - W₀ (u - y)) ≤
            W (u + δ) *
              ((∫ y in (0 : ℝ)..u, W₀ (u + δ - y)) - (∫ y in (0 : ℝ)..u, W₀ (u - y))) := by
          rw [← intervalIntegral.integral_sub hi_w1 hi_w2, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hu.le hi_sub ((hi_w1.sub hi_w2).const_mul _)
            fun y hy ↦ mul_le_mul_of_nonneg_right (hW_mono hy.1 huδ (by linarith [hy.2]))
              (sub_nonneg.mpr (hW0_mono (mem_Ici.mpr (sub_nonneg.mpr hy.2))
                (mem_Ici.mpr (by linarith [hy.2])) (by linarith)))
        have hsub1 : ∫ y in (0 : ℝ)..u, W₀ (u + δ - y) = ∫ t in δ..(u + δ), W₀ t := by
          simp [intervalIntegral.integral_comp_sub_left W₀ (u + δ) (a := 0) (b := u)]
        have hsub2 : ∫ y in (0 : ℝ)..u, W₀ (u - y) = ∫ t in (0 : ℝ)..u, W₀ t := by
          simp [intervalIntegral.integral_comp_sub_left W₀ u (a := 0) (b := u)]
        have hiW (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable W₀ volume a b :=
          (hW0.continuousOn.mono fun t (ht : t ∈ uIcc a b) ↦
            mem_Ici.mpr (le_trans (le_min ha hb) ht.1)).intervalIntegrable
        have hadj1 := intervalIntegral.integral_add_adjacent_intervals
          (hiW 0 δ le_rfl hδ.le) (hiW δ (u + δ) hδ.le huδ)
        have hadj2 := intervalIntegral.integral_add_adjacent_intervals
          (hiW 0 u le_rfl hu.le) (hiW u (u + δ) hu.le huδ)
        have hdiff_int : (∫ t in δ..(u + δ), W₀ t) - (∫ t in (0 : ℝ)..u, W₀ t) =
            (∫ t in u..(u + δ), W₀ t) - (∫ t in (0 : ℝ)..δ, W₀ t) := by linarith
        have htail_le : ∫ t in u..(u + δ), W₀ t ≤ δ * W₀ (u + δ) :=
          (intervalIntegral.integral_mono_on (by linarith) (hiW u (u + δ) hu.le huδ)
            (intervalIntegrable_const (c := W₀ (u + δ))) fun t ht ↦
              hW0_mono (hu.le.trans ht.1) huδ ht.2).trans_eq (by simp)
        have hhead_nn : 0 ≤ ∫ t in (0 : ℝ)..δ, W₀ t :=
          intervalIntegral.integral_nonneg hδ.le fun t _ ↦ hW0.nonneg t
        calc ∫ y in (0 : ℝ)..u, W y * (W₀ (u + δ - y) - W₀ (u - y))
            ≤ W (u + δ) * ((∫ t in u..(u + δ), W₀ t) - (∫ t in (0 : ℝ)..δ, W₀ t)) := by
              rwa [hsub1, hsub2, hdiff_int] at hstep1
          _ ≤ W (u + δ) * (δ * W₀ (u + δ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (hWr.nonneg _)
          _ = δ * (W (u + δ) * W₀ (u + δ)) := by ring
      have hquot : (W (u + δ) - W u) / δ - (W₀ (u + δ) - W₀ u) / δ =
          ((W (u + δ) - W₀ (u + δ)) - (W u - W₀ u)) / δ := by ring
      rw [hquot, hdecomp]
      constructor
      · exact div_nonneg
          (add_nonneg (mul_nonneg hr.le hterm1_nn) (mul_nonneg hr.le hterm2_nn)) hδ.le
      · rw [div_le_iff₀ hδ]; nlinarith [hr]
    exact ⟨ge_of_tendsto hslope_diff
        (eventually_nhdsWithin_of_forall fun δ hδ ↦ (hδ_bounds δ hδ).1),
      le_of_tendsto_of_tendsto hslope_diff hupper_lim
        (eventually_nhdsWithin_of_forall fun δ hδ ↦ (hδ_bounds δ hδ).2)⟩
  have hsub : Tendsto (fun r ↦ rightDeriv (canonicalScaleFunction P L ψ r) u - rightDeriv W₀ u)
      (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero'
      (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ (hbound r hr).1)
      (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ (hbound r hr).2)
      (by
        have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa using ((hid.const_mul 2).mul
          (tendsto_canonicalScaleFunction_nhdsGT h htop hW0 u)).mul_const (W₀ u))
  simpa using hsub.add_const (rightDeriv W₀ u)

end ZeroRateLimit

/-! ### Section 4: Unconditional Expected Reflected Exit Times (`r ↓ 0`) -/

section ExpectedReflectedExitTimes

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-- Unconditional expected inventory reflected exit time: for any $0$-scale function $W_0$ and
$0 \le z \le u$, the first overflow time $\tau^{\mathrm{inv}}(u)$ of the reflected spectrally
negative process $Z^{\mathrm{inv}}$ is almost surely finite, integrable, and satisfies
$\mathbb{E}[\tau^{\mathrm{inv}}(u)] = \bar{W}_0(u) - \bar{W}_0(z)$. -/
theorem expected_inventory_exit_time_of_isScaleFunction_zero (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀)
    {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) :
    let τ : Ω → ℝ≥0∞ := fun ω ↦ firstUpCrossing (skorokhodReflect z (L · ω)) u
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧ Integrable (fun ω ↦ (τ ω).toReal) P ∧
      ∫ ω, (τ ω).toReal ∂P = scaleFunctionBar W₀ u - scaleFunctionBar W₀ z := by
  rcases eq_or_lt_of_le (hz.trans hzu) with rfl | hu
  · have hz0 : z = 0 := le_antisymm hzu hz
    subst hz0
    have hae := ae_firstUpCrossing_skorokhodReflect_zero_eq_zero h htop
    have hae_real : (fun ω ↦ (firstUpCrossing (skorokhodReflect 0 (L · ω)) 0).toReal) =ᵐ[P]
        fun _ ↦ (0 : ℝ) :=
      hae.mono fun _ hω ↦ by dsimp only; rw [hω]; simp
    refine ⟨hae.mono fun _ hω ↦ by dsimp only; rw [hω]; simp,
      (integrable_zero _ _ P).congr hae_real.symm, ?_⟩
    rw [integral_congr_ae hae_real, integral_zero, sub_self]
  · let W (r : ℝ) : ℝ → ℝ := if r = 0 then W₀ else canonicalScaleFunction P L ψ r
    have hW0_eq : W 0 = W₀ := by simp [W]
    have hExit : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasTwoSidedExitFormulas P L r (W r) :=
      eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by
        simpa [W, hr.ne'] using hasTwoSidedExitFormulas_canonicalScaleFunction h htop hr
    have hbar (x : ℝ) :
        Tendsto (fun r ↦ scaleFunctionBar (W r) x) (𝓝[>] 0) (𝓝 (scaleFunctionBar (W 0) x)) := by
      rw [hW0_eq]
      exact (tendsto_scaleFunctionBar_canonicalScaleFunction_nhdsGT h htop hW0 x).congr'
        (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by simp [W, hr.ne'])
    simpa [hW0_eq] using expected_inventory_exit_time_of_twoSidedExit h.isLevyProcess
      (W := W) hz hzu hu hExit (hbar z) (hbar u)

/-- Unconditional expected storage reflected exit time: for any $0$-scale function $W_0$ and
$0 \le z \le u$ with $u > 0$ and $W_0'(u+) \neq 0$, the first overflow time
$\tau^{\mathrm{stor}}(u)$ of the reflected spectrally positive process $Z^{\mathrm{stor}}$ is
almost surely finite, integrable, and satisfies
$\mathbb{E}[\tau^{\mathrm{stor}}(u)] = W_0(u - z) \frac{W_0(u)}{W_0'(u+)} - \bar{W}_0(u - z)$. -/
theorem expected_storage_exit_time_of_isScaleFunction_zero (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {W₀ : ℝ → ℝ} (hW0 : IsScaleFunction ψ 0 W₀)
    {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) (hu : 0 < u) (hW'_ne : rightDeriv W₀ u ≠ 0) :
    let τ : Ω → ℝ≥0∞ := fun ω ↦ firstUpCrossing (skorokhodReflect z (fun t ↦ -L t ω)) u
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧ Integrable (fun ω ↦ (τ ω).toReal) P ∧
      ∫ ω, (τ ω).toReal ∂P =
        W₀ (u - z) * (W₀ u / rightDeriv W₀ u) - scaleFunctionBar W₀ (u - z) := by
  let W (r : ℝ) : ℝ → ℝ := if r = 0 then W₀ else canonicalScaleFunction P L ψ r
  have hW0_eq : W 0 = W₀ := by simp [W]
  have hExit : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasTwoSidedExitFormulas P L r (W r) :=
    eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by
      simpa [W, hr.ne'] using hasTwoSidedExitFormulas_canonicalScaleFunction h htop hr
  have hW_lim (x : ℝ) : Tendsto (fun r ↦ W r x) (𝓝[>] 0) (𝓝 (W 0 x)) := by
    rw [hW0_eq]
    exact (tendsto_canonicalScaleFunction_nhdsGT h htop hW0 x).congr'
      (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by simp [W, hr.ne'])
  have hW'_lim : Tendsto (fun r ↦ rightDeriv (W r) u) (𝓝[>] 0) (𝓝 (rightDeriv (W 0) u)) := by
    rw [hW0_eq]
    exact (tendsto_rightDeriv_canonicalScaleFunction_nhdsGT h htop hW0 hu).congr'
      (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by simp [W, hr.ne'])
  have hbar_lim : Tendsto (fun r ↦ scaleFunctionBar (W r) (u - z))
      (𝓝[>] 0) (𝓝 (scaleFunctionBar (W 0) (u - z))) := by
    rw [hW0_eq]
    exact (tendsto_scaleFunctionBar_canonicalScaleFunction_nhdsGT h htop hW0 (u - z)).congr'
      (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by simp [W, hr.ne'])
  simpa [hW0_eq] using expected_storage_exit_time_of_twoSidedExit h.isLevyProcess
    (W := W) hz hzu hu hExit (hW_lim (u - z)) (hW_lim u) hW'_lim (hW0_eq.symm ▸ hW'_ne) hbar_lim

/-- Unconditional inventory reflected exit Laplace transform for any $r$-scale function ($r \ge 0$)
and any $0 \le z \le u$:
$\mathbb{E}[e^{-r \tau^{\mathrm{inv}}(u)}] = K^{(r)}(z) / K^{(r)}(u)$. -/
theorem pistorius_inventory_exit_laplace_of_isScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r z u : ℝ} {W : ℝ → ℝ} (hW : IsScaleFunction ψ r W)
    (hz : 0 ≤ z) (hzu : z ≤ u) :
    ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (skorokhodReflect z (L · ω)) u) : ℝ≥0) : ℝ) ∂P =
      scaleFunctionK r W z / scaleFunctionK r W u := by
  have hP := h.isProbabilityMeasure
  rcases eq_or_lt_of_le (hz.trans hzu) with rfl | hu
  · have hz0 : z = 0 := le_antisymm hzu hz
    subst hz0
    have hae : ∀ᵐ ω ∂P, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (skorokhodReflect 0 (L · ω)) 0) : ℝ≥0) : ℝ) = 1 := by
      filter_upwards [ae_firstUpCrossing_skorokhodReflect_zero_eq_zero h htop] with ω hω
      rw [hω]
      simp
    rw [integral_congr_ae hae]
    simp [scaleFunctionK_zero]
  · rcases eq_or_lt_of_le hW.rate_nonneg with rfl | hr
    · have hfin := (expected_inventory_exit_time_of_isScaleFunction_zero h htop hW hz hzu).1
      have hae : ∀ᵐ ω ∂P, ((ENNReal.expNeg (ENNReal.ofReal (0 : ℝ) *
          firstUpCrossing (skorokhodReflect z (L · ω)) u) : ℝ≥0) : ℝ) = 1 := by
        filter_upwards [hfin] with ω hω
        lift firstUpCrossing (skorokhodReflect z (L · ω)) u to ℝ≥0 using hω with t
        simp
      rw [integral_congr_ae hae]
      simp [scaleFunctionK_zero_rate]
    · exact pistorius_inventory_exit_laplace h.isLevyProcess
        (hasTwoSidedExitFormulas_of_isScaleFunction h htop hr hW) hr hz hzu hu

/-- Unconditional storage reflected exit Laplace transform for any $r$-scale function ($r \ge 0$)
under the sharp non-degeneracy guard $r > 0 \lor W'_+(u) \neq 0$:
$\mathbb{E}[e^{-r \tau^{\mathrm{stor}}(u)}]
= K^{(r)}(u - z) - r W(u - z) W(u) / W'_+(u)$. -/
theorem pistorius_storage_exit_laplace_of_isScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r z u : ℝ} {W : ℝ → ℝ} (hW : IsScaleFunction ψ r W)
    (hz : 0 ≤ z) (hzu : z ≤ u) (hu : 0 < u) (hr : 0 < r ∨ rightDeriv W u ≠ 0) :
    ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstUpCrossing (skorokhodReflect z (fun t ↦ -L t ω)) u) : ℝ≥0) : ℝ) ∂P =
      scaleFunctionK r W (u - z) - r * W (u - z) * W u / rightDeriv W u := by
  have hP := h.isProbabilityMeasure
  rcases eq_or_lt_of_le hW.rate_nonneg with rfl | hr_pos
  · have hW'_ne : rightDeriv W u ≠ 0 := hr.resolve_left (lt_irrefl 0)
    have hfin := (expected_storage_exit_time_of_isScaleFunction_zero h htop hW hz hzu hu hW'_ne).1
    have hae : ∀ᵐ ω ∂P, ((ENNReal.expNeg (ENNReal.ofReal (0 : ℝ) *
        firstUpCrossing (skorokhodReflect z (fun t ↦ -L t ω)) u) : ℝ≥0) : ℝ) = 1 := by
      filter_upwards [hfin] with ω hω
      lift firstUpCrossing (skorokhodReflect z (fun t ↦ -L t ω)) u to ℝ≥0 using hω with t
      simp
    rw [integral_congr_ae hae]
    simp [scaleFunctionK_zero_rate]
  · exact pistorius_storage_exit_laplace h.isLevyProcess
      (hasTwoSidedExitFormulas_of_isScaleFunction h htop hr_pos hW) hr_pos hz hzu hu

end ExpectedReflectedExitTimes

/-! ### Section 5: Sharp Boundary Counterexample (`X ≡ 0`, Unit Positive Drift `L(t) = t`) -/

section BoundaryCounterexample

/-- The indicator $\mathbf{1}_{[0, \infty)}$ is a $0$-scale function for unit linear drift
$\psi = \mathrm{id}$. -/
theorem isScaleFunction_zero_unitDrift :
    IsScaleFunction id 0 (fun y ↦ if 0 ≤ y then (1 : ℝ) else 0) := by
  have hEq : (fun y : ℝ ↦ if 0 ≤ y then (1 : ℝ) else 0) =
      fun y ↦ if 0 ≤ y then Real.exp (0 * y) else 0 := by ext y; simp
  rw [hEq]
  exact isScaleFunction_drift (r := 0) le_rfl

/-- The right derivative of $W_0(y) = \mathbf{1}_{[0, \infty)}(y)$ vanishes at every $u > 0$. -/
theorem rightDeriv_unitDrift_zero_eq_zero {u : ℝ} (hu : 0 < u) :
    rightDeriv (fun y ↦ if 0 ≤ y then (1 : ℝ) else 0) u = 0 :=
  ((hasDerivAt_const u (1 : ℝ)).hasDerivWithinAt (s := Ioi u)).congr
    (fun y hy ↦ by simp [(hu.trans hy).le]) (by simp [hu.le]) |>.rightDeriv_eq

/-- For the pure downward unit drift $Y(t) = -t$ reflected at $0$ from $z \in [0, u]$, the
reflected trajectory stays bounded above by $z \le u$ for all $t \ge 0$, so its first upcrossing
time of level $u$ is $\infty$. -/
theorem firstUpCrossing_skorokhodReflect_neg_id_eq_top {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) :
    firstUpCrossing (skorokhodReflect z (fun t ↦ -t)) u = ⊤ := by
  rw [firstUpCrossing_apply, sInf_eq_top]
  rintro _ ⟨t, ht, rfl⟩
  simp only [mem_ofPred_eq, skorokhodReflect_apply, skorokhodRegulator_apply] at ht
  have hinf : sInf ((fun s : ℝ ↦ -s) '' Icc 0 (t : ℝ)) = -(t : ℝ) := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-(t : ℝ), ?_⟩ ⟨(t : ℝ), ⟨NNReal.coe_nonneg t, le_rfl⟩, rfl⟩
      rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg hs.2
    · refine le_csInf ⟨0, ⟨0, ⟨le_rfl, NNReal.coe_nonneg t⟩, neg_zero⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg hs.2
  rw [hinf] at ht
  have hle : z + -(t : ℝ) + max 0 (-(-(t : ℝ) + z)) ≤ u := by
    rcases le_total 0 (-(-(t : ℝ) + z)) with h1 | h1
    · rw [max_eq_right h1]; linarith [NNReal.coe_nonneg t]
    · rw [max_eq_left h1]; linarith [NNReal.coe_nonneg t]
  exact (not_lt_of_ge hle ht).elim

/-- **Sharp boundary counterexample** for the `rightDeriv W₀ u ≠ 0` hypothesis in
`expected_storage_exit_time_of_isScaleFunction_zero`: for deterministic unit linear drift
$L(t) = t$ (zero inflow $X \equiv 0$, $Y(t) = -t$) on `(Bool, Measure.dirac true)`,
`W₀ = fun y ↦ if 0 ≤ y then 1 else 0` is the unique $0$-scale function with `rightDeriv W₀ u = 0`,
and the reflected storage overflow time is identically $\infty$ for every $0 \le z \le u$ with
$u > 0$. -/
theorem storage_exit_time_zero_inflow_eq_top {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) (hu : 0 < u) :
    let P : Measure Bool := Measure.dirac true
    let L : ℝ → Bool → ℝ := fun t _ ↦ t
    let W₀ : ℝ → ℝ := fun y ↦ if 0 ≤ y then 1 else 0
    HasLaplaceExponent P L id ∧ Tendsto (id : ℝ → ℝ) atTop atTop ∧
      IsScaleFunction id 0 W₀ ∧
      (∀ W, IsScaleFunction id 0 W → W = W₀) ∧
      rightDeriv W₀ u = 0 ∧
      ∀ ω : Bool, firstUpCrossing (skorokhodReflect z (fun t ↦ -L t ω)) u = ⊤ := by
  refine ⟨?_, tendsto_id, isScaleFunction_zero_unitDrift,
    fun W hW ↦ funext (hW.eq_of_isScaleFunction isScaleFunction_zero_unitDrift),
    rightDeriv_unitDrift_zero_eq_zero hu,
    fun _ ↦ firstUpCrossing_skorokhodReflect_neg_id_eq_top hz hzu⟩
  have hL : (fun (t : ℝ) (_ : Bool) ↦ t * (1 : ℝ)) = fun t _ ↦ t := by ext t _; exact mul_one t
  have hψ : (fun u : ℝ ↦ u * (1 : ℝ)) = id := by ext u; exact mul_one u
  rw [← hL, ← hψ]
  exact hasLaplaceExponent_linearDrift_witness (c := (1 : ℝ))

end BoundaryCounterexample

end ProbabilityTheory
