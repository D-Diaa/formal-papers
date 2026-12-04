module

public import PaperLib.Analysis.PDE.NonlocalPorousMedium.ExpTimeMollifier

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trapezoidal Time Cutoffs and Caccioppoli Passage Lower Bounds

Piecewise-linear trapezoidal time cutoffs `timeTrapezoid t₁ t₂ ε` supported in `[t₁ - ε, t₂ + ε]`
and the combined `h → 0⁺`, `ε → 0⁺` Caccioppoli convex-primitive lower bounds
(`sub_sub_integral_deriv_mul_le`, `sub_le_of_timeTrapezoid_eventually_le`) at continuity points
`t₁ < t₂` on `(a, b)`.

## Main declarations

* `PaperLib.PDE.timeTrapezoid`: piecewise-linear trapezoid time cutoff supported on
  `[t₁ - ε, t₂ + ε]`, equal to `1` on `[t₁, t₂]`.
* `PaperLib.PDE.tendsto_neg_integral_deriv_mul_timeTrapezoid`: `ε → 0⁺` limit of the
  trapezoid-weighted derivative integral at continuity points `t₁ < t₂`.
* `PaperLib.PDE.sub_sub_integral_deriv_mul_le_of_tendsto`,
  `PaperLib.PDE.sub_sub_integral_deriv_mul_le`,
  `PaperLib.PDE.sub_le_of_timeTrapezoid_eventually_le`: combined `h → 0⁺` and `ε → 0⁺`
  Caccioppoli convex-primitive lower bounds.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace PaperLib.PDE

/-! ### 1. Trapezoidal time cutoffs -/

private lemma intervalIntegrable_comp_neg {a b : ℝ} {v : ℝ → ℝ}
    (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun s ↦ v (-s)) volume (-b) (-a) := by
  simpa [zero_sub] using (hv.comp_sub_left 0).symm

private lemma intervalIntegrable_of_integrableOn_Ioo {a b t₁ t₂ : ℝ} {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    IntervalIntegrable v volume t₁ t₂ := by
  rw [intervalIntegrable_iff]
  have hIcc : IntegrableOn v (Icc a b) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  exact hIcc.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₁ ht₂))

private lemma integrableOn_const_Ioo (a b c : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ c) (Ioo a b) :=
  integrableOn_const (by simp)

private lemma integrableOn_Ioo_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntegrableOn g (Ioo a b) :=
  (hg.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self

private lemma integrableOn_continuousOn_mul_Ioo {a b : ℝ} {w v : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hv : IntegrableOn v (Ioo a b)) :
    IntegrableOn (fun t ↦ w t * v t) (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr hba)]
    exact integrableOn_empty
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
    exact hv.bdd_mul ((hw.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hC t (Ioo_subset_Icc_self ht))

private lemma setIntegral_add_sub {s : Set ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : IntegrableOn f₁ s) (h₂ : IntegrableOn f₂ s) (h₃ : IntegrableOn f₃ s) :
    ∫ t in s, (f₁ t + f₂ t - f₃ t) = (∫ t in s, f₁ t) + (∫ t in s, f₂ t) - ∫ t in s, f₃ t := by
  have h12 : IntegrableOn (fun t ↦ f₁ t + f₂ t) s := h₁.add h₂
  rw [integral_sub h12 h₃, integral_add h₁ h₂]

private lemma setIntegral_comp_neg_Ioo (a b : ℝ) (f : ℝ → ℝ) :
    ∫ s in Ioo (-b) (-a), f (-s) = ∫ t in Ioo a b, f t := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr (neg_le_neg hba)), Ioo_eq_empty (not_lt.mpr hba),
      setIntegral_empty, setIntegral_empty]
  · rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (neg_le_neg hab.le),
      ← intervalIntegral.integral_of_le hab.le]
    simp [intervalIntegral.integral_comp_neg]

private lemma integrableOn_comp_neg_Ioo {a b : ℝ} {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo a b)) :
    IntegrableOn (fun s ↦ v (-s)) (Ioo (-b) (-a)) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr (neg_le_neg hba))]
    exact integrableOn_empty
  · have hint : IntervalIntegrable v volume a b := by
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_le_neg hab.le)).mp
      (intervalIntegrable_comp_neg hint)

/-- Piecewise-linear trapezoid time cutoff supported on `[t₁ - ε, t₂ + ε]` (`t₁ ≤ t₂`, `0 < ε`),
equal to `1` on `[t₁, t₂]` and ramping linearly on `[t₁ - ε, t₁]` and `[t₂, t₂ + ε]`. -/
def timeTrapezoid (t₁ t₂ ε t : ℝ) : ℝ :=
  max 0 (min 1 (min (1 + (t - t₁) / ε) (1 - (t - t₂) / ε)))

theorem timeTrapezoid_def (t₁ t₂ ε t : ℝ) :
    timeTrapezoid t₁ t₂ ε t = max 0 (min 1 (min (1 + (t - t₁) / ε) (1 - (t - t₂) / ε))) := by
  rfl

/-- Nonnegativity `0 ≤ timeTrapezoid t₁ t₂ ε t`. -/
theorem timeTrapezoid_nonneg (t₁ t₂ ε t : ℝ) : 0 ≤ timeTrapezoid t₁ t₂ ε t :=
  le_max_left _ _

/-- Upper bound `timeTrapezoid t₁ t₂ ε t ≤ 1`. -/
theorem timeTrapezoid_le_one (t₁ t₂ ε t : ℝ) : timeTrapezoid t₁ t₂ ε t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- Continuity of `timeTrapezoid t₁ t₂ ε`. -/
theorem continuous_timeTrapezoid (t₁ t₂ ε : ℝ) : Continuous (timeTrapezoid t₁ t₂ ε) := by
  unfold timeTrapezoid
  fun_prop

/-- Global `ε⁻¹`-Lipschitz continuity of `timeTrapezoid t₁ t₂ ε` for `0 < ε`. -/
theorem lipschitzWith_timeTrapezoid (t₁ t₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩ (timeTrapezoid t₁ t₂ ε) := by
  let K : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩
  have hL : LipschitzWith K (fun t ↦ 1 + (t - t₁) / ε) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, show 1 + (x - t₁) / ε - (1 + (y - t₁) / ε) = ε⁻¹ * (x - y) by
      ring, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    exact le_rfl
  have hR : LipschitzWith K (fun t ↦ 1 - (t - t₂) / ε) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, show 1 - (x - t₂) / ε - (1 - (y - t₂) / ε) = -(ε⁻¹ * (x - y))
      by ring, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    exact le_rfl
  exact ((LipschitzWith.const 0).max ((LipschitzWith.const 1).min (hL.min hR))).weaken (max_le
    zero_le (max_le zero_le (max_le le_rfl le_rfl)))

/-- Vanishing of `timeTrapezoid t₁ t₂ ε` on `(-∞, t₁ - ε]` for `0 < ε`. -/
theorem timeTrapezoid_of_le_sub {t₁ t₂ ε t : ℝ} (hε : 0 < ε) (ht : t ≤ t₁ - ε) :
    timeTrapezoid t₁ t₂ ε t = 0 := by
  have hL : 1 + (t - t₁) / ε ≤ 0 := by
    rw [show 1 + (t - t₁) / ε = (t - (t₁ - ε)) / ε by field_simp [hε.ne']; ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hL))

/-- Vanishing of `timeTrapezoid t₁ t₂ ε` on `[t₂ + ε, ∞)` for `0 < ε`. -/
theorem timeTrapezoid_of_add_le {t₁ t₂ ε t : ℝ} (hε : 0 < ε) (ht : t₂ + ε ≤ t) :
    timeTrapezoid t₁ t₂ ε t = 0 := by
  have hR : 1 - (t - t₂) / ε ≤ 0 := by
    rw [show 1 - (t - t₂) / ε = (t₂ + ε - t) / ε by field_simp [hε.ne']; ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans hR))

/-- Left linear ramp formula of `timeTrapezoid t₁ t₂ ε` on `[t₁ - ε, t₁]`. -/
theorem timeTrapezoid_of_mem_Icc_left {t₁ t₂ ε t : ℝ} (ht₁₂ : t₁ ≤ t₂) (hε : 0 < ε)
    (ht : t ∈ Icc (t₁ - ε) t₁) : timeTrapezoid t₁ t₂ ε t = 1 + (t - t₁) / ε := by
  have h0 : 0 ≤ 1 + (t - t₁) / ε := by
    rw [show 1 + (t - t₁) / ε = (t - (t₁ - ε)) / ε by field_simp [hε.ne']; ring]
    exact div_nonneg (by linarith [ht.1]) hε.le
  have h1 : 1 + (t - t₁) / ε ≤ 1 := by
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) hε.le]
  have hR : 1 ≤ 1 - (t - t₂) / ε := by
    linarith [div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2, ht₁₂] : t - t₂ ≤ 0) hε.le]
  rw [timeTrapezoid_def, min_eq_left (h1.trans hR), min_eq_right h1, max_eq_right h0]

/-- Plateau value `timeTrapezoid t₁ t₂ ε t = 1` on `[t₁, t₂]` for `0 < ε`. -/
theorem timeTrapezoid_of_mem_Icc {t₁ t₂ ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc t₁ t₂) :
    timeTrapezoid t₁ t₂ ε t = 1 := by
  have hL : 1 ≤ 1 + (t - t₁) / ε := by linarith [div_nonneg (sub_nonneg.mpr ht.1) hε.le]
  have hR : 1 ≤ 1 - (t - t₂) / ε := by
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) hε.le]
  rw [timeTrapezoid_def, min_eq_left (le_min hL hR), max_eq_right zero_le_one]

/-- Right linear ramp formula of `timeTrapezoid t₁ t₂ ε` on `[t₂, t₂ + ε]`. -/
theorem timeTrapezoid_of_mem_Icc_right {t₁ t₂ ε t : ℝ} (ht₁₂ : t₁ ≤ t₂) (hε : 0 < ε)
    (ht : t ∈ Icc t₂ (t₂ + ε)) : timeTrapezoid t₁ t₂ ε t = 1 - (t - t₂) / ε := by
  have h0 : 0 ≤ 1 - (t - t₂) / ε := by
    rw [show 1 - (t - t₂) / ε = (t₂ + ε - t) / ε by field_simp [hε.ne']; ring]
    exact div_nonneg (by linarith [ht.2]) hε.le
  have h1 : 1 - (t - t₂) / ε ≤ 1 := by linarith [div_nonneg (sub_nonneg.mpr ht.1) hε.le]
  have hL : 1 ≤ 1 + (t - t₁) / ε := by
    linarith [div_nonneg (by linarith [ht₁₂, ht.1] : 0 ≤ t - t₁) hε.le]
  rw [timeTrapezoid_def, min_eq_right (h1.trans hL), min_eq_right h1, max_eq_right h0]

/-- Support enclosure `support (timeTrapezoid t₁ t₂ ε) ⊆ [t₁ - ε, t₂ + ε]` for `0 < ε`. -/
theorem support_timeTrapezoid_subset {t₁ t₂ ε : ℝ} (hε : 0 < ε) :
    Function.support (timeTrapezoid t₁ t₂ ε) ⊆ Icc (t₁ - ε) (t₂ + ε) := fun _ ht ↦
  ⟨le_of_not_gt fun hlt ↦ Function.mem_support.mp ht (timeTrapezoid_of_le_sub hε hlt.le),
    le_of_not_gt fun hgt ↦ Function.mem_support.mp ht (timeTrapezoid_of_add_le hε hgt.le)⟩

/-! ### 2. Trapezoid limit and Caccioppoli passage bounds -/

private lemma tendsto_inv_integral_Ioo_right {a b t₀ : ℝ} {F : ℝ → ℝ}
    (hF : IntegrableOn F (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b) (hcont : ContinuousAt F t₀) :
    Tendsto (fun ε ↦ ε⁻¹ * ∫ s in Ioo t₀ (t₀ + ε), F s) (𝓝[>] 0) (𝓝 (F t₀)) := by
  have hab : a ≤ b := (ht₀.1.trans ht₀.2).le
  have hd : HasDerivAt (fun u ↦ ∫ s in a..u, F s) (F t₀) ((0 : ℝ) + t₀) := by
    simpa only [zero_add] using intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_of_integrableOn_Ioo hF (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self ht₀))
      ⟨Ioo a b, Ioo_mem_nhds ht₀.1 ht₀.2, hF.aestronglyMeasurable⟩ hcont
  have hslope := (hd.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const t₀)).tendsto_slope_zero_right
  simp only [zero_add, mul_one, Function.comp_apply, smul_eq_mul] at hslope
  refine hslope.congr' (eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr ht₀.2)) fun ε hε ↦ ?_)
  dsimp only
  rw [add_comm ε t₀, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [hε.1]),
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_integrableOn_Ioo hF (left_mem_Icc.mpr hab)
        ⟨by linarith [ht₀.1, hε.1], by linarith [hε.2]⟩)
      (intervalIntegrable_of_integrableOn_Ioo hF (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self ht₀))]

private lemma tendsto_inv_integral_Ioo_left {a b t₀ : ℝ} {F : ℝ → ℝ}
    (hF : IntegrableOn F (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b) (hcont : ContinuousAt F t₀) :
    Tendsto (fun ε ↦ ε⁻¹ * ∫ s in Ioo (t₀ - ε) t₀, F s) (𝓝[>] 0) (𝓝 (F t₀)) := by
  have hneg : -t₀ ∈ Ioo (-b) (-a) := ⟨neg_lt_neg ht₀.2, neg_lt_neg ht₀.1⟩
  have hc : ContinuousAt F (- -t₀) := by rwa [neg_neg]
  have h := tendsto_inv_integral_Ioo_right (F := fun s ↦ F (-s)) (integrableOn_comp_neg_Ioo hF)
    hneg (hc.comp continuous_neg.continuousAt)
  rw [neg_neg] at h
  refine h.congr fun ε ↦ ?_
  rw [← setIntegral_comp_neg_Ioo (t₀ - ε) t₀ F, show -(t₀ - ε) = -t₀ + ε by ring]

/-- Limit as `ε → 0⁺` of the trapezoid-weighted derivative integral at continuity points
`t₁ < t₂` of `ζ * f`. -/
theorem tendsto_neg_integral_deriv_mul_timeTrapezoid {a b t₁ t₂ : ℝ} (hat₁ : a < t₁)
    (ht₁₂ : t₁ < t₂) (ht₂b : t₂ < b) {ζ f : ℝ → ℝ} (hζ : ContDiffOn ℝ 1 ζ (Icc a b))
    (hf : IntegrableOn f (Ioo a b)) (ht₁ : ContinuousAt (fun t ↦ ζ t * f t) t₁)
    (ht₂ : ContinuousAt (fun t ↦ ζ t * f t) t₂) :
    Tendsto (fun ε ↦ -(∫ t in Ioo a b, deriv (fun s ↦ ζ s * timeTrapezoid t₁ t₂ ε s) t * f t))
      (𝓝[>] 0) (𝓝 (ζ t₂ * f t₂ - ζ t₁ * f t₁ - ∫ t in Ioo t₁ t₂, deriv ζ t * f t)) := by
  have hab : a < b := (hat₁.trans ht₁₂).trans ht₂b
  have hζf_int := integrableOn_continuousOn_mul_Ioo hζ.continuousOn hf
  have hdζ_eq (t : ℝ) (ht : t ∈ Ioo a b) : deriv ζ t = derivWithin ζ (Icc a b) t :=
    (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
  have hdζf_int : IntegrableOn (fun t ↦ deriv ζ t * f t) (Ioo a b) := IntegrableOn.congr_fun
    (integrableOn_continuousOn_mul_Ioo (hζ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
      hf) (fun t ht ↦ by rw [hdζ_eq t ht]) measurableSet_Ioo
  have hmid : Tendsto (fun ε ↦ ∫ t in Ioo a b, timeTrapezoid t₁ t₂ ε t * (deriv ζ t * f t))
      (𝓝[>] 0) (𝓝 (∫ t in Ioo t₁ t₂, deriv ζ t * f t)) := by
    rw [show ∫ t in Ioo t₁ t₂, deriv ζ t * f t =
        ∫ t in Ioo a b, (Ioo t₁ t₂).indicator (fun t ↦ deriv ζ t * f t) t by
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo hat₁.le ht₂b.le)]]
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ |deriv ζ t * f t|) ?_ ?_
      hdζf_int.abs ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact (((continuous_timeTrapezoid t₁ t₂ ε).continuousOn.aestronglyMeasurable
        measurableSet_Ioo).mul hdζf_int.aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (timeTrapezoid_nonneg t₁ t₂ ε t)]
      exact mul_le_of_le_one_left (abs_nonneg _) (timeTrapezoid_le_one t₁ t₂ ε t)
    · filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ t : ℝ, t ≠ t₁),
        ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ t : ℝ, t ≠ t₂)] with t htne1 htne2
      rcases lt_or_gt_of_ne htne1 with hlt1 | hgt1
      · simp only [indicator_of_notMem (fun h : t ∈ Ioo t₁ t₂ ↦ hlt1.not_gt h.1)]
        exact tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hlt1))
          fun ε hε ↦ by
            dsimp only
            rw [timeTrapezoid_of_le_sub hε.1 (by linarith [hε.2]), zero_mul])
      · rcases lt_or_gt_of_ne htne2 with hlt2 | hgt2
        · have hmem : t ∈ Ioo t₁ t₂ := ⟨hgt1, hlt2⟩
          simp only [indicator_of_mem hmem]
          exact tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ by
            dsimp only
            rw [timeTrapezoid_of_mem_Icc (mem_Ioi.mp hε) ⟨hgt1.le, hlt2.le⟩, one_mul])
        · simp only [indicator_of_notMem (fun h : t ∈ Ioo t₁ t₂ ↦ hgt2.not_gt h.2)]
          exact tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hgt2))
            fun ε hε ↦ by
              dsimp only
              rw [timeTrapezoid_of_add_le hε.1 (by linarith [hε.2]), zero_mul])
  have hleft := tendsto_inv_integral_Ioo_left hζf_int ⟨hat₁, ht₁₂.trans ht₂b⟩ ht₁
  have hright := tendsto_inv_integral_Ioo_right hζf_int ⟨hat₁.trans ht₁₂, ht₂b⟩ ht₂
  refine ((hright.sub hleft).sub hmid).congr' ?_
  let ε₀ := min (t₁ - a) (min (t₂ - t₁) (b - t₂))
  have hε₀ : 0 < ε₀ := lt_min (sub_pos.mpr hat₁) (lt_min (sub_pos.mpr ht₁₂) (sub_pos.mpr ht₂b))
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε1 : ε < t₁ - a := hε.2.trans_le (min_le_left _ _)
  have hε2 : ε < t₂ - t₁ := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε < b - t₂ := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let iL := (Ioo (t₁ - ε) t₁).indicator fun t ↦ ζ t * f t
  let iR := (Ioo t₂ (t₂ + ε)).indicator fun t ↦ ζ t * f t
  have hiL : IntegrableOn iL (Ioo a b) := hζf_int.indicator measurableSet_Ioo
  have hiR : IntegrableOn iR (Ioo a b) := hζf_int.indicator measurableSet_Ioo
  have hiM := integrableOn_continuousOn_mul_Ioo (continuous_timeTrapezoid t₁ t₂ ε).continuousOn
    hdζf_int
  have hae_eq : (fun t ↦ deriv (fun s ↦ ζ s * timeTrapezoid t₁ t₂ ε s) t * f t)
      =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ timeTrapezoid t₁ t₂ ε t * (deriv ζ t * f t) + ε⁻¹ * iL t - ε⁻¹ * iR t := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have hne (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := ae_iff.mpr (by simp)
    filter_upwards [hne (t₁ - ε), hne t₁, hne t₂, hne (t₂ + ε)] with t hn1 hn2 hn3 hn4 ht_mem
    have hdζ_at : HasDerivAt ζ (deriv ζ t) t := ((hζ.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds ht_mem.1 ht_mem.2)).hasDerivAt
    have hprod_deriv {c : ℝ} (hdψ : HasDerivAt (timeTrapezoid t₁ t₂ ε) c t) :
        deriv (fun s ↦ ζ s * timeTrapezoid t₁ t₂ ε s) t =
          deriv ζ t * timeTrapezoid t₁ t₂ ε t + ζ t * c := (hdζ_at.mul hdψ).deriv
    have hconst {c : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t)
        (hval : ∀ s ∈ U, timeTrapezoid t₁ t₂ ε s = c) :
        HasDerivAt (timeTrapezoid t₁ t₂ ε) 0 t :=
      (hasDerivAt_const t c).congr_of_eventuallyEq (eventually_of_mem hU hval)
    rcases lt_or_gt_of_ne hn1 with hlt1 | hgt1
    · rw [hprod_deriv (hconst (Iio_mem_nhds hlt1) fun s hs ↦ timeTrapezoid_of_le_sub hε_pos
        (le_of_lt hs)), timeTrapezoid_of_le_sub hε_pos hlt1.le]
      simp [iL, iR, show t ∉ Ioo (t₁ - ε) t₁ from fun h ↦ hlt1.not_gt h.1,
        show t ∉ Ioo t₂ (t₂ + ε) from fun h ↦ by linarith [h.1]]
    · rcases lt_or_gt_of_ne hn2 with hlt2 | hgt2
      · have hlin : HasDerivAt (fun s ↦ 1 + (s - t₁) / ε) ε⁻¹ t := by
          simpa using (((hasDerivAt_id' t).sub_const t₁).div_const ε).const_add 1
        have hdψ := hlin.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hgt1 hlt2) fun s hs
          ↦ timeTrapezoid_of_mem_Icc_left ht₁₂.le hε_pos ⟨hs.1.le, hs.2.le⟩)
        have hm : t ∈ Ioo (t₁ - ε) t₁ := ⟨hgt1, hlt2⟩
        have hnm : t ∉ Ioo t₂ (t₂ + ε) := fun h ↦ by linarith [h.1]
        rw [hprod_deriv hdψ]
        dsimp only [iL, iR]
        rw [indicator_of_mem hm, indicator_of_notMem hnm]
        ring
      · rcases lt_or_gt_of_ne hn3 with hlt3 | hgt3
        · rw [hprod_deriv (hconst (Ioo_mem_nhds hgt2 hlt3) fun s hs ↦ timeTrapezoid_of_mem_Icc
            hε_pos ⟨hs.1.le, hs.2.le⟩)]
          dsimp only [iL, iR]
          rw [indicator_of_notMem (fun h : t ∈ Ioo (t₁ - ε) t₁ ↦ hgt2.not_gt h.2),
            indicator_of_notMem (fun h : t ∈ Ioo t₂ (t₂ + ε) ↦ hlt3.not_gt h.1)]
          ring
        · rcases lt_or_gt_of_ne hn4 with hlt4 | hgt4
          · have hlin : HasDerivAt (fun s ↦ 1 - (s - t₂) / ε) (-ε⁻¹) t :=
              (((hasDerivAt_id' t).sub_const t₂).div_const ε).const_sub 1 |>.congr_deriv (by ring)
            have hdψ := hlin.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hgt3 hlt4) fun s
              hs ↦ timeTrapezoid_of_mem_Icc_right ht₁₂.le hε_pos ⟨hs.1.le, hs.2.le⟩)
            have hnm : t ∉ Ioo (t₁ - ε) t₁ := fun h ↦ by linarith [h.2]
            have hm : t ∈ Ioo t₂ (t₂ + ε) := ⟨hgt3, hlt4⟩
            rw [hprod_deriv hdψ]
            dsimp only [iL, iR]
            rw [indicator_of_notMem hnm, indicator_of_mem hm]
            ring
          · rw [hprod_deriv (hconst (Ioi_mem_nhds hgt4) fun s hs ↦ timeTrapezoid_of_add_le hε_pos
              (le_of_lt hs)), timeTrapezoid_of_add_le hε_pos hgt4.le]
            simp [iL, iR, show t ∉ Ioo (t₁ - ε) t₁ from fun h ↦ by linarith [h.2],
              show t ∉ Ioo t₂ (t₂ + ε) from fun h ↦ hgt4.not_gt h.2]
  rw [setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hae_eq),
    setIntegral_add_sub hiM (hiL.const_mul ε⁻¹) (hiR.const_mul ε⁻¹), integral_const_mul,
    integral_const_mul, integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo (by linarith) (by linarith)),
    inter_eq_self_of_subset_left (Ioo_subset_Ioo (by linarith) (by linarith))]
  ring

private lemma monotone_of_subgradient_aux {G g : ℝ → ℝ}
    (hsub : ∀ r s, G r - G s ≤ g r * (r - s)) : Monotone g := by
  intro r s hrs
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · exact le_rfl
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      (by linarith [hsub s r, hsub r s] : 0 ≤ (g s - g r) * (s - r)) (sub_pos.mpr hlt))

private lemma abs_apply_le_of_monotone_aux {g : ℝ → ℝ} (hg : Monotone g) {x a b : ℝ} (hax : a ≤ x)
    (hxb : x ≤ b) : |g x| ≤ max |g a| |g b| :=
  abs_le.mpr ⟨by linarith [hg hax, neg_abs_le (g a), le_max_left |g a| |g b|],
    by linarith [hg hxb, le_abs_self (g b), le_max_right |g a| |g b|]⟩

private lemma continuous_of_subgradient_aux {G g : ℝ → ℝ}
    (hsub : ∀ r s, G r - G s ≤ g r * (r - s)) : Continuous G := by
  have hmono := monotone_of_subgradient_aux hsub
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L := max |g (x₀ - 1)| |g (x₀ + 1)| + 1
  have hL : 0 < L := by positivity
  refine ⟨min 1 (ε / L), lt_min one_pos (div_pos hε hL), fun {x} hx ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hx_le := abs_le.mp (hx.le.trans (min_le_left _ _))
  have hgx := abs_apply_le_of_monotone_aux hmono (by linarith [hx_le.1] : x₀ - 1 ≤ x)
    (by linarith [hx_le.2] : x ≤ x₀ + 1)
  have hgx₀ := abs_apply_le_of_monotone_aux hmono (sub_le_self x₀ zero_le_one)
    (le_add_of_nonneg_right zero_le_one)
  have hub₁ : G x - G x₀ ≤ L * |x - x₀| :=
    (hsub x x₀).trans ((le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (x - x₀)]))
  have hub₂ : G x₀ - G x ≤ L * |x - x₀| := (hsub x₀ x).trans ((le_abs_self _).trans
    (by rw [abs_mul, abs_sub_comm]; nlinarith [abs_nonneg (x - x₀)]))
  exact (abs_sub_le_iff.mpr ⟨hub₁, hub₂⟩).trans_lt ((lt_div_iff₀' hL).mp (hx.trans_le (min_le_right
    _ _)))

private lemma integrableOn_comp_of_bdd_aux {a b M : ℝ} {v F : ℝ → ℝ} (hF : Continuous F)
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo a b)))
    (hv_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), |v t| ≤ M) :
    IntegrableOn (F ∘ v) (Ioo a b) := by
  let M₀ := max M 0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF.continuousOn (s := Icc (-M₀) M₀))
  refine IntegrableOn.congr_fun ((integrableOn_const_Ioo a b 1).bdd_mul (c := C)
    (hF.comp_aestronglyMeasurable hv_meas) ?_) (fun t _ ↦ mul_one (F (v t))) measurableSet_Ioo
  filter_upwards [hv_bdd] with t ht
  exact hC (v t) (abs_le.mp (ht.trans (le_max_left M 0)))

/-- Combined `h → 0⁺` and `ε → 0⁺` Caccioppoli convex-primitive lower bound at continuity points
`t₁ < t₂` of `t ↦ ζ t * G (v t)`, allowing an `ε`-dependent upper bound `L_fn ε → L`. -/
theorem sub_sub_integral_deriv_mul_le_of_tendsto {a b t₁ t₂ k M L : ℝ} (hat₁ : a < t₁)
    (ht₁₂ : t₁ < t₂) (ht₂b : t₂ < b) {G g v ζ L_fn : ℝ → ℝ} (hGk : G k = 0)
    (hsub : ∀ r s, G r - G s ≤ g r * (r - s))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo a b)))
    (hv_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), |v t| ≤ M)
    (hζ_c1 : ContDiffOn ℝ 1 ζ (Icc a b)) (hζ_nonneg : ∀ t ∈ Ioo a b, 0 ≤ ζ t)
    (ht₁ : ContinuousAt (fun t ↦ ζ t * G (v t)) t₁)
    (ht₂ : ContinuousAt (fun t ↦ ζ t * G (v t)) t₂)
    (hL_lim : Tendsto L_fn (𝓝[>] 0) (𝓝 L))
    (hL : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] 0,
      ∫ t in Ioo a b, (ζ t * timeTrapezoid t₁ t₂ ε t) *
        (h⁻¹ * (v t - expTimeMollifier h a v t)) * g (v t) ≤ L_fn ε) :
    ζ t₂ * G (v t₂) - ζ t₁ * G (v t₁) - ∫ t in Ioo t₁ t₂, deriv ζ t * G (v t) ≤ L := by
  have hab : a < b := (hat₁.trans ht₁₂).trans ht₂b
  have hGv_int := integrableOn_comp_of_bdd_aux (continuous_of_subgradient_aux hsub) hv_meas hv_bdd
  obtain ⟨Kζ, hKζ⟩ := hζ_c1.exists_lipschitzOnWith (by decide) (convex_Icc a b) isCompact_Icc
  obtain ⟨Cζ, hCζ⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ_c1.continuousOn
  have hCζ0 : 0 ≤ Cζ := (norm_nonneg (ζ a)).trans (hCζ a (left_mem_Icc.mpr hab.le))
  let δ₀ := min ((t₁ - a) / 2) ((b - t₂) / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos (sub_pos.mpr hat₁)) (half_pos (sub_pos.mpr ht₂b))
  refine le_of_tendsto_of_tendsto (tendsto_neg_integral_deriv_mul_timeTrapezoid hat₁ ht₁₂ ht₂b hζ_c1
    hGv_int ht₁ ht₂) hL_lim ?_
  filter_upwards [hL, Ioo_mem_nhdsGT hδ₀] with ε hhL hε
  have hε_pos : 0 < ε := hε.1
  let K : ℝ≥0 := ⟨(Kζ : ℝ) + Cζ * ε⁻¹, by positivity⟩
  have hlip_prod : LipschitzOnWith K (fun t ↦ ζ t * timeTrapezoid t₁ t₂ ε t) (Icc a b) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simp only [Real.dist_eq]
      have hψ := (lipschitzWith_timeTrapezoid t₁ t₂ hε_pos).dist_le_mul x y
      simp only [Real.dist_eq] at hψ
      have hζ_xy := hKζ.dist_le_mul x hx y hy
      rw [Real.dist_eq, Real.dist_eq] at hζ_xy
      have hψ_le : |timeTrapezoid t₁ t₂ ε x| ≤ 1 := by
        rw [abs_of_nonneg (timeTrapezoid_nonneg _ _ _ _)]
        exact timeTrapezoid_le_one _ _ _ _
      have hζ_le : |ζ y| ≤ Cζ := Real.norm_eq_abs (ζ y) ▸ hCζ y hy
      rw [show ζ x * timeTrapezoid t₁ t₂ ε x - ζ y * timeTrapezoid t₁ t₂ ε y =
        (ζ x - ζ y) * timeTrapezoid t₁ t₂ ε x +
          ζ y * (timeTrapezoid t₁ t₂ ε x - timeTrapezoid t₁ t₂ ε y) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      refine (add_le_add (mul_le_mul hζ_xy hψ_le (abs_nonneg _) (mul_nonneg (NNReal.coe_nonneg Kζ)
        (abs_nonneg _))) (mul_le_mul hζ_le hψ (abs_nonneg _) hCζ0)).trans (le_of_eq (by
        change (Kζ : ℝ) * |x - y| * 1 + Cζ * (ε⁻¹ * |x - y|) = ((Kζ : ℝ) + Cζ * ε⁻¹) * |x - y|
        ring))
  have hsupp_prod : Function.support (fun t ↦ ζ t * timeTrapezoid t₁ t₂ ε t) ⊆
      Icc (a + δ₀) (b - δ₀) := fun t ht ↦ by
    have ht' := support_timeTrapezoid_subset hε_pos (Function.support_mul_subset_right _ _ ht)
    exact ⟨by linarith [ht'.1, hε.2, min_le_left ((t₁ - a) / 2) ((b - t₂) / 2)],
      by linarith [ht'.2, hε.2, min_le_right ((t₁ - a) / 2) ((b - t₂) / 2)]⟩
  exact neg_integral_deriv_mul_le_of_lipschitzOnWith (G := G) (g := g) (v := v) hab hδ₀ hGk hsub
    hv_meas hv_bdd hlip_prod (fun t ht ↦ mul_nonneg (hζ_nonneg t ht) (timeTrapezoid_nonneg _ _ _ _))
    hsupp_prod hhL

/-- Combined `h → 0⁺` and `ε → 0⁺` Caccioppoli convex-primitive lower bound at continuity points
`t₁ < t₂` of `t ↦ ζ t * G (v t)`. -/
theorem sub_sub_integral_deriv_mul_le {a b t₁ t₂ k M L : ℝ} (hat₁ : a < t₁) (ht₁₂ : t₁ < t₂)
    (ht₂b : t₂ < b) {G g v ζ : ℝ → ℝ} (hGk : G k = 0)
    (hsub : ∀ r s, G r - G s ≤ g r * (r - s))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo a b)))
    (hv_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), |v t| ≤ M)
    (hζ_c1 : ContDiffOn ℝ 1 ζ (Icc a b)) (hζ_nonneg : ∀ t ∈ Ioo a b, 0 ≤ ζ t)
    (ht₁ : ContinuousAt (fun t ↦ ζ t * G (v t)) t₁)
    (ht₂ : ContinuousAt (fun t ↦ ζ t * G (v t)) t₂)
    (hL : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] 0,
      ∫ t in Ioo a b, (ζ t * timeTrapezoid t₁ t₂ ε t) *
        (h⁻¹ * (v t - expTimeMollifier h a v t)) * g (v t) ≤ L) :
    ζ t₂ * G (v t₂) - ζ t₁ * G (v t₁) - ∫ t in Ioo t₁ t₂, deriv ζ t * G (v t) ≤ L :=
  sub_sub_integral_deriv_mul_le_of_tendsto hat₁ ht₁₂ ht₂b hGk hsub hv_meas hv_bdd hζ_c1 hζ_nonneg
    ht₁ ht₂ tendsto_const_nhds hL

/-- Unweighted (`ζ = 1`) Caccioppoli convex-primitive increment bound `G (v t₂) - G (v t₁) ≤ L`
at continuity points `t₁ < t₂` of `t ↦ G (v t)`. -/
theorem sub_le_of_timeTrapezoid_eventually_le {a b t₁ t₂ k M L : ℝ} (hat₁ : a < t₁)
    (ht₁₂ : t₁ < t₂) (ht₂b : t₂ < b) {G g v : ℝ → ℝ} (hGk : G k = 0)
    (hsub : ∀ r s, G r - G s ≤ g r * (r - s))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo a b)))
    (hv_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), |v t| ≤ M)
    (ht₁ : ContinuousAt (fun t ↦ G (v t)) t₁) (ht₂ : ContinuousAt (fun t ↦ G (v t)) t₂)
    (hL : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] 0,
      ∫ t in Ioo a b, timeTrapezoid t₁ t₂ ε t *
        (h⁻¹ * (v t - expTimeMollifier h a v t)) * g (v t) ≤ L) :
    G (v t₂) - G (v t₁) ≤ L := by
  have h := sub_sub_integral_deriv_mul_le hat₁ ht₁₂ ht₂b hGk hsub hv_meas hv_bdd (ζ := fun _ ↦ 1)
    contDiffOn_const (fun _ _ ↦ zero_le_one) (by simpa using ht₁) (by simpa using ht₂)
    (by simpa using hL)
  simpa [deriv_const] using h

/-! ### 3. Non-vacuity witness on `(0, 1)` -/

/-- Active witness on `(0, 1)` for `sub_le_of_timeTrapezoid_eventually_le` with `v t = t`,
convex primitive `G r = r² / 2`, subgradient `g r = r`, `k = 0`, `t₁ = 1 / 4`, `t₂ = 3 / 4`, and
strictly positive energy increment `G (v t₂) - G (v t₁) = 1 / 4 > 0`. -/
theorem exists_convex_time_deriv_witness_on_unit_interval :
    ∃ (G g v : ℝ → ℝ) (L : ℝ),
      G 0 = 0 ∧ (∀ r, 0 ≤ G r) ∧ (∀ r s, G r - G s ≤ g r * (r - s)) ∧
        AEStronglyMeasurable v (volume.restrict (Ioo 0 1)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 1), |v t| ≤ 1) ∧
        (∀ᶠ ε in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] 0,
          ∫ t in Ioo 0 1, timeTrapezoid (1 / 4) (3 / 4) ε t *
            (h⁻¹ * (v t - expTimeMollifier h 0 v t)) * g (v t) ≤ L) ∧
        0 < G (v (3 / 4)) - G (v (1 / 4)) ∧ G (v (3 / 4)) - G (v (1 / 4)) ≤ L := by
  refine ⟨fun r ↦ r ^ 2 / 2, fun r ↦ r, fun t ↦ t, 1, by norm_num, fun r ↦ by positivity,
    fun r s ↦ by dsimp; nlinarith [sq_nonneg (r - s)],
    measurable_id.aestronglyMeasurable, ?_, ?_, by norm_num, by norm_num⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
  · refine Eventually.of_forall fun ε ↦ ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    replace hh : 0 < h := mem_Ioi.mp hh
    have hdiff_eq (t : ℝ) : h⁻¹ * (t - expTimeMollifier h 0 (fun s ↦ s) t) =
        1 - Real.exp (-t / h) := by
      have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u ↦ (u - h) * Real.exp ((u - t) / h))
          (h⁻¹ * Real.exp ((s - t) / h) * s) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun u ↦ (u - t) / h) h⁻¹ s := by
          simpa using ((hasDerivAt_id' s).sub_const t).div_const h
        exact (((hasDerivAt_id' s).sub_const h).mul hlin.exp).congr_deriv
          (by field_simp [hh.ne']; ring)
      have heval : expTimeMollifier h 0 (fun s ↦ s) t = t - h + h * Real.exp (-t / h) := by
        rw [expTimeMollifier_def, ← intervalIntegral.integral_const_mul,
          (intervalIntegral.integral_congr fun _ _ ↦ by ring :
            ∫ s in 0..t, h⁻¹ * (Real.exp ((s - t) / h) * s) =
              ∫ s in 0..t, h⁻¹ * Real.exp ((s - t) / h) * s),
          intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (Continuous.intervalIntegrable (by fun_prop) 0 t)]
        simp only [sub_self, zero_div, Real.exp_zero, mul_one, zero_sub, neg_mul]
        ring
      rw [heval]
      field_simp [hh.ne']
      ring
    simp only [hdiff_eq]
    refine (setIntegral_mono_on (integrableOn_Ioo_of_continuous (((continuous_timeTrapezoid _ _
      _).mul (by fun_prop)).mul continuous_id) 0 1) (integrableOn_const_Ioo 0 1 1) measurableSet_Ioo
      fun t ht ↦ ?_).trans (by simp)
    have h0 : 0 ≤ 1 - Real.exp (-t / h) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hh.le))
    have hψ0 := timeTrapezoid_nonneg (1 / 4) (3 / 4) ε t
    exact (mul_le_of_le_one_right (mul_nonneg hψ0 h0) ht.2.le).trans ((mul_le_of_le_one_right hψ0
      (sub_le_self 1 (Real.exp_pos _).le)).trans (timeTrapezoid_le_one _ _ _ _))

end PaperLib.PDE
