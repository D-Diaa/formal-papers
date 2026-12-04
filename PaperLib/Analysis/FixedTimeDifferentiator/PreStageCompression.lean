/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FixedTimeDifferentiator.HomogeneousPreStage

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Pre-Stage Carathéodory Existence and Uniform Switching-Time Compression

Global forward Carathéodory existence on `[0, Tu]` and initial-state-independent switching-time
compression for the positive-degree homogeneous pre-stage of the Angulo–Moreno–Fridman uniform
differentiator in `ODE`:

1. **Clamped Carathéodory existence on `[0, Tu]`** (`ODE.exists_preStageAlphaBar_and_compression`):
   wrapping the implicit homogeneous Lyapunov function `V` from `ODE.exists_preStageLyapunov` inside
   the globally $C^1$ deadzone square $U(x) = \frac{1}{2}\max(0, V(x) - \frac{1}{2})^2$ yields an
   a priori sublevel bound along clamped Carathéodory solutions on `[0, Tu]`, ensuring the clamp
   never activates and producing unconditional forward solutions from every initial state
   `z₀ : Fin m → ℝ`.
2. **Initial-state-independent switching-time compression**
   (`ODE.exists_preStageAlphaBar_and_compression`,
   `ODE.exists_preStageAlphaBar_noiseless_witness`):
   superlinear homogeneous dissipation $\dot{V} \le -\frac{c_0}{2} V^{1 + \alpha / m}$ above an
   explicit signal/noise threshold forces every Filippov solution on `[0, Tu]` into an explicit
   `z₀`-independent error box `|z Tu i - y^(i)(Tu)| ≤ rSwitch η i` at `t = Tu`.

## Main declarations

- `ODE.exists_preStageAlphaBar_and_compression`,
  `ODE.exists_preStageAlphaBar_noiseless_witness`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology

namespace ODE

open PaperLib.ODE

/-! ## 1. Truncated Lyapunov Regularity and Signal-Jet Differentiation Helpers -/

section Helpers

private lemma ae_ne_point (c a b : ℝ) : ∀ᵐ t ∂(volume.restrict (Icc a b)), t ≠ c :=
  (ae_restrict_iff' measurableSet_Icc).mpr <|
    (show ∀ᵐ t : ℝ, t ≠ c by simp [ae_iff, measure_singleton]).mono fun _ h _ ↦ h

private lemma abs_max_sub_max_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  rw [abs_le]; have hxy := abs_le.mp (le_rfl : |x - y| ≤ |x - y|)
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · simp only [max_eq_right hx, max_eq_right hy]; exact hxy
  · rw [max_eq_right hx, max_eq_left hy]; constructor <;> linarith [abs_nonneg (x - y)]
  · rw [max_eq_left hx, max_eq_right hy]; constructor <;> linarith [abs_nonneg (x - y)]
  · rw [max_eq_left hx, max_eq_left hy, sub_self]; constructor <;> linarith [abs_nonneg (x - y)]

private lemma abs_min_sub_min_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  have h1 : min c x = -max (-c) (-x) := (le_total c x).elim
    (fun h ↦ by rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg])
    (fun h ↦ by rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg])
  have h2 : min c y = -max (-c) (-y) := (le_total c y).elim
    (fun h ↦ by rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg])
    (fun h ↦ by rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg])
  rw [h1, h2, show -max (-c) (-x) - -max (-c) (-y) = -(max (-c) (-x) - max (-c) (-y)) by ring,
    abs_neg]
  exact (abs_max_sub_max_le (-c) (-x) (-y)).trans_eq
    (by rw [show -x - -y = -(x - y) by ring, abs_neg])

private lemma abs_deriv_le_of_lipschitzWith_real {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : LipschitzWith L.toNNReal g) (t : ℝ) : |deriv g t| ≤ L := by
  by_cases hd : DifferentiableAt ℝ g t
  · have hlim0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) := by
      simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := t)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0))
    have h0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) := tendsto_nhdsWithin_iff.mpr
      ⟨hlim0, eventually_of_mem self_mem_nhdsWithin fun _ hh ↦ by simpa using hh⟩
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (t + h) - g t)) (𝓝[≠] 0) (𝓝 (deriv g t)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp h0).congr fun _ ↦ by
        simp [slope, add_sub_cancel_left]
    refine le_of_tendsto hslope.abs (Eventually.mono self_mem_nhdsWithin fun h (hh : h ≠ 0) ↦ ?_)
    have hdist : |g (t + h) - g t| ≤ L * |h| := by
      have hl := hg.dist_le_mul (t + h) t
      rwa [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, Real.coe_toNNReal L hL] at hl
    rw [abs_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr (abs_nonneg h))).trans_eq
      (by field_simp [abs_ne_zero.mpr hh])
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact hL

private lemma hasDerivAt_signedRpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (signedRpow p) (p * |x| ^ (p - 1)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    have hd := (HasDerivAt.comp (h₂ := fun u : ℝ ↦ u ^ p) (h := Neg.neg) x
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_pos.mpr hx).ne')) (hasDerivAt_neg x)).neg
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.mono (Iio_mem_nhds hx)
      fun y hy ↦ signedRpow_of_neg hy p)).congr_deriv (by ring)
  · rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero,
      hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [signedRpow_zero_right, sub_zero, zero_add, smul_eq_mul]
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne'] using
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with h hne
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_signedRpow hp0, ← Real.rpow_neg_one,
      ← Real.rpow_add (abs_pos.mpr hne) (-1) p, show -1 + p = p - 1 by ring]
  · rw [abs_of_pos hx]
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ signedRpow_of_pos hy p)

private lemma abs_signedRpow_sub_le {p B x y : ℝ} (hp : 1 < p) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |signedRpow p x - signedRpow p y| ≤ p * B ^ (p - 1) * |x - y| := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hasDerivAt_signedRpow hp u).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg (abs_nonneg u) _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg u) (abs_le.mpr hu) (sub_pos.mpr hp).le) hp0.le)
    (convex_Icc (-B) B) (abs_le.mp hy) (abs_le.mp hx)

private noncomputable def halfMaxZeroSq (u : ℝ) : ℝ := (1 / 2) * (max 0 u) ^ 2

private lemma hasDerivAt_halfMaxZeroSq (u : ℝ) : HasDerivAt halfMaxZeroSq (max 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [max_eq_left hu.le]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hu) fun z hz ↦
        by simp [halfMaxZeroSq, max_eq_left hz.le])
  · rw [max_self, hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [show halfMaxZeroSq 0 = 0 by simp [halfMaxZeroSq], sub_zero, zero_add, smul_eq_mul]
    have hc : Continuous (fun h : ℝ ↦ (1 / 2 : ℝ) * |h|) :=
      (continuous_const (y := (1 / 2 : ℝ))).mul continuous_abs
    have hlim : Tendsto (fun h : ℝ ↦ (1 / 2 : ℝ) * |h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with h hne
    rw [Real.norm_eq_abs, halfMaxZeroSq, abs_mul, abs_inv,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * (max 0 h) ^ 2)]
    have hsq : (max 0 h) ^ 2 ≤ |h| ^ 2 :=
      pow_le_pow_left₀ (le_max_left 0 h) (max_le (abs_nonneg h) (le_abs_self h)) 2
    exact (mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) * (max 0 h) ^ 2 ≤ (1 / 2) * |h| ^ 2 by
      linarith) (inv_nonneg.mpr (abs_nonneg h))).trans_eq (by field_simp [(abs_pos.mpr hne).ne'])
  · rw [max_eq_right hu.le]
    have hpow : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) u u := by
      simpa [mul_assoc] using ((hasDerivAt_id u).pow 2).const_mul (1 / 2 : ℝ)
    exact hpow.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hu) fun z hz ↦
        by simp [halfMaxZeroSq, max_eq_right hz.le])

private lemma hasFDerivAt_truncatedLyapunov {m : ℕ}
    {V : (Fin m → ℝ) → ℝ} {gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ}
    (hV0 : V 0 = 0) (hV_cont : Continuous V)
    (hV_fderiv : ∀ x : Fin m → ℝ, x ≠ 0 → HasFDerivAt V (gradV x) x)
    (x : Fin m → ℝ) :
    HasFDerivAt (fun y ↦ halfMaxZeroSq (V y - 1 / 2))
      ((max 0 (V x - 1 / 2)) • gradV x) x := by
  rcases lt_or_ge (V x) (1 / 2) with hlt | hge
  · have hmax0 : max 0 (V x - 1 / 2) = 0 := max_eq_left (by linarith)
    rw [hmax0, zero_smul]
    have hev : ∀ᶠ y in 𝓝 x, halfMaxZeroSq (V y - 1 / 2) = 0 := by
      filter_upwards [hV_cont.continuousAt.eventually (Iio_mem_nhds hlt)] with y hy
      dsimp only [halfMaxZeroSq]
      rw [max_eq_left (by linarith : V y - 1 / 2 ≤ 0)]
      ring
    exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  · have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, hV0] at hge; norm_num at hge
    have hdV : HasFDerivAt (fun y ↦ V y - 1 / 2) (gradV x) x :=
      (hV_fderiv x hx_ne).sub_const (1 / 2)
    change HasFDerivAt (halfMaxZeroSq ∘ fun y ↦ V y - 1 / 2) _ x
    exact (hasDerivAt_halfMaxZeroSq (V x - 1 / 2)).comp_hasFDerivAt x hdV

private lemma isAbsolutelyContinuousOn_truncatedLyapunov_comp {m : ℕ}
    {V : (Fin m → ℝ) → ℝ} {gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ} {Clip : ℝ}
    (hClip : 0 < Clip) (hV0 : V 0 = 0) (hV_cont : Continuous V)
    (hV_fderiv : ∀ x : Fin m → ℝ, x ≠ 0 → HasFDerivAt V (gradV x) x)
    (hgrad_lip : ∀ x : Fin m → ℝ, 1 / 4 ≤ V x → ‖gradV x‖ ≤ Clip)
    {a b : ℝ} (hab : a ≤ b) {Ke : ℝ≥0} {e : ℝ → Fin m → ℝ}
    (he_lip : LipschitzOnWith Ke e (Icc a b)) :
    IsAbsolutelyContinuousOn (fun t ↦ halfMaxZeroSq (V (e t) - 1 / 2)) a b := by
  obtain ⟨Re, hRe⟩ := isCompact_Icc.exists_bound_of_continuousOn he_lip.continuousOn
  set R : ℝ := max 0 Re
  have hR_nn : 0 ≤ R := le_max_left 0 Re
  have he_ball : ∀ t ∈ Icc a b, e t ∈ closedBall (0 : Fin m → ℝ) R := fun t ht ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hRe t ht).trans (le_max_right 0 Re)
  obtain ⟨MV, hMV⟩ := isCompact_closedBall (0 : Fin m → ℝ) R |>.exists_bound_of_continuousOn
    hV_cont.continuousOn
  set M : ℝ := max 0 MV
  have hM_nn : 0 ≤ M := le_max_left 0 MV
  let U : (Fin m → ℝ) → ℝ := fun y ↦ halfMaxZeroSq (V y - 1 / 2)
  have hU_lip : ∀ x ∈ closedBall (0 : Fin m → ℝ) R,
      ∀ y ∈ closedBall (0 : Fin m → ℝ) R, ‖U x - U y‖ ≤ (M * Clip) * ‖x - y‖ := by
    intro x hx y hy
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hasFDerivAt_truncatedLyapunov hV0 hV_cont hV_fderiv z).hasFDerivWithinAt)
      (fun z hz ↦ ?_) (convex_closedBall 0 R) hy hx
    rcases lt_or_ge (V z) (1 / 2) with hlt | hge
    · rw [max_eq_left (by linarith), zero_smul, norm_zero]
      positivity
    · have hVz_le : V z ≤ M := (le_abs_self _).trans
        ((Real.norm_eq_abs _ ▸ hMV z hz).trans (le_max_right 0 MV))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      have hm_le : max 0 (V z - 1 / 2) ≤ M := max_le hM_nn (by linarith)
      exact mul_le_mul hm_le (hgrad_lip z (by linarith)) (norm_nonneg _) hM_nn
  have hcomp_lip : LipschitzOnWith ((M * Clip).toNNReal * Ke) (fun t ↦ U (e t)) (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    calc ‖U (e s) - U (e t)‖
        ≤ (M * Clip) * ‖e s - e t‖ := hU_lip (e s) (he_ball s hs) (e t) (he_ball t ht)
      _ = (M * Clip) * dist (e s) (e t) := by rw [dist_eq_norm]
      _ ≤ (M * Clip) * ((Ke : ℝ) * dist s t) :=
          mul_le_mul_of_nonneg_left
            ((lipschitzOnWith_iff_dist_le_mul.mp he_lip) s hs t ht) (by positivity)
      _ = (M * Clip * (Ke : ℝ)) * dist s t := by ring
  exact isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab
    ((uIcc_of_le hab).symm ▸ hcomp_lip).absolutelyContinuousOnInterval

private lemma aestronglyMeasurable_pi_fin {m : ℕ} {μ : Measure ℝ} {g : ℝ → Fin m → ℝ}
    (hg : ∀ i : Fin m, AEStronglyMeasurable (fun t ↦ g t i) μ) :
    AEStronglyMeasurable g μ := by
  classical
  have heq : g = ∑ i : Fin m, fun t ↦ (g t i) • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
    ext t j; simp [Pi.single_apply]
  rw [heq]
  exact Finset.aestronglyMeasurable_sum Finset.univ
    fun i _ ↦ (hg i).smul_const (Pi.single i (1 : ℝ) : Fin m → ℝ)

private lemma integrableOn_pi_fin {m : ℕ} {a b : ℝ} {g : ℝ → Fin m → ℝ}
    (hg : ∀ i : Fin m, IntegrableOn (fun t ↦ g t i) (Icc a b)) :
    IntegrableOn g (Icc a b) :=
  integrable_pi_iff.mpr hg

private lemma signalJet_integral_and_ae_deriv {m : ℕ} (hm : 1 ≤ m) {L a b : ℝ}
    (hab : a ≤ b) {y : ℝ → ℝ}
    (hy_cd : ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y)
    (hy_lip : LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y)) :
    let vJet : ℝ → Fin m → ℝ := fun s i ↦
      if h : i.val + 1 < m then signalJet m y s ⟨i.val + 1, h⟩
      else deriv (iteratedDeriv (m - 1) y) s
    IntegrableOn vJet (Icc a b) ∧
    (∀ t ∈ Icc a b, signalJet m y t = signalJet m y a + ∫ s in a..t, vJet s) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (signalJet m y) (vJet t) t) := by
  intro vJet
  have hlast_ac : AbsolutelyContinuousOnInterval (iteratedDeriv (m - 1) y) a b :=
    (hy_lip.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have hv_coord_int : ∀ i : Fin m, IntegrableOn (fun s ↦ vJet s i) (Icc a b) := fun i ↦ by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    by_cases h : i.val + 1 < m
    · simp only [vJet, dite_eq_left h]
      exact ((continuous_apply (⟨i.val + 1, h⟩ : Fin m)).comp
        (continuous_signalJet hm hy_cd)).intervalIntegrable a b
    · simp only [vJet, dite_eq_right h]; exact hlast_ac.intervalIntegrable_deriv
  have hv_int : IntegrableOn vJet (Icc a b) := integrableOn_pi_fin hv_coord_int
  have hv_i : IntervalIntegrable vJet volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hv_int
  have hrep : ∀ t ∈ Icc a b, signalJet m y t = signalJet m y a + ∫ s in a..t, vJet s := by
    intro t ht; ext i
    have hv_sub : IntervalIntegrable vJet volume a t := hv_i.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
    have hint_eval : (∫ s in a..t, vJet s) i = ∫ s in a..t, vJet s i :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).intervalIntegral_comp_comm
        hv_sub).symm
    rw [Pi.add_apply, hint_eval]
    change signalJet m y t i = signalJet m y a i + ∫ s in a..t, vJet s i
    by_cases h : i.val + 1 < m
    · simp only [vJet, dite_eq_left h, signalJet_apply]
      have hdiff : ∀ s ∈ uIcc a t, HasDerivAt (iteratedDeriv i.val y)
          (iteratedDeriv (i.val + 1) y s) s := fun s _ ↦ by
        rw [iteratedDeriv_succ]
        exact ((hy_cd.differentiable_iteratedDeriv i.val
          (by exact_mod_cast (by omega : i.val < m - 1))) s).hasDerivAt
      have hcont_i := hy_cd.continuous_iteratedDeriv (i.val + 1)
        (by exact_mod_cast (by omega : i.val + 1 ≤ m - 1))
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
        (hcont_i.intervalIntegrable a t)]
    · simp only [vJet, dite_eq_right h, signalJet_apply]
      rw [show i.val = m - 1 by have hi_lt := i.isLt; omega]
      have hsub : uIcc a t ⊆ uIcc a b := by
        rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
      linarith [(hlast_ac.mono hsub).integral_deriv_eq_sub]
  have hae_d := ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hv_int).mpr hrep).2
  exact ⟨hv_int, hrep, hae_d⟩

end Helpers

/-! ## 2. Pre-Stage Dissipation Threshold, Clamped Existence, and Switching Compression -/

section PreStageMain

private noncomputable def preStageThreshold (m : ℕ) (α c₀ Csig Cnoise L η : ℝ) : ℝ :=
  max 2 (max ((4 * Csig * L / c₀ + 1) ^ (1 / (1 + α / (m : ℝ))))
    (max 1 (4 * Cnoise / c₀ + 1) * η))

private lemma two_le_preStageThreshold (m : ℕ) (α c₀ Csig Cnoise L η : ℝ) :
    2 ≤ preStageThreshold m α c₀ Csig Cnoise L η := le_max_left _ _

private lemma preStageErrorField_le_half_neg {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α)
    {k : Fin m → ℝ} {V : (Fin m → ℝ) → ℝ} {gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ}
    {c₀ Csig Cnoise : ℝ} (hc₀ : 0 < c₀) (hCsig : 0 < Csig) (hCnoise : 0 < Cnoise)
    (hdiss : ∀ {L η n_t d_y : ℝ} {x : Fin m → ℝ},
      0 ≤ L → 0 ≤ η → |n_t| ≤ η → |d_y| ≤ L → 1 ≤ V x → η ≤ V x →
        gradV x (preStageErrorField α k n_t d_y x) ≤
          -c₀ * (V x) ^ (1 + α / (m : ℝ)) + Csig * L +
            Cnoise * (V x) ^ (α / (m : ℝ)) * η)
    {L η n_t d_y : ℝ} {x : Fin m → ℝ}
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hn_le : |n_t| ≤ η) (hd_le : |d_y| ≤ L)
    (hV_ge : preStageThreshold m α c₀ Csig Cnoise L η ≤ V x) :
    gradV x (preStageErrorField α k n_t d_y x) ≤ -(c₀ / 2) * (V x) ^ (1 + α / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hexp_pos : 0 < 1 + α / (m : ℝ) := by positivity
  have hv2 : 2 ≤ V x := (two_le_preStageThreshold m α c₀ Csig Cnoise L η).trans hV_ge
  have hv1 : 1 ≤ V x := by linarith
  have hv_pos : 0 < V x := by linarith
  have hmax_ge : max ((4 * Csig * L / c₀ + 1) ^ (1 / (1 + α / (m : ℝ))))
      (max 1 (4 * Cnoise / c₀ + 1) * η) ≤ V x := (le_max_right 2 _).trans hV_ge
  have hη_le : η ≤ V x := by
    calc η = 1 * η := (one_mul η).symm
      _ ≤ max 1 (4 * Cnoise / c₀ + 1) * η :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hη
      _ ≤ V x := (le_max_right _ _).trans hmax_ge
  have hsig_le : Csig * L ≤ (c₀ / 4) * (V x) ^ (1 + α / (m : ℝ)) := by
    have h1 : (4 * Csig * L / c₀ + 1) ^ (1 / (1 + α / (m : ℝ))) ≤ V x :=
      (le_max_left _ _).trans hmax_ge
    have hbase_pos : 0 < 4 * Csig * L / c₀ + 1 := by positivity
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) h1 hexp_pos.le
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ c₀ / 4)
    have hsimp : (c₀ / 4) * (4 * Csig * L / c₀ + 1) = Csig * L + c₀ / 4 := by
      field_simp [hc₀.ne']
    linarith
  have hnoise_le : Cnoise * (V x) ^ (α / (m : ℝ)) * η ≤
      (c₀ / 4) * (V x) ^ (1 + α / (m : ℝ)) := by
    have h1 : (4 * Cnoise / c₀ + 1) * η ≤ V x :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hη).trans ((le_max_right _ _).trans hmax_ge)
    have hc_le : Cnoise * η ≤ (c₀ / 4) * V x := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c₀ / 4)
      have hsimp : (c₀ / 4) * ((4 * Cnoise / c₀ + 1) * η) = Cnoise * η + (c₀ / 4) * η := by
        field_simp [hc₀.ne']
      linarith [mul_nonneg (show 0 ≤ c₀ / 4 by positivity) hη]
    calc Cnoise * (V x) ^ (α / (m : ℝ)) * η
        = (Cnoise * η) * (V x) ^ (α / (m : ℝ)) := by ring
      _ ≤ ((c₀ / 4) * V x) * (V x) ^ (α / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hv_pos.le _)
      _ = (c₀ / 4) * (V x * (V x) ^ (α / (m : ℝ))) := by ring
      _ = (c₀ / 4) * (V x) ^ (1 + α / (m : ℝ)) := by
          rw [← Real.rpow_one_add' hv_pos.le hexp_pos.ne']
  linarith [hdiss hL hη hn_le hd_le hv1 hη_le]

private lemma exists_prestage_solOn_aux {m : ℕ} (hm : 1 ≤ m) {L α Tu : ℝ}
    (hL : 0 ≤ L) (hα0 : 0 < α) (hTu : 0 < Tu) {κ k : Fin m → ℝ}
    {V : (Fin m → ℝ) → ℝ} {gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ}
    {c₀ Ccoord Csig Cnoise Clip : ℝ}
    (hc₀ : 0 < c₀) (hCcoord : 0 < Ccoord) (hCsig : 0 < Csig) (hCnoise : 0 < Cnoise)
    (hClip : 0 < Clip) (hV0 : V 0 = 0) (hV_nn : ∀ x, 0 ≤ V x) (hV_cont : Continuous V)
    (hV_coord : ∀ (x : Fin m → ℝ) (i : Fin m), |x i| ≤ Ccoord * (V x) ^ preStageWeight m α i)
    (hV_fderiv : ∀ x : Fin m → ℝ, x ≠ 0 → HasFDerivAt V (gradV x) x)
    (hgrad_lip : ∀ x : Fin m → ℝ, 1 / 4 ≤ V x → ‖gradV x‖ ≤ Clip)
    (hdiss : ∀ {L η n_t d_y : ℝ} {x : Fin m → ℝ},
      0 ≤ L → 0 ≤ η → |n_t| ≤ η → |d_y| ≤ L → 1 ≤ V x → η ≤ V x →
        gradV x (preStageErrorField α k n_t d_y x) ≤
          -c₀ * (V x) ^ (1 + α / (m : ℝ)) + Csig * L +
            Cnoise * (V x) ^ (α / (m : ℝ)) * η)
    {y n : ℝ → ℝ} {η : ℝ}
    (hy_cd : ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y)
    (hy_lip : LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y))
    (hn_meas : Measurable n) (hη : 0 ≤ η) (hn_bdd : ∀ t ≥ 0, |n t| ≤ η)
    (z₀ : Fin m → ℝ) :
    ∃ z : ℝ → Fin m → ℝ, z 0 = z₀ ∧
      IsNonautDiffInclusionSolOn
        (uniformDifferentiatorField m Tu α κ k (fun t ↦ y t + n t)) 0 Tu z := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let yHat : ℝ → ℝ := fun t ↦ y t + n t
  let vJet : ℝ → Fin m → ℝ := fun s i ↦
    if h : i.val + 1 < m then signalJet m y s ⟨i.val + 1, h⟩
    else deriv (iteratedDeriv (m - 1) y) s
  obtain ⟨hvJet_int, hJet_rep, _⟩ := signalJet_integral_and_ae_deriv hm hTu.le hy_cd hy_lip
  let U : (Fin m → ℝ) → ℝ := fun x ↦ halfMaxZeroSq (V x - 1 / 2)
  let Rpre : ℝ := preStageThreshold m α c₀ Csig Cnoise L η
  have hRpre_ge2 : 2 ≤ Rpre := two_le_preStageThreshold m α c₀ Csig Cnoise L η
  let e₀ : Fin m → ℝ := z₀ - signalJet m y 0
  let M₀ : ℝ := max (V e₀) Rpre
  let M : ℝ := M₀ + 1
  have hM₀_ge2 : 2 ≤ M₀ := hRpre_ge2.trans (le_max_right _ _)
  have hM_gt_M₀ : M₀ < M := by dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  let B_M : ℝ := Ccoord * M + η
  have hBM_pos : 0 < B_M := by dsimp only [B_M]; positivity
  let clampB : ℝ → ℝ := fun u ↦ max (-B_M) (min B_M u)
  have hclamp_abs : ∀ u : ℝ, |clampB u| ≤ B_M := fun u ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_lip : ∀ u₁ u₂ : ℝ, |clampB u₁ - clampB u₂| ≤ |u₁ - u₂| := fun u₁ u₂ ↦
    (abs_max_sub_max_le _ _ _).trans (abs_min_sub_min_le _ _ _)
  have hclamp_cont : Continuous clampB :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_id : ∀ {u : ℝ}, |u| ≤ B_M → clampB u = u := fun {u} hu ↦ by
    obtain ⟨h1, h2⟩ := abs_le.mp hu
    simp [clampB, min_eq_right h2, max_eq_right h1]
  let pExp : Fin m → ℝ := fun i ↦
    if i.val + 1 < m then ((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ) else 1 + α
  have hpExp_gt1 : ∀ i : Fin m, 1 < pExp i := fun i ↦ by
    dsimp only [pExp]
    by_cases h : i.val + 1 < m
    · rw [ite_eq_left h, lt_div_iff₀ hm_pos]
      linarith [mul_pos hα0 (Nat.cast_pos.mpr (Nat.succ_pos i.val))]
    · rw [ite_eq_right h]; linarith
  let fClamp : ℝ → (Fin m → ℝ) → (Fin m → ℝ) := fun t x i ↦
    if h : i.val + 1 < m then
      -k i * signedRpow (pExp i) (clampB (x ⟨0, i.pos⟩ - n t)) + x ⟨i.val + 1, h⟩
    else
      -k i * signedRpow (pExp i) (clampB (x ⟨0, i.pos⟩ - n t)) -
        deriv (iteratedDeriv (m - 1) y) t
  let Klip : ℝ := 1 + ∑ i : Fin m, |k i| * pExp i * B_M ^ (pExp i - 1)
  have hKlip_nn : 0 ≤ Klip := add_nonneg zero_le_one <| Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (zero_lt_one.trans (hpExp_gt1 i)).le)
      (Real.rpow_nonneg hBM_pos.le _)
  have hdy_int : IntegrableOn (deriv (iteratedDeriv (m - 1) y)) (Icc 0 Tu) := by
    have hlast : IntegrableOn (fun s ↦ vJet s ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) (Icc 0 Tu) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
        ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).integrable_comp hvJet_int)
    simpa only [vJet, Nat.sub_add_cancel hm, lt_self_iff_false, dite_false] using hlast
  have hf_meas : ∀ x : Fin m → ℝ,
      AEStronglyMeasurable (fun t ↦ fClamp t x) (volume.restrict (Icc 0 Tu)) := fun x ↦ by
    refine aestronglyMeasurable_pi_fin fun i ↦ ?_
    have hbase_m : Measurable
        (fun t ↦ -k i * signedRpow (pExp i) (clampB (x ⟨0, i.pos⟩ - n t))) :=
      measurable_const.mul ((continuous_signedRpow
        (zero_lt_one.trans (hpExp_gt1 i))).measurable.comp
        (hclamp_cont.measurable.comp (measurable_const.sub hn_meas)))
    by_cases h : i.val + 1 < m
    · simp only [fClamp, dite_eq_left h]
      exact (hbase_m.add measurable_const).aestronglyMeasurable
    · simp only [fClamp, dite_eq_right h]
      exact hbase_m.aestronglyMeasurable.sub hdy_int.aestronglyMeasurable
  let Czero : ℝ := L + ∑ i : Fin m, |k i| * B_M ^ pExp i
  have hf_zero_bdd : ∀ t : ℝ, ‖fClamp t 0‖ ≤ Czero := fun t ↦ by
    have hsum_nn : 0 ≤ Czero := add_nonneg hL <| Finset.sum_nonneg fun i _ ↦
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hBM_pos.le _)
    refine (pi_norm_le_iff_of_nonneg hsum_nn).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    have hterm_le : |-k i * signedRpow (pExp i) (clampB ((0 : Fin m → ℝ) ⟨0, i.pos⟩ - n t))| ≤
        |k i| * B_M ^ pExp i := by
      have hp0 : 0 < pExp i := zero_lt_one.trans (hpExp_gt1 i)
      rw [abs_mul, abs_neg, abs_signedRpow hp0]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (hclamp_abs _) hp0.le) (abs_nonneg _)
    have hi_sum : |k i| * B_M ^ pExp i ≤ ∑ j : Fin m, |k j| * B_M ^ pExp j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hBM_pos.le _))
        (Finset.mem_univ i)
    by_cases h : i.val + 1 < m
    · simp only [fClamp, dite_eq_left h, Pi.zero_apply, add_zero]
      simp only [Pi.zero_apply] at hterm_le
      dsimp only [Czero]; linarith
    · simp only [fClamp, dite_eq_right h]
      have htri : |-k i * signedRpow (pExp i) (clampB ((0 : Fin m → ℝ) ⟨0, i.pos⟩ - n t)) -
          deriv (iteratedDeriv (m - 1) y) t| ≤
          |-k i * signedRpow (pExp i) (clampB ((0 : Fin m → ℝ) ⟨0, i.pos⟩ - n t))| + L := by
        have h1 := abs_add_le
          (-k i * signedRpow (pExp i) (clampB ((0 : Fin m → ℝ) ⟨0, i.pos⟩ - n t)))
          (-deriv (iteratedDeriv (m - 1) y) t)
        rw [← sub_eq_add_neg, abs_neg] at h1
        linarith [abs_deriv_le_of_lipschitzWith_real hL hy_lip t]
      dsimp only [Czero]; linarith
  have hf_lip_all : ∀ (t : ℝ) (x₁ x₂ : Fin m → ℝ),
      ‖fClamp t x₁ - fClamp t x₂‖ ≤ Klip * ‖x₁ - x₂‖ := fun t x₁ x₂ ↦ by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hKlip_nn (norm_nonneg _))).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hsr_diff : |-k i * signedRpow (pExp i) (clampB (x₁ ⟨0, i.pos⟩ - n t)) -
        -k i * signedRpow (pExp i) (clampB (x₂ ⟨0, i.pos⟩ - n t))| ≤
        (|k i| * pExp i * B_M ^ (pExp i - 1)) * ‖x₁ - x₂‖ := by
      rw [show -k i * signedRpow (pExp i) (clampB (x₁ ⟨0, i.pos⟩ - n t)) -
          -k i * signedRpow (pExp i) (clampB (x₂ ⟨0, i.pos⟩ - n t)) =
        -k i * (signedRpow (pExp i) (clampB (x₁ ⟨0, i.pos⟩ - n t)) -
          signedRpow (pExp i) (clampB (x₂ ⟨0, i.pos⟩ - n t))) by ring, abs_mul, abs_neg]
      have h1 := abs_signedRpow_sub_le (hpExp_gt1 i)
        (hclamp_abs (x₁ ⟨0, i.pos⟩ - n t)) (hclamp_abs (x₂ ⟨0, i.pos⟩ - n t))
      have h2 : |clampB (x₁ ⟨0, i.pos⟩ - n t) - clampB (x₂ ⟨0, i.pos⟩ - n t)| ≤ ‖x₁ - x₂‖ := by
        refine (hclamp_lip _ _).trans ?_
        rw [sub_sub_sub_cancel_right]
        exact Real.norm_eq_abs _ ▸ norm_le_pi_norm (x₁ - x₂) ⟨0, i.pos⟩
      calc |k i| * |signedRpow (pExp i) (clampB (x₁ ⟨0, i.pos⟩ - n t)) -
              signedRpow (pExp i) (clampB (x₂ ⟨0, i.pos⟩ - n t))|
          ≤ |k i| * (pExp i * B_M ^ (pExp i - 1) * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left h2
                (mul_nonneg (zero_lt_one.trans (hpExp_gt1 i)).le
                  (Real.rpow_nonneg hBM_pos.le _)))) (abs_nonneg _)
        _ = (|k i| * pExp i * B_M ^ (pExp i - 1)) * ‖x₁ - x₂‖ := by ring
    have hi_sum : |k i| * pExp i * B_M ^ (pExp i - 1) ≤
        ∑ j : Fin m, |k j| * pExp j * B_M ^ (pExp j - 1) :=
      Finset.single_le_sum (f := fun j : Fin m ↦ |k j| * pExp j * B_M ^ (pExp j - 1))
        (fun j _ ↦ mul_nonneg
          (mul_nonneg (abs_nonneg _) (zero_lt_one.trans (hpExp_gt1 j)).le)
          (Real.rpow_nonneg hBM_pos.le _)) (Finset.mem_univ i)
    by_cases h : i.val + 1 < m
    · simp only [fClamp, dite_eq_left h]
      have htri : |(-k i * signedRpow (pExp i) (clampB (x₁ ⟨0, i.pos⟩ - n t)) +
            x₁ ⟨i.val + 1, h⟩) -
          (-k i * signedRpow (pExp i) (clampB (x₂ ⟨0, i.pos⟩ - n t)) +
            x₂ ⟨i.val + 1, h⟩)| ≤
          |-k i * signedRpow (pExp i) (clampB (x₁ ⟨0, i.pos⟩ - n t)) -
            -k i * signedRpow (pExp i) (clampB (x₂ ⟨0, i.pos⟩ - n t))| +
          |x₁ ⟨i.val + 1, h⟩ - x₂ ⟨i.val + 1, h⟩| := by
        simpa only [add_sub_add_comm] using abs_add_le
          (-k i * signedRpow (pExp i) (clampB (x₁ ⟨0, i.pos⟩ - n t)) -
            -k i * signedRpow (pExp i) (clampB (x₂ ⟨0, i.pos⟩ - n t)))
          (x₁ ⟨i.val + 1, h⟩ - x₂ ⟨i.val + 1, h⟩)
      have hsucc : |x₁ ⟨i.val + 1, h⟩ - x₂ ⟨i.val + 1, h⟩| ≤ ‖x₁ - x₂‖ :=
        Real.norm_eq_abs _ ▸ norm_le_pi_norm (x₁ - x₂) ⟨i.val + 1, h⟩
      have hsum_k : 1 + |k i| * pExp i * B_M ^ (pExp i - 1) ≤ Klip := by
        dsimp only [Klip]; linarith
      nlinarith [norm_nonneg (x₁ - x₂)]
    · simp only [fClamp, dite_eq_right h, sub_sub_sub_cancel_right]
      have hsum_k : |k i| * pExp i * B_M ^ (pExp i - 1) ≤ Klip := by
        dsimp only [Klip]; linarith
      nlinarith [norm_nonneg (x₁ - x₂)]
  have hf_car : IsCaratheodoryLipschitzOn fClamp 0 Tu (fun _ ↦ Klip) :=
    (isCaratheodoryLipschitzOn_iff _ _ _ _).mpr
      ⟨hTu.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
        Eventually.of_forall fun _ ↦ hKlip_nn, hf_meas,
        (integrableOn_const (C := Czero) (hs := measure_Icc_lt_top.ne)).mono'
          (hf_meas 0) (Eventually.of_forall hf_zero_bdd),
        Eventually.of_forall hf_lip_all⟩
  let e : ℝ → Fin m → ℝ := hf_car.forwardSol e₀
  have he0 : e 0 = e₀ := hf_car.forwardSol_initial e₀
  have he_cont : ContinuousOn e (Icc 0 Tu) := hf_car.continuousOn_forwardSol e₀
  obtain ⟨Me, hMe_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn he_cont
  set K_e : ℝ := Czero + Klip * max 0 Me
  have hKe_nn : 0 ≤ K_e := by
    have hC0 : 0 ≤ Czero := (norm_nonneg (fClamp 0 0)).trans (hf_zero_bdd 0)
    dsimp only [K_e]; positivity
  have hf_bdd_on : ∀ t ∈ Icc 0 Tu, ‖fClamp t (e t)‖ ≤ K_e := fun t ht ↦ by
    have hd0 := hf_lip_all t (e t) 0
    rw [sub_zero] at hd0
    calc ‖fClamp t (e t)‖
        = ‖fClamp t 0 + (fClamp t (e t) - fClamp t 0)‖ := by abel_nf
      _ ≤ ‖fClamp t 0‖ + ‖fClamp t (e t) - fClamp t 0‖ := norm_add_le _ _
      _ ≤ Czero + Klip * max 0 Me := add_le_add (hf_zero_bdd t)
          (hd0.trans (mul_le_mul_of_nonneg_left
            ((hMe_raw t ht).trans (le_max_right 0 Me)) hKlip_nn))
  have hf_e_int : IntervalIntegrable (fun s ↦ fClamp s (e s)) volume 0 Tu :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hTu.le).mpr (hf_car.integrableOn_comp he_cont)
  have he_rep : ∀ t ∈ Icc 0 Tu, e t = e 0 + ∫ s in 0..t, fClamp s (e s) := fun t ht ↦ by
    rw [he0]; exact hf_car.forwardSol_eq_add_intervalIntegral e₀ t ht
  have he_lip : LipschitzOnWith K_e.toNNReal e (Icc 0 Tu) :=
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hf_e_int he_rep
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.coe_toNNReal K_e hKe_nn]; exact hf_bdd_on s hs)
  have hU_ac : IsAbsolutelyContinuousOn (fun t ↦ U (e t)) 0 Tu :=
    isAbsolutelyContinuousOn_truncatedLyapunov_comp hClip hV0 hV_cont hV_fderiv hgrad_lip
      hTu.le he_lip
  have hae_e : ∀ᵐ t ∂volume.restrict (Icc 0 Tu), HasDerivAt e (fClamp t (e t)) t :=
    hf_car.ae_hasDerivAt_forwardSol e₀
  have hclamp_eq_field : ∀ {s : ℝ}, s ∈ Icc 0 Tu → V (e s) ≤ M →
      fClamp s (e s) = preStageErrorField α k (n s) (deriv (iteratedDeriv (m - 1) y) s) (e s) := by
    intro s hs hVM
    have he0_le : |e s ⟨0, hm⟩| ≤ Ccoord * M := by
      have hc := hV_coord (e s) ⟨0, hm⟩
      simp only [preStageWeight_def, Nat.cast_zero, mul_zero, zero_div, add_zero,
        Real.rpow_one] at hc
      exact hc.trans (mul_le_mul_of_nonneg_left hVM hCcoord.le)
    have harg_le : |e s ⟨0, hm⟩ - n s| ≤ B_M := by
      have htri : |e s ⟨0, hm⟩ - n s| ≤ |e s ⟨0, hm⟩| + |n s| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (e s ⟨0, hm⟩) (-n s)
      dsimp only [B_M]; linarith [hn_bdd s hs.1]
    ext i
    have h0eq : (⟨0, i.pos⟩ : Fin m) = ⟨0, hm⟩ := rfl
    by_cases h : i.val + 1 < m
    · simp only [fClamp, preStageErrorField_apply, dite_eq_left h, pExp, ite_eq_left h, h0eq,
        hclamp_id harg_le]
    · simp only [fClamp, preStageErrorField_apply, dite_eq_right h, pExp, ite_eq_right h, h0eq,
        hclamp_id harg_le]
  have htrap : ∀ t ∈ Icc 0 Tu, V (e t) ≤ M := by
    by_contra hex_gt; push Not at hex_gt
    obtain ⟨t_bad, ht_bad_mem, ht_bad_gt⟩ := hex_gt
    let S_exit : Set ℝ := Icc 0 Tu ∩ {t | M ≤ V (e t)}
    have hVe_cont : ContinuousOn (fun t ↦ V (e t)) (Icc 0 Tu) := hV_cont.comp_continuousOn he_cont
    have hS_closed : IsClosed S_exit :=
      hVe_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S_exit := ⟨0, fun _ ht ↦ ht.1.1⟩
    set t₂ : ℝ := sInf S_exit
    have ht₂_mem : t₂ ∈ S_exit := hS_closed.csInf_mem ⟨t_bad, ht_bad_mem, ht_bad_gt.le⟩ hS_bdd
    have hVe0_lt : V (e 0) < M := by
      rw [he0]; exact (le_max_left (V e₀) Rpre).trans_lt hM_gt_M₀
    have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂_mem.1.1 fun hEq ↦
      not_lt_of_ge ht₂_mem.2 (hEq ▸ hVe0_lt)
    have ht₂_ge_M : M ≤ V (e t₂) := ht₂_mem.2
    have ht₂_le_M : V (e t₂) ≤ M := by
      by_contra hgt_M; push Not at hgt_M
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
        (hVe_cont t₂ ht₂_mem.1) (V (e t₂) - M) (sub_pos.mpr hgt_M)
      set t' : ℝ := max 0 (t₂ - δ / 2)
      have ht'_lt : t' < t₂ := max_lt ht₂_pos (by linarith)
      have ht'_Icc : t' ∈ Icc 0 Tu := ⟨le_max_left _ _, ht'_lt.le.trans ht₂_mem.1.2⟩
      have hdist : dist t' t₂ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt), neg_sub]
        have h1 : t₂ - δ / 2 ≤ t' := le_max_right _ _
        linarith
      have hdiff := abs_lt.mp (by simpa [Real.dist_eq] using hδ_ball ht'_Icc hdist)
      have ht'_ge : M ≤ V (e t') := by linarith [hdiff.1]
      exact not_le_of_gt ht'_lt (csInf_le hS_bdd ⟨ht'_Icc, ht'_ge⟩)
    have hle_on_t₂ : ∀ s ∈ Icc 0 t₂, V (e s) ≤ M := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · exact ht₂_le_M
      · by_contra hgt; push Not at hgt
        exact not_le_of_gt hslt (csInf_le hS_bdd ⟨⟨hs.1, hslt.le.trans ht₂_mem.1.2⟩, hgt.le⟩)
    let S_in : Set ℝ := Icc 0 t₂ ∩ {s | V (e s) ≤ M₀}
    have hSin_closed : IsClosed S_in :=
      (hVe_cont.mono (Icc_subset_Icc_right ht₂_mem.1.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hSin_bdd : BddAbove S_in := ⟨t₂, fun _ hs ↦ hs.1.2⟩
    set t₁ : ℝ := sSup S_in
    have ht₁_mem : t₁ ∈ S_in := hSin_closed.csSup_mem
      ⟨0, ⟨le_rfl, ht₂_pos.le⟩, by change V (e 0) ≤ M₀; rw [he0]; exact le_max_left _ _⟩ hSin_bdd
    have ht₁_le_M₀ : V (e t₁) ≤ M₀ := ht₁_mem.2
    have ht₁_lt : t₁ < t₂ := lt_of_le_of_ne ht₁_mem.1.2 fun hEq ↦
      not_lt_of_ge ht₁_le_M₀ (hEq ▸ hM_gt_M₀.trans_le ht₂_ge_M)
    have hU_sub_d : ∀ᵐ s ∂volume.restrict (Icc t₁ t₂), deriv (fun r ↦ U (e r)) s ≤ 0 := by
      have hsub : Icc t₁ t₂ ⊆ Icc 0 Tu := Icc_subset_Icc ht₁_mem.1.1 ht₂_mem.1.2
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae_e,
        ae_restrict_mem measurableSet_Icc, ae_ne_point t₁ t₁ t₂] with s hde hsmem hne
      have hs_M₀ : M₀ < V (e s) := by
        by_contra hle; push Not at hle
        exact not_le_of_gt (hsmem.1.lt_of_ne' hne)
          (le_csSup hSin_bdd ⟨⟨ht₁_mem.1.1.trans hsmem.1, hsmem.2⟩, hle⟩)
      have hs_M : V (e s) ≤ M := hle_on_t₂ s ⟨ht₁_mem.1.1.trans hsmem.1, hsmem.2⟩
      have hs_Tu : s ∈ Icc 0 Tu := hsub hsmem
      have hdU : HasDerivAt (fun r ↦ U (e r))
          (max 0 (V (e s) - 1 / 2) * gradV (e s) (fClamp s (e s))) s := by
        change HasDerivAt (U ∘ e) _ s
        exact ((hasFDerivAt_truncatedLyapunov hV0 hV_cont hV_fderiv (e s)).comp_hasDerivAt
          s hde).congr_deriv (by simp [smul_eq_mul])
      rw [hdU.deriv, hclamp_eq_field hs_Tu hs_M]
      have hRpre_le : Rpre ≤ V (e s) := (le_max_right (V e₀) Rpre).trans hs_M₀.le
      have hneg := preStageErrorField_le_half_neg hm hα0 hc₀ hCsig hCnoise hdiss hL hη
        (hn_bdd s hs_Tu.1) (abs_deriv_le_of_lipschitzWith_real hL hy_lip s) hRpre_le
      exact mul_nonpos_of_nonneg_of_nonpos (le_max_left 0 _)
        (hneg.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (hV_nn _) _)))
    have hU_le := antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht₁_lt.le
      (hU_ac.mono ht₁_mem.1.1 ht₁_lt.le ht₂_mem.1.2) hU_sub_d
    have h1 : (V (e t₂) - 1 / 2) ^ 2 ≤ (M₀ - 1 / 2) ^ 2 := by
      have hmax2 : max 0 (V (e t₂) - 1 / 2) = V (e t₂) - 1 / 2 :=
        max_eq_right (by linarith)
      have hmax1 : max 0 (V (e t₁) - 1 / 2) ≤ M₀ - 1 / 2 :=
        max_le (by linarith) (by linarith)
      have hsq1 : (max 0 (V (e t₁) - 1 / 2)) ^ 2 ≤ (M₀ - 1 / 2) ^ 2 :=
        pow_le_pow_left₀ (le_max_left 0 _) hmax1 2
      dsimp only [U, halfMaxZeroSq] at hU_le
      rw [hmax2] at hU_le
      linarith
    have hle_M₀ : V (e t₂) - 1 / 2 ≤ M₀ - 1 / 2 :=
      nonneg_le_nonneg_of_sq_le_sq (by linarith) (by simpa only [sq] using h1)
    linarith
  let z : ℝ → Fin m → ℝ := fun t ↦ e t + signalJet m y t
  let vz : ℝ → Fin m → ℝ := fun s ↦ fClamp s (e s) + vJet s
  have hvJet_i : IntervalIntegrable vJet volume 0 Tu :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hTu.le).mpr hvJet_int
  have hvz_int : IntervalIntegrable vz volume 0 Tu := hf_e_int.add hvJet_i
  refine ⟨z, by simp [z, he0, e₀], isNonautDiffInclusionSolOn_iff.mpr ⟨vz, hvz_int,
    fun t ht ↦ ?_, ?_⟩⟩
  · have hsub : uIcc 0 t ⊆ uIcc 0 Tu := by
      rw [uIcc_of_le ht.1, uIcc_of_le hTu.le]; exact Icc_subset_Icc_right ht.2
    simp only [z, vz]
    rw [he_rep t ht, hJet_rep t ht,
      intervalIntegral.integral_add (hf_e_int.mono_set hsub) (hvJet_i.mono_set hsub)]
    abel
  · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_ne_point Tu 0 Tu] with s hs hne
    rw [mem_uniformDifferentiatorField_iff]
    intro i
    have hθ : differentiatorSwitch Tu s = 0 := differentiatorSwitch_of_lt (hs.2.lt_of_ne hne)
    have he1 : z s ⟨0, i.pos⟩ - yHat s = e s ⟨0, i.pos⟩ - n s := by
      simp only [z, yHat, Pi.add_apply, signalJet_apply, iteratedDeriv_zero]; ring
    dsimp only
    rw [he1, hθ]
    have hf_eq := congrFun (hclamp_eq_field hs (htrap s hs)) i
    by_cases h : i.val + 1 < m
    · simp only [dite_eq_left h, vz, Pi.add_apply, vJet, z]
      rw [hf_eq, preStageErrorField_apply, dite_eq_left h]
      ring
    · simp only [dite_eq_right h]
      refine ⟨scalarSgn (e s ⟨0, i.pos⟩ - n s), scalarSgn_mem_setValuedSgn _, ?_⟩
      simp only [vz, Pi.add_apply, vJet, dite_eq_right h]
      rw [hf_eq, preStageErrorField_apply, dite_eq_right h]
      ring

private lemma prestage_compression_at_switch_aux {m : ℕ} (hm : 1 ≤ m) {L α Tu : ℝ}
    (hL : 0 ≤ L) (hα0 : 0 < α) (hTu : 0 < Tu) {κ k : Fin m → ℝ}
    {V : (Fin m → ℝ) → ℝ} {gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ}
    {c₀ Ccoord Csig Cnoise Clip : ℝ}
    (hc₀ : 0 < c₀) (hCcoord : 0 < Ccoord) (hCsig : 0 < Csig) (hCnoise : 0 < Cnoise)
    (hClip : 0 < Clip) (hV0 : V 0 = 0) (hV_nn : ∀ x, 0 ≤ V x) (hV_cont : Continuous V)
    (hV_coord : ∀ (x : Fin m → ℝ) (i : Fin m), |x i| ≤ Ccoord * (V x) ^ preStageWeight m α i)
    (hV_fderiv : ∀ x : Fin m → ℝ, x ≠ 0 → HasFDerivAt V (gradV x) x)
    (hgrad_lip : ∀ x : Fin m → ℝ, 1 / 4 ≤ V x → ‖gradV x‖ ≤ Clip)
    (hdiss : ∀ {L η n_t d_y : ℝ} {x : Fin m → ℝ},
      0 ≤ L → 0 ≤ η → |n_t| ≤ η → |d_y| ≤ L → 1 ≤ V x → η ≤ V x →
        gradV x (preStageErrorField α k n_t d_y x) ≤
          -c₀ * (V x) ^ (1 + α / (m : ℝ)) + Csig * L +
            Cnoise * (V x) ^ (α / (m : ℝ)) * η)
    {y n : ℝ → ℝ} {η : ℝ}
    (hy_cd : ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y)
    (hy_lip : LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y))
    (hη : 0 ≤ η) (hn_bdd : ∀ t ≥ 0, |n t| ≤ η)
    {z : ℝ → Fin m → ℝ}
    (hz : IsNonautDiffInclusionSolOn
      (uniformDifferentiatorField m Tu α κ k (fun t ↦ y t + n t)) 0 Tu z)
    (i : Fin m) :
    |z Tu i - iteratedDeriv i.val y Tu| ≤
      Ccoord * (max (preStageThreshold m α c₀ Csig Cnoise L η)
        (1 / 2 + (α * c₀ * Tu / (2 * (m : ℝ))) ^ (-(m : ℝ) / α))) ^ preStageWeight m α i + 1 := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let yHat : ℝ → ℝ := fun t ↦ y t + n t
  let vJet : ℝ → Fin m → ℝ := fun s j ↦
    if h : j.val + 1 < m then signalJet m y s ⟨j.val + 1, h⟩
    else deriv (iteratedDeriv (m - 1) y) s
  obtain ⟨hvJet_int, hJet_rep, hae_Jet⟩ := signalJet_integral_and_ae_deriv hm hTu.le hy_cd hy_lip
  have hvJet_i : IntervalIntegrable vJet volume 0 Tu :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hTu.le).mpr hvJet_int
  obtain ⟨vz, hvz_int, hz_rep, hae_vz⟩ := isNonautDiffInclusionSolOn_iff.mp hz
  let e : ℝ → Fin m → ℝ := fun t ↦ z t - signalJet m y t
  have he_cont : ContinuousOn e (Icc 0 Tu) :=
    (hz.isAbsolutelyContinuousOn.continuousOn hTu.le).sub
      (continuous_signalJet hm hy_cd).continuousOn
  obtain ⟨Me, hMe_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn he_cont
  set Re : ℝ := max 0 Me
  have hRe_nn : 0 ≤ Re := le_max_left 0 Me
  have he_norm_le : ∀ s ∈ Icc 0 Tu, ‖e s‖ ≤ Re := fun s hs ↦
    (hMe_raw s hs).trans (le_max_right 0 Me)
  let ve : ℝ → Fin m → ℝ := fun s ↦ vz s - vJet s
  have hve_int : IntervalIntegrable ve volume 0 Tu := hvz_int.sub hvJet_i
  have he_rep : ∀ t ∈ Icc 0 Tu, e t = e 0 + ∫ s in 0..t, ve s := fun t ht ↦ by
    have hsub : uIcc 0 t ⊆ uIcc 0 Tu := by
      rw [uIcc_of_le ht.1, uIcc_of_le hTu.le]; exact Icc_subset_Icc_right ht.2
    simp only [e, ve]
    rw [hz_rep t ht, hJet_rep t ht,
      intervalIntegral.integral_sub (hvz_int.mono_set hsub) (hvJet_i.mono_set hsub)]
    abel
  have hae_ve_eq : ∀ᵐ s ∂volume.restrict (Icc 0 Tu),
      ve s = preStageErrorField α k (n s) (deriv (iteratedDeriv (m - 1) y) s) (e s) := by
    filter_upwards [hae_vz, ae_restrict_mem measurableSet_Icc, ae_ne_point Tu 0 Tu]
      with s hs_mem hs hne
    rw [mem_uniformDifferentiatorField_iff] at hs_mem
    have hθ : differentiatorSwitch Tu s = 0 := differentiatorSwitch_of_lt (hs.2.lt_of_ne hne)
    ext j
    have hsj := hs_mem j
    have he1 : z s ⟨0, j.pos⟩ - yHat s = e s ⟨0, j.pos⟩ - n s := by
      simp only [e, yHat, Pi.sub_apply, signalJet_apply, iteratedDeriv_zero]; ring
    dsimp only at hsj
    rw [he1, hθ] at hsj
    by_cases h : j.val + 1 < m
    · simp only [dite_eq_left h] at hsj
      simp only [ve, Pi.sub_apply, hsj, vJet, dite_eq_left h, preStageErrorField_apply, e]
      ring
    · simp only [dite_eq_right h] at hsj
      obtain ⟨_, _, hvj⟩ := hsj
      simp only [ve, Pi.sub_apply, hvj, vJet, dite_eq_right h, preStageErrorField_apply]
      ring
  let pExp : Fin m → ℝ := fun j ↦
    if j.val + 1 < m then ((m : ℝ) + α * ((j.val + 1 : ℕ) : ℝ)) / (m : ℝ) else 1 + α
  have hpExp_pos : ∀ j : Fin m, 0 < pExp j := fun j ↦ by
    dsimp only [pExp]
    by_cases h : j.val + 1 < m <;> [rw [ite_eq_left h]; rw [ite_eq_right h]] <;> positivity
  let Ke : ℝ := L + Re + ∑ j : Fin m, |k j| * (Re + η) ^ pExp j
  have hKe_nn : 0 ≤ Ke := add_nonneg (add_nonneg hL hRe_nn) <|
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hae_ve_norm : ∀ᵐ s ∂volume.restrict (Icc 0 Tu), ‖ve s‖ ≤ Ke := by
    filter_upwards [hae_ve_eq, ae_restrict_mem measurableSet_Icc] with s hve_s hs
    rw [hve_s]
    refine (pi_norm_le_iff_of_nonneg hKe_nn).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs, preStageErrorField_apply]
    have harg : |e s ⟨0, j.pos⟩ - n s| ≤ Re + η := by
      have h1 := abs_add_le (e s ⟨0, j.pos⟩) (-n s)
      rw [← sub_eq_add_neg, abs_neg] at h1
      have he0_abs : |e s ⟨0, j.pos⟩| ≤ Re :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (e s) ⟨0, j.pos⟩).trans (he_norm_le s hs)
      linarith [hn_bdd s hs.1]
    have hj_sum : |k j| * (Re + η) ^ pExp j ≤ ∑ l : Fin m, |k l| * (Re + η) ^ pExp l :=
      Finset.single_le_sum (f := fun l : Fin m ↦ |k l| * (Re + η) ^ pExp l)
        (fun l _ ↦ mul_nonneg (abs_nonneg _)
          (Real.rpow_nonneg (by positivity) _)) (Finset.mem_univ j)
    by_cases h : j.val + 1 < m
    · simp only [dite_eq_left h]
      have hpj : (((m : ℝ) + α * ((j.val + 1 : ℕ) : ℝ)) / (m : ℝ)) = pExp j := by simp [pExp, h]
      rw [hpj]
      have htri := abs_add_le (-k j * signedRpow (pExp j) (e s ⟨0, j.pos⟩ - n s))
        (e s ⟨j.val + 1, h⟩)
      rw [abs_mul, abs_neg, abs_signedRpow (hpExp_pos j)] at htri
      have hpow_le : |e s ⟨0, j.pos⟩ - n s| ^ pExp j ≤ (Re + η) ^ pExp j :=
        Real.rpow_le_rpow (abs_nonneg _) harg (hpExp_pos j).le
      have hsucc : |e s ⟨j.val + 1, h⟩| ≤ Re :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (e s) ⟨j.val + 1, h⟩).trans (he_norm_le s hs)
      have hkj_le := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg (k j))
      dsimp only [Ke]; linarith
    · simp only [dite_eq_right h]
      have hpj : 1 + α = pExp j := by simp [pExp, h]
      rw [hpj]
      have htri := abs_add_le (-k j * signedRpow (pExp j) (e s ⟨0, j.pos⟩ - n s))
        (-deriv (iteratedDeriv (m - 1) y) s)
      rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_neg, abs_signedRpow (hpExp_pos j)] at htri
      have hpow_le : |e s ⟨0, j.pos⟩ - n s| ^ pExp j ≤ (Re + η) ^ pExp j :=
        Real.rpow_le_rpow (abs_nonneg _) harg (hpExp_pos j).le
      have hkj_le := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg (k j))
      have hdy := abs_deriv_le_of_lipschitzWith_real hL hy_lip s
      dsimp only [Ke]; linarith
  have he_lip : LipschitzOnWith Ke.toNNReal e (Icc 0 Tu) :=
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hve_int he_rep
      (hae_ve_norm.mono fun s hs ↦ by rwa [Real.coe_toNNReal Ke hKe_nn])
  have hae_e_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 Tu),
      HasDerivAt e (preStageErrorField α k (n s) (deriv (iteratedDeriv (m - 1) y) s) (e s)) s := by
    have hve_int_Icc := (intervalIntegrable_iff_integrableOn_Icc_of_le hTu.le).mp hve_int
    have hae_raw := ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hTu.le hve_int_Icc).mpr he_rep).2
    filter_upwards [hae_raw, hae_ve_eq] with s hds hve_s
    rwa [hve_s] at hds
  let U : (Fin m → ℝ) → ℝ := fun x ↦ halfMaxZeroSq (V x - 1 / 2)
  let u_curve : ℝ → ℝ := fun t ↦ U (e t)
  have hu_ac : IsAbsolutelyContinuousOn u_curve 0 Tu :=
    isAbsolutelyContinuousOn_truncatedLyapunov_comp hClip hV0 hV_cont hV_fderiv hgrad_lip
      hTu.le he_lip
  let Rpre : ℝ := preStageThreshold m α c₀ Csig Cnoise L η
  have hRpre_ge2 : 2 ≤ Rpre := two_le_preStageThreshold m α c₀ Csig Cnoise L η
  let Vbound : ℝ := max Rpre (1 / 2 + (α * c₀ * Tu / (2 * (m : ℝ))) ^ (-(m : ℝ) / α))
  have hVeTu_le : V (e Tu) ≤ Vbound := by
    by_contra hgt_V; push Not at hgt_V
    have hgt_Rpre : Rpre < V (e Tu) := (le_max_left _ _).trans_lt hgt_V
    have hgt_pow : 1 / 2 + (α * c₀ * Tu / (2 * (m : ℝ))) ^ (-(m : ℝ) / α) < V (e Tu) :=
      (le_max_right _ _).trans_lt hgt_V
    have hVe_cont : ContinuousOn (fun t ↦ V (e t)) (Icc 0 Tu) := hV_cont.comp_continuousOn he_cont
    by_cases hex_sub : ∃ t ∈ Icc 0 Tu, V (e t) ≤ Rpre
    · obtain ⟨t₀, ht₀_mem, ht₀_le⟩ := hex_sub
      let S : Set ℝ := Icc 0 Tu ∩ {t | V (e t) ≤ Rpre}
      have hS_bdd : BddAbove S := ⟨Tu, fun _ ht ↦ ht.1.2⟩
      set t₁ : ℝ := sSup S
      have ht₁_mem : t₁ ∈ S :=
        (hVe_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
          ⟨t₀, ht₀_mem, ht₀_le⟩ hS_bdd
      have ht₁_le : V (e t₁) ≤ Rpre := ht₁_mem.2
      have ht₁_lt : t₁ < Tu := lt_of_le_of_ne ht₁_mem.1.2 fun hEq ↦
        not_lt_of_ge ht₁_le (hEq ▸ hgt_Rpre)
      have hu_sub_d : ∀ᵐ s ∂volume.restrict (Icc t₁ Tu), deriv u_curve s ≤ 0 := by
        have hsub : Icc t₁ Tu ⊆ Icc 0 Tu := Icc_subset_Icc_left ht₁_mem.1.1
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae_e_deriv,
          ae_restrict_mem measurableSet_Icc, ae_ne_point t₁ t₁ Tu] with s hde hsmem hne
        have hs_gt : Rpre < V (e s) := by
          by_contra hle; push Not at hle
          exact not_le_of_gt (hsmem.1.lt_of_ne' hne)
            (le_csSup hS_bdd ⟨⟨ht₁_mem.1.1.trans hsmem.1, hsmem.2⟩, hle⟩)
        have hs_Tu : s ∈ Icc 0 Tu := hsub hsmem
        have hdU : HasDerivAt u_curve
            (max 0 (V (e s) - 1 / 2) *
              gradV (e s) (preStageErrorField α k (n s)
                (deriv (iteratedDeriv (m - 1) y) s) (e s))) s := by
          change HasDerivAt (U ∘ e) _ s
          exact ((hasFDerivAt_truncatedLyapunov hV0 hV_cont hV_fderiv (e s)).comp_hasDerivAt
            s hde).congr_deriv (by simp [smul_eq_mul])
        rw [hdU.deriv]
        have hneg := preStageErrorField_le_half_neg hm hα0 hc₀ hCsig hCnoise hdiss hL hη
          (hn_bdd s hs_Tu.1) (abs_deriv_le_of_lipschitzWith_real hL hy_lip s) hs_gt.le
        exact mul_nonpos_of_nonneg_of_nonpos (le_max_left 0 _)
          (hneg.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (hV_nn _) _)))
      have hu_le := antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht₁_lt.le
        (hu_ac.mono ht₁_mem.1.1 ht₁_lt.le le_rfl) hu_sub_d
      have hmax_Tu : max 0 (V (e Tu) - 1 / 2) = V (e Tu) - 1 / 2 :=
        max_eq_right (by linarith [hRpre_ge2, hgt_Rpre])
      have hmax_t1 : max 0 (V (e t₁) - 1 / 2) ≤ Rpre - 1 / 2 :=
        max_le (by linarith [hRpre_ge2]) (by linarith)
      have hsq1 : (max 0 (V (e t₁) - 1 / 2)) ^ 2 ≤ (Rpre - 1 / 2) ^ 2 :=
        pow_le_pow_left₀ (le_max_left 0 _) hmax_t1 2
      have hsq_Tu : (V (e Tu) - 1 / 2) ^ 2 ≤ (Rpre - 1 / 2) ^ 2 := by
        dsimp only [u_curve, U, halfMaxZeroSq] at hu_le
        rw [hmax_Tu] at hu_le
        linarith
      have hle_Rpre : V (e Tu) - 1 / 2 ≤ Rpre - 1 / 2 :=
        nonneg_le_nonneg_of_sq_le_sq (by linarith [hRpre_ge2]) (by simpa only [sq] using hsq_Tu)
      linarith
    · push Not at hex_sub
      set β : ℝ := α / (m : ℝ)
      have hβ_pos : 0 < β := div_pos hα0 hm_pos
      have h2u_pos : ∀ t ∈ Icc 0 Tu, 0 < 2 * u_curve t := fun t ht ↦ by
        have hv_gt : 2 < V (e t) := hRpre_ge2.trans_lt (hex_sub t ht)
        dsimp only [u_curve, U, halfMaxZeroSq]
        rw [max_eq_right (by linarith)]
        nlinarith
      let ψ : ℝ → ℝ := fun w ↦ (2 * w) ^ (-β / 2)
      have hΦ_ac : AbsolutelyContinuousOnInterval (fun t ↦ ψ (u_curve t)) 0 Tu :=
        (hu_ac.absolutelyContinuousOnInterval hTu.le).comp_of_contDiffAt (φ := ψ)
          fun w ⟨s, hs, hEq⟩ ↦ ((Real.contDiffAt_rpow_const_of_ne (by
            change 2 * w ≠ 0; rw [← hEq]; exact (h2u_pos s (uIcc_of_le hTu.le ▸ hs)).ne')).comp w
            (contDiffAt_const.mul contDiffAt_id)).of_le le_top
      have hΦ_d : ∀ᵐ t ∂volume.restrict (Icc 0 Tu),
          β * c₀ / 2 ≤ deriv (fun s ↦ ψ (u_curve s)) t := by
        filter_upwards [hae_e_deriv, ae_restrict_mem measurableSet_Icc] with t hde htmem
        have hv_gt : Rpre < V (e t) := hex_sub t htmem
        have hv_gt2 : 2 < V (e t) := hRpre_ge2.trans_lt hv_gt
        set q : ℝ := V (e t) - 1 / 2
        have hq_pos : 0 < q := by dsimp only [q]; linarith
        have hq_le_V : q ≤ V (e t) := by dsimp only [q]; linarith
        have h2u_eq : 2 * u_curve t = q ^ 2 := by
          dsimp only [u_curve, U, halfMaxZeroSq, q]
          rw [max_eq_right hq_pos.le]; ring
        have hdu : HasDerivAt u_curve
            (q * gradV (e t) (preStageErrorField α k (n t)
              (deriv (iteratedDeriv (m - 1) y) t) (e t))) t := by
          change HasDerivAt (U ∘ e) _ t
          exact ((hasFDerivAt_truncatedLyapunov hV0 hV_cont hV_fderiv (e t)).comp_hasDerivAt
            t hde).congr_deriv (by
              dsimp only [q]
              rw [max_eq_right hq_pos.le, smul_apply, smul_eq_mul])
        have hneg := preStageErrorField_le_half_neg hm hα0 hc₀ hCsig hCnoise hdiss hL hη
          (hn_bdd t htmem.1) (abs_deriv_le_of_lipschitzWith_real hL hy_lip t) hv_gt.le
        have hq_pow : q ^ (1 + β) ≤ (V (e t)) ^ (1 + β) :=
          Real.rpow_le_rpow hq_pos.le hq_le_V (by positivity)
        have hdu_le : deriv u_curve t ≤ -(c₀ / 2) * q ^ (2 + β) := by
          rw [hdu.deriv]
          have h1 : gradV (e t) (preStageErrorField α k (n t)
              (deriv (iteratedDeriv (m - 1) y) t) (e t)) ≤ -(c₀ / 2) * q ^ (1 + β) :=
            hneg.trans (by nlinarith)
          calc q * gradV (e t) _ ≤ q * (-(c₀ / 2) * q ^ (1 + β)) :=
                mul_le_mul_of_nonneg_left h1 hq_pos.le
            _ = -(c₀ / 2) * (q * q ^ (1 + β)) := by ring
            _ = -(c₀ / 2) * q ^ (2 + β) := by
                rw [← Real.rpow_one_add' hq_pos.le (by positivity),
                  show 1 + (1 + β) = 2 + β by ring]
        have h2w_pos : 0 < 2 * u_curve t := h2u_pos t htmem
        have hd_comp : HasDerivAt (fun s ↦ ψ (u_curve s))
            ((-β / 2) * (2 * u_curve t) ^ (-β / 2 - 1) * (2 * deriv u_curve t)) t :=
          (HasDerivAt.comp (h₂ := fun w : ℝ ↦ w ^ (-β / 2)) (h := fun s ↦ 2 * u_curve s) t
            (Real.hasDerivAt_rpow_const (p := -β / 2) (Or.inl h2w_pos.ne'))
            (hdu.deriv ▸ hdu |>.const_mul 2)).congr_deriv (by ring)
        rw [hd_comp.deriv]
        have hpow_simp : (2 * u_curve t) ^ (-β / 2 - 1) = q ^ (-β - 2) := by
          rw [h2u_eq, ← Real.rpow_natCast q 2, ← Real.rpow_mul hq_pos.le]
          congr 1; push_cast; ring
        have hcoeff_np : (-β / 2) * (2 * u_curve t) ^ (-β / 2 - 1) * 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg h2w_pos.le _))
            two_pos.le
        have hmid : β * c₀ / 2 =
            (-β / 2) * (2 * u_curve t) ^ (-β / 2 - 1) * (2 * (-(c₀ / 2) * q ^ (2 + β))) := by
          rw [hpow_simp,
            show (-β / 2) * q ^ (-β - 2) * (2 * (-(c₀ / 2) * q ^ (2 + β))) =
              (β * c₀ / 2) * (q ^ (-β - 2) * q ^ (2 + β)) by ring,
            ← Real.rpow_add hq_pos, show -β - 2 + (2 + β) = 0 by ring, Real.rpow_zero, mul_one]
        linarith [mul_le_mul_of_nonpos_left hdu_le hcoeff_np]
      have hint_ge : β * c₀ * Tu / 2 ≤ ψ (u_curve Tu) - ψ (u_curve 0) := by
        rw [← hΦ_ac.integral_deriv_eq_sub]
        exact (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring :
          β * c₀ * Tu / 2 = ∫ _t in 0..Tu, (β * c₀ / 2)).trans_le
          (intervalIntegral.integral_mono_ae_restrict hTu.le intervalIntegrable_const
            hΦ_ac.intervalIntegrable_deriv hΦ_d)
      have hψ0_pos : 0 < ψ (u_curve 0) :=
        Real.rpow_pos_of_pos (h2u_pos 0 ⟨le_rfl, hTu.le⟩) _
      set qTu : ℝ := V (e Tu) - 1 / 2
      have hqTu_pos : 0 < qTu := by dsimp only [qTu]; linarith [hRpre_ge2, hgt_Rpre]
      have hψTu_eq : ψ (u_curve Tu) = (qTu ^ β)⁻¹ := by
        dsimp only [ψ, u_curve, U, halfMaxZeroSq]
        rw [max_eq_right hqTu_pos.le,
          show 2 * (1 / 2 * qTu ^ 2) = qTu ^ 2 by ring,
          ← Real.rpow_natCast qTu 2, ← Real.rpow_mul hqTu_pos.le,
          show (2 : ℕ) * (-β / 2) = -β by push_cast; ring, Real.rpow_neg hqTu_pos.le]
      have hinv_gt : β * c₀ * Tu / 2 < (qTu ^ β)⁻¹ := by linarith [hint_ge, hψTu_eq]
      have hlhs_pos : 0 < β * c₀ * Tu / 2 := by positivity
      have hq_pow_lt : qTu ^ β < (β * c₀ * Tu / 2)⁻¹ :=
        (lt_inv_comm₀ hlhs_pos (Real.rpow_pos_of_pos hqTu_pos β)).mp hinv_gt
      have hq_lt : qTu < ((β * c₀ * Tu / 2)⁻¹) ^ (1 / β) := by
        have h := Real.rpow_lt_rpow (Real.rpow_nonneg hqTu_pos.le β) hq_pow_lt
          (one_div_pos.mpr hβ_pos)
        rwa [← Real.rpow_mul hqTu_pos.le, mul_one_div_cancel hβ_pos.ne', Real.rpow_one] at h
      have hrhs_eq : ((β * c₀ * Tu / 2)⁻¹) ^ (1 / β) =
          (α * c₀ * Tu / (2 * (m : ℝ))) ^ (-(m : ℝ) / α) := by
        rw [← Real.rpow_neg_one (β * c₀ * Tu / 2), ← Real.rpow_mul hlhs_pos.le]
        have hb1 : β * c₀ * Tu / 2 = α * c₀ * Tu / (2 * (m : ℝ)) := by
          dsimp only [β]; field_simp [hm_pos.ne']
        have hb2 : (-1 : ℝ) * (1 / β) = -(m : ℝ) / α := by
          dsimp only [β]; field_simp [hα0.ne', hm_pos.ne']
        rw [hb1, hb2]
      rw [hrhs_eq] at hq_lt
      dsimp only [qTu] at hq_lt
      linarith
  have hei : |e Tu i| ≤ Ccoord * (Vbound) ^ preStageWeight m α i :=
    (hV_coord (e Tu) i).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hV_nn _) hVeTu_le
        (zero_lt_one.trans_le (one_le_preStageWeight hα0.le i)).le)
      hCcoord.le
  have he_eq : z Tu i - iteratedDeriv i.val y Tu = e Tu i := by
    simp [e, signalJet_apply]
  rw [he_eq]
  linarith

/-- **Positive-Degree Homogeneous Pre-Stage Existence and Uniform Compression Theorem**:
for every order `1 ≤ m`, top-derivative Lipschitz constant `0 ≤ L`, and Hurwitz observer gain
vector `k : Fin m → ℝ`, there exists `αBar > 0` such that for all `0 < α < αBar` and `0 < Tu`,
there exists an initial-state-independent switching radius `rSwitch : ℝ → Fin m → ℝ`
(`0 < rSwitch η i`) for which every `C^{m-1}` signal `y` with `L`-Lipschitz `(m - 1)`-th derivative
and every measurable noise `|n(t)| ≤ η` on `[0, ∞)` admit pre-stage Filippov solutions on `[0, Tu]`
from all initial states `z₀ : Fin m → ℝ`, and every pre-stage solution enters
`{e | ∀ i, |e i| ≤ rSwitch η i}` at `t = Tu`. -/
theorem exists_preStageAlphaBar_and_compression (m : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L)
    {k : Fin m → ℝ} (hk : IsHurwitzObserverGains k) :
    ∃ αBar : ℝ, 0 < αBar ∧
      ∀ {α Tu : ℝ}, 0 < α → α < αBar → 0 < Tu →
        ∃ rSwitch : ℝ → Fin m → ℝ,
          (∀ (η : ℝ) (i : Fin m), 0 ≤ η → 0 < rSwitch η i) ∧
          ∀ (κ : Fin m → ℝ) {y n : ℝ → ℝ} {η : ℝ},
            ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y →
            LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y) →
            Measurable n → 0 ≤ η → (∀ t ≥ 0, |n t| ≤ η) →
            (∀ z₀ : Fin m → ℝ, ∃ z : ℝ → Fin m → ℝ, z 0 = z₀ ∧
              IsNonautDiffInclusionSolOn
                (uniformDifferentiatorField m Tu α κ k (fun t ↦ y t + n t)) 0 Tu z) ∧
            (∀ z : ℝ → Fin m → ℝ,
              IsNonautDiffInclusionSolOn
                (uniformDifferentiatorField m Tu α κ k (fun t ↦ y t + n t)) 0 Tu z →
              ∀ i : Fin m, |z Tu i - iteratedDeriv i.val y Tu| ≤ rSwitch η i) := by
  obtain ⟨αBar, hαBar, hLyap⟩ := exists_preStageLyapunov m hm hk
  refine ⟨αBar, hαBar, fun {α Tu} hα0 hα_lt hTu ↦ ?_⟩
  obtain ⟨V, gradV, c₀, Ccoord, Csig, Cnoise, Clip, hc₀, hCcoord, hCsig, hCnoise, hClip,
    hV0, hV_nn, _, hV_cont, hV_coord, hV_fderiv, hgrad_lip, hdiss⟩ := hLyap hα0 hα_lt
  let rSwitch : ℝ → Fin m → ℝ := fun η i ↦
    Ccoord * (max (preStageThreshold m α c₀ Csig Cnoise L η)
      (1 / 2 + (α * c₀ * Tu / (2 * (m : ℝ))) ^ (-(m : ℝ) / α))) ^ preStageWeight m α i + 1
  have hrSwitch_pos : ∀ (η : ℝ) (i : Fin m), 0 ≤ η → 0 < rSwitch η i := fun η i _ ↦ by
    dsimp only [rSwitch]
    have hv : 0 < max (preStageThreshold m α c₀ Csig Cnoise L η)
        (1 / 2 + (α * c₀ * Tu / (2 * (m : ℝ))) ^ (-(m : ℝ) / α)) :=
      lt_of_lt_of_le two_pos
        ((two_le_preStageThreshold m α c₀ Csig Cnoise L η).trans (le_max_left _ _))
    positivity
  exact ⟨rSwitch, hrSwitch_pos, fun κ {y n η} hy_cd hy_lip hn_meas hη hn_bdd ↦
    ⟨fun z₀ ↦ exists_prestage_solOn_aux hm hL hα0 hTu hc₀ hCcoord hCsig hCnoise hClip
        hV0 hV_nn hV_cont hV_coord hV_fderiv hgrad_lip hdiss hy_cd hy_lip hn_meas hη hn_bdd z₀,
     fun z hz i ↦ prestage_compression_at_switch_aux hm hL hα0 hTu hc₀ hCcoord hCsig hCnoise hClip
        hV0 hV_nn hV_cont hV_coord hV_fderiv hgrad_lip hdiss hy_cd hy_lip hη hn_bdd hz i⟩⟩

/-- Non-degenerate noiseless witness instantiating `ODE.exists_preStageAlphaBar_and_compression`
on `ODE.binomialObserverGains m 1` with zero signal and `Tu = 1`. -/
theorem exists_preStageAlphaBar_noiseless_witness (m : ℕ) (hm : 1 ≤ m) :
    ∃ (k : Fin m → ℝ) (α : ℝ) (r₀ : Fin m → ℝ),
      IsHurwitzObserverGains k ∧ 0 < α ∧ (∀ i : Fin m, 0 < r₀ i) ∧
      ∀ z₀ : Fin m → ℝ, ∃ z : ℝ → Fin m → ℝ,
        z 0 = z₀ ∧
        IsNonautDiffInclusionSolOn
          (uniformDifferentiatorField m 1 α (fun _ ↦ 1) k (fun _ ↦ 0)) 0 1 z ∧
        ∀ i : Fin m, |z 1 i| ≤ r₀ i := by
  have hk := isHurwitzObserverGains_binomialObserverGains (m := m) zero_lt_one
  obtain ⟨αBar, hαBar, hComp⟩ :=
    exists_preStageAlphaBar_and_compression m hm (L := 0) le_rfl hk
  obtain ⟨rSwitch, hrPos, hMain⟩ := hComp (half_pos hαBar) (half_lt_self hαBar) zero_lt_one
  have h0 := hMain (fun _ ↦ 1) (y := fun _ ↦ 0) (n := fun _ ↦ 0) (η := 0)
    contDiff_const (by simp)
    measurable_const le_rfl (fun _ _ ↦ by simp)
  refine ⟨binomialObserverGains m 1, αBar / 2, rSwitch 0, hk, half_pos hαBar,
    fun i ↦ hrPos 0 i le_rfl, fun z₀ ↦ ?_⟩
  obtain ⟨z, hz0, hz_sol⟩ := h0.1 z₀
  have hz_sol' : IsNonautDiffInclusionSolOn
      (uniformDifferentiatorField m 1 (αBar / 2) (fun _ ↦ 1) (binomialObserverGains m 1)
        (fun _ ↦ 0)) 0 1 z := by
    simpa only [add_zero] using hz_sol
  refine ⟨z, hz0, hz_sol', fun i ↦ ?_⟩
  have hbd := h0.2 z hz_sol i
  have hit0 : iteratedDeriv i.val (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0 := by
    rcases eq_or_ne i.val 0 with hi | hi
    · rw [hi, iteratedDeriv_zero]
    · simp
  simpa only [hit0, sub_zero] using hbd

end PreStageMain

end ODE
