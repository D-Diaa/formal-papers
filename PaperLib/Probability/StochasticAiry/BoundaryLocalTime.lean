module

public import PaperLib.Probability.StochasticAiry.LocalTimeConvergence
public import PaperLib.Probability.StochasticAiry.LocalTimeMeasurability

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Exponential Moments of the Origin Boundary Local Time

Establishes the uniform-in-space exponential moment bound for the origin boundary local time
`originBoundaryLocalTime t x B` of a diagonal reflected Brownian bridge `X_t^{x,x}`
(`[GL0, Lem. 5.6]`): for every `α : ℝ`, there exist `C_b > 0` and `c_b > 0` such that for all
`t > 0` and `x > 0`, `ω ↦ exp (α * originBoundaryLocalTime t x B ω)` is integrable under
`reflectedBridgeMeasure P_B` with expectation at most `C_b * exp (c_b * (√t + t))`.

## Main declarations

* `ProbabilityTheory.integral_exp_originBoundaryLocalTime_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Measurable Pathwise Cutoff Functionals and Midpoint Reduction -/

section CutoffAndMidpoint

private lemma isFiniteMeasure_Ioc_bdry (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private def pathRiemannAvgBdry (t : ℝ) (φ : ℝ → ℝ) (N : ℕ) (f : ℝ≥0 → ℝ) : ℝ :=
  (t / ((N : ℝ) + 1)) * ∑ j : Fin (N + 1),
    φ (f (((((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) * t).toNNReal)

private def pathLimIocBdry (t : ℝ) (φ : ℝ → ℝ) (f : ℝ≥0 → ℝ) : ℝ :=
  (Filter.liminf (fun N : ℕ ↦ ENNReal.ofReal (pathRiemannAvgBdry t φ N f)) atTop).toReal

private lemma measurable_pathLimIocBdry (t : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (pathLimIocBdry t φ) := by
  have hm (N : ℕ) : Measurable (fun f ↦ ENNReal.ofReal (pathRiemannAvgBdry t φ N f)) := by
    simp only [pathRiemannAvgBdry]
    exact (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin (N + 1)))
      fun j _ ↦ hφ.comp (measurable_pi_apply _))).ennreal_ofReal
  exact (Measurable.liminf hm).ennreal_toReal

private lemma tendsto_riemannSum_Ioc_bdry {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 t)) :
    Tendsto (fun N : ℕ ↦ (t / ((N : ℝ) + 1)) * ∑ j : Fin (N + 1),
        f (((((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) * t))
      atTop (𝓝 (∫ s in Set.Ioc (0 : ℝ) t, f s)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / (2 * t)) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hδ_pos ht)
  filter_upwards [eventually_ge_atTop M] with N hN
  let h := t / ((N : ℝ) + 1); have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ := by
    have h1 : 1 / ((N : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hN 1)
    calc h = t * (1 / ((N : ℝ) + 1)) := by ring
      _ ≤ t * (1 / ((M : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 ht.le
      _ < t * (δ / t) := mul_lt_mul_of_pos_left hM ht
      _ = δ := mul_div_cancel₀ _ ht.ne'
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have haN : a (N + 1) = t := by
    dsimp [a, h]; push_cast; field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
  have hfull : (∫ s in Set.Ioc 0 t, f s) =
      ∑ j : Fin (N + 1), ∫ s in Set.Ioc (a j) (a (j + 1)), f s := by
    have hadj : ∑ j ∈ Finset.range (N + 1), ∫ s in a j..a (j + 1), f s =
        ∫ s in Set.Ioc 0 t, f s := by
      rw [intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_,
        show a 0 = 0 by simp [a], haN, intervalIntegral.integral_of_le ht.le]
      refine (hf.mono fun s hs ↦ ?_).intervalIntegrable
      have hk' : a (k + 1) ≤ t := by
        rw [← haN]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh_pos.le
      rw [Set.uIcc_of_le (by dsimp [a]; push_cast; linarith : a k ≤ a (k + 1))] at hs
      exact ⟨(mul_nonneg (Nat.cast_nonneg k) hh_pos.le).trans hs.1, hs.2.trans hk'⟩
    rw [← hadj, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by dsimp [a]; push_cast; linarith)]
  have hriem : (t / ((N : ℝ) + 1)) * ∑ j : Fin (N + 1),
        f (((((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) * t) =
      ∑ j : Fin (N + 1), ∫ _ in Set.Ioc (a j) (a (j + 1)), f (a (j + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      show a (j + 1) - a j = h by dsimp [a]; push_cast; ring, ENNReal.toReal_ofReal hh_pos.le,
      smul_eq_mul, show (((((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) * t) = a (j + 1) by
        dsimp [a, h]; push_cast; ring]
  have hterm (j : Fin (N + 1)) :
      ‖(∫ _ in Set.Ioc (a j) (a (j + 1)), f (a (j + 1))) -
        (∫ s in Set.Ioc (a j) (a (j + 1)), f s)‖ ≤ h * (ε / (2 * t)) := by
    have hj_le : a (j + 1) ≤ t := by
      rw [← haN]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) hh_pos.le
    have hdiff : a (j + 1) - a j = h := by dsimp [a]; push_cast; ring
    have hsub : Set.Ioc (a j) (a (j + 1)) ⊆ Set.Icc 0 t := fun s hs ↦
      ⟨(mul_nonneg (Nat.cast_nonneg _) hh_pos.le).trans hs.1.le, hs.2.trans hj_le⟩
    rw [← integral_sub (integrable_const _) (hf.integrableOn_Icc.mono_set hsub)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm1 : (∫ s in Set.Ioc (a j) (a (j + 1)), ‖f (a (j + 1)) - f s‖) ≤
        ∫ _ in Set.Ioc (a j) (a (j + 1)), (ε / (2 * t)) :=
      setIntegral_mono_on ((integrable_const _).sub (hf.integrableOn_Icc.mono_set hsub)).norm
        (integrable_const _) measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hδ _ ⟨by positivity, hj_le⟩ _ (hsub hs)
            (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1])).le
    rwa [setIntegral_const, Measure.real_def, Real.volume_Ioc, hdiff,
      ENNReal.toReal_ofReal hh_pos.le, smul_eq_mul] at hm1
  rw [Real.dist_eq, hriem, hfull, ← Finset.sum_sub_distrib]
  calc ‖∑ j : Fin (N + 1), _‖ ≤ ∑ j : Fin (N + 1), ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (N + 1), (h * (ε / (2 * t))) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ε / 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; dsimp [h]
                    field_simp [(by positivity : t ≠ 0)]
    _ < ε := half_lt_self hε

private lemma pathLimIocBdry_eq_integral {t : ℝ} (ht : 0 < t) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ_nn : ∀ z, 0 ≤ φ z) {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    pathLimIocBdry t φ f = ∫ s in Set.Ioc (0 : ℝ) t, φ (f s.toNNReal) := by
  have htend : Tendsto (fun N ↦ ENNReal.ofReal (pathRiemannAvgBdry t φ N f)) atTop
      (𝓝 (ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ) t, φ (f s.toNNReal)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_riemannSum_Ioc_bdry ht (hφ.comp (hf.comp continuous_real_toNNReal)).continuousOn)
  rw [pathLimIocBdry, htend.liminf_eq,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hφ_nn _)]

private def bdryHat (ε y : ℝ) : ℝ := max 0 (min 1 (2 - |y| / ε))

private lemma continuous_bdryHat (ε : ℝ) : Continuous (bdryHat ε) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_abs.div_const ε)))

private lemma bdryHat_nonneg (ε y : ℝ) : 0 ≤ bdryHat ε y := le_max_left _ _

private lemma bdryHat_le_one (ε y : ℝ) : bdryHat ε y ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma bdryHat_abs (ε y : ℝ) : bdryHat ε |y| = bdryHat ε y := by simp [bdryHat]

private lemma indicator_Ico_le_bdryHat {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    (Set.Ico 0 ε).indicator (fun _ ↦ (1 : ℝ)) y ≤ bdryHat ε y := by
  by_cases hy : y ∈ Set.Ico 0 ε
  · rw [Set.indicator_of_mem hy]; dsimp [bdryHat]
    have h1 : |y| / ε ≤ 1 := (div_le_one hε).mpr (by rw [abs_of_nonneg hy.1]; exact hy.2.le)
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · rw [Set.indicator_of_notMem hy]; exact bdryHat_nonneg ε y

private lemma bdryHat_le_indicator_Ioo {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    bdryHat ε y ≤ (Set.Ioo (-2 * ε) (2 * ε)).indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases hy : |y| < 2 * ε
  · have hy' := abs_lt.mp hy
    rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨by linarith [hy'.1], hy'.2⟩)]
    exact bdryHat_le_one ε y
  · have hge : 2 ≤ |y| / ε := (le_div_iff₀ hε).mpr (not_lt.mp hy)
    rw [Set.indicator_of_notMem
      (mt Set.mem_Ioo.mp fun h ↦ hy (abs_lt.mpr ⟨by linarith [h.1], h.2⟩))]
    dsimp [bdryHat]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private def bdryOcc (t : ℝ) (n : ℕ) (f : ℝ≥0 → ℝ) : ℝ :=
  (1 / (2 * localTimeScale n)) * pathLimIocBdry t (bdryHat (localTimeScale n)) f

private lemma bdryOcc_nonneg (t : ℝ) (n : ℕ) (f : ℝ≥0 → ℝ) : 0 ≤ bdryOcc t n f := by
  have := localTimeScale_pos n
  exact mul_nonneg (by positivity) ENNReal.toReal_nonneg

private lemma measurable_bdryOcc (t : ℝ) (n : ℕ) : Measurable (bdryOcc t n) :=
  measurable_const.mul (measurable_pathLimIocBdry t (continuous_bdryHat _).measurable)

private lemma bdryOcc_eq_of_continuous {t : ℝ} (ht : 0 < t) (n : ℕ) {f : ℝ≥0 → ℝ}
    (hf : Continuous f) :
    bdryOcc t n f = (1 / (2 * localTimeScale n)) *
      ∫ s in Set.Ioc (0 : ℝ) t, bdryHat (localTimeScale n) (f s.toNNReal) := by
  rw [bdryOcc, pathLimIocBdry_eq_integral ht (continuous_bdryHat _) (bdryHat_nonneg _) hf]

private lemma bdryOcc_split_half {X : ℝ≥0 → ℝ} (hX : Continuous X) {t : ℝ} (ht : 0 < t)
    (n : ℕ) :
    bdryOcc t n X = bdryOcc (t / 2) n (fun s ↦ X (min s (t / 2).toNNReal)) +
      bdryOcc (t / 2) n (fun s ↦ X (t.toNNReal - min s (t / 2).toNNReal)) := by
  have ht2 : 0 < t / 2 := half_pos ht
  have hint (c d : ℝ) : IntegrableOn (fun s : ℝ ↦ bdryHat (localTimeScale n) (X s.toNNReal))
      (Set.Ioc c d) volume :=
    ((continuous_bdryHat _).comp (hX.comp continuous_real_toNNReal)).continuousOn
      |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h1 : Continuous (fun s ↦ X (min s (t / 2).toNNReal)) :=
    hX.comp (continuous_id.min continuous_const)
  have h2 : Continuous (fun s ↦ X (t.toNNReal - min s (t / 2).toNNReal)) :=
    hX.comp (continuous_const.sub (continuous_id.min continuous_const))
  rw [bdryOcc_eq_of_continuous ht n hX, bdryOcc_eq_of_continuous ht2 n h1,
    bdryOcc_eq_of_continuous ht2 n h2, ← mul_add, ← Ioc_union_Ioc_eq_Ioc ht2.le (by linarith),
    setIntegral_union (disjoint_left.mpr fun _ (a : _ ∈ Set.Ioc _ _) (b : _ ∈ Set.Ioc _ _) ↦
      a.2.not_gt b.1) measurableSet_Ioc (hint 0 (t / 2)) (hint (t / 2) t)]
  congr 1; congr 1
  · exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [min_eq_left (Real.toNNReal_le_toNNReal hs.2)]
  · rw [← intervalIntegral.integral_of_le (by linarith : t / 2 ≤ t),
      ← intervalIntegral.integral_of_le ht2.le]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ bdryHat (localTimeScale n) (X s.toNNReal)) t (a := 0) (b := t / 2)
    rw [sub_zero, show t - t / 2 = t / 2 by ring] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ht2.le] at hu; congr 2; apply NNReal.eq
    rw [Real.coe_toNNReal _ (by linarith [hu.2]), NNReal.coe_sub ((min_le_right _ _).trans
        (Real.toNNReal_le_toNNReal (by linarith [hu.2]))),
      min_eq_left (Real.toNNReal_le_toNNReal hu.2), Real.coe_toNNReal _ ht.le,
      Real.coe_toNNReal _ hu.1]

private lemma reflectedHeatKernel_half_div_diag_le_bdry {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    reflectedHeatKernel (t / 2) y x / reflectedHeatKernel t x x ≤ 2 * Real.sqrt 2 := by
  have ht2 : 0 < t / 2 := half_pos ht
  have hnum : reflectedHeatKernel (t / 2) y x ≤ 2 / Real.sqrt (Real.pi * t) := by
    rw [reflectedHeatKernel_eq_div_sqrt_of_pos ht2,
      show 2 * Real.pi * (t / 2) = Real.pi * t by ring]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h1 : Real.exp (-(y - x) ^ 2 / (2 * (t / 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have h2 : Real.exp (-(y + x) ^ 2 / (2 * (t / 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    linarith
  have hden : 1 / Real.sqrt (2 * Real.pi * t) ≤ reflectedHeatKernel t x x := by
    rw [reflectedHeatKernel_eq_div_sqrt_of_pos ht, sub_self, zero_pow two_ne_zero, neg_zero,
      zero_div, Real.exp_zero]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le)
      (Real.sqrt_pos.mpr (by positivity)).le
  have hdiv : reflectedHeatKernel (t / 2) y x / reflectedHeatKernel t x x ≤
      (2 / Real.sqrt (Real.pi * t)) / (1 / Real.sqrt (2 * Real.pi * t)) :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  refine hdiv.trans_eq ?_
  have hpi_ne : Real.sqrt (Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sqrt_mul two_pos.le]
  field_simp [hpi_ne]

private lemma lintegral_midpoint_exp_bdryOcc_le
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {t x α : ℝ} (ht : 0 < t) (hx : 0 < x) (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal
        (Real.exp (α * bdryOcc t n (fun s ↦ reflectedBrownianBridge t x B s ω)))
      ∂(reflectedBridgeMeasure P_B)) ≤
      ENNReal.ofReal (2 * Real.sqrt 2) *
        ∫⁻ ω_B, ENNReal.ofReal
          (Real.exp (2 * α * bdryOcc (t / 2) n (fun s ↦ |x + reflectedContMod B s ω_B|))) ∂P_B := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let τ := t / 2; have hτ : 0 < τ := half_pos ht
  let F : (ℝ≥0 → ℝ) → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal (Real.exp (2 * α * bdryOcc τ n γ))
  have hF_meas : Measurable F :=
    ((measurable_const.mul (measurable_bdryOcc τ n)).exp).ennreal_ofReal
  let G : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (1 / 2 : ℝ) * (F p.1 + F p.2)
  have hG_meas : Measurable G :=
    measurable_const.mul ((hF_meas.comp measurable_fst).add (hF_meas.comp measurable_snd))
  have hpt (ω : Ω_B × ℝ) :
      ENNReal.ofReal (Real.exp (α * bdryOcc t n (fun s ↦ reflectedBrownianBridge t x B s ω))) ≤
        G (fun s ↦ reflectedBrownianBridge t x B (min s τ.toNNReal) ω,
          fun s ↦ reflectedBrownianBridge t x B (t.toNNReal - min s τ.toNNReal) ω) := by
    let γ₁ := fun s ↦ reflectedBrownianBridge t x B (min s τ.toNNReal) ω
    let γ₂ := fun s ↦ reflectedBrownianBridge t x B (t.toNNReal - min s τ.toNNReal) ω
    have hsplit := bdryOcc_split_half (continuous_reflectedBrownianBridge t x B ω) ht n
    dsimp [G, F]; rw [hsplit, mul_add, Real.exp_add]
    have hsq : (Real.exp (α * bdryOcc τ n γ₁) - Real.exp (α * bdryOcc τ n γ₂)) ^ 2 ≥ 0 :=
      sq_nonneg _
    have h1 : Real.exp (2 * α * bdryOcc τ n γ₁) = Real.exp (α * bdryOcc τ n γ₁) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (2 * α * bdryOcc τ n γ₂) = Real.exp (α * bdryOcc τ n γ₂) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by rw [h1, h2]; nlinarith)
  have hm_rhs : Measurable (fun y : ℝ ↦ ENNReal.ofReal (reflectedHeatKernel τ x y) *
      ∫⁻ ω', F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s ω')
        ∂(reflectedBridgeMeasure P_B)) :=
    ((measurable_uncurry_reflectedHeatKernel.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal).mul
      ((hF_meas.comp (measurable_pi_iff.mpr fun s ↦
        (measurable_uncurry_reflectedBrownianBridgeEndpoints hB_meas).comp
          (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk
            (measurable_const.prodMk measurable_snd)))))).lintegral_prod_right')
  have h_mid :
      (∫⁻ ω, G (fun s ↦ reflectedBrownianBridge t x B (min s τ.toNNReal) ω,
          fun s ↦ reflectedBrownianBridge t x B (t.toNNReal - min s τ.toNNReal) ω)
        ∂(reflectedBridgeMeasure P_B)) ≤
        ENNReal.ofReal (2 * Real.sqrt 2) *
          ∫⁻ ω_B, F (fun s ↦ if s ≤ τ.toNNReal then |x + B s ω_B|
            else |x + B τ.toNNReal ω_B|) ∂P_B := by
    rw [lintegral_reflectedBrownianBridge_midpoint hB hB_meas ht hx hG_meas,
      ← lintegral_Ioi_reflectedHeatKernel_mul_reflectedBrownianBridgeEndpoints
        hB hB_meas hτ x hF_meas, ← lintegral_const_mul _ hm_rhs]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (_ : 0 < y)
    have hm_ep := measurable_path_reflectedBrownianBridgeEndpoints hB_meas τ x y
    let f1 : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ :=
      fun p ↦ F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s p.1)
    let f2 : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ :=
      fun p ↦ F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s p.2)
    have hm1 : Measurable f1 := hF_meas.comp (hm_ep.comp measurable_fst)
    have hm2 : Measurable f2 := hF_meas.comp (hm_ep.comp measurable_snd)
    have h1 : (∫⁻ p, f1 p ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) =
        ∫⁻ ω', F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s ω')
          ∂(reflectedBridgeMeasure P_B) := by rw [lintegral_prod f1 hm1.aemeasurable]; simp [f1]
    have h2 : (∫⁻ p, f2 p ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) =
        ∫⁻ ω', F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s ω')
          ∂(reflectedBridgeMeasure P_B) := by
      rw [lintegral_prod_symm f2 hm2.aemeasurable]; simp [f2]
    have hG_eq : (∫⁻ p, G (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s p.1,
          fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s p.2)
        ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) =
        ∫⁻ ω', F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s ω')
          ∂(reflectedBridgeMeasure P_B) := by
      change (∫⁻ p, ENNReal.ofReal (1 / 2 : ℝ) * ((f1 + f2) p) ∂_) = _
      rw [lintegral_const_mul _ (hm1.add hm2)]
      simp only [Pi.add_apply]; rw [lintegral_add_left hm1, h1, h2, ← two_mul, ← mul_assoc,
        ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [hG_eq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (reflectedHeatKernel_half_div_diag_le ht x y)
      (reflectedHeatKernel_nonneg _ _ _)).trans_eq (mul_comm _ _)
  have hB_ae : ∀ᵐ ω_B ∂P_B,
      F (fun s ↦ if s ≤ τ.toNNReal then |x + B s ω_B| else |x + B τ.toNNReal ω_B|) =
        F (fun s ↦ |x + reflectedContMod B s ω_B|) := by
    filter_upwards [ae_forall_reflectedContMod_eq hB] with ω_B hmod
    let B' := reflectedContMod B
    have hf1 : Continuous (fun s ↦ if s ≤ τ.toNNReal then |x + B s ω_B|
        else |x + B τ.toNNReal ω_B|) := by
      rw [show (fun s ↦ if s ≤ τ.toNNReal then |x + B s ω_B| else |x + B τ.toNNReal ω_B|) =
          fun s ↦ |x + B' (min s τ.toNNReal) ω_B| from funext fun s ↦ by
        dsimp [B']; rw [← hmod s, ← hmod τ.toNNReal]
        by_cases hs : s ≤ τ.toNNReal
        · simp [hs]
        · simp [hs, min_eq_right (le_of_not_ge hs)]]
      exact continuous_abs.comp (continuous_const.add
        ((continuous_reflectedContMod B ω_B).comp (continuous_id.min continuous_const)))
    have hf2 : Continuous (fun s ↦ |x + B' s ω_B|) :=
      continuous_abs.comp (continuous_const.add (continuous_reflectedContMod B ω_B))
    dsimp only [F]
    rw [bdryOcc_eq_of_continuous hτ n hf1, bdryOcc_eq_of_continuous hτ n hf2]
    congr 4
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp only [Real.toNNReal_le_toNNReal hs.2, ↓reduceIte]; dsimp [B']; rw [hmod s.toNNReal]
  exact ((lintegral_mono hpt).trans h_mid).trans_eq
    (congrArg (ENNReal.ofReal (2 * Real.sqrt 2) * ·) (lintegral_congr_ae hB_ae))

end CutoffAndMidpoint

/-! ### 2. Sequential Gaussian Increments and Exponentially Weighted Simplex Integrals -/

section IncrementsAndSimplex

private lemma lintegral_gaussianReal_Ioo_le {v : ℝ≥0} (hv : 0 < v) (η y : ℝ) :
    gaussianReal 0 v (Set.Ioo (-η - y) (η - y)) ≤
      ENNReal.ofReal (2 * η / Real.sqrt (2 * Real.pi * (v : ℝ))) := by
  rw [gaussianReal_of_var_ne_zero 0 hv.ne', MeasureTheory.withDensity_apply _ measurableSet_Ioo]
  have hbd (z : ℝ) : gaussianPDF 0 v z ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) := by
    rw [gaussianPDF_def]; dsimp only; rw [← brownianHeatKernel_eq_gaussianPDFReal hv]
    exact ENNReal.ofReal_le_ofReal (brownianHeatKernel_le_of_pos hv z)
  calc (∫⁻ z in Set.Ioo (-η - y) (η - y), gaussianPDF 0 v z)
      ≤ ∫⁻ _ in Set.Ioo (-η - y) (η - y), ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) :=
        setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun z _ ↦ hbd z)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) *
          volume (Set.Ioo (-η - y) (η - y)) := setLIntegral_const _ _
    _ = ENNReal.ofReal (2 * η / Real.sqrt (2 * Real.pi * (v : ℝ))) := by
        rw [Real.volume_Ioo, show η - y - (-η - y) = 2 * η by ring,
          ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

private lemma lintegral_pi_gaussianReal_prod_indicator_le {η : ℝ} (hη : 0 < η) :
    ∀ (k : ℕ) (v : Fin k → ℝ≥0) (_ : ∀ i, 0 < v i) (x : ℝ),
      (∫⁻ z : Fin k → ℝ, ∏ i : Fin k,
          (Set.Ioo (-η) η).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (x + ∑ j : Fin k, if j ≤ i then z j else 0)
        ∂Measure.pi fun i ↦ gaussianReal 0 (v i)) ≤
        ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) ^ k *
          ∏ i : Fin k, (Real.sqrt (v i : ℝ))⁻¹)
  | 0, _, _, _ => by simp
  | k + 1, v, hv, x => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have he : MeasurePreserving e
        ((gaussianReal 0 (v 0)).prod (Measure.pi fun i : Fin k ↦ gaussianReal 0 (v i.succ)))
        (Measure.pi fun i : Fin (k + 1) ↦ gaussianReal 0 (v i)) :=
      (measurePreserving_piFinSuccAbove (fun i : Fin (k + 1) ↦ gaussianReal 0 (v i)) 0).symm
    let I : ℝ → ℝ≥0∞ := (Set.Ioo (-η) η).indicator (fun _ ↦ (1 : ℝ≥0∞))
    have hI : Measurable I := measurable_const.indicator measurableSet_Ioo
    have he_0 (z₀ : ℝ) (z' : Fin k → ℝ) : e (z₀, z') 0 = z₀ := by
      dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same]
    have he_succ (z₀ : ℝ) (z' : Fin k → ℝ) (i : Fin k) : e (z₀, z') i.succ = z' i := by
      dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        ← congr_fun Fin.succAbove_zero i, Fin.insertNth_apply_succAbove]
    have hsum_0 (z₀ : ℝ) (z' : Fin k → ℝ) :
        (∑ j : Fin (k + 1), if j ≤ 0 then e (z₀, z') j else 0) = z₀ := by
      rw [Fin.sum_univ_succ, he_0]; simp
    have hsum_succ (z₀ : ℝ) (z' : Fin k → ℝ) (i : Fin k) :
        (∑ j : Fin (k + 1), if j ≤ i.succ then e (z₀, z') j else 0) =
          z₀ + ∑ j' : Fin k, if j' ≤ i then z' j' else 0 := by
      rw [Fin.sum_univ_succ, he_0]; simp only [Fin.zero_le, ↓reduceIte]
      congr 1; exact Finset.sum_congr rfl fun j' _ ↦ by
        rw [he_succ]; simp only [Fin.succ_le_succ_iff]
    have hm_prod : Measurable (fun p : ℝ × (Fin k → ℝ) ↦
        I (x + p.1) * ∏ i : Fin k, I ((x + p.1) + ∑ j' : Fin k, if j' ≤ i then p.2 j' else 0)) :=
      (hI.comp (measurable_const.add measurable_fst)).mul
        (Finset.measurable_prod Finset.univ fun i _ ↦ hI.comp
          ((measurable_const.add measurable_fst).add (Finset.measurable_sum _ fun j' _ ↦ by
            split_ifs
            · exact (measurable_pi_apply j').comp measurable_snd
            · exact measurable_const)))
    have h0_le : (∫⁻ z₀ : ℝ, I (x + z₀) ∂gaussianReal 0 (v 0)) ≤
        ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) * (Real.sqrt (v 0 : ℝ))⁻¹) := by
      have hind : (fun z₀ : ℝ ↦ I (x + z₀)) =
          (Set.Ioo (-η - x) (η - x)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext z₀; by_cases hz : x + z₀ ∈ Set.Ioo (-η) η
        · dsimp only [I]; rw [Set.indicator_of_mem hz,
            Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)]
        · dsimp only [I]; rw [Set.indicator_of_notMem hz,
            Set.indicator_of_notMem fun h ↦ hz ⟨by linarith [h.1], by linarith [h.2]⟩]
      rw [hind, lintegral_indicator measurableSet_Ioo, setLIntegral_one]
      refine (lintegral_gaussianReal_Ioo_le (hv 0) η x).trans_eq ?_
      congr 1; rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]; ring
    rw [← he.lintegral_comp_emb e.measurableEmbedding]
    calc ∫⁻ p : ℝ × (Fin k → ℝ),
          ∏ i : Fin (k + 1), I (x + ∑ j : Fin (k + 1), if j ≤ i then e p j else 0)
          ∂((gaussianReal 0 (v 0)).prod (Measure.pi fun i ↦ gaussianReal 0 (v i.succ)))
        = ∫⁻ p : ℝ × (Fin k → ℝ), I (x + p.1) *
            ∏ i : Fin k, I ((x + p.1) + ∑ j' : Fin k, if j' ≤ i then p.2 j' else 0)
            ∂((gaussianReal 0 (v 0)).prod (Measure.pi fun i ↦ gaussianReal 0 (v i.succ))) :=
          lintegral_congr fun ⟨z₀, z'⟩ ↦ by
            rw [Fin.prod_univ_succ, hsum_0]; congr 1
            exact Finset.prod_congr rfl fun i _ ↦ by rw [hsum_succ, add_assoc]
      _ = ∫⁻ z₀ : ℝ, I (x + z₀) * ∫⁻ z' : Fin k → ℝ,
            ∏ i : Fin k, I ((x + z₀) + ∑ j' : Fin k, if j' ≤ i then z' j' else 0)
            ∂(Measure.pi fun i ↦ gaussianReal 0 (v i.succ)) ∂gaussianReal 0 (v 0) := by
          rw [lintegral_prod _ hm_prod.aemeasurable]
          exact lintegral_congr fun z₀ ↦ by
            dsimp only
            exact lintegral_const_mul _ (Finset.measurable_prod Finset.univ fun i _ ↦ hI.comp
              (measurable_const.add (Finset.measurable_sum _ fun j' _ ↦ by
                split_ifs
                · exact measurable_pi_apply j'
                · exact measurable_const)))
      _ ≤ ∫⁻ z₀ : ℝ, I (x + z₀) * ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) ^ k *
            ∏ i : Fin k, (Real.sqrt (v i.succ : ℝ))⁻¹) ∂gaussianReal 0 (v 0) :=
          lintegral_mono fun z₀ ↦ mul_le_mul_of_nonneg_left
            (lintegral_pi_gaussianReal_prod_indicator_le hη k (fun i ↦ v i.succ)
              (fun i ↦ hv i.succ) (x + z₀)) zero_le
      _ = (∫⁻ z₀ : ℝ, I (x + z₀) ∂gaussianReal 0 (v 0)) *
            ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) ^ k *
              ∏ i : Fin k, (Real.sqrt (v i.succ : ℝ))⁻¹) :=
          lintegral_mul_const _ (hI.comp (measurable_const.add measurable_id))
      _ ≤ ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) * (Real.sqrt (v 0 : ℝ))⁻¹) *
            ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) ^ k *
              ∏ i : Fin k, (Real.sqrt (v i.succ : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_right h0_le zero_le
      _ = ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) ^ (k + 1) *
            ∏ i : Fin (k + 1), (Real.sqrt (v i : ℝ))⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [Fin.prod_univ_succ, pow_succ']; ring

private lemma lintegral_Ioi_rpow_neg_half_mul_exp_le {θ : ℝ} (hθ : 0 < θ) :
    (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (y ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * y))) ≤
      ENNReal.ofReal (3 / Real.sqrt θ) := by
  have hint1 : IntegrableOn (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 (1 / θ)) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).1
  have h1 : (∫⁻ y in Set.Ioc 0 (1 / θ),
        ENNReal.ofReal (y ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * y))) ≤
      ENNReal.ofReal (2 / Real.sqrt θ) := by
    have hle : (∫⁻ y in Set.Ioc 0 (1 / θ),
          ENNReal.ofReal (y ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * y))) ≤
        ∫⁻ y in Set.Ioc 0 (1 / θ), ENNReal.ofReal (y ^ (-(1 / 2 : ℝ))) :=
      setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun y hy ↦
        ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.rpow_nonneg hy.1.le _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hy.1]))))
    refine hle.trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint1
        ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ Real.rpow_nonneg hy.1.le _),
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / θ),
      integral_rpow (Or.inl (by norm_num))]
    congr 1
    rw [Real.zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      one_div, Real.inv_rpow hθ.le, ← Real.sqrt_eq_rpow]
    field_simp
  have hint2 : IntegrableOn (fun y : ℝ ↦ Real.sqrt θ * Real.exp (-θ * y)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -θ) (by linarith) 0).const_mul (Real.sqrt θ)
  have h2 : (∫⁻ y in Set.Ioi (1 / θ),
        ENNReal.ofReal (y ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * y))) ≤
      ENNReal.ofReal (1 / Real.sqrt θ) := by
    have hle1 : (∫⁻ y in Set.Ioi (1 / θ),
          ENNReal.ofReal (y ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * y))) ≤
        ∫⁻ y in Set.Ioi (1 / θ), ENNReal.ofReal (Real.sqrt θ * Real.exp (-θ * y)) := by
      refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun y (hy : 1 / θ < y) ↦
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
      have hr := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 / θ) hy.le
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      refine hr.trans_eq ?_
      rw [one_div, Real.inv_rpow hθ.le, Real.rpow_neg hθ.le, inv_inv, Real.sqrt_eq_rpow]
    have hle2 : (∫⁻ y in Set.Ioi (1 / θ), ENNReal.ofReal (Real.sqrt θ * Real.exp (-θ * y))) ≤
        ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (Real.sqrt θ * Real.exp (-θ * y)) :=
      lintegral_mono_set (Ioi_subset_Ioi (by positivity))
    refine (hle1.trans hle2).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint2
        (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le),
      integral_const_mul, integral_exp_mul_Ioi (a := -θ) (by linarith) 0, mul_zero, Real.exp_zero]
    congr 1; field_simp [hθ.ne']
    rw [Real.sq_sqrt hθ.le]
  have hdisj : Disjoint (Set.Ioc 0 (1 / θ)) (Set.Ioi (1 / θ)) := Set.Ioc_disjoint_Ioi le_rfl
  rw [← Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 1 / θ),
    lintegral_union measurableSet_Ioi hdisj]
  calc (∫⁻ y in Set.Ioc 0 (1 / θ),
          ENNReal.ofReal (y ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * y))) +
        (∫⁻ y in Set.Ioi (1 / θ),
          ENNReal.ofReal (y ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * y)))
      ≤ ENNReal.ofReal (2 / Real.sqrt θ) + ENNReal.ofReal (1 / Real.sqrt θ) := add_le_add h1 h2
    _ = ENNReal.ofReal (3 / Real.sqrt θ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private def bdrySimplex (k : ℕ) (τ : ℝ) : Set (Fin k → ℝ) :=
  {t : Fin k → ℝ | (∀ i, 0 < t i) ∧ StrictMono t ∧ ∀ i, t i < τ}

private lemma measurableSet_bdrySimplex (k : ℕ) (τ : ℝ) : MeasurableSet (bdrySimplex k τ) := by
  have heq : bdrySimplex k τ =
      (⋂ i : Fin k, {t : Fin k → ℝ | 0 < t i}) ∩
        (⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i < j), {t : Fin k → ℝ | t i < t j}) ∩
        (⋂ i : Fin k, {t : Fin k → ℝ | t i < τ}) := by
    ext t; simp [bdrySimplex, StrictMono]; tauto
  rw [heq]
  refine ((MeasurableSet.iInter fun i ↦
    measurableSet_lt measurable_const (measurable_pi_apply i)).inter ?_).inter
    (MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_pi_apply i) measurable_const)
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private def wProd : ∀ m : ℕ, (Fin (m + 1) → ℝ) → ℝ
  | 0, t => (t 0) ^ (-(1 / 2 : ℝ))
  | m + 1, t => wProd m (fun i : Fin (m + 1) ↦ t i.castSucc) *
      (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) ^ (-(1 / 2 : ℝ))

private lemma measurable_wProd : ∀ m : ℕ, Measurable (wProd m)
  | 0 => (measurable_pi_apply 0).pow_const _
  | m + 1 => ((measurable_wProd m).comp (measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply i.castSucc)).mul
      (((measurable_pi_apply (Fin.last (m + 1))).sub
        (measurable_pi_apply (Fin.last m).castSucc)).pow_const _)

private lemma wProd_eq_prod : ∀ (m : ℕ) (t : Fin (m + 1) → ℝ),
    wProd m t = (t 0) ^ (-(1 / 2 : ℝ)) *
      ∏ j : Fin m, (t j.succ - t j.castSucc) ^ (-(1 / 2 : ℝ))
  | 0, t => by simp [wProd]
  | m + 1, t => by
    rw [wProd, wProd_eq_prod m, Fin.prod_univ_castSucc]
    simp only [Fin.succ_last, Fin.castSucc_zero, Fin.succ_castSucc]
    ring

private lemma lintegral_bdrySimplex_wProd_exp_le {θ : ℝ} (hθ : 0 < θ) :
    ∀ (m : ℕ) {u : ℝ}, 0 < u →
      (∫⁻ t in bdrySimplex (m + 1) u,
          ENNReal.ofReal (wProd m t * Real.exp (-θ * t (Fin.last m)))) ≤
        ENNReal.ofReal ((3 / Real.sqrt θ) ^ (m + 1))
  | 0, u, hu => by
    let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    have he : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
    rw [← lintegral_indicator (measurableSet_bdrySimplex 1 u),
      ← he.lintegral_comp_emb e.measurableEmbedding]
    have hsub : (fun x : ℝ ↦ (bdrySimplex 1 u).indicator
        (fun t ↦ ENNReal.ofReal (wProd 0 t * Real.exp (-θ * t (Fin.last 0)))) (e x)) ≤
        (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦
          ENNReal.ofReal (x ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * x))) := by
      intro x; dsimp only
      by_cases hx : e x ∈ bdrySimplex 1 u
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx.1 0)]; rfl
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    have h_ioi := lintegral_Ioi_rpow_neg_half_mul_exp_le hθ
    rw [← lintegral_indicator measurableSet_Ioi] at h_ioi
    exact (lintegral_mono hsub).trans (h_ioi.trans_eq (by simp))
  | m + 1, u, hu => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))).symm
    have he : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))).symm
    have he_last (x : ℝ) (t' : Fin (m + 1) → ℝ) : e (x, t') (Fin.last (m + 1)) = x := by
      dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same]
    have he_cast (x : ℝ) (t' : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
        e (x, t') i.castSucc = t' i := by
      dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        ← Fin.succAbove_last_apply i, Fin.insertNth_apply_succAbove]
    have hmem_iff (x : ℝ) (t' : Fin (m + 1) → ℝ) :
        e (x, t') ∈ bdrySimplex (m + 2) u ↔
          t' ∈ bdrySimplex (m + 1) u ∧ x ∈ Set.Ioo (t' (Fin.last m)) u := by
      simp only [bdrySimplex, Set.mem_ofPred_eq, Set.mem_Ioo]
      refine ⟨fun ⟨hp, hm, hl⟩ ↦ ⟨⟨fun i ↦ he_cast x t' i ▸ hp _, fun i j hij ↦ by
          simpa only [he_cast] using hm (Fin.castSucc_lt_castSucc_iff.mpr hij),
          fun i ↦ he_cast x t' i ▸ hl _⟩,
          ⟨by simpa [he_cast, he_last] using hm (Fin.castSucc_lt_last (Fin.last m)),
            he_last x t' ▸ hl _⟩⟩,
        fun ⟨⟨hp, hm, hl⟩, hx1, hx2⟩ ↦ ⟨Fin.lastCases (by simpa [he_last] using (hp _).trans hx1)
          (fun i ↦ by simpa [he_cast] using hp i), fun a b hab ↦ ?_,
          Fin.lastCases (by simpa [he_last] using hx2)
            (fun i ↦ by simpa [he_cast] using hl i)⟩⟩
      cases a using Fin.lastCases with
      | last => exact absurd hab (not_lt.mpr (Fin.le_last _))
      | cast i => cases b using Fin.lastCases with
        | last => rw [he_cast, he_last]; exact (hm.monotone (Fin.le_last i)).trans_lt hx1
        | cast j => rw [he_cast, he_cast]; exact hm (Fin.castSucc_lt_castSucc_iff.mp hab)
    let F : (Fin (m + 2) → ℝ) → ℝ≥0∞ := (bdrySimplex (m + 2) u).indicator
      (fun t ↦ ENNReal.ofReal (wProd (m + 1) t * Real.exp (-θ * t (Fin.last (m + 1)))))
    have hmF : Measurable F :=
      ((measurable_wProd (m + 1)).mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_pi_apply _)))).ennreal_ofReal.indicator
        (measurableSet_bdrySimplex (m + 2) u)
    rw [← lintegral_indicator (measurableSet_bdrySimplex (m + 2) u),
      ← he.lintegral_comp_emb e.measurableEmbedding,
      lintegral_prod_symm (fun p ↦ F (e p)) (hmF.comp e.measurable).aemeasurable]
    have hinner (t' : Fin (m + 1) → ℝ) :
        (∫⁻ x : ℝ, F (e (x, t'))) ≤
          (bdrySimplex (m + 1) u).indicator (fun s' ↦
            ENNReal.ofReal (wProd m s' * Real.exp (-θ * s' (Fin.last m))) *
              ENNReal.ofReal (3 / Real.sqrt θ)) t' := by
      by_cases ht' : t' ∈ bdrySimplex (m + 1) u
      · rw [Set.indicator_of_mem ht']
        let c := t' (Fin.last m)
        have hstep (x : ℝ) : F (e (x, t')) ≤
            ENNReal.ofReal (wProd m t' * Real.exp (-θ * c)) *
              (Set.Ioi c).indicator (fun x ↦ ENNReal.ofReal
                ((x - c) ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * (x - c)))) x := by
          dsimp only [F]
          by_cases hx : x ∈ Set.Ioo c u
          · have hmem : e (x, t') ∈ bdrySimplex (m + 2) u := (hmem_iff x t').mpr ⟨ht', hx⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hx.1 : x ∈ Set.Ioi c)]
            have hw : wProd (m + 1) (e (x, t')) =
                wProd m t' * (x - c) ^ (-(1 / 2 : ℝ)) := by
              rw [wProd, he_last]; congr 1
              · congr 1; ext i; exact he_cast x t' i
              · rw [he_cast]
            have hwnn : 0 ≤ wProd m t' := by
              rw [wProd_eq_prod]; exact mul_nonneg (Real.rpow_nonneg (ht'.1 0).le _)
                (Finset.prod_nonneg fun j _ ↦
                  Real.rpow_nonneg (sub_nonneg.mpr (ht'.2.1 j.castSucc_lt_succ).le) _)
            rw [hw, he_last, ← ENNReal.ofReal_mul (mul_nonneg hwnn (Real.exp_pos _).le)]
            refine le_of_eq (congrArg ENNReal.ofReal ?_)
            rw [show -θ * x = (-θ * c) + (-θ * (x - c)) by ring, Real.exp_add]; ring
          · rw [Set.indicator_of_notMem (mt (hmem_iff x t').mp (not_and.mpr fun _ ↦ hx))]
            exact bot_le
        have hshift : (∫⁻ x : ℝ, (Set.Ioi c).indicator (fun x ↦ ENNReal.ofReal
            ((x - c) ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * (x - c)))) x) =
            ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (y ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * y)) := by
          rw [← (MeasureTheory.measurePreserving_add_right volume c).lintegral_comp_emb
              (MeasurableEquiv.addRight c).measurableEmbedding,
            ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : 0 < y
          · rw [Set.indicator_of_mem (by simpa : y + c ∈ Set.Ioi c), Set.indicator_of_mem hy]
            simp
          · rw [Set.indicator_of_notMem (by simpa using not_lt.mp hy),
              Set.indicator_of_notMem hy]
        calc (∫⁻ x : ℝ, F (e (x, t')))
            ≤ ∫⁻ x : ℝ, ENNReal.ofReal (wProd m t' * Real.exp (-θ * c)) *
                (Set.Ioi c).indicator (fun x ↦ ENNReal.ofReal
                  ((x - c) ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * (x - c)))) x :=
              lintegral_mono hstep
          _ = ENNReal.ofReal (wProd m t' * Real.exp (-θ * c)) *
                ∫⁻ y in Set.Ioi (0 : ℝ),
                  ENNReal.ofReal (y ^ (-(1 / 2 : ℝ)) * Real.exp (-θ * y)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hshift]
          _ ≤ ENNReal.ofReal (wProd m t' * Real.exp (-θ * c)) *
                ENNReal.ofReal (3 / Real.sqrt θ) :=
              mul_le_mul_of_nonneg_left (lintegral_Ioi_rpow_neg_half_mul_exp_le hθ) zero_le
      · rw [Set.indicator_of_notMem ht',
          show (fun x ↦ F (e (x, t'))) = fun _ ↦ 0 from funext fun x ↦ by
            dsimp [F]
            exact Set.indicator_of_notMem
              (mt (hmem_iff x t').mp (not_and.mpr fun h ↦ absurd h ht')) _,
          lintegral_zero]
    calc ∫⁻ t' : Fin (m + 1) → ℝ, ∫⁻ x : ℝ, F (e (x, t'))
        ≤ ∫⁻ t' in bdrySimplex (m + 1) u,
            ENNReal.ofReal (wProd m t' * Real.exp (-θ * t' (Fin.last m))) *
              ENNReal.ofReal (3 / Real.sqrt θ) := by
          rw [← lintegral_indicator (measurableSet_bdrySimplex (m + 1) u)]
          exact lintegral_mono hinner
      _ = (∫⁻ t' in bdrySimplex (m + 1) u,
            ENNReal.ofReal (wProd m t' * Real.exp (-θ * t' (Fin.last m)))) *
              ENNReal.ofReal (3 / Real.sqrt θ) :=
          lintegral_mul_const _ ((measurable_wProd m).mul (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_pi_apply _)))).ennreal_ofReal
      _ ≤ ENNReal.ofReal ((3 / Real.sqrt θ) ^ (m + 1)) * ENNReal.ofReal (3 / Real.sqrt θ) :=
          mul_le_mul_of_nonneg_right (lintegral_bdrySimplex_wProd_exp_le hθ m hu) zero_le
      _ = ENNReal.ofReal ((3 / Real.sqrt θ) ^ (m + 1 + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← pow_succ]

private lemma lintegral_bdrySimplex_wProd_le {θ : ℝ} (hθ : 0 < θ) (m : ℕ) {u : ℝ} (hu : 0 < u) :
    (∫⁻ t in bdrySimplex (m + 1) u, ENNReal.ofReal (wProd m t)) ≤
      ENNReal.ofReal (Real.exp (θ * u) * (3 / Real.sqrt θ) ^ (m + 1)) := by
  have hle : (∫⁻ t in bdrySimplex (m + 1) u, ENNReal.ofReal (wProd m t)) ≤
      ENNReal.ofReal (Real.exp (θ * u)) *
        ∫⁻ t in bdrySimplex (m + 1) u,
          ENNReal.ofReal (wProd m t * Real.exp (-θ * t (Fin.last m))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' (measurableSet_bdrySimplex (m + 1) u)
      (Eventually.of_forall fun t ht ↦ ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hwnn : 0 ≤ wProd m t := by
      rw [wProd_eq_prod]; exact mul_nonneg (Real.rpow_nonneg (ht.1 0).le _)
        (Finset.prod_nonneg fun j _ ↦
          Real.rpow_nonneg (sub_nonneg.mpr (ht.2.1 j.castSucc_lt_succ).le) _)
    have hexp : 1 ≤ Real.exp (θ * u) * Real.exp (-θ * t (Fin.last m)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [ht.2.2 (Fin.last m)]
    exact (le_mul_of_one_le_right hwnn hexp).trans_eq (by ring)
  exact hle.trans ((mul_le_mul_of_nonneg_left (lintegral_bdrySimplex_wProd_exp_le hθ m hu)
    zero_le).trans_eq (ENNReal.ofReal_mul (Real.exp_pos _).le).symm)

end IncrementsAndSimplex

/-! ### 3. Moment Expansion and Main Boundary Exponential Moment Bound -/

section BoundaryExpMoment

private lemma lintegral_pi_Ioc_prod {τ : ℝ} (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∀ k : ℕ, (∫⁻ s : Fin k → ℝ in Set.univ.pi (fun _ ↦ Set.Ioc 0 τ), ∏ i : Fin k, f (s i)) =
      (∫⁻ s in Set.Ioc (0 : ℝ) τ, f s) ^ k
  | 0 => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, setLIntegral_one,
      MeasureTheory.volume_pi, Measure.pi_pi]
  | k + 1 => by
    let μτ : Measure ℝ := volume.restrict (Set.Ioc 0 τ)
    have hpi (m : ℕ) : (volume : Measure (Fin m → ℝ)).restrict
        (Set.univ.pi fun _ : Fin m ↦ Set.Ioc 0 τ) = Measure.pi fun _ ↦ μτ := by
      rw [MeasureTheory.volume_pi, ← Measure.restrict_pi_pi]
    rw [hpi (k + 1), pow_succ']
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have he : MeasurePreserving e (μτ.prod (Measure.pi fun _ : Fin k ↦ μτ))
        (Measure.pi fun _ : Fin (k + 1) ↦ μτ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μτ) 0).symm
    rw [← he.lintegral_comp_emb e.measurableEmbedding]
    have hprod_eq (p : ℝ × (Fin k → ℝ)) :
        (∏ i : Fin (k + 1), f (e p i)) = f p.1 * ∏ j : Fin k, f (p.2 j) := by
      rw [Fin.prod_univ_succ]; congr 1
    simp_rw [hprod_eq]
    rw [MeasureTheory.lintegral_prod_mul (f := f)
        (g := fun z₂ : Fin k → ℝ ↦ ∏ j : Fin k, f (z₂ j)) hf.aemeasurable
        (Finset.measurable_prod Finset.univ fun j _ ↦ hf.comp (measurable_pi_apply j)).aemeasurable,
      ← hpi k, lintegral_pi_Ioc_prod f hf k]

private lemma ae_mem_perm_bdrySimplex (k : ℕ) (τ : ℝ) :
    ∀ᵐ t ∂((volume : Measure (Fin k → ℝ)).restrict (Set.univ.pi fun _ ↦ Set.Ioc 0 τ)),
      t ∈ ⋃ σ : Equiv.Perm (Fin k),
        (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ).symm ⁻¹' bdrySimplex k τ := by
  let badTop : Set (Fin k → ℝ) := ⋃ i : Fin k, Function.eval i ⁻¹' {τ}
  let badEq : Set (Fin k → ℝ) := ⋃ p : Fin k, ⋃ q : Fin k, ⋃ (_ : p ≠ q), {t | t p = t q}
  have hbadTop : (volume : Measure (Fin k → ℝ)) badTop = 0 := measure_iUnion_null fun _ ↦
    Measure.pi_eval_preimage_null (fun _ ↦ volume) Real.volume_singleton
  have hbadEq : (volume : Measure (Fin k → ℝ)) badEq = 0 := by
    refine measure_iUnion_null fun p ↦ measure_iUnion_null fun q ↦
      measure_iUnion_null fun hpq ↦ ?_
    let L : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun t ↦ t p - t q, map_add' := fun _ _ ↦ by dsimp; ring,
        map_smul' := fun _ _ ↦ by dsimp; ring }
    have hker : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
      have hm : Pi.single p (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hm; dsimp [L] at hm
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq.symm, sub_zero] at hm; exact one_ne_zero hm
    rw [show {t : Fin k → ℝ | t p = t q} = (LinearMap.ker L : Set (Fin k → ℝ)) by
      ext t; simp [L, sub_eq_zero]]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hker
  have hnull : ∀ᵐ t ∂(volume : Measure (Fin k → ℝ)), t ∉ badTop ∪ badEq :=
    ae_iff.mpr (by simp only [not_not]; exact measure_union_null hbadTop hbadEq)
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc),
    ae_restrict_of_ae hnull] with t ht_box ht_good
  refine Set.mem_iUnion.mpr ⟨Tuple.sort t, ?_⟩
  have he_app (i : Fin k) :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) (Tuple.sort t)).symm t i =
        t (Tuple.sort t i) :=
    Equiv.piCongrLeft_symm_apply _ (Tuple.sort t) t i
  have htop : ∀ i, t i ≠ τ := fun i hi ↦ ht_good (Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩))
  have hinj : Function.Injective t := fun p q hpq ↦ by_contra fun hne ↦
    ht_good (Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hne, hpq⟩⟩⟩))
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [he_app]; exact (ht_box (Tuple.sort t i) trivial).1
  · intro a b hab; rw [he_app, he_app]
    exact ((Tuple.monotone_sort t).strictMono_of_injective
      (hinj.comp (Tuple.sort t).injective)) hab
  · rw [he_app]; exact lt_of_le_of_ne (ht_box (Tuple.sort t i) trivial).2 (htop _)

private lemma lintegral_bdryOcc_pow_le
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ) (x : ℝ) (n : ℕ) :
    ∀ k : ℕ, (∫⁻ ω_B, ENNReal.ofReal
        (bdryOcc τ n (fun s ↦ |x + reflectedContMod B s ω_B|) ^ k) ∂P_B) ≤
      ENNReal.ofReal ((k.factorial : ℝ) * Real.exp (θ * τ) *
        ((6 / Real.sqrt (2 * Real.pi)) / Real.sqrt θ) ^ k)
  | 0 => by
    have _ := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
    simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hθ.le hτ.le))
  | m + 1 => by
    let k := m + 1
    let B' := reflectedContMod B
    have hB' : IsBrownianReal B' P_B := hB.reflectedContMod
    have _ : IsProbabilityMeasure P_B :=
      (hB'.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
    let ε := localTimeScale n; have hε : 0 < ε := localTimeScale_pos n
    let η := 2 * ε; have hη : 0 < η := by positivity
    let I : ℝ → ℝ≥0∞ := (Set.Ioo (-η) η).indicator (fun _ ↦ (1 : ℝ≥0∞))
    have hI_meas : Measurable I := measurable_const.indicator measurableSet_Ioo
    have hm_B' : Measurable (Function.uncurry B') := measurable_uncurry_reflectedContMod hB_meas
    let μ_box : Measure (Fin k → ℝ) :=
      (volume : Measure (Fin k → ℝ)).restrict (Set.univ.pi fun _ ↦ Set.Ioc 0 τ)
    have _ : IsFiniteMeasure μ_box := ⟨by
      rw [Measure.restrict_apply_univ, MeasureTheory.volume_pi, Measure.pi_pi,
        Real.volume_Ioc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
    let Φ : (Fin k → ℝ) → Ω_B → ℝ≥0∞ := fun t ω ↦
      ∏ i : Fin k, I (x + B' (t i).toNNReal ω)
    have hm_Φ : Measurable (Function.uncurry Φ) := Finset.measurable_prod Finset.univ fun i _ ↦
      hI_meas.comp (measurable_const.add (hm_B'.comp
        ((measurable_real_toNNReal.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
          measurable_snd)))
    have hpt (ω : Ω_B) :
        ENNReal.ofReal (bdryOcc τ n (fun s ↦ |x + B' s ω|) ^ k) ≤
          ENNReal.ofReal ((1 / (2 * ε)) ^ k) * ∫⁻ t, Φ t ω ∂μ_box := by
      have hf : Continuous (fun s ↦ |x + B' s ω|) :=
        continuous_abs.comp (continuous_const.add (continuous_reflectedContMod B ω))
      have hint_h : IntegrableOn (fun s ↦ bdryHat ε |x + B' s.toNNReal ω|) (Set.Ioc 0 τ) volume :=
        ((continuous_bdryHat ε).comp (continuous_abs.comp (continuous_const.add
          ((continuous_reflectedContMod B ω).comp continuous_real_toNNReal)))).continuousOn
          |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [bdryOcc_eq_of_continuous hτ n hf, mul_pow, ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [ENNReal.ofReal_pow (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ bdryHat_nonneg _ _) k,
        ofReal_integral_eq_lintegral_ofReal hint_h
          (Eventually.of_forall fun _ ↦ bdryHat_nonneg _ _)]
      have h_le_I : (∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (bdryHat ε |x + B' s.toNNReal ω|)) ≤
          ∫⁻ s in Set.Ioc 0 τ, I (x + B' s.toNNReal ω) :=
        setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun s _ ↦ by
          rw [bdryHat_abs]; dsimp [I]
          by_cases hmem : x + B' s.toNNReal ω ∈ Set.Ioo (-η) η
          · rw [Set.indicator_of_mem hmem]; exact ENNReal.ofReal_le_one.mpr (bdryHat_le_one _ _)
          · have hbd := bdryHat_le_indicator_Ioo hε (x + B' s.toNNReal ω)
            rw [neg_mul] at hbd; dsimp [η] at hmem
            rw [Set.indicator_of_notMem hmem] at hbd ⊢
            exact (ENNReal.ofReal_le_ofReal hbd).trans (by simp))
      refine (pow_le_pow_left' h_le_I k).trans_eq ?_
      rw [← lintegral_pi_Ioc_prod (fun s ↦ I (x + B' s.toNNReal ω))
        (hI_meas.comp (measurable_const.add
          ((continuous_reflectedContMod B ω).measurable.comp measurable_real_toNNReal))) k]
    have hsimplex (t : Fin k → ℝ) (ht : t ∈ bdrySimplex k τ) :
        (∫⁻ ω, Φ t ω ∂P_B) ≤
          ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) ^ k * wProd m t) := by
      let s_nn : Fin (k + 1) → ℝ≥0 := Fin.cons 0 (fun i : Fin k ↦ (t i).toNNReal)
      have hs_mono : Monotone s_nn := fun a b hab ↦ by
        cases a using Fin.cases with
        | zero => exact bot_le
        | succ _ => cases b using Fin.cases with
          | zero => exact absurd hab (not_le.mpr (Fin.succ_pos _))
          | succ _ =>
            exact Real.toNNReal_le_toNNReal (ht.2.1.monotone (Fin.succ_le_succ_iff.mp hab))
      let Δ : Fin k → Ω_B → ℝ := fun i ω ↦ B' (s_nn i.succ) ω - B' (s_nn i.castSucc) ω
      let v : Fin k → ℝ≥0 := fun i ↦ nndist (s_nn i.succ : ℝ) (s_nn i.castSucc : ℝ)
      have hv_pos (i : Fin k) : 0 < v i := by
        rw [← NNReal.coe_pos, coe_nndist, dist_pos]; apply ne_of_gt
        cases i using Fin.cases with
        | zero =>
          simpa [s_nn, Real.coe_toNNReal _ (ht.1 0).le] using ht.1 0
        | succ j =>
          simpa [s_nn, Real.coe_toNNReal _ (ht.1 _).le] using ht.2.1 j.castSucc_lt_succ
      have hlaw : HasLaw (fun ω i ↦ Δ i ω) (Measure.pi fun i ↦ gaussianReal 0 (v i)) P_B :=
        (hB'.toIsPreBrownianReal.hasIndepIncrements k s_nn hs_mono).hasLaw_pi fun i ↦
          hB'.toIsPreBrownianReal.hasLaw_sub (s_nn i.succ) (s_nn i.castSucc)
      have htel (ω : Ω_B) (i : Fin k) :
          B' (t i).toNNReal ω = ∑ j : Fin k, if j ≤ i then Δ j ω else 0 := by
        induction i using Fin.induction with
        | zero =>
          rw [Finset.sum_eq_single (0 : Fin k)
            (fun j _ hj ↦ by
              have hnot : ¬ j ≤ (0 : Fin k) := fun h ↦ hj (le_antisymm h (Fin.zero_le _))
              simp [hnot])
            (fun h ↦ absurd (Finset.mem_univ (0 : Fin k)) h)]
          dsimp [Δ, s_nn]; simp [B', reflectedContMod_zero]
        | succ i ih =>
          have hs_eq : (fun j : Fin k ↦ if j ≤ i.succ then Δ j ω else 0) = fun j ↦
              (if j ≤ i.castSucc then Δ j ω else 0) + (if j = i.succ then Δ i.succ ω else 0) :=
            funext fun j ↦ by
              rcases lt_trichotomy j i.succ with hlt | rfl | hgt
              · have hc : j ≤ i.castSucc := Fin.le_castSucc_iff.mpr hlt
                simp [hlt.le, hc, hlt.ne]
              · simp [not_le.mpr (Fin.castSucc_lt_succ (i := i))]
              · simp [not_le.mpr hgt, not_le.mpr (lt_trans (Fin.castSucc_lt_succ (i := i)) hgt),
                  hgt.ne']
          rw [hs_eq, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte, ← ih]
          dsimp [Δ, s_nn]; simp only [Fin.cons_succ]; ring
      have hΦ_eq : (fun ω ↦ Φ t ω) =
          (fun z : Fin k → ℝ ↦ ∏ i : Fin k, I (x + ∑ j : Fin k, if j ≤ i then z j else 0)) ∘
            (fun ω i ↦ Δ i ω) :=
        funext fun ω ↦ Finset.prod_congr rfl fun i _ ↦ by dsimp; rw [htel ω i]
      have hm_z : Measurable (fun z : Fin k → ℝ ↦
          ∏ i : Fin k, I (x + ∑ j : Fin k, if j ≤ i then z j else 0)) :=
        Finset.measurable_prod Finset.univ fun i _ ↦ hI_meas.comp
          (measurable_const.add (Finset.measurable_sum _ fun j _ ↦ by
            split_ifs
            · exact measurable_pi_apply j
            · exact measurable_const))
      have hprod_v : (∏ i : Fin k, (Real.sqrt (v i : ℝ))⁻¹) = wProd m t := by
        rw [wProd_eq_prod, Fin.prod_univ_succ]; congr 1
        · dsimp [v, s_nn]
          rw [show (1 : Fin (k + 1)) = (0 : Fin k).succ from rfl, Fin.cons_succ, Fin.cons_zero,
            Real.dist_eq, NNReal.coe_zero, sub_zero, Real.coe_toNNReal _ (ht.1 0).le,
            abs_of_pos (ht.1 0), Real.sqrt_eq_rpow, Real.rpow_neg (ht.1 0).le]
        · exact Finset.prod_congr rfl fun j _ ↦ by
            dsimp [v, s_nn]
            rw [Fin.cons_succ, Fin.cons_succ, Real.dist_eq,
              Real.coe_toNNReal _ (ht.1 j.succ).le, Real.coe_toNNReal _ (ht.1 j.castSucc).le,
              abs_of_pos (sub_pos.mpr (ht.2.1 j.castSucc_lt_succ)), Real.sqrt_eq_rpow,
              Real.rpow_neg (sub_pos.mpr (ht.2.1 j.castSucc_lt_succ)).le]
      rw [hΦ_eq]; dsimp only [Function.comp_def]
      rw [hlaw.lintegral_comp hm_z.aemeasurable, ← hprod_v]
      exact lintegral_pi_gaussianReal_prod_indicator_le hη k v hv_pos x
    have hperm_le (σ : Equiv.Perm (Fin k)) :
        (∫⁻ t in (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ).symm ⁻¹' bdrySimplex k τ,
            ∫⁻ ω, Φ t ω ∂P_B) ≤
          ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) ^ k *
            (Real.exp (θ * τ) * (3 / Real.sqrt θ) ^ k)) := by
      let e_σ := (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ).symm
      have he_σ : MeasurePreserving e_σ volume volume :=
        (volume_measurePreserving_piCongrLeft (fun _ : Fin k ↦ ℝ) σ).symm
      rw [← lintegral_indicator ((measurableSet_bdrySimplex k τ).preimage e_σ.measurable)]
      have h_inner_eq (t : Fin k → ℝ) : (∫⁻ ω, Φ t ω ∂P_B) = ∫⁻ ω, Φ (e_σ t) ω ∂P_B := by
        refine lintegral_congr fun ω ↦ ?_; dsimp [Φ]
        exact (Equiv.prod_comp σ fun i ↦ I (x + B' (t i).toNNReal ω)).symm
      have hcov : (fun t ↦ (e_σ ⁻¹' bdrySimplex k τ).indicator (fun t ↦ ∫⁻ ω, Φ t ω ∂P_B) t) =
          fun t ↦ (bdrySimplex k τ).indicator (fun u ↦ ∫⁻ ω, Φ u ω ∂P_B) (e_σ t) :=
        funext fun t ↦ by
          by_cases ht : e_σ t ∈ bdrySimplex k τ
          · rw [Set.indicator_of_mem (Set.mem_preimage.mpr ht), Set.indicator_of_mem ht,
              h_inner_eq t]
          · rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp ht), Set.indicator_of_notMem ht]
      rw [hcov, he_σ.lintegral_comp_emb e_σ.measurableEmbedding,
        lintegral_indicator (measurableSet_bdrySimplex k τ)]
      calc (∫⁻ u in bdrySimplex k τ, ∫⁻ ω, Φ u ω ∂P_B)
          ≤ ∫⁻ u in bdrySimplex k τ,
              ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) ^ k * wProd m u) :=
            setLIntegral_mono_ae' (measurableSet_bdrySimplex k τ)
              (Eventually.of_forall fun u hu ↦ hsimplex u hu)
        _ = ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) ^ k) *
              ∫⁻ u in bdrySimplex k τ, ENNReal.ofReal (wProd m u) := by
            simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * η / Real.sqrt (2 * Real.pi)) ^ k)]
            exact lintegral_const_mul _ (measurable_wProd m).ennreal_ofReal
        _ ≤ ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) ^ k) *
              ENNReal.ofReal (Real.exp (θ * τ) * (3 / Real.sqrt θ) ^ k) :=
            mul_le_mul_of_nonneg_left (lintegral_bdrySimplex_wProd_le hθ m hτ) zero_le
        _ = ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) ^ k *
              (Real.exp (θ * τ) * (3 / Real.sqrt θ) ^ k)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    have hbox_le : (∫⁻ t, ∫⁻ ω, Φ t ω ∂P_B ∂μ_box) ≤
        ENNReal.ofReal ((k.factorial : ℝ) * ((2 * η / Real.sqrt (2 * Real.pi)) ^ k *
          (Real.exp (θ * τ) * (3 / Real.sqrt θ) ^ k))) := by
      let A (σ : Equiv.Perm (Fin k)) : Set (Fin k → ℝ) :=
        (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ).symm ⁻¹' bdrySimplex k τ
      have hmA (σ : Equiv.Perm (Fin k)) : MeasurableSet (A σ) :=
        (measurableSet_bdrySimplex k τ).preimage
          (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ).symm.measurable
      have hle_sum : ∀ᵐ t ∂μ_box, (∫⁻ ω, Φ t ω ∂P_B) ≤
          ∑ σ : Equiv.Perm (Fin k), (A σ).indicator (fun t ↦ ∫⁻ ω, Φ t ω ∂P_B) t := by
        filter_upwards [ae_mem_perm_bdrySimplex k τ] with t ht
        obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp ht
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ σ))
        rw [Set.indicator_of_mem hσ]
      have hm_ind (σ : Equiv.Perm (Fin k)) :
          Measurable ((A σ).indicator fun t ↦ ∫⁻ ω, Φ t ω ∂P_B) :=
        (hm_Φ.lintegral_prod_right').indicator (hmA σ)
      have hsum_int : ∀ s : Finset (Equiv.Perm (Fin k)),
          (∫⁻ t, ∑ σ ∈ s, (A σ).indicator (fun t ↦ ∫⁻ ω, Φ t ω ∂P_B) t ∂μ_box) =
            ∑ σ ∈ s, ∫⁻ t, (A σ).indicator (fun t ↦ ∫⁻ ω, Φ t ω ∂P_B) t ∂μ_box := fun s ↦
        Finset.induction_on s (by simp) fun σ s hσ ih ↦ by
          simp only [Finset.sum_insert hσ]
          rw [lintegral_add_left (hm_ind σ), ih]
      calc (∫⁻ t, ∫⁻ ω, Φ t ω ∂P_B ∂μ_box)
          ≤ ∫⁻ t, ∑ σ : Equiv.Perm (Fin k), (A σ).indicator (fun t ↦ ∫⁻ ω, Φ t ω ∂P_B) t ∂μ_box :=
            lintegral_mono_ae hle_sum
        _ = ∑ σ : Equiv.Perm (Fin k), ∫⁻ t, (A σ).indicator (fun t ↦ ∫⁻ ω, Φ t ω ∂P_B) t ∂μ_box :=
            hsum_int Finset.univ
        _ ≤ ∑ σ : Equiv.Perm (Fin k), ∫⁻ t in A σ, ∫⁻ ω, Φ t ω ∂P_B :=
            Finset.sum_le_sum fun σ _ ↦ by
              rw [← lintegral_indicator (hmA σ)]
              exact lintegral_mono' Measure.restrict_le_self le_rfl
        _ ≤ ∑ _σ : Equiv.Perm (Fin k), ENNReal.ofReal ((2 * η / Real.sqrt (2 * Real.pi)) ^ k *
              (Real.exp (θ * τ) * (3 / Real.sqrt θ) ^ k)) :=
            Finset.sum_le_sum fun σ _ ↦ hperm_le σ
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    calc (∫⁻ ω_B, ENNReal.ofReal (bdryOcc τ n (fun s ↦ |x + B' s ω_B|) ^ k) ∂P_B)
        ≤ ENNReal.ofReal ((1 / (2 * ε)) ^ k) * ∫⁻ ω_B, (∫⁻ t, Φ t ω_B ∂μ_box) ∂P_B := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono hpt
      _ = ENNReal.ofReal ((1 / (2 * ε)) ^ k) * ∫⁻ t, ∫⁻ ω_B, Φ t ω_B ∂P_B ∂μ_box := by
          rw [lintegral_lintegral_swap hm_Φ.aemeasurable]
      _ ≤ ENNReal.ofReal ((1 / (2 * ε)) ^ k) * ENNReal.ofReal ((k.factorial : ℝ) *
            ((2 * η / Real.sqrt (2 * Real.pi)) ^ k *
              (Real.exp (θ * τ) * (3 / Real.sqrt θ) ^ k))) :=
          mul_le_mul_of_nonneg_left hbox_le zero_le
      _ = ENNReal.ofReal ((k.factorial : ℝ) * Real.exp (θ * τ) *
            ((6 / Real.sqrt (2 * Real.pi)) / Real.sqrt θ) ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [η]
          have hcanc : 1 / (2 * ε) * (2 * (2 * ε) / Real.sqrt (2 * Real.pi)) * (3 / Real.sqrt θ) =
              6 / Real.sqrt (2 * Real.pi) / Real.sqrt θ := by
            field_simp [hε.ne']; ring
          have hpow_rearr : (1 / (2 * ε)) ^ k * ((k.factorial : ℝ) *
              ((2 * (2 * ε) / Real.sqrt (2 * Real.pi)) ^ k *
                (Real.exp (θ * τ) * (3 / Real.sqrt θ) ^ k))) =
              (k.factorial : ℝ) * Real.exp (θ * τ) *
                (1 / (2 * ε) * (2 * (2 * ε) / Real.sqrt (2 * Real.pi)) *
                  (3 / Real.sqrt θ)) ^ k := by rw [mul_pow, mul_pow]; ring
          rw [hpow_rearr, hcanc]

private lemma lintegral_exp_bdryOcc_le
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    {α : ℝ} (hα : 0 < α) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) (n : ℕ) :
    (∫⁻ ω_B, ENNReal.ofReal
        (Real.exp (2 * α * bdryOcc τ n (fun s ↦ |x + reflectedContMod B s ω_B|))) ∂P_B) ≤
      ENNReal.ofReal (2 * Real.exp (((24 * α) ^ 2 + 1) * τ)) := by
  let θ : ℝ := (24 * α) ^ 2 + 1
  have hθ : 0 < θ := by positivity
  have hm_occ : Measurable (fun ω_B ↦
      bdryOcc τ n (fun s ↦ |x + reflectedContMod B s ω_B|)) :=
    (measurable_bdryOcc τ n).comp (measurable_pi_iff.mpr fun s ↦
      continuous_abs.measurable.comp (measurable_const.add (measurable_reflectedContMod hB_meas s)))
  have hexp_eq (ω_B : Ω_B) :
      ENNReal.ofReal (Real.exp (2 * α * bdryOcc τ n (fun s ↦ |x + reflectedContMod B s ω_B|))) =
        ∑' k : ℕ, ENNReal.ofReal ((2 * α) ^ k / (k.factorial : ℝ) *
          bdryOcc τ n (fun s ↦ |x + reflectedContMod B s ω_B|) ^ k) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ div_nonneg (pow_nonneg (mul_nonneg (by positivity) (bdryOcc_nonneg τ n _)) k)
        (Nat.cast_nonneg _))
      (Real.summable_pow_div_factorial _)]
    refine tsum_congr fun k ↦ congrArg ENNReal.ofReal ?_
    rw [mul_pow, div_mul_eq_mul_div, mul_div_right_comm]
  have hterm_le (k : ℕ) :
      (∫⁻ ω_B, ENNReal.ofReal ((2 * α) ^ k / (k.factorial : ℝ) *
          bdryOcc τ n (fun s ↦ |x + reflectedContMod B s ω_B|) ^ k) ∂P_B) ≤
        ENNReal.ofReal (Real.exp (θ * τ) * (1 / 2 : ℝ) ^ k) := by
    have hmul_eq : (fun ω_B ↦ ENNReal.ofReal ((2 * α) ^ k / (k.factorial : ℝ) *
        bdryOcc τ n (fun s ↦ |x + reflectedContMod B s ω_B|) ^ k)) =
      fun ω_B ↦ ENNReal.ofReal ((2 * α) ^ k / (k.factorial : ℝ)) *
        ENNReal.ofReal (bdryOcc τ n (fun s ↦ |x + reflectedContMod B s ω_B|) ^ k) :=
      funext fun _ ↦ ENNReal.ofReal_mul (div_nonneg (pow_nonneg (by positivity) k)
        (Nat.cast_nonneg k.factorial))
    rw [hmul_eq, lintegral_const_mul _ ((hm_occ.pow_const k).ennreal_ofReal)]
    calc ENNReal.ofReal ((2 * α) ^ k / (k.factorial : ℝ)) *
          ∫⁻ ω_B, ENNReal.ofReal (bdryOcc τ n (fun s ↦ |x + reflectedContMod B s ω_B|) ^ k) ∂P_B
        ≤ ENNReal.ofReal ((2 * α) ^ k / (k.factorial : ℝ)) *
            ENNReal.ofReal ((k.factorial : ℝ) * Real.exp (θ * τ) *
              ((6 / Real.sqrt (2 * Real.pi)) / Real.sqrt θ) ^ k) :=
          mul_le_mul_of_nonneg_left (lintegral_bdryOcc_pow_le hB hB_meas hτ hθ x n k) zero_le
      _ = ENNReal.ofReal (Real.exp (θ * τ) *
            ((2 * α) * ((6 / Real.sqrt (2 * Real.pi)) / Real.sqrt θ)) ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hfk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
          have hfac : (2 * α) ^ k / (k.factorial : ℝ) * ((k.factorial : ℝ) * Real.exp (θ * τ) *
              ((6 / Real.sqrt (2 * Real.pi)) / Real.sqrt θ) ^ k) =
            Real.exp (θ * τ) * ((2 * α) * ((6 / Real.sqrt (2 * Real.pi)) / Real.sqrt θ)) ^ k := by
            calc (2 * α) ^ k / (k.factorial : ℝ) * ((k.factorial : ℝ) * Real.exp (θ * τ) *
                    ((6 / Real.sqrt (2 * Real.pi)) / Real.sqrt θ) ^ k)
                = ((2 * α) ^ k / (k.factorial : ℝ) * (k.factorial : ℝ)) *
                    (Real.exp (θ * τ) * ((6 / Real.sqrt (2 * Real.pi)) / Real.sqrt θ) ^ k) := by
                    ring
              _ = (2 * α) ^ k * (Real.exp (θ * τ) *
                    ((6 / Real.sqrt (2 * Real.pi)) / Real.sqrt θ) ^ k) := by
                    rw [div_mul_cancel₀ _ hfk]
              _ = Real.exp (θ * τ) *
                    ((2 * α) ^ k * ((6 / Real.sqrt (2 * Real.pi)) / Real.sqrt θ) ^ k) := by
                    ring
              _ = Real.exp (θ * τ) *
                    ((2 * α) * ((6 / Real.sqrt (2 * Real.pi)) / Real.sqrt θ)) ^ k := by
                    rw [← mul_pow]
          rw [hfac]
      _ ≤ ENNReal.ofReal (Real.exp (θ * τ) * (1 / 2 : ℝ) ^ k) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
          refine pow_le_pow_left₀ (by positivity) ?_ k
          have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
            Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
          have hsqθ : 24 * α ≤ Real.sqrt θ :=
            Real.le_sqrt_of_sq_le (by dsimp [θ]; linarith)
          have h1 : 6 / Real.sqrt (2 * Real.pi) ≤ 6 := div_le_self (by norm_num) hpi
          calc (2 * α) * ((6 / Real.sqrt (2 * Real.pi)) / Real.sqrt θ)
              ≤ (2 * α) * (6 / (24 * α)) :=
                mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h1 (by positivity) hsqθ)
                  (by positivity)
            _ = 1 / 2 := by field_simp [hα.ne']; norm_num
  have hsum : (∑' k : ℕ, ENNReal.ofReal (Real.exp (θ * τ) * (1 / 2 : ℝ) ^ k)) =
      ENNReal.ofReal (2 * Real.exp (θ * τ)) := by
    have hgeom : Summable (fun k : ℕ ↦ Real.exp (θ * τ) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1; norm_num; ring
  calc (∫⁻ ω_B, ENNReal.ofReal
        (Real.exp (2 * α * bdryOcc τ n (fun s ↦ |x + reflectedContMod B s ω_B|))) ∂P_B)
      = ∫⁻ ω_B, ∑' k : ℕ, ENNReal.ofReal ((2 * α) ^ k / (k.factorial : ℝ) *
          bdryOcc τ n (fun s ↦ |x + reflectedContMod B s ω_B|) ^ k) ∂P_B :=
        lintegral_congr hexp_eq
    _ = ∑' k : ℕ, ∫⁻ ω_B, ENNReal.ofReal ((2 * α) ^ k / (k.factorial : ℝ) *
          bdryOcc τ n (fun s ↦ |x + reflectedContMod B s ω_B|) ^ k) ∂P_B :=
        lintegral_tsum fun k ↦
          (measurable_const.mul (hm_occ.pow_const k)).ennreal_ofReal.aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (θ * τ) * (1 / 2 : ℝ) ^ k) :=
        tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (2 * Real.exp (θ * τ)) := hsum

/-- **Origin boundary local-time exponential moment (`[GL0, Lem. 5.6]`)**: for every `α : ℝ`,
there exist constants `C_b > 0` and `c_b > 0` such that for all `t > 0` and `x > 0`,
`exp (α * originBoundaryLocalTime t x B)` is integrable under `reflectedBridgeMeasure P_B` with
`∫ ω, Real.exp (α * originBoundaryLocalTime t x B ω) ∂(reflectedBridgeMeasure P_B) ≤
  C_b * Real.exp (c_b * (Real.sqrt t + t))`. -/
theorem integral_exp_originBoundaryLocalTime_le
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    (α : ℝ) :
    ∃ C_b > 0, ∃ c_b > 0, ∀ t > 0, ∀ x > 0,
      Integrable (fun ω ↦ Real.exp (α * originBoundaryLocalTime t x B ω))
        (reflectedBridgeMeasure P_B) ∧
      ∫ ω, Real.exp (α * originBoundaryLocalTime t x B ω) ∂(reflectedBridgeMeasure P_B) ≤
        C_b * Real.exp (c_b * (Real.sqrt t + t)) := by
  have _ := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have _ : IsProbabilityMeasure (reflectedBridgeMeasure P_B) := inferInstance
  rcases le_or_gt α 0 with hα | hα
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht x _ ↦ ?_⟩
    have hmeas : Measurable (fun ω ↦ Real.exp (α * originBoundaryLocalTime t x B ω)) :=
      (measurable_const.mul (measurable_originBoundaryLocalTime hB_meas t x)).exp
    have hle1 (ω : Ω_B × ℝ) : Real.exp (α * originBoundaryLocalTime t x B ω) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg hα (originBoundaryLocalTime_nonneg t x B ω))
    have hint : Integrable (fun ω ↦ Real.exp (α * originBoundaryLocalTime t x B ω))
        (reflectedBridgeMeasure P_B) :=
      Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle1 ω)
    refine ⟨hint, (integral_mono hint (integrable_const 1) hle1).trans ?_⟩
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, one_mul, one_mul]
    exact Real.one_le_exp (add_nonneg (Real.sqrt_nonneg _) ht.le)
  · refine ⟨4 * Real.sqrt 2, by positivity, ((24 * α) ^ 2 + 1) / 2, by positivity,
        fun t ht x hx ↦ ?_⟩
    let c_b : ℝ := ((24 * α) ^ 2 + 1) / 2
    have hmeas : Measurable (fun ω ↦ Real.exp (α * originBoundaryLocalTime t x B ω)) :=
      (measurable_const.mul (measurable_originBoundaryLocalTime hB_meas t x)).exp
    have hpt (ω : Ω_B × ℝ) :
        ENNReal.ofReal (Real.exp (α * originBoundaryLocalTime t x B ω)) ≤
          Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal
            (Real.exp (α * bdryOcc t n (fun s ↦ reflectedBrownianBridge t x B s ω)))) atTop := by
      let X : ℝ≥0 → ℝ := fun s ↦ reflectedBrownianBridge t x B s ω
      let a : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((1 / (2 * localTimeScale n)) *
        ∫ s in Set.Ioc (0 : ℝ) t,
          (Set.Ico (0 : ℝ) (localTimeScale n)).indicator (fun _ ↦ (1 : ℝ)) (X s.toNNReal))
      let b : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (bdryOcc t n X)
      have ha_le_b (n : ℕ) : a n ≤ b n := by
        have hX_cont : Continuous X := continuous_reflectedBrownianBridge t x B ω
        have := localTimeScale_pos n
        rw [show b n = ENNReal.ofReal (bdryOcc t n X) from rfl,
          bdryOcc_eq_of_continuous ht n hX_cont]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hi_ind : IntegrableOn (fun s : ℝ ↦ (Set.Ico (0 : ℝ) (localTimeScale n)).indicator
            (fun _ ↦ (1 : ℝ)) (X s.toNNReal)) (Set.Ioc 0 t) volume := by
          have _ := isFiniteMeasure_Ioc_bdry 0 t
          exact Integrable.of_bound
            ((measurable_const.indicator measurableSet_Ico).comp
              (hX_cont.measurable.comp measurable_real_toNNReal)).aestronglyMeasurable
            1 (Eventually.of_forall fun s ↦ by
              rw [Real.norm_eq_abs]
              by_cases h : X s.toNNReal ∈ Set.Ico (0 : ℝ) (localTimeScale n) <;> simp [h])
        have hi_hat : IntegrableOn (fun s : ℝ ↦ bdryHat (localTimeScale n) (X s.toNNReal))
            (Set.Ioc 0 t) volume :=
          ((continuous_bdryHat _).comp (hX_cont.comp continuous_real_toNNReal)).continuousOn
            |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        exact setIntegral_mono_on hi_ind hi_hat measurableSet_Ioc fun s _ ↦
          indicator_Ico_le_bdryHat (localTimeScale_pos n) _
      have heq : originBoundaryLocalTime t x B ω = (Filter.liminf a atTop).toReal := by
        rw [originBoundaryLocalTime_def, pathOriginBoundaryLocalTime_def]
        simp only [ht, ↓reduceIte]
        congr 2
      rw [heq]
      by_cases htop : Filter.liminf a atTop = ⊤
      · rw [htop, ENNReal.toReal_top, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
        exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
          ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg hα.le (bdryOcc_nonneg t n X))))
      · let L : ℝ := (Filter.liminf a atTop).toReal
        have hL_eq : Filter.liminf a atTop = ENNReal.ofReal L := (ENNReal.ofReal_toReal htop).symm
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Filter.liminf a atTop)) with hL0 | hL_pos
        · rw [← hL0, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
          exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
            ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg hα.le (bdryOcc_nonneg t n X))))
        · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
          have hc_lim : Tendsto (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (α * u)))
              (𝓝 L) (𝓝 (ENNReal.ofReal (Real.exp (α * L)))) :=
            (ENNReal.continuous_ofReal.comp
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto
          have h_mem : ∀ᶠ u in 𝓝[<] L, u ∈ Set.Ioo (0 : ℝ) L :=
            eventually_nhdsWithin_iff.mpr
              (Eventually.mono (Ioi_mem_nhds hL_pos) fun _ hu_pos hu_lt ↦ ⟨hu_pos, hu_lt⟩)
          obtain ⟨u, hu_mem, hur⟩ :=
            (h_mem.and ((hc_lim.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hr))).exists
          have ⟨hu_gt, hu_lt⟩ := hu_mem
          have _ := hu_gt
          have hlt_lim : ENNReal.ofReal u < Filter.liminf a atTop := by
            dsimp only [L] at hu_lt
            rw [hL_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr hu_lt
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [eventually_lt_of_lt_liminf hlt_lim] with n hn
          have h_le_b : ENNReal.ofReal u ≤ b n := hn.le.trans (ha_le_b n)
          have hu_le : u ≤ bdryOcc t n X :=
            (ENNReal.ofReal_le_ofReal_iff (bdryOcc_nonneg t n X)).mp h_le_b
          exact hur.le.trans (ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_le hα.le)))
    have hlint_bd :
        (∫⁻ ω, ENNReal.ofReal (Real.exp (α * originBoundaryLocalTime t x B ω))
          ∂(reflectedBridgeMeasure P_B)) ≤
          ENNReal.ofReal (4 * Real.sqrt 2 * Real.exp (c_b * (Real.sqrt t + t))) := by
      have h_level (n : ℕ) :
          (∫⁻ ω, ENNReal.ofReal
              (Real.exp (α * bdryOcc t n (fun s ↦ reflectedBrownianBridge t x B s ω)))
            ∂(reflectedBridgeMeasure P_B)) ≤
            ENNReal.ofReal (4 * Real.sqrt 2 * Real.exp (c_b * (Real.sqrt t + t))) := by
        have hmid := lintegral_midpoint_exp_bdryOcc_le hB hB_meas ht hx (α := α) n
        have hexp := lintegral_exp_bdryOcc_le hB hB_meas hα (half_pos ht) x n
        refine (hmid.trans (mul_le_mul_of_nonneg_left hexp zero_le)).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlin : ((24 * α) ^ 2 + 1) * (t / 2) ≤ c_b * (Real.sqrt t + t) := by
          dsimp [c_b]; nlinarith [Real.sqrt_nonneg t]
        calc 2 * Real.sqrt 2 * (2 * Real.exp (((24 * α) ^ 2 + 1) * (t / 2)))
            = (4 * Real.sqrt 2) * Real.exp (((24 * α) ^ 2 + 1) * (t / 2)) := by ring
          _ ≤ (4 * Real.sqrt 2) * Real.exp (c_b * (Real.sqrt t + t)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlin) (by positivity)
      calc (∫⁻ ω, ENNReal.ofReal (Real.exp (α * originBoundaryLocalTime t x B ω))
            ∂(reflectedBridgeMeasure P_B))
          ≤ ∫⁻ ω, Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal
              (Real.exp (α * bdryOcc t n (fun s ↦ reflectedBrownianBridge t x B s ω)))) atTop
            ∂(reflectedBridgeMeasure P_B) := lintegral_mono hpt
        _ ≤ Filter.liminf (fun n : ℕ ↦ ∫⁻ ω, ENNReal.ofReal
              (Real.exp (α * bdryOcc t n (fun s ↦ reflectedBrownianBridge t x B s ω)))
              ∂(reflectedBridgeMeasure P_B)) atTop := lintegral_liminf_le fun n ↦
            ((measurable_const.mul ((measurable_bdryOcc t n).comp
              (measurable_path_reflectedBrownianBridge hB_meas t x))).exp).ennreal_ofReal
        _ ≤ ENNReal.ofReal (4 * Real.sqrt 2 * Real.exp (c_b * (Real.sqrt t + t))) :=
            liminf_le_of_frequently_le' (Frequently.of_forall h_level)
    have hint : Integrable (fun ω ↦ Real.exp (α * originBoundaryLocalTime t x B ω))
        (reflectedBridgeMeasure P_B) :=
      (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mp
        (hlint_bd.trans_lt ENNReal.ofReal_lt_top).ne
    refine ⟨hint, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hlint_bd

end BoundaryExpMoment

end ProbabilityTheory
