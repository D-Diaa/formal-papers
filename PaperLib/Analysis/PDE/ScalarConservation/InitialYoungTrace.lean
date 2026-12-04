/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConservationLaw.YoungMeasureCompactness
public import PaperLib.Analysis.PDE.ScalarConservationCauchy

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovDoubling
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.Distribution.TestFunction.Approximation

/-!
# Initial Young Measure Trace for Scalar Conservation Laws

Constructs the initial Young measure trace along $(0, \infty) \times \mathbb{R}$ for bounded
weak Cauchy solutions satisfying interior Kružkov entropy inequalities, and upgrades a Dirac
trace to a global boundary entropy solution, proved under standard Lean axioms.

## Main results

* `PaperLib.ScalarConservation.exists_initialYoungMeasure_trace`: existence of a bounded initial
  Young measure trace $\nu$ on $\mathbb{R}$ for any bounded weak Cauchy solution satisfying
  interior Kružkov entropy inequalities, recovering the initial datum $u_0$ as its barycenter and
  satisfying the global boundary Kružkov entropy inequality.
* `PaperLib.ScalarConservation.isBoundaryEntropySolution_of_initialYoungMeasure_dirac`: a bounded
  solution whose initial Young measure trace is concentrated at $\delta_{u_0(x)}$ almost
  everywhere is a global boundary Kružkov entropy solution.

## References

* E. Yu. Panov, "Existence of strong traces for generalized solutions of multidimensional scalar
  conservation laws", *J. Hyperbolic Differ. Equ.* **2** (2005).
* G.-Q. Chen and M. Rascle, "Initial layers and uniqueness of weak entropy solutions to hyperbolic
  conservation laws", *Arch. Ration. Mech. Anal.* **153** (2000).
* L. Tartar, "Compensated compactness and applications to partial differential equations", in
  *Nonlinear Analysis and Mechanics: Heriot-Watt Symposium*, Vol. IV, Research Notes in
  Mathematics, Vol. 39, Pitman, 1979.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016.
-/

public section

noncomputable section

open ScalarConservation

namespace PaperLib.ScalarConservation

open Set Filter Topology MeasureTheory TauCeti.PDE
open scoped ContDiff NNReal ENNReal

private lemma cd_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : E → ℝ}
    (h : ContDiff ℝ ∞ ψ) : Differentiable ℝ ψ := h.differentiable (by simp)

private lemma cont_deriv {ψ : ℝ → ℝ} (h : ContDiff ℝ ∞ ψ) : Continuous (deriv ψ) :=
  (contDiff_infty_iff_deriv.mp h).2.continuous

private lemma int_ind {s : Set ℝ} (hs : MeasurableSet s) (hf : volume s ≠ ⊤) :
    Integrable (s.indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
  (integrable_indicator_iff hs).mpr (integrableOn_const (C := (1 : ℝ)) hf)

private lemma integrable_of_memLp_top_fin {g : ℝ → ℝ} (hg : MemLp g ∞ volume) {s : Set ℝ}
    (hf : volume s < ⊤) : IntegrableOn g s volume :=
  have : IsFiniteMeasure (volume.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  (hg.restrict s).integrable le_top

private lemma mul_div_add1_le {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) : a * (ε / (a + 1)) ≤ ε := by
  rw [mul_div_left_comm]
  exact mul_le_of_le_one_right hε ((div_le_one (by linarith : 0 < a + 1)).mpr (by linarith))

private def Ramp (α : ℝ → ℝ) : Prop := ContDiff ℝ ∞ α ∧ (∀ s, 0 ≤ deriv α s) ∧
  (∀ s ≤ 0, α s = 0) ∧ (∀ s ≥ 1, α s = 1) ∧ tsupport (deriv α) ⊆ Ioo 0 1

private abbrev kε (α : ℝ → ℝ) (ε t : ℝ) : ℝ := ε⁻¹ * deriv α (t / ε)

private lemma intOn_prod {a b : ℝ → ℝ} (ha : Integrable a volume) (hb : Integrable b volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ a p.1 * b p.2) (Ioi 0 ×ˢ univ) volume := by
  rw [IntegrableOn, Measure.volume_eq_prod]; exact (ha.mul_prod hb).integrableOn

private lemma int_cc {ψ : ℝ → ℝ} (hcd : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) :
    Integrable ψ volume := hcd.continuous.integrable_of_hasCompactSupport hcs

private lemma bdd_Icc {B : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc (-B) B, |g y| ≤ M :=
  let ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hg.continuousOn
  ⟨max M 0, le_max_right _ _, fun y hy ↦ (Real.norm_eq_abs _ ▸ hM y hy).trans (le_max_left _ _)⟩

private lemma tendsto_mul0 (C : ℝ) : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] 0) (𝓝 (C * 0)) :=
    (continuous_const.mul continuous_id).continuousWithinAt; rwa [mul_zero] at h

private lemma tendsto_sub_mul0 {f g : ℝ → ℝ} {L C : ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 L))
    {r : ℝ} (hr : 0 < r) (hbd : ∀ ε ∈ Ioo (0 : ℝ) r, |f ε - g ε| ≤ C * ε) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  simpa [sub_add_cancel] using (tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_mul0 C)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.mono
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)))
      fun ε hε ↦ (Real.norm_eq_abs _).trans_le (hbd ε hε)))).add hg

private lemma hasDeriv_div {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (ε t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ α (s / ε)) (kε α ε t) t := by
  convert (cd_diff hα (t / ε)).hasDerivAt.comp t ((hasDerivAt_id t).div_const ε) using 1 <;>
    [(ext s; simp [div_eq_mul_inv]); ring]

private lemma ramp_bounds {α : ℝ → ℝ} (hα : Ramp α) (s : ℝ) : 0 ≤ α s ∧ α s ≤ 1 :=
  (le_total s 0).elim (fun h ↦ (hα.2.2.1 s h).symm ▸ ⟨le_rfl, zero_le_one⟩) fun hs0 ↦
    (le_total s 1).elim (fun hs1 ↦ ⟨hα.2.2.1 0 le_rfl ▸ monotone_of_deriv_nonneg (cd_diff hα.1)
      hα.2.1 hs0, hα.2.2.2.1 1 le_rfl ▸ monotone_of_deriv_nonneg (cd_diff hα.1) hα.2.1 hs1⟩)
      fun hs1 ↦ (hα.2.2.2.1 s hs1).symm ▸ ⟨zero_le_one, le_rfl⟩

private lemma ramp_pos_zero {α : ℝ → ℝ} (hα : Ramp α) : ∃ c : ℝ, 0 < c ∧ ∀ s ≤ c, α s = 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isClosed_tsupport (deriv α)).isOpen_compl 0 fun hm
    ↦ (hα.2.2.2.2 hm).1.false
  refine ⟨r / 2, half_pos hr, fun s hs ↦ (le_or_gt s 0).elim (hα.2.2.1 s) fun hs0 ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
    (cd_diff hα.1 t).hasDerivAt) ((cont_deriv hα.1).intervalIntegrable 0 s)
  rw [intervalIntegral.integral_congr fun t ht ↦ eq_zero_of_notMem_tsupport <| hsub <| by
    rw [uIcc_of_le hs0.le] at ht; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg ht.1]; exact ht.2.trans_lt (hs.trans_lt (half_lt_self hr)),
    intervalIntegral.integral_zero, hα.2.2.1 0 le_rfl, sub_zero] at hftc; exact hftc.symm

private lemma kern_cd {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (ε : ℝ) : ContDiff ℝ ∞ (kε α ε) :=
  contDiff_const.mul ((contDiff_infty_iff_deriv.mp hα).2.comp (contDiff_id.div_const ε))

private lemma kern_zero {α : ℝ → ℝ} (hts : tsupport (deriv α) ⊆ Ioo 0 1) {ε t : ℝ} (hε : 0 < ε)
    (ht : t ∉ Ioo 0 ε) : kε α ε t = 0 := by
  rw [kε, eq_zero_of_notMem_tsupport fun hm ↦ ht
    ⟨(div_pos_iff_of_pos_right hε).mp (hts hm).1, (div_lt_one hε).mp (hts hm).2⟩, mul_zero]

private lemma kern_int {α : ℝ → ℝ} (hα : Ramp α) {ε : ℝ} (hε : 0 < ε) :
    Integrable (kε α ε) volume := int_cc (kern_cd hα.1 ε)
  (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := ε)) fun _ ht ↦
    ⟨not_lt.mp fun h ↦ ht (kern_zero hα.2.2.2.2 hε fun m ↦ m.1.asymm h),
      not_lt.mp fun h ↦ ht (kern_zero hα.2.2.2.2 hε fun m ↦ m.2.asymm h)⟩)

private lemma kern_eq {α : ℝ → ℝ} (hα : Ramp α) {ε : ℝ} (hε : 0 < ε) :
    (∫ t : ℝ, kε α ε t = 1) ∧ (∫ t in Ioi 0, kε α ε t = 1) := by
  have hint : ∫ t : ℝ, kε α ε t = 1 := (by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun t (ht : t ∉ Ioc 0 ε) ↦ kern_zero
      hα.2.2.2.2 hε fun h ↦ ht ⟨h.1, h.2.le⟩), ← intervalIntegral.integral_of_le hε.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDeriv_div hα.1 ε t)
      ((kern_cd hα.1 ε).continuous.intervalIntegrable 0 ε), div_self hε.ne', zero_div,
      hα.2.2.2.1 1 le_rfl, hα.2.2.1 0 le_rfl, sub_zero])
  exact ⟨hint, by rw [← integral_indicator measurableSet_Ioi, show (Ioi (0 : ℝ)).indicator
    (kε α ε) = kε α ε from funext fun t ↦ if ht : t ∈ Ioi (0 : ℝ) then indicator_of_mem ht _
    else (indicator_of_notMem ht _).trans (kern_zero hα.2.2.2.2 hε fun h ↦ ht h.1).symm, hint]⟩

private lemma ramp_diff_props {α : ℝ → ℝ} (hα : Ramp α) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ s ≤ c, α s = 0) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) :
    let η : ℝ → ℝ := fun t ↦ α (t / ε₁) - α (t / ε₂)
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ t, 0 ≤ η t) ∧ tsupport η ⊆ Ioi 0 ∧
      (∀ t, deriv η t = kε α ε₁ t - kε α ε₂ t) ∧ ∫ t in Ioi 0, η t ≤ ε₂ - ε₁ := by
  intro η; have hε₂ := hε₁.trans hε₁₂; have hm := monotone_of_deriv_nonneg (cd_diff hα.1) hα.2.1
  have hvr {t : ℝ} (ht : ε₂ ≤ t) : η t = 0 := by simp [η, hα.2.2.2.1 _ ((one_le_div hε₁).mpr
    (hε₁₂.le.trans ht)), hα.2.2.2.1 _ ((one_le_div hε₂).mpr ht)]
  have hsupp : Function.support η ⊆ Icc (c * ε₁) ε₂ := fun t ht ↦ ⟨not_lt.mp fun h ↦ ht <| by
    have h1' := (div_le_iff₀ hε₁).mpr h.le; simp [η, hc _ h1', hc _ ((le_or_gt t 0).elim
      (fun h0 ↦ (div_nonpos_of_nonpos_of_nonneg h0 hε₂.le).trans hc0.le) fun h0 ↦
      (div_lt_div_of_pos_left h0 hε₁ hε₁₂).le.trans h1')], not_lt.mp fun h ↦ ht (hvr h.le)⟩
  refine ⟨(hα.1.comp (contDiff_id.div_const ε₁)).sub (hα.1.comp (contDiff_id.div_const ε₂)),
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp, fun t ↦ (le_or_gt t 0).elim
      (fun h ↦ by simp [η, hα.2.2.1 _ (div_nonpos_of_nonpos_of_nonneg h hε₁.le), hα.2.2.1 _
        (div_nonpos_of_nonpos_of_nonneg h hε₂.le)]) fun h ↦ sub_nonneg.mpr (hm
        (div_lt_div_of_pos_left h hε₁ hε₁₂).le),
    (closure_minimal hsupp isClosed_Icc).trans fun t ht ↦ lt_of_lt_of_le (mul_pos hc0 hε₁) ht.1,
    fun t ↦ ((hasDeriv_div hα.1 ε₁ t).sub (hasDeriv_div hα.1 ε₂ t)).deriv, ?_⟩
  have hid (ε a b : ℝ) : IntervalIntegrable (fun t ↦ α (t / ε)) volume a b :=
    (hα.1.continuous.comp (continuous_id.div_const ε)).intervalIntegrable a b
  have hsc (ε : ℝ) (hε : 0 < ε) : ∫ t in (0 : ℝ)..ε, α (t / ε) = ε * ∫ s in (0 : ℝ)..1, α s := by
    simpa [div_self hε.ne', zero_div, smul_eq_mul] using
      intervalIntegral.integral_comp_div α hε.ne' (a := 0) (b := ε)
  have hsub_int : ∫ t in Ioi 0, η t = (∫ t in (0 : ℝ)..ε₂, α (t / ε₁)) - ∫ t in (0 : ℝ)..ε₂,
      α (t / ε₂) := by
    rw [← integral_indicator measurableSet_Ioi, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      fun t (ht : t ∉ Ioc 0 ε₂) ↦ (if ht0 : t ∈ Ioi 0 then (indicator_of_mem ht0 _).trans
        (hvr (not_le.mp fun h ↦ ht ⟨ht0, h⟩).le) else indicator_of_notMem ht0 _),
      ← intervalIntegral.integral_of_le hε₂.le,
      ← intervalIntegral.integral_sub (hid ε₁ 0 ε₂) (hid ε₂ 0 ε₂)]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rcases eq_or_lt_of_le ((uIcc_of_le hε₂.le ▸ ht).1) with rfl | ht0 <;>
        [simp [η, hα.2.2.1 0 le_rfl]; rw [indicator_of_mem ht0]]
  have h12 : ∫ t in (0 : ℝ)..ε₂, α (t / ε₁) = (∫ t in (0 : ℝ)..ε₁, α (t / ε₁)) + (ε₂ - ε₁) := by
    have hc1 : ∫ t in ε₁..ε₂, α (t / ε₁) = ε₂ - ε₁ := (by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ hα.2.2.2.1 _
        ((one_le_div hε₁).mpr ((uIcc_of_le hε₁₂.le ▸ ht).1))]; simp)
    linarith [intervalIntegral.integral_add_adjacent_intervals (hid ε₁ 0 ε₁) (hid ε₁ ε₁ ε₂)]
  have hInn : 0 ≤ ∫ s in (0 : ℝ)..1, α s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ (ramp_bounds hα s).1
  rw [hsub_int, h12, hsc ε₁ hε₁, hsc ε₂ hε₂]; nlinarith

private lemma tendsto_unif {F : Filter ℝ} [F.NeBot] {g : ℝ → ℝ}
    (happrox : ∀ δ > 0, ∃ (g' : ℝ → ℝ) (L' : ℝ),
      Tendsto g' F (𝓝 L') ∧ ∀ᶠ ε in F, |g ε - g' ε| ≤ δ) : ∃ L : ℝ, Tendsto g F (𝓝 L) := by
  choose gs Ls ht hnear using fun n : ℕ ↦ happrox (1 / ((n : ℝ) + 1)) (by positivity)
  have hcauchy : CauchySeq Ls := Metric.cauchySeq_iff.mpr fun η hη ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / η); refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle : |Ls m - Ls n| ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) :=
      le_of_tendsto (((ht m).sub (ht n)).abs) (by
        filter_upwards [hnear m, hnear n] with ε hmε hnε
        linarith [abs_sub_le (gs m ε) (g ε) (gs n ε), abs_sub_comm (gs m ε) (g ε)])
    have hlt (k : ℕ) (hk : N ≤ k) : 1 / ((k : ℝ) + 1) < η / 2 := (div_lt_iff₀ (by positivity)).mpr
      (by nlinarith [(Nat.cast_le.mpr hk : (N : ℝ) ≤ k), (div_lt_iff₀ hη).mp hN])
    rw [Real.dist_eq]; linarith [hlt m hm, hlt n hn]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩; obtain ⟨N₁, hN₁⟩ := exists_nat_gt (3 / η)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL (η / 3) (by positivity); let N := max N₁ N₂
  have hδ : 1 / ((N : ℝ) + 1) < η / 3 := (div_lt_iff₀ (by positivity)).mpr (by
    nlinarith [(Nat.cast_le.mpr (le_max_left N₁ N₂) : (N₁ : ℝ) ≤ N), (div_lt_iff₀ hη).mp hN₁])
  have hLN : |Ls N - L| < η / 3 := by simpa [Real.dist_eq] using hN₂ N (le_max_right N₁ N₂)
  filter_upwards [hnear N, Metric.tendsto_nhds.mp (ht N) (η / 3) (by positivity)] with ε h1 h2
  rw [Real.dist_eq] at h2 ⊢; linarith [abs_sub_le (g ε) (gs N ε) L, abs_sub_le (gs N ε) (Ls N) L]

private lemma sub_nonneg_1d {ψ : ℝ → ℝ} (hcd : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) :
    ∃ ψ₁ ψ₂ : ℝ → ℝ, ContDiff ℝ ∞ ψ₁ ∧ HasCompactSupport ψ₁ ∧ (∀ x, 0 ≤ ψ₁ x) ∧
      ContDiff ℝ ∞ ψ₂ ∧ HasCompactSupport ψ₂ ∧ (∀ x, 0 ≤ ψ₂ x) ∧ ψ = fun x ↦ ψ₁ x - ψ₂ x := by
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨M, hM⟩ := hcs.isCompact.exists_bound_of_continuousOn hcd.continuous.continuousOn
  let b : ContDiffBump (0 : ℝ) := ⟨max R₀ 1, max R₀ 1 + 1, by positivity, by linarith⟩
  let χ (x : ℝ) := (max M 0 + 1) * b x; refine ⟨fun x ↦ ψ x + χ x, χ, hcd.add
    (contDiff_const.mul b.contDiff), hcs.add b.hasCompactSupport.mul_left, fun x ↦ ?_,
    contDiff_const.mul b.contDiff, b.hasCompactSupport.mul_left, fun _ ↦ mul_nonneg (by positivity)
    b.nonneg, funext fun _ ↦ by simp⟩; dsimp only; by_cases hx : x ∈ tsupport ψ
  · have hbx := b.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left R₀ 1)
      (hR₀ hx)); have hbd : |ψ x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    simp only [χ, hbx, mul_one]; linarith [neg_abs_le (ψ x), le_max_left M 0]
  · rw [eq_zero_of_notMem_tsupport hx, zero_add]; exact mul_nonneg (by positivity) b.nonneg

private lemma approx_l1 {h : ℝ → ℝ} (hh : Integrable h volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∫ x : ℝ, |h x - ψ x| ≤ δ := by
  obtain ⟨g, hg_cs, hg_l1, hg_cont, hg_int⟩ := hh.exists_hasCompactSupport_integral_sub_le
    (half_pos hδ); let K' := Metric.cthickening 1 (tsupport g)
  have hK' : IsCompact K' := hg_cs.isCompact.cthickening
  have hV : 0 < volume.real K' + 1 := by positivity
  obtain ⟨φ, hφ_supp, hφ_dist⟩ := hg_cont.exists_testFunction_dist_le (Ω := ⊤) hg_cs.isCompact
    Subset.rfl one_pos (subset_univ _) (div_pos (half_pos hδ) hV)
  have hφ_int : Integrable (φ : ℝ → ℝ) volume := int_cc φ.contDiff φ.hasCompactSupport
  have hgφ : ∫ x : ℝ, |g x - φ x| ≤ δ / 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K') fun x hx ↦ by simp
      [eq_zero_of_notMem_tsupport fun hm ↦ hx (Metric.self_subset_cthickening _ hm),
        eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_supp hm)]]
    have h1 := setIntegral_mono_on (hg_int.sub hφ_int).abs.integrableOn (integrableOn_const
      (C := δ / 2 / (volume.real K' + 1)) hK'.measure_lt_top.ne) hK'.measurableSet fun x _ ↦
      show |(g - ⇑φ) x| ≤ _ by rw [Pi.sub_apply, ← Real.dist_eq, dist_comm]; exact hφ_dist x
    rw [setIntegral_const, smul_eq_mul] at h1; dsimp only [Pi.sub_apply] at h1
    nlinarith [mul_div_cancel₀ (δ / 2) hV.ne', show (0 : ℝ) ≤ (δ / 2) / (volume.real K' + 1) by
      positivity, show volume.real K' ≤ volume.real K' + 1 by linarith]
  have htri : ∫ x : ℝ, |h x - φ x| ≤ (∫ x : ℝ, |h x - g x|) + ∫ x : ℝ, |g x - φ x| :=
    (integral_mono (hh.sub hφ_int).abs ((hh.sub hg_int).abs.add (hg_int.sub hφ_int).abs) fun x ↦
      abs_sub_le (h x) (g x) (φ x)).trans_eq (integral_add (hh.sub hg_int).abs
      (hg_int.sub hφ_int).abs)
  exact ⟨φ, φ.contDiff, φ.hasCompactSupport, by
    linarith [show ∫ x : ℝ, |h x - g x| ≤ δ / 2 by simpa [Real.norm_eq_abs] using hg_l1]⟩

private inductive IsPWL : (ℝ → ℝ) → Prop
  | const (c : ℝ) : IsPWL (fun _ ↦ c) | abs_sub (k : ℝ) : IsPWL (fun y ↦ |y - k|)
  | add {f g : ℝ → ℝ} (hf : IsPWL f) (hg : IsPWL g) : IsPWL (fun y ↦ f y + g y)
  | smul (c : ℝ) {f : ℝ → ℝ} (hf : IsPWL f) : IsPWL (fun y ↦ c * f y)

private lemma exists_pwl_approx_Icc {B : ℝ} (hB : 0 ≤ B) {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ P : ℝ → ℝ, IsPWL P ∧ ∀ y ∈ Icc (-B) B, |Φ y - P y| ≤ δ := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · exact ⟨_, IsPWL.const (Φ 0), fun y hy ↦ by simp [show y = 0 by linarith [hy.1, hy.2], hδ.le]⟩
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc (a := -B)
    (b := B)).uniformContinuousOn_of_continuous hΦ.continuousOn) δ hδ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B / η); let N := max N₀ 1; let Δ := 2 * B / N
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_lt : Δ < η := (div_lt_iff₀ hNR).mpr (by nlinarith
    [(Nat.cast_le.mpr (le_max_left N₀ 1) : (N₀ : ℝ) ≤ N), (div_lt_iff₀ hη_pos).mp hN₀])
  let node (i : ℕ) : ℝ := -B + i * Δ; have hnode0 : node 0 = -B := by simp [node]
  have hnodeN : node N = B := by simp only [node, Δ]; field_simp [hNR.ne']; ring
  have hmono : Monotone node := fun _ _ hij ↦ by dsimp only [node]; gcongr
  have hmem {k : ℕ} (hk : k ≤ N) : node k ∈ Icc (-B) B :=
    ⟨hnode0 ▸ hmono (Nat.zero_le k), hnodeN ▸ hmono hk⟩
  have hclaim : ∀ m ≤ N, ∃ P : ℝ → ℝ, IsPWL P ∧
      (∀ y ∈ Icc (-B) (node m), |Φ y - P y| ≤ δ) ∧ (∀ y ≥ node m, P y = Φ (node m)) := by
    intro m hm; induction m with
    | zero => exact ⟨_, IsPWL.const (Φ (-B)), fun y hy ↦ by simp [show y = -B by
        linarith [hy.1, hy.2, hnode0], hδ.le], fun _ _ ↦ by rw [hnode0]⟩
    | succ m ih =>
      obtain ⟨P, hP_pwl, hP_err, hP_right⟩ := ih (Nat.le_of_succ_le hm); let u := node m
      let v := node (m + 1); let r (y : ℝ) : ℝ := (2 * Δ)⁻¹ * (|y - u| + ((-1) * |y - v| + Δ))
      have huv : v - u = Δ := by simp only [u, v, node, Nat.cast_add, Nat.cast_one]; ring
      refine ⟨fun y ↦ P y + (Φ v - Φ u) * r y, hP_pwl.add (IsPWL.smul _ (IsPWL.smul _
        ((IsPWL.abs_sub u).add ((IsPWL.smul _ (IsPWL.abs_sub v)).add (IsPWL.const _))))),
        fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rcases le_or_gt y u with hyu | hyu
        · have hr0 : r y = 0 := (by
            dsimp only [r]; rw [abs_of_nonpos (sub_nonpos.mpr hyu), abs_of_nonpos (sub_nonpos.mpr
              (hyu.trans (hmono (Nat.le_succ m))))]; exact mul_eq_zero_of_right _ (by linarith))
          simpa [hr0] using hP_err y ⟨hy.1, hyu⟩
        · have hr_eq : r y = (y - u) / Δ := (by
            dsimp only [r]; rw [abs_of_nonneg (sub_nonneg.mpr hyu.le), abs_of_nonpos
              (sub_nonpos.mpr hy.2)]; field_simp [hΔ_pos.ne']; linarith [huv])
          have hru : 0 ≤ r y ∧ r y ≤ 1 := by rw [hr_eq]; exact ⟨div_nonneg
            (sub_nonneg.mpr hyu.le) hΔ_pos.le, (div_le_one hΔ_pos).mpr (by linarith [hy.2, huv])⟩
          have hym : y ∈ Icc (-B) B := ⟨hy.1, hy.2.trans (hnodeN ▸ hmono hm)⟩
          have hfu := hη y hym u (hmem (Nat.le_of_succ_le hm))
            (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyu.le)]; linarith [hy.2, huv])
          have hfv := hη y hym v (hmem hm) (by rw [Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hyu, huv])
          rw [Real.dist_eq] at hfu hfv; dsimp only; rw [hP_right y hyu.le, show Φ y -
            (Φ u + (Φ v - Φ u) * r y) = (1 - r y) * (Φ y - Φ u) + r y * (Φ y - Φ v) by ring]
          linarith [(abs_add_le ((1 - r y) * (Φ y - Φ u)) (r y * (Φ y - Φ v))).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hru.2), abs_of_nonneg hru.1]),
            mul_le_mul_of_nonneg_left hfu.le (sub_nonneg.mpr hru.2),
            mul_le_mul_of_nonneg_left hfv.le hru.1]
      · have hyu' : u ≤ y := (hmono (Nat.le_succ m)).trans hy; have hr1 : r y = 1 := (by
          dsimp only [r]; rw [abs_of_nonneg (sub_nonneg.mpr hyu'), abs_of_nonneg
            (sub_nonneg.mpr hy)]; field_simp [hΔ_pos.ne']; linarith [huv])
        dsimp only; rw [hP_right y hyu', hr1]; change Φ u + (Φ v - Φ u) * 1 = Φ v; ring
  let ⟨P, h1, h2, _⟩ := hclaim N le_rfl; exact ⟨P, h1, fun y hy ↦ h2 y (hnodeN ▸ hy)⟩

section WithRamp

private abbrev Ω : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ

private def BddMeas (u : ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  Measurable (Function.uncurry u) ∧ ∀ t x, |u t x| ≤ B

private abbrev traceInt (α : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Φ h : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ p in Ω, kε α ε p.1 * Φ (u p.1 p.2) * h p.2

private lemma ae_Ω : ∀ᵐ p : ℝ × ℝ ∂volume.restrict Ω, p ∈ Ω :=
  ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)

private lemma cont_abs_sub (k : ℝ) : Continuous (fun y : ℝ ↦ |y - k|) :=
  (continuous_id.sub continuous_const).abs

private lemma int_abs_deriv {ψ : ℝ → ℝ} (hcd : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) :
    Integrable (fun x : ℝ ↦ |deriv ψ x|) volume :=
  (cont_deriv hcd).abs.integrable_of_hasCompactSupport hcs.deriv.abs

private lemma congr_gt {f g : ℝ → ℝ} {L : ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 L)) (h : ∀ ε > 0,
    f ε = g ε) : Tendsto f (𝓝[>] 0) (𝓝 L) := hg.congr' (by
  filter_upwards [self_mem_nhdsWithin] with ε hε; exact (h ε hε).symm)

private lemma ramp_prod_intOn {α : ℝ → ℝ} (hα : Ramp α) {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ}
    (hg : Integrable g volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ kε α ε p.1 * g p.2) Ω volume := intOn_prod (kern_int hα hε) hg

private lemma ramp_prod_eq {α : ℝ → ℝ} (hα : Ramp α) {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ}
    (hg : Integrable g volume) : ∫ p in Ω, kε α ε p.1 * g p.2 = ∫ x : ℝ, g x := by
  rw [setIntegral_Ioi_prod_univ_eq_iterated_tx (ramp_prod_intOn hα hε hg)]
  simp_rw [integral_const_mul, integral_mul_const, (kern_eq hα hε).2, one_mul]

private lemma kern_prod_int {α : ℝ → ℝ} (hα : Ramp α) {F G : ℝ × ℝ → ℝ} (hFm : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hFC : ∀ p, |F p| ≤ C) (hGm : AEStronglyMeasurable G volume)
    {g : ℝ → ℝ} (hg : Integrable g volume) (hGg : ∀ p, |G p| ≤ g p.2) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun p : ℝ × ℝ ↦ kε α ε p.1 * F p * G p) Ω volume := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ C * |kε α ε p.1 * g p.2|) volume := by
    rw [Measure.volume_eq_prod]; exact (((kern_int hα hε).mul_prod hg).abs).const_mul C
  refine (hprod.mono' ((((kern_cd hα.1 ε).continuous.comp continuous_fst).aestronglyMeasurable.mul
    hFm.aestronglyMeasurable).mul hGm) (Eventually.of_forall fun p ↦ ?_)).integrableOn
  change |kε α ε p.1 * F p * G p| ≤ C * |kε α ε p.1 * g p.2|; rw [abs_mul, abs_mul,
    abs_mul (kε α ε p.1) (g p.2), abs_of_nonneg ((abs_nonneg _).trans (hGg p))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hFC p) (abs_nonneg _)) (hGg p) (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) hC)).trans_eq (by ring)

private lemma abs_sub_le_B {B : ℝ} {u : ℝ → ℝ → ℝ} (hu : BddMeas u B) (t x k : ℝ) :
    |u t x - k| ≤ B + |k| :=
  (abs_sub _ _).trans (add_le_add (hu.2 t x) le_rfl)

private lemma flux_bd {B : ℝ} {u : ℝ → ℝ → ℝ} (hu : BddMeas u B) {f : ℝ → ℝ} (hf : Continuous f)
    (k : ℝ) : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ t x : ℝ, |kruzkovFlux f k (u t x)| ≤ Mf := by
  obtain ⟨M, hM, hMb⟩ := bdd_Icc (B := B) (hf.sub (continuous_const (y := f k)))
  refine ⟨M, hM, fun t x ↦ ?_⟩; rw [← real_sign_mul_sub_eq_kruzkovFlux, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by rcases lt_trichotomy (u t x - k) 0 with
    h | h | h <;> simp [h, Real.sign_of_neg, Real.sign_of_pos])).trans
    (hMb _ (abs_le.mp (hu.2 t x)))

private lemma meas_flux {B : ℝ} {u : ℝ → ℝ → ℝ} (hu : BddMeas u B) {f : ℝ → ℝ} (hf : Continuous f)
    (k : ℝ) : Measurable (fun p : ℝ × ℝ ↦ kruzkovFlux f k (u p.1 p.2)) := by
  simp_rw [kruzkovFlux_apply]; exact Measurable.ite (measurableSet_le measurable_const hu.1)
    ((hf.measurable.comp hu.1).sub measurable_const)
      (measurable_const.sub (hf.measurable.comp hu.1))

private lemma traceInt_int {α : ℝ → ℝ} (hα : Ramp α) {B : ℝ} {u : ℝ → ℝ → ℝ} (hu : BddMeas u B)
    {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {h : ℝ → ℝ} (hh : Integrable h volume) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun p : ℝ × ℝ ↦ kε α ε p.1 * Φ (u p.1 p.2) * h p.2) Ω volume := by
  obtain ⟨M, hM, hMb⟩ := bdd_Icc (B := B) hΦ; exact kern_prod_int hα (hΦ.measurable.comp hu.1) hM
    (fun p ↦ hMb _ (abs_le.mp (hu.2 p.1 p.2))) (by rw [Measure.volume_eq_prod]; exact
      hh.aestronglyMeasurable.comp_snd) hh.abs (fun _ ↦ le_rfl) hε

private lemma traceInt_sub_le {α : ℝ → ℝ} (hα : Ramp α) {B : ℝ} {u : ℝ → ℝ → ℝ} (hu : BddMeas u B)
    {Φ₁ Φ₂ : ℝ → ℝ} (hΦ₁ : Continuous Φ₁) (hΦ₂ : Continuous Φ₂) {δ : ℝ}
    (hdiff : ∀ y ∈ Icc (-B) B, |Φ₁ y - Φ₂ y| ≤ δ) {h : ℝ → ℝ} (hh : Integrable h volume)
    {ε : ℝ} (hε : 0 < ε) : |traceInt α u Φ₁ h ε - traceInt α u Φ₂ h ε| ≤ δ * ∫ x : ℝ, |h x| := by
  dsimp only [traceInt]; rw [← integral_sub (traceInt_int hα hu hΦ₁ hh hε)
    (traceInt_int hα hu hΦ₂ hh hε), ← Real.norm_eq_abs]; have hgδ := hh.abs.const_mul δ
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (Eventually.of_forall
    fun _ ↦ norm_nonneg _) (ramp_prod_intOn hα hε hgδ) (Eventually.of_forall fun p ↦ ?_)).trans_eq
    ((ramp_prod_eq hα hε hgδ).trans (integral_const_mul _ _)))
  dsimp only; have hnn := mul_nonneg (inv_nonneg.mpr hε.le) (hα.2.1 (p.1 / ε))
  rw [← sub_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnn]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hdiff _ (abs_le.mp (hu.2 p.1 p.2))) hnn) (abs_nonneg _)).trans_eq (by ring)

private lemma tendsto_abs_nn {α : ℝ → ℝ} (hα : Ramp α) {B : ℝ} {u : ℝ → ℝ → ℝ} (hu : BddMeas u B)
    {f : ℝ → ℝ} (hf : Continuous f) (hu_ent : SatisfiesKruzkovEntropy1DOn Ω f (Function.uncurry u))
    (k : ℝ) {ψ : ℝ → ℝ} (hcd : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) (hnn : ∀ x, 0 ≤ ψ x) :
    ∃ L : ℝ, Tendsto (traceInt α u (fun y ↦ |y - k|) ψ) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨c, hc0, hc⟩ := ramp_pos_zero hα; obtain ⟨Mf, hMf_nn, hflux_bd⟩ := flux_bd hu hf k
  have hψ_int := int_cc hcd hcs; let C := Mf * ∫ x : ℝ, |deriv ψ x|
  have hψd_nn : 0 ≤ ∫ x : ℝ, |deriv ψ x| := integral_nonneg (μ := volume) fun _ ↦ abs_nonneg _
  let g (ε : ℝ) := traceInt α u (fun y ↦ |y - k|) ψ ε - C * ε
  have hg_step {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) : g ε₂ ≤ g ε₁ := by
    obtain ⟨hη_cd, hη_cs, hη_nn, hη_ts, hη_deriv, hη_int_le⟩ := ramp_diff_props hα hc0 hc hε₁ hε₁₂
    let η (t : ℝ) := α (t / ε₁) - α (t / ε₂)
    let hi {ε : ℝ} (hε : 0 < ε) := traceInt_int hα hu (cont_abs_sub k) hψ_int hε
    have hi_dom : IntegrableOn (fun p : ℝ × ℝ ↦ Mf * (η p.1 * |deriv ψ p.2|)) Ω volume :=
      (intOn_prod (int_cc hη_cd hη_cs) (int_abs_deriv hcd hcs)).const_mul Mf
    let rem (p : ℝ × ℝ) := kruzkovFlux f k (u p.1 p.2) * (η p.1 * deriv ψ p.2)
    have hrm_bd (p : ℝ × ℝ) : |rem p| ≤ Mf * (η p.1 * |deriv ψ p.2|) := (by
      dsimp only [rem, η]; rw [abs_mul, abs_mul, abs_of_nonneg (hη_nn p.1)]
      exact mul_le_mul_of_nonneg_right (hflux_bd p.1 p.2) (mul_nonneg (hη_nn p.1) (abs_nonneg _)))
    have hi_rem : IntegrableOn rem Ω volume := hi_dom.mono' (((meas_flux hu hf
      k).aestronglyMeasurable.mul (((hη_cd.continuous.comp continuous_fst).mul ((cont_deriv
        hcd).comp continuous_snd)).aestronglyMeasurable)).restrict) (Eventually.of_forall hrm_bd)
    have hineq' : 0 ≤ traceInt α u (fun y ↦ |y - k|) ψ ε₁ - traceInt α u (fun y ↦ |y - k|) ψ ε₂ +
        ∫ p in Ω, rem p := (hu_ent.entropy_ineq k (isNonnegSmoothCompactTestOn_mul hη_cd hη_cs
      hη_nn hη_ts hcd hcs hnn)).trans_eq (by
      dsimp only [Function.uncurry, traceInt]; have hadd := (integral_add ((hi hε₁).sub
        (hi (hε₁.trans hε₁₂))) hi_rem).symm; dsimp only [Pi.sub_apply] at hadd; rw [← integral_sub
        (hi hε₁) (hi (hε₁.trans hε₁₂)), hadd]; refine integral_congr_ae (Eventually.of_forall fun
        p ↦ ?_); dsimp only [rem]; rw [deriv_mul_const (cd_diff hη_cd p.1), hη_deriv p.1,
        deriv_const_mul _ (cd_diff hcd p.2)]; ring)
    have hrem1 : ∫ p in Ω, rem p ≤ C * (ε₂ - ε₁) := (integral_mono hi_rem hi_dom fun p ↦
      (le_abs_self _).trans (hrm_bd p)).trans (by
      rw [setIntegral_Ioi_prod_univ_eq_iterated_tx hi_dom]; simp_rw [integral_const_mul,
        integral_mul_const]; dsimp only [C]; nlinarith [mul_le_mul_of_nonneg_left hη_int_le
        hMf_nn, integral_nonneg (μ := volume) fun x : ℝ ↦ abs_nonneg (deriv ψ x)])
    dsimp only [g]; linarith
  have hg_bdd : BddAbove (g '' Ioi 0) := ⟨(B + |k|) * ∫ x : ℝ, ψ x, by
    rintro _ ⟨ε, hε, rfl⟩; have hbd1 := integral_mono (traceInt_int hα hu (cont_abs_sub k)
      hψ_int hε) (ramp_prod_intOn hα hε (hψ_int.const_mul (B + |k|))) fun p ↦
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_sub_le_B hu p.1 p.2 k)
        (mul_nonneg (inv_nonneg.mpr hε.le) (hα.2.1 _))) (hnn p.2)).trans_eq (mul_assoc _ _ _)
    rw [ramp_prod_eq hα hε (hψ_int.const_mul (B + |k|)), integral_const_mul] at hbd1
    have hce : 0 ≤ C * ε := mul_nonneg (mul_nonneg hMf_nn hψd_nn) hε.le; dsimp only [g, traceInt]
      at *; linarith⟩
  refine ⟨sSup (g '' Ioi 0), ?_⟩
  simpa [g, sub_add_cancel] using ((AntitoneOn.tendsto_nhdsGT (fun ε₁ hε₁ ε₂ _ hle ↦
    (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ le_rfl) (hg_step hε₁)) hg_bdd).add (tendsto_mul0 C))

private lemma tendsto_traceInt_id {α : ℝ → ℝ} (hα : Ramp α) {B : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : BddMeas u B) {f : ℝ → ℝ} (hf : Continuous f) {u₀ : ℝ → ℝ}
    (hu_weak : IsWeakCauchySolution f u₀ u) {ψ : ℝ → ℝ} (hcd : ContDiff ℝ ∞ ψ)
    (hcs : HasCompactSupport ψ) :
    Tendsto (traceInt α u id ψ) (𝓝[>] 0) (𝓝 (∫ x : ℝ, u₀ x * ψ x)) := by
  obtain ⟨Mf, hMf_nn, hMb⟩ := bdd_Icc (B := B) hf; let C := Mf * ∫ x : ℝ, |deriv ψ x|
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine tendsto_sub_mul0 (C := C) tendsto_const_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    fun ε ⟨hε0, _⟩ ↦ ?_; let φ (p : ℝ × ℝ) := (b p.1 * (1 - α (p.1 / ε))) * ψ p.2
  have hφ : IsSpacetimeTest φ := isSpacetimeTest_iff.mpr ⟨((b.contDiff.comp contDiff_fst).mul
    (contDiff_const.sub (hα.1.comp (contDiff_fst.div_const ε)))).mul (hcd.comp contDiff_snd),
    HasCompactSupport.of_support_subset_isCompact (b.hasCompactSupport.isCompact.prod
      hcs.isCompact) fun p hp ↦ ⟨subset_tsupport b fun h0 ↦ hp (by simp [φ, h0]),
        subset_tsupport ψ fun h0 ↦ hp (by simp [φ, h0])⟩⟩
  have hdt : ∀ p ∈ Ω, deriv (fun s ↦ φ (s, p.2)) p.1 = -(kε α ε p.1) * ψ p.2 := by
    rintro ⟨t, x⟩ ⟨ht1, _⟩; rcases lt_or_ge t 1 with hlt | _
    · rw [(by filter_upwards [Ioo_mem_nhds (by linarith [mem_Ioi.mp ht1] : (-1 : ℝ) < t) hlt]
          with s hs; simp [φ, b.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by
          rw [dist_zero_right, Real.norm_eq_abs, abs_le]; exact ⟨hs.1.le, hs.2.le⟩))] :
        (fun s ↦ φ (s, x)) =ᶠ[𝓝 t] fun s ↦ (1 - α (s / ε)) * ψ x).deriv_eq]
      simpa using (((hasDerivAt_const t (1 : ℝ)).sub (hasDeriv_div hα.1 ε t)).mul_const (ψ x)).deriv
    · rw [(by filter_upwards [Ioi_mem_nhds (by linarith : ε < t)] with s hs; simp [φ,
          hα.2.2.2.1 _ ((one_le_div hε0).mpr hs.le)] :
        (fun s ↦ φ (s, x)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ)).deriv_eq, deriv_const t 0,
        kern_zero hα.2.2.2.2 hε0 fun h ↦ by linarith [h.2], neg_zero, zero_mul]
  let rem (p : ℝ × ℝ) := f (u p.1 p.2) * ((b p.1 * (1 - α (p.1 / ε))) * deriv ψ p.2)
  have hpt_bd : ∀ p ∈ Ω, ‖rem p‖ ≤ Mf * ((Ioo 0 ε).indicator (fun _ ↦ (1 : ℝ)) p.1 *
      |deriv ψ p.2|) := fun p hp ↦ by
    have hbbd : |b p.1 * (1 - α (p.1 / ε))| ≤ (Ioo 0 ε).indicator (fun _ ↦ (1 : ℝ)) p.1 := by
      rw [abs_mul, abs_of_nonneg b.nonneg]; by_cases hp1 : p.1 ∈ Ioo 0 ε
      · rw [indicator_of_mem hp1]; have ha := ramp_bounds hα (p.1 / ε); rw [abs_of_nonneg
          (sub_nonneg.mpr ha.2)]; exact (mul_le_mul b.le_one (by linarith [ha.1])
          (sub_nonneg.mpr ha.2) zero_le_one).trans_eq (one_mul 1)
      · rw [indicator_of_notMem hp1, hα.2.2.2.1 _ ((one_le_div hε0).mpr (not_lt.mp fun h ↦
          hp1 ⟨hp.1, h⟩)), sub_self, abs_zero, mul_zero]
    dsimp only [rem]; rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]; exact
      (mul_le_mul_of_nonneg_right (mul_le_mul (hMb _ (abs_le.mp (hu.2 p.1 p.2))) hbbd
        (abs_nonneg _) hMf_nn) (abs_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hi_id' : IntegrableOn (fun p : ℝ × ℝ ↦ -(kε α ε p.1 * u p.1 p.2 * ψ p.2)) Ω volume :=
    (traceInt_int hα hu continuous_id (int_cc hcd hcs) hε0).neg
  have hi_dom : IntegrableOn (fun p : ℝ × ℝ ↦ Mf * ((Ioo 0 ε).indicator (fun _ ↦ (1 : ℝ)) p.1 *
      |deriv ψ p.2|)) Ω volume := (intOn_prod (int_ind measurableSet_Ioo measure_Ioo_lt_top.ne)
    (int_abs_deriv hcd hcs)).const_mul Mf
  have hi_f : IntegrableOn rem Ω volume := hi_dom.mono' (((hf.measurable.comp
    hu.1).aestronglyMeasurable.mul (((((b.contDiff (n := (⊤ : ℕ∞))).continuous.comp
    continuous_fst).mul (continuous_const.sub (hα.1.continuous.comp (continuous_fst.div_const
    ε)))).mul ((cont_deriv hcd).comp continuous_snd)).aestronglyMeasurable)).restrict)
    (ae_Ω.mono hpt_bd)
  have hsub_eq : traceInt α u id ψ ε - ∫ x : ℝ, u₀ x * ψ x = ∫ p in Ω, rem p := by
    have hweak := hu_weak.weak_eq hφ; simp_rw [show ∀ x : ℝ, φ (0, x) = ψ x from fun x ↦ by
      simp [φ, b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), hα.2.2.1 0
        le_rfl]] at hweak
    have hadd : (∫ p in Ω, -(kε α ε p.1 * u p.1 p.2 * ψ p.2)) + ∫ p in Ω, rem p = ∫ p in Ω,
        (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 + f (u p.1 p.2) *
          deriv (fun y ↦ φ (p.1, y)) p.2) := by
      rw [← integral_add hi_id' hi_f]; refine setIntegral_congr_fun (measurableSet_Ioi.prod
        MeasurableSet.univ) fun p hp ↦ ?_; have hdx : deriv (fun y ↦ φ (p.1, y)) p.2 =
        (b p.1 * (1 - α (p.1 / ε))) * deriv ψ p.2 := deriv_const_mul (b p.1 * (1 - α (p.1 / ε)))
        (cd_diff hcd p.2)
      rw [hdt p hp, hdx]; dsimp only [rem]; ring
    rw [integral_neg] at hadd; dsimp only [traceInt, id_eq] at hadd ⊢; linarith
  rw [hsub_eq, ← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm rem).trans
    ((integral_mono_ae hi_f.norm hi_dom (ae_Ω.mono hpt_bd)).trans_eq ?_)
  rw [setIntegral_Ioi_prod_univ_eq_iterated_tx hi_dom]; simp_rw [integral_const_mul,
    integral_mul_const, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr
    Ioo_subset_Ioi_self, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo_of_le hε0.le, sub_zero]; dsimp only [C]; ring

private lemma st_kern_int {α : ℝ → ℝ} (hα : Ramp α) {B : ℝ} {u : ℝ → ℝ → ℝ} (hu : BddMeas u B)
    {Φ : ℝ × ℝ → ℝ} (hΦ : IsNonnegSpacetimeTest Φ) {R : ℝ}
    (hΦ0 : ∀ t x : ℝ, x ∉ Icc (-R) R → Φ (t, x) = 0) (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun p : ℝ × ℝ ↦ kε α ε p.1 * |u p.1 p.2 - k| * Φ p) Ω volume := by
  obtain ⟨M₀, hM₀⟩ := hΦ.isSpacetimeTest.hasCompactSupport.exists_bound_of_continuous
    hΦ.isSpacetimeTest.contDiff.continuous
  have hg : Integrable (fun x : ℝ ↦ max M₀ 0 * (Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) x)
      volume := (int_ind measurableSet_Icc measure_Icc_lt_top.ne).const_mul (max M₀ 0)
  refine kern_prod_int hα (F := fun p ↦ |u p.1 p.2 - k|) (continuous_abs.measurable.comp
    (hu.1.sub (measurable_const (a := k)))) (add_nonneg ((abs_nonneg _).trans (hu.2 0 0))
    (abs_nonneg _)) (fun p ↦ (abs_abs _).trans_le (abs_sub_le_B hu p.1 p.2 k))
    hΦ.isSpacetimeTest.contDiff.continuous.aestronglyMeasurable hg (fun p ↦ ?_) hε
  by_cases hp2 : p.2 ∈ Icc (-R) R
  · rw [indicator_of_mem hp2, mul_one]; exact (hM₀ p).trans (le_max_left _ _)
  · rw [hΦ0 p.1 p.2 hp2, abs_zero, indicator_of_notMem hp2, mul_zero]

private lemma bdry_pass {α : ℝ → ℝ} (hα : Ramp α) {B : ℝ} {u : ℝ → ℝ → ℝ} (hu : BddMeas u B)
    {f : ℝ → ℝ} (hf : Continuous f) (hu_ent : SatisfiesKruzkovEntropy1DOn Ω f (Function.uncurry u))
    {ν : ℝ → Measure ℝ} (htrace : ∀ (Φ : ℝ → ℝ), Continuous Φ → ∀ h : ℝ → ℝ, Integrable h volume →
      Tendsto (traceInt α u Φ h) (𝓝[>] 0) (𝓝 (∫ x : ℝ, youngPairing (ν x) Φ * h x)))
    (k : ℝ) {Φ : ℝ × ℝ → ℝ} (hΦ : IsNonnegSpacetimeTest Φ) :
    0 ≤ (∫ p in Ω, (|u p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
          kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
      ∫ x : ℝ, youngPairing (ν x) (fun y ↦ |y - k|) * Φ (0, x) := by
  have hcdΦ := hΦ.isSpacetimeTest.contDiff; have hcsΦ := hΦ.isSpacetimeTest.hasCompactSupport
  obtain ⟨c, hc0, hc⟩ := ramp_pos_zero hα; obtain ⟨Mf, _, hflux_bd⟩ := flux_bd hu hf k
  obtain ⟨R₀, hR₀⟩ := hcsΦ.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ); let R := max R₀ 1
  obtain ⟨L₀, hL₀⟩ := hcsΦ.isCompact.exists_bound_of_continuousOn
    (hcdΦ.continuous_fderiv (by simp)).continuousOn; let LΦ := max L₀ 0
  have hΦ_lip (t x : ℝ) : |Φ (t, x) - Φ (0, x)| ≤ LΦ * |t| := by
    simpa [Real.norm_eq_abs, Prod.norm_def] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun q _ ↦ cd_diff hcdΦ q) (fun q _ ↦ by
        by_cases hq : q ∈ tsupport Φ <;> [exact (hL₀ q hq).trans (le_max_left _ _);
          (rw [fderiv_eq_zero_of_notMem_tsupport hq, norm_zero]; exact le_max_right _ _)])
      trivial trivial (x := (0, x)) (y := (t, x))
  have hΦ_zero (t x : ℝ) (hx : x ∉ Icc (-R) R) : Φ (t, x) = 0 := eq_zero_of_notMem_tsupport fun hm
    ↦ hx (abs_le.mp ((le_max_right |t| |x|).trans ((by simpa [Metric.mem_closedBall,
      dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hR₀ hm : max |t| |x| ≤ R₀).trans
      (le_max_left R₀ 1))))
  have hΦ0_int : Integrable (fun x : ℝ ↦ Φ (0, x)) volume := (hcdΦ.continuous.comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun x hx ↦
      not_not.mp (mt (hΦ_zero 0 x) hx))
  have hdt := integrable_deriv_t_smoothCompactTest hΦ.isSpacetimeTest.isSmoothCompactTestOn_univ
  have hdx := integrable_deriv_x_smoothCompactTest hΦ.isSpacetimeTest.isSmoothCompactTestOn_univ
  let bulk (p : ℝ × ℝ) := |u p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
    kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2
  let bound (p : ℝ × ℝ) := (B + |k|) * |deriv (fun s ↦ Φ (s, p.2)) p.1| +
    Mf * |deriv (fun y ↦ Φ (p.1, y)) p.2|
  have hbound_int : IntegrableOn bound Ω volume := ((hdt.abs.const_mul (B + |k|)).add
    (hdx.abs.const_mul Mf)).integrableOn
  have hbulk_meas : AEStronglyMeasurable bulk (volume.restrict Ω) :=
    (((continuous_abs.measurable.comp (hu.1.sub measurable_const)).aestronglyMeasurable.mul
      hdt.aestronglyMeasurable).add ((meas_flux hu hf k).aestronglyMeasurable.mul
      hdx.aestronglyMeasurable)).restrict
  have hbulk_bd (ε : ℝ) (p : ℝ × ℝ) : ‖α (p.1 / ε) * bulk p‖ ≤ bound p := by
    have ha := ramp_bounds hα (p.1 / ε); rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul, abs_abs]; exact add_le_add (mul_le_mul_of_nonneg_right (abs_sub_le_B hu
      p.1 p.2 k) (abs_nonneg _)) (mul_le_mul_of_nonneg_right (hflux_bd p.1 p.2) (abs_nonneg _))
  have hB_tend : Tendsto (fun ε : ℝ ↦ ∫ p in Ω, α (p.1 / ε) * bulk p) (𝓝[>] 0) (𝓝 (∫ p in Ω,
      bulk p)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall fun ε ↦
      (((hα.1.continuous.comp (continuous_fst.div_const ε)).aestronglyMeasurable.restrict).mul
        hbulk_meas)) (Eventually.of_forall fun ε ↦ Eventually.of_forall (hbulk_bd ε)) hbound_int ?_
    filter_upwards [ae_Ω] with p hp; refine tendsto_const_nhds.congr' ?_
    filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hp.1))]
      with ε hε; rw [hα.2.2.2.1 _ ((one_le_div hε.1).mpr hε.2), one_mul]
  let A_int (ε : ℝ) : ℝ := ∫ p in Ω, kε α ε p.1 * |u p.1 p.2 - k| * Φ p
  refine ge_of_tendsto (hB_tend.add (tendsto_sub_mul0 (htrace (fun y ↦ |y - k|) (cont_abs_sub k)
    (fun x ↦ Φ (0, x)) hΦ0_int) zero_lt_one fun ε ⟨hε, _⟩ ↦ by
    have hiA := st_kern_int hα hu hΦ hΦ_zero k hε
    have hiA0 := traceInt_int hα hu (cont_abs_sub k) hΦ0_int hε
    have hg_err : Integrable (fun x : ℝ ↦ (B + |k|) * LΦ * ε * (Icc (-R) R).indicator
        (fun _ ↦ 1) x) volume := (int_ind measurableSet_Icc measure_Icc_lt_top.ne).const_mul _
    dsimp only [A_int, traceInt]; rw [← integral_sub hiA hiA0, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hiA.sub hiA0).norm
      (ramp_prod_intOn hα hε hg_err) ?_).trans_eq (by
        rw [ramp_prod_eq hα hε hg_err, integral_const_mul, integral_indicator measurableSet_Icc,
          setIntegral_const, smul_eq_mul, mul_one]; exact mul_right_comm _ ε _))
    filter_upwards [ae_Ω] with p hp; have hnn := mul_nonneg (inv_nonneg.mpr hε.le) (hα.2.1
      (p.1 / ε)); dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg hnn, abs_abs]
    by_cases hp1 : p.1 < ε
    · by_cases hp2 : p.2 ∈ Icc (-R) R
      · rw [indicator_of_mem hp2, mul_one, mul_assoc]; have h2 : |Φ p - Φ (0, p.2)| ≤ LΦ * ε :=
          (hΦ_lip p.1 p.2).trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hp.1.le]; exact
            hp1.le) (le_max_right L₀ 0))
        refine (mul_le_mul_of_nonneg_left (mul_le_mul (abs_sub_le_B hu p.1 p.2 k) h2
          (abs_nonneg _) (add_nonneg ((abs_nonneg _).trans (hu.2 0 0)) (abs_nonneg k)))
          hnn).trans_eq ?_; ring
      · simp [hΦ_zero p.1 p.2 hp2, hΦ_zero 0 p.2 hp2, hp2]
    · have hk0 : kε α ε p.1 = 0 := kern_zero hα.2.2.2.2 hε (fun h ↦ hp1 h.2)
      rw [hk0, show ε⁻¹ * deriv α (p.1 / ε) = 0 from hk0, zero_mul, zero_mul, zero_mul])) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε; let ψ (p : ℝ × ℝ) := α (p.1 / ε) * Φ p
  refine (hu_ent.entropy_ineq k ((isNonnegSpacetimeTest_iff.mpr ⟨isSpacetimeTest_iff.mpr
    ⟨(hα.1.comp (contDiff_fst.div_const ε)).mul hcdΦ, hcsΦ.mul_left⟩, fun p ↦ mul_nonneg
    (ramp_bounds hα _).1 (hΦ.nonneg p)⟩).isNonnegSmoothCompactTestOn ((closure_minimal
    (show Function.support ψ ⊆ Ici (c * ε) ×ˢ univ from fun p hp ↦ ⟨not_lt.mp fun hlt ↦ hp
      (by simp [ψ, hc _ ((div_le_iff₀ hε).mpr hlt.le)]), trivial⟩) (isClosed_Ici.prod
      isClosed_univ)).trans fun p hp ↦ ⟨lt_of_lt_of_le (mul_pos hc0 hε) hp.1,
      trivial⟩))).trans_eq ?_; dsimp only [Function.uncurry, A_int, Function.comp_apply]
  rw [← integral_add (f := fun p ↦ α (p.1 / ε) * bulk p) (hbound_int.mono'
    (((hα.1.continuous.comp (continuous_fst.div_const ε)).aestronglyMeasurable.restrict).mul
      hbulk_meas) (Eventually.of_forall (hbulk_bd ε))) (st_kern_int hα hu hΦ hΦ_zero k hε)]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  have hdx' : deriv (fun y ↦ ψ (p.1, y)) p.2 = α (p.1 / ε) * deriv (fun y ↦ Φ (p.1, y)) p.2 :=
    deriv_const_mul (α (p.1 / ε)) (((cd_diff hcdΦ).comp ((differentiable_const p.1).prodMk
      differentiable_id)) p.2); dsimp only [ψ] at hdx'; dsimp only
  rw [deriv_fun_mul (d := fun s ↦ Φ (s, p.2)) (hasDeriv_div hα.1 ε p.1).differentiableAt
    (((cd_diff hcdΦ).fun_comp (differentiable_id.prodMk (differentiable_const p.2))) p.1),
    (hasDeriv_div hα.1 ε p.1).deriv, hdx']; dsimp only [bulk]; ring

private lemma trace_test_lim {α : ℝ → ℝ} (hα : Ramp α) {B : ℝ} {u : ℝ → ℝ → ℝ} (hu : BddMeas u B)
    {f : ℝ → ℝ} (hf : Continuous f) (hu_ent : SatisfiesKruzkovEntropy1DOn Ω f (Function.uncurry u))
    (hB : 0 ≤ B) {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {ψ : ℝ → ℝ} (hcd : ContDiff ℝ ∞ ψ)
    (hcs : HasCompactSupport ψ) : ∃ L : ℝ, Tendsto (traceInt α u Φ ψ) (𝓝[>] 0) (𝓝 L) := by
  have hψ_int := int_cc hcd hcs; have hgood : ∀ {P : ℝ → ℝ}, IsPWL P → Continuous P ∧
      ∃ L : ℝ, Tendsto (traceInt α u P ψ) (𝓝[>] 0) (𝓝 L) := by
    intro P hP; induction hP with
    | const c => exact ⟨continuous_const, c * ∫ x : ℝ, ψ x, congr_gt tendsto_const_nhds
        fun ε hε ↦ (integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)).trans
          ((integral_const_mul c _).trans (congrArg (c * ·) (ramp_prod_eq hα hε hψ_int)))⟩
    | abs_sub k =>
      obtain ⟨ψ₁, ψ₂, hc1, hs1, hn1, hc2, hs2, hn2, rfl⟩ := sub_nonneg_1d hcd hcs
      obtain ⟨L₁, hL₁⟩ := tendsto_abs_nn hα hu hf hu_ent k hc1 hs1 hn1
      obtain ⟨L₂, hL₂⟩ := tendsto_abs_nn hα hu hf hu_ent k hc2 hs2 hn2
      refine ⟨cont_abs_sub k, L₁ - L₂, congr_gt (hL₁.sub hL₂) fun ε hε ↦ ?_⟩
      dsimp only [traceInt]; rw [← integral_sub (traceInt_int hα hu (cont_abs_sub k)
        (int_cc hc1 hs1) hε) (traceInt_int hα hu (cont_abs_sub k) (int_cc hc2 hs2) hε)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    | add _ _ ihf ihg =>
      obtain ⟨L₁, hL₁⟩ := ihf.2; obtain ⟨L₂, hL₂⟩ := ihg.2
      refine ⟨ihf.1.add ihg.1, L₁ + L₂, congr_gt (hL₁.add hL₂) fun ε hε ↦ ?_⟩
      dsimp only [traceInt]; rw [← integral_add (traceInt_int hα hu ihf.1 hψ_int hε)
        (traceInt_int hα hu ihg.1 hψ_int hε)]; congr 1; ext p; ring
    | smul c _ ihf =>
      obtain ⟨L, hL⟩ := ihf.2; refine ⟨continuous_const.mul ihf.1, c * L, congr_gt
        (hL.const_mul c) fun ε _ ↦ ?_⟩; dsimp only [traceInt]; rw [← integral_const_mul]
      congr 1; ext p; ring
  refine tendsto_unif fun δ hδ ↦ ?_; let Mψ := ∫ x : ℝ, |ψ x|; have hMψ : 0 < Mψ + 1 := by
    positivity
  obtain ⟨P, hP_pwl, hP_bd⟩ := exists_pwl_approx_Icc hB hΦ (div_pos hδ hMψ)
  obtain ⟨hP_cont, L', hL'⟩ := hgood hP_pwl; refine ⟨traceInt α u P ψ, L', hL', ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε; refine (traceInt_sub_le hα hu hΦ hP_cont
    hP_bd hψ_int hε).trans ?_; rw [div_mul_eq_mul_div, div_le_iff₀ hMψ]; nlinarith
    [show 0 ≤ Mψ from integral_nonneg (μ := volume) fun _ ↦ abs_nonneg _]

private lemma youngSeq_props {α : ℝ → ℝ} (hα : Ramp α) {B : ℝ} {u : ℝ → ℝ → ℝ} (hu : BddMeas u B)
    (hB : 0 ≤ B) (εs : ℕ → ℝ) (hε_pos : ∀ m, 0 < εs m) :
    let νs : ℕ → ℝ → Measure ℝ := fun m x ↦
      (volume.withDensity fun t ↦ ENNReal.ofReal (kε α (εs m) t)).map (fun t ↦ u t x)
    (∀ m, IsBoundedYoungMeasure volume (νs m) B) ∧
    (∀ m (Φ : ℝ → ℝ), Continuous Φ → ∀ h : ℝ → ℝ, Integrable h volume →
      ∫ x : ℝ, youngPairing (νs m x) Φ * h x = traceInt α u Φ h (εs m)) := by
  intro νs; let ρ (m : ℕ) : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (kε α (εs m) t)
  have hux (x) : Measurable (fun t ↦ u t x) := hu.1.comp (measurable_id.prodMk measurable_const)
  have hρ_prob (m : ℕ) : IsProbabilityMeasure (ρ m) := ⟨by rw [withDensity_apply _
    MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (kern_int hα
      (hε_pos m)) (Eventually.of_forall fun t ↦ mul_nonneg (inv_nonneg.mpr (hε_pos m).le)
      (hα.2.1 _)), (kern_eq hα (hε_pos m)).1, ENNReal.ofReal_one]⟩
  refine ⟨fun m ↦ ⟨⟨fun x ↦ (Measure.isProbabilityMeasure_map_iff (hux x).aemeasurable).mpr
    (hρ_prob m), fun s hs ↦ ?_⟩, hB, Eventually.of_forall fun x ↦ ?_⟩, fun m Φ hΦ h hh ↦ ?_⟩
  · rw [show (fun x : ℝ ↦ νs m x s) = fun x : ℝ ↦ ∫⁻ t : ℝ, s.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (u t x) ∂(ρ m) from funext fun x ↦ (Measure.map_apply (hux x) hs).trans
          (lintegral_indicator_one (hux x hs)).symm]
    exact Measurable.lintegral_prod_left' ((measurable_const.indicator hs).comp hu.1)
  · dsimp only [νs]; rw [Measure.map_apply (hux x) measurableSet_Icc.compl, show (fun t ↦ u t x) ⁻¹'
      (Icc (-B) B)ᶜ = ∅ from eq_empty_of_forall_notMem fun t ht ↦ ht (abs_le.mp (hu.2 t x)),
      measure_empty]
  · have hkm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (kε α (εs m) t)) :=
      ENNReal.continuous_ofReal.measurable.comp (kern_cd hα.1 (εs m)).continuous.measurable
    have hpair (x : ℝ) : youngPairing (νs m x) Φ = ∫ t in Ioi 0, kε α (εs m) t * Φ (u t x) := by
      dsimp only [νs, ρ]; rw [youngPairing_apply, integral_map (hux x).aemeasurable
        hΦ.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hkm
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]; simp_rw [smul_eq_mul,
        ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (hε_pos m).le) (hα.2.1 _)),
        ← integral_indicator measurableSet_Ioi]; refine integral_congr_ae (Eventually.of_forall
        fun t ↦ ?_); dsimp only; by_cases ht : t ∈ Ioi (0 : ℝ); · simp [ht]
      · have hk0 : (εs m)⁻¹ * deriv α (t / εs m) = 0 := kern_zero hα.2.2.2.2 (hε_pos m) fun h ↦
          ht h.1; rw [indicator_of_notMem ht, hk0, zero_mul]
    simp_rw [hpair, ← integral_mul_const]; exact (setIntegral_Ioi_prod_univ_eq_iterated_xt
      (traceInt_int hα hu hΦ hh (hε_pos m))).symm

private lemma barycenter_eq {α : ℝ → ℝ} (hα : Ramp α) {B : ℝ} {u : ℝ → ℝ → ℝ} (hu : BddMeas u B)
    {f : ℝ → ℝ} (hf : Continuous f) {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume)
    (hu_weak : IsWeakCauchySolution f u₀ u) (hu₀_bdd : ∀ x, |u₀ x| ≤ B) {ν : ℝ → Measure ℝ}
    (hν : IsBoundedYoungMeasure volume ν B) (htrace : ∀ (Φ : ℝ → ℝ), Continuous Φ →
      ∀ h : ℝ → ℝ, Integrable h volume →
        Tendsto (traceInt α u Φ h) (𝓝[>] 0) (𝓝 (∫ x : ℝ, youngPairing (ν x) Φ * h x))) :
    ∀ᵐ x ∂volume, youngPairing (ν x) id = u₀ x := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hu.2 0 0)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ hfin ↦ integrable_of_memLp_top_fin
    (hν.ae_memLp_top_youngPairing continuous_id).2.1 hfin) (fun _ _ hfin ↦
    integrable_of_memLp_top_fin hu₀ hfin) fun s hs hfin ↦ ?_
  let h := s.indicator (fun _ : ℝ ↦ (1 : ℝ)); have hh : Integrable h volume := int_ind hs hfin.ne
  refine sub_eq_zero.mp (abs_eq_zero.mp <| le_antisymm (le_of_forall_pos_le_add ?_) (abs_nonneg _))
  intro η hη; obtain ⟨ψ, hcd, hcs, hl1⟩ := approx_l1 hh (div_pos hη (by linarith : 0 < 2 * B + 1))
  have hψ_int := int_cc hcd hcs
  have hL1 (g : ℝ → ℝ) (hglp : MemLp g ⊤ volume) (hgbd : ∀ᵐ x ∂volume, |g x| ≤ B) :
      |(∫ x : ℝ, g x * h x) - ∫ x : ℝ, g x * ψ x| ≤ B * ∫ x : ℝ, |h x - ψ x| := by
    have hi_h : Integrable (fun x ↦ g x * h x) volume := hglp.integrable_mul
      (memLp_one_iff_integrable.mpr hh)
    have hi_ψ : Integrable (fun x ↦ g x * ψ x) volume := hglp.integrable_mul
      (memLp_one_iff_integrable.mpr hψ_int)
    rw [← integral_sub hi_h hi_ψ, ← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm
      _).trans ((integral_mono_ae (hi_h.sub hi_ψ).norm ((hh.sub hψ_int).abs.const_mul B)
      ?_).trans_eq (integral_const_mul B _))
    filter_upwards [hgbd] with x hx; rw [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h1 := hL1 (fun x ↦ youngPairing (ν x) id) (hν.ae_memLp_top_youngPairing continuous_id).2.1
    (hν.ae_abs_youngPairing_le (p := id) (fun y hy ↦ abs_le.mpr hy))
  have h2 := hL1 u₀ hu₀ (Eventually.of_forall hu₀_bdd); have hind (g : ℝ → ℝ) : ∫ x : ℝ,
      g x * h x = ∫ x in s, g x := (by
    rw [← integral_indicator hs]; congr 1; ext x; by_cases hx : x ∈ s <;> simp [h, hx])
  rw [tendsto_nhds_unique (htrace id continuous_id ψ hψ_int) (tendsto_traceInt_id hα hu hf
    hu_weak hcd hcs)] at h1; rw [← hind (fun x ↦ youngPairing (ν x) id), ← hind u₀]
  rw [abs_sub_comm] at h2; linarith [mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ 2 * B),
    mul_div_add1_le (by positivity : 0 ≤ 2 * B) hη.le, abs_sub_le
    (∫ x : ℝ, youngPairing (ν x) id * h x) (∫ x : ℝ, u₀ x * ψ x) (∫ x : ℝ, u₀ x * h x)]

end WithRamp

/-- Existence of a bounded initial Young measure trace on $(0, \infty) \times \mathbb{R}$ for
any bounded weak Cauchy solution of $\partial_t u + \partial_x (f(u)) = 0$ satisfying the
interior Kružkov entropy inequalities. -/
theorem exists_initialYoungMeasure_trace
    {f : ℝ → ℝ} (hf_cont : Continuous f) {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume)
    {u : ℝ → ℝ → ℝ} (hu_weak : IsWeakCauchySolution f u₀ u)
    (hu_ent : SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f (Function.uncurry u))
    {B : ℝ} (hB : 0 ≤ B) (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∀ t x, |u t x| ≤ B) (hu₀_bdd : ∀ x, |u₀ x| ≤ B)
    {α : ℝ → ℝ} (hα_cd : ContDiff ℝ ∞ α) (hα_d_nn : ∀ s, 0 ≤ deriv α s)
    (hα0 : ∀ s ≤ 0, α s = 0) (hα1 : ∀ s ≥ 1, α s = 1)
    (hα_ts : tsupport (deriv α) ⊆ Ioo (0 : ℝ) 1) :
    ∃ ν : ℝ → Measure ℝ,
      IsBoundedYoungMeasure volume ν B ∧ (∀ᵐ x ∂volume, youngPairing (ν x) id = u₀ x) ∧
      (∀ (Φ : ℝ → ℝ), Continuous Φ → ∀ h : ℝ → ℝ, Integrable h volume →
        Tendsto (fun ε : ℝ ↦ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (ε⁻¹ * deriv α (p.1 / ε)) * Φ (u p.1 p.2) * h p.2)
          (𝓝[>] 0) (𝓝 (∫ x : ℝ, youngPairing (ν x) Φ * h x))) ∧
      (∀ (k : ℝ) (Φ : ℝ × ℝ → ℝ), IsNonnegSpacetimeTest Φ →
        0 ≤ (∫ p in Ioi (0 : ℝ) ×ˢ univ, (|u p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
          kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
          ∫ x : ℝ, youngPairing (ν x) (fun y ↦ |y - k|) * Φ (0, x)) := by
  let εs (m : ℕ) : ℝ := 1 / ((m : ℝ) + 2)
  let hα : Ramp α := ⟨hα_cd, hα_d_nn, hα0, hα1, hα_ts⟩; let hu : BddMeas u B := ⟨hu_meas, hu_bdd⟩
  obtain ⟨hν_bdd, hν_pair⟩ := youngSeq_props hα hu hB εs fun _ ↦ by positivity
  obtain ⟨φ, ν, hφ_strict, hν_young, hν_tend⟩ :=
    exists_subseq_tendsto_youngMeasure_of_sigmaFinite hν_bdd
  have htrace (Φ : ℝ → ℝ) (hΦ : Continuous Φ) (h : ℝ → ℝ) (hh : Integrable h volume) :
      Tendsto (traceInt α u Φ h) (𝓝[>] 0) (𝓝 (∫ x : ℝ, youngPairing (ν x) Φ * h x)) := by
    obtain ⟨M, hM_nn, hMb⟩ := bdd_Icc (B := B) hΦ
    obtain ⟨L, hL⟩ := tendsto_unif (F := 𝓝[>] 0) (g := traceInt α u Φ h) fun δ hδ ↦ by
      obtain ⟨ψ, hcd, hcs, hl1⟩ := approx_l1 hh (div_pos hδ (by positivity : 0 < M + 1))
      obtain ⟨L', hL'⟩ := trace_test_lim hα hu hf_cont hu_ent hB hΦ hcd hcs
      refine ⟨traceInt α u Φ ψ, L', hL', ?_⟩; filter_upwards [self_mem_nhdsWithin] with ε hε
      have hψ_int := int_cc hcd hcs; have hbd0 := traceInt_sub_le hα hu hΦ (Φ₂ := fun _ ↦ 0)
        continuous_const (fun y hy ↦ by simpa using hMb y hy) (h := fun x ↦ h x - ψ x)
        (hh.sub hψ_int) hε
      have hsub_eq : traceInt α u Φ h ε - traceInt α u Φ ψ ε = traceInt α u Φ (fun x ↦ h x - ψ x)
          ε - traceInt α u (fun _ ↦ 0) (fun x ↦ h x - ψ x) ε := by
        dsimp only [traceInt]; rw [← integral_sub (traceInt_int hα hu hΦ hh hε)
          (traceInt_int hα hu hΦ hψ_int hε)]; simp [mul_sub]
      rw [hsub_eq]; linarith [mul_le_mul_of_nonneg_left hl1 hM_nn, mul_div_add1_le hM_nn hδ.le]
    have hsub2 := hν_tend Φ hΦ h hh; simp_rw [hν_pair _ Φ hΦ h hh] at hsub2
    rwa [tendsto_nhds_unique (hL.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hφ_strict.tendsto_atTop).atTop_add tendsto_const_nhds),
      Eventually.of_forall fun k ↦ (by positivity : (0 : ℝ) < 1 / (↑(φ k) + 2))⟩)) hsub2] at hL
  exact ⟨ν, hν_young, barycenter_eq hα hu hf_cont hu₀ hu_weak hu₀_bdd hν_young htrace, htrace,
    fun k Φ hΦ ↦ bdry_pass hα hu hf_cont hu_ent htrace k hΦ⟩

/-- If a bounded weak/entropy solution admits a bounded initial Young measure trace
concentrated at the Dirac mass $\delta_{u_0(x)}$ almost everywhere, then it is a global
boundary Kružkov entropy solution. -/
theorem isBoundaryEntropySolution_of_initialYoungMeasure_dirac
    {f : ℝ → ℝ} {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume)
    {u : ℝ → ℝ → ℝ}
    (hu_mem : MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)))
    (hu_flux : LocallyIntegrableOn (f ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume)
    {ν : ℝ → Measure ℝ} (hν_dirac : ∀ᵐ x ∂volume, ν x = Measure.dirac (u₀ x))
    (hbdry : ∀ (k : ℝ) (Φ : ℝ × ℝ → ℝ), IsNonnegSpacetimeTest Φ →
      0 ≤ (∫ p in Ioi (0 : ℝ) ×ˢ univ, (|u p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
        ∫ x : ℝ, youngPairing (ν x) (fun y ↦ |y - k|) * Φ (0, x)) :
    IsBoundaryEntropySolution f u₀ u := by
  refine isBoundaryEntropySolution_iff.mpr
    ⟨hu_mem, hu₀.locallyIntegrable le_top, hu_flux, fun k Φ hΦ ↦ (hbdry k Φ hΦ).trans_eq ?_⟩
  congr 1 <;> [exact integral_congr_ae (Eventually.of_forall fun p ↦ by
    dsimp only; rw [real_sign_mul_sub_eq_kruzkovFlux]); exact integral_congr_ae
    (hν_dirac.mono fun x hx ↦ by dsimp only; rw [hx, youngPairing_dirac])]

end PaperLib.ScalarConservation
