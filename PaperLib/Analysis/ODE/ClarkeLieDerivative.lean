/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.FilippovSolution
public import PaperLib.Analysis.ODE.FixedTimeStability
public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Clarke Lie Derivatives and Nonsmooth Chain Rules Along ODE and Filippov Trajectories

Set-valued Clarke Lie derivatives `ODE.clarkeLieDeriv f V x` for locally Lipschitz functions on
real Hilbert spaces and first- and second-order nonsmooth chain rules along autonomous ODE and
Filippov trajectories (proved under standard Lean axioms):

1. **Clarke Lie derivative and basic properties**: `ODE.clarkeLieDeriv`, nonemptiness,
   finite-dimensional compactness and order boundedness, negation symmetry, and singleton collapse
   at strict Fréchet differentiability points.
2. **Filippov–ODE equivalence for continuous vector fields**:
   `ODE.isFilippovSolFrom_iff_isGlobalAutoODESol_of_continuous` under any open-positive Borel
   measure `μ`.
3. **General Lebourg-MVT nonsmooth chain rule**:
   `ODE.ae_hasDerivAt_mem_clarkeLieDeriv_of_locallyLipschitz` and its localized open-domain
   form `ODE.ae_hasDerivAt_mem_clarkeLieDeriv_of_locallyLipschitzOn_Icc`, establishing local
   absolute continuity of `W ∘ x` and almost-everywhere membership
   `(W ∘ x)'(t) ∈ L_f W(x(t))` without requiring Clarke regularity of `W`.
4. **First- and second-order Clarke-regular chain rules**:
   `ODE.ae_hasDerivAt_mem_clarkeLieDeriv_of_isFilippovSol` and
   `ODE.ae_secondDeriv_mem_clarkeLieDeriv_of_isFilippovSol`.
5. **Concrete witnesses**: `ODE.clarkeLieDeriv_abs_zero_witness` and
   `ODE.not_isClarkeRegular_neg_abs_sharpness`.

## Main declarations

- `ODE.clarkeLieDeriv`, `ODE.clarkeLieDeriv_def`, `ODE.mem_clarkeLieDeriv_iff`,
  `ODE.nonempty_clarkeLieDeriv`, `ODE.isCompact_clarkeLieDeriv`,
  `ODE.bddAbove_clarkeLieDeriv`, `ODE.bddBelow_clarkeLieDeriv`,
  `ODE.clarkeLieDeriv_neg`, `ODE.clarkeLieDeriv_eq_singleton_of_hasStrictFDerivAt`.
- `ODE.isFilippovSolFrom_iff_isGlobalAutoODESol_of_continuous`.
- `ODE.ae_hasDerivAt_mem_clarkeLieDeriv_of_locallyLipschitz`,
  `ODE.ae_hasDerivAt_mem_clarkeLieDeriv_of_locallyLipschitzOn_Icc`.
- `ODE.ae_hasDerivAt_mem_clarkeLieDeriv_of_isFilippovSol`.
- `ODE.ae_secondDeriv_mem_clarkeLieDeriv_of_isFilippovSol`.
- `ODE.clarkeLieDeriv_abs_zero_witness`, `ODE.not_isClarkeRegular_neg_abs_sharpness`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology InnerProductSpace Pointwise

namespace ODE

/-! ## 1. Set-Valued Clarke Lie Derivative and Basic Properties -/

section BasicProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The set-valued **Clarke Lie derivative** of `V : H → ℝ` along a vector field `f : H → H` at
`x : H`, defined as `{⟪η, f x⟫_ℝ | η ∈ VariationalAnalysis.clarkeGradSubdiff V x}`. -/
def clarkeLieDeriv (f : H → H) (V : H → ℝ) (x : H) : Set ℝ :=
  (fun η ↦ inner ℝ η (f x)) '' VariationalAnalysis.clarkeGradSubdiff V x

/-- Definitional unfolding of `ODE.clarkeLieDeriv`. -/
@[simp]
theorem clarkeLieDeriv_def (f : H → H) (V : H → ℝ) (x : H) :
    clarkeLieDeriv f V x =
      (fun η ↦ inner ℝ η (f x)) '' VariationalAnalysis.clarkeGradSubdiff V x :=
  rfl

/-- Membership characterization for `ODE.clarkeLieDeriv`. -/
@[grind =]
theorem mem_clarkeLieDeriv_iff {f : H → H} {V : H → ℝ} {x : H} {r : ℝ} :
    r ∈ clarkeLieDeriv f V x ↔
      ∃ η ∈ VariationalAnalysis.clarkeGradSubdiff V x, inner ℝ η (f x) = r :=
  Iff.rfl

/-- If `V` is locally Lipschitz at `x` in a Hilbert space `H`, then `ODE.clarkeLieDeriv f V x`
is nonempty. -/
theorem nonempty_clarkeLieDeriv [CompleteSpace H] {f : H → H} {V : H → ℝ} {x : H}
    (hV : VariationalAnalysis.IsLocallyLipschitzAt V x) :
    (clarkeLieDeriv f V x).Nonempty :=
  hV.nonempty_clarkeGradSubdiff.image _

/-- In finite dimension, `ODE.clarkeLieDeriv f V x` is compact whenever `V` is locally Lipschitz
at `x`. -/
theorem isCompact_clarkeLieDeriv [FiniteDimensional ℝ H] {f : H → H} {V : H → ℝ} {x : H}
    (hV : VariationalAnalysis.IsLocallyLipschitzAt V x) :
    IsCompact (clarkeLieDeriv f V x) := by
  obtain ⟨_, hK⟩ := hV
  exact hK.isCompact_clarkeGradSubdiff.image (continuous_id.inner continuous_const)

/-- In finite dimension, `ODE.clarkeLieDeriv f V x` is bounded above whenever `V` is locally
Lipschitz at `x`. -/
theorem bddAbove_clarkeLieDeriv [FiniteDimensional ℝ H] {f : H → H} {V : H → ℝ} {x : H}
    (hV : VariationalAnalysis.IsLocallyLipschitzAt V x) :
    BddAbove (clarkeLieDeriv f V x) :=
  (isCompact_clarkeLieDeriv hV).bddAbove

/-- In finite dimension, `ODE.clarkeLieDeriv f V x` is bounded below whenever `V` is locally
Lipschitz at `x`. -/
theorem bddBelow_clarkeLieDeriv [FiniteDimensional ℝ H] {f : H → H} {V : H → ℝ} {x : H}
    (hV : VariationalAnalysis.IsLocallyLipschitzAt V x) :
    BddBelow (clarkeLieDeriv f V x) :=
  (isCompact_clarkeLieDeriv hV).bddBelow

/-- Negation symmetry for `ODE.clarkeLieDeriv`. -/
theorem clarkeLieDeriv_neg (f : H → H) (V : H → ℝ) (x : H) :
    clarkeLieDeriv f (-V) x = -clarkeLieDeriv f V x := by
  ext r
  simp only [mem_clarkeLieDeriv_iff, Set.mem_neg, VariationalAnalysis.clarkeGradSubdiff_neg]
  constructor
  · rintro ⟨η, hη, rfl⟩
    exact ⟨-η, hη, inner_neg_left η (f x)⟩
  · rintro ⟨η, hη, h⟩
    exact ⟨-η, by rwa [neg_neg], by rw [inner_neg_left, h, neg_neg]⟩

/-- At a point where `V` has strict Fréchet derivative `innerSL ℝ g`, `ODE.clarkeLieDeriv f V x`
reduces to the singleton `{inner ℝ g (f x)}`. -/
theorem clarkeLieDeriv_eq_singleton_of_hasStrictFDerivAt
    {f : H → H} {V : H → ℝ} {g x : H} (hV : HasStrictFDerivAt V (innerSL ℝ g) x) :
    clarkeLieDeriv f V x = {inner ℝ g (f x)} := by
  rw [clarkeLieDeriv_def, hV.clarkeGradSubdiff_eq_singleton, Set.image_singleton]

end BasicProperties

/-! ## 2. Equivalence of Filippov and Classical Autonomous Solutions for Continuous Fields -/

section ContinuousFilippovEquivalence

/-- For a continuous vector field `f : H → H` and an open-positive Borel measure `μ`, global
Filippov solutions from `0` coincide with global autonomous forward ODE solutions. -/
theorem isFilippovSolFrom_iff_isGlobalAutoODESol_of_continuous
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] (μ : Measure H) [μ.IsOpenPosMeasure]
    {f : H → H} (hf : Continuous f) {x : ℝ → H} :
    IsFilippovSolFrom μ f 0 x ↔ IsGlobalAutoODESol f x := by
  rw [isFilippovSolFrom_iff, isGlobalAutoODESol_iff]
  refine and_congr_right fun hx_cont ↦ ⟨fun hsol t ht ↦ ?_, fun hderiv T hT ↦ ?_⟩
  · let T : ℝ := t + 1
    have hT : 0 < T := by linarith
    obtain ⟨v, hv, hrep, hae⟩ := hsol T hT
    have hae_eq : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), v s = f (x s) := by
      filter_upwards [hae] with s hs
      rwa [filippovSet_of_continuousAt hf.continuousAt, Set.mem_singleton_iff] at hs
    let w : ℝ → H := fun s ↦ f (x (max s 0))
    have hw_cont : Continuous w :=
      hf.comp (hx_cont.comp_continuous (continuous_id.max continuous_const)
        fun _ ↦ le_max_right _ _)
    have hw_eq : ∀ s ≥ 0, w s = f (x s) := fun s hs ↦ by simp [w, max_eq_left hs]
    have hx_eq : ∀ s ∈ Set.Icc 0 T, x s = x 0 + ∫ u in (0 : ℝ)..s, w u := by
      intro s hs
      rw [hrep s hs]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_eq] with u hu hu_uIoc
      rw [Set.uIoc_of_le hs.1] at hu_uIoc
      rw [hw_eq u hu_uIoc.1.le, hu ⟨hu_uIoc.1.le, hu_uIoc.2.trans hs.2⟩]
    have hftc : HasDerivAt (fun s ↦ x 0 + ∫ u in (0 : ℝ)..s, w u) (w t) t := by
      convert (hasDerivAt_const t (x 0)).add (intervalIntegral.integral_hasDerivAt_right
        (hw_cont.intervalIntegrable 0 t) hw_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hw_cont.continuousAt) using 1
      simp
    have hwithin :
        HasDerivWithinAt (fun s ↦ x 0 + ∫ u in (0 : ℝ)..s, w u) (f (x t)) (Set.Ici 0) t :=
      hw_eq t ht ▸ hftc.hasDerivWithinAt
    have hmem_nhds : Set.Icc 0 T ∈ 𝓝[Set.Ici 0] t := by
      rw [← Set.Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
    exact hwithin.congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem_nhds hx_eq) (hx_eq t ⟨ht, by linarith⟩)
  · have hv_cont : ContinuousOn (fun s ↦ f (x s)) (Set.Icc 0 T) :=
      hf.comp_continuousOn (hx_cont.mono Set.Icc_subset_Ici_self)
    have hv_int : IntervalIntegrable (fun s ↦ f (x s)) volume 0 T :=
      (Set.uIcc_of_le hT.le ▸ hv_cont).intervalIntegrable
    refine ⟨fun s ↦ f (x s), hv_int, fun t ht ↦ ?_, Filter.Eventually.of_forall fun t ↦ ?_⟩
    · have hv_sub : IntervalIntegrable (fun s ↦ f (x s)) volume 0 t :=
        hv_int.mono_set (by
          rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hx_cont.mono Set.Icc_subset_Ici_self)
        (fun s hs ↦ (hderiv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) hv_sub
      rw [hftc, add_sub_cancel]
    · exact mem_filippovSet_of_continuousAt hf.continuousAt

end ContinuousFilippovEquivalence

/-! ## 3. General Lebourg-MVT Nonsmooth Chain Rule Without Clarke Regularity -/

section LebourgChainRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma mem_clarkeLieDeriv_of_hasDerivAt
    {f : H → H} {x : ℝ → H} {W : H → ℝ} {t dW : ℝ}
    (hx : HasDerivAt x (f (x t)) t) (hWx : HasDerivAt (W ∘ x) dW t)
    (hW : VariationalAnalysis.IsLocallyLipschitzAt W (x t)) :
    dW ∈ clarkeLieDeriv f W (x t) := by
  obtain ⟨K, hK0, U, hU, hlip⟩ := hW
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hW_ball : ∀ z ∈ Metric.ball (x t) r, VariationalAnalysis.IsLocallyLipschitzWithAt K W z :=
    fun z hz ↦ ⟨hK0, Metric.ball (x t) r, Metric.isOpen_ball.mem_nhds hz,
      fun y hy w hw ↦ hlip y (hball hy) w (hball hw)⟩
  by_cases hfx : f (x t) = 0
  · have hWx0 : HasDerivAt (W ∘ x) 0 t := by
      have hx_cont := hx.continuousAt
      rw [hasDerivAt_iff_isLittleO] at hx ⊢
      rw [Asymptotics.isLittleO_iff] at hx ⊢
      intro c hc
      have hK1 : 0 < K + 1 := by linarith
      have hx_ev : ∀ᶠ y in 𝓝 t, x y ∈ Metric.ball (x t) r :=
        hx_cont.tendsto.eventually (Metric.ball_mem_nhds (x t) hr)
      filter_upwards [hx (div_pos hc hK1), hx_ev] with y hy_norm hy_ball
      simp only [hfx, Function.comp_apply, smul_zero, sub_zero, Real.norm_eq_abs] at hy_norm ⊢
      have hle : |W (x y) - W (x t)| ≤ K * ‖x y - x t‖ :=
        hlip (x y) (hball hy_ball) (x t) (hball (Metric.mem_ball_self hr))
      calc |W (x y) - W (x t)|
          ≤ K * ‖x y - x t‖ := hle
        _ ≤ K * ((c / (K + 1)) * |y - t|) := mul_le_mul_of_nonneg_left hy_norm hK0
        _ = (K / (K + 1)) * (c * |y - t|) := by ring
        _ ≤ 1 * (c * |y - t|) :=
            mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) hK1.le)
              (mul_nonneg hc.le (abs_nonneg _))
        _ = c * |y - t| := one_mul _
    have hW_xt : VariationalAnalysis.IsLocallyLipschitzAt W (x t) :=
      ⟨K, hW_ball (x t) (Metric.mem_ball_self hr)⟩
    obtain ⟨η, hη⟩ := hW_xt.nonempty_clarkeGradSubdiff
    refine ⟨η, hη, ?_⟩
    dsimp only
    rw [hfx, inner_zero_right, hWx.unique hWx0]
  · let hseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hh_pos : ∀ n, 0 < hseq n := fun n ↦ by positivity
    have hh_tend : Tendsto hseq atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hh_nhdsGT : Tendsto hseq atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hh_tend, Eventually.of_forall hh_pos⟩
    have hslope_x : Tendsto (fun n ↦ (hseq n)⁻¹ • (x (t + hseq n) - x t)) atTop (𝓝 (f (x t))) :=
      hx.tendsto_slope_zero_right.comp hh_nhdsGT
    have hx_tend : Tendsto (fun n ↦ x (t + hseq n)) atTop (𝓝 (x t)) :=
      hx.continuousAt.tendsto.comp (by simpa using (tendsto_const_nhds (x := t)).add hh_tend)
    have hev_ne : ∀ᶠ n in atTop, x t ≠ x (t + hseq n) := by
      filter_upwards [hslope_x.eventually_ne hfx] with n hn heq
      apply hn
      rw [← heq, sub_self, smul_zero]
    have hev_ball : ∀ᶠ n in atTop, x (t + hseq n) ∈ Metric.ball (x t) r :=
      hx_tend.eventually (Metric.ball_mem_nhds (x t) hr)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_ne.and hev_ball)
    let s : ℕ → ℝ := fun k ↦ hseq (k + N)
    let u : ℕ → H := fun k ↦ x (t + s k)
    have hs_pos : ∀ k, 0 < s k := fun k ↦ hh_pos (k + N)
    have hs_nhdsGT : Tendsto s atTop (𝓝[>] (0 : ℝ)) :=
      hh_nhdsGT.comp (tendsto_add_atTop_nat N)
    have hu_tend : Tendsto u atTop (𝓝 (x t)) := hx_tend.comp (tendsto_add_atTop_nat N)
    have hslope_u : Tendsto (fun k ↦ (s k)⁻¹ • (u k - x t)) atTop (𝓝 (f (x t))) :=
      hslope_x.comp (tendsto_add_atTop_nat N)
    have hlebourg : ∀ k : ℕ, ∃ z ∈ openSegment ℝ (x t) (u k),
        ∃ η ∈ VariationalAnalysis.clarkeGradSubdiff W z, W (u k) - W (x t) = ⟪η, u k - x t⟫_ℝ :=
      fun k ↦ VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq
        (hN (k + N) (Nat.le_add_left N k)).1 fun z hz ↦
          ⟨K, hW_ball z ((convex_ball (x t) r).segment_subset (Metric.mem_ball_self hr)
            (hN (k + N) (Nat.le_add_left N k)).2 hz)⟩
    choose z hz_seg η hη_mem hη_eq using hlebourg
    have hη_bdd : ∀ k : ℕ, η k ∈ Metric.closedBall (0 : H) K := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz_ball : z k ∈ Metric.ball (x t) r :=
        (convex_ball (x t) r).openSegment_subset (Metric.mem_ball_self hr)
          (hN (k + N) (Nat.le_add_left N k)).2 (hz_seg k)
      exact (hW_ball (z k) hz_ball).norm_le_of_mem_clarkeGradSubdiff (hη_mem k)
    obtain ⟨η₀, _, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_closedBall (0 : H) K).isSeqCompact hη_bdd
    have hz_tend : Tendsto z atTop (𝓝 (x t)) := by
      rw [Metric.tendsto_atTop] at hu_tend ⊢
      intro ε hε
      obtain ⟨M, hM⟩ := hu_tend ε hε
      refine ⟨M, fun k hk ↦ ?_⟩
      have hz_mem := hz_seg k
      rw [openSegment_eq_image'] at hz_mem
      obtain ⟨θ, ⟨hθ0, hθ1⟩, hcomb⟩ := hz_mem
      rw [← hcomb, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ0.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ1.le).trans_lt
        (by simpa [dist_eq_norm] using hM k hk)
    have hη₀_mem : η₀ ∈ VariationalAnalysis.clarkeGradSubdiff W (x t) :=
      VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto
        ⟨K, hW_ball (x t) (Metric.mem_ball_self hr)⟩
        (hz_tend.comp hφ_mono.tendsto_atTop) hφ_tend
        (Eventually.of_forall fun k ↦ hη_mem (φ k))
    have hWx_slope :
        Tendsto (fun h : ℝ ↦ (W (x (t + h)) - W (x t)) / h) (𝓝[>] (0 : ℝ)) (𝓝 dW) :=
      hWx.tendsto_slope_zero_right.congr fun h ↦ by
        simp only [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
    have hslope_W : Tendsto (fun k ↦ (W (u (φ k)) - W (x t)) / s (φ k)) atTop (𝓝 dW) :=
      hWx_slope.comp (hs_nhdsGT.comp hφ_mono.tendsto_atTop)
    have hslope_inner :
        Tendsto (fun k ↦ (W (u (φ k)) - W (x t)) / s (φ k)) atTop (𝓝 ⟪η₀, f (x t)⟫_ℝ) := by
      have heq : (fun k ↦ (W (u (φ k)) - W (x t)) / s (φ k)) =
          fun k ↦ ⟪η (φ k), (s (φ k))⁻¹ • (u (φ k) - x t)⟫_ℝ := by
        ext k
        rw [hη_eq (φ k), inner_smul_right, div_eq_inv_mul]
      rw [heq]
      exact hφ_tend.inner (hslope_u.comp hφ_mono.tendsto_atTop)
    exact ⟨η₀, hη₀_mem, tendsto_nhds_unique hslope_inner hslope_W⟩

private lemma isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn
    {f : H → H} (hf : Continuous f) {x : ℝ → H} (hx : IsGlobalAutoODESol f x)
    {W : H → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hW_on : LocallyLipschitzOn (x '' Set.Icc 0 T) W) :
    IsAbsolutelyContinuousOn (W ∘ x) 0 T := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := hx.continuousOn.mono Set.Icc_subset_Ici_self
  have hfx_cont : ContinuousOn (fun t ↦ ‖f (x t)‖) (Set.Icc 0 T) :=
    (hf.comp_continuousOn hx_cont).norm
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩ hfx_cont
  let M : ℝ≥0 := ⟨‖f (x t₀)‖, norm_nonneg _⟩
  have hx_lip : LipschitzOnWith M x (Set.Icc 0 T) := by
    have hdist : ∀ u v : ℝ, u ∈ Set.Icc 0 T → v ∈ Set.Icc 0 T → u ≤ v →
        dist (x u) (x v) ≤ (M : ℝ) * dist u v := by
      intro u v hu hv huv
      have hint : IntervalIntegrable (fun s ↦ f (x s)) volume u v :=
        (Set.uIcc_of_le huv ▸
          (hf.comp_continuousOn (hx_cont.mono (Set.Icc_subset_Icc hu.1 hv.2)))).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
        (hx_cont.mono (Set.Icc_subset_Icc hu.1 hv.2))
        (fun s hs ↦ hx.hasDerivAt_of_pos (hu.1.trans_lt hs.1)) hint
      rw [dist_comm, dist_eq_norm, ← hftc, Real.dist_eq, abs_sub_comm]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [Set.uIoc_of_le huv] at hs
      exact ht₀ ⟨hu.1.trans hs.1.le, hs.2.trans hv.2⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    rcases le_total a b with hab | hba
    · exact hdist a b ha hb hab
    · rw [dist_comm (x a) (x b), dist_comm a b]
      exact hdist b a hb ha hba
  obtain ⟨Kw, hKw⟩ :=
    hW_on.exists_lipschitzOnWith_of_compact (isCompact_Icc.image_of_continuousOn hx_cont)
  obtain ⟨v, hv, hrep, _⟩ :=
    lipschitzOnWith_isAbsolutelyContinuousOn hT
      (hKw.comp hx_lip (Set.mapsTo_image x (Set.Icc 0 T)))
  exact ⟨v, hv, hrep⟩

private lemma isAbsolutelyContinuousOn_comp_of_isGlobalAutoODESol
    {f : H → H} (hf : Continuous f) {x : ℝ → H} (hx : IsGlobalAutoODESol f x)
    {W : H → ℝ} (hW : ∀ y : H, VariationalAnalysis.IsLocallyLipschitzAt W y)
    {T : ℝ} (hT : 0 ≤ T) :
    IsAbsolutelyContinuousOn (W ∘ x) 0 T := by
  have hW_loc : LocallyLipschitz W :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mpr hW
  have hW_on : LocallyLipschitzOn (x '' Set.Icc 0 T) W := fun z _ ↦
    let ⟨K, U, hU, hlip⟩ := hW_loc z
    ⟨K, U, nhdsWithin_le_nhds hU, hlip⟩
  exact isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hf hx hT hW_on

/-- **General Lebourg-MVT ODE nonsmooth chain rule**: for a continuous vector field `f : H → H`,
an autonomous global solution `x`, and an everywhere locally Lipschitz function `W : H → ℝ` (without
assuming Clarke regularity), `W ∘ x` is absolutely continuous on `[0, T]` for every `T > 0` and
almost everywhere on `[0, ∞)` satisfies `(W ∘ x)'(t) ∈ ODE.clarkeLieDeriv f W (x t)`. -/
theorem ae_hasDerivAt_mem_clarkeLieDeriv_of_locallyLipschitz
    {f : H → H} (hf : Continuous f) {x : ℝ → H} (hx : IsGlobalAutoODESol f x)
    {W : H → ℝ} (hW : ∀ y : H, VariationalAnalysis.IsLocallyLipschitzAt W y) :
    (∀ T > 0, IsAbsolutelyContinuousOn (W ∘ x) 0 T) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici 0)),
        ∃ dW : ℝ, HasDerivAt (W ∘ x) dW t ∧ dW ∈ clarkeLieDeriv f W (x t) := by
  have hAC : ∀ T > 0, IsAbsolutelyContinuousOn (W ∘ x) 0 T :=
    fun T hT ↦ isAbsolutelyContinuousOn_comp_of_isGlobalAutoODESol hf hx hW hT.le
  refine ⟨hAC, ?_⟩
  have hunion : Set.Ici (0 : ℝ) = ⋃ n : ℕ, Set.Icc (0 : ℝ) ((n : ℝ) + 1) := by
    ext t
    simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Icc]
    refine ⟨fun ht ↦ ?_, fun ⟨n, ht, _⟩ ↦ ht⟩
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, ht, by linarith⟩
  rw [hunion, ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc)]
  have hae_n : ∀ n : ℕ, ∀ᵐ t ∂volume,
      t ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1) →
        ∃ dW : ℝ, HasDerivAt (W ∘ x) dW t ∧ dW ∈ clarkeLieDeriv f W (x t) := by
    intro n
    have hTn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨v, hv, hrep⟩ := hAC ((n : ℝ) + 1) hTn
    have hae_d := (ae_restrict_iff' measurableSet_Icc).mp
      (IsAbsolutelyContinuousOn.ae_hasDerivAt hTn.le hv hrep)
    have hae_ne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [hae_d, hae_ne0] with t hdt ht0 htmem
    have ht_pos : 0 < t := lt_of_le_of_ne htmem.1 (Ne.symm ht0)
    exact ⟨v t, hdt htmem, mem_clarkeLieDeriv_of_hasDerivAt (hx.hasDerivAt_of_pos ht_pos)
      (hdt htmem) (hW (x t))⟩
  filter_upwards [ae_all_iff.mpr hae_n] with t ht_all ht_mem
  rw [Set.mem_iUnion] at ht_mem
  obtain ⟨n, hn⟩ := ht_mem
  exact ht_all n hn

/-- **Localized Lebourg-MVT ODE chain rule on an open set**: if `U : Set H` is open,
`W : H → ℝ` is locally Lipschitz on `U`, and a global forward solution `x` of `dot x = f(x)`
(`f` continuous) satisfies `x t ∈ U` for all `t ∈ Set.Icc a b` (`0 ≤ a < b`), then
`s ↦ W (x (a + s))` is absolutely continuous on `[0, b - a]` and for almost every
`t ∈ Set.Icc a b` the derivative `(W ∘ x)'(t)` exists and belongs to
`clarkeLieDeriv f W (x t)`. -/
theorem ae_hasDerivAt_mem_clarkeLieDeriv_of_locallyLipschitzOn_Icc
    {f : H → H} (hf : Continuous f) {x : ℝ → H} (hx : IsGlobalAutoODESol f x)
    {U : Set H} (hU : IsOpen U) {W : H → ℝ} (hW : LocallyLipschitzOn U W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hxU : ∀ t ∈ Set.Icc a b, x t ∈ U) :
    IsAbsolutelyContinuousOn (fun s ↦ W (x (a + s))) 0 (b - a) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc a b)),
        ∃ dW : ℝ, HasDerivAt (W ∘ x) dW t ∧ dW ∈ clarkeLieDeriv f W (x t) := by
  let y : ℝ → H := fun s ↦ x (a + s)
  have heq_y : (fun s ↦ x (s + a)) = y := funext fun s ↦ by rw [add_comm]
  have hy : IsGlobalAutoODESol f y := heq_y ▸ hx.shift ha
  have hy_sub : y '' Set.Icc 0 (b - a) ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    exact hxU (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hAC : IsAbsolutelyContinuousOn (W ∘ y) 0 (b - a) :=
    isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hf hy hba (hW.mono hy_sub)
  refine ⟨hAC, ?_⟩
  obtain ⟨v, hv, hrep⟩ := hAC
  have hae_y : ∀ᵐ s ∂volume, s ∈ Set.Icc 0 (b - a) → HasDerivAt (W ∘ y) (v s) s :=
    (ae_restrict_iff' measurableSet_Icc).mp
      (IsAbsolutelyContinuousOn.ae_hasDerivAt hba hv hrep)
  have hae_shift : ∀ᵐ t ∂volume,
      t - a ∈ Set.Icc 0 (b - a) → HasDerivAt (W ∘ y) (v (t - a)) (t - a) :=
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hae_y
  have hae_ne : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hae_shift, hae_ne] with t hdt hta htmem
  have hd : HasDerivAt (W ∘ y) (v (t - a)) (t - a) :=
    hdt ⟨sub_nonneg.mpr htmem.1, sub_le_sub_right htmem.2 a⟩
  have hWx : HasDerivAt (W ∘ x) (v (t - a)) t := by
    have hcomp := hd.comp t ((hasDerivAt_id' t).sub_const a)
    rw [mul_one] at hcomp
    have heq : (W ∘ y) ∘ (fun r ↦ r - a) = W ∘ x :=
      funext fun r ↦ congrArg W (congrArg x (add_sub_cancel a r))
    rwa [heq] at hcomp
  have ht_pos : 0 < t := ha.trans_lt (lt_of_le_of_ne htmem.1 (Ne.symm hta))
  obtain ⟨K, s, hs_nhds, hlip⟩ := hW (hxU t htmem)
  have hs_nhds' : s ∈ 𝓝 (x t) := by
    rwa [hU.nhdsWithin_eq (hxU t htmem)] at hs_nhds
  have hW_xt : VariationalAnalysis.IsLocallyLipschitzAt W (x t) :=
    ⟨K, K.coe_nonneg, s, hs_nhds', fun z hz w hw ↦ by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hlip.dist_le_mul z hz w hw⟩
  exact ⟨v (t - a), hWx, mem_clarkeLieDeriv_of_hasDerivAt (hx.hasDerivAt_of_pos ht_pos)
    hWx hW_xt⟩

end LebourgChainRule

/-! ## 4. First- and Second-Order Clarke-Regular Chain Rules Along Filippov Solutions -/

section ClarkeRegularChainRules

private lemma tendsto_right_slope_comp_of_isClarkeRegularAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ξ : H → ℝ} {γ : ℝ → H} {t : ℝ} {v : H}
    (hΞ_lip : VariationalAnalysis.IsLocallyLipschitzAt Ξ (γ t))
    (hΞ_reg : VariationalAnalysis.IsClarkeRegularAt Ξ (γ t))
    (hγ : Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t + h) - γ t)) (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    Tendsto (fun h : ℝ ↦ (Ξ (γ (t + h)) - Ξ (γ t)) / h) (𝓝[>] (0 : ℝ))
      (𝓝 (VariationalAnalysis.clarkeDirDeriv Ξ (γ t) v).toReal) := by
  have ⟨K, _, U, hU, hlip⟩ := hΞ_lip
  have hγ_cont : Tendsto (fun h : ℝ ↦ γ (t + h)) (𝓝[>] (0 : ℝ)) (𝓝 (γ t)) := by
    have hadd : Tendsto (fun h : ℝ ↦ γ t + h • (h⁻¹ • (γ (t + h) - γ t)))
        (𝓝[>] (0 : ℝ)) (𝓝 (γ t + (0 : ℝ) • v)) :=
      tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).smul hγ)
    rw [zero_smul, add_zero] at hadd
    refine hadd.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ?_)
    rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul, add_sub_cancel]
  have hv_cont : Tendsto (fun h : ℝ ↦ γ t + h • v) (𝓝[>] (0 : ℝ)) (𝓝 (γ t)) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).trans (by simp)
  have hslope_sub : Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t + h) - γ t) - v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hγ.sub (tendsto_const_nhds (x := v))
  have hbound : Tendsto (fun h : ℝ ↦ K * ‖h⁻¹ • (γ (t + h) - γ t) - v‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hslope_sub.norm.const_mul K
  have hdiff : Tendsto (fun h : ℝ ↦
      (Ξ (γ (t + h)) - Ξ (γ t)) / h - (Ξ (γ t + h • v) - Ξ (γ t)) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound)
    filter_upwards [hγ_cont.eventually hU, hv_cont.eventually hU,
      self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with h hγU hvU (hh : 0 < h)
    rw [Real.norm_eq_abs,
      show (Ξ (γ (t + h)) - Ξ (γ t)) / h - (Ξ (γ t + h • v) - Ξ (γ t)) / h =
        (Ξ (γ (t + h)) - Ξ (γ t + h • v)) / h by ring,
      abs_div, abs_of_pos hh, div_le_iff₀ hh]
    calc |Ξ (γ (t + h)) - Ξ (γ t + h • v)|
        ≤ K * ‖γ (t + h) - (γ t + h • v)‖ := hlip _ hγU _ hvU
      _ = K * (h * ‖h⁻¹ • (γ (t + h) - γ t) - v‖) := by
          congr 1
          have heq : γ (t + h) - (γ t + h • v) = h • (h⁻¹ • (γ (t + h) - γ t) - v) := by
            rw [smul_sub, smul_inv_smul₀ hh.ne']; abel
          rw [heq, norm_smul, Real.norm_of_nonneg hh.le]
      _ = K * ‖h⁻¹ • (γ (t + h) - γ t) - v‖ * h := by ring
  simpa using hdiff.add
    ((VariationalAnalysis.isClarkeRegularAt_iff_hasRightDirDerivAt hΞ_lip).mp hΞ_reg v)

private lemma hasDerivAt_of_tendsto_right_and_left_slope
    {g : ℝ → ℝ} {L t : ℝ}
    (hR : Tendsto (fun h : ℝ ↦ (g (t + h) - g t) / h) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hL : Tendsto (fun h : ℝ ↦ (g (t - h) - g t) / (-h)) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    HasDerivAt g L t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcompl : ({t}ᶜ : Set ℝ) = Set.Iio t ∪ Set.Ioi t := by
    ext u; exact ne_iff_lt_or_gt
  rw [hcompl, nhdsWithin_union]
  refine Tendsto.sup ?_ ?_
  · have hmap : Tendsto (fun u : ℝ ↦ t - u) (𝓝[<] t) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun u (hu : u < t) ↦ sub_pos.mpr hu⟩
      have htend : Tendsto (fun u : ℝ ↦ t - u) (𝓝 t) (𝓝 (t - t)) :=
        continuousAt_const.sub continuousAt_id
      rw [sub_self] at htend
      exact htend.mono_left nhdsWithin_le_nhds
    refine (hL.comp hmap).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun u (_ : u < t) ↦ ?_)
    dsimp only [Function.comp_def]
    rw [slope_def_field, sub_sub_cancel]
    ring
  · have hmap : Tendsto (fun u : ℝ ↦ u - t) (𝓝[>] t) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun u (hu : t < u) ↦ sub_pos.mpr hu⟩
      have htend : Tendsto (fun u : ℝ ↦ u - t) (𝓝 t) (𝓝 (t - t)) :=
        continuousAt_id.sub continuousAt_const
      rw [sub_self] at htend
      exact htend.mono_left nhdsWithin_le_nhds
    refine (hR.comp hmap).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun u (_ : t < u) ↦ ?_)
    dsimp only [Function.comp_def]
    rw [slope_def_field, add_sub_cancel]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma mem_clarkeLieDeriv_and_eq_sSup_of_isClarkeRegularAt
    {f : H → H} {x : ℝ → H} {Ξ : H → ℝ} {t r : ℝ}
    (hx : HasDerivAt x (f (x t)) t) (hΞx : HasDerivAt (Ξ ∘ x) r t)
    (hΞ_lip : VariationalAnalysis.IsLocallyLipschitzAt Ξ (x t))
    (hΞ_reg : VariationalAnalysis.IsClarkeRegularAt Ξ (x t)) :
    r ∈ clarkeLieDeriv f Ξ (x t) ∧ r = sSup (clarkeLieDeriv f Ξ (x t)) := by
  have hslope_r : Tendsto (fun h : ℝ ↦ (Ξ (x (t + h)) - Ξ (x t)) / h) (𝓝[>] (0 : ℝ)) (𝓝 r) :=
    hΞx.tendsto_slope_zero_right.congr fun h ↦ by
      simp only [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
  have hr_eq : r = (VariationalAnalysis.clarkeDirDeriv Ξ (x t) (f (x t))).toReal :=
    tendsto_nhds_unique hslope_r
      (tendsto_right_slope_comp_of_isClarkeRegularAt hΞ_lip hΞ_reg hx.tendsto_slope_zero_right)
  obtain ⟨K, hK⟩ := hΞ_lip
  obtain ⟨g, hg, hinner⟩ := hK.exists_mem_clarkeGradSubdiff_inner_eq (f (x t))
  have hg_eq : inner ℝ g (f (x t)) = r := by
    rw [hr_eq, ← hinner, EReal.toReal_coe]
  refine ⟨⟨g, hg, hg_eq⟩, ?_⟩
  rw [hr_eq, hK.clarkeDirDeriv_eq_sSup_inner (f (x t)), clarkeLieDeriv_def]

private lemma toReal_clarkeDirDeriv_eq_of_clarkeLieDeriv_singleton
    {f : H → H} {V W : H → ℝ} (hVW : ∀ y, clarkeLieDeriv f V y = {W y})
    (hV_lip : ∀ y, VariationalAnalysis.IsLocallyLipschitzAt V y) (y : H) :
    (VariationalAnalysis.clarkeDirDeriv V y (f y)).toReal = W y ∧
      (VariationalAnalysis.clarkeDirDeriv V y (-f y)).toReal = -W y := by
  obtain ⟨K, hK⟩ := hV_lip y
  have hpos : (VariationalAnalysis.clarkeDirDeriv V y (f y)).toReal = W y := by
    rw [hK.clarkeDirDeriv_eq_sSup_inner (f y), ← clarkeLieDeriv_def, hVW y, csSup_singleton]
  have hneg : (VariationalAnalysis.clarkeDirDeriv V y (-f y)).toReal = -W y := by
    rw [hK.clarkeDirDeriv_eq_sSup_inner (-f y)]
    have himg : (fun g : H ↦ ⟪g, -f y⟫_ℝ) '' VariationalAnalysis.clarkeGradSubdiff V y =
      {-W y} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff, inner_neg_right]
      constructor
      · rintro ⟨g, hg, rfl⟩
        have hmem : inner ℝ g (f y) ∈ clarkeLieDeriv f V y := ⟨g, hg, rfl⟩
        rw [hVW y, Set.mem_singleton_iff] at hmem
        rw [hmem]
      · rintro rfl
        have hmem : W y ∈ clarkeLieDeriv f V y := by rw [hVW y]; exact Set.mem_singleton _
        obtain ⟨g, hg, hgy⟩ := hmem
        dsimp only at hgy
        exact ⟨g, hg, by rw [hgy]⟩
    rw [himg, csSup_singleton]
  exact ⟨hpos, hneg⟩

/-- **First-order Clarke-regular Filippov chain rule**: for a continuous vector field `f : H → H`,
an open-positive Borel measure `μ`, a global Filippov solution `x` from `0`, and a locally Lipschitz
Clarke-regular function `V : H → ℝ`, `V ∘ x` is locally absolutely continuous on every `[0, T]`
(`T > 0`) and almost everywhere on `[0, ∞)` satisfies `(V ∘ x)'(t) ∈ ODE.clarkeLieDeriv f V (x t)`
and `(V ∘ x)'(t) ≤ sSup (ODE.clarkeLieDeriv f V (x t))`. -/
theorem ae_hasDerivAt_mem_clarkeLieDeriv_of_isFilippovSol
    [MeasurableSpace H] {μ : Measure H} [μ.IsOpenPosMeasure]
    {f : H → H} (hf : Continuous f) {x : ℝ → H} (hx : IsFilippovSolFrom μ f 0 x)
    {V : H → ℝ} (hV_lip : ∀ y : H, VariationalAnalysis.IsLocallyLipschitzAt V y)
    (hV_reg : ∀ y : H, VariationalAnalysis.IsClarkeRegularAt V y) :
    (∀ T > 0, IsAbsolutelyContinuousOn (V ∘ x) 0 T) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici 0)),
        ∃ dV : ℝ, HasDerivAt (V ∘ x) dV t ∧ dV ∈ clarkeLieDeriv f V (x t) ∧
          dV ≤ sSup (clarkeLieDeriv f V (x t)) := by
  have hx_ode : IsGlobalAutoODESol f x :=
    (isFilippovSolFrom_iff_isGlobalAutoODESol_of_continuous μ hf).mp hx
  obtain ⟨hAC, hae⟩ := ae_hasDerivAt_mem_clarkeLieDeriv_of_locallyLipschitz hf hx_ode hV_lip
  refine ⟨hAC, ?_⟩
  have hae_ne0 : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici 0)), t ≠ (0 : ℝ) :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [hae, hae_ne0, ae_restrict_mem measurableSet_Ici] with t ⟨dV, hdV, _⟩ ht0 ht_mem
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem (Ne.symm ht0)
  obtain ⟨hmem, hsup⟩ := mem_clarkeLieDeriv_and_eq_sSup_of_isClarkeRegularAt
    (hx_ode.hasDerivAt_of_pos ht_pos) hdV (hV_lip (x t)) (hV_reg (x t))
  exact ⟨dV, hdV, hmem, hsup.le⟩

/-- **Second-order Clarke-regular Filippov chain rule**: under the hypotheses of
`ODE.ae_hasDerivAt_mem_clarkeLieDeriv_of_isFilippovSol`, if `W : H → ℝ` is also locally Lipschitz
and Clarke regular and `ODE.clarkeLieDeriv f V y = {W y}` everywhere, then `V ∘ x` has derivative
`W (x t)` within `[0, ∞)` at every `t ≥ 0` and two-sided derivative `W (x t)` at every `t > 0`,
and almost everywhere on `[0, ∞)` the second derivative exists, equals `(W ∘ x)'(t)`, belongs to
`ODE.clarkeLieDeriv f W (x t)`, and bounds `sInf (ODE.clarkeLieDeriv f W (x t))` from above. -/
theorem ae_secondDeriv_mem_clarkeLieDeriv_of_isFilippovSol
    [MeasurableSpace H] {μ : Measure H} [μ.IsOpenPosMeasure]
    {f : H → H} (hf : Continuous f) {x : ℝ → H} (hx : IsFilippovSolFrom μ f 0 x)
    {V W : H → ℝ} (hV_lip : ∀ y, VariationalAnalysis.IsLocallyLipschitzAt V y)
    (hV_reg : ∀ y, VariationalAnalysis.IsClarkeRegularAt V y)
    (hW_lip : ∀ y, VariationalAnalysis.IsLocallyLipschitzAt W y)
    (hW_reg : ∀ y, VariationalAnalysis.IsClarkeRegularAt W y)
    (hVW : ∀ y, clarkeLieDeriv f V y = {W y}) :
    (∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (W (x t)) (Set.Ici 0) t) ∧
      (∀ t > 0, HasDerivAt (V ∘ x) (W (x t)) t) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici 0)),
        ∃ d2V : ℝ, HasDerivAt (fun s ↦ W (x s)) d2V t ∧ HasDerivAt (deriv (V ∘ x)) d2V t ∧
          d2V ∈ clarkeLieDeriv f W (x t) ∧ sInf (clarkeLieDeriv f W (x t)) ≤ d2V := by
  have hx_ode : IsGlobalAutoODESol f x :=
    (isFilippovSolFrom_iff_isGlobalAutoODESol_of_continuous μ hf).mp hx
  have hR_slope : ∀ t ≥ 0,
      Tendsto (fun h : ℝ ↦ (V (x (t + h)) - V (x t)) / h) (𝓝[>] (0 : ℝ)) (𝓝 (W (x t))) := by
    intro t ht
    have hdir := (toReal_clarkeDirDeriv_eq_of_clarkeLieDeriv_singleton hVW hV_lip (x t)).1
    have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hx_ode.hasDerivWithinAt_Ici ht)
    have hIci_t : (Set.Ici t \ {t}) = Set.Ioi t := by
      ext u; exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
    rw [hIci_t] at hd
    have hmap : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝[>] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin
        fun h (hh : 0 < h) ↦ lt_add_of_pos_right t hh⟩
      have htend : Tendsto (fun h : ℝ ↦ t + h) (𝓝 (0 : ℝ)) (𝓝 (t + 0)) :=
        continuousAt_const.add continuousAt_id
      rw [add_zero] at htend
      exact htend.mono_left nhdsWithin_le_nhds
    have hx' : Tendsto (fun h : ℝ ↦ h⁻¹ • (x (t + h) - x t)) (𝓝[>] (0 : ℝ)) (𝓝 (f (x t))) :=
      (hd.comp hmap).congr fun h ↦ by simp [slope_def_module, add_sub_cancel_left]
    have hres := tendsto_right_slope_comp_of_isClarkeRegularAt (hV_lip (x t)) (hV_reg (x t)) hx'
    rwa [hdir] at hres
  have hderiv_pos : ∀ t > 0, HasDerivAt (V ∘ x) (W (x t)) t := by
    intro t ht
    have hdir_neg := (toReal_clarkeDirDeriv_eq_of_clarkeLieDeriv_singleton hVW hV_lip (x t)).2
    let γ_rev : ℝ → H := fun s ↦ x (2 * t - s)
    have h2t : 2 * t - t = t := by ring
    have hγ_rev_t : γ_rev t = x t := by dsimp [γ_rev]; rw [h2t]
    have hγ_rev_deriv : HasDerivAt γ_rev (-f (x t)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 2 * t - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (2 * t)
      have hcomp := (h2t ▸ hx_ode.hasDerivAt_of_pos ht).scomp t hsub
      rw [neg_one_smul, h2t] at hcomp
      exact hcomp
    have hL_raw := tendsto_right_slope_comp_of_isClarkeRegularAt (γ := γ_rev)
      (hγ_rev_t.symm ▸ hV_lip (x t)) (hγ_rev_t.symm ▸ hV_reg (x t))
      hγ_rev_deriv.tendsto_slope_zero_right
    rw [hγ_rev_t, hdir_neg] at hL_raw
    have hL_neg := hL_raw.neg
    rw [neg_neg] at hL_neg
    have hL_slope :
        Tendsto (fun h : ℝ ↦ (V (x (t - h)) - V (x t)) / (-h)) (𝓝[>] (0 : ℝ)) (𝓝 (W (x t))) := by
      refine hL_neg.congr fun h ↦ ?_
      have heq : 2 * t - (t + h) = t - h := by ring
      dsimp [γ_rev]
      rw [heq, div_neg]
    exact hasDerivAt_of_tendsto_right_and_left_slope (hR_slope t ht.le) hL_slope
  have hderiv_within : ∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (W (x t)) (Set.Ici 0) t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [hasDerivWithinAt_iff_tendsto_slope]
      have hIci_diff : (Set.Ici (0 : ℝ) \ {(0 : ℝ)}) = Set.Ioi (0 : ℝ) := by
        ext u; exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
      rw [hIci_diff]
      refine (hR_slope 0 le_rfl).congr' (Filter.eventually_of_mem self_mem_nhdsWithin
        fun u (_ : 0 < u) ↦ ?_)
      simp [slope, vsub_eq_sub, div_eq_inv_mul]
    · exact (hderiv_pos t ht_pos).hasDerivWithinAt
  refine ⟨hderiv_within, hderiv_pos, ?_⟩
  obtain ⟨_, hae_W⟩ := ae_hasDerivAt_mem_clarkeLieDeriv_of_isFilippovSol hf hx hW_lip hW_reg
  have hae_ne0 : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici 0)), t ≠ (0 : ℝ) :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [hae_W, hae_ne0, ae_restrict_mem measurableSet_Ici] with
    t ⟨d2V, hd2V, hmem, _⟩ ht0 ht_mem
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem (Ne.symm ht0)
  have hcongr : deriv (V ∘ x) =ᶠ[𝓝 t] fun s ↦ W (x s) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht_pos) fun s (hs : 0 < s) ↦
      (hderiv_pos s hs).deriv
  exact ⟨d2V, hd2V, hd2V.congr_of_eventuallyEq hcongr, hmem,
    csInf_le (bddBelow_clarkeLieDeriv (hW_lip (x t))) hmem⟩

end ClarkeRegularChainRules

/-! ## 5. Concrete Witnesses and Clarke Regularity Sharpness -/

section Witnesses

/-- Evaluation of `ODE.clarkeLieDeriv` for `V(x) = |x|` at `x = 0` along `f₁(x) = -x` (yielding
`{0}`) and along `f₂(x) = 1` (yielding `[-1, 1]`). -/
theorem clarkeLieDeriv_abs_zero_witness :
    clarkeLieDeriv (fun x : ℝ ↦ -x) (fun x : ℝ ↦ |x|) 0 = {0} ∧
      clarkeLieDeriv (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ |x|) 0 = Set.Icc (-1) 1 := by
  have hsub : VariationalAnalysis.clarkeGradSubdiff (fun x : ℝ ↦ |x|) 0 = Set.Icc (-1 : ℝ) 1 := by
    have heq : (fun x : ℝ ↦ |x|) = -(fun x : ℝ ↦ -|x|) := by ext x; simp
    rw [heq, VariationalAnalysis.clarkeGradSubdiff_neg]
    ext η
    rw [Set.mem_neg, VariationalAnalysis.mem_clarkeGradSubdiff_iff,
      VariationalAnalysis.clarkeSubdiff_neg_abs_zero, Set.mem_ofPred_eq]
    simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · ext r
    rw [mem_clarkeLieDeriv_iff, hsub, Set.mem_singleton_iff]
    simp only [neg_zero, inner_zero_right, Set.mem_Icc]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨by norm_num, by norm_num⟩, h.symm⟩⟩
  · ext r
    rw [mem_clarkeLieDeriv_iff, hsub]
    simp only [RCLike.inner_apply, conj_trivial, one_mul, exists_eq_right]

/-- Sharpness witness: `x ↦ -|x|` is everywhere locally Lipschitz on `ℝ`, yet fails Clarke
regularity at `0`. -/
theorem not_isClarkeRegular_neg_abs_sharpness :
    (∀ y : ℝ, VariationalAnalysis.IsLocallyLipschitzAt (fun x : ℝ ↦ -|x|) y) ∧
      ¬ ∀ y : ℝ, VariationalAnalysis.IsClarkeRegularAt (fun x : ℝ ↦ -|x|) y := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · simpa [Real.norm_eq_abs] using
      (VariationalAnalysis.isLocallyLipschitzWithAt_norm y).neg.isLocallyLipschitzAt
  · intro hreg
    exact VariationalAnalysis.not_isClarkeRegularAt_neg_abs_zero.2.2 (hreg 0)

end Witnesses

end ODE
