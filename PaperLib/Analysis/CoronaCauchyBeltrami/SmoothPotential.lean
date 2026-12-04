module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CarlesonContour
public import PaperLib.Analysis.CoronaCauchyBeltrami.DiscreteHarmonic
public import PaperLib.Analysis.CoronaCauchyBeltrami.DiskEnergy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Subharmonic Log-Truncation and Finite-Difference Taylor Bounds

Given a finite Blaschke product `B₁`, this module builds:

1. **Smooth convex log-truncation** `logTrunc δ` and smooth subharmonic potential
   `truncLogPotential δ u₁ A₁`: equals `Real.log ‖B₁ z‖` where `‖B₁ z‖ ≥ δ / 2`, constant where
   `‖B₁ z‖ ≤ δ / 4`, vanishes on `∂𝔻`, is `C^∞` on `ball 0 R₁` (`R₁ > 1`), and has
   `planarLaplacian ≥ 0` everywhere (and `= 0` where `‖B₁‖ > δ / 2`).
2. **Finite-difference Taylor bounds** on compacts of open sets (`exists_discLap_error_on_compact`,
   `exists_fwd_diff_error_on_compact`) for arbitrary `C^∞` real functions on `ℂ`, plus the exact
   discrete Laplacian of `‖dyadicCenter k p‖²`.
-/

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal Real

namespace Complex

/-! ### Section 1: Smooth Convex Log-Truncation and Subharmonic Potential `u₀` -/

/-- Smooth convex nondecreasing truncation of `t ↦ t` transitioning on
`[Real.log (δ / 4), Real.log (δ / 2)]`. -/
@[expose] public def logTrunc (δ : ℝ) (t : ℝ) : ℝ :=
  Real.log (δ / 2) +
    ∫ s in Real.log (δ / 2)..t, Real.smoothTransition ((s - Real.log (δ / 4)) / Real.log 2)

/-- Smooth subharmonic potential `u₀(z) = logTrunc δ (Real.log ‖B₁ z‖)` on `ℂ`. -/
@[expose] public def truncLogPotential (δ : ℝ) (u₁ : Circle) (A₁ : Multiset ℂ) (z : ℂ) : ℝ :=
  if blaschkeProduct u₁ A₁ z = 0 then logTrunc δ (Real.log (δ / 4))
  else logTrunc δ (Real.log ‖blaschkeProduct u₁ A₁ z‖)

public lemma truncLogPotential_def (δ : ℝ) (u₁ : Circle) (A₁ : Multiset ℂ) (z : ℂ) :
    truncLogPotential δ u₁ A₁ z =
      if blaschkeProduct u₁ A₁ z = 0 then logTrunc δ (Real.log (δ / 4))
      else logTrunc δ (Real.log ‖blaschkeProduct u₁ A₁ z‖) := rfl

private lemma hasDerivAt_logTrunc (δ t : ℝ) :
    HasDerivAt (logTrunc δ) (Real.smoothTransition ((t - Real.log (δ / 4)) / Real.log 2)) t := by
  let g : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - Real.log (δ / 4)) / Real.log 2)
  have hg_cont : Continuous g :=
    Real.smoothTransition.continuous.comp
      ((continuous_id.sub continuous_const).div_const _)
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hg_cont.intervalIntegrable (Real.log (δ / 2)) t)
    (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t))
    hg_cont.continuousAt
  exact hint.const_add (Real.log (δ / 2))

public lemma deriv_logTrunc (δ t : ℝ) :
    deriv (logTrunc δ) t = Real.smoothTransition ((t - Real.log (δ / 4)) / Real.log 2) :=
  (hasDerivAt_logTrunc δ t).deriv

public lemma contDiff_logTrunc (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (logTrunc δ) := by
  let g : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - Real.log (δ / 4)) / Real.log 2)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hdiff : Differentiable ℝ (logTrunc δ) := fun t ↦ (hasDerivAt_logTrunc δ t).differentiableAt
  have hder : deriv (logTrunc δ) = g := funext (deriv_logTrunc δ)
  rw [contDiff_infty]
  intro n
  cases n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ m =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨hdiff, ?_, ?_⟩
    · intro h; simp at h
    · rw [hder]; exact hg.of_le (by simp)

public lemma logTrunc_eq_id_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : Real.log (δ / 2) ≤ t) :
    logTrunc δ t = t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsub : Real.log (δ / 2) - Real.log (δ / 4) = Real.log 2 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp [hδ.ne']; ring
  have heq : ∀ s ∈ uIcc (Real.log (δ / 2)) t,
      Real.smoothTransition ((s - Real.log (δ / 4)) / Real.log 2) = 1 := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact Real.smoothTransition.one_of_one_le ((one_le_div hlog2).mpr (by linarith [hs.1]))
  unfold logTrunc
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]
  simp

public lemma logTrunc_eq_const_of_le {δ t : ℝ} (ht : t ≤ Real.log (δ / 4)) :
    logTrunc δ t = logTrunc δ (Real.log (δ / 4)) := by
  let g : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - Real.log (δ / 4)) / Real.log 2)
  have hg_cont : Continuous g :=
    Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _)
  have hzero : ∫ s in Real.log (δ / 4)..t, g s = 0 := by
    have heq : ∀ s ∈ uIcc (Real.log (δ / 4)) t, g s = 0 := by
      intro s hs
      rw [uIcc_of_ge ht] at hs
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (Real.log_pos one_lt_two).le)
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  unfold logTrunc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (Real.log (δ / 2)) (Real.log (δ / 4)))
    (hg_cont.intervalIntegrable (μ := volume) (Real.log (δ / 4)) t)
  dsimp [g] at hsplit hzero
  linarith

public lemma logTrunc_ge_neg_log {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    -Real.log (4 / δ) ≤ logTrunc δ t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsub : Real.log (δ / 2) - Real.log (δ / 4) = Real.log 2 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp [hδ.ne']; ring
  have hneg : -Real.log (4 / δ) = Real.log (δ / 4) := by rw [← Real.log_inv, inv_div]
  have hmono : Monotone (logTrunc δ) :=
    monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_logTrunc δ s).differentiableAt)
      fun s ↦ by rw [deriv_logTrunc]; exact Real.smoothTransition.nonneg _
  have hconst : Real.log (δ / 4) ≤ logTrunc δ (Real.log (δ / 4)) := by
    let g : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - Real.log (δ / 4)) / Real.log 2)
    have hg_cont : Continuous g :=
      Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _)
    have hle : ∫ s in Real.log (δ / 4)..Real.log (δ / 2), g s ≤
        ∫ _s in Real.log (δ / 4)..Real.log (δ / 2), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith)
        (hg_cont.intervalIntegrable _ _) intervalIntegrable_const
        fun s _ ↦ Real.smoothTransition.le_one _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, hsub] at hle
    unfold logTrunc
    rw [intervalIntegral.integral_symm]
    dsimp [g] at hle
    linarith
  rw [hneg]
  by_cases ht : t ≤ Real.log (δ / 4)
  · rw [logTrunc_eq_const_of_le ht]; exact hconst
  · push Not at ht; exact hconst.trans (hmono ht.le)

public lemma logTrunc_le_zero {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : t ≤ 0) :
    logTrunc δ t ≤ 0 := by
  have hmono : Monotone (logTrunc δ) :=
    monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_logTrunc δ s).differentiableAt)
      fun s ↦ by rw [deriv_logTrunc]; exact Real.smoothTransition.nonneg _
  have h0 : logTrunc δ 0 = 0 :=
    logTrunc_eq_id_of_ge hδ0 (Real.log_nonpos (by positivity) (by linarith))
  exact (hmono ht).trans h0.le

/-- Helper: a monotone differentiable real function has nonnegative derivative. -/
private lemma deriv_nonneg_of_monotone {g : ℝ → ℝ} (hg : Monotone g) {t : ℝ}
    (hgd : DifferentiableAt ℝ g t) : 0 ≤ deriv g t := by
  refine ge_of_tendsto hgd.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hs.le) (sub_nonneg.mpr (hg (by linarith)))

public lemma deriv_deriv_logTrunc_nonneg (δ t : ℝ) :
    0 ≤ deriv (deriv (logTrunc δ)) t := by
  let g : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - Real.log (δ / 4)) / Real.log 2)
  have hder : deriv (logTrunc δ) = g := funext (deriv_logTrunc δ)
  rw [hder]
  have hgd : DifferentiableAt ℝ g t :=
    ((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_id.sub contDiff_const).div_const _)).differentiable (by simp) t
  have hmono : Monotone g := fun a b hab ↦
    Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le)
  exact deriv_nonneg_of_monotone hmono hgd

public lemma truncLogPotential_eq_log_norm_of_ge {δ : ℝ} (hδ : 0 < δ)
    (u₁ : Circle) (A₁ : Multiset ℂ) {z : ℂ} (hge : δ / 2 ≤ ‖blaschkeProduct u₁ A₁ z‖) :
    truncLogPotential δ u₁ A₁ z = Real.log ‖blaschkeProduct u₁ A₁ z‖ := by
  have hne : blaschkeProduct u₁ A₁ z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hge; linarith
  simp only [truncLogPotential, hne, ↓reduceIte]
  exact logTrunc_eq_id_of_ge hδ (Real.log_le_log (by positivity) hge)

public lemma truncLogPotential_eq_const_of_le {δ : ℝ}
    (u₁ : Circle) (A₁ : Multiset ℂ) {z : ℂ} (hle : ‖blaschkeProduct u₁ A₁ z‖ ≤ δ / 4) :
    truncLogPotential δ u₁ A₁ z = logTrunc δ (Real.log (δ / 4)) := by
  unfold truncLogPotential
  split_ifs with h0
  · rfl
  · exact logTrunc_eq_const_of_le (Real.log_le_log (norm_pos_iff.mpr h0) hle)

public lemma truncLogPotential_eq_zero_of_norm_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (u₁ : Circle) {A₁ : Multiset ℂ} (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    truncLogPotential δ u₁ A₁ z = 0 := by
  have hA₁' : IsUnitDiscBlaschkeZeros A₁ := isUnitDiscBlaschkeZeros_iff.mpr hA₁
  have h1 : ‖blaschkeProduct u₁ A₁ z‖ = 1 :=
    norm_blaschkeProduct_eq_one u₁ hA₁' (mem_sphere_zero_iff_norm.mpr hz)
  rw [truncLogPotential_eq_log_norm_of_ge hδ0 u₁ A₁ (by linarith), h1, Real.log_one]

public lemma truncLogPotential_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (u₁ : Circle) {A₁ : Multiset ℂ} (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    -Real.log (4 / δ) ≤ truncLogPotential δ u₁ A₁ z ∧ truncLogPotential δ u₁ A₁ z ≤ 0 := by
  have hA₁' : IsUnitDiscBlaschkeZeros A₁ := isUnitDiscBlaschkeZeros_iff.mpr hA₁
  unfold truncLogPotential
  split_ifs with h0
  · exact ⟨logTrunc_ge_neg_log hδ0 _,
      logTrunc_le_zero hδ0 hδ1 (Real.log_nonpos (by positivity) (by linarith))⟩
  · have hle1 : ‖blaschkeProduct u₁ A₁ z‖ ≤ 1 := by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
      · exact norm_blaschkeProduct_le_one u₁ hA₁' (mem_ball_zero_iff.mpr hlt)
      · exact (norm_blaschkeProduct_eq_one u₁ hA₁' (mem_sphere_zero_iff_norm.mpr heq)).le
    exact ⟨logTrunc_ge_neg_log hδ0 _,
      logTrunc_le_zero hδ0 hδ1 (Real.log_nonpos (norm_nonneg _) hle1)⟩

public lemma contDiffOn_truncLogPotential {δ R₁ : ℝ} (hδ0 : 0 < δ)
    (u₁ : Circle) (A₁ : Multiset ℂ)
    (hB₁ : DifferentiableOn ℂ (blaschkeProduct u₁ A₁) (ball (0 : ℂ) R₁)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (truncLogPotential δ u₁ A₁) (ball (0 : ℂ) R₁) := by
  set B₁ : ℂ → ℂ := blaschkeProduct u₁ A₁
  rw [isOpen_ball.contDiffOn_iff]
  intro z hz
  have hB₁_cont : ContinuousOn B₁ (ball (0 : ℂ) R₁) := hB₁.continuousOn
  by_cases hlt : ‖B₁ z‖ < δ / 4
  · have hopen : IsOpen {w ∈ ball (0 : ℂ) R₁ | ‖B₁ w‖ < δ / 4} :=
      hB₁_cont.isOpen_inter_preimage isOpen_ball (isOpen_lt continuous_norm continuous_const)
    have hev : truncLogPotential δ u₁ A₁ =ᶠ[𝓝 z] fun _ ↦ logTrunc δ (Real.log (δ / 4)) := by
      filter_upwards [hopen.mem_nhds ⟨hz, hlt⟩] with w hw
      exact truncLogPotential_eq_const_of_le u₁ A₁ hw.2.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hlt
    have hne : B₁ z ≠ 0 := by intro h0; rw [h0, norm_zero] at hlt; linarith
    have hopen : IsOpen {w ∈ ball (0 : ℂ) R₁ | B₁ w ≠ 0} :=
      hB₁_cont.isOpen_inter_preimage isOpen_ball isOpen_ne
    have hB₁_smooth : ContDiffAt ℝ (⊤ : ℕ∞) B₁ z :=
      ((hB₁.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    have hnsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ ‖B₁ w‖ ^ 2) z := by
      have heq : (fun w : ℂ ↦ ‖B₁ w‖ ^ 2) = fun w ↦ (B₁ w).re ^ 2 + (B₁ w).im ^ 2 := by
        ext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [heq]
      exact ((Complex.reCLM.contDiff.contDiffAt.comp z hB₁_smooth).pow 2).add
        ((Complex.imCLM.contDiff.contDiffAt.comp z hB₁_smooth).pow 2)
    have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖B₁ w‖ ^ 2)) z := by
      have hpos : ‖B₁ z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      exact contDiffAt_const.mul (hnsq.log hpos)
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : ℂ ↦ logTrunc δ ((1 / 2 : ℝ) * Real.log (‖B₁ w‖ ^ 2))) z :=
      (contDiff_logTrunc δ).contDiffAt.comp z hlog
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨hz, hne⟩] with w hw
    have hw_ne : B₁ w ≠ 0 := hw.2
    simp only [truncLogPotential, B₁, hw_ne, ↓reduceIte]
    congr 1
    rw [Real.log_pow]; push_cast; ring

/-- Congruence of `planarLaplacian` for locally equal functions. -/
public lemma planarLaplacian_congr_of_eventuallyEq {u v : ℂ → ℝ} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
    planarLaplacian u z = planarLaplacian v z := by
  have h1 : (fun w ↦ fderiv ℝ u w 1) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ v w 1 := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    rw [hw.fderiv_eq]
  have h2 : (fun w ↦ fderiv ℝ u w Complex.I) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ v w Complex.I := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    rw [hw.fderiv_eq]
  simp only [planarLaplacian_def]
  rw [h1.fderiv_eq, h2.fderiv_eq]

/-- The real part of a holomorphic function on an open set has zero `planarLaplacian`. -/
public lemma planarLaplacian_re_holo {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) {z : ℂ} (hz : z ∈ U) :
    planarLaplacian (fun w ↦ (g w).re) z = 0 := by
  have hdx : (fun w ↦ fderiv ℝ (fun u ↦ (g u).re) w 1) =ᶠ[𝓝 z] fun w ↦ (deriv g w).re := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hfd : HasFDerivAt g
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g w)).restrictScalars ℝ) w :=
      (hg.differentiableAt (hU.mem_nhds hw)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hre := (Complex.reCLM.hasFDerivAt.comp w hfd).fderiv
    change fderiv ℝ (Complex.reCLM ∘ g) w 1 = (deriv g w).re
    rw [hre]; simp
  have hdy : (fun w ↦ fderiv ℝ (fun u ↦ (g u).re) w Complex.I) =ᶠ[𝓝 z]
      fun w ↦ -(deriv g w).im := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hfd : HasFDerivAt g
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g w)).restrictScalars ℝ) w :=
      (hg.differentiableAt (hU.mem_nhds hw)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hre := (Complex.reCLM.hasFDerivAt.comp w hfd).fderiv
    change fderiv ℝ (Complex.reCLM ∘ g) w Complex.I = -(deriv g w).im
    rw [hre]; simp
  have hg' : DifferentiableAt ℂ (deriv g) z :=
    (hg.deriv hU).differentiableAt (hU.mem_nhds hz)
  have hfd' : HasFDerivAt (deriv g)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (deriv g) z)).restrictScalars ℝ) z :=
    hg'.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  simp only [planarLaplacian_def]
  rw [hdx.fderiv_eq, hdy.fderiv_eq]
  have h1 := (Complex.reCLM.hasFDerivAt.comp z hfd').fderiv
  have h2 := ((Complex.imCLM.hasFDerivAt.comp z hfd').neg).fderiv
  change fderiv ℝ (Complex.reCLM ∘ deriv g) z 1 +
    fderiv ℝ (-(Complex.imCLM ∘ deriv g)) z Complex.I = 0
  rw [h1, h2]; simp

/-- `Real.log ‖f‖` is harmonic (`planarLaplacian = 0`) wherever `f` is holomorphic and nonzero. -/
public lemma planarLaplacian_log_norm_holo {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) (hfz : f z ≠ 0) :
    planarLaplacian (fun w ↦ Real.log ‖f w‖) z = 0 := by
  have hcont : ContinuousAt (fun w ↦ f w / f z) z :=
    (hf.continuousOn.continuousAt (hU.mem_nhds hz)).div_const _
  have h1 : f z / f z = 1 := div_self hfz
  have hmem : (1 : ℂ) ∈ ball (1 : ℂ) 1 := mem_ball_self zero_lt_one
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hz)
      (hcont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [h1]))))
  let g : ℂ → ℂ := fun w ↦ Complex.log (f w / f z) + Complex.log (f z)
  have hg_diff : DifferentiableOn ℂ g (ball z r) := by
    intro w hw
    have hwf : f w / f z ∈ ball (1 : ℂ) 1 := (hr_ball hw).2
    have hslit : f w / f z ∈ Complex.slitPlane := by
      left
      rw [mem_ball, dist_eq_norm] at hwf
      have hre : |(f w / f z).re - 1| < 1 := by
        calc |(f w / f z).re - 1| = |((f w / f z) - 1).re| := by simp
          _ ≤ ‖f w / f z - 1‖ := Complex.abs_re_le_norm _
          _ < 1 := hwf
      linarith [(abs_lt.mp hre).1]
    have hfd : DifferentiableAt ℂ (fun u ↦ f u / f z) w :=
      (hf.differentiableAt (hU.mem_nhds (hr_ball hw).1)).div_const _
    exact ((hfd.clog hslit).add_const _).differentiableWithinAt
  have hev : (fun w ↦ Real.log ‖f w‖) =ᶠ[𝓝 z] fun w ↦ (g w).re := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
    have hwf : f w / f z ∈ ball (1 : ℂ) 1 := (hr_ball hw).2
    have hw_ne : f w ≠ 0 := by
      intro h0
      rw [h0, zero_div, mem_ball, dist_eq_norm] at hwf
      norm_num at hwf
    dsimp [g]
    rw [Complex.log_re, Complex.log_re, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hw_ne) (norm_ne_zero_iff.mpr hfz)]
    ring
  rw [planarLaplacian_congr_of_eventuallyEq hev]
  exact planarLaplacian_re_holo isOpen_ball hg_diff (mem_ball_self hr)

/-- Chain rule for the planar Laplacian of `φ ∘ h` when `h` is harmonic at `z`. -/
private lemma planarLaplacian_comp_harmonic {φ : ℝ → ℝ} {h : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hh : ContDiffAt ℝ (⊤ : ℕ∞) h z)
    (hharm : planarLaplacian h z = 0) :
    planarLaplacian (φ ∘ h) z =
      deriv (deriv φ) (h z) *
        ((fderiv ℝ h z 1) ^ 2 + (fderiv ℝ h z Complex.I) ^ 2) := by
  have hh_nhds : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ (2 : ℕ∞) h w :=
    (hh.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).eventually (by simp)
  have hdir : ∀ v : ℂ, (fun w ↦ fderiv ℝ (φ ∘ h) w v) =ᶠ[𝓝 z]
      fun w ↦ deriv φ (h w) * fderiv ℝ h w v := fun v ↦ by
    filter_upwards [hh_nhds] with w hw
    have hφd : HasFDerivAt φ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (h w)))
        (h w) := ((hφ.differentiable (by simp) (h w)).hasDerivAt).hasFDerivAt
    have hhd : HasFDerivAt h (fderiv ℝ h w) w :=
      (hw.differentiableAt (by simp)).hasFDerivAt
    rw [(hφd.comp w hhd).fderiv]
    simp [mul_comm]
  have hcalc : ∀ v : ℂ,
      fderiv ℝ (fun w ↦ deriv φ (h w) * fderiv ℝ h w v) z v =
        deriv (deriv φ) (h z) * (fderiv ℝ h z v) ^ 2 +
          deriv φ (h z) * fderiv ℝ (fun w ↦ fderiv ℝ h w v) z v := fun v ↦ by
    have hφ' : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := by
      rw [contDiff_infty]
      intro n
      have hle : ((n : WithTop ℕ∞) + 1) ≤ (⊤ : ℕ∞) := by
        rw [show (n : WithTop ℕ∞) + 1 = ((n + 1 : ℕ) : WithTop ℕ∞) by norm_cast]
        simp
      exact (contDiff_succ_iff_deriv.mp (hφ.of_le hle)).2.2
    have hd1 : HasFDerivAt (deriv φ)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (deriv φ) (h z))) (h z) :=
      ((hφ'.differentiable (by simp) (h z)).hasDerivAt).hasFDerivAt
    have hhd : HasFDerivAt h (fderiv ℝ h z) z :=
      (hh.differentiableAt (by simp)).hasFDerivAt
    have h1 := hd1.comp z hhd
    have h2 : HasFDerivAt (fun w ↦ fderiv ℝ h w v)
        (fderiv ℝ (fun w ↦ fderiv ℝ h w v) z) z := by
      have hsm : ContDiffAt ℝ (1 : ℕ∞) (fun w ↦ fderiv ℝ h w v) z :=
        (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z
          (hh.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞)))
      exact (hsm.differentiableAt (by simp)).hasFDerivAt
    have hprod := (h1.mul h2).fderiv
    change fderiv ℝ ((deriv φ ∘ h) * fun w ↦ fderiv ℝ h w v) z v = _
    rw [hprod]
    simp [smul_eq_mul, sq]
    ring
  simp only [planarLaplacian_def] at hharm ⊢
  rw [(hdir 1).fderiv_eq, (hdir Complex.I).fderiv_eq, hcalc 1, hcalc Complex.I]
  linear_combination deriv φ (h z) * hharm

public lemma planarLaplacian_truncLogPotential_nonneg {δ R₁ : ℝ} (hδ0 : 0 < δ)
    (u₁ : Circle) (A₁ : Multiset ℂ)
    (hB₁ : DifferentiableOn ℂ (blaschkeProduct u₁ A₁) (ball (0 : ℂ) R₁))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R₁) :
    0 ≤ planarLaplacian (truncLogPotential δ u₁ A₁) z := by
  set B₁ : ℂ → ℂ := blaschkeProduct u₁ A₁
  by_cases hlt : ‖B₁ z‖ < δ / 4
  · have hopen : IsOpen {w ∈ ball (0 : ℂ) R₁ | ‖B₁ w‖ < δ / 4} :=
      hB₁.continuousOn.isOpen_inter_preimage isOpen_ball
        (isOpen_lt continuous_norm continuous_const)
    have hev : truncLogPotential δ u₁ A₁ =ᶠ[𝓝 z] fun _ ↦ logTrunc δ (Real.log (δ / 4)) := by
      filter_upwards [hopen.mem_nhds ⟨hz, hlt⟩] with w hw
      exact truncLogPotential_eq_const_of_le u₁ A₁ hw.2.le
    rw [planarLaplacian_congr_of_eventuallyEq hev, planarLaplacian_const]
  · push Not at hlt
    have hne : B₁ z ≠ 0 := by intro h0; rw [h0, norm_zero] at hlt; linarith
    have hopen : IsOpen {w ∈ ball (0 : ℂ) R₁ | B₁ w ≠ 0} :=
      hB₁.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne
    have hev : truncLogPotential δ u₁ A₁ =ᶠ[𝓝 z] (logTrunc δ ∘ fun w ↦ Real.log ‖B₁ w‖) := by
      filter_upwards [hopen.mem_nhds ⟨hz, hne⟩] with w hw
      have hw_ne : B₁ w ≠ 0 := hw.2
      simp [truncLogPotential, B₁, hw_ne]
    rw [planarLaplacian_congr_of_eventuallyEq hev]
    have hh_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ Real.log ‖B₁ w‖) z := by
      have hB₁_smooth : ContDiffAt ℝ (⊤ : ℕ∞) B₁ z :=
        ((hB₁.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
      have hnsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ ‖B₁ w‖ ^ 2) z := by
        have heq : (fun w : ℂ ↦ ‖B₁ w‖ ^ 2) = fun w ↦ (B₁ w).re ^ 2 + (B₁ w).im ^ 2 := by
          ext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
        rw [heq]
        exact ((Complex.reCLM.contDiff.contDiffAt.comp z hB₁_smooth).pow 2).add
          ((Complex.imCLM.contDiff.contDiffAt.comp z hB₁_smooth).pow 2)
      have hpos : ‖B₁ z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖B₁ w‖ ^ 2)) z :=
        contDiffAt_const.mul (hnsq.log hpos)
      refine hlog.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hz, hne⟩] with w _
      rw [Real.log_pow]; push_cast; ring
    rw [planarLaplacian_comp_harmonic (contDiff_logTrunc δ) hh_sm
      (planarLaplacian_log_norm_holo isOpen_ball hB₁ hz hne)]
    exact mul_nonneg (deriv_deriv_logTrunc_nonneg δ _) (by positivity)

public lemma planarLaplacian_truncLogPotential_eq_zero_of_gt {δ R₁ : ℝ} (hδ0 : 0 < δ)
    (u₁ : Circle) (A₁ : Multiset ℂ)
    (hB₁ : DifferentiableOn ℂ (blaschkeProduct u₁ A₁) (ball (0 : ℂ) R₁))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R₁) (hgt : δ / 2 < ‖blaschkeProduct u₁ A₁ z‖) :
    planarLaplacian (truncLogPotential δ u₁ A₁) z = 0 := by
  set B₁ : ℂ → ℂ := blaschkeProduct u₁ A₁
  have hne : B₁ z ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
  have hopen : IsOpen {w ∈ ball (0 : ℂ) R₁ | δ / 2 < ‖B₁ w‖} :=
    hB₁.continuousOn.isOpen_inter_preimage isOpen_ball
      (isOpen_lt continuous_const continuous_norm)
  have hev : truncLogPotential δ u₁ A₁ =ᶠ[𝓝 z] fun w ↦ Real.log ‖B₁ w‖ := by
    filter_upwards [hopen.mem_nhds ⟨hz, hgt⟩] with w hw
    exact truncLogPotential_eq_log_norm_of_ge hδ0 u₁ A₁ hw.2.le
  rw [planarLaplacian_congr_of_eventuallyEq hev]
  exact planarLaplacian_log_norm_holo isOpen_ball hB₁ hz hne

/-! ### Section 2: Fourth-Order and Second-Order Finite-Difference Taylor Bounds -/

private lemma abs_symm_second_diff_sub_le {g₀ g₁ g₂ g₃ g₄ : ℝ → ℝ} {η M₄ : ℝ}
    (hη : 0 ≤ η) (hM : 0 ≤ M₄)
    (hd0 : ∀ t ∈ Icc (-η) η, HasDerivAt g₀ (g₁ t) t)
    (hd1 : ∀ t ∈ Icc (-η) η, HasDerivAt g₁ (g₂ t) t)
    (hd2 : ∀ t ∈ Icc (-η) η, HasDerivAt g₂ (g₃ t) t)
    (hd3 : ∀ t ∈ Icc (-η) η, HasDerivAt g₃ (g₄ t) t)
    (hbd : ∀ t ∈ Icc (-η) η, |g₄ t| ≤ M₄) :
    |g₀ η + g₀ (-η) - 2 * g₀ 0 - η ^ 2 * g₂ 0| ≤ 2 * M₄ * η ^ 4 := by
  let h0 : ℝ → ℝ := fun s ↦ g₀ s + g₀ (-s) - 2 * g₀ 0 - s ^ 2 * g₂ 0
  let h1 : ℝ → ℝ := fun s ↦ g₁ s - g₁ (-s) - 2 * s * g₂ 0
  let h2 : ℝ → ℝ := fun s ↦ g₂ s + g₂ (-s) - 2 * g₂ 0
  let h3 : ℝ → ℝ := fun s ↦ g₃ s - g₃ (-s)
  let h4 : ℝ → ℝ := fun s ↦ g₄ s + g₄ (-s)
  have hneg_mem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) η → -s ∈ Icc (-η) η := fun hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hpos_mem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) η → s ∈ Icc (-η) η := fun hs ↦
    ⟨by linarith [hs.1], hs.2⟩
  have hh0 : ∀ s ∈ Icc (0 : ℝ) η, HasDerivAt h0 (h1 s) s := fun s hs ↦ by
    have ha := hd0 s (hpos_mem hs)
    have hb := (hd0 (-s) (hneg_mem hs)).comp s (hasDerivAt_neg s)
    have hc : HasDerivAt (fun t : ℝ ↦ t ^ 2 * g₂ 0) (2 * s * g₂ 0) s := by
      simpa [pow_one] using (hasDerivAt_pow 2 s).mul_const (g₂ 0)
    have hsum := ((ha.add hb).sub_const (2 * g₀ 0)).sub hc
    exact hsum.congr_deriv (by dsimp [h1]; ring)
  have hh1 : ∀ s ∈ Icc (0 : ℝ) η, HasDerivAt h1 (h2 s) s := fun s hs ↦ by
    have ha := hd1 s (hpos_mem hs)
    have hb := (hd1 (-s) (hneg_mem hs)).comp s (hasDerivAt_neg s)
    have hc : HasDerivAt (fun t : ℝ ↦ 2 * t * g₂ 0) (2 * g₂ 0) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).mul_const (g₂ 0)
    have hsum := (ha.sub hb).sub hc
    exact hsum.congr_deriv (by dsimp [h2]; ring)
  have hh2 : ∀ s ∈ Icc (0 : ℝ) η, HasDerivAt h2 (h3 s) s := fun s hs ↦ by
    have ha := hd2 s (hpos_mem hs)
    have hb := (hd2 (-s) (hneg_mem hs)).comp s (hasDerivAt_neg s)
    have hsum := (ha.add hb).sub_const (2 * g₂ 0)
    exact hsum.congr_deriv (by dsimp [h3]; ring)
  have hh3 : ∀ s ∈ Icc (0 : ℝ) η, HasDerivAt h3 (h4 s) s := fun s hs ↦ by
    have ha := hd3 s (hpos_mem hs)
    have hb := (hd3 (-s) (hneg_mem hs)).comp s (hasDerivAt_neg s)
    have hsum := ha.sub hb
    exact hsum.congr_deriv (by dsimp [h4]; ring)
  have hb4 : ∀ s ∈ Icc (0 : ℝ) η, |h4 s| ≤ 2 * M₄ := fun s hs ↦
    (abs_add_le _ _).trans (by linarith [hbd s (hpos_mem hs), hbd (-s) (hneg_mem hs)])
  have hstep : ∀ {f f' : ℝ → ℝ} {C : ℝ}, f 0 = 0 →
      (∀ s ∈ Icc (0 : ℝ) η, HasDerivAt f (f' s) s) →
      (∀ s ∈ Icc (0 : ℝ) η, |f' s| ≤ C) →
      ∀ s ∈ Icc (0 : ℝ) η, |f s| ≤ C * s := by
    intro f f' C hf0 hfd hC s hs
    have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) η := fun t ht ↦ ⟨ht.1, ht.2.trans hs.2⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hfd t (hsub ht)).differentiableAt)
      (fun t ht ↦ by rw [(hfd t (hsub ht)).deriv, Real.norm_eq_abs]; exact hC t (hsub ht))
      (convex_Icc 0 s) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
    rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmvt
    exact hmvt
  have hb3 : ∀ s ∈ Icc (0 : ℝ) η, |h3 s| ≤ 2 * M₄ * η := fun s hs ↦
    (hstep (by simp [h3]) hh3 hb4 s hs).trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  have hb2 : ∀ s ∈ Icc (0 : ℝ) η, |h2 s| ≤ 2 * M₄ * η ^ 2 := fun s hs ↦
    (hstep (by simp [h2]; ring) hh2 hb3 s hs).trans
      ((mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans_eq (by ring))
  have hb1 : ∀ s ∈ Icc (0 : ℝ) η, |h1 s| ≤ 2 * M₄ * η ^ 3 := fun s hs ↦
    (hstep (by simp [h1]) hh1 hb2 s hs).trans
      ((mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans_eq (by ring))
  have hb0 := hstep (by simp [h0]; ring) hh0 hb1 η ⟨hη, le_rfl⟩
  dsimp [h0] at hb0
  linarith [show 2 * M₄ * η ^ 3 * η = 2 * M₄ * η ^ 4 by ring]

private lemma abs_fwd_diff_sub_le {g₀ g₁ g₂ : ℝ → ℝ} {η M₂ : ℝ}
    (hη : 0 ≤ η) (hM : 0 ≤ M₂)
    (hd0 : ∀ t ∈ Icc (0 : ℝ) η, HasDerivAt g₀ (g₁ t) t)
    (hd1 : ∀ t ∈ Icc (0 : ℝ) η, HasDerivAt g₁ (g₂ t) t)
    (hbd : ∀ t ∈ Icc (0 : ℝ) η, |g₂ t| ≤ M₂) :
    |g₀ η - g₀ 0 - η * g₁ 0| ≤ M₂ * η ^ 2 := by
  let h0 : ℝ → ℝ := fun s ↦ g₀ s - g₀ 0 - s * g₁ 0
  let h1 : ℝ → ℝ := fun s ↦ g₁ s - g₁ 0
  have hh0 : ∀ s ∈ Icc (0 : ℝ) η, HasDerivAt h0 (h1 s) s := fun s hs ↦ by
    have hsum := ((hd0 s hs).sub_const (g₀ 0)).sub ((hasDerivAt_id s).mul_const (g₁ 0))
    exact hsum.congr_deriv (by dsimp [h1]; ring)
  have hh1 : ∀ s ∈ Icc (0 : ℝ) η, HasDerivAt h1 (g₂ s) s := fun s hs ↦
    (hd1 s hs).sub_const (g₁ 0)
  have hb1 : ∀ s ∈ Icc (0 : ℝ) η, |h1 s| ≤ M₂ * η := fun s hs ↦ by
    have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) η := fun t ht ↦ ⟨ht.1, ht.2.trans hs.2⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hh1 t (hsub ht)).differentiableAt)
      (fun t ht ↦ by rw [(hh1 t (hsub ht)).deriv, Real.norm_eq_abs]; exact hbd t (hsub ht))
      (convex_Icc 0 s) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
    have h10 : h1 0 = 0 := by simp [h1]
    rw [h10, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hs.2 hM)
  have hmvt0 := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hh0 t ht).differentiableAt)
    (fun t ht ↦ by rw [(hh0 t ht).deriv, Real.norm_eq_abs]; exact hb1 t ht)
    (convex_Icc 0 η) ⟨le_rfl, hη⟩ ⟨hη, le_rfl⟩
  have h00 : h0 0 = 0 := by simp [h0]
  rw [h00, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hη] at hmvt0
  dsimp [h0] at hmvt0
  linarith [show M₂ * η * η = M₂ * η ^ 2 by ring]

/-- Iterated directional derivative of a smooth real function on an open subset of `ℂ`. -/
private lemma contDiffOn_dirDeriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (v : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ fderiv ℝ f z v) U :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hU (by simp))

/-- Directional derivative along `t ↦ z + t * v` for `C^∞` functions on an open set `U`. -/
private lemma hasDerivAt_line_dirDeriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {z v : ℂ} {t : ℝ} (ht : z + (t : ℂ) * v ∈ U) :
    HasDerivAt (fun s : ℝ ↦ f (z + (s : ℂ) * v)) (fderiv ℝ f (z + (t : ℂ) * v) v) t := by
  have hfd : HasFDerivAt f (fderiv ℝ f (z + (t : ℂ) * v)) (z + (t : ℂ) * v) :=
    ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds ht)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ) * v) v t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * v) (1 * v) t :=
      Complex.ofRealCLM.hasDerivAt.mul_const v
    simpa using h1.const_add z
  exact hfd.comp_hasDerivAt t hline

/-- Every compact `K` inside an open `U ⊆ ℂ` has a positive safety margin `ρ > 0` such that
`z ∈ K` and `‖w‖ ≤ ρ` imply `z + w ∈ U` and lie in a compact `K' ⊆ U`. -/
private lemma exists_compact_thickening_subset {U K : Set ℂ} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ρ > 0, ∃ K' : Set ℂ, IsCompact K' ∧ K' ⊆ U ∧
      ∀ z ∈ K, closedBall z ρ ⊆ K' := by
  by_cases hne : K.Nonempty
  · have hrad : ∀ z ∈ K, ∃ r > 0, closedBall z (2 * r) ⊆ U := fun z hz ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z (hKU hz)
      exact ⟨ε / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩
    choose r hr_pos hr_sub using fun z (hz : z ∈ K) ↦ hrad z hz
    have hcov : K ⊆ ⋃ z : K, ball z.1 (r z.1 z.2) := fun z hz ↦
      Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr_pos z hz)⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K ↦ ball z.1 (r z.1 z.2))
      (fun _ ↦ isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      rcases hne with ⟨z0, hz0⟩
      rcases Set.mem_iUnion₂.mp (ht hz0) with ⟨w, hw, _⟩
      exact ⟨w, hw⟩
    let S : Finset ℝ := t.image fun w : K ↦ r w.1 w.2
    have hS_ne : S.Nonempty := ht_ne.image _
    let ρ : ℝ := S.min' hS_ne
    have hρ_pos : 0 < ρ := by
      obtain ⟨w, _, heq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
      dsimp [ρ]; rw [← heq]; exact hr_pos w.1 w.2
    let K' : Set ℂ := ⋃ w ∈ t, closedBall w.1 (2 * r w.1 w.2)
    have hK'_comp : IsCompact K' := t.isCompact_biUnion fun w _ ↦ isCompact_closedBall _ _
    have hK'_sub : K' ⊆ U := Set.iUnion₂_subset fun w _ ↦ hr_sub w.1 w.2
    refine ⟨ρ, hρ_pos, K', hK'_comp, hK'_sub, fun z hz u hu ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (ht hz) with ⟨w, hwt, hzw⟩
    refine Set.mem_iUnion₂.mpr ⟨w, hwt, ?_⟩
    have hρ_le : ρ ≤ r w.1 w.2 := Finset.min'_le S _ (Finset.mem_image_of_mem _ hwt)
    rw [mem_closedBall] at hu ⊢
    rw [mem_ball] at hzw
    exact (dist_triangle u z w.1).trans (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, ∅, isCompact_empty, empty_subset U, fun z hz ↦ by simp [hne] at hz⟩

/-- **Fourth-order discrete Laplacian error on compacts**: for `C^∞` `f : ℂ → ℝ` on open `U ⊇ K`
(`K` compact), `|discLap (f ∘ c_k) p - η² Δf (c_k p)| ≤ C₄ η⁴` for all small `η = dyadicSide k`. -/
public theorem exists_discLap_error_on_compact {U K : Set ℂ} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f : ℂ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∃ ρ > 0, ∃ C₄ : ℝ, 0 ≤ C₄ ∧
      ∀ k : ℕ, dyadicSide k ≤ ρ → ∀ p : ℤ × ℤ, dyadicCenter k p ∈ K →
        |discLap (fun q ↦ f (dyadicCenter k q)) p -
          (dyadicSide k) ^ 2 * planarLaplacian f (dyadicCenter k p)| ≤
          C₄ * (dyadicSide k) ^ 4 := by
  obtain ⟨ρ, hρ, K', hK'_comp, hK'_sub, hK'_ball⟩ := exists_compact_thickening_subset hU hK hKU
  let dx1 : ℂ → ℝ := fun z ↦ fderiv ℝ f z 1
  let dx2 : ℂ → ℝ := fun z ↦ fderiv ℝ dx1 z 1
  let dx3 : ℂ → ℝ := fun z ↦ fderiv ℝ dx2 z 1
  let dx4 : ℂ → ℝ := fun z ↦ fderiv ℝ dx3 z 1
  let dy1 : ℂ → ℝ := fun z ↦ fderiv ℝ f z Complex.I
  let dy2 : ℂ → ℝ := fun z ↦ fderiv ℝ dy1 z Complex.I
  let dy3 : ℂ → ℝ := fun z ↦ fderiv ℝ dy2 z Complex.I
  let dy4 : ℂ → ℝ := fun z ↦ fderiv ℝ dy3 z Complex.I
  have hdx1 := contDiffOn_dirDeriv hU hf 1
  have hdx2 := contDiffOn_dirDeriv hU hdx1 1
  have hdx3 := contDiffOn_dirDeriv hU hdx2 1
  have hdx4 := contDiffOn_dirDeriv hU hdx3 1
  have hdy1 := contDiffOn_dirDeriv hU hf Complex.I
  have hdy2 := contDiffOn_dirDeriv hU hdy1 Complex.I
  have hdy3 := contDiffOn_dirDeriv hU hdy2 Complex.I
  have hdy4 := contDiffOn_dirDeriv hU hdy3 Complex.I
  obtain ⟨Mx, hMx⟩ := hK'_comp.exists_bound_of_continuousOn (hdx4.continuousOn.mono hK'_sub)
  obtain ⟨My, hMy⟩ := hK'_comp.exists_bound_of_continuousOn (hdy4.continuousOn.mono hK'_sub)
  let M : ℝ := max 0 (max Mx My)
  have hM : 0 ≤ M := le_max_left _ _
  refine ⟨ρ, hρ, 4 * M, by positivity, fun k hk p hp ↦ ?_⟩
  set η : ℝ := dyadicSide k
  set z : ℂ := dyadicCenter k p
  have hη : 0 < η := dyadicSide_pos k
  have hline_x : ∀ t ∈ Icc (-η) η, z + (t : ℂ) * 1 ∈ K' := fun t ht ↦ by
    refine hK'_ball z hp ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hline_y : ∀ t ∈ Icc (-η) η, z + (t : ℂ) * Complex.I ∈ K' := fun t ht ↦ by
    refine hK'_ball z hp ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hx_err := abs_symm_second_diff_sub_le hη.le hM
    (fun t ht ↦ hasDerivAt_line_dirDeriv hU hf (hK'_sub (hline_x t ht)))
    (fun t ht ↦ hasDerivAt_line_dirDeriv hU hdx1 (hK'_sub (hline_x t ht)))
    (fun t ht ↦ hasDerivAt_line_dirDeriv hU hdx2 (hK'_sub (hline_x t ht)))
    (fun t ht ↦ hasDerivAt_line_dirDeriv hU hdx3 (hK'_sub (hline_x t ht)))
    (fun t ht ↦ (hMx _ (hline_x t ht)).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hy_err := abs_symm_second_diff_sub_le hη.le hM
    (fun t ht ↦ hasDerivAt_line_dirDeriv hU hf (hK'_sub (hline_y t ht)))
    (fun t ht ↦ hasDerivAt_line_dirDeriv hU hdy1 (hK'_sub (hline_y t ht)))
    (fun t ht ↦ hasDerivAt_line_dirDeriv hU hdy2 (hK'_sub (hline_y t ht)))
    (fun t ht ↦ hasDerivAt_line_dirDeriv hU hdy3 (hK'_sub (hline_y t ht)))
    (fun t ht ↦ (hMy _ (hline_y t ht)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hx_err hy_err
  have hxp : dyadicCenter k (p.1 + 1, p.2) = z + (η : ℂ) * 1 := by
    apply Complex.ext
    · simp [z, η, wCenter_def]; ring
    · simp [z, η, wCenter_def]
  have hxm : dyadicCenter k (p.1 - 1, p.2) = z + ((-η : ℝ) : ℂ) * 1 := by
    apply Complex.ext
    · simp [z, η, wCenter_def]; ring
    · simp [z, η, wCenter_def]
  have hyp : dyadicCenter k (p.1, p.2 + 1) = z + (η : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [z, η, wCenter_def]
    · simp [z, η, wCenter_def]; ring
  have hym : dyadicCenter k (p.1, p.2 - 1) = z + ((-η : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [z, η, wCenter_def]
    · simp [z, η, wCenter_def]; ring
  have hsplit : discLap (fun q ↦ f (dyadicCenter k q)) p - η ^ 2 * planarLaplacian f z =
      (f (z + (η : ℂ) * 1) + f (z + ((-η : ℝ) : ℂ) * 1) - 2 * f z - η ^ 2 * dx2 z) +
      (f (z + (η : ℂ) * Complex.I) + f (z + ((-η : ℝ) : ℂ) * Complex.I) -
        2 * f z - η ^ 2 * dy2 z) := by
    rw [discLap_eq, hxp, hxm, hyp, hym]
    simp only [planarLaplacian_def, dx2, dx1, dy2, dy1, z]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by dsimp [dx2, dx1, dy2, dy1] at *; linarith)

/-- **Second-order forward-difference error on compacts**: for `C^∞` `f : ℂ → ℝ` on open `U ⊇ K`
(`K` compact), `|discDx (f ∘ c_k) p - η * ∂_x f (c_k p)| ≤ C₂ η²` and similarly for `discDy`. -/
public theorem exists_fwd_diff_error_on_compact {U K : Set ℂ} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f : ℂ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∃ ρ > 0, ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ k : ℕ, dyadicSide k ≤ ρ → ∀ p : ℤ × ℤ, dyadicCenter k p ∈ K →
        |discDx (fun q ↦ f (dyadicCenter k q)) p -
          dyadicSide k * fderiv ℝ f (dyadicCenter k p) 1| ≤ C₂ * (dyadicSide k) ^ 2 ∧
        |discDy (fun q ↦ f (dyadicCenter k q)) p -
          dyadicSide k * fderiv ℝ f (dyadicCenter k p) Complex.I| ≤ C₂ * (dyadicSide k) ^ 2 := by
  obtain ⟨ρ, hρ, K', hK'_comp, hK'_sub, hK'_ball⟩ := exists_compact_thickening_subset hU hK hKU
  let dx1 : ℂ → ℝ := fun z ↦ fderiv ℝ f z 1
  let dx2 : ℂ → ℝ := fun z ↦ fderiv ℝ dx1 z 1
  let dy1 : ℂ → ℝ := fun z ↦ fderiv ℝ f z Complex.I
  let dy2 : ℂ → ℝ := fun z ↦ fderiv ℝ dy1 z Complex.I
  have hdx1 := contDiffOn_dirDeriv hU hf 1
  have hdx2 := contDiffOn_dirDeriv hU hdx1 1
  have hdy1 := contDiffOn_dirDeriv hU hf Complex.I
  have hdy2 := contDiffOn_dirDeriv hU hdy1 Complex.I
  obtain ⟨Mx, hMx⟩ := hK'_comp.exists_bound_of_continuousOn (hdx2.continuousOn.mono hK'_sub)
  obtain ⟨My, hMy⟩ := hK'_comp.exists_bound_of_continuousOn (hdy2.continuousOn.mono hK'_sub)
  let M : ℝ := max 0 (max Mx My)
  have hM : 0 ≤ M := le_max_left _ _
  refine ⟨ρ, hρ, M, hM, fun k hk p hp ↦ ?_⟩
  set η : ℝ := dyadicSide k
  set z : ℂ := dyadicCenter k p
  have hη : 0 < η := dyadicSide_pos k
  have hline_x : ∀ t ∈ Icc (0 : ℝ) η, z + (t : ℂ) * 1 ∈ K' := fun t ht ↦ by
    refine hK'_ball z hp ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans hk
  have hline_y : ∀ t ∈ Icc (0 : ℝ) η, z + (t : ℂ) * Complex.I ∈ K' := fun t ht ↦ by
    refine hK'_ball z hp ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans hk
  have hx := abs_fwd_diff_sub_le hη.le hM
    (fun t ht ↦ hasDerivAt_line_dirDeriv hU hf (hK'_sub (hline_x t ht)))
    (fun t ht ↦ hasDerivAt_line_dirDeriv hU hdx1 (hK'_sub (hline_x t ht)))
    (fun t ht ↦ (hMx _ (hline_x t ht)).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hy := abs_fwd_diff_sub_le hη.le hM
    (fun t ht ↦ hasDerivAt_line_dirDeriv hU hf (hK'_sub (hline_y t ht)))
    (fun t ht ↦ hasDerivAt_line_dirDeriv hU hdy1 (hK'_sub (hline_y t ht)))
    (fun t ht ↦ (hMy _ (hline_y t ht)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hxp : dyadicCenter k (p.1 + 1, p.2) = z + (η : ℂ) * 1 := by
    apply Complex.ext
    · simp [z, η, wCenter_def]; ring
    · simp [z, η, wCenter_def]
  have hyp : dyadicCenter k (p.1, p.2 + 1) = z + (η : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [z, η, wCenter_def]
    · simp [z, η, wCenter_def]; ring
  refine ⟨?_, ?_⟩
  · simpa [discDx_def, hxp, dx1, z] using hx
  · simpa [discDy_def, hyp, dy1, z] using hy

/-- Exact discrete Laplacian of `p ↦ ‖dyadicCenter k p‖²`. -/
public lemma discLap_normSq_dyadicCenter (k : ℕ) (p : ℤ × ℤ) :
    discLap (fun q ↦ ‖dyadicCenter k q‖ ^ 2) p = 4 * (dyadicSide k) ^ 2 := by
  have hnsq : ∀ q : ℤ × ℤ, ‖dyadicCenter k q‖ ^ 2 =
      (((q.1 : ℝ) + 1 / 2) * dyadicSide k) ^ 2 +
        (((q.2 : ℝ) + 1 / 2) * dyadicSide k) ^ 2 := fun q ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [wCenter_def, sq]
  rw [discLap_eq]
  simp only [hnsq, Int.cast_add, Int.cast_sub, Int.cast_one]
  ring


end Complex
