module

public import PaperLib.Analysis.PDE.ParabolicBMO.ParabolicRegularity
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.Average

/-!
# Unit Backward-Cylinder $L^p \to L^\infty$ Parabolic Estimate

This module establishes the cutoff Duhamel representation and off-diagonal Gaussian kernel bounds
on the unit backward parabolic cylinder $Q_1^-(0, 0) = (-1, 0) \times B_1(0)$, culminating in the
unit-scale interior $L^p \to L^\infty$ estimate
`PaperLib.ParabolicBMO.abs_le_interiorHeatConst_mul_unit` for $p > (d + 2) / 2$.

## Main declarations

* `PaperLib.ParabolicBMO.abs_le_interiorHeatConst_mul_unit`: unit backward-cylinder
  $L^p \to L^\infty$ estimate on $(-1/2, 0) \times B_{1/2}(0)$ for classical $C^{2,1}$ solutions of
  $\partial_t w - \kappa \Delta w = f$ on $(-1, 0) \times B_1(0)$.
-/

public section

noncomputable section

namespace PaperLib.ParabolicBMO

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ContDiff Convolution Distributions Gradient Nat NNReal RealInnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

section CutoffsAndKernelBounds

private def stC1 : ℝ := sSup ((fun u : ℝ ↦ |deriv Real.smoothTransition u|) '' Set.Icc 0 1)

private def stC2 : ℝ := sSup ((fun u : ℝ ↦ |deriv (deriv Real.smoothTransition) u|) '' Set.Icc 0 1)

private lemma deriv_smoothTransition_zero_outside {u : ℝ} (hu : u < 0 ∨ 1 < u) :
    deriv Real.smoothTransition u = 0 ∧ deriv (deriv Real.smoothTransition) u = 0 := by
  rcases hu with hu0 | hu1
  · have heq : Real.smoothTransition =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      (gt_mem_nhds hu0).mono fun _ hv ↦ Real.smoothTransition.zero_of_nonpos hv.le
    have hd1 : deriv Real.smoothTransition =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by simpa using heq.deriv
    exact ⟨hd1.self_of_nhds, by simpa using hd1.deriv.self_of_nhds⟩
  · have heq : Real.smoothTransition =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
      (lt_mem_nhds hu1).mono fun _ hv ↦ Real.smoothTransition.one_of_one_le hv.le
    have hd1 : deriv Real.smoothTransition =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by simpa using heq.deriv
    exact ⟨hd1.self_of_nhds, by simpa using hd1.deriv.self_of_nhds⟩

private lemma abs_deriv_smoothTransition_le (u : ℝ) :
    |deriv Real.smoothTransition u| ≤ stC1 := by
  have hc : Continuous fun v : ℝ ↦ |deriv Real.smoothTransition v| :=
    ((Real.smoothTransition.contDiff (n := (2 : ℕ∞))).continuous_deriv (by decide)).abs
  have hbdd : BddAbove ((fun v : ℝ ↦ |deriv Real.smoothTransition v|) '' Set.Icc 0 1) :=
    (isCompact_Icc.image hc).bddAbove
  have h0 : 0 ≤ stC1 := (abs_nonneg _).trans
    (le_csSup hbdd (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩))
  rcases lt_or_ge u 0 with hu0 | hu0
  · simp [(deriv_smoothTransition_zero_outside (Or.inl hu0)).1, h0]
  · rcases le_or_gt u 1 with hu1 | hu1
    · exact le_csSup hbdd (mem_image_of_mem _ ⟨hu0, hu1⟩)
    · simp [(deriv_smoothTransition_zero_outside (Or.inr hu1)).1, h0]

private lemma abs_deriv_deriv_smoothTransition_le (u : ℝ) :
    |deriv (deriv Real.smoothTransition) u| ≤ stC2 := by
  have hcd1 : ContDiff ℝ (1 : ℕ∞) (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (2 : ℕ∞))).deriv'
  have hbdd : BddAbove ((fun v : ℝ ↦ |deriv (deriv Real.smoothTransition) v|) '' Set.Icc 0 1) :=
    (isCompact_Icc.image (hcd1.continuous_deriv le_rfl).abs).bddAbove
  have h0 : 0 ≤ stC2 := (abs_nonneg _).trans
    (le_csSup hbdd (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩))
  rcases lt_or_ge u 0 with hu0 | hu0
  · simp [(deriv_smoothTransition_zero_outside (Or.inl hu0)).2, h0]
  · rcases le_or_gt u 1 with hu1 | hu1
    · exact le_csSup hbdd (mem_image_of_mem _ ⟨hu0, hu1⟩)
    · simp [(deriv_smoothTransition_zero_outside (Or.inr hu1)).2, h0]

private lemma stC1_nonneg : 0 ≤ stC1 := (abs_nonneg _).trans (abs_deriv_smoothTransition_le 0)

private lemma stC2_nonneg : 0 ≤ stC2 := (abs_nonneg _).trans (abs_deriv_deriv_smoothTransition_le 0)

private def temporalCutoff (s : ℝ) : ℝ := Real.smoothTransition (8 * s + 7)

private lemma contDiff_temporalCutoff {k : ℕ∞} : ContDiff ℝ k temporalCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private lemma temporalCutoff_mem_Icc (s : ℝ) : temporalCutoff s ∈ Set.Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma temporalCutoff_eq_zero_of_le {s : ℝ} (hs : s ≤ -7 / 8) : temporalCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma temporalCutoff_eq_one_of_ge {s : ℝ} (hs : -3 / 4 ≤ s) : temporalCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma hasDerivAt_temporalCutoff (s : ℝ) :
    HasDerivAt temporalCutoff (8 * deriv Real.smoothTransition (8 * s + 7)) s := by
  have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero
    (8 * s + 7)).hasDerivAt
  have h2 : HasDerivAt (fun τ : ℝ ↦ 8 * τ + 7) 8 s := by
    simpa using ((hasDerivAt_id s).const_mul (8 : ℝ)).add_const (7 : ℝ)
  exact (h1.comp s h2).congr_deriv (by ring)

private lemma deriv_temporalCutoff_eq_zero_of_gt {s : ℝ} (hs : -3 / 4 < s) :
    deriv temporalCutoff s = 0 := by
  rw [(hasDerivAt_temporalCutoff s).deriv,
    (deriv_smoothTransition_zero_outside (Or.inr (by linarith))).1, mul_zero]

private lemma abs_deriv_temporalCutoff_le (s : ℝ) : |deriv temporalCutoff s| ≤ 8 * stC1 := by
  rw [(hasDerivAt_temporalCutoff s).deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  exact mul_le_mul_of_nonneg_left (abs_deriv_smoothTransition_le _) (by norm_num)

private def radialProfile (r : ℝ) : ℝ := 1 - Real.smoothTransition ((64 / 13) * (r - 9 / 16))

private def spatialCutoff {d : ℕ} (y : Space d) : ℝ := radialProfile (‖y‖ ^ 2)

private lemma contDiff_radialProfile {k : ℕ∞} : ContDiff ℝ k radialProfile :=
  contDiff_const.sub <| Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))

private lemma contDiff_spatialCutoff {d : ℕ} {k : ℕ∞} :
    ContDiff ℝ k (spatialCutoff (d := d)) :=
  (contDiff_radialProfile (k := k)).comp (contDiff_norm_sq ℝ)

private lemma spatialCutoff_mem_Icc {d : ℕ} (y : Space d) : spatialCutoff y ∈ Set.Icc 0 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self 1 (Real.smoothTransition.nonneg _)⟩

private lemma spatialCutoff_eq_one_of_norm_le {d : ℕ} {y : Space d} (hy : ‖y‖ ≤ 3 / 4) :
    spatialCutoff y = 1 := by
  have hsq : ‖y‖ ^ 2 ≤ 9 / 16 := by nlinarith [norm_nonneg y]
  dsimp only [spatialCutoff, radialProfile]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private lemma spatialCutoff_eq_zero_of_norm_ge {d : ℕ} {y : Space d} (hy : 7 / 8 ≤ ‖y‖) :
    spatialCutoff y = 0 := by
  have hsq : 49 / 64 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  dsimp only [spatialCutoff, radialProfile]
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private lemma tsupport_spatialCutoff_subset {d : ℕ} :
    tsupport (spatialCutoff (d := d)) ⊆ Metric.closedBall 0 (7 / 8) := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]; by_contra hlt
  exact hy (spatialCutoff_eq_zero_of_norm_ge (le_of_lt (not_le.mp hlt)))

private lemma hasCompactSupport_spatialCutoff {d : ℕ} :
    HasCompactSupport (spatialCutoff (d := d)) :=
  (isCompact_closedBall 0 (7 / 8)).of_isClosed_subset
    (isClosed_tsupport _) tsupport_spatialCutoff_subset

private lemma hasDerivAt_radialProfile (r : ℝ) :
    HasDerivAt radialProfile
      (-(64 / 13) * deriv Real.smoothTransition ((64 / 13) * (r - 9 / 16))) r := by
  have h1 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((64 / 13) * (r - 9 / 16))) ((64 / 13) * (r - 9 / 16)) :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero _).hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ ↦ (64 / 13) * (u - 9 / 16)) (64 / 13) r := by
    simpa using ((hasDerivAt_id r).sub_const (9 / 16 : ℝ)).const_mul (64 / 13 : ℝ)
  have hcomp := HasDerivAt.comp r h1 h2
  exact ((hasDerivAt_const r (1 : ℝ)).fun_sub hcomp).congr_deriv (by ring)

private lemma deriv_deriv_radialProfile (r : ℝ) :
    deriv (deriv radialProfile) r =
      -(64 / 13) ^ 2 * deriv (deriv Real.smoothTransition) ((64 / 13) * (r - 9 / 16)) := by
  have hd1 : deriv radialProfile =
      fun u ↦ -(64 / 13) * deriv Real.smoothTransition ((64 / 13) * (u - 9 / 16)) :=
    funext fun u ↦ (hasDerivAt_radialProfile u).deriv
  have hcd1 : ContDiff ℝ (1 : ℕ∞) (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (2 : ℕ∞))).deriv'
  have h1 : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) ((64 / 13) * (r - 9 / 16)))
      ((64 / 13) * (r - 9 / 16)) :=
    (hcd1.differentiable one_ne_zero _).hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ ↦ (64 / 13) * (u - 9 / 16)) (64 / 13) r := by
    simpa using ((hasDerivAt_id r).sub_const (9 / 16 : ℝ)).const_mul (64 / 13 : ℝ)
  have hcomp := (HasDerivAt.comp r h1 h2).const_mul (-(64 / 13 : ℝ))
  have hd2 : deriv radialProfile =
      fun y ↦ -(64 / 13) * (deriv Real.smoothTransition ∘ fun u ↦ (64 / 13) * (u - 9 / 16)) y :=
    hd1
  rw [hd2, hcomp.deriv]; ring

private lemma gradient_spatialCutoff_eq {d : ℕ} (y : Space d) :
    ∇ spatialCutoff y = (2 * deriv radialProfile (‖y‖ ^ 2)) • y := by
  have hfd : HasFDerivAt spatialCutoff
      (deriv radialProfile (‖y‖ ^ 2) • (2 • innerSL ℝ y)) y :=
    ((contDiff_radialProfile (k := (1 : ℕ∞))).differentiable one_ne_zero (‖y‖ ^ 2)
      ).hasDerivAt.comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hfd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, conj_trivial]; ring

private lemma gradient_and_laplacian_spatialCutoff_zero_of_norm_lt {d : ℕ}
    {y : Space d} (hy : ‖y‖ < 3 / 4) :
    ∇ spatialCutoff y = 0 ∧ (Δ (spatialCutoff (d := d))) y = 0 := by
  have heq : spatialCutoff =ᶠ[𝓝 y] fun _ : Space d ↦ (1 : ℝ) :=
    eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hy)
      fun _ hz ↦ spatialCutoff_eq_one_of_norm_le hz.le
  exact ⟨by rw [gradient, heq.fderiv_eq, fderiv_const_apply, map_zero],
    by rw [(laplacian_congr_nhds heq).eq_of_nhds, laplacian_const]; rfl⟩

private lemma gradient_and_laplacian_spatialCutoff_zero_of_norm_gt {d : ℕ}
    {y : Space d} (hy : 7 / 8 < ‖y‖) :
    ∇ spatialCutoff y = 0 ∧ (Δ (spatialCutoff (d := d))) y = 0 := by
  have heq : spatialCutoff =ᶠ[𝓝 y] fun _ : Space d ↦ (0 : ℝ) :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hy)
      fun _ hz ↦ spatialCutoff_eq_zero_of_norm_ge hz.le
  exact ⟨by rw [gradient, heq.fderiv_eq, fderiv_const_apply, map_zero],
    by rw [(laplacian_congr_nhds heq).eq_of_nhds, laplacian_const]; rfl⟩

private lemma norm_gradient_spatialCutoff_le {d : ℕ} (y : Space d) :
    ‖∇ spatialCutoff y‖ ≤ 2 * (64 / 13) * stC1 := by
  have h0 := stC1_nonneg
  rcases lt_or_ge (7 / 8) ‖y‖ with hy_gt | hy_le
  · rw [(gradient_and_laplacian_spatialCutoff_zero_of_norm_gt hy_gt).1, norm_zero]
    positivity
  · rw [gradient_spatialCutoff_eq, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), (hasDerivAt_radialProfile _).deriv, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 64 / 13)]
    have hy1 : ‖y‖ ≤ 1 := hy_le.trans (by norm_num)
    calc 2 * (64 / 13 * |deriv Real.smoothTransition _|) * ‖y‖
        ≤ 2 * (64 / 13 * stC1) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (abs_deriv_smoothTransition_le _) (by norm_num)) zero_le_two)
            hy1 (norm_nonneg _) (by positivity)
      _ = 2 * (64 / 13) * stC1 := by ring

private lemma abs_laplacian_spatialCutoff_le {d : ℕ} (y : Space d) :
    |(Δ (spatialCutoff (d := d))) y| ≤
      4 * (64 / 13) ^ 2 * stC2 + 2 * (d : ℝ) * (64 / 13) * stC1 := by
  have h1 := stC1_nonneg; have h2 := stC2_nonneg
  rcases lt_or_ge (7 / 8) ‖y‖ with hy_gt | hy_le
  · rw [(gradient_and_laplacian_spatialCutoff_zero_of_norm_gt hy_gt).2, abs_zero]; positivity
  · have hρ2 : ContDiff ℝ 2 radialProfile := (contDiff_radialProfile (k := (2 : ℕ∞))).of_le le_rfl
    have hΔ : (Δ (spatialCutoff (d := d))) y =
        4 * ‖y‖ ^ 2 * deriv (deriv radialProfile) (‖y‖ ^ 2) +
          2 * (d : ℝ) * deriv radialProfile (‖y‖ ^ 2) := by
      rw [show (spatialCutoff : Space d → ℝ) = fun z ↦ radialProfile (‖z‖ ^ 2) from rfl,
        hρ2.laplacian_comp_norm_sq y, finrank_euclideanSpace_fin]
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    rw [hΔ]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg _),
        deriv_deriv_radialProfile, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < (64 / 13) ^ 2)]
      calc 4 * ‖y‖ ^ 2 * ((64 / 13) ^ 2 * |deriv (deriv Real.smoothTransition) _|)
          ≤ 4 * 1 * ((64 / 13) ^ 2 * stC2) := by
            gcongr; exact abs_deriv_deriv_smoothTransition_le _
        _ = 4 * (64 / 13) ^ 2 * stC2 := by ring
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (Nat.cast_nonneg d), (hasDerivAt_radialProfile _).deriv, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 64 / 13)]
      calc 2 * (d : ℝ) * (64 / 13 * |deriv Real.smoothTransition _|)
          ≤ 2 * (d : ℝ) * (64 / 13 * stC1) := by gcongr; exact abs_deriv_smoothTransition_le _
        _ = 2 * (d : ℝ) * (64 / 13) * stC1 := by ring

private lemma continuousOn_heatKernel {d : ℕ} :
    ContinuousOn (fun p : ℝ × Space d ↦ TauCeti.heatKernel p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rw [show (fun p : ℝ × Space d ↦ TauCeti.heatKernel p.1 p.2) = fun p ↦
      (4 * π * p.1) ^ (-(finrank ℝ (Space d) : ℝ) / 2) * exp (-‖p.2‖ ^ 2 / (4 * p.1)) from
      funext fun p ↦ TauCeti.heatKernel_apply p.1 p.2]
  have h1 : ContinuousOn (fun p : ℝ × Space d ↦
      (4 * π * p.1) ^ (-(finrank ℝ (Space d) : ℝ) / 2)) (Ioi 0 ×ˢ univ) :=
    (continuous_const.mul continuous_fst).continuousOn.rpow_const fun p hp ↦ by
      have hτ : 0 < p.1 := (mem_prod.mp hp).1
      exact Or.inl (mul_pos (mul_pos (by norm_num) pi_pos) hτ).ne'
  have h2 : ContinuousOn (fun p : ℝ × Space d ↦ exp (-‖p.2‖ ^ 2 / (4 * p.1))) (Ioi 0 ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn <| (continuous_snd.norm.pow 2).neg.continuousOn.div
      (continuous_const.mul continuous_fst).continuousOn fun p hp ↦ by
        have hτ : 0 < p.1 := (mem_prod.mp hp).1
        exact (mul_pos (by norm_num) hτ).ne'
  exact h1.mul h2

private lemma continuousOn_heatKernel_slab {d : ℕ} {s₀ t δ κ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (x : Space d) :
    ContinuousOn (fun p : ℝ × Space d ↦ TauCeti.heatKernel (κ * (t + δ - p.1)) (x - p.2))
      (Icc s₀ t ×ˢ univ) :=
  continuousOn_heatKernel.comp
    ((continuous_const.mul (continuous_const.sub continuous_fst)).prodMk
      (continuous_const.sub continuous_snd)).continuousOn
    fun p hp ↦ by
      have hs : p.1 ∈ Icc s₀ t := (mem_prod.mp hp).1
      exact ⟨mul_pos hκ (by dsimp; linarith [hs.2]), mem_univ _⟩

private lemma laplacian_heatKernel_sub {d : ℕ} (τ : ℝ) (x y : Space d) :
    (Δ (fun z : Space d ↦ TauCeti.heatKernel τ (x - z))) y =
      (Δ (TauCeti.heatKernel τ : Space d → ℝ)) (x - y) := by
  let e : Space d ≃ᵃⁱ[ℝ] Space d :=
    (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ x)
  have he : ∀ z, e z = x - z := fun z ↦ by simp [e, vadd_eq_add, sub_eq_add_neg, add_comm]
  rw [show (fun z ↦ TauCeti.heatKernel τ (x - z)) = (TauCeti.heatKernel τ : Space d → ℝ) ∘ e from
      funext fun z ↦ by simp [he],
    TauCeti.laplacian_comp_affineIsometryEquiv_right e]
  simp [he]

private lemma inner_gradient_heatKernel_sub {d : ℕ} (τ : ℝ) (x y v : Space d) :
    ⟪∇ (fun z : Space d ↦ TauCeti.heatKernel τ (x - z)) y, v⟫_ℝ =
      -fderiv ℝ (TauCeti.heatKernel τ : Space d → ℝ) (x - y) v := by
  rw [inner_gradient_left]
  have hsub : HasFDerivAt (fun z : Space d ↦ x - z) (-ContinuousLinearMap.id ℝ (Space d)) y := by
    simpa using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
  have hc := (((TauCeti.contDiff_heatKernel (k := 2) τ).differentiable (by norm_num) (x - y)
    ).hasFDerivAt).comp y hsub
  change fderiv ℝ ((TauCeti.heatKernel τ : Space d → ℝ) ∘ HSub.hSub x) y v = _
  rw [hc.fderiv]; simp

private lemma fderiv_heatKernel_apply {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (z w : Space d) :
    fderiv ℝ (TauCeti.heatKernel τ : Space d → ℝ) z w =
      -(⟪z, w⟫_ℝ / (2 * τ)) * TauCeti.heatKernel τ z := by
  have h1 : HasFDerivAt (fun u : Space d ↦ -‖u‖ ^ 2 / (4 * τ))
      ((-(2 * τ)⁻¹) • innerSL ℝ z) z := by
    rw [show (fun u : Space d ↦ -‖u‖ ^ 2 / (4 * τ)) = fun u ↦ (4 * τ)⁻¹ * -(‖u‖ ^ 2) from
        funext fun _ ↦ by ring]
    refine (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).neg.const_mul (4 * τ)⁻¹).congr_fderiv ?_
    ext u; simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hτ.ne']; ring
  have hK : HasFDerivAt (TauCeti.heatKernel τ : Space d → ℝ)
      ((TauCeti.heatKernel τ z) • ((-(2 * τ)⁻¹) • innerSL ℝ z)) z := by
    rw [show (TauCeti.heatKernel τ : Space d → ℝ) = fun u ↦
        (4 * π * τ) ^ (-(finrank ℝ (Space d) : ℝ) / 2) * exp (-‖u‖ ^ 2 / (4 * τ)) from
        funext (TauCeti.heatKernel_apply τ)]
    refine (h1.exp.const_mul _).congr_fderiv ?_
    ext u; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  rw [hK.fderiv]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

private lemma rpow_inv_and_pow_exp_le {d k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {z : Space d} (hz : 1 / 4 ≤ ‖z‖) :
    (τ⁻¹) ^ ((d : ℝ) / 2) ≤ (64 : ℝ) ^ d * (1 + ‖z‖ ^ 2 / (4 * τ)) ^ d ∧
      (1 + ‖z‖ ^ 2 / (4 * τ)) ^ k * exp (-(‖z‖ ^ 2 / (4 * τ))) ≤ (k ! : ℝ) * exp 1 := by
  let u : ℝ := ‖z‖ ^ 2 / (4 * τ)
  have hu_pos : 0 < u := div_pos (by nlinarith) (by positivity)
  have hinv_le : τ⁻¹ ≤ 64 * (1 + u) := by
    have : 64 * (‖z‖ ^ 2 / (4 * τ)) * τ = 16 * ‖z‖ ^ 2 := by field_simp [hτ.ne']; ring
    have h1 : 1 ≤ 64 * u * τ := by dsimp only [u]; nlinarith
    have h2 : τ⁻¹ ≤ 64 * u := (inv_le_iff_one_le_mul₀' hτ).mpr (by linarith)
    linarith
  refine ⟨?_, ?_⟩
  · calc (τ⁻¹) ^ ((d : ℝ) / 2)
        ≤ (64 * (1 + u)) ^ ((d : ℝ) / 2) :=
          rpow_le_rpow (inv_nonneg.mpr hτ.le) hinv_le (by positivity)
      _ ≤ (64 * (1 + u)) ^ (d : ℝ) :=
          rpow_le_rpow_of_exponent_le (by linarith) (half_le_self (Nat.cast_nonneg d))
      _ = (64 : ℝ) ^ d * (1 + u) ^ d := by rw [rpow_natCast, mul_pow]
  · have hfac := (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp (1 + u) (by linarith) k)
    calc (1 + u) ^ k * exp (-u)
        ≤ (exp (1 + u) * (k ! : ℝ)) * exp (-u) := mul_le_mul_of_nonneg_right hfac (exp_pos _).le
      _ = (k ! : ℝ) * (exp (1 + u) * exp (-u)) := by ring
      _ = (k ! : ℝ) * exp 1 := by rw [← exp_add, add_neg_cancel_right]

private lemma heatKernel_le_of_norm_ge {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {z : Space d} (hz : 1 / 4 ≤ ‖z‖) :
    TauCeti.heatKernel τ z ≤ (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * (d ! : ℝ) * Real.exp 1 := by
  obtain ⟨hrpow, hpow_exp⟩ := rpow_inv_and_pow_exp_le (k := d) hτ hz
  have hconst : (4 * π * τ) ^ (-(d : ℝ) / 2) =
      (4 * π) ^ (-(d : ℝ) / 2) * (τ⁻¹) ^ ((d : ℝ) / 2) := by
    rw [mul_rpow (by positivity) hτ.le]; congr 1; rw [neg_div, rpow_neg hτ.le, inv_rpow hτ.le]
  let u : ℝ := ‖z‖ ^ 2 / (4 * τ)
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    show -‖z‖ ^ 2 / (4 * τ) = -u by dsimp [u]; ring, hconst]
  calc (4 * π) ^ (-(d : ℝ) / 2) * (τ⁻¹) ^ ((d : ℝ) / 2) * exp (-u)
      ≤ (4 * π) ^ (-(d : ℝ) / 2) * ((64 : ℝ) ^ d * (1 + u) ^ d) * exp (-u) := by gcongr
    _ = (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * ((1 + u) ^ d * exp (-u)) := by ring
    _ ≤ (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * ((d ! : ℝ) * exp 1) := by gcongr
    _ = (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * (d ! : ℝ) * exp 1 := by ring

private lemma abs_fderiv_heatKernel_le_of_norm_ge {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {z v : Space d} (hz : 1 / 4 ≤ ‖z‖) :
    |fderiv ℝ (TauCeti.heatKernel τ : Space d → ℝ) z v| ≤
      8 * (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * ((d + 1)! : ℝ) * Real.exp 1 * ‖v‖ := by
  obtain ⟨hrpow, hpow_exp⟩ := rpow_inv_and_pow_exp_le (k := d + 1) hτ hz
  let u : ℝ := ‖z‖ ^ 2 / (4 * τ)
  have hu_nn : 0 ≤ u := div_nonneg (sq_nonneg _) (by positivity)
  have hquot_le : ‖z‖ / (2 * τ) ≤ 8 * (1 + u) := by
    have hz_sq : ‖z‖ ≤ 4 * ‖z‖ ^ 2 := by nlinarith
    calc ‖z‖ / (2 * τ) ≤ (4 * ‖z‖ ^ 2) / (2 * τ) := by gcongr
      _ = 8 * u := by dsimp only [u]; field_simp [hτ.ne']; ring
      _ ≤ 8 * (1 + u) := by linarith
  have hconst : (4 * π * τ) ^ (-(d : ℝ) / 2) =
      (4 * π) ^ (-(d : ℝ) / 2) * (τ⁻¹) ^ ((d : ℝ) / 2) := by
    rw [mul_rpow (by positivity) hτ.le]; congr 1; rw [neg_div, rpow_neg hτ.le, inv_rpow hτ.le]
  rw [fderiv_heatKernel_apply hτ z v, abs_mul, abs_neg, abs_div,
    abs_of_pos (by positivity : 0 < 2 * τ), abs_of_pos (TauCeti.heatKernel_pos hτ z)]
  have hcs : |⟪z, v⟫_ℝ| / (2 * τ) ≤ (‖z‖ / (2 * τ)) * ‖v‖ := by
    rw [← mul_div_right_comm]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm z v) (by positivity)
  calc |⟪z, v⟫_ℝ| / (2 * τ) * TauCeti.heatKernel τ z
      ≤ ((‖z‖ / (2 * τ)) * ‖v‖) * TauCeti.heatKernel τ z :=
        mul_le_mul_of_nonneg_right hcs (TauCeti.heatKernel_pos hτ z).le
    _ ≤ (8 * (1 + u) * ‖v‖) *
          ((4 * π) ^ (-(d : ℝ) / 2) * ((64 : ℝ) ^ d * (1 + u) ^ d) * exp (-u)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hquot_le (norm_nonneg v)) ?_
          (TauCeti.heatKernel_pos hτ z).le (by positivity)
        rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
          show -‖z‖ ^ 2 / (4 * τ) = -u by dsimp [u]; ring, hconst]
        gcongr
    _ = 8 * (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * ((1 + u) ^ (d + 1) * exp (-u)) * ‖v‖ := by
        rw [pow_succ]; ring
    _ ≤ 8 * (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * (((d + 1)! : ℝ) * exp 1) * ‖v‖ := by gcongr
    _ = 8 * (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * ((d + 1)! : ℝ) * exp 1 * ‖v‖ := by ring

end CutoffsAndKernelBounds

section UnitCylinderEstimate

private abbrev unitCyl (d : ℕ) : Set (ℝ × Space d) := Set.Ioo (-1) 0 ×ˢ Metric.ball 0 1

private lemma setAverage_nonneg_of_nonneg {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ⨍ x in s, f x ∂μ := by
  rw [setAverage_eq]; exact smul_nonneg (by positivity) (integral_nonneg hf)

private lemma continuous_and_integrable_of_zero_outside {d : ℕ} {H g : Space d → ℝ}
    (hH : Continuous H) (hH0 : ∀ y, 7 / 8 < ‖y‖ → H y = 0)
    (hg : ContinuousOn g (Metric.ball 0 1)) :
    Continuous (fun y ↦ H y * g y) ∧ Integrable (fun y ↦ H y * g y) := by
  have hcont : Continuous fun y ↦ H y * g y := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ Metric.ball (0 : Space d) 1
    · exact hH.continuousAt.mul (hg.continuousAt (isOpen_ball.mem_nhds hy))
    · have hy_gt : (7 / 8 : ℝ) < ‖y‖ := by rw [mem_ball_zero_iff, not_lt] at hy; linarith
      refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy_gt] with z hz
      simp [hH0 z hz]
  have hcs : HasCompactSupport fun y ↦ H y * g y := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (7 / 8))
      fun y hy ↦ ?_
    rw [Function.mem_support] at hy; rw [mem_closedBall_zero_iff]
    by_contra hlt; exact hy (by simp [hH0 y (not_le.mp hlt)])
  exact ⟨hcont, hcont.integrable_of_hasCompactSupport hcs⟩

private lemma continuousOn_slab_of_zero_outside {d : ℕ} {s₀ t : ℝ} (hs₀ : -1 < s₀) (ht : t < 0)
    {H G : ℝ × Space d → ℝ} (hH : ContinuousOn H (Set.Icc s₀ t ×ˢ Set.univ))
    (hH0 : ∀ p ∈ Set.Icc s₀ t ×ˢ Set.univ, 7 / 8 < ‖p.2‖ → H p = 0)
    (hG : ContinuousOn G (unitCyl d)) :
    ContinuousOn (fun p ↦ H p * G p) (Set.Icc s₀ t ×ˢ Set.univ) := by
  intro p hp
  by_cases hy : p.2 ∈ Metric.ball (0 : Space d) 1
  · exact (hH p hp).mul <| (hG.continuousAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
      ⟨⟨hs₀.trans_le hp.1.1, hp.1.2.trans_lt ht⟩, hy⟩)).continuousWithinAt
  · have hy_gt : (7 / 8 : ℝ) < ‖p.2‖ := by rw [mem_ball_zero_iff, not_lt] at hy; linarith
    have hopen : IsOpen {q : ℝ × Space d | (7 / 8 : ℝ) < ‖q.2‖} :=
      isOpen_lt continuous_const continuous_snd.norm
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
      (by simp [hH0 p hp hy_gt])
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hy_gt), self_mem_nhdsWithin] with q hq1 hq2
    simp [hH0 q hq2 hq1]

private lemma continuousOn_cutoff_integral {d : ℕ} {s₀ t : ℝ} (hs₀ : -1 < s₀) (ht : t < 0)
    {H G : ℝ × Space d → ℝ} (hH : ContinuousOn H (Set.Icc s₀ t ×ˢ Set.univ))
    (hH0 : ∀ p ∈ Set.Icc s₀ t ×ˢ Set.univ, 7 / 8 < ‖p.2‖ → H p = 0)
    (hG : ContinuousOn G (unitCyl d)) :
    ContinuousOn (fun s ↦ ∫ y, H (s, y) * G (s, y)) (Set.Icc s₀ t) := by
  let K : Set (Space d) := Metric.closedBall 0 (7 / 8)
  have hf := continuousOn_slab_of_zero_outside hs₀ ht hH hH0 hG
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space d) (7 / 8))
    ).exists_bound_of_continuousOn (hf.mono (Set.prod_mono Subset.rfl (subset_univ K)))
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated (bound := K.indicator fun _ ↦ max B 0)
    (fun s ↦ (hf.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨s.2, mem_univ y⟩).aestronglyMeasurable) (fun s ↦ ae_of_all _ fun y ↦ ?_)
    (IntegrableOn.integrable_indicator (integrableOn_const measure_closedBall_lt_top.ne)
      isClosed_closedBall.measurableSet)
    (ae_of_all _ fun y ↦ continuousOn_iff_continuous_domRestrict.mp
      (hf.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ y⟩))
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]; exact (hB (s.1, y) ⟨s.2, hy⟩).trans (le_max_left _ _)
  · have hy_gt : 7 / 8 < ‖y‖ := not_le.mp (by simpa [K, mem_closedBall_zero_iff] using hy)
    rw [indicator_of_notMem hy, hH0 (s.1, y) ⟨s.2, mem_univ y⟩ hy_gt, zero_mul, norm_zero]

private lemma unit_slice_green_eq {d : ℕ} {κ τ s : ℝ} {w f : ℝ → Space d → ℝ}
    (hw_c2 : ContDiffOn ℝ 2 (w s) (Metric.ball 0 1))
    (hf_cont : ContinuousOn (f s) (Metric.ball 0 1))
    (hpde_s : ∀ y ∈ Metric.ball (0 : Space d) 1,
      deriv (fun r ↦ w r y) s - κ * (Δ (w s)) y = f s y)
    (x : Space d) :
    ∫ y, (-κ * (Δ (TauCeti.heatKernel τ : Space d → ℝ)) (x - y) * temporalCutoff s * w s y +
        TauCeti.heatKernel τ (x - y) * deriv temporalCutoff s * w s y +
        TauCeti.heatKernel τ (x - y) * temporalCutoff s * deriv (fun r ↦ w r y) s) *
        spatialCutoff y =
      (∫ y, TauCeti.heatKernel τ (x - y) * (temporalCutoff s * spatialCutoff y) * f s y) +
      (∫ y, TauCeti.heatKernel τ (x - y) * (deriv temporalCutoff s * spatialCutoff y) * w s y) +
      κ * temporalCutoff s * ∫ y,
        (TauCeti.heatKernel τ (x - y) * (Δ (spatialCutoff (d := d))) y -
          2 * fderiv ℝ (TauCeti.heatKernel τ) (x - y) (∇ spatialCutoff y)) * w s y := by
  let kfun : Space d → ℝ := fun y ↦ TauCeti.heatKernel τ (x - y)
  have hk_cd : ContDiff ℝ ∞ kfun :=
    (TauCeti.contDiff_heatKernel (k := ∞) τ).comp (contDiff_const.sub contDiff_id)
  have hβ_cont : Continuous (spatialCutoff (d := d)) := (contDiff_spatialCutoff (k := 0)).continuous
  have hws_cont : ContinuousOn (w s) (Metric.ball 0 1) := hw_c2.continuousOn
  let Ω : TopologicalSpace.Opens (Space d) := ⟨Metric.ball 0 1, isOpen_ball⟩
  have htsupp_φ : tsupport (fun z : Space d ↦ kfun z * spatialCutoff z) ⊆ (Ω : Set (Space d)) :=
    Subset.trans (tsupport_mul_subset_right (f := kfun) (g := spatialCutoff))
      (Subset.trans tsupport_spatialCutoff_subset (Metric.closedBall_subset_ball (by norm_num)))
  let testFun : TestFunction Ω ℝ ⊤ :=
    ⟨fun z ↦ kfun z * spatialCutoff z,
      (hk_cd.mul (contDiff_spatialCutoff (k := ⊤))).of_le (by simp),
      hasCompactSupport_spatialCutoff.mul_left, htsupp_φ⟩
  have hgreen : ∫ y, (Δ (fun z ↦ kfun z * spatialCutoff z)) y * w s y =
      ∫ y, (kfun y * spatialCutoff y) * (Δ (w s)) y := by
    simpa [testFun, smul_eq_mul] using
      hw_c2.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) testFun
  have hleib : ∀ y, (Δ (fun z ↦ kfun z * spatialCutoff z)) y =
      (Δ (TauCeti.heatKernel τ : Space d → ℝ)) (x - y) * spatialCutoff y +
        (kfun y * (Δ (spatialCutoff (d := d))) y -
          2 * fderiv ℝ (TauCeti.heatKernel τ) (x - y) (∇ spatialCutoff y)) := fun y ↦ by
    rw [((hk_cd.of_le (by simp)).contDiffAt (x := y)).laplacian_fun_mul
      (((contDiff_spatialCutoff (d := d) (k := ⊤)).of_le (by simp)).contDiffAt (x := y)),
      laplacian_heatKernel_sub τ x y, inner_gradient_heatKernel_sub]; ring
  have hint_KΔ := (continuous_and_integrable_of_zero_outside
    (H := fun y ↦ kfun y * spatialCutoff y) (hk_cd.continuous.mul hβ_cont)
    (fun y hy ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hy.le])
    (hw_c2.continuousOn_laplacian isOpen_ball)).2
  have hint_Kf := (continuous_and_integrable_of_zero_outside
    (H := fun y ↦ kfun y * (temporalCutoff s * spatialCutoff y))
    (hk_cd.continuous.mul (continuous_const.mul hβ_cont))
    (fun y hy ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hy.le]) hf_cont).2
  have hint_Jt := (continuous_and_integrable_of_zero_outside
    (H := fun y ↦ kfun y * (deriv temporalCutoff s * spatialCutoff y))
    (hk_cd.continuous.mul (continuous_const.mul hβ_cont))
    (fun y hy ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hy.le]) hws_cont).2
  have hint_ΔKw := (continuous_and_integrable_of_zero_outside
    (H := fun y ↦ (Δ (TauCeti.heatKernel τ : Space d → ℝ)) (x - y) * spatialCutoff y)
    (((TauCeti.contDiff_heatKernel (k := 2) τ).continuous_laplacian.comp
      ((continuous_const (y := x)).sub continuous_id)).mul hβ_cont)
    (fun y hy ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hy.le]) hws_cont).2
  have hint_comm : Integrable fun y ↦
      (kfun y * (Δ (spatialCutoff (d := d))) y -
        2 * fderiv ℝ (TauCeti.heatKernel τ) (x - y) (∇ spatialCutoff y)) * w s y := by
    have hfd_c : Continuous fun y : Space d ↦
        fderiv ℝ (TauCeti.heatKernel τ) (x - y) (∇ spatialCutoff y) :=
      (((TauCeti.contDiff_heatKernel (k := 2) τ).continuous_fderiv (by norm_num)).comp
        (continuous_const.sub continuous_id)).clm_apply
        ((InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp
          ((contDiff_spatialCutoff (d := d) (k := ⊤)).continuous_fderiv (by simp)))
    exact (continuous_and_integrable_of_zero_outside
      (H := fun y ↦ kfun y * (Δ (spatialCutoff (d := d))) y -
        2 * fderiv ℝ (TauCeti.heatKernel τ) (x - y) (∇ spatialCutoff y))
      ((hk_cd.continuous.mul (contDiff_spatialCutoff (d := d) (k := 2)).continuous_laplacian).sub
        (continuous_const.mul hfd_c))
      (fun y hy ↦ by
        have hz := gradient_and_laplacian_spatialCutoff_zero_of_norm_gt hy; simp [hz.1, hz.2])
      hws_cont).2
  have hgreen_split : ∫ y, (kfun y * spatialCutoff y) * (Δ (w s)) y =
      (∫ y, (Δ (TauCeti.heatKernel τ : Space d → ℝ)) (x - y) * spatialCutoff y * w s y) +
      ∫ y, (kfun y * (Δ (spatialCutoff (d := d))) y -
        2 * fderiv ℝ (TauCeti.heatKernel τ) (x - y) (∇ spatialCutoff y)) * w s y := by
    rw [← hgreen]
    have hlhs : (∫ y, (Δ (fun z ↦ kfun z * spatialCutoff z)) y * w s y) =
        ∫ y, ((Δ (TauCeti.heatKernel τ : Space d → ℝ)) (x - y) * spatialCutoff y * w s y +
          (kfun y * (Δ (spatialCutoff (d := d))) y -
            2 * fderiv ℝ (TauCeti.heatKernel τ) (x - y) (∇ spatialCutoff y)) * w s y) :=
      integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hleib y]; ring)
    rw [hlhs, integral_add hint_ΔKw hint_comm]
  have hpoint : ∀ y : Space d,
      (-κ * (Δ (TauCeti.heatKernel τ : Space d → ℝ)) (x - y) * temporalCutoff s * w s y +
        TauCeti.heatKernel τ (x - y) * deriv temporalCutoff s * w s y +
        TauCeti.heatKernel τ (x - y) * temporalCutoff s * deriv (fun r ↦ w r y) s) *
        spatialCutoff y =
      ((-κ * temporalCutoff s) *
        ((Δ (TauCeti.heatKernel τ : Space d → ℝ)) (x - y) * spatialCutoff y * w s y) +
        (kfun y * (deriv temporalCutoff s * spatialCutoff y) * w s y)) +
      ((κ * temporalCutoff s) * ((kfun y * spatialCutoff y) * (Δ (w s)) y) +
        kfun y * (temporalCutoff s * spatialCutoff y) * f s y) := fun y ↦ by
    by_cases hy : y ∈ Metric.ball (0 : Space d) 1
    · have hdt_eq : deriv (fun r ↦ w r y) s = κ * (Δ (w s)) y + f s y := by linarith [hpde_s y hy]
      dsimp only [kfun]; rw [hdt_eq]; ring
    · have hy_gt : 7 / 8 < ‖y‖ := by rw [mem_ball_zero_iff, not_lt] at hy; linarith
      dsimp only [kfun]; simp [spatialCutoff_eq_zero_of_norm_ge hy_gt.le]
  have hint_left : Integrable fun y ↦
      (-κ * temporalCutoff s) *
        ((Δ (TauCeti.heatKernel τ : Space d → ℝ)) (x - y) * spatialCutoff y * w s y) +
      (kfun y * (deriv temporalCutoff s * spatialCutoff y) * w s y) :=
    (hint_ΔKw.const_mul (-κ * temporalCutoff s)).add hint_Jt
  have hint_right : Integrable fun y ↦
      (κ * temporalCutoff s) * ((kfun y * spatialCutoff y) * (Δ (w s)) y) +
      kfun y * (temporalCutoff s * spatialCutoff y) * f s y :=
    (hint_KΔ.const_mul (κ * temporalCutoff s)).add hint_Kf
  rw [integral_congr_ae (ae_of_all _ hpoint), integral_add hint_left hint_right,
    integral_add (hint_ΔKw.const_mul (-κ * temporalCutoff s)) hint_Jt,
    integral_add (hint_KΔ.const_mul (κ * temporalCutoff s)) hint_Kf,
    integral_const_mul, integral_const_mul, hgreen_split]
  dsimp only [kfun]; ring

private lemma hasDerivAt_duhamel_integrand {d : ℕ} {κ t δ σ : ℝ} {x y : Space d}
    {w : ℝ → Space d → ℝ} (hτ : 0 < κ * (t + δ - σ))
    (hw_d : DifferentiableAt ℝ (fun r ↦ w r y) σ) :
    HasDerivAt (fun τ ↦ (TauCeti.heatKernel (κ * (t + δ - τ)) (x - y) *
      (temporalCutoff τ * spatialCutoff y)) * w τ y)
      ((-κ * (Δ (TauCeti.heatKernel (κ * (t + δ - σ)) : Space d → ℝ)) (x - y) *
          temporalCutoff σ * w σ y +
        TauCeti.heatKernel (κ * (t + δ - σ)) (x - y) * deriv temporalCutoff σ * w σ y +
        TauCeti.heatKernel (κ * (t + δ - σ)) (x - y) * temporalCutoff σ *
          deriv (fun r ↦ w r y) σ) * spatialCutoff y) σ := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ κ * (t + δ - τ)) (-κ) σ := by
    simpa using ((hasDerivAt_const σ (t + δ)).fun_sub (hasDerivAt_id σ)).const_mul κ
  have hK_d := HasDerivAt.comp σ (TauCeti.hasDerivAt_heatKernel (E := Space d) hτ (x - y)) hlin
  have hαβ_d := (hasDerivAt_temporalCutoff σ).differentiableAt.hasDerivAt.mul_const
    (spatialCutoff y)
  exact ((hK_d.fun_mul hαβ_d).fun_mul hw_d.hasDerivAt).congr_deriv
    (by dsimp only [Function.comp_apply]; ring)

private lemma hasDerivAt_cutoff_integral {d : ℕ} {κ s₀ t δ s : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hs₀_gt : -1 < s₀) (ht : t < 0) (hs : s ∈ Set.Ioo s₀ t)
    {w : ℝ → Space d → ℝ} (hw_reg : IsParabolicC21On w (unitCyl d)) (x : Space d)
    (hg'_cont : ContinuousOn
      (fun p : ℝ × Space d ↦
        (-κ * (Δ (TauCeti.heatKernel (κ * (t + δ - p.1)) : Space d → ℝ)) (x - p.2) *
            temporalCutoff p.1 * w p.1 p.2 +
          TauCeti.heatKernel (κ * (t + δ - p.1)) (x - p.2) * deriv temporalCutoff p.1 * w p.1 p.2 +
          TauCeti.heatKernel (κ * (t + δ - p.1)) (x - p.2) * temporalCutoff p.1 *
            deriv (fun r ↦ w r p.2) p.1) * spatialCutoff p.2)
      (Set.Icc s₀ t ×ˢ Set.univ)) :
    HasDerivAt
      (fun σ ↦ ∫ y, (TauCeti.heatKernel (κ * (t + δ - σ)) (x - y) *
        (temporalCutoff σ * spatialCutoff y)) * w σ y)
      (∫ y, (-κ * (Δ (TauCeti.heatKernel (κ * (t + δ - s)) : Space d → ℝ)) (x - y) *
          temporalCutoff s * w s y +
        TauCeti.heatKernel (κ * (t + δ - s)) (x - y) * deriv temporalCutoff s * w s y +
        TauCeti.heatKernel (κ * (t + δ - s)) (x - y) * temporalCutoff s *
          deriv (fun r ↦ w r y) s) * spatialCutoff y) s := by
  let Kset : Set (Space d) := Metric.closedBall 0 (7 / 8)
  have hβ_cont : Continuous (spatialCutoff (d := d)) := (contDiff_spatialCutoff (k := 0)).continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space d) (7 / 8))
    ).exists_bound_of_continuousOn (hg'_cont.mono (Set.prod_mono Subset.rfl (subset_univ Kset)))
  have hmem_nhds : Icc s₀ t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun σ y ↦ (TauCeti.heatKernel (κ * (t + δ - σ)) (x - y) *
      (temporalCutoff σ * spatialCutoff y)) * w σ y)
    (F' := fun σ y ↦
      (-κ * (Δ (TauCeti.heatKernel (κ * (t + δ - σ)) : Space d → ℝ)) (x - y) *
          temporalCutoff σ * w σ y +
        TauCeti.heatKernel (κ * (t + δ - σ)) (x - y) * deriv temporalCutoff σ * w σ y +
        TauCeti.heatKernel (κ * (t + δ - σ)) (x - y) * temporalCutoff σ *
          deriv (fun r ↦ w r y) σ) * spatialCutoff y)
    (bound := Kset.indicator fun _ : Space d ↦ max B 0) hmem_nhds ?_ ?_ ?_ ?_
    (IntegrableOn.integrable_indicator
      (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := (0 : Space d))).ne)
      isClosed_closedBall.measurableSet) ?_).2
  · exact eventually_of_mem hmem_nhds fun σ hσ ↦ by
      have hwσ_cont : ContinuousOn (w σ) (Metric.ball 0 1) :=
        hw_reg.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun y hy ↦ ⟨⟨hs₀_gt.trans_le hσ.1, hσ.2.trans_lt ht⟩, hy⟩
      exact (continuous_and_integrable_of_zero_outside
        (H := fun y ↦ TauCeti.heatKernel (κ * (t + δ - σ)) (x - y) *
          (temporalCutoff σ * spatialCutoff y))
        (((TauCeti.contDiff_heatKernel (k := 0) (κ * (t + δ - σ))).continuous.comp
          ((continuous_const (y := x)).sub continuous_id)).mul (continuous_const.mul hβ_cont))
        (fun y hy ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hy.le])
        hwσ_cont).1.aestronglyMeasurable
  · have hws_cont : ContinuousOn (w s) (Metric.ball 0 1) :=
      hw_reg.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨⟨hs₀_gt.trans hs.1, hs.2.trans ht⟩, hy⟩
    exact (continuous_and_integrable_of_zero_outside
      (H := fun y ↦ TauCeti.heatKernel (κ * (t + δ - s)) (x - y) *
        (temporalCutoff s * spatialCutoff y))
      (((TauCeti.contDiff_heatKernel (k := 0) (κ * (t + δ - s))).continuous.comp
        ((continuous_const (y := x)).sub continuous_id)).mul (continuous_const.mul hβ_cont))
      (fun y hy ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hy.le]) hws_cont).2
  · exact (hg'_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨⟨hs.1.le, hs.2.le⟩, mem_univ y⟩).aestronglyMeasurable
  · refine ae_of_all _ fun y σ hσ ↦ ?_
    by_cases hy : y ∈ Kset
    · rw [indicator_of_mem hy]; exact (hB (σ, y) ⟨hσ, hy⟩).trans (le_max_left _ _)
    · have hy_gt : 7 / 8 < ‖y‖ := not_le.mp (by simpa [Kset, mem_closedBall_zero_iff] using hy)
      rw [indicator_of_notMem hy, spatialCutoff_eq_zero_of_norm_ge hy_gt.le, mul_zero, norm_zero]
  · refine ae_of_all _ fun y σ hσ ↦ ?_
    by_cases hy : y ∈ Metric.ball (0 : Space d) 1
    · exact hasDerivAt_duhamel_integrand (mul_pos hκ (by linarith [hσ.2]))
        (hw_reg.differentiableAt_time (z := (σ, y)) ⟨⟨hs₀_gt.trans_le hσ.1, hσ.2.trans_lt ht⟩, hy⟩)
    · have hy_gt : 7 / 8 < ‖y‖ := by rw [mem_ball_zero_iff, not_lt] at hy; linarith
      have hβ0 : spatialCutoff y = 0 := spatialCutoff_eq_zero_of_norm_ge hy_gt.le
      have hzero : (fun τ ↦ (TauCeti.heatKernel (κ * (t + δ - τ)) (x - y) *
          (temporalCutoff τ * spatialCutoff y)) * w τ y) = fun _ ↦ (0 : ℝ) := by
        funext _; rw [hβ0, mul_zero, mul_zero, zero_mul]
      rw [hzero, hβ0, mul_zero]; exact hasDerivAt_const σ (0 : ℝ)

private lemma unit_cutoff_duhamel_eq {d : ℕ} {κ : ℝ} (hκ : 0 < κ) {w f : ℝ → Space d → ℝ}
    (hw_reg : IsParabolicC21On w (unitCyl d))
    (hpde : ∀ s ∈ Set.Ioo (-1) 0, ∀ y ∈ Metric.ball (0 : Space d) 1,
      deriv (fun τ ↦ w τ y) s - κ * (Δ (w s)) y = f s y)
    {t δ : ℝ} (ht : t ∈ Set.Ioo (-1 / 2) 0) (hδ : 0 < δ) (x : Space d) :
    (∫ y, TauCeti.heatKernel (κ * δ) (x - y) * (spatialCutoff y * w t y)) =
      (∫ s in (-15 / 16 : ℝ)..t, ∫ y,
        TauCeti.heatKernel (κ * (t + δ - s)) (x - y) *
          (temporalCutoff s * spatialCutoff y) * f s y) +
      (∫ s in (-15 / 16 : ℝ)..t, ∫ y,
        TauCeti.heatKernel (κ * (t + δ - s)) (x - y) *
          (deriv temporalCutoff s * spatialCutoff y) * w s y) +
      (∫ s in (-15 / 16 : ℝ)..t, κ * temporalCutoff s * ∫ y,
        (TauCeti.heatKernel (κ * (t + δ - s)) (x - y) * (Δ (spatialCutoff (d := d))) y -
          2 * fderiv ℝ (TauCeti.heatKernel (κ * (t + δ - s))) (x - y) (∇ spatialCutoff y)) *
          w s y) := by
  let s₀ : ℝ := -15 / 16
  have hs₀_lt_t : s₀ < t := by dsimp [s₀]; linarith [ht.1]
  have hs₀_gt : (-1 : ℝ) < s₀ := by norm_num [s₀]
  have hf_cont : ContinuousOn (Function.uncurry f) (unitCyl d) :=
    (hw_reg.continuousOn_deriv_time.sub
      ((continuousOn_const (c := κ)).mul hw_reg.continuousOn_laplacian)).congr
      fun z hz ↦ (hpde z.1 hz.1 z.2 hz.2).symm
  let F : ℝ → ℝ := fun s ↦ ∫ y,
    (TauCeti.heatKernel (κ * (t + δ - s)) (x - y) * (temporalCutoff s * spatialCutoff y)) * w s y
  let Jf : ℝ → ℝ := fun s ↦ ∫ y,
    TauCeti.heatKernel (κ * (t + δ - s)) (x - y) * (temporalCutoff s * spatialCutoff y) * f s y
  let Jt : ℝ → ℝ := fun s ↦ ∫ y,
    TauCeti.heatKernel (κ * (t + δ - s)) (x - y) *
      (deriv temporalCutoff s * spatialCutoff y) * w s y
  let Jx : ℝ → ℝ := fun s ↦ κ * temporalCutoff s * ∫ y,
    (TauCeti.heatKernel (κ * (t + δ - s)) (x - y) * (Δ (spatialCutoff (d := d))) y -
      2 * fderiv ℝ (TauCeti.heatKernel (κ * (t + δ - s))) (x - y) (∇ spatialCutoff y)) * w s y
  have hτ_pos : ∀ s ∈ Icc s₀ t, 0 < κ * (t + δ - s) := fun s hs ↦ mul_pos hκ (by linarith [hs.2])
  have hK_cont := continuousOn_heatKernel_slab (s₀ := s₀) (t := t) hκ hδ x
  have hα_cont : Continuous temporalCutoff := (contDiff_temporalCutoff (k := 0)).continuous
  have hdα_cont : Continuous (deriv temporalCutoff) :=
    (contDiff_temporalCutoff (k := 1)).continuous_deriv le_rfl
  have hβ_cont : Continuous (spatialCutoff (d := d)) := (contDiff_spatialCutoff (k := 0)).continuous
  have hF_cont : ContinuousOn F (Icc s₀ t) :=
    continuousOn_cutoff_integral hs₀_gt ht.2
      (hK_cont.mul (((hα_cont.comp continuous_fst).mul (hβ_cont.comp continuous_snd)).continuousOn))
      (fun _ _ hp ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hp.le]) hw_reg.continuousOn
  have hJf_cont : ContinuousOn Jf (Icc s₀ t) :=
    continuousOn_cutoff_integral hs₀_gt ht.2
      (hK_cont.mul (((hα_cont.comp continuous_fst).mul (hβ_cont.comp continuous_snd)).continuousOn))
      (fun _ _ hp ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hp.le]) hf_cont
  have hJt_cont : ContinuousOn Jt (Icc s₀ t) :=
    continuousOn_cutoff_integral hs₀_gt ht.2
      (hK_cont.mul
        (((hdα_cont.comp continuous_fst).mul (hβ_cont.comp continuous_snd)).continuousOn))
      (fun _ _ hp ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hp.le]) hw_reg.continuousOn
  have hJx_cont : ContinuousOn Jx (Icc s₀ t) := by
    have hgrad_c : Continuous fun y : Space d ↦ ∇ spatialCutoff y :=
      (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp
        ((contDiff_spatialCutoff (d := d) (k := ⊤)).continuous_fderiv (by simp))
    have hlap_c : Continuous fun y : Space d ↦ (Δ (spatialCutoff (d := d))) y :=
      (contDiff_spatialCutoff (d := d) (k := 2)).continuous_laplacian
    have hfd_cont : ContinuousOn
        (fun p : ℝ × Space d ↦
          fderiv ℝ (TauCeti.heatKernel (κ * (t + δ - p.1))) (x - p.2) (∇ spatialCutoff p.2))
        (Icc s₀ t ×ˢ univ) :=
      (ContinuousOn.mul (ContinuousOn.neg (ContinuousOn.div
        ((continuous_const.sub continuous_snd).inner (hgrad_c.comp continuous_snd)).continuousOn
        (continuous_const.mul
          (continuous_const.mul (continuous_const.sub continuous_fst))).continuousOn
        (fun p hp ↦ mul_ne_zero two_ne_zero (hτ_pos p.1 (mem_prod.mp hp).1).ne')))
        hK_cont).congr
        (fun p hp ↦ fderiv_heatKernel_apply (hτ_pos p.1 (mem_prod.mp hp).1) _ _)
    exact ((continuous_const.mul hα_cont).continuousOn).mul <|
      continuousOn_cutoff_integral hs₀_gt ht.2
        ((hK_cont.mul (hlap_c.comp continuous_snd).continuousOn).sub
          ((continuousOn_const (c := (2 : ℝ))).mul hfd_cont))
        (fun _ _ hp ↦ by
          have hz := gradient_and_laplacian_spatialCutoff_zero_of_norm_gt hp; simp [hz.1, hz.2])
        hw_reg.continuousOn
  have hlapK_cont : ContinuousOn
      (fun p : ℝ × Space d ↦ (Δ (TauCeti.heatKernel (κ * (t + δ - p.1)) : Space d → ℝ)) (x - p.2))
      (Icc s₀ t ×ˢ univ) := by
    refine ContinuousOn.congr ?_
      (fun p _ ↦ TauCeti.laplacian_heatKernel (κ * (t + δ - p.1)) (x - p.2))
    have hτ_c : Continuous fun p : ℝ × Space d ↦ κ * (t + δ - p.1) :=
      continuous_const.mul (continuous_const.sub continuous_fst)
    exact (((((continuous_const.sub continuous_snd).norm.pow 2).continuousOn.div
        (continuous_const.mul (hτ_c.pow 2)).continuousOn
        (fun p hp ↦
          mul_ne_zero (by norm_num) (pow_ne_zero 2 (hτ_pos p.1 (mem_prod.mp hp).1).ne'))).sub
      (continuousOn_const.div (continuous_const.mul hτ_c).continuousOn
        (fun p hp ↦ mul_ne_zero (by norm_num) (hτ_pos p.1 (mem_prod.mp hp).1).ne'))).mul
      hK_cont)
  have hg'_cont : ContinuousOn
      (fun p : ℝ × Space d ↦
        (-κ * (Δ (TauCeti.heatKernel (κ * (t + δ - p.1)) : Space d → ℝ)) (x - p.2) *
            temporalCutoff p.1 * w p.1 p.2 +
          TauCeti.heatKernel (κ * (t + δ - p.1)) (x - p.2) * deriv temporalCutoff p.1 * w p.1 p.2 +
          TauCeti.heatKernel (κ * (t + δ - p.1)) (x - p.2) * temporalCutoff p.1 *
            deriv (fun r ↦ w r p.2) p.1) * spatialCutoff p.2)
      (Icc s₀ t ×ˢ univ) := by
    have ht1 := continuousOn_slab_of_zero_outside hs₀_gt ht.2
      ((((continuousOn_const (c := -κ)).mul hlapK_cont).mul
        (hα_cont.comp continuous_fst).continuousOn).mul (hβ_cont.comp continuous_snd).continuousOn)
      (fun _ _ hp ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hp.le]) hw_reg.continuousOn
    have ht2 := continuousOn_slab_of_zero_outside hs₀_gt ht.2
      ((hK_cont.mul (hdα_cont.comp continuous_fst).continuousOn).mul
        (hβ_cont.comp continuous_snd).continuousOn)
      (fun _ _ hp ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hp.le]) hw_reg.continuousOn
    have ht3 := continuousOn_slab_of_zero_outside hs₀_gt ht.2
      ((hK_cont.mul (hα_cont.comp continuous_fst).continuousOn).mul
        (hβ_cont.comp continuous_snd).continuousOn)
      (fun _ _ hp ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hp.le])
      hw_reg.continuousOn_deriv_time
    exact ((ht1.add ht2).add ht3).congr fun _ _ ↦ by
      dsimp only [Function.uncurry, Pi.add_apply, Pi.mul_apply, Function.comp_apply]; ring
  have hF_deriv : ∀ s ∈ Ioo s₀ t, HasDerivAt F (Jf s + Jt s + Jx s) s := by
    intro s hs
    have hs_in : s ∈ Ioo (-1 : ℝ) 0 := ⟨hs₀_gt.trans hs.1, hs.2.trans ht.2⟩
    have hws_c2 : ContDiffOn ℝ 2 (w s) (Metric.ball 0 1) :=
      fun y hy ↦ (hw_reg.contDiffAt_space (z := (s, y)) ⟨hs_in, hy⟩).contDiffWithinAt
    have hfs_cont : ContinuousOn (f s) (Metric.ball 0 1) :=
      hf_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hs_in, hy⟩
    have hderiv_F := hasDerivAt_cutoff_integral hκ hδ hs₀_gt ht.2 hs hw_reg x hg'_cont
    rwa [unit_slice_green_eq hws_c2 hfs_cont (hpde s hs_in) x] at hderiv_F
  have hJf_ii := hJf_cont.intervalIntegrable_of_Icc (μ := volume) hs₀_lt_t.le
  have hJt_ii := hJt_cont.intervalIntegrable_of_Icc (μ := volume) hs₀_lt_t.le
  have hJx_ii := hJx_cont.intervalIntegrable_of_Icc (μ := volume) hs₀_lt_t.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₀_lt_t.le hF_cont hF_deriv
    ((hJf_ii.add hJt_ii).add hJx_ii)
  rw [intervalIntegral.integral_add (hJf_ii.add hJt_ii) hJx_ii,
    intervalIntegral.integral_add hJf_ii hJt_ii] at hftc
  have hFs₀ : F s₀ = 0 := by
    dsimp only [F]; rw [temporalCutoff_eq_zero_of_le (by norm_num [s₀])]; simp
  have hFt : F t = ∫ y, TauCeti.heatKernel (κ * δ) (x - y) * (spatialCutoff y * w t y) := by
    dsimp only [F]
    rw [temporalCutoff_eq_one_of_ge (by linarith [ht.1]), add_sub_cancel_left]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hFs₀, sub_zero, hFt] at hftc
  exact hftc.symm

private lemma volume_unitCylinder (d : ℕ) :
    volume (unitCyl d) = volume (Metric.ball (0 : Space d) 1) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; norm_num

private lemma volume_real_unitCylinder (d : ℕ) :
    volume.real (unitCyl d) = volume.real (Metric.ball (0 : Space d) 1) := by
  simp [measureReal_def, volume_unitCylinder]

private lemma setIntegral_abs_le_volume_mul_average_rpow {d : ℕ} {p : ℝ} (hp1 : 1 ≤ p)
    {w : ℝ → Space d → ℝ}
    (hw_lp : MemLp (Function.uncurry w) (ENNReal.ofReal p) (volume.restrict (unitCyl d))) :
    ∫ z in unitCyl d, |w z.1 z.2| ≤
      volume.real (Metric.ball (0 : Space d) 1) *
        (⨍ z in unitCyl d, |w z.1 z.2| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hQ₁_pos : 0 < volume (unitCyl d) := by
    rw [volume_unitCylinder]; exact measure_ball_pos volume _ zero_lt_one
  have hQ₁_top : volume (unitCyl d) ≠ ⊤ := by
    rw [volume_unitCylinder]; exact measure_ball_lt_top.ne
  have hvd_pos : 0 < volume.real (unitCyl d) := ENNReal.toReal_pos hQ₁_pos.ne' hQ₁_top
  have hintp : IntegrableOn (fun z : ℝ × Space d ↦ |w z.1 z.2| ^ p) (unitCyl d) volume := by
    refine (hw_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top).congr (ae_of_all _ fun z ↦ ?_)
    simp [Function.uncurry, Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le]
  have havg_nn : 0 ≤ ⨍ z in unitCyl d, |w z.1 z.2| :=
    setAverage_nonneg_of_nonneg fun _ ↦ abs_nonneg _
  have havgp_nn : 0 ≤ ⨍ z in unitCyl d, |w z.1 z.2| ^ p :=
    setAverage_nonneg_of_nonneg fun _ ↦ rpow_nonneg (abs_nonneg _) _
  have hen := TauCeti.enorm_setAverage_rpow_le (mu := volume) (s := unitCyl d)
    (f := fun z : ℝ × Space d ↦ |w z.1 z.2|) hp1
  have hlhs : ‖⨍ z in unitCyl d, |w z.1 z.2|‖ₑ ^ p =
      ENNReal.ofReal ((⨍ z in unitCyl d, |w z.1 z.2|) ^ p) := by
    rw [Real.eNorm_eq_ofReal havg_nn, ENNReal.ofReal_rpow_of_nonneg havg_nn hp0.le]
  have hrhs : (volume (unitCyl d))⁻¹ * ∫⁻ z in unitCyl d, ‖|w z.1 z.2|‖ₑ ^ p =
      ENNReal.ofReal (⨍ z in unitCyl d, |w z.1 z.2| ^ p) := by
    have hcongr : ∫⁻ z in unitCyl d, ‖|w z.1 z.2|‖ₑ ^ p =
        ∫⁻ z in unitCyl d, ENNReal.ofReal (|w z.1 z.2| ^ p) :=
      lintegral_congr fun _ ↦ by
        rw [Real.eNorm_eq_ofReal (abs_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hintp (ae_of_all _ fun _ ↦ by positivity),
      ← ENNReal.div_eq_inv_mul, setAverage_eq, smul_eq_mul, inv_mul_eq_div,
      ENNReal.ofReal_div_of_pos hvd_pos, measureReal_def, ENNReal.ofReal_toReal hQ₁_top]
  rw [hlhs, hrhs] at hen
  have hpow_le : (⨍ z in unitCyl d, |w z.1 z.2|) ^ p ≤ ⨍ z in unitCyl d, |w z.1 z.2| ^ p :=
    (ENNReal.ofReal_le_ofReal_iff havgp_nn).mp hen
  have havg_le : ⨍ z in unitCyl d, |w z.1 z.2| ≤
      (⨍ z in unitCyl d, |w z.1 z.2| ^ p) ^ (1 / p) := by
    calc ⨍ z in unitCyl d, |w z.1 z.2|
        = ((⨍ z in unitCyl d, |w z.1 z.2|) ^ p) ^ (1 / p) := by
          rw [← rpow_mul havg_nn, mul_one_div_cancel hp0.ne', rpow_one]
      _ ≤ (⨍ z in unitCyl d, |w z.1 z.2| ^ p) ^ (1 / p) :=
          rpow_le_rpow (by positivity) hpow_le (by positivity)
  have hint_eq : ∫ z in unitCyl d, |w z.1 z.2| =
      volume.real (unitCyl d) * ⨍ z in unitCyl d, |w z.1 z.2| := by
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hvd_pos.ne', one_mul]
  rw [hint_eq, volume_real_unitCylinder]
  exact mul_le_mul_of_nonneg_left havg_le ENNReal.toReal_nonneg

private lemma setIntegral_heatKernel_rpow_le {d : ℕ} {κ t δ γ q : ℝ}
    (hκ : 0 < κ) (ht : t ∈ Set.Ioo (-1 / 2) 0) (hδ : δ ∈ Set.Ioo 0 1)
    (hq1 : 1 < q) (hγ_eq : γ = (d : ℝ) * (q - 1) / 2) (hγ_lt : γ < 1) (x : Space d) :
    ∫ z in Set.Icc (-15 / 16 : ℝ) t ×ˢ Metric.closedBall (0 : Space d) (7 / 8),
        (TauCeti.heatKernel (κ * (t + δ - z.1)) (x - z.2)) ^ q ≤
      (4 * π * κ) ^ (-γ) * (2 / (1 - γ)) := by
  let s₀ : ℝ := -15 / 16
  let Kset : Set (Space d) := Metric.closedBall 0 (7 / 8)
  have hs₀_lt_t : s₀ < t := by dsimp [s₀]; linarith [ht.1]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hτ_pos : ∀ s ∈ Icc s₀ t, 0 < κ * (t + δ - s) := fun s hs ↦
    mul_pos hκ (by linarith [hs.2, hδ.1])
  have hKq_cont : ContinuousOn
      (fun z : ℝ × Space d ↦ (TauCeti.heatKernel (κ * (t + δ - z.1)) (x - z.2)) ^ q)
      (Set.Icc s₀ t ×ˢ Kset) :=
    ((continuousOn_heatKernel_slab (s₀ := s₀) hκ hδ.1 x).mono
      (Set.prod_mono Subset.rfl (subset_univ Kset))).rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hKq_int : IntegrableOn
      (fun z : ℝ × Space d ↦ (TauCeti.heatKernel (κ * (t + δ - z.1)) (x - z.2)) ^ q)
      (Set.Icc s₀ t ×ˢ Kset) volume :=
    hKq_cont.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall 0 (7 / 8)))
  have hslice_le : ∀ s ∈ Set.Icc s₀ t,
      ∫ y in Kset, (TauCeti.heatKernel (κ * (t + δ - s)) (x - y)) ^ q ≤
        (4 * π * κ) ^ (-γ) * (t + δ - s) ^ (-γ) := by
    intro s hs
    let τ : ℝ := κ * (t + δ - s)
    have hτ : 0 < τ := hτ_pos s hs
    have hK_int : Integrable fun y : Space d ↦ TauCeti.heatKernel τ (x - y) := by
      simpa using (TauCeti.integrable_heatKernel (E := Space d) hτ).comp_sub_left x
    have hK_mass : ∫ y : Space d, TauCeti.heatKernel τ (x - y) = 1 := by
      rw [integral_sub_left_eq_self (TauCeti.heatKernel τ) volume x, TauCeti.integral_heatKernel hτ]
    have hpt : ∀ y : Space d, (TauCeti.heatKernel τ (x - y)) ^ q ≤
        (4 * π * τ) ^ (-γ) * TauCeti.heatKernel τ (x - y) := fun y ↦ by
      have hKp : 0 < TauCeti.heatKernel τ (x - y) := TauCeti.heatKernel_pos hτ (x - y)
      calc (TauCeti.heatKernel τ (x - y)) ^ q
          = (TauCeti.heatKernel τ (x - y)) ^ (q - 1) * TauCeti.heatKernel τ (x - y) := by
            rw [← rpow_add_one hKp.ne', sub_add_cancel]
        _ ≤ ((4 * π * τ) ^ (-(d : ℝ) / 2)) ^ (q - 1) * TauCeti.heatKernel τ (x - y) := by
            refine mul_le_mul_of_nonneg_right (rpow_le_rpow hKp.le ?_ (by linarith)) hKp.le
            simpa [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le hτ (x - y)
        _ = (4 * π * τ) ^ (-γ) * TauCeti.heatKernel τ (x - y) := by
            rw [← rpow_mul (by positivity)]; congr 2; rw [hγ_eq]; ring
    calc ∫ y in Kset, (TauCeti.heatKernel τ (x - y)) ^ q
        ≤ ∫ y in Kset, (4 * π * τ) ^ (-γ) * TauCeti.heatKernel τ (x - y) :=
          setIntegral_mono_on
            (((TauCeti.contDiff_heatKernel (k := 0) τ).continuous.comp
              (continuous_const.sub continuous_id) |>.rpow_const fun _ ↦
              Or.inr (by linarith)).continuousOn.integrableOn_compact
              (isCompact_closedBall 0 (7 / 8)))
            (hK_int.const_mul _).integrableOn isClosed_closedBall.measurableSet fun y _ ↦ hpt y
      _ ≤ ∫ y : Space d, (4 * π * τ) ^ (-γ) * TauCeti.heatKernel τ (x - y) :=
          setIntegral_le_integral (hK_int.const_mul _)
            (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (TauCeti.heatKernel_pos hτ _).le)
      _ = (4 * π * τ) ^ (-γ) := by rw [integral_const_mul, hK_mass, mul_one]
      _ = (4 * π * κ) ^ (-γ) * (t + δ - s) ^ (-γ) := by
          dsimp only [τ]
          rw [show 4 * π * (κ * (t + δ - s)) = (4 * π * κ) * (t + δ - s) by ring,
            mul_rpow (by positivity) (by linarith [hs.2, hδ.1])]
  have htime_int_le : ∫ s in Set.Icc s₀ t, (t + δ - s) ^ (-γ) ≤ 2 / (1 - γ) := by
    let H : ℝ → ℝ := fun s ↦ -((t + δ - s) ^ (1 - γ)) / (1 - γ)
    have hH_deriv : ∀ s ∈ Icc s₀ t, HasDerivAt H ((t + δ - s) ^ (-γ)) s := fun s hs ↦ by
      have hpos : 0 < t + δ - s := by linarith [hs.2, hδ.1]
      have hlin : HasDerivAt (fun τ : ℝ ↦ t + δ - τ) (-1) s := by
        simpa using (hasDerivAt_const s (t + δ)).fun_sub (hasDerivAt_id s)
      refine ((hlin.rpow_const (p := 1 - γ) (Or.inl hpos.ne')).neg.div_const
        (1 - γ)).congr_deriv ?_
      rw [show 1 - γ - 1 = -γ by ring]; field_simp [h1γ.ne']
    have hrpow_cont : ContinuousOn (fun s : ℝ ↦ (t + δ - s) ^ (-γ)) (Icc s₀ t) :=
      (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun s hs ↦ Or.inl (by dsimp; linarith [hs.2, hδ.1])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₀_lt_t.le
      (fun s hs ↦ (hH_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hH_deriv s ⟨hs.1.le, hs.2.le⟩)
      (hrpow_cont.intervalIntegrable_of_Icc hs₀_lt_t.le)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs₀_lt_t.le, hftc]
    dsimp only [H]; rw [add_sub_cancel_left]
    have hδ_pos : 0 < δ ^ (1 - γ) := rpow_pos_of_pos hδ.1 _
    have htop_le : (t + δ - s₀) ^ (1 - γ) ≤ 2 := by
      have hγ_nn : 0 ≤ γ := by
        rw [hγ_eq]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) (by linarith)) zero_le_two
      calc (t + δ - s₀) ^ (1 - γ)
          ≤ (2 : ℝ) ^ (1 - γ) := rpow_le_rpow (by dsimp [s₀]; linarith [ht.1, hδ.1])
              (by dsimp [s₀]; linarith [ht.2, hδ.2]) h1γ.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := rpow_one 2
    rw [show -(δ ^ (1 - γ)) / (1 - γ) - -((t + δ - s₀) ^ (1 - γ)) / (1 - γ) =
        ((t + δ - s₀) ^ (1 - γ) - δ ^ (1 - γ)) / (1 - γ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) h1γ.le
  change ∫ z in Set.Icc s₀ t ×ˢ Kset, _ ≤ _
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hrpow_int : IntegrableOn
      (fun s : ℝ ↦ (4 * π * κ) ^ (-γ) * (t + δ - s) ^ (-γ)) (Set.Icc s₀ t) volume :=
    ContinuousOn.integrableOn_Icc <| continuousOn_const.mul <|
      (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun s hs ↦ Or.inl (by dsimp; linarith [hs.2, hδ.1])
  have hslice_int : IntegrableOn
      (fun s ↦ ∫ y in Kset, (TauCeti.heatKernel (κ * (t + δ - s)) (x - y)) ^ q)
      (Set.Icc s₀ t) volume := by
    have hp' : Integrable
        (fun z : ℝ × Space d ↦ (TauCeti.heatKernel (κ * (t + δ - z.1)) (x - z.2)) ^ q)
        ((volume.restrict (Set.Icc s₀ t)).prod (volume.restrict Kset)) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hp'.integral_prod_left
  calc ∫ s in Set.Icc s₀ t, ∫ y in Kset, (TauCeti.heatKernel (κ * (t + δ - s)) (x - y)) ^ q
      ≤ ∫ s in Set.Icc s₀ t, (4 * π * κ) ^ (-γ) * (t + δ - s) ^ (-γ) :=
        setIntegral_mono_on hslice_int hrpow_int isClosed_Icc.measurableSet hslice_le
    _ = (4 * π * κ) ^ (-γ) * ∫ s in Set.Icc s₀ t, (t + δ - s) ^ (-γ) := integral_const_mul _ _
    _ ≤ (4 * π * κ) ^ (-γ) * (2 / (1 - γ)) :=
        mul_le_mul_of_nonneg_left htime_int_le (by positivity)

/-- Generic `L¹` bound for a cutoff-commutator kernel `L s y * w s y` supported in `closedBall`. -/
private lemma abs_commutator_integral_le {d : ℕ} {t c : ℝ} (ht : t ∈ Set.Ioo (-1 / 2) 0)
    {L w : ℝ → Space d → ℝ} (hw_cont : ContinuousOn (Function.uncurry w) (unitCyl d))
    (hslice_ii : IntervalIntegrable
      (fun s ↦ ∫ y in Metric.closedBall (0 : Space d) (7 / 8), |w s y|) volume (-15 / 16) t)
    (hL_zero : ∀ s ∈ Set.Ioc (-15 / 16) t, ∀ y : Space d, 7 / 8 < ‖y‖ → L s y = 0)
    (hL_bdd : ∀ s ∈ Set.Ioc (-15 / 16) t, ∀ y ∈ Metric.closedBall (0 : Space d) (7 / 8),
      |L s y| ≤ c) :
    |∫ s in (-15 / 16 : ℝ)..t, ∫ y, L s y * w s y| ≤
      c * ∫ s in (-15 / 16 : ℝ)..t, ∫ y in Metric.closedBall (0 : Space d) (7 / 8), |w s y| := by
  let s₀ : ℝ := -15 / 16
  let Kset : Set (Space d) := Metric.closedBall 0 (7 / 8)
  have hs₀_lt_t : s₀ < t := by dsimp [s₀]; linarith [ht.1]
  have hpt : ∀ s ∈ Set.Ioc s₀ t, ‖∫ y, L s y * w s y‖ ≤ c * ∫ y in Kset, |w s y| := by
    intro s hs
    have hws_cont : ContinuousOn (w s) Kset :=
      hw_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
        ⟨⟨by dsimp [s₀] at hs; linarith [hs.1], hs.2.trans_lt ht.2⟩,
          Metric.closedBall_subset_ball (by norm_num) hy⟩
    have hint_Kset : IntegrableOn (fun y ↦ c * |w s y|) Kset volume :=
      (hws_cont.abs.integrableOn_compact (isCompact_closedBall 0 (7 / 8))).const_mul c
    refine (norm_integral_le_of_norm_le
      (IntegrableOn.integrable_indicator hint_Kset isClosed_closedBall.measurableSet)
      (ae_of_all _ fun y ↦ ?_)).trans_eq
      (by rw [integral_indicator isClosed_closedBall.measurableSet, integral_const_mul])
    by_cases hy : y ∈ Kset
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hL_bdd s hs y hy) (abs_nonneg _)
    · have hy_gt : 7 / 8 < ‖y‖ := not_le.mp (by simpa [Kset, mem_closedBall_zero_iff] using hy)
      rw [indicator_of_notMem hy, hL_zero s hs y hy_gt]; simp
  exact (intervalIntegral.norm_integral_le_of_norm_le hs₀_lt_t.le
    (Eventually.of_forall hpt) (hslice_ii.const_mul c)).trans_eq
    (intervalIntegral.integral_const_mul _ _)

private lemma abs_Jt_unit_le {d : ℕ} {κ t δ : ℝ} (hκ : 0 < κ)
    (ht : t ∈ Set.Ioo (-1 / 2) 0) (hδ : δ ∈ Set.Ioo 0 1) {w : ℝ → Space d → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (unitCyl d))
    (hslice_ii : IntervalIntegrable
      (fun s ↦ ∫ y in Metric.closedBall (0 : Space d) (7 / 8), |w s y|) volume (-15 / 16) t)
    (x : Space d) :
    |∫ s in (-15 / 16 : ℝ)..t, ∫ y,
        TauCeti.heatKernel (κ * (t + δ - s)) (x - y) *
          (deriv temporalCutoff s * spatialCutoff y) * w s y| ≤
      (8 * stC1 * (π * κ) ^ (-(d : ℝ) / 2)) *
        ∫ s in (-15 / 16 : ℝ)..t, ∫ y in Metric.closedBall (0 : Space d) (7 / 8), |w s y| := by
  refine abs_commutator_integral_le ht hw_cont hslice_ii
    (fun _ _ _ hy ↦ by simp [spatialCutoff_eq_zero_of_norm_ge hy.le]) (fun s _ y _ ↦ ?_)
  by_cases hs34 : -3 / 4 < s
  · rw [deriv_temporalCutoff_eq_zero_of_gt hs34, zero_mul, mul_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) stC1_nonneg) (by positivity)
  · push Not at hs34
    have hts : 1 / 4 ≤ t + δ - s := by linarith [ht.1, hδ.1]
    have hτ : 0 < κ * (t + δ - s) := mul_pos hκ (by linarith)
    have hKp := TauCeti.heatKernel_pos hτ (x - y)
    have hK_le : TauCeti.heatKernel (κ * (t + δ - s)) (x - y) ≤ (π * κ) ^ (-(d : ℝ) / 2) := by
      refine (TauCeti.heatKernel_le hτ (x - y)).trans ?_
      rw [finrank_euclideanSpace_fin]
      have hπκ : π * κ ≤ 4 * π * (κ * (t + δ - s)) := by
        have := mul_le_mul_of_nonneg_left hts (mul_pos pi_pos hκ).le; linarith
      exact rpow_le_rpow_of_nonpos (mul_pos pi_pos hκ) hπκ
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) zero_le_two)
    rw [abs_mul, abs_of_pos hKp, abs_mul, abs_of_nonneg (spatialCutoff_mem_Icc y).1]
    calc TauCeti.heatKernel (κ * (t + δ - s)) (x - y) *
          (|deriv temporalCutoff s| * spatialCutoff y)
        ≤ (π * κ) ^ (-(d : ℝ) / 2) * ((8 * stC1) * 1) :=
          mul_le_mul hK_le
            (mul_le_mul (abs_deriv_temporalCutoff_le s) (spatialCutoff_mem_Icc y).2
              (spatialCutoff_mem_Icc y).1 (mul_nonneg (by norm_num) stC1_nonneg))
            (mul_nonneg (abs_nonneg _) (spatialCutoff_mem_Icc y).1) (by positivity)
      _ = 8 * stC1 * (π * κ) ^ (-(d : ℝ) / 2) := by ring

private lemma abs_Jx_unit_le {d : ℕ} {κ t δ : ℝ} (hκ : 0 < κ)
    (ht : t ∈ Set.Ioo (-1 / 2) 0) (hδ : δ ∈ Set.Ioo 0 1) {w : ℝ → Space d → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (unitCyl d))
    (hslice_ii : IntervalIntegrable
      (fun s ↦ ∫ y in Metric.closedBall (0 : Space d) (7 / 8), |w s y|) volume (-15 / 16) t)
    {x : Space d} (hx : x ∈ Metric.ball 0 (1 / 2)) :
    let K₀ : ℝ := (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * (d ! : ℝ) * Real.exp 1
    let K₁ : ℝ := 8 * (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * ((d + 1)! : ℝ) * Real.exp 1
    let Blap : ℝ := 4 * (64 / 13) ^ 2 * stC2 + 2 * (d : ℝ) * (64 / 13) * stC1
    let Bgrad : ℝ := 2 * (64 / 13) * stC1
    |∫ s in (-15 / 16 : ℝ)..t, κ * temporalCutoff s * ∫ y,
        (TauCeti.heatKernel (κ * (t + δ - s)) (x - y) * (Δ (spatialCutoff (d := d))) y -
          2 * fderiv ℝ (TauCeti.heatKernel (κ * (t + δ - s))) (x - y) (∇ spatialCutoff y)) *
          w s y| ≤
      κ * (K₀ * Blap + 2 * K₁ * Bgrad) *
        ∫ s in (-15 / 16 : ℝ)..t, ∫ y in Metric.closedBall (0 : Space d) (7 / 8), |w s y| := by
  intro K₀ K₁ Blap Bgrad
  have hc_nn : 0 ≤ κ * (K₀ * Blap + 2 * K₁ * Bgrad) := by
    have := stC1_nonneg; have := stC2_nonneg
    dsimp only [K₀, K₁, Blap, Bgrad]; positivity
  have heq : (∫ s in (-15 / 16 : ℝ)..t, κ * temporalCutoff s * ∫ y,
      (TauCeti.heatKernel (κ * (t + δ - s)) (x - y) * (Δ (spatialCutoff (d := d))) y -
        2 * fderiv ℝ (TauCeti.heatKernel (κ * (t + δ - s))) (x - y) (∇ spatialCutoff y)) *
        w s y) = ∫ s in (-15 / 16 : ℝ)..t, ∫ y,
      (κ * temporalCutoff s *
        (TauCeti.heatKernel (κ * (t + δ - s)) (x - y) * (Δ (spatialCutoff (d := d))) y -
          2 * fderiv ℝ (TauCeti.heatKernel (κ * (t + δ - s))) (x - y) (∇ spatialCutoff y))) *
        w s y :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [heq]
  refine abs_commutator_integral_le ht hw_cont hslice_ii
    (fun _ _ y hy ↦ by
      have hz := gradient_and_laplacian_spatialCutoff_zero_of_norm_gt hy; simp [hz.1, hz.2])
    (fun s hs y _ ↦ ?_)
  have hτ : 0 < κ * (t + δ - s) := mul_pos hκ (by linarith [hs.2, hδ.1])
  have hα_abs : |κ * temporalCutoff s| ≤ κ := by
    rw [abs_mul, abs_of_pos hκ, abs_of_nonneg (temporalCutoff_mem_Icc s).1]
    exact mul_le_of_le_one_right hκ.le (temporalCutoff_mem_Icc s).2
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hα_abs (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ?_ hκ.le)
  rcases lt_or_ge ‖y‖ (3 / 4) with hy_lt | hy_ge
  · have hz := gradient_and_laplacian_spatialCutoff_zero_of_norm_lt hy_lt
    rw [hz.1, hz.2]; simp only [mul_zero, map_zero, sub_self, abs_zero]
    have := stC1_nonneg; have := stC2_nonneg
    dsimp only [K₀, K₁, Blap, Bgrad]; positivity
  · have hxy_ge : 1 / 4 ≤ ‖x - y‖ := by
      have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le y x
      linarith [mem_ball_zero_iff.mp hx]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (TauCeti.heatKernel_pos hτ _)]
      exact mul_le_mul (heatKernel_le_of_norm_ge hτ hxy_ge)
        (abs_laplacian_spatialCutoff_le y) (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc (2 : ℝ) K₁ Bgrad]
      exact mul_le_mul_of_nonneg_left
        ((abs_fderiv_heatKernel_le_of_norm_ge hτ hxy_ge).trans
          (mul_le_mul_of_nonneg_left (norm_gradient_spatialCutoff_le y)
            (by positivity))) zero_le_two

private lemma abs_Jf_unit_le {d : ℕ} [NeZero d] {p κ t δ : ℝ}
    (hp : ((d : ℝ) + 2) / 2 < p) (hκ : 0 < κ)
    (ht : t ∈ Set.Ioo (-1 / 2) 0) (hδ : δ ∈ Set.Ioo 0 1) {f : ℝ → Space d → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (unitCyl d))
    (hf_lp : MemLp (Function.uncurry f) (ENNReal.ofReal p) (volume.restrict (unitCyl d)))
    (x : Space d) :
    let γ : ℝ := (d : ℝ) / (2 * (p - 1))
    let vd : ℝ := volume.real (Metric.ball (0 : Space d) 1)
    |∫ s in (-15 / 16 : ℝ)..t, ∫ y,
        TauCeti.heatKernel (κ * (t + δ - s)) (x - y) *
          (temporalCutoff s * spatialCutoff y) * f s y| ≤
      (((4 * π * κ) ^ (-γ) * (2 / (1 - γ))) ^ ((p - 1) / p) * vd ^ (1 / p)) *
        (⨍ z in unitCyl d, |f z.1 z.2| ^ p) ^ (1 / p) := by
  intro γ vd
  let s₀ : ℝ := -15 / 16
  let Kset : Set (Space d) := Metric.closedBall 0 (7 / 8)
  let S_cl : Set (ℝ × Space d) := Set.Icc s₀ t ×ˢ Kset
  let S : Set (ℝ × Space d) := Set.Ioc s₀ t ×ˢ Kset
  have hs₀_lt_t : s₀ < t := by dsimp [s₀]; linarith [ht.1]
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp1
  let q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div hpm1]; linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩; dsimp only [q]; field_simp [hp0.ne', hpm1.ne']; ring
  have hγ_lt : γ < 1 := by dsimp only [γ]; rw [div_lt_one (by positivity)]; linarith
  have hvd_pos : 0 < vd :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hQ₁_top : volume (unitCyl d) ≠ ⊤ := by
    rw [volume_unitCylinder]; exact measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (unitCyl d)) := isFiniteMeasure_restrict.mpr hQ₁_top
  have hScl_Q₁ : S_cl ⊆ unitCyl d :=
    Set.prod_mono (fun s hs ↦ ⟨by dsimp [s₀] at hs; linarith [hs.1], hs.2.trans_lt ht.2⟩)
      (Metric.closedBall_subset_ball (by norm_num))
  have hS_sub : S ⊆ S_cl := Set.prod_mono Ioc_subset_Icc_self Subset.rfl
  have hS_Q₁ : S ⊆ unitCyl d := hS_sub.trans hScl_Q₁
  let Ψ : ℝ × Space d → ℝ := fun z ↦
    TauCeti.heatKernel (κ * (t + δ - z.1)) (x - z.2) *
      (temporalCutoff z.1 * spatialCutoff z.2) * f z.1 z.2
  have hτ_pos : ∀ s ∈ Icc s₀ t, 0 < κ * (t + δ - s) := fun s hs ↦
    mul_pos hκ (by linarith [hs.2, hδ.1])
  have hK_Scl_cont : ContinuousOn
      (fun z : ℝ × Space d ↦ TauCeti.heatKernel (κ * (t + δ - z.1)) (x - z.2)) S_cl :=
    (continuousOn_heatKernel_slab (s₀ := s₀) hκ hδ.1 x).mono
      (Set.prod_mono Subset.rfl (subset_univ Kset))
  have hΨ_cont : ContinuousOn Ψ S_cl :=
    (hK_Scl_cont.mul (((contDiff_temporalCutoff (k := 0)).continuous.comp continuous_fst).mul
      ((contDiff_spatialCutoff (k := 0)).continuous.comp continuous_snd)).continuousOn).mul
      (hf_cont.mono hScl_Q₁)
  have hΨ_int : IntegrableOn Ψ S volume :=
    (hΨ_cont.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall 0 (7 / 8)))).mono_set hS_sub
  have hJf_eq_prod : (∫ s in s₀..t, ∫ y, Ψ (s, y)) = ∫ z in S, Ψ z := by
    rw [intervalIntegral.integral_of_le hs₀_lt_t.le]
    have hprod_eq : ∫ z in S, Ψ z = ∫ s in Set.Ioc s₀ t, ∫ y in Kset, Ψ (s, y) := by
      dsimp only [S]
      rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
    rw [hprod_eq]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [← integral_indicator isClosed_closedBall.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Kset
    · rw [indicator_of_mem hy]
    · have hy_gt : 7 / 8 < ‖y‖ := not_le.mp (by simpa [Kset, mem_closedBall_zero_iff] using hy)
      rw [indicator_of_notMem hy]; simp [Ψ, spatialCutoff_eq_zero_of_norm_ge hy_gt.le]
  let g_δ : ℝ × Space d → ℝ :=
    S_cl.indicator fun z ↦ TauCeti.heatKernel (κ * (t + δ - z.1)) (x - z.2)
  have hScl_meas : MeasurableSet S_cl :=
    isClosed_Icc.measurableSet.prod isClosed_closedBall.measurableSet
  obtain ⟨MK, hMK⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space d) (7 / 8))
    ).exists_bound_of_continuousOn hK_Scl_cont
  have hg_aem : AEStronglyMeasurable g_δ (volume.restrict (unitCyl d)) :=
    ((aestronglyMeasurable_indicator_iff hScl_meas).mpr
      (hK_Scl_cont.aestronglyMeasurable hScl_meas)).mono_measure Measure.restrict_le_self
  have hg_bdd : ∀ z : ℝ × Space d, ‖g_δ z‖ ≤ max MK 0 := fun z ↦ by
    dsimp only [g_δ]
    by_cases hz : z ∈ S_cl
    · rw [indicator_of_mem hz]; exact (hMK z hz).trans (le_max_left _ _)
    · rw [indicator_of_notMem hz, norm_zero]; exact le_max_right _ _
  have hg_lp : MemLp g_δ (ENNReal.ofReal q) (volume.restrict (unitCyl d)) :=
    (memLp_top_of_bound hg_aem (max MK 0) (ae_of_all _ hg_bdd)).mono_exponent le_top
  have hprod_int : IntegrableOn (fun z ↦ ‖g_δ z‖ * ‖Function.uncurry f z‖) (unitCyl d) volume :=
    (hf_lp.integrable (ENNReal.one_le_ofReal.mpr hp1.le)).norm.bdd_mul hg_aem.norm
      (ae_of_all _ fun z ↦ by rw [norm_norm]; exact hg_bdd z)
  have hstep1 : |∫ s in s₀..t, ∫ y, Ψ (s, y)| ≤
      ∫ z in unitCyl d, ‖g_δ z‖ * ‖Function.uncurry f z‖ := by
    rw [hJf_eq_prod, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ z in S, ‖Ψ z‖
        ≤ ∫ z in S, ‖g_δ z‖ * ‖Function.uncurry f z‖ := by
          refine setIntegral_mono_on hΨ_int.norm (hprod_int.mono_set hS_Q₁)
            (measurableSet_Ioc.prod isClosed_closedBall.measurableSet) fun z hz ↦ ?_
          have hz_cl : z ∈ S_cl := hS_sub hz
          have hτz : 0 < κ * (t + δ - z.1) := hτ_pos z.1 hz_cl.1
          dsimp only [Ψ, g_δ, Function.uncurry]
          rw [indicator_of_mem hz_cl, norm_mul, norm_mul,
            Real.norm_of_nonneg (TauCeti.heatKernel_pos hτz _).le,
            Real.norm_of_nonneg (mul_nonneg (temporalCutoff_mem_Icc z.1).1
              (spatialCutoff_mem_Icc z.2).1)]
          have hcut1 : temporalCutoff z.1 * spatialCutoff z.2 ≤ 1 :=
            (mul_le_of_le_one_right (temporalCutoff_mem_Icc z.1).1
              (spatialCutoff_mem_Icc z.2).2).trans (temporalCutoff_mem_Icc z.1).2
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (TauCeti.heatKernel_pos hτz _).le hcut1) (norm_nonneg _)
      _ ≤ ∫ z in unitCyl d, ‖g_δ z‖ * ‖Function.uncurry f z‖ :=
          setIntegral_mono_set hprod_int (ae_of_all _ fun _ ↦ by positivity) hS_Q₁.eventuallySubset
  have hholder := integral_mul_norm_le_Lp_mul_Lq hpq.symm hg_lp hf_lp
  have hgq_le : (∫ z in unitCyl d, ‖g_δ z‖ ^ q) ^ (1 / q) ≤
      ((4 * π * κ) ^ (-γ) * (2 / (1 - γ))) ^ ((p - 1) / p) := by
    have hgq_eq : ∫ z in unitCyl d, ‖g_δ z‖ ^ q =
        ∫ z in S_cl, (TauCeti.heatKernel (κ * (t + δ - z.1)) (x - z.2)) ^ q := by
      rw [← integral_indicator hScl_meas, ← integral_indicator
        (isOpen_Ioo.measurableSet.prod isOpen_ball.measurableSet)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ S_cl
      · rw [indicator_of_mem (hScl_Q₁ hz), indicator_of_mem hz]
        dsimp only [g_δ]
        rw [indicator_of_mem hz,
          Real.norm_of_nonneg (TauCeti.heatKernel_pos (hτ_pos z.1 hz.1) _).le]
      · by_cases hzQ : z ∈ unitCyl d
        · rw [indicator_of_mem hzQ, indicator_of_notMem hz]
          dsimp only [g_δ]; rw [indicator_of_notMem hz, norm_zero, zero_rpow hq0.ne']
        · rw [indicator_of_notMem hzQ, indicator_of_notMem hz]
    have hγ_eq : γ = (d : ℝ) * (q - 1) / 2 := by dsimp only [γ, q]; field_simp [hpm1.ne']; ring
    have h1q_eq : 1 / q = (p - 1) / p := by dsimp only [q]; field_simp [hp0.ne', hpm1.ne']
    rw [hgq_eq, h1q_eq]
    exact rpow_le_rpow (setIntegral_nonneg hScl_meas fun z hz ↦
      rpow_nonneg (TauCeti.heatKernel_pos (hτ_pos z.1 hz.1) _).le _)
      (setIntegral_heatKernel_rpow_le hκ ht hδ hq1 hγ_eq hγ_lt x) (by positivity)
  have hfp_eq : (∫ z in unitCyl d, ‖Function.uncurry f z‖ ^ p) ^ (1 / p) =
      vd ^ (1 / p) * (⨍ z in unitCyl d, |f z.1 z.2| ^ p) ^ (1 / p) := by
    have hint_fp : ∫ z in unitCyl d, |f z.1 z.2| ^ p =
        vd * ⨍ z in unitCyl d, |f z.1 z.2| ^ p := by
      rw [setAverage_eq, volume_real_unitCylinder, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hvd_pos.ne', one_mul]
    have hcongr : (∫ z in unitCyl d, ‖Function.uncurry f z‖ ^ p) =
        ∫ z in unitCyl d, |f z.1 z.2| ^ p := rfl
    rw [hcongr, hint_fp, mul_rpow hvd_pos.le (setAverage_nonneg_of_nonneg fun _ ↦ by positivity)]
  calc |∫ s in s₀..t, ∫ y, Ψ (s, y)|
      ≤ (∫ z in unitCyl d, ‖g_δ z‖ ^ q) ^ (1 / q) *
          (∫ z in unitCyl d, ‖Function.uncurry f z‖ ^ p) ^ (1 / p) := hstep1.trans hholder
    _ ≤ ((4 * π * κ) ^ (-γ) * (2 / (1 - γ))) ^ ((p - 1) / p) *
          (vd ^ (1 / p) * (⨍ z in unitCyl d, |f z.1 z.2| ^ p) ^ (1 / p)) := by
        rw [hfp_eq]
        exact mul_le_mul_of_nonneg_right hgq_le
          (mul_nonneg (by positivity)
            (rpow_nonneg (setAverage_nonneg_of_nonneg fun _ ↦ by positivity) _))
    _ = (((4 * π * κ) ^ (-γ) * (2 / (1 - γ))) ^ ((p - 1) / p) * vd ^ (1 / p)) *
          (⨍ z in unitCyl d, |f z.1 z.2| ^ p) ^ (1 / p) := by ring

/-- Unit backward-cylinder $L^p \to L^\infty$ estimate on $(-1/2, 0) \times B_{1/2}(0)$ for
classical $C^{2,1}$ solutions of $\partial_t w - \kappa \Delta w = f$ on
$(-1, 0) \times B_1(0)$ when $p > (d + 2) / 2$. -/
theorem abs_le_interiorHeatConst_mul_unit {d : ℕ} [NeZero d] {p κ : ℝ}
    (hp : ((d : ℝ) + 2) / 2 < p) (hκ : 0 < κ)
    {w f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_reg : IsParabolicC21On w (Set.Ioo (-1) 0 ×ˢ Metric.ball 0 1))
    (hpde : ∀ s ∈ Set.Ioo (-1) 0, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      deriv (fun τ ↦ w τ y) s - κ * (Δ (w s)) y = f s y)
    (hw_lp : MemLp (Function.uncurry w) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo (-1) 0 ×ˢ Metric.ball 0 1)))
    (hf_lp : MemLp (Function.uncurry f) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo (-1) 0 ×ˢ Metric.ball 0 1)))
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Set.Ioo (-1 / 2) 0) (hx : x ∈ Metric.ball 0 (1 / 2)) :
    |w t x| ≤ interiorHeatConst d p κ *
      ((⨍ z in Set.Ioo (-1) 0 ×ˢ Metric.ball 0 1, |w z.1 z.2| ^ p) ^ (1 / p) +
        (⨍ z in Set.Ioo (-1) 0 ×ˢ Metric.ball 0 1, |f z.1 z.2| ^ p) ^ (1 / p)) := by
  let Kset : Set (Space d) := Metric.closedBall 0 (7 / 8)
  let s₀ : ℝ := -15 / 16
  have hs₀_lt_t : s₀ < t := by dsimp [s₀]; linarith [ht.1]
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hp1 : 1 < p := by linarith
  have hQ₁_top : volume (unitCyl d) ≠ ⊤ := by
    rw [volume_unitCylinder]; exact measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (unitCyl d)) := isFiniteMeasure_restrict.mpr hQ₁_top
  let vd : ℝ := volume.real (Metric.ball (0 : Space d) 1)
  let Aw : ℝ := (⨍ z in unitCyl d, |w z.1 z.2| ^ p) ^ (1 / p)
  let Af : ℝ := (⨍ z in unitCyl d, |f z.1 z.2| ^ p) ^ (1 / p)
  have hAw_nn : 0 ≤ Aw := rpow_nonneg (setAverage_nonneg_of_nonneg fun _ ↦ by positivity) _
  have hAf_nn : 0 ≤ Af := rpow_nonneg (setAverage_nonneg_of_nonneg fun _ ↦ by positivity) _
  have hS_sub_Q₁ : Set.Icc s₀ t ×ˢ Kset ⊆ unitCyl d :=
    Set.prod_mono (fun s hs ↦ ⟨by dsimp [s₀] at hs; linarith [hs.1], hs.2.trans_lt ht.2⟩)
      (Metric.closedBall_subset_ball (by norm_num))
  have hint_w_Q₁ : IntegrableOn (fun z : ℝ × Space d ↦ |w z.1 z.2|) (unitCyl d) volume :=
    (hw_lp.integrable (ENNReal.one_le_ofReal.mpr hp1.le)).norm.congr
      (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hslice_w_ii : IntervalIntegrable (fun s ↦ ∫ y in Kset, |w s y|) volume s₀ t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀_lt_t.le]
    have hp' : Integrable (fun z : ℝ × Space d ↦ |w z.1 z.2|)
        ((volume.restrict (Set.Ioc s₀ t)).prod (volume.restrict Kset)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hint_w_Q₁.mono_set ((Set.prod_mono Ioc_subset_Icc_self Subset.rfl).trans hS_sub_Q₁)
    exact hp'.integral_prod_left
  have hslice_le_Q₁ : ∫ s in s₀..t, (∫ y in Kset, |w s y|) ≤ vd * Aw := by
    have hIoc_sub : Set.Ioc s₀ t ×ˢ Kset ⊆ unitCyl d :=
      (Set.prod_mono Ioc_subset_Icc_self Subset.rfl).trans hS_sub_Q₁
    calc ∫ s in s₀..t, (∫ y in Kset, |w s y|)
        = ∫ s in Set.Ioc s₀ t, (∫ y in Kset, |w s y|) :=
          intervalIntegral.integral_of_le hs₀_lt_t.le
      _ = ∫ z in Set.Ioc s₀ t ×ˢ Kset, |w z.1 z.2| := by
          rw [Measure.volume_eq_prod, setIntegral_prod _
            (by rw [← Measure.volume_eq_prod]; exact hint_w_Q₁.mono_set hIoc_sub)]
      _ ≤ ∫ z in unitCyl d, |w z.1 z.2| :=
          setIntegral_mono_set hint_w_Q₁ (ae_of_all _ fun _ ↦ abs_nonneg _)
            hIoc_sub.eventuallySubset
      _ ≤ vd * Aw := setIntegral_abs_le_volume_mul_average_rpow hp1.le hw_lp
  have hf_cont : ContinuousOn (Function.uncurry f) (unitCyl d) :=
    (hw_reg.continuousOn_deriv_time.sub
      ((continuousOn_const (c := κ)).mul hw_reg.continuousOn_laplacian)).congr
      fun z hz ↦ (hpde z.1 hz.1 z.2 hz.2).symm
  have hbound_delta : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      |∫ y, TauCeti.heatKernel (κ * δ) (x - y) * (spatialCutoff y * w t y)| ≤
        interiorHeatConst d p κ * (Aw + Af) := by
    intro δ hδ
    have hduhamel := unit_cutoff_duhamel_eq hκ hw_reg hpde ht hδ.1 x
    let K₀ : ℝ := (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * (d ! : ℝ) * Real.exp 1
    let K₁ : ℝ := 8 * (4 * π) ^ (-(d : ℝ) / 2) * 64 ^ d * ((d + 1)! : ℝ) * Real.exp 1
    let Blap : ℝ := 4 * (64 / 13) ^ 2 * stC2 + 2 * (d : ℝ) * (64 / 13) * stC1
    let Bgrad : ℝ := 2 * (64 / 13) * stC1
    let Ct : ℝ := 8 * stC1 * (π * κ) ^ (-(d : ℝ) / 2) * vd
    let Cx : ℝ := κ * (K₀ * Blap + 2 * K₁ * Bgrad) * vd
    let γ : ℝ := (d : ℝ) / (2 * (p - 1))
    let Cf : ℝ := ((4 * π * κ) ^ (-γ) * (2 / (1 - γ))) ^ ((p - 1) / p) * vd ^ (1 / p)
    have hJt : |∫ s in s₀..t, ∫ y,
        TauCeti.heatKernel (κ * (t + δ - s)) (x - y) *
          (deriv temporalCutoff s * spatialCutoff y) * w s y| ≤ Ct * Aw := by
      refine (abs_Jt_unit_le hκ ht hδ hw_reg.continuousOn hslice_w_ii x).trans ?_
      calc (8 * stC1 * (π * κ) ^ (-(d : ℝ) / 2)) * ∫ s in s₀..t, ∫ y in Kset, |w s y|
          ≤ (8 * stC1 * (π * κ) ^ (-(d : ℝ) / 2)) * (vd * Aw) :=
            mul_le_mul_of_nonneg_left hslice_le_Q₁
              (mul_nonneg (mul_nonneg (by norm_num) stC1_nonneg) (by positivity))
        _ = Ct * Aw := by dsimp [Ct]; ring
    have hJx : |∫ s in s₀..t, κ * temporalCutoff s * ∫ y,
        (TauCeti.heatKernel (κ * (t + δ - s)) (x - y) * (Δ (spatialCutoff (d := d))) y -
          2 * fderiv ℝ (TauCeti.heatKernel (κ * (t + δ - s))) (x - y) (∇ spatialCutoff y)) *
          w s y| ≤ Cx * Aw := by
      refine (abs_Jx_unit_le hκ ht hδ hw_reg.continuousOn hslice_w_ii hx).trans ?_
      have hc_nn : 0 ≤ κ * (K₀ * Blap + 2 * K₁ * Bgrad) := by
        have := stC1_nonneg; have := stC2_nonneg
        dsimp only [K₀, K₁, Blap, Bgrad]; positivity
      calc (κ * (K₀ * Blap + 2 * K₁ * Bgrad)) * ∫ s in s₀..t, ∫ y in Kset, |w s y|
          ≤ (κ * (K₀ * Blap + 2 * K₁ * Bgrad)) * (vd * Aw) :=
            mul_le_mul_of_nonneg_left hslice_le_Q₁ hc_nn
        _ = Cx * Aw := by dsimp [Cx]; ring
    have hJf : |∫ s in s₀..t, ∫ y,
        TauCeti.heatKernel (κ * (t + δ - s)) (x - y) *
          (temporalCutoff s * spatialCutoff y) * f s y| ≤ Cf * Af :=
      abs_Jf_unit_le hp hκ ht hδ hf_cont hf_lp x
    have htri : |∫ y, TauCeti.heatKernel (κ * δ) (x - y) * (spatialCutoff y * w t y)| ≤
        (Ct + Cx) * Aw + Cf * Af := by
      rw [hduhamel]
      have h12 : |(∫ s in (-15 / 16 : ℝ)..t, ∫ y,
          TauCeti.heatKernel (κ * (t + δ - s)) (x - y) *
            (temporalCutoff s * spatialCutoff y) * f s y) +
        (∫ s in (-15 / 16 : ℝ)..t, ∫ y,
          TauCeti.heatKernel (κ * (t + δ - s)) (x - y) *
            (deriv temporalCutoff s * spatialCutoff y) * w s y) +
        (∫ s in (-15 / 16 : ℝ)..t, κ * temporalCutoff s * ∫ y,
          (TauCeti.heatKernel (κ * (t + δ - s)) (x - y) * (Δ (spatialCutoff (d := d))) y -
            2 * fderiv ℝ (TauCeti.heatKernel (κ * (t + δ - s))) (x - y) (∇ spatialCutoff y)) *
            w s y)| ≤ (Cf * Af + Ct * Aw) + Cx * Aw :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hJf hJt)) hJx)
      linarith [h12]
    have hconst_eq : interiorHeatConst d p κ = max (Ct + Cx) Cf := by
      rw [interiorHeatConst_def]; rfl
    rw [hconst_eq]
    calc |∫ y, TauCeti.heatKernel (κ * δ) (x - y) * (spatialCutoff y * w t y)|
        ≤ (Ct + Cx) * Aw + Cf * Af := htri
      _ ≤ max (Ct + Cx) Cf * Aw + max (Ct + Cx) Cf * Af :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hAw_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hAf_nn)
      _ = max (Ct + Cx) Cf * (Aw + Af) := by ring
  have hwt_cont_ball : ContinuousOn (w t) (Metric.ball 0 1) :=
    hw_reg.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ ⟨⟨by linarith [ht.1], ht.2⟩, hy⟩
  let g : Space d → ℝ := fun y ↦ spatialCutoff y * w t y
  have hg_ci := continuous_and_integrable_of_zero_outside (H := spatialCutoff)
    (contDiff_spatialCutoff (k := 0)).continuous
    (fun y hy ↦ spatialCutoff_eq_zero_of_norm_ge hy.le) hwt_cont_ball
  obtain ⟨Mg, hMg⟩ := hg_ci.1.bounded_above_of_compact_support
    hasCompactSupport_spatialCutoff.mul_right
  have hgx : g x = w t x := by
    dsimp only [g]
    rw [spatialCutoff_eq_one_of_norm_le ((mem_ball_zero_iff.mp hx).le.trans (by norm_num)), one_mul]
  have hconv_lim : Tendsto
      (fun δ : ℝ ↦ ∫ y, TauCeti.heatKernel (κ * δ) (x - y) * (spatialCutoff y * w t y))
      (𝓝[>] 0) (𝓝 (w t x)) := by
    have hscale : Tendsto (fun δ : ℝ ↦ (κ * δ, x)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 x) := by
      refine Tendsto.prodMk ?_ tendsto_const_nhds
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ mul_pos hκ hδ)
      have hc : Continuous fun δ : ℝ ↦ κ * δ := continuous_const.mul continuous_id
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 := (TauCeti.tendsto_heatKernel_convolution (E := Space d) (g := g) (M := Mg) (x₀ := x)
      hg_ci.1.aestronglyMeasurable (ae_of_all _ hMg) hg_ci.1.continuousAt).comp hscale
    rw [hgx] at h1
    refine h1.congr' (eventually_mem_nhdsWithin.mono fun δ _ ↦ ?_)
    dsimp only [Function.comp_apply, g]
    rw [convolution_def]
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using
      integral_sub_left_eq_self
        (fun y ↦ TauCeti.heatKernel (κ * δ) (x - y) * (spatialCutoff y * w t y)) volume x
  exact le_of_tendsto hconv_lim.abs
    (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun δ hδ ↦ hbound_delta δ hδ)

end UnitCylinderEstimate

end PaperLib.ParabolicBMO
