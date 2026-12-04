/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SmirnovDomains.Class
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneBoundary
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Boundary Absolute Continuity and Hardy Derivative Bound for Conformal Maps

This module develops (under standard Lean axioms) the $H^1(\mathbb{D})$ derivative theory and
absolutely continuous boundary parametrization for Carathéodory–Riemann conformal Jordan
parametrizations $\varphi : \overline{\mathbb{D}} \to \overline{\Omega}$ of rectifiable Jordan
domains $\Omega$:

1. **Conformal level-curve and disc $H^1$ bounds**:
   `PaperLib.SmirnovDomains.integral_norm_deriv_conformalLevelCurve_le` bounds the arc-length
   integral of
   $\varphi(r e^{it})$ ($0 < r < 1$) by `PaperLib.SmirnovDomains.pathLength γ a b`, and
   `PaperLib.SmirnovDomains.integral_norm_deriv_scaledCircleCurve_le` yields $\varphi' \in
   H^1(\mathbb{D})$ with
   bound $2 \cdot \mathrm{pathLength}(\gamma; a, b)$.
2. **Radial difference-quotient bridge and boundary absolute continuity**:
   `PaperLib.SmirnovDomains.tendsto_radial_diffQuot_of_tendsto_deriv`,
   `PaperLib.SmirnovDomains.conformalBoundary_integral_eq_sub_any`,
   `PaperLib.SmirnovDomains.isConformalBoundary_absolutelyContinuousOnInterval`,
   `PaperLib.SmirnovDomains.ae_hasDerivAt_conformalBoundary`, and
   `PaperLib.SmirnovDomains.ae_unitDiscRadialLimit_deriv_ne_zero`
   prove that $\theta \mapsto \varphi(e^{i\theta})$ is absolutely continuous on every real compact
   interval with derivative $i e^{i\theta} (\varphi')^*(e^{i\theta}) \ne 0$ almost everywhere.

The arc-length measure pushforward, Luzin Property (N), Bochner integral, contour integral, and
$L^\infty$ equivalences are developed in
`PaperLib.Analysis.Complex.SmirnovDomains.ConformalArcLength`.

## Main results

* `PaperLib.SmirnovDomains.integral_norm_deriv_conformalLevelCurve_le`,
  `PaperLib.SmirnovDomains.integral_norm_deriv_scaledCircleCurve_le`: level-curve length
  and $\varphi' \in H^1(\mathbb{D})$ bounds.
* `PaperLib.SmirnovDomains.conformalBoundary_integral_eq_sub_any`,
  `PaperLib.SmirnovDomains.isConformalBoundary_absolutelyContinuousOnInterval`,
  `PaperLib.SmirnovDomains.ae_hasDerivAt_conformalBoundary`,
  `PaperLib.SmirnovDomains.ae_unitDiscRadialLimit_deriv_ne_zero`: boundary FTC identity,
  absolute continuity, and a.e. nonzero radial derivative.

## References

* P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press (1970), Ch. 3 (Theorem 3.11).
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer (1992), Ch. 6.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-! ### 1. Level-Curve Length Bound and $\varphi' \in H^1(\mathbb{D})$ -/

section DerivativeHardyBound

private lemma unitCircleCurve_add (s t : ℝ) :
    unitCircleCurve s * unitCircleCurve t = unitCircleCurve (s + t) := by
  rw [unitCircleCurve_apply, unitCircleCurve_apply, unitCircleCurve_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma unitCircleCurve_add_two_pi (t : ℝ) :
    unitCircleCurve (t + 2 * Real.pi) = unitCircleCurve t := by
  rw [← unitCircleCurve_add, unitCircleCurve_two_pi, mul_one]

private lemma eVariationOn_conformalBoundary_eq {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Icc 0 (2 * Real.pi)) :
    eVariationOn (fun θ ↦ φ (unitCircleCurve θ)) (Icc θ₀ (θ₀ + 2 * Real.pi)) =
      eVariationOn γ (Icc a b) := by
  let ψ : ℝ → ℂ := fun θ ↦ φ (unitCircleCurve θ)
  obtain ⟨hγ, -, -, -, -, -, -, τ, hτ_cont, hτ_mono, hτa, hτb, hτ_eq⟩ :=
    (isConformalJordanParametrization_iff Ω γ a b φ).mp hφ
  have hvar0 : eVariationOn ψ (Icc 0 (2 * Real.pi)) = eVariationOn γ (Icc a b) := by
    have himg : τ '' Icc a b = Icc 0 (2 * Real.pi) := by
      rw [hτ_cont.image_Icc_of_monotoneOn hγ.le hτ_mono.monotoneOn, hτa, hτb]
    rw [← himg, ← eVariationOn.comp_eq_of_monotoneOn ψ τ hτ_mono.monotoneOn]
    exact eVariationOn.eq_of_eqOn fun t ht ↦ hτ_eq t ht
  have h2 : 2 * Real.pi ≤ θ₀ + 2 * Real.pi := by linarith [hθ₀.1]
  let σ : ℝ → ℝ := fun s ↦ s + 2 * Real.pi
  have hσ_mono : MonotoneOn σ (Icc 0 θ₀) := fun _ _ _ _ hst ↦ by dsimp only [σ]; linarith
  have hσ_cont : ContinuousOn σ (Icc 0 θ₀) :=
    (continuous_id.add continuous_const : Continuous σ).continuousOn
  have hσ_img : σ '' Icc 0 θ₀ = Icc (2 * Real.pi) (θ₀ + 2 * Real.pi) := by
    rw [hσ_cont.image_Icc_of_monotoneOn hθ₀.1 hσ_mono]; simp [σ]
  have hshift : eVariationOn ψ (Icc (2 * Real.pi) (θ₀ + 2 * Real.pi)) =
      eVariationOn ψ (Icc 0 θ₀) := by
    rw [← hσ_img, ← eVariationOn.comp_eq_of_monotoneOn ψ σ hσ_mono]
    exact eVariationOn.eq_of_eqOn fun s _ ↦ by
      dsimp only [ψ, σ, Function.comp_apply]; rw [unitCircleCurve_add_two_pi]
  change eVariationOn ψ (Icc θ₀ (θ₀ + 2 * Real.pi)) = eVariationOn γ (Icc a b)
  rw [← Icc_union_Icc_eq_Icc hθ₀.2 h2,
    eVariationOn.union ψ (isGreatest_Icc hθ₀.2) (isLeast_Icc h2), hshift, add_comm,
    ← eVariationOn.union ψ (isGreatest_Icc hθ₀.1) (isLeast_Icc hθ₀.2),
    Icc_union_Icc_eq_Icc hθ₀.1 hθ₀.2, hvar0]

private lemma eVariationOn_conformalLevelCurve_le {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    eVariationOn (conformalLevelCurve φ r) (Icc 0 (2 * Real.pi)) ≤ eVariationOn γ (Icc a b) := by
  classical
  have hγ := hφ.isRectifiableJordanCurve
  rw [eVariationOn]; refine iSup_le ?_
  rintro ⟨n, u, hu_mono, hu_mem⟩
  let d : ℕ → ℂ := fun i ↦
    conformalLevelCurve φ r (u (i + 1)) - conformalLevelCurve φ r (u i)
  let c : ℕ → ℂ := fun i ↦ if d i = 0 then 1 else (‖d i‖ : ℂ) / d i
  have hc_norm : ∀ i, ‖c i‖ = 1 := fun i ↦ by
    dsimp only [c]; split_ifs with h0
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hc_mul : ∀ i, c i * d i = (‖d i‖ : ℂ) := fun i ↦ by
    dsimp only [c]; split_ifs with h0
    · simp [h0]
    · exact div_mul_cancel₀ _ h0
  let H : ℂ → ℂ := fun z ↦
    ∑ i ∈ Finset.range n,
      c i * (φ (z * unitCircleCurve (u (i + 1))) - φ (z * unitCircleCurve (u i)))
  have hrot_diff : ∀ t : ℝ, DifferentiableOn ℂ (fun z ↦ φ (z * unitCircleCurve t))
      (ball (0 : ℂ) 1) := fun t ↦
    (unitDisc_eq_ball ▸ hφ.differentiableOn).comp (differentiableOn_id.mul_const _) fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, norm_unitCircleCurve, mul_one]; exact hz
  have hrot_cont : ∀ t : ℝ, ContinuousOn (fun z ↦ φ (z * unitCircleCurve t))
      (closure (ball (0 : ℂ) 1)) := fun t ↦ by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hφ.continuousOn_closedBall.comp (continuous_id.mul continuous_const).continuousOn
      fun z hz ↦ by
        rw [mem_closedBall_zero_iff] at hz ⊢; rw [norm_mul, norm_unitCircleCurve, mul_one]; exact hz
  have hd_H : DiffContOnCl ℂ H (ball (0 : ℂ) 1) :=
    ⟨(DifferentiableOn.sum (u := Finset.range n) fun i _ ↦
        ((hrot_diff (u (i + 1))).sub (hrot_diff (u i))).const_mul (c i)).congr
        fun z _ ↦ by simp [H],
     fun z hz ↦ tendsto_finsetSum (Finset.range n) fun i _ ↦
        continuousWithinAt_const.mul ((hrot_cont (u (i + 1)) z hz).sub (hrot_cont (u i) z hz))⟩
  have hfront : ∀ ζ ∈ frontier (ball (0 : ℂ) 1), ‖H ζ‖ ≤ pathLength γ a b := by
    intro ζ hζ
    rw [frontier_ball (0 : ℂ) one_ne_zero, ← image_unitCircleCurve_Icc] at hζ
    rcases hζ with ⟨θ₀, hθ₀, rfl⟩
    let ψ : ℝ → ℂ := fun θ ↦ φ (unitCircleCurve θ)
    let v : ℕ → ℝ := fun i ↦ θ₀ + u i
    have hv_mono : Monotone v := fun _ _ hij ↦ by dsimp only [v]; linarith [hu_mono hij]
    have hv_mem : ∀ i, v i ∈ Icc θ₀ (θ₀ + 2 * Real.pi) := fun i ↦
      ⟨by linarith [(hu_mem i).1], by linarith [(hu_mem i).2]⟩
    have hsum_le : ‖H (unitCircleCurve θ₀)‖ ≤
        ∑ i ∈ Finset.range n, ‖ψ (v (i + 1)) - ψ (v i)‖ := by
      calc ‖H (unitCircleCurve θ₀)‖
          ≤ ∑ i ∈ Finset.range n,
              ‖c i * (φ (unitCircleCurve θ₀ * unitCircleCurve (u (i + 1))) -
                φ (unitCircleCurve θ₀ * unitCircleCurve (u i)))‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range n, ‖ψ (v (i + 1)) - ψ (v i)‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, hc_norm i, one_mul, unitCircleCurve_add, unitCircleCurve_add]
    have hed : ENNReal.ofReal (∑ i ∈ Finset.range n, ‖ψ (v (i + 1)) - ψ (v i)‖) ≤
        eVariationOn γ (Icc a b) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      simp_rw [← dist_eq_norm, ← edist_dist]
      exact (eVariationOn.sum_le hv_mono hv_mem).trans_eq (eVariationOn_conformalBoundary_eq hφ hθ₀)
    have hreal : ∑ i ∈ Finset.range n, ‖ψ (v (i + 1)) - ψ (v i)‖ ≤ pathLength γ a b := by
      rw [pathLength_def]
      simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using
        ENNReal.toReal_mono hγ.boundedVariationOn hed
    exact hsum_le.trans hreal
  have hr_cl : (r : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]; exact hr.2.le
  have hHr_le : ‖H (r : ℂ)‖ ≤ pathLength γ a b :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd_H hfront hr_cl
  have hHr_eq : H (r : ℂ) = ((∑ i ∈ Finset.range n, ‖d i‖ : ℝ) : ℂ) := by
    have hterm : ∀ t : ℝ, φ ((r : ℂ) * unitCircleCurve t) = conformalLevelCurve φ r t := fun t ↦ by
      rw [conformalLevelCurve_apply, scaledCircleCurve_apply, unitCircleCurve_apply]
    simp_rw [H, hterm]
    calc ∑ i ∈ Finset.range n, c i * d i
        = ∑ i ∈ Finset.range n, (‖d i‖ : ℂ) := Finset.sum_congr rfl fun i _ ↦ hc_mul i
      _ = ((∑ i ∈ Finset.range n, ‖d i‖ : ℝ) : ℂ) := by push_cast; rfl
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n, ‖d i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [hHr_eq, Complex.norm_real, Real.norm_of_nonneg hsum_nonneg] at hHr_le
  calc ∑ i ∈ Finset.range n,
        edist (conformalLevelCurve φ r (u (i + 1))) (conformalLevelCurve φ r (u i))
      = ENNReal.ofReal (∑ i ∈ Finset.range n, ‖d i‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal (pathLength γ a b) := ENNReal.ofReal_le_ofReal hHr_le
    _ = eVariationOn γ (Icc a b) := by
        rw [pathLength_def, ENNReal.ofReal_toReal hγ.boundedVariationOn]

private lemma contDiff_conformalLevelCurve {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ unitDisc)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : ContDiff ℝ 1 (conformalLevelCurve φ r) := by
  have h_eq : conformalLevelCurve φ r = φ ∘ scaledCircleCurve r :=
    funext fun t ↦ conformalLevelCurve_apply φ r t
  have hsc_c1 : ContDiff ℝ 1 (scaledCircleCurve r) := by
    rw [show scaledCircleCurve r = fun t : ℝ ↦ (r : ℂ) * Complex.exp (t * Complex.I) from
      funext (scaledCircleCurve_apply r)]
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hφ_c1 : ContDiffOn ℝ 1 φ unitDisc := (hφ.contDiffOn isOpen_unitDisc).restrict_scalars ℝ
  rw [h_eq]
  exact contDiff_iff_contDiffAt.mpr fun t ↦
    (hφ_c1.contDiffAt (isOpen_unitDisc.mem_nhds
      (scaledCircleCurve_mem_unitDisc hr0 hr1 t))).comp t hsc_c1.contDiffAt

/-- Total-variation length bound for conformal level curves: for any Carathéodory–Riemann
conformal Jordan parametrization $\varphi$ of $\gamma$ on $[a, b]$ and $r \in (0, 1)$,
$\int_0^{2\pi} \|(\varphi(r e^{it}))'\|\,dt \le \mathrm{pathLength}(\gamma; a, b)$. -/
theorem integral_norm_deriv_conformalLevelCurve_le
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (conformalLevelCurve φ r) t‖ ≤ pathLength γ a b := by
  let η_r : ℝ → ℂ := conformalLevelCurve φ r
  have hη_c1 : ContDiff ℝ 1 η_r := contDiff_conformalLevelCurve hφ.differentiableOn hr.1.le hr.2
  have hint_Ioc : IntegrableOn (fun t ↦ ‖deriv η_r t‖) (Ioc 0 (2 * Real.pi)) volume :=
    (hη_c1.continuous_deriv le_rfl).norm.integrableOn_Ioc
  have hevar_eq : eVariationOn η_r (Icc 0 (2 * Real.pi)) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv η_r t‖) := by
    have hAC : AbsolutelyContinuousOnInterval η_r 0 (2 * Real.pi) :=
      (hη_c1.contDiffOn (s := uIcc 0 (2 * Real.pi))).absolutelyContinuousOnInterval
    have hev := hAC.eVariationOn_eq_lintegral_enorm_deriv
    rw [uIcc_of_le Real.two_pi_pos.le, uIoc_of_le Real.two_pi_pos.le] at hev
    rw [hev, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal hint_Ioc (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ (ofReal_norm _).symm
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv η_r t‖ :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _
  have hle_evar := eVariationOn_conformalLevelCurve_le hφ hr
  rw [hevar_eq] at hle_evar
  rw [pathLength_def]
  simpa only [ENNReal.toReal_ofReal hint_nonneg] using
    ENNReal.toReal_mono hφ.isRectifiableJordanCurve.boundedVariationOn hle_evar

private lemma poissonKernel_mul_unitCircleCurve_symm (s θ t : ℝ) :
    poissonKernel ((s : ℂ) * unitCircleCurve θ) t =
      poissonKernel ((s : ℂ) * unitCircleCurve t) θ := by
  simp only [poissonKernel_def, norm_mul, norm_unitCircleCurve, mul_one]
  congr 1
  have hfac : Complex.exp ((t : ℂ) * Complex.I) - (s : ℂ) * unitCircleCurve θ =
      Complex.exp ((t : ℂ) * Complex.I) *
        (1 - (s : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) := by
    rw [unitCircleCurve_apply, mul_sub, mul_one, mul_left_comm, ← Complex.exp_add,
      show (t : ℂ) * Complex.I + ((θ - t : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I by
        push_cast; ring]
  have hfac2 : Complex.exp ((θ : ℂ) * Complex.I) - (s : ℂ) * unitCircleCurve t =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (1 - (s : ℂ) * Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I)) := by
    rw [unitCircleCurve_apply, mul_sub, mul_one, mul_left_comm, ← Complex.exp_add,
      show (θ : ℂ) * Complex.I + ((t - θ : ℝ) : ℂ) * Complex.I = (t : ℂ) * Complex.I by
        push_cast; ring]
  have hconj : starRingEnd ℂ (1 - (s : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) =
      1 - (s : ℂ) * Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I) := by
    simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I]
    rw [show (((θ - t : ℝ) : ℂ) * -Complex.I) = ((t - θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
  rw [hfac, hfac2, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I, one_mul, one_mul, ← hconj, Complex.norm_conj]

/-- **Conformal derivative Hardy-space membership** ($\varphi' \in H^1(\mathbb{D})$): for any
Carathéodory–Riemann conformal Jordan parametrization $\varphi$ of $\gamma$ on $[a, b]$ and every
$r \in (0, 1)$, $\int_0^{2\pi} \|\varphi'(r e^{i\theta})\|\,d\theta \le 2\,\mathrm{length}(\gamma)$.
-/
theorem integral_norm_deriv_scaledCircleCurve_le
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve r θ)‖ ≤ 2 * pathLength γ a b := by
  have h_half_ge : ∀ {s : ℝ}, 1 / 2 ≤ s → s < 1 →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve s θ)‖ ≤
        2 * pathLength γ a b := by
    intro s hs12 hs1
    have hs0 : 0 < s := by linarith
    have hcont_l : Continuous (fun θ ↦ ‖deriv (conformalLevelCurve φ s) θ‖) :=
      ((contDiff_conformalLevelCurve hφ.differentiableOn hs0.le hs1).continuous_deriv le_rfl).norm
    have hcont_d : Continuous (fun θ ↦ ‖deriv φ (scaledCircleCurve s θ)‖) :=
      ((hφ.differentiableOn.deriv isOpen_unitDisc).continuousOn.comp_continuous
        (scaledCircleCurve_eq_circleMap s ▸ continuous_circleMap 0 s)
        fun θ ↦ scaledCircleCurve_mem_unitDisc hs0.le hs1 θ).norm
    have hderiv_eq : ∀ θ : ℝ,
        ‖deriv (conformalLevelCurve φ s) θ‖ = s * ‖deriv φ (scaledCircleCurve s θ)‖ := by
      intro θ
      rw [(hasDerivAt_conformalLevelCurve hφ.differentiableOn hs0.le hs1 θ).deriv,
        deriv_scaledCircleCurve, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
    have hmono : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve s θ)‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * ‖deriv (conformalLevelCurve φ s) θ‖ :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (hcont_d.intervalIntegrable _ _) ((continuous_const.mul hcont_l).intervalIntegrable _ _)
        fun θ _ ↦ by
          rw [hderiv_eq θ]; nlinarith [norm_nonneg (deriv φ (scaledCircleCurve s θ))]
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (integral_norm_deriv_conformalLevelCurve_le hφ ⟨hs0, hs1⟩) zero_le_two)
  by_cases h12 : 1 / 2 ≤ r
  · exact h_half_ge h12 hr.2
  · push Not at h12
    let G : ℂ → ℂ := fun z ↦ deriv φ ((1 / 2 : ℂ) * z)
    have hG_diff_big : DifferentiableOn ℂ G (ball (0 : ℂ) (3 / 2 : ℝ)) := by
      refine (hφ.differentiableOn.deriv isOpen_unitDisc).comp
        (differentiableOn_const _ |>.mul differentiableOn_id) fun z hz ↦ ?_
      rw [mem_unitDisc_iff, norm_mul, (by norm_num : ‖(1 / 2 : ℂ)‖ = 1 / 2)]
      linarith [mem_ball_zero_iff.mp hz]
    have hG_diff : DifferentiableOn ℂ G unitDisc :=
      hG_diff_big.mono fun z hz ↦ by
        rw [mem_unitDisc_iff] at hz; rw [mem_ball_zero_iff]; linarith
    have hG_cont_cl : ContinuousOn G (closedBall (0 : ℂ) 1) :=
      hG_diff_big.continuousOn.mono fun z hz ↦ by
        rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; linarith
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hG_cont_cl
    have hG_bd : ∃ C : ℝ, ∀ s ∈ Ioo (0 : ℝ) 1,
        ∫ t in (0 : ℝ)..(2 * Real.pi), ‖G (scaledCircleCurve s t)‖ ≤ C := by
      refine ⟨2 * Real.pi * max M 0, fun s hs ↦ ?_⟩
      refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hG_diff.continuousOn.comp_continuous
          (scaledCircleCurve_eq_circleMap s ▸ continuous_circleMap 0 s)
          fun t ↦ scaledCircleCurve_mem_unitDisc hs.1.le hs.2 t).norm.intervalIntegrable _ _)
        ((continuous_const : Continuous fun _ : ℝ ↦ max M 0).intervalIntegrable _ _)
        fun t _ ↦ ?_).trans_eq ?_
      · refine (hM _ ?_).trans (le_max_left M 0)
        rw [mem_closedBall_zero_iff, scaledCircleCurve_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hs.2.le
      · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    have hG_lim : ∀ t : ℝ, unitDiscRadialLimit G t = deriv φ (scaledCircleCurve (1 / 2) t) := by
      intro t
      have hG_eq : G (unitCircleCurve t) = deriv φ (scaledCircleCurve (1 / 2) t) := by
        dsimp only [G]
        rw [scaledCircleCurve_apply, unitCircleCurve_apply]; push_cast; ring_nf
      rw [← hG_eq]
      refine unitDiscRadialLimit_eq_of_tendsto ?_
      have hmaps : MapsTo (fun s : ℝ ↦ scaledCircleCurve s t) (Ioo 0 1) (closedBall (0 : ℂ) 1) :=
        fun s hs ↦ by
          dsimp only
          rw [mem_closedBall_zero_iff, scaledCircleCurve_apply, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hs.2.le
      have h1_mem : unitCircleCurve t ∈ closedBall (0 : ℂ) 1 :=
        mem_closedBall_zero_iff.mpr (norm_unitCircleCurve t).le
      have hcont_s : ContinuousWithinAt (fun s : ℝ ↦ scaledCircleCurve s t) (Iio 1) 1 := by
        simp_rw [scaledCircleCurve_apply]
        exact (Complex.continuous_ofReal.continuousAt.mul continuousAt_const).continuousWithinAt
      have hc := (hG_cont_cl _ h1_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [scaledCircleCurve_apply, Complex.ofReal_one, one_mul,
            unitCircleCurve_apply] using hcont_s.tendsto)
          (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ hmaps hs))
      simpa only [Function.comp_def] using hc
    have h2r_mem : ∀ θ : ℝ, ((2 * r : ℝ) : ℂ) * unitCircleCurve θ ∈ unitDisc := fun θ ↦ by
      rw [mem_unitDisc_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hr.1]), norm_unitCircleCurve, mul_one]
      linarith
    have hpt : ∀ θ : ℝ, ‖deriv φ (scaledCircleCurve r θ)‖ ≤
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          poissonKernel ((2 * r : ℂ) * unitCircleCurve θ) t *
            ‖deriv φ (scaledCircleCurve (1 / 2) t)‖ := fun θ ↦ by
      have hwθ : (2 * r : ℂ) * unitCircleCurve θ ∈ unitDisc := by
        simpa using h2r_mem θ
      have hrep := eq_poissonIntegral_unitDiscRadialLimit_of_hardyOne hG_diff hG_bd hwθ
      have hLHS : ‖G ((2 * r : ℂ) * unitCircleCurve θ)‖ = ‖deriv φ (scaledCircleCurve r θ)‖ := by
        dsimp only [G]
        rw [show (1 / 2 : ℂ) * ((2 * r : ℂ) * unitCircleCurve θ) = scaledCircleCurve r θ by
          rw [scaledCircleCurve_apply, unitCircleCurve_apply]; ring]
      rw [← hLHS, hrep, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      refine mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm
        Real.two_pi_pos.le).trans_eq (intervalIntegral.integral_congr fun t _ ↦ ?_))
        (by positivity)
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (poissonKernel_nonneg hwθ t), hG_lim t]
    have hcont_d : Continuous (fun θ ↦ ‖deriv φ (scaledCircleCurve r θ)‖) :=
      ((hφ.differentiableOn.deriv isOpen_unitDisc).continuousOn.comp_continuous
        (scaledCircleCurve_eq_circleMap r ▸ continuous_circleMap 0 r)
        fun θ ↦ scaledCircleCurve_mem_unitDisc hr.1.le hr.2 θ).norm
    have hcont_g : Continuous (fun t ↦ ‖deriv φ (scaledCircleCurve (1 / 2) t)‖) :=
      ((hφ.differentiableOn.deriv isOpen_unitDisc).continuousOn.comp_continuous
        (scaledCircleCurve_eq_circleMap (1 / 2) ▸ continuous_circleMap 0 (1 / 2))
        fun t ↦ scaledCircleCurve_mem_unitDisc (by norm_num) (by norm_num) t).norm
    have hcont_K : Continuous (fun p : ℝ × ℝ ↦
        poissonKernel ((2 * r : ℂ) * unitCircleCurve p.1) p.2) := by
      have hden : ∀ p : ℝ × ℝ,
          ‖Complex.exp ((p.2 : ℂ) * Complex.I) - (2 * r : ℂ) * unitCircleCurve p.1‖ ^ 2 ≠ 0 :=
        fun p ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
          have hn := congrArg norm h
          rw [Complex.norm_exp_ofReal_mul_I] at hn
          have hm := mem_unitDisc_iff.mp (h2r_mem p.1)
          simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hm
          linarith))
      have heq : (fun p : ℝ × ℝ ↦ poissonKernel ((2 * r : ℂ) * unitCircleCurve p.1) p.2) =
          fun p : ℝ × ℝ ↦
            (1 - ‖(2 * r : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)‖ ^ 2) /
              ‖Complex.exp ((p.2 : ℂ) * Complex.I) -
                (2 * r : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)‖ ^ 2 :=
        funext fun p ↦ by rw [poissonKernel_def, unitCircleCurve_apply]
      rw [heq]
      exact Continuous.div (by fun_prop) (by fun_prop) hden
    have hcont_F : Continuous (fun p : ℝ × ℝ ↦
        poissonKernel ((2 * r : ℂ) * unitCircleCurve p.1) p.2 *
          ‖deriv φ (scaledCircleCurve (1 / 2) p.2)‖) :=
      hcont_K.mul (hcont_g.comp continuous_snd)
    have hRHS_cont : Continuous (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        poissonKernel ((2 * r : ℂ) * unitCircleCurve θ) t *
          ‖deriv φ (scaledCircleCurve (1 / 2) t)‖) :=
      continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_F 0 (2 * Real.pi))
    have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi),
          poissonKernel ((2 * r : ℂ) * unitCircleCurve θ) t *
            ‖deriv φ (scaledCircleCurve (1 / 2) t)‖ =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel ((2 * r : ℂ) * unitCircleCurve θ) t *
            ‖deriv φ (scaledCircleCurve (1 / 2) t)‖ := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have hprod : Integrable (fun p : ℝ × ℝ ↦
            poissonKernel ((2 * r : ℂ) * unitCircleCurve p.1) p.2 *
              ‖deriv φ (scaledCircleCurve (1 / 2) p.2)‖)
          ((volume.restrict (Ioc 0 (2 * Real.pi))).prod
            (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact (hcont_F.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      exact integral_integral_swap hprod
    have hinner : ∀ t : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel ((2 * r : ℂ) * unitCircleCurve θ) t *
          ‖deriv φ (scaledCircleCurve (1 / 2) t)‖ =
        (2 * Real.pi) * ‖deriv φ (scaledCircleCurve (1 / 2) t)‖ := fun t ↦ by
      rw [intervalIntegral.integral_mul_const]
      congr 1
      have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel ((2 * r : ℂ) * unitCircleCurve θ) t =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            poissonKernel (((2 * r : ℝ) : ℂ) * unitCircleCurve t) θ :=
        intervalIntegral.integral_congr fun θ _ ↦ by
          rw [show (2 * r : ℂ) = ((2 * r : ℝ) : ℂ) by push_cast; rfl]
          exact poissonKernel_mul_unitCircleCurve_symm (2 * r) θ t
      have h1_rep := eq_poissonIntegral_unitDiscRadialLimit_of_hardyOne
        (F := fun _ : ℂ ↦ (1 : ℂ)) (differentiableOn_const 1)
        ⟨2 * Real.pi, fun _ _ ↦ by simp [intervalIntegral.integral_const, smul_eq_mul]⟩
        (h2r_mem t)
      have h1_int : ((1 : ℝ) : ℂ) = ((((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel (((2 * r : ℝ) : ℂ) * unitCircleCurve t) θ : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        refine h1_rep.trans ?_
        congr 1
        rw [intervalIntegral.integral_congr fun θ _ ↦ by rw [unitDiscRadialLimit_const, mul_one],
          ← intervalIntegral.integral_ofReal]
      have h1_re : (1 : ℝ) = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel (((2 * r : ℝ) : ℂ) * unitCircleCurve t) θ := Complex.ofReal_inj.mp h1_int
      rw [hcongr]
      calc ∫ θ in (0 : ℝ)..(2 * Real.pi),
            poissonKernel (((2 * r : ℝ) : ℂ) * unitCircleCurve t) θ
          = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              poissonKernel (((2 * r : ℝ) : ℂ) * unitCircleCurve t) θ) := by
            rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
        _ = 2 * Real.pi := by rw [← h1_re, mul_one]
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve r θ)‖
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            poissonKernel ((2 * r : ℂ) * unitCircleCurve θ) t *
              ‖deriv φ (scaledCircleCurve (1 / 2) t)‖ :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hcont_d.intervalIntegrable _ _) (hRHS_cont.intervalIntegrable _ _) fun θ _ ↦ hpt θ
      _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi),
            poissonKernel ((2 * r : ℂ) * unitCircleCurve θ) t *
              ‖deriv φ (scaledCircleCurve (1 / 2) t)‖ := intervalIntegral.integral_const_mul _ _
      _ = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            (2 * Real.pi) * ‖deriv φ (scaledCircleCurve (1 / 2) t)‖ := by
          rw [hswap]; congr 1; exact intervalIntegral.integral_congr fun t _ ↦ hinner t
      _ = ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve (1 / 2) t)‖ := by
          rw [intervalIntegral.integral_const_mul, ← mul_assoc,
            inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
      _ ≤ 2 * pathLength γ a b := h_half_ge le_rfl (by norm_num)

end DerivativeHardyBound

/-! ### 2. Radial Difference Quotients and Boundary Absolute Continuity -/

section BoundaryAbsoluteContinuity

/-- **Radial difference-quotient transfer**: if $\varphi$ is holomorphic on $\mathbb{D}$,
continuous on $\overline{\mathbb{D}}$, and $\varphi'(r e^{i\theta_0}) \to L$ as $r \to 1^-$,
then $(\varphi(r e^{i\theta_0}) - \varphi(e^{i\theta_0})) / ((r - 1) e^{i\theta_0}) \to L$. -/
theorem tendsto_radial_diffQuot_of_tendsto_deriv {φ : ℂ → ℂ} {θ₀ : ℝ} {L : ℂ}
    (hφ_diff : DifferentiableOn ℂ φ unitDisc)
    (hφ_cont : ContinuousOn φ (closedBall (0 : ℂ) 1))
    (hderiv : Tendsto (fun r : ℝ ↦ deriv φ (scaledCircleCurve r θ₀))
      (nhdsWithin 1 (Iio 1)) (𝓝 L)) :
    Tendsto (fun r : ℝ ↦
      (φ ((r : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) /
        (((r : ℂ) - 1) * unitCircleCurve θ₀)) (nhdsWithin 1 (Iio 1)) (𝓝 L) := by
  set ξ : ℂ := unitCircleCurve θ₀
  have hξ_norm : ‖ξ‖ = 1 := norm_unitCircleCurve θ₀
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ_norm ▸ one_ne_zero)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hderiv (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (1 / 2), lt_min hδ₁_pos (by norm_num), fun r hr hdist ↦ ?_⟩
  have hr1 : r < 1 := hr
  have hr_pos : 0 < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr1), neg_sub] at hdist
    linarith [min_le_right δ₁ (1 / 2)]
  have hmvt_s : ∀ s ∈ Ioo r 1,
      ‖(φ ((s : ℂ) * ξ) - φ ((r : ℂ) * ξ)) - L * (((s - r : ℝ) : ℂ) * ξ)‖ ≤
        (ε / 2) * (s - r) :=
    fun s hs ↦ by
      let g : ℝ → ℂ := fun t ↦ φ ((t : ℂ) * ξ) - L * ((t : ℂ) * ξ)
      have hmem_Icc : ∀ t ∈ Icc r s, (t : ℂ) * ξ ∈ unitDisc := fun t ht ↦ by
        rw [mem_unitDisc_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hr_pos.le.trans ht.1), hξ_norm, mul_one]
        exact ht.2.trans_lt hs.2
      have hg_deriv : ∀ t ∈ uIcc r s, HasDerivAt g ((deriv φ ((t : ℂ) * ξ) - L) * ξ) t :=
        fun t ht ↦ by
          rw [uIcc_of_le hs.1.le] at ht
          have hφ_at :=
            (hφ_diff.differentiableAt (isOpen_unitDisc.mem_nhds (hmem_Icc t ht))).hasDerivAt
          have hline : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * ξ) ξ t := by
            simpa using (hasDerivAt_id t).ofReal_comp.mul_const ξ
          have hcomp := (hφ_at.scomp t hline).sub (hline.const_mul L)
          rw [smul_eq_mul, mul_comm ξ, ← sub_mul] at hcomp
          exact hcomp
      have hg'_int : IntervalIntegrable (fun t ↦ (deriv φ ((t : ℂ) * ξ) - L) * ξ) volume r s := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le]
        refine ContinuousOn.integrableOn_Icc ?_
        exact (((hφ_diff.deriv isOpen_unitDisc).continuousOn.comp
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) hmem_Icc).sub
          continuousOn_const).mul continuousOn_const
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_int
      have hbd : ∀ t ∈ uIoc r s, ‖(deriv φ ((t : ℂ) * ξ) - L) * ξ‖ ≤ ε / 2 := fun t ht ↦ by
        rw [uIoc_of_le hs.1.le] at ht
        have ht_lt : t < 1 := ht.2.trans_lt hs.2
        have ht_dist : dist t 1 < δ₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt), neg_sub]
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr1), neg_sub] at hdist
          linarith [ht.1, min_le_left δ₁ (1 / 2)]
        have hd := hδ₁ ht_lt ht_dist
        rw [dist_eq_norm, scaledCircleCurve_apply] at hd
        rw [norm_mul, hξ_norm, mul_one]
        simpa only [ξ, unitCircleCurve_apply] using hd.le
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [hint_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)] at hnorm
      refine hnorm.trans_eq' ?_
      congr 1; dsimp [g]; push_cast; ring_nf
  have hlim_s : Tendsto (fun s : ℝ ↦
        ‖(φ ((s : ℂ) * ξ) - φ ((r : ℂ) * ξ)) - L * (((s - r : ℝ) : ℂ) * ξ)‖)
      (nhdsWithin 1 (Iio 1))
      (𝓝 ‖(φ ξ - φ ((r : ℂ) * ξ)) - L * (((1 - r : ℝ) : ℂ) * ξ)‖) := by
    have hcont_at : ContinuousWithinAt (fun s : ℝ ↦ (s : ℂ) * ξ) (Iio 1) 1 :=
      (Complex.continuous_ofReal.continuousAt.mul continuousAt_const).continuousWithinAt
    have hφ_lim : Tendsto (fun s : ℝ ↦ φ ((s : ℂ) * ξ)) (nhdsWithin 1 (Iio 1)) (𝓝 (φ ξ)) := by
      have hmaps : MapsTo (fun s : ℝ ↦ (s : ℂ) * ξ) (Ioo 0 1) (closedBall (0 : ℂ) 1) :=
        fun s hs ↦ by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs.1.le, hξ_norm, mul_one]; exact hs.2.le
      have h1_mem : (1 : ℂ) * ξ ∈ closedBall (0 : ℂ) 1 := by
        rw [one_mul, mem_closedBall_zero_iff, hξ_norm]
      have hc := (hφ_cont _ h1_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [Complex.ofReal_one] using hcont_at.tendsto)
          (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ hmaps hs))
      simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using hc
    have hlin_lim : Tendsto (fun s : ℝ ↦ L * (((s - r : ℝ) : ℂ) * ξ))
        (nhdsWithin 1 (Iio 1)) (𝓝 (L * (((1 - r : ℝ) : ℂ) * ξ))) :=
      tendsto_const_nhds.mul ((Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const)).continuousWithinAt.tendsto.mul tendsto_const_nhds)
    exact ((hφ_lim.sub tendsto_const_nhds).sub hlin_lim).norm
  have hm_r : ‖(φ ξ - φ ((r : ℂ) * ξ)) - L * (((1 - r : ℝ) : ℂ) * ξ)‖ ≤ (ε / 2) * (1 - r) :=
    le_of_tendsto_of_tendsto hlim_s
      (tendsto_const_nhds.mul ((tendsto_id.sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds))
      (Filter.Eventually.mono (Ioo_mem_nhdsLT hr1) fun s hs ↦ hmvt_s s hs)
  have hr_sub_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hden0 : ((r : ℂ) - 1) * ξ ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hr1.ne)) hξ0
  have hden1 : ((1 - r : ℝ) : ℂ) * ξ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_sub_pos.ne') hξ0
  have heq_q : (φ ((r : ℂ) * ξ) - φ ξ) / (((r : ℂ) - 1) * ξ) - L =
      ((φ ξ - φ ((r : ℂ) * ξ)) - L * (((1 - r : ℝ) : ℂ) * ξ)) / (((1 - r : ℝ) : ℂ) * ξ) := by
    rw [sub_eq_add_neg, div_add' _ _ _ hden0, div_eq_div_iff hden0 hden1]
    push_cast; ring
  rw [dist_eq_norm, heq_q, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr_sub_pos.le, hξ_norm, mul_one]
  exact ((div_le_iff₀ hr_sub_pos).mpr hm_r).trans_lt (half_lt_self hε)

private lemma periodic_unitDiscRadialLimit (g : ℂ → ℂ) :
    Function.Periodic (unitDiscRadialLimit g) (2 * Real.pi) := fun θ ↦ by
  simp only [unitDiscRadialLimit_def, scaledCircleCurve_apply,
    show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma conformalBoundary_intervalIntegrable_deriv_limit
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (c d : ℝ) :
    IntervalIntegrable
      (fun θ ↦ Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ) volume c d := by
  have hbd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve r θ)‖ ≤ C :=
    ⟨2 * pathLength γ a b, fun r hr ↦ integral_norm_deriv_scaledCircleCurve_le hφ hr⟩
  have hint0 := intervalIntegrable_unitDiscRadialLimit_of_hardyOne
    (hφ.differentiableOn.deriv isOpen_unitDisc) hbd
  have hrot_cont : Continuous (fun θ : ℝ ↦ Complex.I * unitCircleCurve θ) := by
    simp_rw [unitCircleCurve_apply]; fun_prop
  have hmul : IntervalIntegrable
      (fun θ ↦ Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ)
      volume 0 (0 + 2 * Real.pi) := by
    rw [zero_add]
    exact hint0.continuousOn_mul hrot_cont.continuousOn
  have hper : Function.Periodic
      (fun θ ↦ Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ) (2 * Real.pi) :=
    fun θ ↦ by dsimp only; rw [unitCircleCurve_add_two_pi, periodic_unitDiscRadialLimit]
  exact hper.intervalIntegrable Real.two_pi_pos.ne' hmul c d

private lemma intervalIntegrable_deriv_conformalLevelCurve
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c d : ℝ) :
    IntervalIntegrable
      (fun θ ↦ (r : ℂ) * Complex.I * unitCircleCurve θ * deriv φ (scaledCircleCurve r θ))
      volume c d := by
  have hr_int0 : IntervalIntegrable (fun θ ↦ deriv φ (scaledCircleCurve r θ)) volume c d :=
    ((hφ.differentiableOn.deriv isOpen_unitDisc).continuousOn.comp_continuous
      (scaledCircleCurve_eq_circleMap r ▸ continuous_circleMap 0 r)
      fun θ ↦ scaledCircleCurve_mem_unitDisc hr0 hr1 θ).intervalIntegrable c d
  have hrot_cont : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.I * unitCircleCurve θ) := by
    simp_rw [unitCircleCurve_apply]; fun_prop
  exact hr_int0.continuousOn_mul hrot_cont.continuousOn

private lemma tendsto_conformal_scaledCircleCurve
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (θ : ℝ) :
    Tendsto (fun r : ℝ ↦ φ (scaledCircleCurve r θ))
      (nhdsWithin 1 (Iio 1)) (𝓝 (φ (unitCircleCurve θ))) := by
  have hmaps : MapsTo (fun r : ℝ ↦ scaledCircleCurve r θ) (Ioo 0 1) (closedBall (0 : ℂ) 1) :=
    fun r hr ↦ by
      dsimp only
      rw [mem_closedBall_zero_iff, scaledCircleCurve_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2.le
  have h1_mem : unitCircleCurve θ ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.mpr (norm_unitCircleCurve θ).le
  have hcont_r : ContinuousWithinAt (fun r : ℝ ↦ scaledCircleCurve r θ) (Iio 1) 1 := by
    simp_rw [scaledCircleCurve_apply]
    exact (Complex.continuous_ofReal.continuousAt.mul continuousAt_const).continuousWithinAt
  have hc := (hφ.continuousOn_closedBall _ h1_mem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [scaledCircleCurve_apply, Complex.ofReal_one, one_mul,
        unitCircleCurve_apply] using hcont_r.tendsto)
      (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ hmaps hr))
  simpa only [Function.comp_def] using hc

private lemma conformalBoundary_integral_eq_sub
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {c d : ℝ} (hcd : c ≤ d) :
    ∫ θ in c..d, Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ =
      φ (unitCircleCurve d) - φ (unitCircleCurve c) := by
  have hbd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve r θ)‖ ≤ C :=
    ⟨2 * pathLength γ a b, fun r hr ↦ integral_norm_deriv_scaledCircleCurve_le hφ hr⟩
  have hφ'_diff := hφ.differentiableOn.deriv isOpen_unitDisc
  have hL1 := tendsto_integral_norm_sub_unitDiscRadialLimit_of_hardyOne hφ'_diff hbd
  have hL1_cd : Tendsto (fun r : ℝ ↦
        ∫ θ in c..d, ‖deriv φ (scaledCircleCurve r θ) - unitDiscRadialLimit (deriv φ) θ‖)
      (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max |c| |d| / (2 * Real.pi))
    have hcd_sub : Icc c d ⊆ Icc (-(N : ℝ) * (2 * Real.pi)) ((N : ℝ) * (2 * Real.pi)) := by
      have hm := (div_lt_iff₀ Real.two_pi_pos).mp hN
      have hc_le : |c| < (N : ℝ) * (2 * Real.pi) := (le_max_left _ _).trans_lt hm
      have hd_le : |d| < (N : ℝ) * (2 * Real.pi) := (le_max_right _ _).trans_lt hm
      exact Icc_subset_Icc (by linarith [(abs_lt.mp hc_le).1]) (by linarith [(abs_lt.mp hd_le).2])
    have hshift : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫ θ in c..d, ‖deriv φ (scaledCircleCurve r θ) - unitDiscRadialLimit (deriv φ) θ‖ ≤
          ((2 * N : ℕ) : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖deriv φ (scaledCircleCurve r θ) - unitDiscRadialLimit (deriv φ) θ‖ := by
      intro r hr
      let f_r : ℝ → ℝ := fun θ ↦
        ‖deriv φ (scaledCircleCurve r θ) - unitDiscRadialLimit (deriv φ) θ‖
      have hf_per : Function.Periodic f_r (2 * Real.pi) := fun θ ↦ by
        dsimp only [f_r]
        rw [show scaledCircleCurve r (θ + 2 * Real.pi) = scaledCircleCurve r θ by
            simp only [scaledCircleCurve_apply,
              show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
                (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
              Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one],
          periodic_unitDiscRadialLimit]
      have hf_int0 : IntervalIntegrable f_r volume 0 (0 + 2 * Real.pi) := by
        rw [zero_add]
        exact (((hφ'_diff.continuousOn.comp_continuous
          (scaledCircleCurve_eq_circleMap r ▸ continuous_circleMap 0 r)
          fun θ ↦ scaledCircleCurve_mem_unitDisc hr.1.le hr.2 θ).intervalIntegrable _ _).sub
          (intervalIntegrable_unitDiscRadialLimit_of_hardyOne hφ'_diff hbd)).norm
      have hf_intN : IntervalIntegrable f_r volume
          (-(N : ℝ) * (2 * Real.pi)) ((N : ℝ) * (2 * Real.pi)) :=
        hf_per.intervalIntegrable Real.two_pi_pos.ne' hf_int0 _ _
      have hsub1 := intervalIntegral.integral_mono_interval
        (hcd_sub (left_mem_Icc.mpr hcd)).1 hcd (hcd_sub (right_mem_Icc.mpr hcd)).2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hf_intN
      have hsum_per : ∀ m : ℕ,
          ∫ θ in (-(N : ℝ) * (2 * Real.pi))..((-(N : ℝ) + m) * (2 * Real.pi)), f_r θ =
            (m : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f_r θ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hstep : ∫ θ in ((-(N : ℝ) + m) * (2 * Real.pi))..
              ((-(N : ℝ) + (m + 1 : ℕ)) * (2 * Real.pi)), f_r θ =
              ∫ θ in (0 : ℝ)..(2 * Real.pi), f_r θ := by
            have h1 := hf_per.intervalIntegral_add_eq (0 : ℝ) ((-(N : ℝ) + m) * (2 * Real.pi))
            rw [zero_add, show (-(N : ℝ) + m) * (2 * Real.pi) + 2 * Real.pi =
              (-(N : ℝ) + (m + 1 : ℕ)) * (2 * Real.pi) by push_cast; ring] at h1
            exact h1.symm
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hf_per.intervalIntegrable Real.two_pi_pos.ne' hf_int0 _ _)
            (hf_per.intervalIntegrable Real.two_pi_pos.ne' hf_int0 _ _), ih, hstep]
          push_cast; ring
      have h2N := hsum_per (2 * N)
      rw [show (-(N : ℝ) + (2 * N : ℕ)) * (2 * Real.pi) = (N : ℝ) * (2 * Real.pi) by
        push_cast; ring] at h2N
      exact hsub1.trans_eq h2N
    refine squeeze_zero' (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun r _ ↦
      intervalIntegral.integral_nonneg hcd fun _ _ ↦ norm_nonneg _)
      (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) hshift) ?_
    simpa only [mul_zero] using (tendsto_const_nhds.mul hL1)
  have hRHS_lim : Tendsto (fun r : ℝ ↦
        ∫ θ in c..d, (r : ℂ) * Complex.I * unitCircleCurve θ * deriv φ (scaledCircleCurve r θ))
      (nhdsWithin 1 (Iio 1))
      (𝓝 (∫ θ in c..d, Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlim_base : IntervalIntegrable (unitDiscRadialLimit (deriv φ)) volume
        0 (0 + 2 * Real.pi) := by
      rw [zero_add]
      exact intervalIntegrable_unitDiscRadialLimit_of_hardyOne hφ'_diff hbd
    have hlim_int0 : IntervalIntegrable (unitDiscRadialLimit (deriv φ)) volume c d :=
      (periodic_unitDiscRadialLimit (deriv φ)).intervalIntegrable Real.two_pi_pos.ne'
        hlim_base c d
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL1_cd (ε / 2) (half_pos hε)
    set I₀ : ℝ := ∫ θ in c..d, ‖unitDiscRadialLimit (deriv φ) θ‖
    have hI₀_nn : 0 ≤ I₀ := intervalIntegral.integral_nonneg hcd fun _ _ ↦ norm_nonneg _
    refine ⟨min (min δ₁ (1 / 2)) (ε / (2 * (I₀ + 1))),
      lt_min (lt_min hδ₁_pos (by norm_num)) (by positivity), fun r hr hdist ↦ ?_⟩
    have hr1 : r < 1 := hr
    have hr_pos : 0 < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr1), neg_sub] at hdist
      linarith [(hdist.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)]
    have hdist1 : dist r 1 < δ₁ :=
      hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hdist2 : dist r 1 < ε / (2 * (I₀ + 1)) := hdist.trans_le (min_le_right _ _)
    have hr_int0 : IntervalIntegrable (fun θ ↦ deriv φ (scaledCircleCurve r θ)) volume c d :=
      (hφ'_diff.continuousOn.comp_continuous
        (scaledCircleCurve_eq_circleMap r ▸ continuous_circleMap 0 r)
        fun θ ↦ scaledCircleCurve_mem_unitDisc hr_pos.le hr1 θ).intervalIntegrable c d
    have hr_int := intervalIntegrable_deriv_conformalLevelCurve hφ hr_pos.le hr1 c d
    have hlim_int := conformalBoundary_intervalIntegrable_deriv_limit hφ c d
    have hsub_nrm_int := (hr_int0.sub hlim_int0).norm
    have hI₀_int := hlim_int0.norm.const_mul (dist r 1)
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hr_int hlim_int]
    have hpt_le : ∀ θ : ℝ,
        ‖(r : ℂ) * Complex.I * unitCircleCurve θ * deriv φ (scaledCircleCurve r θ) -
          Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ‖ ≤
        ‖deriv φ (scaledCircleCurve r θ) - unitDiscRadialLimit (deriv φ) θ‖ +
          dist r 1 * ‖unitDiscRadialLimit (deriv φ) θ‖ := fun θ ↦ by
      have hid : (r : ℂ) * Complex.I * unitCircleCurve θ * deriv φ (scaledCircleCurve r θ) -
          Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ =
          Complex.I * unitCircleCurve θ *
            ((r : ℂ) * (deriv φ (scaledCircleCurve r θ) - unitDiscRadialLimit (deriv φ) θ) +
              ((r : ℂ) - 1) * unitDiscRadialLimit (deriv φ) θ) := by ring
      rw [hid, norm_mul, norm_mul, Complex.norm_I, norm_unitCircleCurve, one_mul, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Real.dist_eq]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hr1.le) le_rfl
    have hnorm_le := (intervalIntegral.norm_integral_le_integral_norm hcd).trans
      ((intervalIntegral.integral_mono_on hcd (hr_int.sub hlim_int).norm
        (hsub_nrm_int.add hI₀_int) fun θ _ ↦ hpt_le θ).trans_eq
        (by rw [intervalIntegral.integral_add hsub_nrm_int hI₀_int,
              intervalIntegral.integral_const_mul]))
    have hterm1 : ∫ θ in c..d,
        ‖deriv φ (scaledCircleCurve r θ) - unitDiscRadialLimit (deriv φ) θ‖ < ε / 2 := by
      have hd := hδ₁ hr1 hdist1
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg hcd
        fun _ _ ↦ norm_nonneg _)] at hd
    have hterm2 : dist r 1 * I₀ < ε / 2 := by
      calc dist r 1 * I₀
          ≤ dist r 1 * (I₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
        _ < (ε / (2 * (I₀ + 1))) * (I₀ + 1) :=
            mul_lt_mul_of_pos_right hdist2 (by positivity)
        _ = ε / 2 := by field_simp [show (I₀ + 1) ≠ 0 by positivity]
    linarith
  have hLHS_lim : Tendsto (fun r : ℝ ↦
        ∫ θ in c..d, (r : ℂ) * Complex.I * unitCircleCurve θ * deriv φ (scaledCircleCurve r θ))
      (nhdsWithin 1 (Iio 1))
      (𝓝 (φ (unitCircleCurve d) - φ (unitCircleCurve c))) := by
    have h_eq : ∀ᶠ (r : ℝ) in nhdsWithin (1 : ℝ) (Iio (1 : ℝ)),
        φ (scaledCircleCurve r d) - φ (scaledCircleCurve r c) =
          ∫ θ in c..d,
            (r : ℂ) * Complex.I * unitCircleCurve θ * deriv φ (scaledCircleCurve r θ) := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      have hderiv : ∀ θ ∈ uIcc c d, HasDerivAt (conformalLevelCurve φ r)
          ((r : ℂ) * Complex.I * unitCircleCurve θ * deriv φ (scaledCircleCurve r θ)) θ :=
        fun θ _ ↦ by
          have hd := hasDerivAt_conformalLevelCurve hφ.differentiableOn hr.1.le hr.2 θ
          convert hd using 2
          rw [deriv_scaledCircleCurve, unitCircleCurve_apply]; ring
      simpa only [conformalLevelCurve_apply] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (intervalIntegrable_deriv_conformalLevelCurve hφ hr.1.le hr.2 c d)).symm
    exact ((tendsto_conformal_scaledCircleCurve hφ d).sub
      (tendsto_conformal_scaledCircleCurve hφ c)).congr' h_eq
  exact tendsto_nhds_unique hRHS_lim hLHS_lim

/-- **Boundary fundamental theorem of calculus**: for any Carathéodory–Riemann conformal Jordan
parametrization $\varphi$ of a rectifiable Jordan domain $\Omega$ and any $c, d \in \mathbb{R}$,
$\int_c^d i e^{i\theta} (\varphi')^*(e^{i\theta})\,d\theta = \varphi(e^{id}) - \varphi(e^{ic})$. -/
theorem conformalBoundary_integral_eq_sub_any
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (c d : ℝ) :
    ∫ θ in c..d, Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ =
      φ (unitCircleCurve d) - φ (unitCircleCurve c) := by
  rcases le_total c d with hcd | hdc
  · exact conformalBoundary_integral_eq_sub hφ hcd
  · rw [intervalIntegral.integral_symm, conformalBoundary_integral_eq_sub hφ hdc, neg_sub]

/-- **Boundary absolute continuity**: for any Carathéodory–Riemann conformal Jordan
parametrization $\varphi$ of a rectifiable Jordan domain $\Omega$, the boundary trace
$\theta \mapsto \varphi(e^{i\theta})$ is absolutely continuous on every compact interval
$[c, d]$. -/
theorem isConformalBoundary_absolutelyContinuousOnInterval
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (c d : ℝ) :
    AbsolutelyContinuousOnInterval (fun θ ↦ φ (unitCircleCurve θ)) c d := by
  let g : ℝ → ℂ := fun θ ↦ Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ
  have hAC_of_le : ∀ {u v : ℝ}, u ≤ v →
      AbsolutelyContinuousOnInterval (fun θ ↦ φ (unitCircleCurve θ)) u v := fun {u v} huv ↦ by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ φ (unitCircleCurve u)) u v :=
      (LipschitzOnWith.absolutelyContinuousOnInterval (K := 0) fun _ _ _ _ ↦ by simp)
    have hint : AbsolutelyContinuousOnInterval (fun θ ↦ ∫ t in u..θ, g t) u v :=
      (conformalBoundary_intervalIntegrable_deriv_limit hφ
        u v).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    refine (hconst.add hint).congr fun θ _ ↦ ?_
    dsimp only [Pi.add_apply, g]
    rw [conformalBoundary_integral_eq_sub_any hφ u θ, add_sub_cancel]
  rcases le_total c d with hcd | hdc
  · exact hAC_of_le hcd
  · exact (hAC_of_le hdc).symm

/-- **Lebesgue almost-everywhere boundary derivative**: for any Carathéodory–Riemann conformal
Jordan parametrization $\varphi$ of a rectifiable Jordan domain $\Omega$,
$\theta \mapsto \varphi(e^{i\theta})$ is differentiable almost everywhere on $\mathbb{R}$ with
derivative $i e^{i\theta} (\varphi')^*(e^{i\theta})$. -/
theorem ae_hasDerivAt_conformalBoundary
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) :
    ∀ᵐ θ ∂volume, HasDerivAt (fun t : ℝ ↦ φ (unitCircleCurve t))
      (Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ) θ := by
  let ψ : ℝ → ℂ := fun t ↦ φ (unitCircleCurve t)
  let g : ℝ → ℂ := fun θ ↦ Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ
  have hg_loc : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]
    intro k hk
    obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall (0 : ℝ)
    set R' : ℝ := max R 0
    have hsub : k ⊆ Icc (-R') R' := by
      refine hR.trans ?_
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
      exact Icc_subset_Icc (neg_le_neg (le_max_left R 0)) (le_max_left R 0)
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [le_max_right R 0])).mp
      (conformalBoundary_intervalIntegrable_deriv_limit hφ (-R') R')).mono_set hsub
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub (μ := volume)
    hg_loc] with θ₀ h_leb
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_leb (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun θ hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _))]
  by_cases hθ : θ = θ₀
  · subst hθ; simp [hε]
  have hr_pos : 0 < |θ - θ₀| := abs_pos.mpr (sub_ne_zero.mpr hθ)
  have hr_lt : |θ - θ₀| < δ := by rwa [Real.dist_eq] at hdist
  have havg_lt : ⨍ t in closedBall θ₀ |θ - θ₀|, ‖g t - g θ₀‖ ∂volume < ε / 2 := by
    have hd := hδ hr_pos (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt)
    have hnn : 0 ≤ ⨍ t in closedBall θ₀ |θ - θ₀|, ‖g t - g θ₀‖ ∂volume := by
      rw [setAverage_eq]
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ norm_nonneg _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
  have h_eq : ψ θ - ψ θ₀ - (θ - θ₀) • g θ₀ = ∫ t in θ₀..θ, (g t - g θ₀) := by
    rw [intervalIntegral.integral_sub (conformalBoundary_intervalIntegrable_deriv_limit hφ θ₀ θ)
      intervalIntegrable_const, intervalIntegral.integral_const,
      conformalBoundary_integral_eq_sub_any hφ θ₀ θ]
  have hint_ball : IntegrableOn (fun t ↦ ‖g t - g θ₀‖) (closedBall θ₀ |θ - θ₀|) volume := by
    rw [Real.closedBall_eq_Icc]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
      ((conformalBoundary_intervalIntegrable_deriv_limit hφ
        (θ₀ - |θ - θ₀|) (θ₀ + |θ - θ₀|)).sub intervalIntegrable_const).norm
  have h_nrm_le : ‖ψ θ - ψ θ₀ - (θ - θ₀) • g θ₀‖ ≤
      ∫ t in closedBall θ₀ |θ - θ₀|, ‖g t - g θ₀‖ := by
    rw [h_eq]
    rcases le_total θ₀ θ with hle | hle
    · refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_mono_set hint_ball (ae_of_all _ fun _ ↦ norm_nonneg _)
        (ae_of_all _ fun t ht ↦ ?_)
      rw [Real.closedBall_eq_Icc, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [intervalIntegral.integral_symm, norm_neg]
      refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_mono_set hint_ball (ae_of_all _ fun _ ↦ norm_nonneg _)
        (ae_of_all _ fun t ht ↦ ?_)
      rw [Real.closedBall_eq_Icc, abs_of_nonpos (sub_nonpos.mpr hle)]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvol_eq : volume.real (closedBall θ₀ |θ - θ₀|) = 2 * |θ - θ₀| :=
    Real.volume_real_closedBall hr_pos.le
  have h_avg_eq : ∫ t in closedBall θ₀ |θ - θ₀|, ‖g t - g θ₀‖ =
      (2 * |θ - θ₀|) * ⨍ t in closedBall θ₀ |θ - θ₀|, ‖g t - g θ₀‖ ∂volume := by
    rw [setAverage_eq, smul_eq_mul, hvol_eq]
    field_simp [hr_pos.ne']
  rw [h_avg_eq] at h_nrm_le
  rw [Real.norm_eq_abs]
  calc |θ - θ₀|⁻¹ * ‖ψ θ - ψ θ₀ - (θ - θ₀) • g θ₀‖
      ≤ |θ - θ₀|⁻¹ * ((2 * |θ - θ₀|) *
          ⨍ t in closedBall θ₀ |θ - θ₀|, ‖g t - g θ₀‖ ∂volume) :=
        mul_le_mul_of_nonneg_left h_nrm_le (by positivity)
    _ = 2 * ⨍ t in closedBall θ₀ |θ - θ₀|, ‖g t - g θ₀‖ ∂volume := by
        field_simp [hr_pos.ne']
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left havg_lt two_pos
    _ = ε := mul_div_cancel₀ ε two_ne_zero

/-- The radial boundary limit $(\varphi')^*(e^{i\theta})$ of the derivative of a conformal
Jordan parametrization $\varphi$ is nonzero almost everywhere on $\mathbb{R}$. -/
theorem ae_unitDiscRadialLimit_deriv_ne_zero
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) :
    ∀ᵐ θ ∂volume, unitDiscRadialLimit (deriv φ) θ ≠ 0 :=
  ae_unitDiscRadialLimit_ne_zero_of_hardyOne
    (hφ.differentiableOn.deriv isOpen_unitDisc)
    ⟨2 * pathLength γ a b, fun _ hr ↦ integral_norm_deriv_scaledCircleCurve_le hφ hr⟩
    ⟨0, zero_mem_unitDisc, hφ.deriv_ne_zero zero_mem_unitDisc⟩

end BoundaryAbsoluteContinuity

end PaperLib.SmirnovDomains

