module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback
public import PaperLib.Analysis.Complex.UniformTWB
public import PaperLib.Analysis.CoronaCauchyBeltrami.TwbOscillation

import PaperLib.Analysis.CoronaCauchyBeltrami.TwbSobolev
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Complex.ContinuousLog.Basic

/-!
# Continuous Logarithm, Smooth Strip Approximation, and Master Annulus Bound

This module builds the core analytic inputs for the Teichmüller–Wittich–Belinskii (TWB) annulus
distortion estimates for compactly supported `k`-Beltrami solutions `ρ : ℂ ≃ₜ ℂ` conformal at `∞`:
1. `Complex.exists_continuous_log_exp_comp`: global continuous logarithm `F` of
   `ζ ↦ ρ (z₀ + exp ζ) - ρ z₀` with monodromy `F (ζ + 2 * π * I) = F ζ + 2 * π * I`.
2. `Complex.exists_smooth_log_approx`: smooth strip approximations `Fn` with explicit derivative
   bounds and uniform convergence on closed strips.
3. `Complex.twbAnnulusIntegral`, `Complex.tendsto_twbAnnulusIntegral_zero`, and the master
   Cauchy–Schwarz annulus bound `Complex.twb_smooth_lim_le`.
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Real Topology

section ContinuousLog

lemma eventually_norm_sub_id_lt {ρ : ℂ ≃ₜ ℂ}
    (hinf : Tendsto (fun z : ℂ ↦ ρ z - z) (cocompact ℂ) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖ρ z - z‖ < ε := by
  have hmem : (fun z : ℂ ↦ ρ z - z) ⁻¹' Metric.ball 0 ε ∈ cocompact ℂ :=
    hinf (Metric.ball_mem_nhds 0 hε)
  obtain ⟨K, hKc, hKsub⟩ := Filter.mem_cocompact.mp hmem
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max 1 (R₀ + 1), by positivity, fun z hz ↦ ?_⟩
  have hzK : z ∈ Kᶜ := fun hz' ↦ by
    have hle : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR₀ hz'
    linarith [le_max_right (1 : ℝ) (R₀ + 1)]
  simpa [Metric.mem_ball, dist_eq_norm] using hKsub hzK

private lemma mem_slitPlane_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : (1 - w).re ≤ ‖1 - w‖ := Complex.re_le_norm (1 - w)
  rw [norm_sub_rev, sub_re, one_re] at hre
  linarith

private lemma norm_exp_add_I (u θ : ℝ) :
    ‖Complex.exp ((u : ℂ) + (θ : ℂ) * I)‖ = Real.exp u := by
  simp [Complex.norm_exp]

/-- For every compactly supported `k`-Beltrami solution `ρ` conformal at `∞` and every center
`z₀ ∈ ℂ`, there exists a globally continuous logarithm `F : ℂ → ℂ` satisfying
`exp (F ζ) = ρ (z₀ + exp ζ) - ρ z₀` and `F (ζ + 2 * π * I) = F ζ + 2 * π * I` for all `ζ ∈ ℂ`. -/
theorem exists_continuous_log_exp_comp {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (z₀ : ℂ) :
    ∃ F : ℂ → ℂ, Continuous F ∧
      (∀ ζ : ℂ, Complex.exp (F ζ) = ρ (z₀ + Complex.exp ζ) - ρ z₀) ∧
      (∀ ζ : ℂ, F (ζ + 2 * π * I) = F ζ + 2 * π * I) := by
  let g : ℂ → ℂ := fun ζ ↦ ρ (z₀ + Complex.exp ζ) - ρ z₀
  have hgc : Continuous g :=
    (ρ.continuous.comp (continuous_const.add Complex.continuous_exp)).sub continuous_const
  have hg0 : (0 : ℂ) ∉ g '' Set.univ := by
    rintro ⟨ζ, _, hζ⟩
    have heq : ρ (z₀ + Complex.exp ζ) = ρ z₀ := sub_eq_zero.mp hζ
    have hadd : z₀ + Complex.exp ζ = z₀ := ρ.injective heq
    exact Complex.exp_ne_zero ζ (by simp at hadd)
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) :=
    @SimplyConnectedSpace.ofContractible _ _ (convex_univ.contractibleSpace Set.univ_nonempty)
  obtain ⟨F, hFc, hFexp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ hgc.continuousOn hg0
  have hFcont : Continuous F := continuousOn_univ.mp hFc
  have hFexp' : ∀ ζ : ℂ, Complex.exp (F ζ) = ρ (z₀ + Complex.exp ζ) - ρ z₀ :=
    fun ζ ↦ hFexp (mem_univ ζ)
  have hshift_exp : ∀ ζ : ℂ, Complex.exp (F ζ) = Complex.exp (F (ζ + 2 * π * I)) := fun ζ ↦ by
    rw [hFexp', hFexp', Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨n, hn⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq hFcont
    (hFcont.comp (continuous_id.add continuous_const)) hshift_exp
  obtain ⟨R₀, hR₀, hinf⟩ := eventually_norm_sub_id_lt hρ.2.2.2.2 zero_lt_one
  set R : ℝ := max 1 (max (R₀ + ‖z₀‖) (2 * (1 + ‖ρ z₀ - z₀‖) + 1))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set u : ℝ := Real.log R
  let q : ℝ → ℂ := fun θ ↦
    (ρ (z₀ + Complex.exp ((u : ℂ) + (θ : ℂ) * I)) - ρ z₀) / Complex.exp ((u : ℂ) + (θ : ℂ) * I)
  have hq_cont : Continuous q := by
    refine Continuous.div ?_ ?_ fun θ ↦ Complex.exp_ne_zero _
    · exact (ρ.continuous.comp (continuous_const.add (Complex.continuous_exp.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))).sub
        continuous_const
    · exact Complex.continuous_exp.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hq_slit : ∀ θ : ℝ, q θ ∈ Complex.slitPlane := fun θ ↦ by
    refine mem_slitPlane_of_norm_sub_one_lt_one ?_
    set w : ℂ := Complex.exp ((u : ℂ) + (θ : ℂ) * I)
    have hw_norm : ‖w‖ = R := by rw [norm_exp_add_I, Real.exp_log hR_pos]
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hzw_norm : R₀ ≤ ‖z₀ + w‖ := by
      have htri : ‖w‖ - ‖z₀‖ ≤ ‖z₀ + w‖ := by
        have h1 := norm_add_le (z₀ + w) (-z₀)
        simp only [add_neg_cancel_comm, norm_neg] at h1
        linarith
      have h2 : R₀ + ‖z₀‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have hsub1 : ‖ρ (z₀ + w) - (z₀ + w)‖ < 1 := hinf (z₀ + w) hzw_norm
    have hdiff : q θ - 1 = ((ρ (z₀ + w) - (z₀ + w)) - (ρ z₀ - z₀)) / w := by
      simp only [q, w]; field_simp [hw_ne]; ring
    rw [hdiff, norm_div, hw_norm]
    have hnum : ‖(ρ (z₀ + w) - (z₀ + w)) - (ρ z₀ - z₀)‖ ≤ 1 + ‖ρ z₀ - z₀‖ :=
      (norm_sub_le _ _).trans (by linarith)
    have hR_ge : 2 * (1 + ‖ρ z₀ - z₀‖) + 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_lt_one hR_pos]
    linarith [norm_nonneg (ρ z₀ - z₀)]
  let ψ : ℝ → ℂ := fun θ ↦ F ((u : ℂ) + (θ : ℂ) * I) - ((u : ℂ) + (θ : ℂ) * I) - Complex.log (q θ)
  have hψ_cont : Continuous ψ := by
    have hlin : Continuous (fun θ : ℝ ↦ (u : ℂ) + (θ : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hlog : Continuous (fun θ : ℝ ↦ Complex.log (q θ)) :=
      continuous_iff_continuousAt.mpr fun θ ↦
        (continuousAt_clog (hq_slit θ)).comp hq_cont.continuousAt
    exact ((hFcont.comp hlin).sub hlin).sub hlog
  have hψ_exp : ∀ θ : ℝ, Complex.exp (ψ θ) = 1 := fun θ ↦ by
    have hq_ne : q θ ≠ 0 := Complex.slitPlane_ne_zero (hq_slit θ)
    simp only [ψ, Complex.exp_sub, hFexp', Complex.exp_log hq_ne]
    simp only [q]
    exact div_self hq_ne
  have hψ_eq : ψ (2 * π) = ψ 0 :=
    TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_range hψ_cont)
      (by rintro _ ⟨θ, rfl⟩; exact hψ_exp θ) (mem_range_self (2 * π)) (mem_range_self 0)
  have hq_per : q (2 * π) = q 0 := by
    simp only [q]
    rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul, Complex.exp_add]
    push_cast
    rw [Complex.exp_two_pi_mul_I, mul_one]
  have hF_per_u : F ((u : ℂ) + 2 * π * I) = F (u : ℂ) + 2 * π * I := by
    simp only [ψ, hq_per, Complex.ofReal_mul, Complex.ofReal_zero, zero_mul, add_zero] at hψ_eq
    push_cast at hψ_eq
    linear_combination hψ_eq
  have hn_eq : (n : ℂ) * (2 * π * I) = 1 * (2 * π * I) := by
    have hu : F ((u : ℂ) + 2 * π * I) = F (u : ℂ) + (n : ℂ) * (2 * π * I) := by
      simpa using hn (u : ℂ)
    linear_combination -hu + hF_per_u
  have h2piI_ne : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn1 : n = 1 := by
    have h1 : (n : ℂ) = (1 : ℂ) := mul_right_cancel₀ h2piI_ne hn_eq
    exact_mod_cast h1
  refine ⟨F, hFcont, hFexp', fun ζ ↦ ?_⟩
  simpa [hn1] using hn ζ

end ContinuousLog

section SmoothLogApproximation

private lemma log_approx_hasFDerivAt {z₀ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    {F ρn ρ : ℂ → ℂ} {Dn : ℂ → ℂ →L[ℝ] ℂ}
    (hFc : Continuous F) (hFexp : ∀ ζ, Complex.exp (F ζ) = ρ (z₀ + Complex.exp ζ) - ρ z₀)
    (hρn_c : Continuous ρn)
    (hρn_deriv : ∀ z, r₁ / 2 < ‖z - z₀‖ → ‖z - z₀‖ < 2 * r₂ → HasFDerivAt ρn (Dn z) z)
    (hslit : ∀ z, r₁ / 2 < ‖z - z₀‖ → ‖z - z₀‖ < 2 * r₂ →
      (ρn z - ρ z₀) / (ρ z - ρ z₀) ∈ Complex.slitPlane)
    (hρ_ne : ∀ z, r₁ / 2 < ‖z - z₀‖ → ‖z - z₀‖ < 2 * r₂ → ρ z - ρ z₀ ≠ 0)
    {ζ₀ : ℂ} (hζ₀ : Real.log (r₁ / 2) < ζ₀.re ∧ ζ₀.re < Real.log (2 * r₂)) :
    let Fn : ℂ → ℂ := fun ζ ↦
      F ζ + Complex.log ((ρn (z₀ + Complex.exp ζ) - ρ z₀) / (ρ (z₀ + Complex.exp ζ) - ρ z₀))
    let w₀ : ℂ := ρn (z₀ + Complex.exp ζ₀) - ρ z₀
    let DFn : ℂ →L[ℝ] ℂ :=
      (((ContinuousLinearMap.mul ℝ ℂ) w₀⁻¹).comp (Dn (z₀ + Complex.exp ζ₀))).comp
        ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp ζ₀))
    HasFDerivAt Fn DFn ζ₀ ∧
      ∀ v : ℂ, ‖DFn v‖ ≤ ‖v‖ * (‖Dn (z₀ + Complex.exp ζ₀)‖ * Real.exp ζ₀.re / ‖w₀‖) := by
  intro Fn w₀ DFn
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  set S_open : Set ℂ := {ζ : ℂ | Real.log (r₁ / 2) < ζ.re ∧ ζ.re < Real.log (2 * r₂)}
  have hS_open : IsOpen S_open :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hmem_V : ∀ ζ ∈ S_open, r₁ / 2 < ‖z₀ + Complex.exp ζ - z₀‖ ∧
      ‖z₀ + Complex.exp ζ - z₀‖ < 2 * r₂ := fun ζ hζ ↦ by
    rw [add_sub_cancel_left, Complex.norm_exp]
    exact ⟨(Real.log_lt_iff_lt_exp (half_pos hr₁)).mp hζ.1,
      (Real.lt_log_iff_exp_lt (by positivity)).mp hζ.2⟩
  have hz₀_V := hmem_V ζ₀ hζ₀
  have hw₀_ne : w₀ ≠ 0 := by
    have hs := Complex.slitPlane_ne_zero (hslit _ hz₀_V.1 hz₀_V.2)
    intro h0; simp [w₀] at h0; simp [h0] at hs
  have hratio_c : Continuous (fun ζ : ℂ ↦ (ρn (z₀ + Complex.exp ζ) - ρ z₀) / w₀) :=
    ((hρn_c.comp (continuous_const.add Complex.continuous_exp)).sub continuous_const).div_const w₀
  have hratio_1 : (ρn (z₀ + Complex.exp ζ₀) - ρ z₀) / w₀ = 1 := div_self hw₀_ne
  have hball_ex : ∃ ε > 0, Metric.ball ζ₀ ε ⊆ S_open ∧
      ∀ ζ ∈ Metric.ball ζ₀ ε, (ρn (z₀ + Complex.exp ζ) - ρ z₀) / w₀ ∈ Complex.slitPlane := by
    have h1 : S_open ∈ 𝓝 ζ₀ := hS_open.mem_nhds hζ₀
    have h2 : (fun ζ : ℂ ↦ (ρn (z₀ + Complex.exp ζ) - ρ z₀) / w₀) ⁻¹'
        Metric.ball (1 : ℂ) 1 ∈ 𝓝 ζ₀ := by
      refine hratio_c.continuousAt.preimage_mem_nhds ?_
      rw [hratio_1]
      exact Metric.ball_mem_nhds 1 zero_lt_one
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem h1 h2)
    refine ⟨ε, hε, fun ζ hζ ↦ (hsub hζ).1, fun ζ hζ ↦ ?_⟩
    exact mem_slitPlane_of_norm_sub_one_lt_one
      (by simpa [Metric.mem_ball, dist_eq_norm] using (hsub hζ).2)
  obtain ⟨ε, hε, hball_S, hball_slit⟩ := hball_ex
  let G : ℂ → ℂ := fun ζ ↦ Fn ζ₀ + Complex.log ((ρn (z₀ + Complex.exp ζ) - ρ z₀) / w₀)
  have hFn_eq_G : ∀ ζ ∈ Metric.ball ζ₀ ε, Fn ζ = G ζ := by
    have hFn_cont : ContinuousOn Fn (Metric.ball ζ₀ ε) := by
      refine hFc.continuousOn.add fun ζ hζ ↦ ?_
      have hV := hmem_V ζ (hball_S hζ)
      have hρc : ContinuousAt (fun ζ : ℂ ↦ (ρn (z₀ + Complex.exp ζ) - ρ z₀) /
          (ρ (z₀ + Complex.exp ζ) - ρ z₀)) ζ := by
        have heq : (fun ζ : ℂ ↦ (ρn (z₀ + Complex.exp ζ) - ρ z₀) /
            (ρ (z₀ + Complex.exp ζ) - ρ z₀)) =
            (fun ζ : ℂ ↦ (ρn (z₀ + Complex.exp ζ) - ρ z₀) / Complex.exp (F ζ)) := by
          ext ζ'; rw [hFexp]
        rw [heq]
        exact (((hρn_c.comp (continuous_const.add Complex.continuous_exp)).sub
          continuous_const).div (Complex.continuous_exp.comp hFc)
          fun _ ↦ Complex.exp_ne_zero _).continuousAt
      exact (hρc.clog (hslit _ hV.1 hV.2)).continuousWithinAt
    have hG_cont : ContinuousOn G (Metric.ball ζ₀ ε) :=
      continuousOn_const.add fun ζ hζ ↦
        (hratio_c.continuousAt.clog (hball_slit ζ hζ)).continuousWithinAt
    have hdiff_exp : ∀ ζ ∈ Metric.ball ζ₀ ε, Complex.exp (Fn ζ - G ζ) = 1 := fun ζ hζ ↦ by
      have hV := hmem_V ζ (hball_S hζ)
      have h1 : Complex.exp (Fn ζ) = ρn (z₀ + Complex.exp ζ) - ρ z₀ := by
        simp only [Fn, Complex.exp_add, hFexp,
          Complex.exp_log (Complex.slitPlane_ne_zero (hslit _ hV.1 hV.2))]
        exact mul_div_cancel₀ _ (hρ_ne _ hV.1 hV.2)
      have h0 : Complex.exp (Fn ζ₀) = w₀ := by
        simp only [Fn, w₀, Complex.exp_add, hFexp,
          Complex.exp_log (Complex.slitPlane_ne_zero (hslit _ hz₀_V.1 hz₀_V.2))]
        exact mul_div_cancel₀ _ (hρ_ne _ hz₀_V.1 hz₀_V.2)
      have h2 : Complex.exp (G ζ) = ρn (z₀ + Complex.exp ζ) - ρ z₀ := by
        simp only [G, Complex.exp_add, h0,
          Complex.exp_log (Complex.slitPlane_ne_zero (hball_slit ζ hζ))]
        exact mul_div_cancel₀ _ hw₀_ne
      have hne : ρn (z₀ + Complex.exp ζ) - ρ z₀ ≠ 0 := by
        have hs := Complex.slitPlane_ne_zero (hball_slit ζ hζ)
        intro h0'; simp [h0'] at hs
      rw [Complex.exp_sub, h1, h2, div_self hne]
    have hpre : IsPreconnected ((fun ζ ↦ Fn ζ - G ζ) '' Metric.ball ζ₀ ε) :=
      (convex_ball ζ₀ ε).isPreconnected.image _ (hFn_cont.sub hG_cont)
    intro ζ hζ
    have h0 : Fn ζ₀ - G ζ₀ = 0 := by simp [G, hratio_1]
    have hconst := TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one hpre
      (by rintro _ ⟨ζ', hζ', rfl⟩; exact hdiff_exp ζ' hζ')
      (mem_image_of_mem _ hζ) (mem_image_of_mem _ (Metric.mem_ball_self hε))
    exact sub_eq_zero.mp (hconst.trans h0)
  have hG_deriv : HasFDerivAt G DFn ζ₀ := by
    have hexp_d : HasFDerivAt (fun ζ : ℂ ↦ z₀ + Complex.exp ζ)
        ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp ζ₀)) ζ₀ := by
      have h1 : HasFDerivAt Complex.exp
          ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp ζ₀)) ζ₀ := by
        have h0 := (Complex.hasDerivAt_exp ζ₀).hasFDerivAt.restrictScalars ℝ
        convert h0 using 1
        ext v; simp [ContinuousLinearMap.mul_apply', mul_comm]
      exact h1.const_add z₀
    have hρn_d : HasFDerivAt (fun z : ℂ ↦ ρn z - ρ z₀) (Dn (z₀ + Complex.exp ζ₀))
        (z₀ + Complex.exp ζ₀) :=
      (hρn_deriv _ hz₀_V.1 hz₀_V.2).sub_const (ρ z₀)
    have hmul_d : HasFDerivAt (fun z : ℂ ↦ w₀⁻¹ * (ρn z - ρ z₀))
        (((ContinuousLinearMap.mul ℝ ℂ) w₀⁻¹).comp (Dn (z₀ + Complex.exp ζ₀)))
        (z₀ + Complex.exp ζ₀) :=
      ((ContinuousLinearMap.mul ℝ ℂ) w₀⁻¹).hasFDerivAt.comp _ hρn_d
    have hcomp_d : HasFDerivAt (fun ζ : ℂ ↦ (ρn (z₀ + Complex.exp ζ) - ρ z₀) / w₀) DFn ζ₀ := by
      have hfun : (fun ζ : ℂ ↦ (ρn (z₀ + Complex.exp ζ) - ρ z₀) / w₀) =
          (fun z : ℂ ↦ w₀⁻¹ * (ρn z - ρ z₀)) ∘ (fun ζ : ℂ ↦ z₀ + Complex.exp ζ) := by
        ext ζ; simp [div_eq_inv_mul]
      rw [hfun]
      exact hmul_d.comp ζ₀ hexp_d
    have hlog1 : HasFDerivAt Complex.log (ContinuousLinearMap.id ℝ ℂ)
        ((ρn (z₀ + Complex.exp ζ₀) - ρ z₀) / w₀) := by
      rw [hratio_1]
      have hd : HasDerivAt Complex.log (1 : ℂ) (1 : ℂ) := by
        simpa using
          (Complex.hasStrictDerivAt_log (by simp : (1 : ℂ) ∈ Complex.slitPlane)).hasDerivAt
      have hf := hd.hasFDerivAt.restrictScalars ℝ
      convert hf using 1
      ext v
      simp
    have hlog_comp : HasFDerivAt
        (fun ζ : ℂ ↦ Complex.log ((ρn (z₀ + Complex.exp ζ) - ρ z₀) / w₀)) DFn ζ₀ := by
      simpa only [Function.comp_def, ContinuousLinearMap.id_comp] using hlog1.comp ζ₀ hcomp_d
    exact hlog_comp.const_add (Fn ζ₀)
  refine ⟨hG_deriv.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds ζ₀ hε)
    hFn_eq_G), fun v ↦ ?_⟩
  have happly : DFn v = w₀⁻¹ * Dn (z₀ + Complex.exp ζ₀) (Complex.exp ζ₀ * v) := by
    simp [DFn, ContinuousLinearMap.mul_apply']
  rw [happly, norm_mul, norm_inv]
  calc ‖w₀‖⁻¹ * ‖Dn (z₀ + Complex.exp ζ₀) (Complex.exp ζ₀ * v)‖
      ≤ ‖w₀‖⁻¹ * (‖Dn (z₀ + Complex.exp ζ₀)‖ * ‖Complex.exp ζ₀ * v‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖v‖ * (‖Dn (z₀ + Complex.exp ζ₀)‖ * Real.exp ζ₀.re / ‖w₀‖) := by
        rw [norm_mul, Complex.norm_exp]; ring

/-- Smooth strip approximation of a global continuous logarithm `F` of `ζ ↦ ρ (z₀ + exp ζ) - ρ z₀`
over the closed strip `Real.log r₁ ≤ ζ.re ≤ Real.log r₂`, with explicit derivative operator bounds,
`2πi`-monodromy, uniform convergence on the strip, and `L¹` convergence of the approximating
derivatives on the enlarged open annulus. -/
theorem exists_smooth_log_approx {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (z₀ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    {F : ℂ → ℂ} (hFc : Continuous F)
    (hFexp : ∀ ζ : ℂ, Complex.exp (F ζ) = ρ (z₀ + Complex.exp ζ) - ρ z₀)
    (hFper : ∀ ζ : ℂ, F (ζ + 2 * π * I) = F ζ + 2 * π * I) :
    let V : Opens ℂ := ⟨{z : ℂ | r₁ / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * r₂},
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
        (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)⟩
    let S_open : Set ℂ := {ζ : ℂ | Real.log (r₁ / 2) < ζ.re ∧ ζ.re < Real.log (2 * r₂)}
    let S_closed : Set ℂ := {ζ : ℂ | Real.log r₁ ≤ ζ.re ∧ ζ.re ≤ Real.log r₂}
    let A : Set ℂ := {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}
    ∃ (Fn : ℕ → ℂ → ℂ) (DFn : ℕ → ℂ → ℂ →L[ℝ] ℂ) (ρn : ℕ → ℂ → ℂ) (Dn : ℕ → ℂ → ℂ →L[ℝ] ℂ),
      (∀ n, Continuous (ρn n)) ∧ (∀ n, Continuous (Dn n)) ∧
      (∀ n, ∀ ζ ∈ S_open, HasFDerivAt (Fn n) (DFn n ζ) ζ) ∧
      (∀ n, ContinuousOn (DFn n) S_open) ∧
      (∀ n, ∀ ζ ∈ S_open, ∀ v : ℂ,
        ‖DFn n ζ v‖ ≤ ‖v‖ * (‖Dn n (z₀ + Complex.exp ζ)‖ * Real.exp ζ.re /
          ‖ρn n (z₀ + Complex.exp ζ) - ρ z₀‖)) ∧
      (∀ n, ∀ ζ : ℂ, Fn n (ζ + 2 * π * I) = Fn n ζ + 2 * π * I) ∧
      TendstoUniformlyOn Fn F atTop S_closed ∧
      (∀ n, ∀ z ∈ A, circleMin ρ z₀ (r₁ / 2) / 2 ≤ ‖ρn n z - ρ z₀‖) ∧
      TendstoUniformlyOn ρn ρ atTop A ∧
      Tendsto (fun n ↦ ∫⁻ z in (V : Set ℂ), ‖Dn n z - fderiv ℝ ρ z‖ₑ ∂volume) atTop (𝓝 0) := by
  intro V S_open S_closed A
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  have hnorm_c : Continuous (fun z : ℂ ↦ ‖z - z₀‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  have hclV_sub : closure (V : Set ℂ) ⊆ {z : ℂ | r₁ / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 2 * r₂} :=
    closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const hnorm_c).inter (isClosed_le hnorm_c continuous_const))
  have hVc : IsCompact (closure (V : Set ℂ)) :=
    (isCompact_closedBall z₀ (2 * r₂)).of_isClosed_subset isClosed_closure
      fun z hz ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using (hclV_sub hz).2
  obtain ⟨ρn₀, Dn₀, hρn₀_c, hDn₀_c, hρn₀_d, hρn₀_unif, hDn₀_L1⟩ :=
    exists_smooth_approx_of_isCompact_closure hρ.2.1.hasWeakFDerivOn ρ.continuous.continuousOn
      V hVc (subset_univ _)
  set δ : ℝ := circleMin ρ z₀ (r₁ / 2) / 2
  have hδ_pos : 0 < δ := half_pos (circleMin_pos ρ z₀ (half_pos hr₁))
  have hρ_ge : ∀ z ∈ closure (V : Set ℂ), 2 * δ ≤ ‖ρ z - ρ z₀‖ := fun z hz ↦ by
    have h := circleMin_le_of_le_norm ρ z₀ (half_pos hr₁) (hclV_sub hz).1
    have h2δ : 2 * δ = circleMin ρ z₀ (r₁ / 2) := by simp only [δ]; ring
    linarith
  have hA_sub_V : A ⊆ (V : Set ℂ) := fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hA_sub_clV : A ⊆ closure (V : Set ℂ) := hA_sub_V.trans subset_closure
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hρn₀_unif δ hδ_pos).exists_forall_of_atTop
  let ρn : ℕ → ℂ → ℂ := fun n ↦ ρn₀ (n + N)
  let Dn : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun n ↦ Dn₀ (n + N)
  have hρn_close : ∀ n, ∀ z ∈ closure (V : Set ℂ), ‖ρn n z - ρ z‖ < δ := fun n z hz ↦ by
    simpa [ρn, dist_eq_norm, norm_sub_rev] using hN (n + N) (Nat.le_add_left N n) z hz
  have hρn_ge : ∀ n, ∀ z ∈ closure (V : Set ℂ), δ ≤ ‖ρn n z - ρ z₀‖ := fun n z hz ↦ by
    have h1 := hρ_ge z hz
    have h2 := hρn_close n z hz
    have htri : ‖ρ z - ρ z₀‖ - ‖ρn n z - ρ z‖ ≤ ‖ρn n z - ρ z₀‖ := by
      have := norm_sub_norm_le (ρ z - ρ z₀) (ρ z - ρn n z)
      simpa [sub_sub_sub_cancel_left, norm_sub_rev] using this
    linarith
  have hslit : ∀ n, ∀ z ∈ (V : Set ℂ), (ρn n z - ρ z₀) / (ρ z - ρ z₀) ∈ Complex.slitPlane := by
    intro n z hz
    refine mem_slitPlane_of_norm_sub_one_lt_one ?_
    have hge := hρ_ge z (subset_closure hz)
    have hne : ρ z - ρ z₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hge; linarith
    have heq : (ρn n z - ρ z₀) / (ρ z - ρ z₀) - 1 = (ρn n z - ρ z) / (ρ z - ρ z₀) := by
      field_simp [hne]; ring
    rw [heq, norm_div]
    calc ‖ρn n z - ρ z‖ / ‖ρ z - ρ z₀‖
        < δ / (2 * δ) := by
          have h1 := hρn_close n z (subset_closure hz)
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]
          nlinarith
      _ = 1 / 2 := by field_simp [hδ_pos.ne']
      _ < 1 := by norm_num
  let Fn : ℕ → ℂ → ℂ := fun n ζ ↦
    F ζ + Complex.log ((ρn n (z₀ + Complex.exp ζ) - ρ z₀) / (ρ (z₀ + Complex.exp ζ) - ρ z₀))
  let DFn : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun n ζ ↦
    (((ContinuousLinearMap.mul ℝ ℂ) (ρn n (z₀ + Complex.exp ζ) - ρ z₀)⁻¹).comp
      (Dn n (z₀ + Complex.exp ζ))).comp ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp ζ))
  have hDFn_cont : ∀ n, ContinuousOn (DFn n) S_open := fun n ↦ by
    have hexp_c : Continuous (fun ζ : ℂ ↦ z₀ + Complex.exp ζ) :=
      continuous_const.add Complex.continuous_exp
    have hinv : ContinuousOn (fun ζ : ℂ ↦ (ρn n (z₀ + Complex.exp ζ) - ρ z₀)⁻¹) S_open := by
      refine (((hρn₀_c (n + N)).comp hexp_c).sub continuous_const).continuousOn.inv₀ fun ζ hζ ↦ ?_
      have hV : z₀ + Complex.exp ζ ∈ (V : Set ℂ) := by
        change r₁ / 2 < ‖z₀ + Complex.exp ζ - z₀‖ ∧ ‖z₀ + Complex.exp ζ - z₀‖ < 2 * r₂
        rw [add_sub_cancel_left, Complex.norm_exp]
        exact ⟨(Real.log_lt_iff_lt_exp (half_pos hr₁)).mp hζ.1,
          (Real.lt_log_iff_exp_lt (by positivity)).mp hζ.2⟩
      have hge := hρn_ge n _ (subset_closure hV)
      intro h0
      have h0' : ρn n (z₀ + Complex.exp ζ) - ρ z₀ = 0 := h0
      rw [h0', norm_zero] at hge
      linarith
    have hmul_c : ContinuousOn (fun ζ : ℂ ↦
        (ContinuousLinearMap.mul ℝ ℂ) (ρn n (z₀ + Complex.exp ζ) - ρ z₀)⁻¹) S_open :=
      (ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn hinv
    have hcomp_c : Continuous (fun p : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) ↦ p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous₂
    have hcomp1 : ContinuousOn (fun ζ : ℂ ↦
        ((ContinuousLinearMap.mul ℝ ℂ) (ρn n (z₀ + Complex.exp ζ) - ρ z₀)⁻¹).comp
          (Dn n (z₀ + Complex.exp ζ))) S_open :=
      hcomp_c.comp_continuousOn (hmul_c.prodMk ((hDn₀_c (n + N)).comp hexp_c).continuousOn)
    have hright : Continuous (fun ζ : ℂ ↦ (ContinuousLinearMap.mul ℝ ℂ) (Complex.exp ζ)) :=
      (ContinuousLinearMap.mul ℝ ℂ).continuous.comp Complex.continuous_exp
    exact hcomp_c.comp_continuousOn (hcomp1.prodMk hright.continuousOn)
  have hρn_unif_clV : TendstoUniformlyOn ρn ρ atTop (closure (V : Set ℂ)) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      (tendsto_add_atTop_nat N).eventually (Metric.tendstoUniformlyOn_iff.mp hρn₀_unif ε hε)
  refine ⟨Fn, DFn, ρn, Dn, fun n ↦ hρn₀_c (n + N), fun n ↦ hDn₀_c (n + N),
    fun n ζ hζ ↦ ?_, hDFn_cont, fun n ζ hζ v ↦ ?_, fun n ζ ↦ ?_, ?_,
    fun n z hz ↦ hρn_ge n z (hA_sub_clV hz),
    hρn_unif_clV.mono hA_sub_clV,
    hDn₀_L1.comp (tendsto_add_atTop_nat N)⟩
  · exact (log_approx_hasFDerivAt hr₁ h12 hFc hFexp (hρn₀_c (n + N))
      (fun z h1 h2 ↦ hρn₀_d (n + N) z ⟨h1, h2⟩)
      (fun z h1 h2 ↦ hslit n z ⟨h1, h2⟩)
      (fun z h1 h2 h0 ↦ by
        have hge := hρ_ge z (subset_closure ⟨h1, h2⟩)
        rw [h0, norm_zero] at hge; linarith) hζ).1
  · exact (log_approx_hasFDerivAt hr₁ h12 hFc hFexp (hρn₀_c (n + N))
      (fun z h1 h2 ↦ hρn₀_d (n + N) z ⟨h1, h2⟩)
      (fun z h1 h2 ↦ hslit n z ⟨h1, h2⟩)
      (fun z h1 h2 h0 ↦ by
        have hge := hρ_ge z (subset_closure ⟨h1, h2⟩)
        rw [h0, norm_zero] at hge; linarith) hζ).2 v
  · simp only [Fn, hFper, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    ring
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨η, hη, hlog_η⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_clog (by simp : (1 : ℂ) ∈ Complex.slitPlane))
        ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hρn_unif_clV (2 * δ * η) (by positivity)]
      with n hn ζ hζ
    have hz_A : z₀ + Complex.exp ζ ∈ A := by
      simp only [A, Set.mem_ofPred_eq, add_sub_cancel_left, Complex.norm_exp]
      exact ⟨(Real.log_le_iff_le_exp hr₁).mp hζ.1, (Real.le_log_iff_exp_le hr₂).mp hζ.2⟩
    have hz_clV : z₀ + Complex.exp ζ ∈ closure (V : Set ℂ) := hA_sub_clV hz_A
    have hge := hρ_ge _ hz_clV
    have hne : ρ (z₀ + Complex.exp ζ) - ρ z₀ ≠ 0 :=
      fun h0 ↦ by rw [h0, norm_zero] at hge; linarith
    have hclose : ‖ρn n (z₀ + Complex.exp ζ) - ρ (z₀ + Complex.exp ζ)‖ < 2 * δ * η := by
      simpa [dist_eq_norm, norm_sub_rev] using hn _ hz_clV
    have hq_dist : dist ((ρn n (z₀ + Complex.exp ζ) - ρ z₀) / (ρ (z₀ + Complex.exp ζ) - ρ z₀)) 1 <
        η := by
      rw [dist_eq_norm]
      have heq : (ρn n (z₀ + Complex.exp ζ) - ρ z₀) / (ρ (z₀ + Complex.exp ζ) - ρ z₀) - 1 =
          (ρn n (z₀ + Complex.exp ζ) - ρ (z₀ + Complex.exp ζ)) /
            (ρ (z₀ + Complex.exp ζ) - ρ z₀) := by
        field_simp [hne]; ring
      rw [heq, norm_div, div_lt_iff₀ (by linarith)]
      calc ‖ρn n (z₀ + Complex.exp ζ) - ρ (z₀ + Complex.exp ζ)‖
          < 2 * δ * η := hclose
        _ ≤ η * ‖ρ (z₀ + Complex.exp ζ) - ρ z₀‖ := by nlinarith
    have hlog_lt := hlog_η hq_dist
    simp only [Complex.log_one, dist_zero_right] at hlog_lt
    simpa [Fn, dist_eq_norm, norm_sub_rev] using hlog_lt

end SmoothLogApproximation

section MasterAnnulusBound

/-- The normalized Teichmüller–Wittich–Belinskii annulus integral of a Beltrami coefficient `μ`
with ellipticity bound `k < 1` over the closed annulus `r₁ ≤ ‖z - z₀‖ ≤ r₂`. -/
noncomputable def twbAnnulusIntegral (k : ℝ) (μ : ℂ → ℂ) (z₀ : ℂ) (r₁ r₂ : ℝ) : ℝ :=
  (π * (1 - k))⁻¹ *
    ∫ z in {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}, ‖μ z‖ / ‖z - z₀‖ ^ 2 ∂volume

lemma twbAnnulusIntegral_nonneg {k : ℝ} (hk : IsBeltramiCoeff k) (μ : ℂ → ℂ) (z₀ : ℂ)
    (r₁ r₂ : ℝ) : 0 ≤ twbAnnulusIntegral k μ z₀ r₁ r₂ := by
  unfold twbAnnulusIntegral
  have h1k : 0 < 1 - k := sub_pos.mpr hk.lt_one
  refine mul_nonneg (by positivity) (setIntegral_nonneg ?_ fun z _ ↦ by positivity)
  have hnorm_c : Continuous (fun z : ℂ ↦ ‖z - z₀‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  exact ((isClosed_le continuous_const hnorm_c).inter
    (isClosed_le hnorm_c continuous_const)).measurableSet

lemma twbAnnulusIntegral_le_of_twb {k : ℝ} (hk : IsBeltramiCoeff k) {μ : ℂ → ℂ} {M : ℝ}
    {t : ℝ} (hint : Integrable (fun z : ℂ ↦ ‖μ (z + t)‖ / ‖z‖ ^ 2) volume)
    (hle : ∫ z : ℂ, ‖μ (z + t)‖ / ‖z‖ ^ 2 ≤ M) (r₁ r₂ : ℝ) :
    twbAnnulusIntegral k μ (t : ℂ) r₁ r₂ ≤ (π * (1 - k))⁻¹ * M := by
  unfold twbAnnulusIntegral
  have h1k : 0 < 1 - k := sub_pos.mpr hk.lt_one
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hshift : Integrable (fun z : ℂ ↦ ‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) volume := by
    simpa [sub_add_cancel] using hint.comp_sub_right (t : ℂ)
  have heq : ∫ z : ℂ, ‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2 ∂volume =
      ∫ z : ℂ, ‖μ (z + t)‖ / ‖z‖ ^ 2 ∂volume := by
    have h := integral_add_right_eq_self (μ := volume)
      (fun z : ℂ ↦ ‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) (t : ℂ)
    simpa [add_sub_cancel_right] using h.symm
  calc ∫ z in {z : ℂ | r₁ ≤ ‖z - (t : ℂ)‖ ∧ ‖z - (t : ℂ)‖ ≤ r₂},
          ‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2 ∂volume
      ≤ ∫ z : ℂ, ‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2 ∂volume :=
        setIntegral_le_integral hshift (Eventually.of_forall fun _ ↦ by positivity)
    _ ≤ M := heq ▸ hle

/-- For any fixed `t : ℝ` where `z ↦ ‖μ (z + t)‖ / ‖z‖ ^ 2` is integrable, the TWB annulus
integral `twbAnnulusIntegral k μ t r₁ r₂` vanishes uniformly in `0 < r₁ ≤ r₂` as `r₂ → 0⁺`. -/
theorem tendsto_twbAnnulusIntegral_zero {k : ℝ} (hk : IsBeltramiCoeff k) {μ : ℂ → ℂ} {t : ℝ}
    (hint : Integrable (fun z : ℂ ↦ ‖μ (z + t)‖ / ‖z‖ ^ 2) volume) :
    ∀ ε > 0, ∃ δ > 0, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ δ →
      twbAnnulusIntegral k μ (t : ℂ) r₁ r₂ < ε := by
  intro ε hε
  have h1k : 0 < 1 - k := sub_pos.mpr hk.lt_one
  have hc_pos : 0 < π * (1 - k) := by positivity
  have hshift : Integrable (fun z : ℂ ↦ ‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) volume := by
    simpa [sub_add_cancel] using hint.comp_sub_right (t : ℂ)
  have hlim : Tendsto (fun n : ℕ ↦
      ∫ z in Metric.closedBall (t : ℂ) ((n + 1 : ℝ)⁻¹),
        ‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2 ∂volume) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦
        ∫ z : ℂ, (Metric.closedBall (t : ℂ) ((n + 1 : ℝ)⁻¹)).indicator
          (fun w : ℂ ↦ ‖μ w‖ / ‖w - (t : ℂ)‖ ^ 2) z ∂volume)
        atTop (𝓝 (∫ z : ℂ, (0 : ℝ) ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun z : ℂ ↦ ‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2)
        (fun n ↦ hshift.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet)
        hshift (fun n ↦ Eventually.of_forall fun z ↦ ?_) ?_
      · by_cases hz : z ∈ Metric.closedBall (t : ℂ) ((n + 1 : ℝ)⁻¹)
        · simp [hz, Real.norm_of_nonneg (by positivity : 0 ≤ ‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2)]
        · rw [Set.indicator_of_notMem hz, norm_zero]
          positivity
      · have hne : ∀ᵐ z : ℂ ∂volume, z ≠ (t : ℂ) := by
          rw [ae_iff]
          simp
        filter_upwards [hne] with z hz
        have hpos : 0 < ‖z - (t : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hnot : z ∉ Metric.closedBall (t : ℂ) ((n + 1 : ℝ)⁻¹) := by
          rw [Metric.mem_closedBall, dist_eq_norm, not_le]
          have hle : ((n + 1 : ℝ)⁻¹) ≤ 1 / ((N : ℝ) + 1) := by
            rw [one_div]
            exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          exact hle.trans_lt hN
        exact Set.indicator_of_notMem hnot _
    simpa only [integral_indicator isClosed_closedBall.measurableSet, integral_zero] using hdom
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (π * (1 - k) * ε) (by positivity)
  refine ⟨((N : ℝ) + 1)⁻¹, by positivity, fun r₁ r₂ hr₁ h12 h2δ ↦ ?_⟩
  have hsub : {z : ℂ | r₁ ≤ ‖z - (t : ℂ)‖ ∧ ‖z - (t : ℂ)‖ ≤ r₂} ⊆
      Metric.closedBall (t : ℂ) (((N : ℝ) + 1)⁻¹) := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz.2.trans h2δ
  have hlt : ∫ z in Metric.closedBall (t : ℂ) (((N : ℝ) + 1)⁻¹),
      ‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2 ∂volume < π * (1 - k) * ε := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
      isClosed_closedBall.measurableSet fun _ _ ↦ by positivity)] at h1
    exact h1
  unfold twbAnnulusIntegral
  have hmono := setIntegral_mono_set hshift.integrableOn
    (Eventually.of_forall fun _ ↦ by positivity) hsub.eventuallySubset
  rw [inv_mul_lt_iff₀ hc_pos]
  exact hmono.trans_lt hlt

private lemma twb_master_lintegral_bound {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (z₀ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    ∫⁻ z in {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂},
        ENNReal.ofReal (‖fderiv ℝ ρ z‖ / (‖ρ z - ρ z₀‖ * ‖z - z₀‖)) ∂volume ≤
      ENNReal.ofReal (2 * π * Real.sqrt
        ((Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂) *
          Real.log (circleMax ρ z₀ r₂ / circleMin ρ z₀ r₁))) := by
  set A : Set ℂ := {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}
  have hnorm_c : Continuous (fun z : ℂ ↦ ‖z - z₀‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const hnorm_c).inter (isClosed_le hnorm_c continuous_const)
  have hA_meas : MeasurableSet A := hA_closed.measurableSet
  have hA_comp : IsCompact A :=
    (isCompact_closedBall z₀ r₂).of_isClosed_subset hA_closed
      fun z hz ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
  have hk : IsBeltramiCoeff k := hρ.1.1
  have h1k : 0 < 1 - k := sub_pos.mpr hk.lt_one
  set μ₀ : ℂ → ℂ := hρ.1.2.1.mk μ
  have hμ₀_meas : Measurable μ₀ := hρ.1.2.1.stronglyMeasurable_mk.measurable
  have hμ_ae : μ =ᵐ[volume] μ₀ := hρ.1.2.1.ae_eq_mk
  let hμ : ℂ → ℝ := fun z ↦ 1 + (2 / (1 - k)) * min k ‖μ₀ z‖
  have hhμ_meas : Measurable hμ :=
    measurable_const.add (measurable_const.mul (measurable_const.min hμ₀_meas.norm))
  have hhμ_ge : ∀ z : ℂ, 1 ≤ hμ z := fun z ↦ by
    have h0 : 0 ≤ min k ‖μ₀ z‖ := le_min hk.nonneg (norm_nonneg _)
    have : 0 ≤ (2 / (1 - k)) * min k ‖μ₀ z‖ := mul_nonneg (by positivity) h0
    linarith
  have hhμ_pos : ∀ z : ℂ, 0 < hμ z := fun z ↦ lt_of_lt_of_le zero_lt_one (hhμ_ge z)
  have hfderiv_meas : AEStronglyMeasurable (fderiv ℝ (ρ : ℂ → ℂ)) (volume.restrict A) :=
    hρ.2.1.hasWeakFDerivOn.locallyIntegrableOn_deriv.aestronglyMeasurable.mono_set (subset_univ A)
  have hμ_int : IntegrableOn (fun z : ℂ ↦ ‖μ z‖ / ‖z - z₀‖ ^ 2) A volume := by
    have hsm : AEStronglyMeasurable (fun z : ℂ ↦ ‖μ z‖ / ‖z - z₀‖ ^ 2) (volume.restrict A) := by
      have h1 : AEStronglyMeasurable (fun z : ℂ ↦ ‖μ z‖ * (‖z - z₀‖ ^ 2)⁻¹)
          (volume.restrict A) :=
        (hρ.1.2.1.norm.mono_measure Measure.restrict_le_self).mul
          ((hnorm_c.pow 2).measurable.inv.aestronglyMeasurable)
      simpa only [div_eq_mul_inv] using h1
    refine Integrable.mono' (integrableOn_const (hs := hA_comp.measure_lt_top.ne)
      (C := k / r₁ ^ 2)) hsm ?_
    filter_upwards [ae_restrict_mem hA_meas, ae_restrict_of_ae hρ.1.2.2.2] with z hz hle
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : r₁ ^ 2 ≤ ‖z - z₀‖ ^ 2 := by nlinarith [hz.1]
    exact div_le_div₀ hk.nonneg hle (sq_pos_of_pos hr₁) hsq
  have hfac1_sq : ∫⁻ z in A, ENNReal.ofReal (Real.sqrt (hμ z) / ‖z - z₀‖) ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal (2 * π * (Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂)) := by
    have hpt : ∀ z ∈ A, ENNReal.ofReal (Real.sqrt (hμ z) / ‖z - z₀‖) ^ (2 : ℝ) =
        ENNReal.ofReal ((‖z - z₀‖ ^ 2)⁻¹) +
          ENNReal.ofReal (2 / (1 - k)) * ENNReal.ofReal (min k ‖μ₀ z‖ / ‖z - z₀‖ ^ 2) := by
      intro z _
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), div_pow,
        Real.sq_sqrt (hhμ_pos z).le,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / (1 - k)),
        ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by positivity)
            (div_nonneg (le_min hk.nonneg (norm_nonneg _)) (sq_nonneg _)))]
      congr 1
      simp only [hμ]
      ring
    have hmin_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (min k ‖μ₀ z‖ / ‖z - z₀‖ ^ 2)) :=
      ((measurable_const.min hμ₀_meas.norm).div (hnorm_c.measurable.pow_const 2)).ennreal_ofReal
    have hinv_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((‖z - z₀‖ ^ 2)⁻¹)) :=
      (hnorm_c.measurable.pow_const 2).inv.ennreal_ofReal
    rw [setLIntegral_congr_fun hA_meas hpt,
      lintegral_add_left hinv_meas,
      lintegral_const_mul _ hmin_meas,
      lintegral_annulus_inv_norm_sq z₀ hr₁ h12]
    have hmin_ae : (fun z : ℂ ↦ ENNReal.ofReal (min k ‖μ₀ z‖ / ‖z - z₀‖ ^ 2)) =ᵐ[volume.restrict A]
        fun z : ℂ ↦ ENNReal.ofReal (‖μ z‖ / ‖z - z₀‖ ^ 2) := by
      filter_upwards [ae_restrict_of_ae hμ_ae, ae_restrict_of_ae hρ.1.2.2.2] with z h1 h2
      rw [← h1, min_eq_right h2]
    have hlog_nn : 0 ≤ Real.log (r₂ / r₁) := Real.log_nonneg ((one_le_div hr₁).mpr h12)
    have hint_nn : 0 ≤ ∫ z in A, ‖μ z‖ / ‖z - z₀‖ ^ 2 ∂volume :=
      setIntegral_nonneg hA_meas fun _ _ ↦ by positivity
    rw [lintegral_congr_ae hmin_ae,
      ← ofReal_integral_eq_lintegral_ofReal hμ_int (Eventually.of_forall fun _ ↦ by positivity),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / (1 - k)),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hint_nn)]
    congr 1
    unfold twbAnnulusIntegral
    change 2 * π * Real.log (r₂ / r₁) + 2 / (1 - k) * ∫ z in A, ‖μ z‖ / ‖z - z₀‖ ^ 2 ∂volume =
      2 * π * (Real.log (r₂ / r₁) + (π * (1 - k))⁻¹ * ∫ z in A, ‖μ z‖ / ‖z - z₀‖ ^ 2 ∂volume)
    field_simp [Real.pi_ne_zero, h1k.ne']
  set m₁ : ℝ := circleMin ρ z₀ r₁
  set M₂ : ℝ := circleMax ρ z₀ r₂
  have hm₁_pos : 0 < m₁ := circleMin_pos ρ z₀ hr₁
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  have hm₁_le_M₂ : m₁ ≤ M₂ := by
    obtain ⟨z, hzs, hzm⟩ := exists_mem_sphere_eq_circleMax ρ z₀ hr₂_pos.le
    have hzn : ‖z - z₀‖ = r₂ := by simpa [Metric.mem_sphere, dist_eq_norm] using hzs
    change circleMin ρ z₀ r₁ ≤ circleMax ρ z₀ r₂
    rw [← hzm]
    exact circleMin_le_of_le_norm ρ z₀ hr₁ (by linarith)
  have hfac2_sq : ∫⁻ z in A,
      ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ / (Real.sqrt (hμ z) * ‖ρ z - ρ z₀‖)) ^ (2 : ℝ)
        ∂volume ≤ ENNReal.ofReal (2 * π * Real.log (M₂ / m₁)) := by
    have hdiff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (ρ : ℂ → ℂ) z := by
      simpa only [Measure.restrict_univ] using hρ.2.1.ae_differentiableAt
    have hJnn : ∀ᵐ z : ℂ ∂volume, 0 ≤ complexJacobian (ρ : ℂ → ℂ) z := by
      have h : ∀ᵐ z : ℂ ∂volume, 0 < complexJacobian (ρ : ℂ → ℂ) z := by
        simpa only [Measure.restrict_univ] using hρ.2.1.ae_complexJacobian_pos
      exact h.mono fun _ hp ↦ hp.le
    have hpt_ae : ∀ᵐ z : ℂ ∂volume.restrict A,
        ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ / (Real.sqrt (hμ z) * ‖ρ z - ρ z₀‖)) ^ (2 : ℝ) ≤
          ENNReal.ofReal (complexJacobian (ρ : ℂ → ℂ) z) *
            ENNReal.ofReal ((‖ρ z - ρ z₀‖ ^ 2)⁻¹) := by
      filter_upwards [ae_restrict_mem hA_meas, ae_restrict_of_ae hρ.2.2.1,
        ae_restrict_of_ae hμ_ae, ae_restrict_of_ae hρ.1.2.2.2, ae_restrict_of_ae hJnn]
        with z hz hbelt hμz hle hJz
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), div_pow, mul_pow,
        Real.sq_sqrt (hhμ_pos z).le, ← ENNReal.ofReal_mul hJz]
      refine ENNReal.ofReal_le_ofReal ?_
      have hc_lt : ‖μ z‖ < 1 := lt_of_le_of_lt hle hk.lt_one
      have hbar : ‖planarWirtingerDerivBar (ρ : ℂ → ℂ) z‖ ≤
          ‖μ z‖ * ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ := by
        rw [hbelt, norm_mul]
      have hsq1 := sq_norm_fderiv_le_dilatation_mul_complexJacobian hc_lt hbar
      have hdil_le : (1 + ‖μ z‖) / (1 - ‖μ z‖) ≤ hμ z := by
        have hmin : min k ‖μ₀ z‖ = ‖μ z‖ := by rw [← hμz, min_eq_right hle]
        simp only [hμ, hmin]
        have h1μ : 0 < 1 - ‖μ z‖ := sub_pos.mpr hc_lt
        rw [div_le_iff₀ h1μ]
        have h1 : 1 - k ≤ 1 - ‖μ z‖ := by linarith
        have h2 : 2 / (1 - k) * ‖μ z‖ * (1 - ‖μ z‖) ≥ 2 * ‖μ z‖ := by
          rw [ge_iff_le, show 2 / (1 - k) * ‖μ z‖ * (1 - ‖μ z‖) =
            (2 * ‖μ z‖ * (1 - ‖μ z‖)) / (1 - k) by ring, le_div_iff₀ h1k]
          nlinarith [norm_nonneg (μ z)]
        linarith
      have hsq2 : ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2 ≤ hμ z * complexJacobian (ρ : ℂ → ℂ) z :=
        hsq1.trans (mul_le_mul_of_nonneg_right hdil_le hJz)
      have hρz_pos : 0 < ‖ρ z - ρ z₀‖ :=
        lt_of_lt_of_le hm₁_pos (circleMin_le_of_le_norm ρ z₀ hr₁ hz.1)
      rw [div_le_iff₀ (mul_pos (hhμ_pos z) (sq_pos_of_pos hρz_pos))]
      have : complexJacobian (ρ : ℂ → ℂ) z * (‖ρ z - ρ z₀‖ ^ 2)⁻¹ *
          (hμ z * ‖ρ z - ρ z₀‖ ^ 2) = hμ z * complexJacobian (ρ : ℂ → ℂ) z := by
        field_simp [(sq_pos_of_pos hρz_pos).ne']
      linarith
    calc ∫⁻ z in A,
          ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ / (Real.sqrt (hμ z) * ‖ρ z - ρ z₀‖)) ^ (2 : ℝ)
            ∂volume
        ≤ ∫⁻ z in A, ENNReal.ofReal (complexJacobian (ρ : ℂ → ℂ) z) *
            ENNReal.ofReal ((‖ρ z - ρ z₀‖ ^ 2)⁻¹) ∂volume := lintegral_mono_ae hpt_ae
      _ ≤ ∫⁻ w in ρ '' A, ENNReal.ofReal ((‖w - ρ z₀‖ ^ 2)⁻¹) ∂volume :=
          lintegral_complexJacobian_mul_le hA_meas ρ.injective.injOn
            (ae_restrict_of_ae hdiff) (ae_restrict_of_ae hJnn)
            (fun w : ℂ ↦ ENNReal.ofReal ((‖w - ρ z₀‖ ^ 2)⁻¹))
      _ ≤ ∫⁻ w in {w : ℂ | m₁ ≤ ‖w - ρ z₀‖ ∧ ‖w - ρ z₀‖ ≤ M₂},
            ENNReal.ofReal ((‖w - ρ z₀‖ ^ 2)⁻¹) ∂volume := by
          refine lintegral_mono_set ?_
          rintro w ⟨z, hzA, rfl⟩
          exact ⟨circleMin_le_of_le_norm ρ z₀ hr₁ hzA.1,
            le_circleMax_of_norm_le ρ z₀ hr₂_pos hzA.2⟩
      _ = ENNReal.ofReal (2 * π * Real.log (M₂ / m₁)) :=
          lintegral_annulus_inv_norm_sq (ρ z₀) hm₁_pos hm₁_le_M₂
  have h1_aem : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal (Real.sqrt (hμ z) / ‖z - z₀‖))
      (volume.restrict A) :=
    (hhμ_meas.sqrt.div hnorm_c.measurable).aemeasurable.ennreal_ofReal
  have h2_aem : AEMeasurable
      (fun z : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ / (Real.sqrt (hμ z) * ‖ρ z - ρ z₀‖)))
      (volume.restrict A) := by
    have hden : Measurable (fun z : ℂ ↦ Real.sqrt (hμ z) * ‖ρ z - ρ z₀‖) :=
      hhμ_meas.sqrt.mul (continuous_norm.comp (ρ.continuous.sub continuous_const)).measurable
    exact (hfderiv_meas.norm.aemeasurable.div hden.aemeasurable).ennreal_ofReal
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A)
    Real.HolderConjugate.two_two h1_aem h2_aem
  have hmul_eq : ∀ z : ℂ, ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ / (‖ρ z - ρ z₀‖ * ‖z - z₀‖)) =
      ENNReal.ofReal (Real.sqrt (hμ z) / ‖z - z₀‖) *
        ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ / (Real.sqrt (hμ z) * ‖ρ z - ρ z₀‖)) := fun z ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsq : Real.sqrt (hμ z) ≠ 0 := (Real.sqrt_pos.mpr (hhμ_pos z)).ne'
    field_simp [hsq]
  have hD_nn : 0 ≤ Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂ :=
    add_nonneg (Real.log_nonneg ((one_le_div hr₁).mpr h12))
      (twbAnnulusIntegral_nonneg hk μ z₀ r₁ r₂)
  have hY_nn : 0 ≤ Real.log (M₂ / m₁) := Real.log_nonneg ((one_le_div hm₁_pos).mpr hm₁_le_M₂)
  calc ∫⁻ z in A, ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ / (‖ρ z - ρ z₀‖ * ‖z - z₀‖)) ∂volume
      = ∫⁻ z in A, ENNReal.ofReal (Real.sqrt (hμ z) / ‖z - z₀‖) *
          ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ /
            (Real.sqrt (hμ z) * ‖ρ z - ρ z₀‖)) ∂volume := lintegral_congr hmul_eq
    _ ≤ (∫⁻ z in A, ENNReal.ofReal (Real.sqrt (hμ z) / ‖z - z₀‖) ^ (2 : ℝ) ∂volume) ^
            (1 / 2 : ℝ) *
          (∫⁻ z in A, ENNReal.ofReal
            (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ /
              (Real.sqrt (hμ z) * ‖ρ z - ρ z₀‖)) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
        simpa only [one_div, Pi.mul_apply] using hcs
    _ ≤ (ENNReal.ofReal (2 * π * (Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂))) ^
          (1 / 2 : ℝ) *
          (ENNReal.ofReal (2 * π * Real.log (M₂ / m₁))) ^ (1 / 2 : ℝ) := by
        rw [hfac1_sq]; gcongr
    _ = ENNReal.ofReal (Real.sqrt (2 * π *
            (Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂))) *
          ENNReal.ofReal (Real.sqrt (2 * π * Real.log (M₂ / m₁))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    _ = ENNReal.ofReal (2 * π * Real.sqrt
          ((Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂) * Real.log (M₂ / m₁))) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
        congr 1
        have hprod : 2 * π * (Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂) *
            (2 * π * Real.log (M₂ / m₁)) =
            (2 * π) ^ 2 * ((Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂) *
              Real.log (M₂ / m₁)) := by ring
        rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Limiting annulus inequality from smooth approximations `ρn, Dn` to the master TWB upper bound.
If `Lseq n → L` and each `Lseq n` is bounded by `∫_A ‖Dn n z‖ / (‖ρn n z - ρ z₀‖ * ‖z - z₀‖)`,
then `L ≤ 2 * π * √((log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂) * log (M₂ / m₁))`. -/
theorem twb_smooth_lim_le {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (z₀ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    {ρn : ℕ → ℂ → ℂ} {Dn : ℕ → ℂ → ℂ →L[ℝ] ℂ}
    (hρn_c : ∀ n, Continuous (ρn n)) (hDn_c : ∀ n, Continuous (Dn n))
    (hρn_ge : ∀ n, ∀ z ∈ {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂},
      circleMin ρ z₀ (r₁ / 2) / 2 ≤ ‖ρn n z - ρ z₀‖)
    (hρn_unif : TendstoUniformlyOn ρn ρ atTop {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂})
    (hDn_L1 : Tendsto (fun n ↦ ∫⁻ z in {z : ℂ | r₁ / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * r₂},
      ‖Dn n z - fderiv ℝ ρ z‖ₑ ∂volume) atTop (𝓝 0))
    {Lseq : ℕ → ℝ} {L : ℝ} (hLlim : Tendsto Lseq atTop (𝓝 L))
    (hLle : ∀ n, Lseq n ≤ ∫ z in {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂},
      ‖Dn n z‖ / (‖ρn n z - ρ z₀‖ * ‖z - z₀‖) ∂volume) :
    L ≤ 2 * π * Real.sqrt
      ((Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂) *
        Real.log (circleMax ρ z₀ r₂ / circleMin ρ z₀ r₁)) := by
  set A : Set ℂ := {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}
  set V : Set ℂ := {z : ℂ | r₁ / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * r₂}
  set B : ℝ := 2 * π * Real.sqrt
    ((Real.log (r₂ / r₁) + twbAnnulusIntegral k μ z₀ r₁ r₂) *
      Real.log (circleMax ρ z₀ r₂ / circleMin ρ z₀ r₁))
  have hB_nn : 0 ≤ B := by positivity
  have hnorm_c : Continuous (fun z : ℂ ↦ ‖z - z₀‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  have hA_comp : IsCompact A :=
    (isCompact_closedBall z₀ r₂).of_isClosed_subset
      ((isClosed_le continuous_const hnorm_c).inter (isClosed_le hnorm_c continuous_const))
      fun z hz ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
  have hA_sub_V : A ⊆ V := fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hA_meas : MeasurableSet A := hA_comp.isClosed.measurableSet
  set m₁ : ℝ := circleMin ρ z₀ r₁
  have hm₁_pos : 0 < m₁ := circleMin_pos ρ z₀ hr₁
  have hδ_pos : 0 < circleMin ρ z₀ (r₁ / 2) / 2 := half_pos (circleMin_pos ρ z₀ (half_pos hr₁))
  have hmaster := twb_master_lintegral_bound hρ z₀ hr₁ h12
  suffices hη : ∀ η : ℝ, 0 < η → η < 1 → L ≤ (1 - η)⁻¹ * B by
    by_contra hlt
    push Not at hlt
    have hL_pos : 0 < L := lt_of_le_of_lt hB_nn hlt
    set η : ℝ := min (1 / 2) ((L - B) / (2 * L))
    have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
    have hη_lt : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h1η : 0 < 1 - η := sub_pos.mpr hη_lt
    have hle := hη η hη_pos hη_lt
    rw [le_inv_mul_iff₀ h1η] at hle
    have hηL : η * L ≤ (L - B) / 2 := by
      have h1 : η ≤ (L - B) / (2 * L) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    nlinarith
  intro η hη hη1
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hL_enn : ENNReal.ofReal L ≤ ENNReal.ofReal ((1 - η)⁻¹ * B) := by
    have h_ev : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (Lseq n) ≤
          ENNReal.ofReal ((1 - η)⁻¹ * B) +
            ENNReal.ofReal ((1 - η)⁻¹ * (m₁ * r₁)⁻¹) *
              ∫⁻ z in V, ‖Dn n z - fderiv ℝ (ρ : ℂ → ℂ) z‖ₑ ∂volume := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hρn_unif (η * m₁) (mul_pos hη hm₁_pos)]
        with n hn
      have hint_n : IntegrableOn
          (fun z : ℂ ↦ ‖Dn n z‖ / (‖ρn n z - ρ z₀‖ * ‖z - z₀‖)) A volume := by
        refine ContinuousOn.integrableOn_compact hA_comp ?_
        refine (continuous_norm.comp (hDn_c n)).continuousOn.div
          (((continuous_norm.comp ((hρn_c n).sub continuous_const)).mul hnorm_c).continuousOn)
          fun z hz ↦ mul_ne_zero (lt_of_lt_of_le hδ_pos (hρn_ge n z hz)).ne'
            (lt_of_lt_of_le hr₁ hz.1).ne'
      calc ENNReal.ofReal (Lseq n)
          ≤ ENNReal.ofReal (∫ z in A, ‖Dn n z‖ / (‖ρn n z - ρ z₀‖ * ‖z - z₀‖) ∂volume) :=
            ENNReal.ofReal_le_ofReal (hLle n)
        _ = ∫⁻ z in A, ENNReal.ofReal (‖Dn n z‖ / (‖ρn n z - ρ z₀‖ * ‖z - z₀‖)) ∂volume :=
            ofReal_integral_eq_lintegral_ofReal hint_n
              (Eventually.of_forall fun _ ↦ by positivity)
        _ ≤ ∫⁻ z in A, (ENNReal.ofReal (1 - η)⁻¹ *
              ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ / (‖ρ z - ρ z₀‖ * ‖z - z₀‖)) +
              ENNReal.ofReal ((1 - η)⁻¹ * (m₁ * r₁)⁻¹) *
                ‖Dn n z - fderiv ℝ (ρ : ℂ → ℂ) z‖ₑ) ∂volume := by
            refine setLIntegral_mono_ae' hA_meas (Eventually.of_forall fun z hz ↦ ?_)
            have hρz_ge : m₁ ≤ ‖ρ z - ρ z₀‖ := circleMin_le_of_le_norm ρ z₀ hr₁ hz.1
            have hclose : ‖ρn n z - ρ z‖ < η * m₁ := by
              simpa [dist_eq_norm, norm_sub_rev] using hn z hz
            have hρn_lb : (1 - η) * ‖ρ z - ρ z₀‖ ≤ ‖ρn n z - ρ z₀‖ := by
              have htri : ‖ρ z - ρ z₀‖ - ‖ρn n z - ρ z‖ ≤ ‖ρn n z - ρ z₀‖ := by
                have := norm_sub_norm_le (ρ z - ρ z₀) (ρ z - ρn n z)
                simpa [sub_sub_sub_cancel_left, norm_sub_rev] using this
              nlinarith
            have hρz_pos : 0 < ‖ρ z - ρ z₀‖ := lt_of_lt_of_le hm₁_pos hρz_ge
            have hz_pos : 0 < ‖z - z₀‖ := lt_of_lt_of_le hr₁ hz.1
            rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hnorm_le : ‖Dn n z‖ ≤ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ +
                ‖Dn n z - fderiv ℝ (ρ : ℂ → ℂ) z‖ := norm_le_insert' _ _
            have hden1 : (1 - η) * (‖ρ z - ρ z₀‖ * ‖z - z₀‖) ≤
                ‖ρn n z - ρ z₀‖ * ‖z - z₀‖ := by nlinarith
            have hden2 : m₁ * r₁ ≤ ‖ρ z - ρ z₀‖ * ‖z - z₀‖ :=
              mul_le_mul hρz_ge hz.1 hr₁.le hρz_pos.le
            calc ‖Dn n z‖ / (‖ρn n z - ρ z₀‖ * ‖z - z₀‖)
                ≤ (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ + ‖Dn n z - fderiv ℝ (ρ : ℂ → ℂ) z‖) /
                    ((1 - η) * (‖ρ z - ρ z₀‖ * ‖z - z₀‖)) :=
                  div_le_div₀ (by positivity) hnorm_le (by positivity) hden1
              _ = (1 - η)⁻¹ * (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ / (‖ρ z - ρ z₀‖ * ‖z - z₀‖)) +
                    (1 - η)⁻¹ * (‖Dn n z - fderiv ℝ (ρ : ℂ → ℂ) z‖ /
                      (‖ρ z - ρ z₀‖ * ‖z - z₀‖)) := by
                  field_simp [h1η.ne', hρz_pos.ne', hz_pos.ne']
              _ ≤ (1 - η)⁻¹ * (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ / (‖ρ z - ρ z₀‖ * ‖z - z₀‖)) +
                    (1 - η)⁻¹ * (m₁ * r₁)⁻¹ * ‖Dn n z - fderiv ℝ (ρ : ℂ → ℂ) z‖ := by
                  have hdiv : ‖Dn n z - fderiv ℝ (ρ : ℂ → ℂ) z‖ / (‖ρ z - ρ z₀‖ * ‖z - z₀‖) ≤
                      (m₁ * r₁)⁻¹ * ‖Dn n z - fderiv ℝ (ρ : ℂ → ℂ) z‖ := by
                    rw [inv_mul_eq_div]
                    exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hm₁_pos hr₁) hden2
                  have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr h1η.le)
                  rw [← mul_assoc] at hmul
                  linarith
        _ ≤ ENNReal.ofReal (1 - η)⁻¹ *
              ∫⁻ z in A, ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ /
                (‖ρ z - ρ z₀‖ * ‖z - z₀‖)) ∂volume +
              ENNReal.ofReal ((1 - η)⁻¹ * (m₁ * r₁)⁻¹) *
                ∫⁻ z in A, ‖Dn n z - fderiv ℝ (ρ : ℂ → ℂ) z‖ₑ ∂volume := by
            rw [lintegral_add_left', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact (aemeasurable_const.mul
              (((hρ.2.1.hasWeakFDerivOn.locallyIntegrableOn_deriv.aestronglyMeasurable.mono_set
                (subset_univ A)).norm.aemeasurable.div
                ((continuous_norm.comp (ρ.continuous.sub continuous_const)).mul
                  hnorm_c).measurable.aemeasurable).ennreal_ofReal))
        _ ≤ ENNReal.ofReal ((1 - η)⁻¹ * B) +
              ENNReal.ofReal ((1 - η)⁻¹ * (m₁ * r₁)⁻¹) *
                ∫⁻ z in V, ‖Dn n z - fderiv ℝ (ρ : ℂ → ℂ) z‖ₑ ∂volume := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left (lintegral_mono_set hA_sub_V) bot_le)
            rw [ENNReal.ofReal_mul (by positivity)]
            exact mul_le_mul_of_nonneg_left hmaster bot_le
    have hlim_lhs : Tendsto (fun n ↦ ENNReal.ofReal (Lseq n)) atTop (𝓝 (ENNReal.ofReal L)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLlim
    have hlim_rhs : Tendsto (fun n ↦ ENNReal.ofReal ((1 - η)⁻¹ * B) +
        ENNReal.ofReal ((1 - η)⁻¹ * (m₁ * r₁)⁻¹) *
          ∫⁻ z in V, ‖Dn n z - fderiv ℝ (ρ : ℂ → ℂ) z‖ₑ ∂volume)
        atTop (𝓝 (ENNReal.ofReal ((1 - η)⁻¹ * B))) := by
      have h0 : Tendsto (fun n ↦ ENNReal.ofReal ((1 - η)⁻¹ * (m₁ * r₁)⁻¹) *
          ∫⁻ z in V, ‖Dn n z - fderiv ℝ (ρ : ℂ → ℂ) z‖ₑ ∂volume) atTop (𝓝 0) := by
        simpa using (ENNReal.Tendsto.const_mul hDn_L1 (Or.inr ENNReal.ofReal_ne_top))
      simpa using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs h_ev
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hL_enn

end MasterAnnulusBound

end Complex
